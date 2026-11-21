// ConvictionRagdoll - Ultimate ASI Loader plugin for Splinter Cell: Conviction (PC, Conviction_game.exe:
// retail 1.04 and the Ubisoft Connect 2015 build; any other build is left alone).
//
//   InstantRagdoll   a guard or civilian who dies goes limp at once instead of playing his death animation.
//   NoHitImpulse     bullets (and other hits) no longer push bodies or make living guards flinch physically.
//
// How the game turns a death into a ragdoll (see notes/ragdoll-death.md):
//   * Ragdoll modes (actor vtable +0x184 Get / +0x188 Set, URagdoll +0x110): 0 off, 1 keyframed (follows the
//     animation), 2 powered (motors pull the bodies toward the animation pose), 3 limp, 5 carried.
//     AActor::SetRagdollMode 0x7EC83E; mode 3 also sets physics 10 (ragdoll).
//   * A death clip asks for the ragdoll through the move model (CSCMoveModel +0x2C 0x7FF396, request 3): the
//     game first switches to POWERED (mode 2) and sets anim model +0xB45 (drive from animation) and +0xC7E
//     (m_bSetPoweredRagdollOnNextTick). The anim model tick (CSCAnimModel +0x4C 0x83CB7D) then lets the bodies
//     follow the rest of the clip and only goes limp once the clip has played to its end:
//       SetRagdollMode(3); ragdoll 0x84D8E8(0, 0.1f, 0.2f, -1, 0) (motor channel 0 -> 0.2 in 0.1 s);
//       pawn 0x7EC085() (re-centres the actor on the ragdoll).
//     The damage reaction nerve (UEDamageModifier +0xE0 0x4E7A93) has a similar timed powered stage.
//   * This plugin wraps the anim model tick. For a dead AI / citizen pawn whose ragdoll is not limp yet it runs
//     the game's own limp sequence above right away (after one powered frame if the ragdoll was not already
//     driven from the animation, as 0x7FF396 requires), and clears +0xC7E.
//   * Takedowns (OnKilled damage type 2, i.e. melee) keep their paired animation unless Takedowns=1:
//     AEAIPawn / AEAICitizenPawn OnKilled (+0x624) is chained (another mod may patch it first).
//
// Hit impulse: AEPawn +0x67C 0x556FAD applies a hit record {type +0, kind +1, location +8, impulse int +0x14,
// bone +0x18, direction +0x1C, flags +0x28}: impulse x bone factor x 270 (cap 20000, 100000 for kind 3),
// pushed into the ragdoll bodies, plus the powered flinch on a living pawn. With NoHitImpulse the AI and
// citizen pawns get the record with impulse 0 (kind 3, the blast / full-ragdoll kind, is kept with
// KeepExplosions=1). The weapon's own Impulse (weapontuning.ini, weapon +0x820) is left as it is.
//
// Physics feel (FallSpeed / LinearDrag / AngularDrag): Havok 4.6.1, world gravity (0, 0, [0x1282360] = -15 m/s^2,
// set in the world cinfo by 0x824F3D). Ragdoll bodies: ragdoll +0xA0 = {hkRigidBody*, ?}[+0xA4]. hkRigidBody (from
// Havok's own class reflection): simulation island +0x94 (island +0x28 bits 2-3 = activation, as 0x93F880 reads it),
// motion at +0xA0 -> invMass +0x17C, linear velocity +0x180, angular velocity +0x190 (m/s, rad/s), damping
// +0x15C / +0x160. Each frame, for a dead pawn whose ragdoll is limp (mode 3), every active body gets part of
// gravity cancelled and extra drag, from the anim model tick (the game applies its own queued pushes to the
// bodies from that same tick, 0x85056F -> 0x84FE2F -> ragdoll +0xE0, so the bodies are safe to touch here).
// Weight divides the hit impulse (+0x67C record +0x14) when it is not removed.
//
// Co-op runs a lockstep simulation; with Coop=0 the plugin does nothing in a networked session. With Coop=1 it
// runs there from the INI values only (Conviction.Sync gives both PCs the host's): ToggleKey is a local key
// press, so it is ignored while networked and NoHitImpulse is the INI value. The anim model tick that drives
// the limp switch and the physics feel runs once per engine tick, and in a networked session every engine tick
// is one fixed sim step (dt = 1 / step frequency, see notes/coop-netcode.md), so both PCs apply the same drag.
// Every address is checked against its expected bytes first; on any mismatch nothing is patched.
// The addresses in these comments are retail 1.04; the Ubisoft Connect ones are in the tables below.

#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>
#include <share.h>
#include <math.h>
#define SCC_LOG_LOCK  // Log() serialises on g_logLock
#include "scc.h"

using scc::g_log;
using scc::g_logLock;
using scc::IsGameProcess;
using scc::OpenLog;
using scc::Log;
using scc::ParseKey;
using scc::CheckBytes;
using scc::PatchSlot;

namespace {

// ---------------------------------------------------------------------------------------------
// Game addresses (Conviction_game.exe, image base 0x400000, no ASLR): scc::VA(retail 1.04, Ubisoft
// Connect 2015), 0 on any other build (Install refuses it).
// ---------------------------------------------------------------------------------------------
const DWORD VT_AnimModel = scc::VA(0x010DAB54, 0x010DABF4);      // CSCAnimModel
constexpr DWORD SLOT_AnimTick = 0x4C;           // void __thiscall(model, double time, double dt), ret 0x10
const DWORD FN_AnimTick = scc::VA(0x0083CB7D, 0x0083CD34);
const DWORD VT_AIPawn = scc::VA(0x00FFDB2C, 0x00FFDB64);         // AEAIPawn
const DWORD VT_CitizenPawn = scc::VA(0x00FFE284, 0x00FFE2BC);    // AEAICitizenPawn
constexpr DWORD SLOT_OnKilled = 0x624;          // void __thiscall(pawn, killer, int damageType, char, int), ret 0x10
const DWORD FN_AIOnKilled = scc::VA(0x004C217D, 0x004C257A);
constexpr DWORD SLOT_HitImpulse = 0x67C;        // void __thiscall(pawn, HitRecord*), ret 4
const DWORD FN_HitImpulse = scc::VA(0x00556FAD, 0x00557679);
constexpr DWORD SLOT_GetRagdollMode = 0x184;    // int __thiscall(actor)
constexpr DWORD SLOT_SetRagdollMode = 0x188;    // void __thiscall(actor, int mode), ret 4
const DWORD FN_AISetRagdollMode = scc::VA(0x004BF422, 0x004BF81F);
const DWORD FN_GetRagdollMode = scc::VA(0x007EAED1, 0x007EB39E);
const DWORD FN_SetRagdollMode = scc::VA(0x007EC83E, 0x007ECD0B);
const DWORD FN_MotorFade = scc::VA(0x0084D8E8, 0x0084DB89);      // void __thiscall(ragdoll, int chan, float time, float target, int body, int rec), ret 0x14
const DWORD FN_SyncToRagdoll = scc::VA(0x007EC085, 0x007EC552);  // void __thiscall(actor)
const DWORD FN_MoveRagdollRequest = scc::VA(0x007FF396, 0x007FF8DB);  // checked only (layout reference)
const DWORD G_NetSession = scc::VA(0x0142DFC4, 0x0142F084);      // != 0: networked lockstep session
const DWORD G_HavokGravityZ = scc::VA(0x01282360, 0x01283400);   // float -15.0, world cinfo gravity z (m/s^2)
constexpr DWORD RAG_Bodies = 0xA0;              // {hkRigidBody*, ?} x count
constexpr DWORD RAG_BodyCount = 0xA4;
constexpr DWORD BODY_Island = 0x94;
constexpr DWORD ISLAND_State = 0x28;
constexpr DWORD BODY_InvMass = 0x17C;
constexpr DWORD BODY_LinVel = 0x180;
constexpr DWORD BODY_AngVel = 0x190;
constexpr DWORD BODY_LinDamping = 0x15C;
constexpr DWORD BODY_AngDamping = 0x160;

constexpr DWORD AM_Pawn = 0xC68;                // anim model -> actor
constexpr DWORD AM_DriveFromAnim = 0xB45;       // byte
constexpr DWORD AM_PoweredUntilClipEnd = 0xC7E; // byte m_bSetPoweredRagdollOnNextTick
constexpr DWORD ACTOR_Flags64 = 0x64;           // 0x100000 player pawn
constexpr DWORD ACTOR_Flags68 = 0x68;           // 0x8000 dead
constexpr DWORD ACTOR_Level = 0x130;            // LevelInfo; +0x688 TimeSeconds
constexpr DWORD ACTOR_XLevel = 0x134;
constexpr DWORD ACTOR_Mesh = 0x20C;
constexpr DWORD ACTOR_Ragdoll = 0x29C;
constexpr DWORD LI_TimeSeconds = 0x688;

constexpr int DMG_Melee = 2;
constexpr int MODE_Keyframed = 1, MODE_Powered = 2, MODE_Limp = 3;

// hex: the retail 1.04 bytes; ubiHex: the Ubisoft Connect bytes where they differ (a call's rel32, a
// constant's address), null = the same bytes.
struct Sig {
    DWORD va;
    const char* hex;
    const char* what;
    const char* ubiHex;
};
const char* SigHex(const Sig& s) {
    return scc::GameBuild() == scc::BUILD_UBI2015 && s.ubiHex ? s.ubiHex : s.hex;
}
const Sig kSigs[] = {
    {FN_AnimTick, "55 8B EC 83 E4 F0 B8 E4 18 00 00 E8 03 F5 57 00 53 56 8B D9 57 8B BB 68 0C 00 00", "CSCAnimModel tick",
     "55 8B EC 83 E4 F0 B8 E4 18 00 00 E8 BC F3 57 00 53 56 8B D9 57 8B BB 68 0C 00 00"},
    // tick: the clip-end limp switch this plugin reproduces (pawn +0xC68, flag +0xC7E, mode 3, motor fade, sync)
    {scc::VA(0x0083CD94, 0x0083CF4B), "8B 8B 68 0C 00 00 C6 83 7E 0C 00 00 00 8B 01 6A 03 FF 90 88 01 00 00 D9 05 3C 00 0E 01 6A 00 6A FF 51 51 D9 5C 24 04 8B CE D9 05 28 DC F3 00 D9 1C 24 6A 00 E8 1B 0B 01 00 8B 8B 68 0C 00 00 E8 AD F2 FA FF", "tick limp switch",
     "8B 8B 68 0C 00 00 C6 83 7E 0C 00 00 00 8B 01 6A 03 FF 90 88 01 00 00 D9 05 FC 12 08 01 6A 00 6A FF 51 51 D9 5C 24 04 8B CE D9 05 3C 37 08 01 D9 1C 24 6A 00 E8 05 0C 01 00 8B 8B 68 0C 00 00 E8 C3 F5 FA FF"},
    // move model ragdoll request 3: powered first (mode 2, +0xB45 = 1, +0xC7E = 1)
    {scc::VA(0x007FF454, 0x007FF999), "8B 8E EC 14 00 00 8B 01 6A 02 FF 90 88 01 00 00 8B 86 80 00 00 00 C6 80 45 0B 00 00 01 8B 86 80 00 00 00 C6 80 7E 0C 00 00 01", "move model powered request"},
    {FN_AIOnKilled, "55 8B EC 53 8B D9 8D 83 24 0C 00 00 83 38 00 56", "AEAIPawn::OnKilled"},
    {FN_HitImpulse, "55 8B EC 83 EC 2C F3 0F 10 05 C4 D3 0D 01 53 56 8B 75 08 8B 46 18 57 8B", "AEPawn hit impulse",
     "55 8B EC 83 EC 2C F3 0F 10 05 08 A7 F3 00 53 56 8B 75 08 8B 46 18 57 8B"},
    {FN_AISetRagdollMode, "56 8B F1 8B 06 FF 90 84 01 00 00 FF 74 24 08 8B", "AEAIPawn::SetRagdollMode"},
    {FN_GetRagdollMode, "56 8D B1 9C 02 00 00 83 3E 00 74 1A 8B 0E 8B 01", "AActor::GetRagdollMode"},
    {FN_SetRagdollMode, "55 8B EC 0F 57 C0 83 EC 0C 53 56 8B D9 8B 8B 9C 02 00 00 57 33 FF 3B CF", "AActor::SetRagdollMode"},
    {FN_MotorFade, "55 8B EC 56 57 8B 7D 14 83 FF FF 8B F1 75 33 33 FF 39 BE A4 00 00 00 0F", "URagdoll motor fade"},
    {FN_SyncToRagdoll, "55 8B EC 83 EC 3C 53 56 8B D9 BE 00 00 00 02 85 73 70 75 0D 83 BB C0 02", "actor sync to ragdoll"},
    // hkRigidBody getMass (motion +0xDC = body +0x17C) and activation state (island +0x94, +0x28)
    {scc::VA(0x0094F820, 0x0094FE60), "51 D9 81 DC 00 00 00", "hkMotion getMass"},
    {scc::VA(0x0093F880, 0x0093FF00), "8B 81 94 00 00 00 85 C0 75 0A", "hkEntity activation state"},
    // hit impulse: impulse int +0x14 (x 270) and kind +1 == 3 cap
    {scc::VA(0x00557009, 0x005576D5), "80 7E 01 03 F3 0F 2A 4E 14", "hit impulse: kind +1 == 3, impulse +0x14"},
};

// ---------------------------------------------------------------------------------------------
// Config / log
// ---------------------------------------------------------------------------------------------
struct Config {
    bool instant = true;
    bool takedowns = false;
    int delayMs = 0;
    bool civilians = true;
    bool noImpulse = true;
    bool keepExplosions = true;
    int toggleKey = 0;
    int fallSpeed = 65;        // % of the game's ragdoll gravity
    float linearDrag = 0.5f;   // 1/s, on top of Havok's own damping
    float angularDrag = 3.0f;  // 1/s
    int weight = 200;          // % : a kept hit impulse is divided by weight/100
    bool coop = false;
    bool log = true;
};
Config g_cfg;
char g_dir[MAX_PATH];
DWORD g_pid = 0;
DWORD g_gameThread = 0;  // the thread that loaded the plugin

void LoadConfig() {
    char ini[MAX_PATH], buf[64];
    snprintf(ini, sizeof(ini), "%s\\ConvictionRagdoll.ini", g_dir);
    g_cfg.instant = GetPrivateProfileIntA("Death", "InstantRagdoll", 1, ini) != 0;
    g_cfg.takedowns = GetPrivateProfileIntA("Death", "Takedowns", 0, ini) != 0;
    g_cfg.civilians = GetPrivateProfileIntA("Death", "Civilians", 1, ini) != 0;
    g_cfg.delayMs = GetPrivateProfileIntA("Death", "DelayMs", 0, ini);
    if (g_cfg.delayMs < 0) g_cfg.delayMs = 0;
    if (g_cfg.delayMs > 5000) g_cfg.delayMs = 5000;
    g_cfg.noImpulse = GetPrivateProfileIntA("Impacts", "NoHitImpulse", 1, ini) != 0;
    g_cfg.keepExplosions = GetPrivateProfileIntA("Impacts", "KeepExplosions", 1, ini) != 0;
    GetPrivateProfileStringA("Impacts", "ToggleKey", "None", buf, sizeof(buf), ini);
    g_cfg.toggleKey = ParseKey(buf);
    auto clampi = [](int v, int lo, int hi) { return v < lo ? lo : v > hi ? hi : v; };
    auto getf = [&](const char* key, const char* def, float lo, float hi) {
        GetPrivateProfileStringA("Physics", key, def, buf, sizeof(buf), ini);
        float v = static_cast<float>(atof(buf));
        return v < lo ? lo : v > hi ? hi : v;
    };
    g_cfg.fallSpeed = clampi(GetPrivateProfileIntA("Physics", "FallSpeed", 65, ini), 10, 200);
    g_cfg.linearDrag = getf("LinearDrag", "0.5", 0.0f, 20.0f);
    g_cfg.angularDrag = getf("AngularDrag", "3.0", 0.0f, 50.0f);
    g_cfg.weight = clampi(GetPrivateProfileIntA("Physics", "Weight", 200, ini), 10, 1000);
    g_cfg.coop = GetPrivateProfileIntA("General", "Coop", 0, ini) != 0;
    g_cfg.log = GetPrivateProfileIntA("General", "Log", 1, ini) != 0;
}

inline DWORD& U32(BYTE* p, DWORD off) { return *reinterpret_cast<DWORD*>(p + off); }
inline BYTE* PTR(BYTE* p, DWORD off) { return reinterpret_cast<BYTE*>(U32(p, off)); }
inline float& F32(BYTE* p, DWORD off) { return *reinterpret_cast<float*>(p + off); }

using AnimTickFn = void(__fastcall*)(BYTE* model, void*, double time, double dt);
using OnKilledFn = void(__fastcall*)(BYTE* pawn, void*, BYTE* killer, int damageType, int b, int x);
using HitImpulseFn = void(__fastcall*)(BYTE* pawn, void*, BYTE* rec);
using GetModeFn = int(__fastcall*)(BYTE* actor, void*);
using SetModeFn = void(__fastcall*)(BYTE* actor, void*, int mode);
using MotorFadeFn = void(__fastcall*)(BYTE* ragdoll, void*, int chan, float time, float target, int body, int rec);
using VoidFn = void(__fastcall*)(BYTE* self, void*);

AnimTickFn g_origTick = reinterpret_cast<AnimTickFn>(FN_AnimTick);
OnKilledFn g_nextKilled[2] = {reinterpret_cast<OnKilledFn>(FN_AIOnKilled), reinterpret_cast<OnKilledFn>(FN_AIOnKilled)};
HitImpulseFn g_origImpulse = reinterpret_cast<HitImpulseFn>(FN_HitImpulse);

// True in a networked session. Treated as networked if the flag can't be read.
bool Networked() {
    __try {
        return *reinterpret_cast<volatile DWORD*>(G_NetSession) != 0;
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return true;
    }
}
bool Active() { return g_cfg.coop || !Networked(); }

bool IsTarget(BYTE* pawn) {
    DWORD vt = U32(pawn, 0);
    if (vt == VT_AIPawn) return true;
    return vt == VT_CitizenPawn && g_cfg.civilians;
}

// ---------------------------------------------------------------------------------------------
// Per-pawn death state. Pointers are only compared, never followed. Slots are taken and freed under
// g_deathLock: anim updates may run on several threads (ThreadConfig AnimThread1..4), and OnKilled runs
// on the game thread. One model is ticked by one thread at a time, so an entry's fields need no lock.
// ---------------------------------------------------------------------------------------------
SRWLOCK g_deathLock = SRWLOCK_INIT;
struct DeathLock {
    DeathLock() { AcquireSRWLockExclusive(&g_deathLock); }
    ~DeathLock() { ReleaseSRWLockExclusive(&g_deathLock); }
};

struct Death {
    BYTE* pawn;
    BYTE* level;   // a pawn pointer reused in a new level is a new pawn
    float t0;      // game time the plugin first saw him dead (-1 = not yet)
    BYTE melee;    // OnKilled damage type 2 (takedown)
    BYTE stage;    // 0 waiting, 1 powered frame sent, 2 done
};
constexpr int kMaxDeaths = 256;
Death g_deaths[kMaxDeaths];
int g_next = 0;

Death* Find(BYTE* pawn, BYTE* level, bool create) {
    DeathLock lock;
    for (Death& d : g_deaths)
        if (d.pawn == pawn) {
            if (d.level == level) return &d;
            if (!create) return nullptr;
            d = Death{pawn, level, -1.0f, 0, 0};
            return &d;
        }
    if (!create) return nullptr;
    for (Death& d : g_deaths)
        if (!d.pawn) {
            d = Death{pawn, level, -1.0f, 0, 0};
            return &d;
        }
    Death& d = g_deaths[g_next];  // full: overwrite the oldest slot
    g_next = (g_next + 1) % kMaxDeaths;
    d = Death{pawn, level, -1.0f, 0, 0};
    return &d;
}

void Forget(BYTE* pawn) {
    DeathLock lock;
    for (Death& d : g_deaths)
        if (d.pawn == pawn) d = Death{};
}

int g_limp = 0, g_skippedMelee = 0, g_faults = 0;

// The game's own clip-end limp switch (0x83CD94), run now.
void GoLimp(BYTE* model, BYTE* pawn, BYTE* rag) {
    reinterpret_cast<SetModeFn>(U32(PTR(pawn, 0), SLOT_SetRagdollMode))(pawn, nullptr, MODE_Limp);
    reinterpret_cast<MotorFadeFn>(FN_MotorFade)(rag, nullptr, 0, 0.1f, 0.2f, -1, 0);
    reinterpret_cast<VoidFn>(FN_SyncToRagdoll)(pawn, nullptr);
    model[AM_PoweredUntilClipEnd] = 0;
}

void BeforeTick(BYTE* model) {
    BYTE* pawn = PTR(model, AM_Pawn);
    if (!pawn || !IsTarget(pawn)) return;
    BYTE* level = PTR(pawn, ACTOR_Level);
    if (!(U32(pawn, ACTOR_Flags68) & 0x8000)) {  // alive (or a pooled guard respawned)
        Forget(pawn);
        return;
    }
    BYTE* rag = PTR(pawn, ACTOR_Ragdoll);
    if (!rag || !level || !U32(pawn, ACTOR_XLevel) || !U32(pawn, ACTOR_Mesh)) return;

    Death* d = Find(pawn, level, true);
    if (d->stage >= 2) return;
    if (d->melee && !g_cfg.takedowns) {
        d->stage = 2;
        ++g_skippedMelee;
        return;
    }
    float now = F32(level, LI_TimeSeconds);
    if (d->t0 < 0.0f) d->t0 = now;
    if (g_cfg.delayMs && (now - d->t0) * 1000.0f < static_cast<float>(g_cfg.delayMs)) return;

    int mode = reinterpret_cast<GetModeFn>(U32(PTR(pawn, 0), SLOT_GetRagdollMode))(pawn, nullptr);
    if (mode == MODE_Limp) {  // already limp (the game got there first)
        model[AM_PoweredUntilClipEnd] = 0;
        d->stage = 2;
        return;
    }
    bool driven = model[AM_DriveFromAnim] != 0 && (mode == MODE_Keyframed || mode == MODE_Powered);
    if (driven || d->stage == 1) {
        // stage 1 and still not driven: the powered frame did not take; go limp anyway rather than loop
        GoLimp(model, pawn, rag);
        d->stage = 2;
        if (++g_limp <= 20 || g_limp % 100 == 0)
            Log("Death %d: pawn %p (%s) went limp from mode %d%s", g_limp, pawn,
                U32(pawn, 0) == VT_AIPawn ? "guard" : "civilian", mode, driven ? "" : " (forced)");
        return;
    }
    // Not driven from the animation yet: one powered frame first, as the move model's request does.
    reinterpret_cast<SetModeFn>(U32(PTR(pawn, 0), SLOT_SetRagdollMode))(pawn, nullptr, MODE_Powered);
    model[AM_DriveFromAnim] = 1;
    d->stage = 1;
}

// ---------------------------------------------------------------------------------------------
// Physics feel: slower fall and heavier, calmer limbs for limp corpses
// ---------------------------------------------------------------------------------------------
bool FeelOn() { return g_cfg.fallSpeed != 100 || g_cfg.linearDrag > 0.0f || g_cfg.angularDrag > 0.0f; }
float g_gravity = -15.0f;
bool g_feelLogged = false;

void Feel(BYTE* model, float dt) {
    BYTE* pawn = PTR(model, AM_Pawn);
    if (!pawn || !IsTarget(pawn) || !(U32(pawn, ACTOR_Flags68) & 0x8000)) return;
    BYTE* rag = PTR(pawn, ACTOR_Ragdoll);
    if (!rag || !U32(pawn, ACTOR_XLevel)) return;
    if (reinterpret_cast<GetModeFn>(U32(PTR(pawn, 0), SLOT_GetRagdollMode))(pawn, nullptr) != MODE_Limp) return;
    BYTE* bodies = PTR(rag, RAG_Bodies);
    int n = static_cast<int>(U32(rag, RAG_BodyCount));
    if (!bodies || n <= 0 || n > 64) return;
    float lift = -g_gravity * (1.0f - g_cfg.fallSpeed / 100.0f) * dt;  // m/s added upward this frame
    float kl = g_cfg.linearDrag > 0.0f ? expf(-g_cfg.linearDrag * dt) : 1.0f;
    float ka = g_cfg.angularDrag > 0.0f ? expf(-g_cfg.angularDrag * dt) : 1.0f;
    for (int i = 0; i < n; ++i) {
        BYTE* body = PTR(bodies, i * 8);
        if (!body || !(F32(body, BODY_InvMass) > 0.0f)) continue;  // fixed / keyframed body
        BYTE* island = PTR(body, BODY_Island);
        if (!island || !((island[ISLAND_State] >> 2) & 3)) continue;  // asleep: leave it be
        if (!g_feelLogged) {
            g_feelLogged = true;
            Log("Physics feel: first body %p mass %.1f kg, Havok damping lin %.3f ang %.3f, gravity %.1f m/s2 -> "
                "FallSpeed %d%% LinearDrag %.2f AngularDrag %.2f", body, 1.0f / F32(body, BODY_InvMass),
                F32(body, BODY_LinDamping), F32(body, BODY_AngDamping), g_gravity, g_cfg.fallSpeed,
                g_cfg.linearDrag, g_cfg.angularDrag);
        }
        float* v = reinterpret_cast<float*>(body + BODY_LinVel);
        float* w = reinterpret_cast<float*>(body + BODY_AngVel);
        if (!(v[2] == v[2]) || !(w[0] == w[0])) continue;  // NaN guard
        v[0] *= kl;
        v[1] *= kl;
        v[2] = v[2] * kl + lift;
        w[0] *= ka;
        w[1] *= ka;
        w[2] *= ka;
    }
}

// ---------------------------------------------------------------------------------------------
// Runtime toggle key for NoHitImpulse (polled from the tick, throttled)
// ---------------------------------------------------------------------------------------------
volatile bool g_impulseOff = true;
DWORD g_lastPoll = 0;
bool g_prevKey = false;
bool g_netKeyLogged = false;

// NoHitImpulse as it applies now: the INI value in a networked session (the key is local), else the key's state.
bool ImpulseOff() { return Networked() ? g_cfg.noImpulse : g_impulseOff; }

void PollKey() {
    if (!g_cfg.toggleKey) return;
    if (Networked()) {  // a local key press would change only this PC's physics
        if (!g_netKeyLogged) {
            g_netKeyLogged = true;
            Log("Networked session: ToggleKey ignored, NoHitImpulse=%d from the INI", g_cfg.noImpulse);
        }
        g_impulseOff = g_cfg.noImpulse;  // back to the INI value when the session ends
        g_prevKey = true;                // a key held across the session end is not a press
        return;
    }
    g_netKeyLogged = false;
    DWORD t = GetTickCount();
    if (t - g_lastPoll < 15) return;
    g_lastPoll = t;
    HWND w = GetForegroundWindow();
    DWORD pid = 0;
    if (w) GetWindowThreadProcessId(w, &pid);
    bool down = pid == g_pid && (GetAsyncKeyState(g_cfg.toggleKey) & 0x8000);
    if (down && !g_prevKey) {
        g_impulseOff = !g_impulseOff;
        Log("NoHitImpulse toggled %s", g_impulseOff ? "ON (no hit impulse)" : "OFF (game impulse)");
        MessageBeep(g_impulseOff ? MB_OK : MB_ICONASTERISK);
    }
    g_prevKey = down;
}

// Threads the anim model tick has run on (logged once each, so a log shows whether it is multi-threaded).
volatile LONG g_tickThreads[4] = {};

void NoteTickThread() {
    LONG id = static_cast<LONG>(GetCurrentThreadId());
    for (int i = 0; i < 4; ++i) {
        LONG cur = g_tickThreads[i];
        if (cur == id) return;
        if (cur) continue;
        cur = InterlockedCompareExchange(&g_tickThreads[i], id, 0);
        if (cur == 0) {
            Log("Anim model tick running on thread %ld (%d seen; game thread %lu)", id, i + 1, g_gameThread);
            return;
        }
        if (cur == id) return;
    }
}

void __fastcall Hook_AnimTick(BYTE* model, void* edx, double time, double dt) {
    NoteTickThread();
    PollKey();
    if (Active()) {
        __try {
            if (g_cfg.instant) BeforeTick(model);
            if (FeelOn()) {
                float t = static_cast<float>(dt);
                if (t > 0.0f && t < 0.25f) Feel(model, t);
            }
        } __except (EXCEPTION_EXECUTE_HANDLER) {
            if (++g_faults <= 5) Log("Fault in the death check (model %p); skipped", model);
        }
    }
    g_origTick(model, edx, time, dt);
}

// ---------------------------------------------------------------------------------------------
// OnKilled: remember takedown (melee) deaths
// ---------------------------------------------------------------------------------------------
void MarkKilled(BYTE* pawn, int damageType) {
    if (damageType != DMG_Melee) return;
    __try {
        Death* d = Find(pawn, PTR(pawn, ACTOR_Level), true);
        d->melee = 1;
        d->stage = 0;
        d->t0 = -1.0f;
    } __except (EXCEPTION_EXECUTE_HANDLER) {
    }
}

void __fastcall Hook_AIOnKilled(BYTE* pawn, void* edx, BYTE* killer, int damageType, int b, int x) {
    MarkKilled(pawn, damageType);
    g_nextKilled[0](pawn, edx, killer, damageType, b, x);
}

void __fastcall Hook_CitizenOnKilled(BYTE* pawn, void* edx, BYTE* killer, int damageType, int b, int x) {
    MarkKilled(pawn, damageType);
    g_nextKilled[1](pawn, edx, killer, damageType, b, x);
}

// ---------------------------------------------------------------------------------------------
// Hit impulse
// ---------------------------------------------------------------------------------------------
int g_zeroed = 0;

void __fastcall Hook_HitImpulse(BYTE* pawn, void* edx, BYTE* rec) {
    bool off = ImpulseOff();
    if ((off || g_cfg.weight != 100) && rec && Active()) {
        __try {
            int impulse = *reinterpret_cast<int*>(rec + 0x14);
            bool blast = rec[1] == 3;
            if (off && impulse > 0 && !(blast && g_cfg.keepExplosions)) {
                BYTE copy[0x2C];
                memcpy(copy, rec, sizeof(copy));
                *reinterpret_cast<int*>(copy + 0x14) = 0;
                if (++g_zeroed <= 10 || g_zeroed % 200 == 0)
                    Log("Hit impulse %d on pawn %p (kind %d, bone %d) removed [%d]", impulse, pawn, rec[1],
                        *reinterpret_cast<int*>(rec + 0x18), g_zeroed);
                g_origImpulse(pawn, edx, copy);
                return;
            }
            if (impulse > 0 && g_cfg.weight != 100) {  // kept impulse: a heavier body moves less
                BYTE copy[0x2C];
                memcpy(copy, rec, sizeof(copy));
                *reinterpret_cast<int*>(copy + 0x14) = impulse * 100 / g_cfg.weight;
                g_origImpulse(pawn, edx, copy);
                return;
            }
        } __except (EXCEPTION_EXECUTE_HANDLER) {
        }
    }
    g_origImpulse(pawn, edx, rec);
}

// ---------------------------------------------------------------------------------------------
// Install
// ---------------------------------------------------------------------------------------------
bool InstallHooks();

void LogSettings(const char* what) {
    Log("%s: InstantRagdoll=%d Takedowns=%d Civilians=%d DelayMs=%d NoHitImpulse=%d "
        "KeepExplosions=%d ToggleKey=0x%X FallSpeed=%d%% LinearDrag=%.2f AngularDrag=%.2f Weight=%d%% Coop=%d", what,
        g_cfg.instant, g_cfg.takedowns, g_cfg.civilians, g_cfg.delayMs, g_cfg.noImpulse, g_cfg.keepExplosions,
        g_cfg.toggleKey, g_cfg.fallSpeed, g_cfg.linearDrag, g_cfg.angularDrag, g_cfg.weight, g_cfg.coop);
}

DWORD Slot(DWORD vt, DWORD slot) { return *reinterpret_cast<const DWORD*>(vt + slot); }

// A slot may hold the game's function or another plugin's hook (code outside the exe).
bool Chainable(DWORD cur, DWORD expected, const char* what, const char** owner) {
    static char who[MAX_PATH];
    HMODULE mod = nullptr;
    GetModuleHandleExA(GET_MODULE_HANDLE_EX_FLAG_FROM_ADDRESS | GET_MODULE_HANDLE_EX_FLAG_UNCHANGED_REFCOUNT,
                       reinterpret_cast<LPCSTR>(cur), &mod);
    strcpy_s(who, "the game");
    if (mod && mod != GetModuleHandleA(nullptr)) {
        GetModuleFileNameA(mod, who, MAX_PATH);
        if (const char* s = strrchr(who, '\\')) memmove(who, s + 1, strlen(s));
    }
    *owner = who;
    if (cur == expected || (mod && mod != GetModuleHandleA(nullptr))) return true;
    Log("%s slot holds %08lX, expected %08lX; not hooked", what, cur, expected);
    return false;
}

// Hooks already placed (each one is tried once, the first time a setting needs it; the hooks read
// the settings themselves, so a part switched off later just passes through).
bool g_tickTried = false, g_killedTried = false, g_impulseTried = false;
int g_verified = 0;  // 0 not checked, 1 ok, -1 unsupported build

bool Install() {
    if (g_verified) return g_verified > 0 && InstallHooks();
    g_verified = -1;
    int build = scc::GameBuild();
    Log("Game build: %s", scc::BuildName(build));
    if (build == scc::BUILD_UNKNOWN) {
        Log("Not available on this build");
        return false;
    }
    if (GetModuleHandleA(nullptr) != reinterpret_cast<HMODULE>(0x400000)) {
        Log("Unexpected image base; disabled");
        return false;
    }
    bool ok = true;
    for (const Sig& s : kSigs)
        if (!CheckBytes(s.va, SigHex(s))) {
            Log("Signature mismatch at %08lX (%s)", s.va, s.what);
            ok = false;
        }
    if (Slot(VT_AIPawn, SLOT_GetRagdollMode) != FN_GetRagdollMode ||
        Slot(VT_AIPawn, SLOT_SetRagdollMode) != FN_AISetRagdollMode ||
        Slot(VT_CitizenPawn, SLOT_SetRagdollMode) != FN_AISetRagdollMode) {
        Log("AEAIPawn ragdoll mode slots do not match");
        ok = false;
    }
    if (!ok) return false;
    g_verified = 1;
    float gz = *reinterpret_cast<const float*>(G_HavokGravityZ);
    if (gz < -1.0f && gz > -100.0f) g_gravity = gz;
    return InstallHooks();
}

bool InstallHooks() {
    const char* who = nullptr;
    // The tick also polls ToggleKey, so it is hooked when only ToggleKey is set too.
    if ((g_cfg.instant || FeelOn() || g_cfg.toggleKey) && !g_tickTried) {
        g_tickTried = true;
        DWORD cur = Slot(VT_AnimModel, SLOT_AnimTick);
        if (Chainable(cur, FN_AnimTick, "CSCAnimModel tick", &who)) {
            g_origTick = reinterpret_cast<AnimTickFn>(cur);
            if (PatchSlot(VT_AnimModel, SLOT_AnimTick, reinterpret_cast<void*>(&Hook_AnimTick)))
                Log("Anim model tick hooked (in front of %s)", who);
        }
    }
    if (g_cfg.instant && !g_killedTried) {
        g_killedTried = true;
        DWORD cur;
        const DWORD vts[2] = {VT_AIPawn, VT_CitizenPawn};
        void* hooks[2] = {reinterpret_cast<void*>(&Hook_AIOnKilled), reinterpret_cast<void*>(&Hook_CitizenOnKilled)};
        for (int i = 0; i < 2; ++i) {
            cur = Slot(vts[i], SLOT_OnKilled);
            if (!Chainable(cur, FN_AIOnKilled, i ? "AEAICitizenPawn OnKilled" : "AEAIPawn OnKilled", &who)) continue;
            g_nextKilled[i] = reinterpret_cast<OnKilledFn>(cur);
            if (PatchSlot(vts[i], SLOT_OnKilled, hooks[i]))
                Log("Takedown detection: %s OnKilled hooked (in front of %s)", i ? "AEAICitizenPawn" : "AEAIPawn", who);
        }
    }
    // The impulse hook is installed even when NoHitImpulse=0, so ToggleKey can switch it on in game.
    if ((g_cfg.noImpulse || g_cfg.toggleKey || g_cfg.weight != 100) && !g_impulseTried) {
        g_impulseTried = true;
        DWORD cur = Slot(VT_AIPawn, SLOT_HitImpulse);
        DWORD cur2 = Slot(VT_CitizenPawn, SLOT_HitImpulse);
        if (cur != FN_HitImpulse || cur2 != FN_HitImpulse) {
            Log("Hit impulse slots hold %08lX / %08lX, expected %08lX; NoHitImpulse disabled", cur, cur2, FN_HitImpulse);
        } else if (PatchSlot(VT_AIPawn, SLOT_HitImpulse, reinterpret_cast<void*>(&Hook_HitImpulse)) &&
                   PatchSlot(VT_CitizenPawn, SLOT_HitImpulse, reinterpret_cast<void*>(&Hook_HitImpulse))) {
            Log("NoHitImpulse: AEAIPawn / AEAICitizenPawn hit impulse hooked");
        }
    }
    return true;
}

}  // namespace

BOOL APIENTRY DllMain(HMODULE module, DWORD reason, LPVOID) {
    if (reason != DLL_PROCESS_ATTACH) return TRUE;
    DisableThreadLibraryCalls(module);

    if (!IsGameProcess()) return TRUE;

    InitializeCriticalSection(&g_logLock);
    GetModuleFileNameA(module, g_dir, MAX_PATH);
    if (char* slash = strrchr(g_dir, '\\')) *slash = '\0';
    LoadConfig();
    g_impulseOff = g_cfg.noImpulse;
    if (g_cfg.log) {
        g_log = OpenLog(g_dir, "ConvictionRagdoll");
    }
    g_pid = GetCurrentProcessId();
    g_gameThread = GetCurrentThreadId();
    LogSettings("ConvictionRagdoll 2 loaded");
    if (!Install()) {
        Log("Unsupported game build; nothing was changed");
        return TRUE;
    }
    Log("Hooks installed");
    return TRUE;
}

// Re-reads this mod's INI and applies every setting that can change while the game runs.
// Called by Conviction.Sync on the game thread, outside a running co-op match. Returns 1.
// A changed NoHitImpulse resets the ToggleKey state to the INI value. Log is start-up only.
extern "C" __declspec(dllexport) int __cdecl ConvictionReload() {
    if (!g_dir[0]) return 1;  // not loaded into the game
    bool log = g_cfg.log, noImpulse = g_cfg.noImpulse;
    LoadConfig();
    g_cfg.log = log;
    if (g_cfg.noImpulse != noImpulse) g_impulseOff = g_cfg.noImpulse;
    LogSettings("Settings reloaded (Conviction.Sync)");
    if (g_verified > 0) InstallHooks();
    return 1;
}
