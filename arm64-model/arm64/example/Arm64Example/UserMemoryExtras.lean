-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! Memory-management ABI extras: process_mrelease(448), set_mempolicy_home_node(450),
    cachestat(451) and map_shadow_stack(453) validation and state transitions. -/

def mxDecodeState (nr a0 a1 a2 a3 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3 }

def mxConstCheck : Bool :=
  sysProcessMrelease == 448 && sysSetMempolicyHomeNode == 450 &&
  sysCachestat == 451 && sysMapShadowStack == 453 &&
  mempolicyMaxNode == 64 && cachestatPageSize == 4096 &&
  cachestatRangeSize == 16 && cachestatSize == 40 &&
  shadowStackSetToken == 1 && shadowStackSetMarker == 2 &&
  shadowStackSupportedFlagsMask == 3 &&
  decodeSyscall (mxDecodeState 448 3 0 0 0) == .processMrelease 3 0 &&
  decodeSyscall (mxDecodeState 450 0x1000 0x2000 3 0) ==
    .setMempolicyHomeNode 0x1000 0x2000 3 0 &&
  decodeSyscall (mxDecodeState 451 3 0x7000 0x7100 0) ==
    .cachestat 3 0x7000 0x7100 0 &&
  decodeSyscall (mxDecodeState 453 0x20000000 0x1000 1 0) ==
    .mapShadowStack 0x20000000 0x1000 1

theorem memory_extras_constants_and_decode : mxConstCheck = true := by
  native_decide

def mxPutCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

def mxMemory : Memory :=
  let m := mxPutCStr Memory.zero 0x6000 "cachefile"
  let m := (m.write64 0x7000 0).write64 0x7008 4096
  let m := (m.write64 0x7010 4096).write64 0x7018 8192
  let m := (m.write64 0x7020 16384).write64 0x7028 4096
  let m := (m.write64 0x7030 1).write64 0x7038 4096
  let m := (m.write64 0x7040 0).write64 0x7048 0
  m |> fun mm => (mm.write64 0x7050 0xFFFFFFFFFFFFF000).write64 0x7058 0x2000

def mxMem (t : ProcessTable) : Memory :=
  match t.find? 1 with
  | some p => p.machine.cpu.mem
  | none => Memory.zero

def mxCheck : Bool :=
  let (t0, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := mxMemory } } }
  -- process_mrelease: exited target, live self, missing target/fd/flags.
  let (tChild, pid2) := t0.spawn { parentPid := 1 }
  let entriesExited := tChild.entries.map (fun e =>
    if e.1 == pid2 then (e.1, { e.2 with exitCode := some 0 }) else e)
  let tExited := { tChild with entries := entriesExited }
  let (tFd2, rOpen2) := tExited.applySyscall 1 (.pidfdOpen pid2 0)
  let (tFd1, rOpen1) := tFd2.applySyscall 1 (.pidfdOpen 1 0)
  let (tRel, rRel) := tFd1.applySyscall 1 (.processMrelease 3 0)
  let relOk := rOpen2 == 3 && rOpen1 == 4 && rRel == 0 &&
    (match tRel.find? pid2 with
     | some p => p.memReleased
     | none => false) &&
    (match tRel.find? 1 with
     | some p => !p.memReleased
     | none => false)
  let (_, rRelAgain) := tRel.applySyscall 1 (.processMrelease 3 0)
  let (_, rRelSelf) := tFd1.applySyscall 1 (.processMrelease 4 0)
  let (_, rRelBadFlags) := tFd1.applySyscall 1 (.processMrelease 3 1)
  let (_, rRelWrongFd) := tFd1.applySyscall 1 (.processMrelease 0 0)
  let (_, rRelMissingFd) := tFd1.applySyscall 1 (.processMrelease 99 0)
  let tNoTarget := { tFd1 with entries := tFd1.entries.filter (fun e => e.1 != pid2) }
  let (_, rRelNoTarget) := tNoTarget.applySyscall 1 (.processMrelease 3 0)
  let mrelOk := rRelAgain == 0 && rRelSelf == errnoValue einval &&
    rRelBadFlags == errnoValue einval &&
    rRelWrongFd == errnoValue ebadf &&
    rRelMissingFd == errnoValue ebadf &&
    rRelNoTarget == errnoValue esrch
  -- set_mempolicy_home_node
  let (tPol, rPol) := t0.applySyscall 1
    (.setMempolicyHomeNode 0x1000 0x2000 3 0)
  let polOk := rPol == 0 &&
    (match tPol.find? 1 with
     | some p => p.mempolicyStart == 0x1000 && p.mempolicyLen == 0x2000 &&
         p.mempolicyHomeNode == 3
     | none => false)
  let (_, rPolBadFlags) := t0.applySyscall 1
    (.setMempolicyHomeNode 0x1000 0x2000 3 1)
  let (_, rPolBadStart) := t0.applySyscall 1
    (.setMempolicyHomeNode 0x1001 0x2000 3 0)
  let (_, rPolZeroLen) := t0.applySyscall 1
    (.setMempolicyHomeNode 0x1000 0 3 0)
  let (_, rPolBadNode) := t0.applySyscall 1
    (.setMempolicyHomeNode 0x1000 0x2000 64 0)
  let (_, rPolOverflow) := t0.applySyscall 1
    (.setMempolicyHomeNode 0xFFFFFFFFFFFFF000 0x2000 3 0)
  let policyErrors := rPolBadFlags == errnoValue einval &&
    rPolBadStart == errnoValue einval &&
    rPolZeroLen == errnoValue einval &&
    rPolBadNode == errnoValue einval &&
    rPolOverflow == errnoValue einval
  -- create a 10000-byte file on fd3 for cachestat
  let (tFile0, rOpenFile) := t0.applySyscall 1
    (.openat atFdcwd 0x6000 (oCreat ||| oRdwr) 420)
  let (tFile, rWrite) := tFile0.applySyscall 1 (.write 3 0x8000 10000)
  let (tCache, rCache) := tFile.applySyscall 1
    (.cachestat 3 0x7000 0x7100 0)
  let mCache := mxMem tCache
  let cacheOk := rOpenFile == 3 && rWrite == 10000 && rCache == 0 &&
    mCache.read64 0x7100 == 1 && mCache.read64 0x7108 == 0 &&
    mCache.read64 0x7110 == 0 && mCache.read64 0x7118 == 0 &&
    mCache.read64 0x7120 == 0
  let (tCache2, rCache2) := tFile.applySyscall 1
    (.cachestat 3 0x7010 0x7100 0)
  let cache2Ok := rCache2 == 0 && (mxMem tCache2).read64 0x7100 == 2
  let (tCacheDead, rCacheDead) := tFile.applySyscall 1
    (.cachestat 3 0x7020 0x7100 0)
  let cacheDeadOk := rCacheDead == 0 && (mxMem tCacheDead).read64 0x7100 == 0
  let (_, rCacheMisaligned) := tFile.applySyscall 1
    (.cachestat 3 0x7030 0x7100 0)
  let (_, rCacheZeroLen) := tFile.applySyscall 1
    (.cachestat 3 0x7040 0x7100 0)
  let (_, rCacheOverflow) := tFile.applySyscall 1
    (.cachestat 3 0x7050 0x7100 0)
  let (_, rCacheNullRange) := tFile.applySyscall 1
    (.cachestat 3 0 0x7100 0)
  let (_, rCacheNullStat) := tFile.applySyscall 1
    (.cachestat 3 0x7000 0 0)
  let (_, rCacheBadFlags) := tFile.applySyscall 1
    (.cachestat 3 0x7000 0x7100 1)
  let (_, rCacheBadFd) := tFile.applySyscall 1
    (.cachestat 0 0x7000 0x7100 0)
  let (_, rCacheMissingFd) := tFile.applySyscall 1
    (.cachestat 99 0x7000 0x7100 0)
  let cacheErrors := rCacheMisaligned == errnoValue einval &&
    rCacheZeroLen == errnoValue einval &&
    rCacheOverflow == errnoValue einval &&
    rCacheNullRange == errnoValue efault &&
    rCacheNullStat == errnoValue efault &&
    rCacheBadFlags == errnoValue einval &&
    rCacheBadFd == errnoValue ebadf &&
    rCacheMissingFd == errnoValue ebadf
  -- map_shadow_stack
  let (tSs, rSs) := t0.applySyscall 1 (.mapShadowStack 0 4096 0)
  let ssOk := rSs == 0x20000000 &&
    (match tSs.find? 1 with | some p => p.mmapNext == 0x20001000 | none => false)
  let (tSsHint, rSsHint) := t0.applySyscall 1
    (.mapShadowStack 0x30000000 8192 1)
  let ssHintOk := rSsHint == 0x30000000 &&
    (match tSsHint.find? 1 with | some p => p.mmapNext == 0x30002000 | none => false)
  let (tSsBoth, rSsBoth) := t0.applySyscall 1
    (.mapShadowStack 0 4096 3)
  let ssBothOk := rSsBoth == 0x20000000 &&
    (match tSsBoth.find? 1 with | some p => p.mmapNext == 0x20001000 | none => false)
  let (_, rSsBadFlags) := t0.applySyscall 1 (.mapShadowStack 0 4096 4)
  let (_, rSsZeroSize) := t0.applySyscall 1 (.mapShadowStack 0 0 0)
  let (_, rSsBadSize) := t0.applySyscall 1 (.mapShadowStack 0 4097 0)
  let (_, rSsBadAddr) := t0.applySyscall 1 (.mapShadowStack 1 4096 0)
  let (_, rSsOverflow) := t0.applySyscall 1
    (.mapShadowStack 0xFFFFFFFFFFFFF000 0x2000 0)
  let ssErrors := rSsBadFlags == errnoValue einval &&
    rSsZeroSize == errnoValue einval &&
    rSsBadSize == errnoValue einval &&
    rSsBadAddr == errnoValue einval &&
    rSsOverflow == errnoValue enomem
  relOk && mrelOk && polOk && policyErrors &&
  cacheOk && cache2Ok && cacheDeadOk && cacheErrors &&
  ssOk && ssHintOk && ssBothOk && ssErrors

theorem memory_extras_semantics : mxCheck = true := by
  native_decide
