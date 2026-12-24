-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! CPU affinity and locality syscalls: `sched_setaffinity(122)`,
    `sched_getaffinity(123)` (8-byte raw cpumask return, size/alignment
    validation and caller-memory output), `sched_yield(124)` and
    `getcpu(168)` (single modeled CPU/node 0, NULL pointer tolerance). -/

def affDecodeState (nr a0 a1 a2 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2 }

def affConstCheck : Bool :=
  sysSchedSetaffinity == 122 && sysSchedGetaffinity == 123 &&
  sysSchedYield == 124 && sysGetcpu == 168 &&
  affinityMaskBytes == 8 && affinityActiveMask == 1 &&
  affinityCpuId == 0 && affinityNodeId == 0 &&
  decodeSyscall (affDecodeState 122 0 128 0x7000) == .schedSetaffinity 0 128 0x7000 &&
  decodeSyscall (affDecodeState 123 0 128 0x7000) == .schedGetaffinity 0 128 0x7000 &&
  decodeSyscall (affDecodeState 124 0 0 0) == .schedYield &&
  decodeSyscall (affDecodeState 168 0x7100 0x7104 0) == .getcpu 0x7100 0x7104 0

theorem affinity_constants_and_decode : affConstCheck = true := by
  native_decide

private def affGetBuf : UInt64 := 0x7000
private def affMaskOne : UInt64 := 0x7100
private def affMaskThree : UInt64 := 0x7110
private def affMaskZero : UInt64 := 0x7120
private def affCpuPtr : UInt64 := 0x7200
private def affNodePtr : UInt64 := 0x7204
private def affOnlyNode : UInt64 := 0x720C

private def affInitialMemory : Memory :=
  let m := Memory.zero
  let m := m.write64 affGetBuf 0xAAAAAAAAAAAAAAAA
  let m := m.write64 (affGetBuf + 8) 0xBBBBBBBBBBBBBBBB
  let m := m.write64 affMaskOne 1
  let m := m.write64 affMaskThree 3
  let m := m.write64 affMaskZero 0
  let m := m.write32 affCpuPtr 0xFFFFFFFF
  let m := m.write32 affNodePtr 0xFFFFFFFF
  m.write32 affOnlyNode 0xFFFFFFFF

def affSetup : ProcessTable :=
  let (t, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := affInitialMemory } } }
  t

def affCheck : Bool :=
  let t := affSetup
  let (_, rGetNull) := t.applySyscall 1 (.schedGetaffinity 0 128 0)
  let (_, rGetShort) := t.applySyscall 1 (.schedGetaffinity 0 4 affGetBuf)
  let (_, rGetUnaligned) := t.applySyscall 1 (.schedGetaffinity 0 12 affGetBuf)
  let (_, rGetBadPid) := t.applySyscall 1 (.schedGetaffinity 999999 128 affGetBuf)
  let (tGet, rGet) := t.applySyscall 1 (.schedGetaffinity 0 128 affGetBuf)
  let (_, rSetBadPid) := tGet.applySyscall 1 (.schedSetaffinity 999999 128 affMaskOne)
  let (_, rSetShort) := tGet.applySyscall 1 (.schedSetaffinity 0 4 affMaskOne)
  let (_, rSetNull) := tGet.applySyscall 1 (.schedSetaffinity 0 128 0)
  let (_, rSetZero) := tGet.applySyscall 1 (.schedSetaffinity 0 128 affMaskZero)
  let (tSet3, rSet3) := tGet.applySyscall 1 (.schedSetaffinity 0 128 affMaskThree)
  let (tYield, rYield) := tSet3.applySyscall 1 (.schedYield)
  let (tCpu, rCpu) := tYield.applySyscall 1 (.getcpu affCpuPtr affNodePtr 0)
  let (tCpuNode, rCpuNode) := tCpu.applySyscall 1 (.getcpu 0 affOnlyNode 0)
  match tGet.find? 1, tSet3.find? 1, tSet3.fork 1, tCpuNode.find? 1 with
  | some pGet, some pSet, some (tFork, childPid), some pCpu =>
      let mGet := pGet.machine.cpu.mem
      let (tChild, rChildSet) := tFork.applySyscall 1
        (.schedSetaffinity childPid 128 affMaskOne)
      let (tChildGet, rChildGet) := tChild.applySyscall 1
        (.schedGetaffinity childPid 16 affGetBuf)
      let mCpu := pCpu.machine.cpu.mem
      rGetNull == errnoValue efault && rGetShort == errnoValue einval &&
      rGetUnaligned == errnoValue einval && rGetBadPid == errnoValue esrch &&
      rGet == UInt64.ofNat affinityMaskBytes &&
      mGet.read64 affGetBuf == affinityActiveMask &&
      mGet.read64 (affGetBuf + 8) == 0xBBBBBBBBBBBBBBBB &&
      rSetBadPid == errnoValue esrch && rSetShort == errnoValue einval &&
      rSetNull == errnoValue efault && rSetZero == errnoValue einval &&
      rSet3 == 0 && pSet.cpuAffinity == 3 &&
      rYield == 0 &&
      rCpu == 0 && mCpu.read32 affCpuPtr == 0 && mCpu.read32 affNodePtr == 0 &&
      rCpuNode == 0 && mCpu.read32 affOnlyNode == 0 &&
      childPid == 2 &&
      ((tFork.find? childPid).map (fun q => q.cpuAffinity) == some 3) &&
      ((tFork.find? 1).map (fun q => q.cpuAffinity) == some 3) &&
      rChildSet == 0 && rChildGet == UInt64.ofNat affinityMaskBytes &&
      ((tChildGet.find? childPid).map (fun q => q.cpuAffinity) == some 1) &&
      ((tChildGet.find? 1).map (fun q => q.cpuAffinity) == some 3) &&
      match tChildGet.find? 1 with
      | some caller =>
          caller.machine.cpu.mem.read64 affGetBuf == affinityActiveMask &&
          caller.machine.cpu.mem.read64 (affGetBuf + 8) == 0xBBBBBBBBBBBBBBBB
      | none => false
  | _, _, _, _ => false

theorem affinity_getcpu_semantics : affCheck = true := by
  native_decide
