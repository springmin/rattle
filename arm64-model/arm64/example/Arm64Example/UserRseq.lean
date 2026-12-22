-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! Linux robust-list and rseq registration syscalls:
    set_robust_list(99), get_robust_list(100) and rseq(293). -/

def robDecodeState (nr a0 a1 a2 a3 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3 }

theorem robust_rseq_constants_and_decode :
    sysSetRobustList = 99 ∧ sysGetRobustList = 100 ∧ sysRseq = 293 ∧
    robustListHeadSize = 24 ∧ rseqAreaSize = 32 ∧
    rseqFlagUnregister = 1 ∧ rseqSig = 0x53053053 ∧ ebusy = 16 ∧
    decodeSyscall (robDecodeState 99 0x7000 24 0 0) = .setRobustList 0x7000 24 ∧
    decodeSyscall (robDecodeState 100 0 0x8000 0x8008 0) =
      .getRobustList 0 0x8000 0x8008 ∧
    decodeSyscall (robDecodeState 293 0x9000 32 0 0x53053053) =
      .rseq 0x9000 32 0 0x53053053 := by
  decide +kernel

def robProcess : Process :=
  { pid := 5, tid := 5, machine := { cpu := { mem := Memory.zero } } }

theorem robust_set_get_same_process :
    let (p1, r1) := robProcess.applySyscall (.setRobustList 0x7000 24)
    let (p2, r2) := p1.applySyscall (.setRobustList 0x7100 16)
    let (p3, r3) := p1.applySyscall (.getRobustList 0 0x8000 0x8008)
    let (_, r4) := p1.applySyscall (.getRobustList 0 0 0x8008)
    let (_, r5) := p1.applySyscall (.getRobustList 99 0x8000 0x8008)
    r1 = 0 ∧ p1.robustListHead = 0x7000 ∧ p1.robustListLen = 24 ∧
    r2 = errnoValue einval ∧ p2.robustListHead = 0x7000 ∧
    r3 = 0 ∧ p3.machine.cpu.mem.read64 0x8000 = 0x7000 ∧
    p3.machine.cpu.mem.read64 0x8008 = 24 ∧
    r4 = errnoValue efault ∧ r5 = errnoValue esrch := by
  decide +kernel

theorem rseq_register_busy_unregister :
    let (p0, _) := robProcess.applySyscall (.rseq 0x9000 32 0 0x53053053)
    let (p1, r1) := p0.applySyscall (.rseq 0x9040 32 0 0x53053053)
    let (p2, r2) := p0.applySyscall (.rseq 0x9040 32 rseqFlagUnregister 0)
    let (p3, r3) := p0.applySyscall (.rseq 0x9000 32 rseqFlagUnregister 0)
    let (_, r4) := p3.applySyscall (.rseq 0x9000 32 rseqFlagUnregister 0)
    p0.rseqArea = 0x9000 ∧ p0.rseqLen = 32 ∧ p0.rseqSig = 0x53053053 ∧
    r1 = errnoValue ebusy ∧ p1.rseqArea = 0x9000 ∧
    r2 = errnoValue einval ∧ p2.rseqArea = 0x9000 ∧
    r3 = 0 ∧ p3.rseqArea = 0 ∧ p3.rseqLen = 0 ∧ p3.rseqSig = 0 ∧
    r4 = errnoValue einval := by
  decide +kernel

theorem rseq_validation :
    let (_, rLen) := robProcess.applySyscall (.rseq 0x9000 20 0 0)
    let (_, rZero) := robProcess.applySyscall (.rseq 0 32 0 0)
    let (_, rAlign) := robProcess.applySyscall (.rseq 0x9010 32 0 0)
    let (_, rFlags) := robProcess.applySyscall (.rseq 0x9000 32 2 0)
    let (_, rUnreg) := robProcess.applySyscall (.rseq 0x9000 32 rseqFlagUnregister 0)
    rLen = errnoValue einval ∧ rZero = errnoValue einval ∧
    rAlign = errnoValue einval ∧ rFlags = errnoValue einval ∧
    rUnreg = errnoValue einval := by
  decide +kernel

def robustCrossProcessCheck : Bool :=
  let (t1, parent) := ({} : ProcessTable).spawn robProcess
  match t1.fork parent with
  | none => false
  | some (t2, child) =>
      let (t3, r1) := t2.applySyscall child (.setRobustList 0x7100 24)
      let (t4, r2) := t3.applySyscall parent (.getRobustList child 0x8000 0x8008)
      let (_, r3) := t3.applySyscall parent (.getRobustList 12345 0x8000 0x8008)
      r1 == 0 && r2 == 0 && r3 == errnoValue esrch &&
      (t4.find? child).map (fun p => p.robustListHead) == some 0x7100 &&
      (t4.find? parent).map (fun p => p.machine.cpu.mem.read64 0x8000) == some 0x7100 &&
      (t4.find? parent).map (fun p => p.machine.cpu.mem.read64 0x8008) == some 24

theorem get_robust_list_cross_process :
    robustCrossProcessCheck = true := by
  native_decide
