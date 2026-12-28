-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! process_madvise(440): pidfd target selection, caller-memory iovec parsing,
    remote/self DONTDNEED zeroing, non-destructive advice, total-length and
    flags/advice/pidfd/iovec validation. -/

def pmDecodeState (nr pidfd iov iovcnt advice flags : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) pidfd
      |>.set (x 1) iov
      |>.set (x 2) iovcnt
      |>.set (x 3) advice
      |>.set (x 4) flags }

def pmConstCheck : Bool :=
  sysProcessMadvise == 440 && madvNormal == 0 && madvDontneed == 4 &&
  madvWillneed == 16 && madvCold == 20 && madvPageout == 21 &&
  madvCollapse == 25 && madviseMaxLen == 16777216 &&
  decodeSyscall (pmDecodeState 440 3 0x6100 1 madvCold 0) ==
    .processMadvise 3 0x6100 1 madvCold 0

theorem process_madvise_constants_and_decode : pmConstCheck = true := by
  native_decide

def pmPutIov (m : Memory) (addr base len : UInt64) : Memory :=
  (m.write64 addr base).write64 (addr + 8) len

def pmCallerMem : Memory :=
  let m := fdWriteBytesAt Memory.zero 0x7000 [11, 12, 13, 14, 15]
  let m := m.write8 0x7200 0xAA
  let m := pmPutIov m 0x6100 0x7000 0x100
  m

def pmTargetMem : Memory :=
  let m := fdWriteBytesAt Memory.zero 0x7000 [21, 22, 23, 24, 25]
  let m := m.write8 0x7200 0xBB
  m

def pmSetup : ProcessTable :=
  let base : ProcessTable := {}
  let (t1, _) := base.spawn { machine := { cpu := { mem := pmCallerMem } } }
  let (t2, _) := t1.spawn { machine := { cpu := { mem := pmTargetMem } } }
  t2

private def pmMemOf (t : ProcessTable) (pid : UInt64) : Memory :=
  match t.find? pid with
  | some p => p.machine.cpu.mem
  | none => Memory.zero

private def pmBytes (t : ProcessTable) (pid : UInt64) (addr : UInt64) (n : Nat) :
    List UInt8 :=
  (List.range n).map (fun i => (pmMemOf t pid).read8 (addr + UInt64.ofNat i))

private def pmSetMem (t : ProcessTable) (pid : UInt64) (m : Memory) : ProcessTable :=
  match t.find? pid with
  | none => t
  | some p =>
      let p' := { p with machine := { p.machine with cpu := { p.machine.cpu with mem := m } } }
      let entries' := t.entries.map (fun e => if e.1 == pid then (e.1, p') else e)
      { t with entries := entries' }

def pmCheck : Bool :=
  -- Cross-process DONTDNEED zeros target range only.
  let t := pmSetup
  let (t1, pidfd) := t.applySyscall 1 (.pidfdOpen 2 0)
  let (t2, rCross) := t1.applySyscall 1
    (.processMadvise pidfd 0x6100 1 madvDontneed 0)
  let crossOk := pidfd == 3 && rCross == 0x100 &&
    pmBytes t2 2 0x7000 5 == [0, 0, 0, 0, 0] &&
    (pmMemOf t2 2).read8 0x7200 == 0xBB &&
    pmBytes t2 1 0x7000 5 == [11, 12, 13, 14, 15]
  -- Cold advice reports length without changing target memory.
  let tCold := pmSetup
  let (tc1, pidfdC) := tCold.applySyscall 1 (.pidfdOpen 2 0)
  let (tc2, rCold) := tc1.applySyscall 1
    (.processMadvise pidfdC 0x6100 1 madvCold 0)
  let coldOk := rCold == 0x100 &&
    pmBytes tc2 2 0x7000 5 == [21, 22, 23, 24, 25]
  -- Self pidfd target zeroes caller's own range.
  let tSelf := pmSetup
  let (ts1, pidfdS) := tSelf.applySyscall 1 (.pidfdOpen 1 0)
  let (ts2, rSelf) := ts1.applySyscall 1
    (.processMadvise pidfdS 0x6100 1 madvDontneed 0)
  let selfOk := rSelf == 0x100 &&
    pmBytes ts2 1 0x7000 5 == [0, 0, 0, 0, 0] &&
    (pmMemOf ts2 1).read8 0x7200 == 0xAA &&
    pmBytes ts2 2 0x7000 5 == [21, 22, 23, 24, 25]
  -- Error paths.
  let (_, rFlags) := t1.applySyscall 1
    (.processMadvise pidfd 0x6100 1 madvCold 1)
  let (_, rBadAdvice) := t1.applySyscall 1
    (.processMadvise pidfd 0x6100 1 madvFree 0)
  let (_, rBadPidfd) := t1.applySyscall 1
    (.processMadvise 0 0x6100 1 madvCold 0)
  let (_, rIovMax) := t1.applySyscall 1
    (.processMadvise pidfd 0x6100 1025 madvCold 0)
  let (_, rBadPid) := t1.applySyscall 99
    (.processMadvise pidfd 0x6100 1 madvCold 0)
  -- Sum overflow (> 16 MiB cap) returns ENOMEM.
  let mHuge := pmPutIov pmCallerMem 0x6200 0x7000 (madviseMaxLen + 1)
  let tHuge := pmSetMem t1 1 mHuge
  let (_, rHuge) := tHuge.applySyscall 1
    (.processMadvise pidfd 0x6200 1 madvCold 0)
  crossOk && coldOk && selfOk &&
  rFlags == errnoValue einval && rBadAdvice == errnoValue einval &&
  rBadPidfd == errnoValue ebadf && rIovMax == errnoValue einval &&
  rBadPid == errnoValue esrch && rHuge == errnoValue enomem

theorem process_madvise_semantics : pmCheck = true := by
  native_decide
