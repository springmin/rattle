-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! Linux wait4 process-group filtering, broadcast kill(-pgid), and SA_RESTART wait4 semantics. -/

theorem wait4_pid_filter_matrix :
    waitPidMatches 5 0 7 5 = true ∧
    waitPidMatches 5 0 7 6 = false ∧
    waitPidMatches 5 0xFFFFFFFFFFFFFFFF 7 9 = true ∧
    waitPidMatches 5 (0 - 7) 7 7 = true ∧
    waitPidMatches 5 (0 - 7) 7 5 = false ∧
    waitPidMatches 5 7 7 1 = true ∧
    waitPidMatches 5 7 8 1 = false := by
  decide +kernel

def waitGroupParent : Process :=
  { pid := 1, tid := 1, pgid := 1, sid := 1,
    machine := { cpu := { mem := Memory.zero } } }

def waitGroupChildA : Process :=
  { pid := 2, tid := 2, parentPid := 1, pgid := 1, sid := 1, exitCode := some 10 }

def waitGroupChildB : Process :=
  { pid := 3, tid := 3, parentPid := 1, pgid := 2, sid := 1, exitCode := some 20 }

def wait4GroupFilterCheck : Bool :=
  let t : ProcessTable :=
    { nextPid := 4, nextTid := 4,
      entries := [(1, waitGroupParent), (2, waitGroupChildA), (3, waitGroupChildB)] }
  let (t1, r1) := t.wait4 1 (0 - 2) 0x5000 0 0
  let (t2, r2) := t1.wait4 1 0 0x5010 0 0
  let (t3, r3) := t2.wait4 1 0xFFFFFFFFFFFFFFFF 0x5020 waitNohang 0
  let (_, rMissing) := t.wait4 1 (0 - 9) 0x5030 waitNohang 0
  r1 == 3 &&
  r2 == 2 &&
  r3 == errnoValue echild &&
  rMissing == errnoValue echild &&
  (t1.find? 2).isSome &&
  (t2.find? 3).isNone &&
  (t2.find? 2).isNone &&
  (t2.find? 1).isSome &&
  (t1.find? 1).map (fun p => p.machine.cpu.mem.read32 0x5000) == some 0x1400 &&
  (t2.find? 1).map (fun p => p.machine.cpu.mem.read32 0x5010) == some 0x0a00

theorem wait4_negative_pid_and_zero_pid_filters :
    wait4GroupFilterCheck = true := by
  native_decide

def killGroupTable : ProcessTable :=
  { nextPid := 5, nextTid := 5,
    entries := [
      (1, { pid := 1, tid := 1, pgid := 1, sid := 1 }),
      (2, { pid := 2, tid := 2, parentPid := 1, pgid := 2, sid := 1 }),
      (3, { pid := 3, tid := 3, parentPid := 1, pgid := 2, sid := 1 }),
      (4, { pid := 4, tid := 4, parentPid := 1, pgid := 3, sid := 1 }) ] }

def killGroupBroadcastCheck : Bool :=
  let (t1, r1) := killGroupTable.killSignal 1 (0 - 2) 10
  let (t2, rMissing) := t1.killSignal 1 (0 - 9) 10
  let (tZero, rZero) := killGroupTable.killSignal 1 2 0
  let (tSelf, rSelf) := killGroupTable.killSignal 1 0 12
  r1 == 0 &&
  t1.hasPendingSignal 2 10 &&
  t1.hasPendingSignal 3 10 &&
  !t1.hasPendingSignal 1 10 &&
  !t1.hasPendingSignal 4 10 &&
  rMissing == errnoValue esrch &&
  rZero == 0 && !tZero.hasPendingSignal 2 10 &&
  rSelf == 0 &&
  tSelf.hasPendingSignal 1 12 &&
  !tSelf.hasPendingSignal 2 12 &&
  !tSelf.hasPendingSignal 3 12 &&
  !tSelf.hasPendingSignal 4 12

theorem kill_negative_pid_broadcasts_to_process_group :
    killGroupBroadcastCheck = true := by
  native_decide

def waitParentWithRestart : Process :=
  ({ pid := 1, tid := 1, pgid := 1, sid := 1,
     machine := { cpu := { mem := Memory.zero } } } : Process).installSigaction
    10 { handler := 0x4000, flags := saRestart }

def waitParentWithoutRestart : Process :=
  ({ pid := 1, tid := 1, pgid := 1, sid := 1,
     machine := { cpu := { mem := Memory.zero } } } : Process).installSigaction
    10 { handler := 0x4000, flags := 0 }

def wait4RestartPureCheck : Bool :=
  let (s0, parent) := ({} : Scheduler).spawn waitParentWithRestart
  match s0.table.fork parent with
  | none => false
  | some (t2, child) =>
      let s1 := { s0 with table := t2, ready := [], current := some parent }
      let (s2, r0) := s1.wait4Current 0xFFFFFFFFFFFFFFFF 0x5000 0 0
      let sSig := { s2 with table := s2.table.deliverSignal parent 10 }
      let (s3, woken1) := sSig.wakeWait4
      let (s4, woken2) := s3.exitGroupPid child 7
      r0 == 0 &&
      s2.blockedWait4 == [parent] &&
      woken1 == [] &&
      s3.blockedWait4 == [parent] &&
      s3.table.wait4Waiters.length == 1 &&
      woken2 == [parent] &&
      s4.blockedWait4 == [] &&
      s4.table.wait4Waiters.length == 0 &&
      (s4.table.find? child).isNone &&
      (s4.table.find? parent).map (fun p => p.machine.cpu.getReg (x 0)) == some child &&
      (s4.table.find? parent).map (fun p => p.machine.cpu.mem.read32 0x5000) == some 0x700

theorem wait4_sa_restart_keeps_waiter_until_child_exit :
    wait4RestartPureCheck = true := by
  native_decide

def wait4NoRestartPureCheck : Bool :=
  let (s0, parent) := ({} : Scheduler).spawn waitParentWithoutRestart
  match s0.table.fork parent with
  | none => false
  | some (t2, child) =>
      let s1 := { s0 with table := t2, ready := [], current := some parent }
      let (s2, r0) := s1.wait4Current 0xFFFFFFFFFFFFFFFF 0x5000 0 0
      let sSig := { s2 with table := s2.table.deliverSignal parent 10 }
      let (s3, woken) := sSig.wakeWait4
      r0 == 0 &&
      s2.blockedWait4 == [parent] &&
      woken == [parent] &&
      s3.blockedWait4 == [] &&
      s3.table.wait4Waiters.length == 0 &&
      (s3.table.find? child).isSome &&
      (s3.table.find? parent).map (fun p => p.machine.cpu.getReg (x 0)) == some (errnoValue eintr)

theorem wait4_handler_without_restart_returns_eintr :
    wait4NoRestartPureCheck = true := by
  native_decide

def wait4PendingRestartCheck : Bool :=
  let (s0, parent) := ({} : Scheduler).spawn waitParentWithRestart
  match s0.table.fork parent with
  | none => false
  | some (t2, child) =>
      let tSig := t2.deliverSignal parent 10
      let s1 := { s0 with table := tSig, ready := [], current := some parent }
      let (s2, r) := s1.wait4Current 0xFFFFFFFFFFFFFFFF 0x5000 0 0
      r == 0 &&
      s2.blockedWait4 == [parent] &&
      s2.table.wait4Waiters.length == 1 &&
      (s2.table.find? child).isSome

theorem wait4_pending_signal_with_sa_restart_blocks :
    wait4PendingRestartCheck = true := by
  native_decide
