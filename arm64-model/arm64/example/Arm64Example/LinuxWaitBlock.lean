-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! Blocking wait4 queue, child-exit wakeup and signal interruption. -/

def waitBlockParent : Process :=
  { machine := { cpu := { mem := Memory.zero } } }

def waitBlockSetup : Scheduler × UInt64 × UInt64 :=
  let (s0, parent) := ({} : Scheduler).spawn waitBlockParent
  match s0.table.fork parent with
  | none => (s0, parent, 0)
  | some (t2, child) =>
      ({ s0 with table := t2, ready := [], current := some parent }, parent, child)

def wait4BlocksAndExitWakesCheck : Bool :=
  let (s0, parent, child) := waitBlockSetup
  let (s1, r0) := s0.wait4Current 0xFFFFFFFFFFFFFFFF 0x5000 0 0
  let (s2, woken) := s1.exitGroupPid child 7
  let s3 := s2.pickNext
  r0 == 0 &&
  s1.current.isNone &&
  s1.blockedWait4 == [parent] &&
  s1.table.wait4Waiters.length == 1 &&
  woken == [parent] &&
  s2.blockedWait4 == [] &&
  s2.ready.contains parent &&
  s2.table.wait4Waiters.length == 0 &&
  s3.current == some parent &&
  (s3.table.find? child).isNone &&
  (s3.table.find? parent).map (fun p => p.machine.cpu.getReg (x 0)) == some child &&
  (s3.table.find? parent).map (fun p => p.machine.cpu.mem.read32 0x5000) == some 0x700

theorem wait4_blocks_then_child_exit_wakes_parent :
    wait4BlocksAndExitWakesCheck = true := by
  native_decide

def wait4ThreadGroupWakeCheck : Bool :=
  let (s0, parent) := ({} : Scheduler).spawn waitBlockParent
  match s0.table.fork parent with
  | none => false
  | some (t2, child) =>
      match t2.cloneThread child (cloneVm ||| cloneThread) 0x7FFF_E000 0 0 0 with
      | none => false
      | some (t3, tid2) =>
          let sInit : Scheduler :=
            { s0 with table := t3, ready := [], current := some parent }
          let (s1, r0) := sInit.wait4Current 0xFFFFFFFFFFFFFFFF 0x5000 0 0
          let (s2, w1) := s1.exitThreadPid child child 9
          let (s3, w2) := s2.exitThreadPid child tid2 0
          let s4 := s3.pickNext
          r0 == 0 &&
          s1.blockedWait4 == [parent] &&
          w1 == [] &&
          s2.blockedWait4 == [parent] &&
          s2.table.wait4Waiters.length == 1 &&
          (s2.table.find? child).map (fun p => p.mainExited) == some true &&
          (s2.table.find? child).map (fun p => p.exitCode) == some none &&
          (s2.table.find? child).map (fun p => p.threads.length) == some 1 &&
          w2 == [parent] &&
          s3.blockedWait4 == [] &&
          s3.ready.contains parent &&
          s4.current == some parent &&
          (s3.table.find? child).isNone &&
          (s3.table.find? parent).map (fun p => p.machine.cpu.getReg (x 0)) == some child &&
          (s3.table.find? parent).map (fun p => p.machine.cpu.mem.read32 0x5000) == some 0x900

theorem wait4_waits_for_last_thread_exit_notification :
    wait4ThreadGroupWakeCheck = true := by
  native_decide

def wait4SignalInterruptCheck : Bool :=
  let (s0, parent, child) := waitBlockSetup
  let (s1, r0) := s0.wait4Current 0xFFFFFFFFFFFFFFFF 0x5000 0 0
  let sSig : Scheduler :=
    { s1 with table := s1.table.deliverSignal parent 15 }
  let (s2, woken) := sSig.wakeWait4
  let s3 := s2.pickNext
  r0 == 0 &&
  woken == [parent] &&
  s2.blockedWait4 == [] &&
  s2.ready.contains parent &&
  s2.table.wait4Waiters.length == 0 &&
  s3.current == some parent &&
  (s2.table.find? parent).map (fun p => p.machine.cpu.getReg (x 0)) == some (errnoValue eintr) &&
  (s2.table.find? parent).map (fun p => p.signals.pending &&& sigBit 15) == some (sigBit 15) &&
  (s2.table.find? child).isSome

theorem wait4_blocked_interrupted_by_signal_returns_eintr :
    wait4SignalInterruptCheck = true := by
  native_decide

def wait4PendingSignalImmediateCheck : Bool :=
  let (s0, parent, child) := waitBlockSetup
  let sSig : Scheduler :=
    { s0 with table := s0.table.deliverSignal parent 15 }
  let (s1, r) := sSig.wait4Current 0xFFFFFFFFFFFFFFFF 0x5000 0 0
  r == errnoValue eintr &&
  s1.current == some parent &&
  s1.table.wait4Waiters.length == 0 &&
  (s1.table.find? child).isSome &&
  (s1.table.find? parent).map (fun p => p.signals.pending &&& sigBit 15) == some (sigBit 15)

theorem wait4_with_pending_signal_returns_eintr_without_blocking :
    wait4PendingSignalImmediateCheck = true := by
  native_decide

def wait4MaskedSignalCheck : Bool :=
  let (s0, parent, child) := waitBlockSetup
  let (s1, r0) := s0.wait4Current 0xFFFFFFFFFFFFFFFF 0x5000 0 0
  let tSig := s1.table.deliverSignal parent 15
  let tBlocked :=
    { tSig with entries := tSig.entries.map (fun e =>
        if e.1 == parent then
          (e.1, { e.2 with signals := { e.2.signals with
              blocked := e.2.signals.blocked ||| sigBit 15 } })
        else e) }
  let sSig : Scheduler := { s1 with table := tBlocked }
  let (s2, woken) := sSig.wakeWait4
  r0 == 0 && woken == [] &&
  s2.blockedWait4 == [parent] &&
  s2.table.wait4Waiters.length == 1 &&
  (s2.table.find? child).isSome

theorem wait4_blocked_signal_masked_does_not_interrupt :
    wait4MaskedSignalCheck = true := by
  native_decide
