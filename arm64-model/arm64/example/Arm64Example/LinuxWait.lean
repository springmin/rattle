-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! Linux wait4 child reaping, wait status encoding and thread-group exit. -/

theorem wait_status_values :
    waitStatusOfExit 0 = 0 ∧
    waitStatusOfExit 7 = 0x700 ∧
    waitStatusOfExit 0x123 = 0x2300 := by
  decide +kernel

def wait4DecodeState : State :=
  { regs := RegFile.zero.set (x 8) 260 |>.set (x 0) 2 |>.set (x 1) 0x5000
      |>.set (x 2) 1 |>.set (x 3) 0x6000 }

theorem decode_wait4 :
    decodeSyscall wait4DecodeState = .wait4 2 0x5000 1 0x6000 := by
  decide +kernel

def waitParentProcess : Process :=
  { machine := { cpu := { mem := Memory.zero.write64 0x6000 0xFFFFFFFFFFFFFFFF } } }

def wait4ReapCheck : Bool :=
  let (t1, parent) := ({} : ProcessTable).spawn waitParentProcess
  match t1.fork parent with
  | none => false
  | some (t2, child) =>
      let t3 := t2.exitGroup child 7
      let (t4, r) := t3.wait4 parent 0xFFFFFFFFFFFFFFFF 0x5000 0 0x6000
      r == child &&
      (t4.find? child).isNone &&
      (t4.find? parent).map (fun p => p.machine.cpu.mem.read32 0x5000) == some 0x700 &&
      (t4.find? parent).map (fun p => p.machine.cpu.mem.read64 0x6000) == some 0 &&
      t4.entries.length == 1

theorem wait4_reaps_exited_child_and_encodes_status : wait4ReapCheck = true := by
  native_decide

def wait4NohangCheck : Bool :=
  let (t1, parent) := ({} : ProcessTable).spawn waitParentProcess
  match t1.fork parent with
  | none => false
  | some (t2, child) =>
      let t3 := t2.exitGroup child 5
      let (t4, r0) := t2.wait4 parent 0xFFFFFFFFFFFFFFFF 0x5000 waitNohang 0
      let (t5, r1) := t3.wait4 parent 0xFFFFFFFFFFFFFFFF 0x5000 waitNohang 0
      r0 == 0 && (t4.find? child).isSome &&
      r1 == child && (t5.find? child).isNone

theorem wait4_wnohang_returns_zero_until_exit : wait4NohangCheck = true := by
  native_decide

def wait4NoChildCheck : Bool :=
  let (t1, parent) := ({} : ProcessTable).spawn waitParentProcess
  let (t2, r) := t1.wait4 parent 0xFFFFFFFFFFFFFFFF 0x5000 0 0
  r == errnoValue echild && (t2.find? parent).isSome

theorem wait4_no_child_returns_echild : wait4NoChildCheck = true := by
  native_decide

def wait4ThreadGroupCheck : Bool :=
  let (t1, parent) := ({} : ProcessTable).spawn waitParentProcess
  match t1.fork parent with
  | none => false
  | some (t2, child) =>
      match t2.cloneThread child (cloneVm ||| cloneThread) 0x7FFF_E000 0 0 0 with
      | none => false
      | some (t3, tid2) =>
          let t4 := t3.exitThread child child 9
          let (t5, r0) := t4.wait4 parent 0xFFFFFFFFFFFFFFFF 0x5000 waitNohang 0
          let t6 := t4.exitThread child tid2 0
          let (t7, r1) := t6.wait4 parent 0xFFFFFFFFFFFFFFFF 0x5100 0 0
          r0 == 0 &&
          (t4.find? child).map (fun p => p.exitCode) == some none &&
          (t4.find? child).map (fun p => p.mainExited) == some true &&
          (t4.find? child).map (fun p => p.threads.length) == some 1 &&
          (t6.find? child).map (fun p => p.exitCode) == some (some 9) &&
          (t6.find? child).map (fun p => p.threads.length) == some 0 &&
          r1 == child &&
          (t7.find? parent).map (fun p => p.machine.cpu.mem.read32 0x5100) == some 0x900 &&
          (t7.find? child).isNone

theorem wait4_thread_group_zombie_waits_for_last_thread :
    wait4ThreadGroupCheck = true := by
  native_decide

def wait4ExitGroupClearsThreadsCheck : Bool :=
  let (t1, parent) := ({} : ProcessTable).spawn waitParentProcess
  match t1.fork parent with
  | none => false
  | some (t2, child) =>
      match t2.cloneThread child (cloneVm ||| cloneThread) 0x7FFF_E000 0 0 0 with
      | none => false
      | some (t3, _) =>
          let t4 := t3.exitGroup child 11
          let (t5, r) := t4.wait4 parent 0xFFFFFFFFFFFFFFFF 0x5200 0 0
          (t4.find? child).map (fun p => p.threads.length) == some 0 &&
          (t4.find? child).map (fun p => p.exitCode) == some (some 11) &&
          r == child &&
          (t5.find? parent).map (fun p => p.machine.cpu.mem.read32 0x5200) == some 0xB00

theorem exit_group_terminates_all_threads_and_notifies_wait4 :
    wait4ExitGroupClearsThreadsCheck = true := by
  native_decide

def wait4SchedulerCheck : Bool :=
  let (s1, parent) := ({} : Scheduler).spawn waitParentProcess
  match s1.table.fork parent with
  | none => false
  | some (t2, child) =>
      let t3 := t2.exitGroup child 5
      let s2 : Scheduler := { s1 with table := t3, ready := [parent], current := some parent }
      let (s3, r) := s2.wait4Current 0xFFFFFFFFFFFFFFFF 0x5400 0 0
      r == child &&
      (s3.table.find? child).isNone &&
      (s3.table.find? parent).map (fun p => p.machine.cpu.mem.read32 0x5400) == some 0x500 &&
      s3.current == some parent

theorem scheduler_wait4_current_reaps_child : wait4SchedulerCheck = true := by
  native_decide
