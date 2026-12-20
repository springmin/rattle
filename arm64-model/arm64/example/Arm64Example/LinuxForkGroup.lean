-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! Linux fork/wait4 process isolation and process-group/session basics. -/

private def syscallRegs (nr a0 a1 : UInt64) : State :=
  { regs := (((RegFile.zero.set (x 8) nr).set (x 0) a0).set (x 1) a1) }

theorem decode_fork_group_syscalls :
    decodeSyscall (syscallRegs 154 2 3) = .setpgid 2 3 ∧
    decodeSyscall (syscallRegs 155 2 0) = .getpgid 2 ∧
    decodeSyscall (syscallRegs 156 2 0) = .getsid 2 ∧
    decodeSyscall (syscallRegs 157 0 0) = .setsid := by
  decide +kernel

def forkIsolationParent : Process :=
  { machine := { cpu := { mem := Memory.zero.write32 0x5000 0x1234 } } }

def forkWaitIsolationCheck : Bool :=
  let (t1, parent) := ({} : ProcessTable).spawn forkIsolationParent
  match t1.fork parent with
  | none => false
  | some (t2, child) =>
      let childMem := (((t2.find? child).map (fun p => p.machine.cpu.mem)).getD Memory.zero).write32 0x5000 0x5678
      let entries' := t2.entries.map (fun e =>
        if e.1 == child then
          let p := e.2
          (e.1, { p with machine := { p.machine with
            cpu := { p.machine.cpu with mem := childMem } } })
        else e)
      let t3 := { t2 with entries := entries' }
      let t4 := t3.exitGroup child 42
      let (t5, r) := t4.wait4 parent 0xFFFFFFFFFFFFFFFF 0x6000 0 0
      let parentMem := (t5.find? parent).map (fun p => p.machine.cpu.mem.read32 0x5000)
      let childMemNow := (t3.find? child).map (fun p => p.machine.cpu.mem.read32 0x5000)
      let status := (t5.find? parent).map (fun p => p.machine.cpu.mem.read32 0x6000)
      r == child &&
      parentMem == some 0x1234 &&
      childMemNow == some 0x5678 &&
      status == some 0x2A00 &&
      (t5.find? child).isNone

theorem fork_wait4_isolates_memory_and_reaps_child :
    forkWaitIsolationCheck = true := by
  native_decide

def forkGroupSessionCheck : Bool :=
  let (t1, parent) := ({} : ProcessTable).spawn {}
  match t1.fork parent with
  | none => false
  | some (t2, child1) =>
      match t2.fork parent with
      | none => false
      | some (t3, child2) =>
          let inherited :=
            (t3.find? child1).map (fun p =>
              p.parentPid == parent && p.pgid == parent && p.sid == parent) == some true
          let (t4, rSetPgid) := t3.applySyscall child1 (.setpgid 0 0)
          let (_, pgid1) := t4.applySyscall child1 (.getpgid 0)
          let (_, setsidLeader) := t4.applySyscall child1 .setsid
          let (t5, rSetsid) := t4.applySyscall child2 .setsid
          let (_, pgid2) := t5.applySyscall child2 (.getpgid 0)
          let (_, sid2) := t5.applySyscall child2 (.getsid 0)
          let (_, ppid2) := t5.applySyscall child2 .getppid
          inherited &&
          rSetPgid == 0 && pgid1 == child1 &&
          setsidLeader == errnoValue eperm &&
          rSetsid == child2 && pgid2 == child2 && sid2 == child2 &&
          ppid2 == parent

theorem fork_process_group_and_session_basics :
    forkGroupSessionCheck = true := by
  native_decide

def forkParentPidCheck : Bool :=
  let (t1, parent) := ({} : ProcessTable).spawn {}
  match t1.fork parent with
  | none => false
  | some (t2, child) =>
      let (_, ppid) := t2.applySyscall child .getppid
      let (_, pid) := t2.applySyscall child .getpid
      ppid == parent && pid == child

theorem fork_child_reports_parent_pid :
    forkParentPidCheck = true := by
  native_decide
