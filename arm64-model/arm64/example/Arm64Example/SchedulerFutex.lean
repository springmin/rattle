-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

def futexSchedMemory1 : Memory :=
  (((Memory.zero.write32 0x400000 (encode .nop)).write32 0x400004 (encode .nop)).write32
    0x400008 (encode .nop)).write32 0x5000 0

def futexSchedMemory2 : Memory :=
  (Memory.zero.write32 0x500000 (encode .nop)).write32 0x500004 (encode .nop)

def futexSchedProcess1 : Process :=
  { machine := { cpu := { pc := 0x400000, sp := 0x7FFF_F000, mem := futexSchedMemory1 } } }

def futexSchedProcess2 : Process :=
  { machine := { cpu := { pc := 0x500000, sp := 0x7FFF_E000, mem := futexSchedMemory2 } } }

def futexScheduler0 : Scheduler :=
  let (s1, _) := ({} : Scheduler).spawn futexSchedProcess1
  (s1.spawn futexSchedProcess2).1.pickNext

def futexSchedulerBlocked : Scheduler :=
  let (s, _) := futexScheduler0.futexWaitCurrent 0x5000 0 0xFFFFFFFF
  s

def futexWaitSchedulerCheck : Bool :=
  let (s4, r) := futexScheduler0.futexWaitCurrent 0x5000 0 0xFFFFFFFF
  let (sBad, rBad) := s4.futexWaitCurrent 0x5000 1 0xFFFFFFFF
  r == 0 && rBad == errnoValue eagain &&
  s4.current == some 2 &&
  s4.blocked == [1] &&
  s4.ready == [] &&
  s4.table.futexWaiters.length == 1 &&
  s4.table.futexWaiters.any (fun w => w.tid == 1 && w.addr == 0x5000) &&
  sBad.current == some 2 &&
  sBad.blocked == [1] &&
  sBad.table.futexWaiters.length == 1

theorem futex_wait_blocks_and_switches : futexWaitSchedulerCheck = true := by
  native_decide

def futexWakeSchedulerCheck : Bool :=
  let s := futexSchedulerBlocked
  let (sWoke, woken) := s.futexWakeCurrent 0x5000 0xFFFFFFFF 1
  let sRot := sWoke.pickNext
  let (sRun, out) := sRot.stepCurrent
  let okOutcome : Option SystemOutcome → Bool
    | some (.running _) => true
    | _ => false
  woken == 1 &&
  sWoke.current == some 2 &&
  sWoke.blocked == [] &&
  sWoke.ready == [1] &&
  sWoke.table.futexWaiters.length == 0 &&
  sRot.current == some 1 &&
  sRot.ready == [2] &&
  sRun.current == some 1 &&
  (sRun.table.find? 1).map (fun p => p.machine.cpu.pc) == some 0x400004 &&
  okOutcome out

theorem futex_wake_requeues_and_runs_process : futexWakeSchedulerCheck = true := by
  native_decide

def futexOnlyProcessCheck : Bool :=
  let mem := ((Memory.zero.write32 0x400000 (encode .nop)).write32 0x5000 0)
  let p : Process := { machine := { cpu := { pc := 0x400000, sp := 0x7FFF_F000, mem := mem } } }
  let (s1, _) := ({} : Scheduler).spawn p
  let s2 := s1.pickNext
  let (s3, r) := s2.futexWaitCurrent 0x5000 0 0xFFFFFFFF
  let (s4, out) := s3.stepCurrent
  let (s5, woken) := s4.futexWakeCurrent 0x5000 0xFFFFFFFF 1
  let s6 := s5.pickNext
  let (s7, out2) := s6.stepCurrent
  let okOutcome : Option SystemOutcome → Bool
    | some (.running _) => true
    | _ => false
  r == 0 && s3.current.isNone && s3.ready == [] && s3.blocked == [1] &&
  out.isNone && s4.current.isNone &&
  (s4.table.find? 1).map (fun p => p.machine.cpu.pc) == some 0x400000 &&
  woken == 1 && s5.blocked == [] && s5.ready == [1] && s5.current.isNone &&
  s6.current == some 1 &&
  (s7.table.find? 1).map (fun p => p.machine.cpu.pc) == some 0x400004 &&
  okOutcome out2

theorem futex_blocked_process_not_run_until_wake : futexOnlyProcessCheck = true := by
  native_decide

def futexWorkerBlockCheck : Bool :=
  let mem := ((Memory.zero.write32 0x400000 (encode .nop)).write32 0x5000 0)
  let p : Process := { machine := { cpu := { pc := 0x400000, sp := 0x7FFF_F000, mem := mem } } }
  let (t0, pid) := ({} : ProcessTable).spawn p
  match t0.cloneThread pid (cloneVm ||| cloneThread) 0x7FFF_E000 0 0 0 with
  | none => false
  | some (t1, tid2) =>
      let (t2, r) := t1.futexWait pid tid2 0x5000 0 0xFFFFFFFF
      let s0 : Scheduler := { table := t2, ready := [pid], current := some pid, quantumLeft := 2 }
      let s1 := s0.blockTid tid2
      let (s2, woken) := s1.futexWakeCurrent 0x5000 0xFFFFFFFF 1
      r == 0 && tid2 == 2 &&
      s1.current.isNone && s1.blocked.contains pid && !s1.ready.contains pid &&
      woken == 1 && s2.blocked == [] && s2.ready.contains pid

theorem futex_worker_tid_blocks_and_wakes_pid : futexWorkerBlockCheck = true := by
  native_decide

#eval (futexSchedulerBlocked.current, futexSchedulerBlocked.blocked)
