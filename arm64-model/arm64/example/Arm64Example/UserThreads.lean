-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

def cloneDecodeState : State :=
  { pc := 0x400000,
    regs := RegFile.zero
      |>.set (x 8) 220
      |>.set (x 0) (cloneVm ||| cloneThread ||| cloneParentSetTid)
      |>.set (x 1) 0x7FFF_E000
      |>.set (x 2) 0x6000
      |>.set (x 3) 0x6004
      |>.set (x 4) 0x7000 }

theorem decode_clone_syscall :
    decodeSyscall cloneDecodeState =
      .clone (cloneVm ||| cloneThread ||| cloneParentSetTid) 0x7FFF_E000 0x6000 0x6004 0x7000 := by
  decide +kernel

def futexDecodeState : State :=
  { pc := 0x400000,
    regs := RegFile.zero
      |>.set (x 8) 98
      |>.set (x 0) 0x5000
      |>.set (x 1) (futexWake ||| futexPrivateFlag)
      |>.set (x 2) 1
      |>.set (x 3) 0
      |>.set (x 4) 0
      |>.set (x 5) 0 }

theorem decode_futex_syscall :
    decodeSyscall futexDecodeState =
      .futex 0x5000 (futexWake ||| futexPrivateFlag) 1 0 0 0 := by
  decide +kernel

theorem decode_gettid_syscall :
    decodeSyscall { regs := RegFile.zero.set (x 8) 178 } = .gettid := by
  decide +kernel

def baseThreadTable : ProcessTable :=
  let (t, _) := ({} : ProcessTable).spawn { machine := { cpu := { pc := 0x400000, sp := 0x7FFF_F000 } } }
  t

def cloneThreadCheck : Bool :=
  let flags := cloneVm ||| cloneThread ||| cloneParentSetTid ||| cloneChildSetTid ||| cloneChildClearTid
  match baseThreadTable.cloneThread 1 flags 0x7FFF_E000 0x6000 0x6004 0x7000 with
  | none => false
  | some (t', tid) =>
      match t'.find? 1, t'.findThread? 2 with
      | some p, some (pid, th) =>
          tid == 2 && t'.nextTid == 3 && p.pid == 1 && p.tid == 1 &&
          p.threads.length == 1 &&
          p.machine.cpu.mem.read32 0x6000 == 2 &&
          p.machine.cpu.mem.read32 0x6004 == 2 &&
          th.tid == 2 && th.pc == 0x400000 && th.sp == 0x7FFF_E000 &&
          th.tls == 0x7000 && th.clearChildTid == some 0x6004 && pid == 1
      | _, _ => false

theorem clone_thread_records_tid_and_stack : cloneThreadCheck = true := by
  native_decide

def cloneProcessCheck : Bool :=
  match baseThreadTable.cloneThread 1 0 0x7FFF_D000 0 0 0 with
  | none => false
  | some (t', tid) =>
      match t'.find? 1, t'.find? 2 with
      | some p1, some p2 =>
          tid == 2 && p1.threads.length == 0 &&
          p2.pid == 2 && p2.tid == 2 &&
          p2.machine.cpu.sp == 0x7FFF_D000 &&
          t'.entries.length == 2
      | _, _ => false

theorem clone_without_thread_creates_process : cloneProcessCheck = true := by
  native_decide

def futexTableWithWord : ProcessTable :=
  let (t, _) := baseThreadTable.spawn {}
  let p1 := match t.find? 1 with | some p => p | none => {}
  let mem := p1.machine.cpu.mem.write32 0x5000 0
  let p1' := { p1 with machine := { p1.machine with cpu := { p1.machine.cpu with mem := mem } } }
  let entries := t.entries.map (fun e => if e.1 == 1 then (1, p1') else e)
  { t with entries := entries }

def futexWaitCheck : Bool :=
  let (t1, r1) := futexTableWithWord.futexWait 1 1 0x5000 0 0xFFFFFFFF
  let (t2, r2) := t1.futexWait 1 2 0x5000 0 0x2
  let (t3, r3) := t2.futexWait 1 1 0x5000 1 0xFFFFFFFF
  r1 == 0 && r2 == 0 && r3 == errnoValue eagain &&
  t2.futexWaiters.length == 2 &&
  (t2.futexWaiters.any (fun w => w.tid == 2 && w.addr == 0x5000 && w.bitset == 2)) &&
  t3.futexWaiters.length == 2

theorem futex_wait_enqueues_and_checks_word : futexWaitCheck = true := by
  native_decide

def futexWakeCheck : Bool :=
  let (t1, _) := futexTableWithWord.futexWait 1 1 0x5000 0 0xFFFFFFFF
  let (t2, _) := t1.futexWait 1 2 0x5000 0 0x2
  let (t3, w1) := t2.futexWake 0x5000 0x1 1
  let (t4, w2) := t3.futexWake 0x5008 0xFFFFFFFF 1
  let (t5, w3) := t4.futexWake 0x5000 0x2 1
  w1 == 1 && w2 == 0 && w3 == 1 &&
  t3.futexWaiters.length == 1 &&
  t4.futexWaiters.length == 1 &&
  t5.futexWaiters.length == 0

theorem futex_wake_matches_addr_and_bitset : futexWakeCheck = true := by
  native_decide

def futexSyscallCheck : Bool :=
  let (t1, r1) := futexTableWithWord.applySyscall 1
    (.futex 0x5000 (futexWait ||| futexPrivateFlag) 0 0 0 0)
  let (t2, w1) := t1.applySyscall 1
    (.futex 0x5000 (futexWake ||| futexPrivateFlag) 1 0 0 0)
  let (t3, r2) := t2.applySyscall 1
    (.futex 0x5000 (futexWaitBitset ||| futexPrivateFlag) 0 0 0 0x4)
  let (t4, w2) := t3.applySyscall 1
    (.futex 0x5000 (futexWakeBitset ||| futexPrivateFlag) 1 0 0 0x2)
  let (t5, w3) := t4.applySyscall 1
    (.futex 0x5000 (futexWakeBitset ||| futexPrivateFlag) 1 0 0 0x4)
  let (_, bad) := t5.applySyscall 1 (.futex 0x5000 99 0 0 0 0)
  r1 == 0 && w1 == 1 && r2 == 0 && w2 == 0 && w3 == 1 &&
  bad == errnoValue einval && t5.futexWaiters.length == 0

theorem futex_syscall_wait_wake_bitset : futexSyscallCheck = true := by
  native_decide

def gettidAndExitCheck : Bool :=
  let p : Process := { pid := 7, tid := 7 }
  let (p', r) := p.applySyscall .gettid
  let (pt, rt) := baseThreadTable.applySyscall 1 .gettid
  r == 7 && p'.tid == 7 && rt == 1 && (pt.find? 1).isSome

theorem gettid_reports_process_tid : gettidAndExitCheck = true := by
  decide

#eval (baseThreadTable.cloneThread 1 (cloneVm ||| cloneThread) 0x7FFF_E000 0 0 0).map (·.2)
