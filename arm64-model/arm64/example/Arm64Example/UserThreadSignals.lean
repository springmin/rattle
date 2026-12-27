-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! tkill(130)/tgkill(131): thread-directed signal validation, SI_TKILL
    siginfo metadata, per-thread pending state, real-time queueing and
    metadata propagation through rt_sigtimedwait and signalfd. -/

def tsDecodeState (nr a0 a1 a2 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2 }

def tsConstCheck : Bool :=
  sysTkill == 130 && sysTgkill == 131 && siTkillCode == -6 &&
  decodeSyscall (tsDecodeState 130 2 10 0) == .tkill 2 10 &&
  decodeSyscall (tsDecodeState 131 1 2 10) == .tgkill 1 2 10

theorem thread_signal_constants_and_decode : tsConstCheck = true := by
  native_decide

def tsMem : Memory :=
  let m := Memory.zero.write64 0x7200 (sigBit sigUsr1)
  m.write64 0x7300 (sigBit sigUsr1)

def tsSetup : ProcessTable :=
  let (t, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := tsMem } } }
  match t.cloneThread 1 (cloneVm ||| cloneThread) 0x7FFF_E000 0 0 0 with
  | some (t', _) => t'
  | none => t

def tsCheck : Bool :=
  let t := tsSetup
  -- Validation errors and zero-signal probes.
  let (_, rTkInvalid) := t.applySyscall 1 (.tkill 2 64)
  let (_, rTkZero) := t.applySyscall 1 (.tkill 99 0)
  let (_, rTkBadTid) := t.applySyscall 1 (.tkill 99 10)
  let (_, rTgInvalid) := t.applySyscall 1 (.tgkill 1 2 64)
  let (_, rTgZero) := t.applySyscall 1 (.tgkill 1 99 0)
  let (_, rTgBadTid) := t.applySyscall 1 (.tgkill 1 99 10)
  let (_, rTgBadTgid) := t.applySyscall 1 (.tgkill 99 2 10)
  -- Thread-directed standard signal lands only on the target child thread.
  let (tTk, rTk) := t.applySyscall 1 (.tkill 2 (UInt64.ofNat sigUsr1))
  let childOk :=
    match tTk.findThread? 2, tTk.find? 1 with
    | some (owner, th), some p =>
        owner == 1 && th.signals.pending == sigBit sigUsr1 &&
        th.signals.queue.entries.map (fun (e : QueuedSignal) => e.code) == [siTkillCode] &&
        p.signals.pending == 0
    | _, _ => false
  -- Two real-time tkill instances queue and retain pending until both drain.
  let (tRt1, rRt1) := t.applySyscall 1 (.tkill 2 32)
  let (tRt2, rRt2) := tRt1.applySyscall 1 (.tkill 2 32)
  let rtOk :=
    match tRt2.findThread? 2 with
    | some (_, th) =>
        rRt1 == 0 && rRt2 == 0 && th.signals.pending == sigBit 32 &&
        th.signals.queue.entries.length == 2 &&
        (let (a, s1) := th.signals.takeQueued 32
         let (b, s2) := s1.takeQueued 32
         a.map (fun (e : QueuedSignal) => e.code) == some siTkillCode &&
         b.map (fun (e : QueuedSignal) => e.code) == some siTkillCode &&
         s1.pending == sigBit 32 && s2.pending == 0)
    | none => false
  -- tgkill(0, tid, sig) targets tgid one; main-thread signal metadata is
  -- visible to rt_sigtimedwait and signalfd.
  let (tMain, rMain) := t.applySyscall 1 (.tgkill 1 1 (UInt64.ofNat sigUsr1))
  let (tMain2, rWait) := tMain.applySyscall 1
    (.rtSigtimedwait 0x7300 0x7000 0 8)
  let waitOk :=
    match tMain2.find? 1 with
    | some p =>
        rMain == 0 && rWait == 10 &&
        p.machine.cpu.mem.read32 0x7000 == 10 &&
        p.machine.cpu.mem.read32 0x7008 == siTkillCode.toUInt32 &&
        p.signals.pending == 0
    | none => false
  let (tSfdTk, _) := t.applySyscall 1 (.tkill 1 (UInt64.ofNat sigUsr1))
  let (tSfdOpen, fd) := tSfdTk.applySyscall 1
    (.signalfd4 0xFFFFFFFFFFFFFFFF 0x7200 8 0)
  let (tSfdRead, rSfdRead) := tSfdOpen.applySyscall 1 (.read fd 0x7100 128)
  let sfdOk :=
    match tSfdRead.find? 1 with
    | some p =>
        rSfdRead == 128 &&
        p.machine.cpu.mem.read32 0x7100 == 10 &&
        p.machine.cpu.mem.read32 0x7108 == siTkillCode.toUInt32 &&
        p.signals.pending == 0
    | none => false
  rTkInvalid == errnoValue einval && rTkZero == 0 &&
  rTkBadTid == errnoValue esrch && rTgInvalid == errnoValue einval &&
  rTgZero == 0 && rTgBadTid == errnoValue esrch &&
  rTgBadTgid == errnoValue esrch && rTk == 0 && childOk && rtOk &&
  waitOk && sfdOk

theorem thread_signal_tkill_tgkill_semantics : tsCheck = true := by
  native_decide
