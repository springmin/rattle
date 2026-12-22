-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! Linux waitid(2) semantics: idtype selection (P_ALL/P_PID/P_PGID),
    WEXITED/WNOHANG/WNOWAIT, siginfo_t SIGCHLD/CLD_EXITED layout, rusage
    zeroing, blocking wakeup and EINTR/SA_RESTART handling. -/

def waitidDecodeState (idtype id infop options rusage : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) 95
      |>.set (x 0) idtype
      |>.set (x 1) id
      |>.set (x 2) infop
      |>.set (x 3) options
      |>.set (x 4) rusage }

theorem waitid_constants_and_decode :
    sysWaitid = 95 ∧
    waitidPAll = 0 ∧ waitidPPid = 1 ∧ waitidPPgid = 2 ∧
    waitExited = 4 ∧ waitNohang = 1 ∧ waitNowait = 0x01000000 ∧
    waitidSupportedOptionsMask = 0x01000005 ∧
    siginfoSize = 128 ∧ siginfoSignoOffset = 0 ∧ siginfoErrnoOffset = 4 ∧
    siginfoCodeOffset = 8 ∧ siginfoPidOffset = 16 ∧ siginfoUidOffset = 20 ∧
    siginfoStatusOffset = 24 ∧ siginfoUtimeOffset = 32 ∧ siginfoStimeOffset = 40 ∧
    cldExited = 1 ∧
    decodeSyscall (waitidDecodeState 1 2 0x5000 5 0x6000) =
      .waitid 1 2 0x5000 5 0x6000 := by
  decide +kernel

theorem waitid_arg_validation :
    waitidArgError? waitidPAll 0 0x5000 waitExited = none ∧
    waitidArgError? waitidPPid 2 0x5000 (waitExited ||| waitNohang ||| waitNowait) = none ∧
    waitidArgError? waitidPPgid 1 0x5000 waitExited = none ∧
    waitidArgError? waitidPAll 0 0 0 = some efault ∧
    waitidArgError? waitidPAll 0 0x5000 0 = some einval ∧
    waitidArgError? waitidPAll 0 0x5000 waitNohang = some einval ∧
    waitidArgError? waitidPAll 0 0x5000 waitUntraced = some einval ∧
    waitidArgError? waitidPPid 0 0x5000 waitExited = some einval ∧
    waitidArgError? 9 1 0x5000 waitExited = some einval ∧
    waitidMatches waitidPAll 0 9 3 = true ∧
    waitidMatches waitidPPid 9 9 3 = true ∧
    waitidMatches waitidPPid 8 9 3 = false ∧
    waitidMatches waitidPPgid 3 9 3 = true := by
  decide +kernel

def waitidSiginfoMem : Memory :=
  writeChildExitSiginfo Memory.zero 0x5000 42 7

theorem waitid_siginfo_layout :
    waitidSiginfoMem.read32 0x5000 = 17 ∧
    waitidSiginfoMem.read32 0x5004 = 0 ∧
    waitidSiginfoMem.read32 0x5008 = 1 ∧
    waitidSiginfoMem.read32 (0x5000 + UInt64.ofNat siginfoPidOffset) = 42 ∧
    waitidSiginfoMem.read32 (0x5000 + UInt64.ofNat siginfoUidOffset) = 0 ∧
    waitidSiginfoMem.read32 (0x5000 + UInt64.ofNat siginfoStatusOffset) = 7 ∧
    waitidSiginfoMem.read64 (0x5000 + UInt64.ofNat siginfoUtimeOffset) = 0 ∧
    waitidSiginfoMem.read64 (0x5000 + UInt64.ofNat siginfoStimeOffset) = 0 ∧
    (clearSiginfo (Memory.zero.write64 0x5000 0xFFFF) 0x5000).read64 0x5000 = 0 ∧
    (clearSiginfo (Memory.zero.write64 0x5000 0xFFFF) 0x5000).read64 0x5078 = 0 := by
  decide +kernel

def waitidParent : Process :=
  { machine := { cpu := { mem := (Memory.zero.write64 0x6000 0x11111111).write64 0x5000 0xAAAA } } }

def waitidReapCheck : Bool :=
  let (t1, parent) := ({} : ProcessTable).spawn waitidParent
  match t1.fork parent with
  | none => false
  | some (t2, child) =>
      let t3 := t2.exitGroup child 42
      let (t4, r0) := t3.waitid parent waitidPAll 0 0x5000 (waitExited ||| waitNowait) 0x6000
      let (t5, r1) := t4.waitid parent waitidPPid child 0x5100 (waitExited ||| waitNohang) 0
      let mem0 := (t4.find? parent).map (fun p => p.machine.cpu.mem)
      let mem1 := (t5.find? parent).map (fun p => p.machine.cpu.mem)
      r0 == 0 && (t4.find? child).isSome &&
      mem0.map (fun m => m.read32 0x5000 == 17 && m.read32 0x5008 == 1 &&
        m.read32 0x5010 == child.toUInt32 && m.read32 0x5014 == 0 &&
        m.read32 0x5018 == 42 && m.read64 0x5020 == 0 && m.read64 0x5028 == 0) == some true &&
      (t4.find? parent).map (fun p => p.machine.cpu.mem.read64 0x6000) == some 0 &&
      r1 == 0 && (t5.find? child).isNone &&
      mem1.map (fun m => m.read32 0x5100 == 17 && m.read32 0x5108 == 1 &&
        m.read32 0x5110 == child.toUInt32 && m.read32 0x5118 == 42) == some true &&
      t4.entries.length == 2 && t5.entries.length == 1

theorem waitid_reap_and_wnotwait :
    waitidReapCheck = true := by
  native_decide

def waitidNohangCheck : Bool :=
  let (t1, parent) := ({} : ProcessTable).spawn waitidParent
  match t1.fork parent with
  | none => false
  | some (t2, child) =>
      let (t3, r) := t2.waitid parent waitidPPid child 0x5000 (waitExited ||| waitNohang) 0
      r == 0 && (t3.find? child).isSome &&
      (t3.find? parent).map (fun p =>
        p.machine.cpu.mem.read64 0x5000 == 0 &&
        p.machine.cpu.mem.read64 0x5010 == 0 &&
        p.machine.cpu.mem.read64 0x5078 == 0) == some true &&
      t3.entries.length == 2

theorem waitid_wnohang_clears_siginfo_without_reaping :
    waitidNohangCheck = true := by
  native_decide

def waitidNoChildCheck : Bool :=
  let (t1, parent) := ({} : ProcessTable).spawn waitidParent
  let (t2, r) := t1.waitid parent waitidPAll 0 0x5000 waitExited 0
  r == errnoValue echild && (t2.find? parent).isSome

theorem waitid_no_child_returns_echild : waitidNoChildCheck = true := by
  native_decide

def waitidPgidCheck : Bool :=
  let (t1, parent) := ({} : ProcessTable).spawn waitidParent
  match t1.fork parent with
  | none => false
  | some (t2, child) =>
      let t3 := t2.exitGroup child 5
      let (t4, r) := t3.waitid parent waitidPPgid 1 0x5000 waitExited 0
      r == 0 && (t4.find? child).isNone &&
      (t4.find? parent).map (fun p => p.machine.cpu.mem.read32 0x5018) == some 5

theorem waitid_pgid_selects_child_process_group : waitidPgidCheck = true := by
  native_decide

def waitidBlockSetup : Scheduler × UInt64 × UInt64 :=
  let (s0, parent) := ({} : Scheduler).spawn waitidParent
  match s0.table.fork parent with
  | none => (s0, parent, 0)
  | some (t2, child) =>
      ({ s0 with table := t2, ready := [], current := some parent }, parent, child)

def waitidBlockCheck : Bool :=
  let (s0, parent, child) := waitidBlockSetup
  let (s1, r0) := s0.waitidCurrent waitidPAll 0 0x5000 waitExited 0
  let (s2, woken) := s1.exitGroupPid child 9
  let s3 := s2.pickNext
  r0 == 0 &&
  s1.current.isNone &&
  s1.blockedWaitid == [parent] &&
  s1.table.waitidWaiters.length == 1 &&
  woken == [parent] &&
  s2.blockedWaitid == [] &&
  s2.ready.contains parent &&
  s2.table.waitidWaiters.length == 0 &&
  s3.current == some parent &&
  (s3.table.find? child).isNone &&
  (s3.table.find? parent).map (fun p => p.machine.cpu.getReg (x 0)) == some 0 &&
  (s3.table.find? parent).map (fun p => p.machine.cpu.mem.read32 0x5000) == some 17 &&
  (s3.table.find? parent).map (fun p => p.machine.cpu.mem.read32 0x5018) == some 9

theorem waitid_blocks_then_child_exit_wakes_parent :
    waitidBlockCheck = true := by
  native_decide

def waitidSignalCheck : Bool :=
  let (s0, parent, child) := waitidBlockSetup
  let (s1, r0) := s0.waitidCurrent waitidPAll 0 0x5000 waitExited 0
  let sSig : Scheduler := { s1 with table := s1.table.deliverSignal parent sigTerm }
  let (s2, woken) := sSig.wakeWaitid
  let s3 := s2.pickNext
  r0 == 0 &&
  woken == [parent] &&
  s2.blockedWaitid == [] &&
  s2.ready.contains parent &&
  s2.table.waitidWaiters.length == 0 &&
  s3.current == some parent &&
  (s2.table.find? parent).map (fun p => p.machine.cpu.getReg (x 0)) == some (errnoValue eintr) &&
  (s2.table.find? parent).map (fun p => p.signals.pending &&& sigBit sigTerm) == some (sigBit sigTerm) &&
  (s2.table.find? child).isSome

theorem waitid_blocked_interrupted_by_signal_returns_eintr :
    waitidSignalCheck = true := by
  native_decide

def waitidRestartCheck : Bool :=
  let (s0, parent, child) := waitidBlockSetup
  let (s1, r0) := s0.waitidCurrent waitidPAll 0 0x5000 waitExited 0
  let table1 :=
    { s1.table with entries := s1.table.entries.map (fun (e : UInt64 × Process) =>
        if e.1 == parent then
          (e.1, e.2.installSigaction sigTerm { handler := 0x1000, flags := saRestart })
        else e) }
  let sSig : Scheduler := { s1 with table := table1.deliverSignal parent sigTerm }
  let (s2, woken) := sSig.wakeWaitid
  r0 == 0 &&
  woken == [] &&
  s2.blockedWaitid == [parent] &&
  s2.table.waitidWaiters.length == 1 &&
  (s2.table.find? child).isSome

theorem waitid_sa_restart_preserves_waiter :
    waitidRestartCheck = true := by
  native_decide
