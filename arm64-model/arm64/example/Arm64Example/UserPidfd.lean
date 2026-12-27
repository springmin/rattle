-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! pidfd_open(434)/pidfd_send_signal(424)/pidfd_getfd(438): CLOEXEC pidfd
    allocation, argument validation, signal pending state, target fd
    duplication with CLOEXEC and close/EBADF behavior. -/

def pidfdDecodeState (nr a0 a1 a2 a3 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3 }

def pidfdConstCheck : Bool :=
  sysPidfdOpen == 434 && sysPidfdGetfd == 438 &&
  sysPidfdSendSignal == 424 &&
  decodeSyscall (pidfdDecodeState 434 1 0 0 0) == .pidfdOpen 1 0 &&
  decodeSyscall (pidfdDecodeState 424 3 9 0 0) ==
    .pidfdSendSignal 3 9 0 0 &&
  decodeSyscall (pidfdDecodeState 438 3 1 0 0) == .pidfdGetfd 3 1 0

theorem pidfd_constants_and_decode : pidfdConstCheck = true := by
  native_decide

def pidfdTable : ProcessTable :=
  let base : ProcessTable := {}
  let (t, _) := base.spawn { machine := { cpu := { mem := Memory.zero } } }
  t

def pidfdCheck : Bool :=
  let t0 := pidfdTable
  let (t, rOpen) := t0.applySyscall 1 (.pidfdOpen 1 0)
  let openEntry? := (t.find? 1).bind (fun p => p.fds.lookup 3)
  let openOk :=
    match openEntry? with
    | some e => e.kind == .pidfd 1 && e.cloexec
    | none => false
  let (_, rOpenBadFlags) := t.applySyscall 1 (.pidfdOpen 1 1)
  let (_, rOpenPidZero) := t.applySyscall 1 (.pidfdOpen 0 0)
  let (_, rOpenMissing) := t.applySyscall 1 (.pidfdOpen 65535 0)
  let (t, rGetFd) := t.applySyscall 1 (.fcntl 3 fGetFd 0)
  let (t, rGetFl) := t.applySyscall 1 (.fcntl 3 fGetFl 0)
  let (t, rSig) := t.applySyscall 1 (.pidfdSendSignal 3 9 0 0)
  let pending9 :=
    match t.find? 1 with
    | some p => p.signals.pending == sigBit 9
    | none => false
  let (_, rSigTooBig) := t.applySyscall 1 (.pidfdSendSignal 3 100 0 0)
  let (_, rSigBadFlags) := t.applySyscall 1 (.pidfdSendSignal 3 9 0 1)
  let (_, rSigBadFd) := t.applySyscall 1 (.pidfdSendSignal 999 9 0 0)
  let (_, rSigNonPid) := t.applySyscall 1 (.pidfdSendSignal 0 9 0 0)
  let (tOpen0, _) := t0.applySyscall 1 (.pidfdOpen 1 0)
  let (tZero, rSigZero) := tOpen0.applySyscall 1 (.pidfdSendSignal 3 0 0 0)
  let zeroOk := rSigZero == 0 &&
    match tZero.find? 1 with
    | some p => p.signals.pending == 0
    | none => false
  let (t, rGet) := t.applySyscall 1 (.pidfdGetfd 3 1 0)
  let getEntry? := (t.find? 1).bind (fun p => p.fds.lookup 4)
  let getOk :=
    match getEntry? with
    | some e => e.kind == .stdout && e.cloexec
    | none => false
  let (_, rGetBadTarget) := t.applySyscall 1 (.pidfdGetfd 3 999 0)
  let (_, rGetBadFlags) := t.applySyscall 1 (.pidfdGetfd 3 1 1)
  let (_, rGetNonPid) := t.applySyscall 1 (.pidfdGetfd 0 1 0)
  let (_, rGetBadPidfd) := t.applySyscall 1 (.pidfdGetfd 999 1 0)
  let (t, rGetZero) := t.applySyscall 1 (.pidfdGetfd 3 1 0)
  let (t, rClose1) := t.applySyscall 1 (.close 3)
  let (_, rClose2) := t.applySyscall 1 (.close 3)
  rOpen == 3 && openOk &&
  rOpenBadFlags == errnoValue einval &&
  rOpenPidZero == errnoValue einval &&
  rOpenMissing == errnoValue esrch &&
  rGetFd == fdCloexec && rGetFl == oRdonly &&
  rSig == 0 && pending9 &&
  rSigTooBig == errnoValue einval &&
  rSigBadFlags == errnoValue einval &&
  rSigBadFd == errnoValue ebadf &&
  rSigNonPid == errnoValue ebadf &&
  rSigZero == 0 && zeroOk &&
  rGet == 4 && getOk &&
  rGetBadTarget == errnoValue ebadf &&
  rGetBadFlags == errnoValue einval &&
  rGetNonPid == errnoValue ebadf &&
  rGetBadPidfd == errnoValue ebadf &&
  rGetZero == 5 && rClose1 == 0 &&
  rClose2 == errnoValue ebadf

theorem pidfd_semantics : pidfdCheck = true := by
  native_decide
