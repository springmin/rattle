-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! signalfd4: open/update mask, signalfd_siginfo 128-byte reads consuming
    pending signals, validation, fcntl flags and epoll readiness. -/

def sigfdDecodeState (fd mask sizemask flags : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) 74
      |>.set (x 0) fd
      |>.set (x 1) mask
      |>.set (x 2) sizemask
      |>.set (x 3) flags }

def sigfdConstCheck : Bool :=
  sysSignalfd4 == 74 && sfdCloexec == 0x80000 && sfdNonblock == 0x800 &&
  signalfdFlagsMask == 0x80800 && signalfdInfoSize == 128 &&
  ssiSignoOffset == 0 && ssiErrnoOffset == 4 && ssiCodeOffset == 8 &&
  ssiPidOffset == 12 && ssiUidOffset == 16 &&
  decodeSyscall (sigfdDecodeState 0xFFFFFFFFFFFFFFFF 0x6000 8 0x80000) ==
    .signalfd4 0xFFFFFFFFFFFFFFFF 0x6000 8 0x80000

theorem signalfd_constants_and_decode : sigfdConstCheck = true := by
  native_decide

def sigfdMem : Memory :=
  let m := Memory.zero
  let m := m.write64 0x6000 (sigBit sigUsr1 ||| sigBit sigTerm)
  let m := m.write64 0x6010 (sigBit sigKill ||| sigBit sigUsr1)
  let m := m.write64 0x6020 (sigBit sigTerm)
  m

def sigfdSetup : ProcessTable :=
  let (t1, _) := ({} : ProcessTable).spawn
    { signals := { pending := sigBit sigUsr1 },
      machine := { cpu := { mem := sigfdMem } } }
  t1

def sigfdCheck : Bool :=
  let t := sigfdSetup
  let (t1, fd) := t.applySyscall 1
    (.signalfd4 0xFFFFFFFFFFFFFFFF 0x6000 8 (sfdCloexec ||| sfdNonblock))
  let (_, rBadSize) := t.applySyscall 1
    (.signalfd4 0xFFFFFFFFFFFFFFFF 0x6000 7 0)
  let (_, rBadMask) := t.applySyscall 1
    (.signalfd4 0xFFFFFFFFFFFFFFFF 0x6010 8 0)
  let (_, rBadFlags) := t.applySyscall 1
    (.signalfd4 0xFFFFFFFFFFFFFFFF 0x6000 8 1)
  let (_, rNullMask) := t.applySyscall 1
    (.signalfd4 0xFFFFFFFFFFFFFFFF 0 8 0)
  let (_, rBadFd) := t.applySyscall 1 (.signalfd4 99 0x6000 8 0)
  let (_, rModifyStdin) := t.applySyscall 1 (.signalfd4 0 0x6000 8 0)
  let (_, rWr) := t1.applySyscall 1 (.write fd 0x6200 128)
  let (t3, rRd1) := t1.applySyscall 1 (.read fd 0x6200 128)
  let (t4, rModify) := t3.applySyscall 1 (.signalfd4 fd 0x6020 8 0)
  let (t5, rFiltered) := t4.applySyscall 1 (.read fd 0x6200 128)
  let t6a := t5.deliverSignal 1 sigTerm
  let (t6, rModifyBack) := t6a.applySyscall 1 (.signalfd4 fd 0x6000 8 0)
  let (t7, rRd2) := t6.applySyscall 1 (.read fd 0x6200 128)
  let (t8, rEmpty) := t7.applySyscall 1 (.read fd 0x6200 128)
  let (_, rSmall) := t8.applySyscall 1 (.read fd 0x6200 64)
  let (t10, rGetFl) := t8.applySyscall 1 (.fcntl fd fGetFl 0)
  let (t11, rSetFl) := t10.applySyscall 1 (.fcntl fd fSetFl 0)
  let (_, rGetFl2) := t11.applySyscall 1 (.fcntl fd fGetFl 0)
  match t1.find? 1, t3.find? 1, t7.find? 1 with
  | some p1, some p3, some p7 =>
      let m3 := p3.machine.cpu.mem
      let m7 := p7.machine.cpu.mem
      fd == 3 &&
      p1.fds.lookup 3 == some { kind := .signalfd 1, cloexec := true } &&
      t1.signalfds.length == 1 &&
      rBadSize == errnoValue einval && rBadMask == errnoValue einval &&
      rBadFlags == errnoValue einval && rNullMask == errnoValue efault &&
      rBadFd == errnoValue ebadf && rModifyStdin == errnoValue einval &&
      rWr == errnoValue einval &&
      rRd1 == 128 &&
      m3.read32 0x6200 == 10 && m3.read32 0x6204 == 0 &&
      m3.read32 0x6208 == 0 && m3.read32 0x620c == 1 &&
      m3.read32 0x6210 == 0 &&
      ((t3.find? 1).map (fun p => p.signals.pending) == some 0) &&
      rModify == fd && rFiltered == errnoValue eagain &&
      rModifyBack == fd && rRd2 == 128 &&
      m7.read32 0x6200 == 15 && rEmpty == errnoValue eagain &&
      rSmall == errnoValue einval &&
      rGetFl == (oRdonly ||| oNonblock) && rSetFl == 0 &&
      rGetFl2 == oRdonly &&
      (match t8.find? 1 with
       | some p => p.signals.pending == 0
       | none => false)
  | _, _, _ => false

theorem signalfd4_mask_read_and_consume : sigfdCheck = true := by
  native_decide

def sigfdEpollCheck : Bool :=
  let t := sigfdSetup
  let (t1, fd) := t.applySyscall 1 (.signalfd4 0xFFFFFFFFFFFFFFFF 0x6000 8 sfdNonblock)
  let (t2, epfd) := t1.applySyscall 1 (.epollCreate1 0)
  let t3 := match t2.find? 1 with
    | some p =>
        let mem := p.machine.cpu.mem.write32 0x6300 epollIn
        let mem := mem.write64 0x6308 0xABCD
        { t2 with entries := t2.entries.map (fun (e : UInt64 × Process) =>
            if e.1 == 1 then
              (e.1, { e.2 with machine := { e.2.machine with
                cpu := { e.2.machine.cpu with mem := mem } } })
            else e) }
    | none => t2
  let (t4, rAdd) := t3.applySyscall 1 (.epollCtl epfd epollCtlAdd fd 0x6300)
  let t5 := t4.deliverSignal 1 sigUsr1
  let (t6, rWait) := t5.applySyscall 1 (.epollPwait epfd 0x6400 4 0 0 8)
  let (t7, rRd) := t6.applySyscall 1 (.read fd 0x6200 128)
  match t7.find? 1 with
  | some p =>
      fd == 3 && epfd == 4 && rAdd == 0 && rWait == 1 &&
      p.machine.cpu.mem.read32 0x6400 == epollIn &&
      p.machine.cpu.mem.read64 0x6408 == 0xABCD &&
      rRd == 128 && p.signals.pending == 0
  | none => false

theorem signalfd_epoll_readiness_and_consume :
    sigfdEpollCheck = true := by
  native_decide
