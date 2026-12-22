-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! eventfd2, epoll_create1/epoll_ctl/epoll_pwait and statx semantics in the
    Arm64User model. -/

def epDecodeState (nr a0 a1 a2 a3 a4 a5 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3
      |>.set (x 4) a4
      |>.set (x 5) a5 }

def epConstCheck : Bool :=
  sysEventfd2 == 19 && sysEpollCreate1 == 20 && sysEpollCtl == 21 &&
  sysEpollPwait == 22 && sysStatx == 291 &&
  efdSemaphore == 1 && efdNonblock == 0x800 && efdCloexec == 0x80000 &&
  eventfdValidFlagsMask == 0x80801 && epollCloexec == 0x80000 &&
  epollCtlAdd == 1 && epollCtlDel == 2 && epollCtlMod == 3 &&
  epollIn == 1 && epollOut == 4 && epollErr == 8 && epollHup == 0x10 &&
  epollRdHup == 0x2000 && epollEventSize == 16 && epollEventDataOffset == 8 &&
  statxStructSize == 256 && statxBasicStats == 0x7ff &&
  stxMaskOffset == 0 && stxBlksizeOffset == 4 && stxAttributesOffset == 8 &&
  stxNlinkOffset == 16 && stxModeOffset == 28 && stxInoOffset == 32 &&
  stxSizeOffset == 40 && stxBlocksOffset == 48 &&
  decodeSyscall (epDecodeState 19 5 0x80801 0 0 0 0) == .eventfd2 5 0x80801 &&
  decodeSyscall (epDecodeState 20 0x80000 0 0 0 0 0) == .epollCreate1 0x80000 &&
  decodeSyscall (epDecodeState 21 4 1 3 0x6000 0 0) == .epollCtl 4 1 3 0x6000 &&
  decodeSyscall (epDecodeState 22 4 0x6100 10 0 0 8) ==
    .epollPwait 4 0x6100 10 0 0 8 &&
  decodeSyscall (epDecodeState 291 atFdcwd 0x6000 0 0x7ff 0x7000 0) ==
    .statx atFdcwd 0x6000 0 0x7ff 0x7000

theorem epoll_constants_and_decode : epConstCheck = true := by
  native_decide

def epPutCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

def eventfdMem : Memory :=
  let m := Memory.zero
  let m := m.write64 0x6200 5
  let m := m.write64 0x6208 0xFFFFFFFFFFFFFFFF
  let m := m.write64 0x6210 7
  let m := m.write64 0x6218 1
  m

def eventfdSetup : ProcessTable :=
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := eventfdMem } } }
  t1

def eventfdCheck : Bool :=
  let t := eventfdSetup
  let (t1, fd1) := t.applySyscall 1
    (.eventfd2 5 (efdSemaphore ||| efdNonblock ||| efdCloexec))
  let (t2, rRd1) := t1.applySyscall 1 (.read fd1 0x6100 8)
  let (t3, rRd2) := t2.applySyscall 1 (.read fd1 0x6108 8)
  let (t4, rGetFl) := t3.applySyscall 1 (.fcntl fd1 fGetFl 0)
  let (t5, rSetFl) := t4.applySyscall 1 (.fcntl fd1 fSetFl 0)
  let (t6, fd2) := t5.applySyscall 1 (.eventfd2 0 efdNonblock)
  let (t7, rEmpty) := t6.applySyscall 1 (.read fd2 0x6110 8)
  let (t8, rBadVal) := t7.applySyscall 1 (.write fd2 0x6208 8)
  let (t9, rWr) := t8.applySyscall 1 (.write fd2 0x6210 8)
  let (t10, rRd3) := t9.applySyscall 1 (.read fd2 0x6118 8)
  let (t11, rWrOne) := t10.applySyscall 1 (.write fd2 0x6218 8)
  let (t12, rRd4) := t11.applySyscall 1 (.read fd2 0x6120 8)
  let (_, rBadFlags) := t.applySyscall 1 (.eventfd2 0 2)
  let (_, rSmallRd) := t1.applySyscall 1 (.read fd1 0x6130 4)
  let (_, rSmallWr) := t2.applySyscall 1 (.write fd1 0x6200 4)
  match t1.find? 1, t3.find? 1, t10.find? 1, t12.find? 1 with
  | some p1, some p3, some p10, some p11 =>
      let m3 := p3.machine.cpu.mem
      let m10 := p10.machine.cpu.mem
      let m11 := p11.machine.cpu.mem
      fd1 == 3 && rRd1 == 8 && m3.read64 0x6100 == 1 &&
      ((t1.eventfdFind? 1).map (fun s => s.counter &&& 7) == some 5) &&
      rRd2 == 8 && m3.read64 0x6108 == 1 &&
      ((t3.eventfdFind? 1).map (fun s => s.counter) == some 3) &&
      rGetFl == (oRdwr ||| oNonblock) && rSetFl == 0 &&
      fd2 == 4 && rEmpty == errnoValue eagain &&
      rBadVal == errnoValue einval && rWr == 8 &&
      ((t9.eventfdFind? 2).map (fun s => s.counter) == some 7) &&
      rRd3 == 8 && m10.read64 0x6118 == 7 &&
      ((t10.eventfdFind? 2).map (fun s => s.counter) == some 0) &&
      rWrOne == 8 && rRd4 == 8 && m11.read64 0x6120 == 1 &&
      p1.fds.lookup 3 == some { kind := .eventfd 1, cloexec := true } &&
      rBadFlags == errnoValue einval &&
      rSmallRd == errnoValue einval && rSmallWr == errnoValue einval
  | _, _, _, _ => false

theorem eventfd2_read_write_semaphore_flags :
    eventfdCheck = true := by
  native_decide

def epollMem : Memory :=
  let m := Memory.zero
  let m := m.write32 0x6000 epollIn
  let m := m.write64 0x6008 0x1234
  let m := m.write32 0x6010 epollOut
  let m := m.write64 0x6018 0x5678
  let m := m.write64 0x6200 7
  m

def epollSetup : ProcessTable :=
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := epollMem } } }
  t1

def epollCheck : Bool :=
  let t := epollSetup
  let (t1, efd) := t.applySyscall 1 (.eventfd2 0 efdNonblock)
  let (t2, epfd) := t1.applySyscall 1 (.epollCreate1 0)
  let (t3, epfd2) := t2.applySyscall 1 (.epollCreate1 epollCloexec)
  let (t4, rAdd) := t3.applySyscall 1 (.epollCtl epfd epollCtlAdd efd 0x6000)
  let (_, rAddDup) := t4.applySyscall 1 (.epollCtl epfd epollCtlAdd efd 0x6000)
  let (_, rBadEpfd) := t4.applySyscall 1 (.epollCtl efd epollCtlAdd efd 0x6000)
  let (_, rEmpty) := t4.applySyscall 1 (.epollPwait epfd 0x6100 10 0 0 8)
  let t5 := t4
  let epMem := match t5.find? 1 with
    | some p => p.machine.cpu.mem.write64 0x6210 1
    | none => Memory.zero
  let t6 :=
    { t5 with entries := t5.entries.map (fun (e : UInt64 × Process) =>
        if e.1 == 1 then
          (e.1, { e.2 with machine := { e.2.machine with
            cpu := { e.2.machine.cpu with mem := epMem } } })
        else e) }
  let (t7, rWr) := t6.applySyscall 1 (.write efd 0x6200 8)
  let (t8, rWait1) := t7.applySyscall 1 (.epollPwait epfd 0x6100 10 0 0 8)
  let (t9, rRd) := t8.applySyscall 1 (.read efd 0x6220 8)
  let (t10, rWait2) := t9.applySyscall 1 (.epollPwait epfd 0x6100 10 0 0 8)
  let (t11, rMod) := t10.applySyscall 1 (.epollCtl epfd epollCtlMod efd 0x6010)
  let (t12, rWait3) := t11.applySyscall 1 (.epollPwait epfd 0x6100 10 0 0 8)
  let (t13, rDel) := t12.applySyscall 1 (.epollCtl epfd epollCtlDel efd 0)
  let (t14, rDelAgain) := t13.applySyscall 1 (.epollCtl epfd epollCtlDel efd 0)
  let (_, rBadMax) := t14.applySyscall 1 (.epollPwait epfd 0x6100 0 0 0 8)
  let (_, rNullEv) := t14.applySyscall 1 (.epollPwait epfd 0 10 0 0 8)
  let (_, rBadFlags) := t.applySyscall 1 (.epollCreate1 0x400)
  let (_, rCloFd) := t3.applySyscall 1 (.fcntl epfd2 fGetFd 0)
  match t7.find? 1, t8.find? 1, t9.find? 1, t12.find? 1 with
  | some p7, some p8, some p9, some p12 =>
      let m8 := p8.machine.cpu.mem
      let m9 := p9.machine.cpu.mem
      let m12 := p12.machine.cpu.mem
      efd == 3 && epfd == 4 && epfd2 == 5 && rCloFd == 1 &&
      rAdd == 0 && rAddDup == errnoValue eexist &&
      rBadEpfd == errnoValue einval && rEmpty == 0 &&
      rWr == 8 && rWait1 == 1 && m8.read32 0x6100 == epollIn &&
      m8.read64 0x6108 == 0x1234 &&
      ((t7.eventfdFind? 1).map (fun s => s.counter) == some 7) &&
      rRd == 8 && m9.read64 0x6220 == 7 &&
      ((t9.eventfdFind? 1).map (fun s => s.counter) == some 0) &&
      rWait2 == 0 && rMod == 0 && rWait3 == 1 &&
      m12.read32 0x6100 == epollOut && m12.read64 0x6108 == 0x5678 &&
      rDel == 0 && rDelAgain == errnoValue enoent &&
      ((t13.epolls.head?).map (fun e => e.2.interests.isEmpty) == some true) &&
      rBadMax == errnoValue einval && rNullEv == errnoValue efault &&
      rBadFlags == errnoValue einval &&
      p7.fds.lookup epfd == some { kind := .epoll 1, cloexec := false } &&
      (t3.find? 1).map (fun p => p.fds.lookup 5 == some { kind := .epoll 2, cloexec := true }) == some true
  | _, _, _, _ => false

theorem epoll_create_ctl_pwait_mod_del :
    epollCheck = true := by
  native_decide

def statxMem : Memory :=
  let m := Memory.zero
  let m := epPutCStr m 0x6000 "statx.txt"
  let m := epPutCStr m 0x6020 "dir"
  let m := epPutCStr m 0x6040 "link.txt"
  let m := epPutCStr m 0x6060 "missing"
  m

def statxSetup : ProcessTable :=
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := statxMem } } }
  { t1 with
      filesystem := [("statx.txt", [1, 2, 3, 4])],
      directories := ["dir"],
      symlinks := [("link.txt", "statx.txt")] }

def statxCheck : Bool :=
  let t := statxSetup
  let (t1, rFile) := t.applySyscall 1 (.statx atFdcwd 0x6000 0 statxBasicStats.toUInt64 0x7000)
  let (t2, _) := t.applySyscall 1 (.statx atFdcwd 0x6020 0 statxBasicStats.toUInt64 0x7100)
  let (t3, _) := t.applySyscall 1
    (.statx atFdcwd 0x6040 atSymlinkNofollow statxBasicStats.toUInt64 0x7200)
  let (t4, _) := t.applySyscall 1 (.statx atFdcwd 0x6040 0 statxBasicStats.toUInt64 0x7300)
  let (_, rMissing) := t.applySyscall 1 (.statx atFdcwd 0x6060 0 statxBasicStats.toUInt64 0x7000)
  let (_, rNull) := t.applySyscall 1 (.statx atFdcwd 0x6000 0 statxBasicStats.toUInt64 0)
  let (_, rReserved) := t.applySyscall 1
    (.statx atFdcwd 0x6000 0 (statxBasicStats.toUInt64 ||| 0x80000000) 0x7000)
  let t2' := t2
  let t3' := t3
  let t4' := t4
  match t1.find? 1, t2'.find? 1, t3'.find? 1, t4'.find? 1 with
  | some p1, some p2, some p3, some p4 =>
      let m1 := p1.machine.cpu.mem
      let m2 := p2.machine.cpu.mem
      let m3 := p3.machine.cpu.mem
      let m4 := p4.machine.cpu.mem
      rFile == 0 &&
      m1.read32 (0x7000 + UInt64.ofNat stxMaskOffset) == 0x7ff &&
      m1.read32 (0x7000 + UInt64.ofNat stxBlksizeOffset) == 4096 &&
      m1.read32 (0x7000 + UInt64.ofNat stxNlinkOffset) == 1 &&
      m1.read32 (0x7000 + UInt64.ofNat stxModeOffset) == statFileModeReg &&
      m1.read64 (0x7000 + UInt64.ofNat stxInoOffset) == 1 &&
      m1.read64 (0x7000 + UInt64.ofNat stxSizeOffset) == 4 &&
      m1.read64 (0x7000 + UInt64.ofNat stxBlocksOffset) == 1 &&
      m2.read32 (0x7100 + UInt64.ofNat stxModeOffset) == statFileModeDir &&
      m2.read32 (0x7100 + UInt64.ofNat stxNlinkOffset) == 2 &&
      m3.read32 (0x7200 + UInt64.ofNat stxModeOffset) == statFileModeLnk &&
      m3.read64 (0x7200 + UInt64.ofNat stxSizeOffset) == 9 &&
      m4.read32 (0x7300 + UInt64.ofNat stxModeOffset) == statFileModeReg &&
      m4.read64 (0x7300 + UInt64.ofNat stxSizeOffset) == 4 &&
      rMissing == errnoValue enoent && rNull == errnoValue efault &&
      rReserved == errnoValue einval
  | _, _, _, _ => false

theorem statx_basic_dir_symlink_metadata :
    statxCheck = true := by
  native_decide
