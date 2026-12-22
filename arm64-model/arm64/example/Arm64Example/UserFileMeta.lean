-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! File metadata and descriptor-control syscalls: fcntl (F_DUPFD/F_DUPFD_CLOEXEC,
    F_GETFD/F_SETFD, F_GETFL/F_SETFL with O_APPEND), truncate/ftruncate and
    fsync/fdatasync in the Arm64User model. -/

def metaDecodeState (nr a0 a1 a2 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2 }

def metaConstCheck : Bool :=
  sysFcntl == 25 && sysTruncate == 45 && sysFtruncate == 46 &&
  sysFsync == 82 && sysFdatasync == 83 &&
  fDupFd == 0 && fGetFd == 1 && fSetFd == 2 && fGetFl == 3 && fSetFl == 4 &&
  fDupFdCloexec == 1030 && fdCloexec == 1 &&
  oAppend == 0x400 && oNonblock == 0x800 && fcntlSetFlMask == 0xC00 &&
  openatSupportedFlagsMask == 0x84643 &&
  decodeSyscall (metaDecodeState 25 3 4 0x400) == .fcntl 3 4 0x400 &&
  decodeSyscall (metaDecodeState 45 0x6000 2 0) == .truncate 0x6000 2 &&
  decodeSyscall (metaDecodeState 46 3 3 0) == .ftruncate 3 3 &&
  decodeSyscall (metaDecodeState 82 3 0 0) == .fsync 3 &&
  decodeSyscall (metaDecodeState 83 3 0 0) == .fdatasync 3

theorem meta_constants_and_decode : metaConstCheck = true := by
  native_decide

def metaPutCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

def metaProcMem : Memory :=
  let m := Memory.zero
  let m := metaPutCStr m 0x6000 "meta.txt"
  let m := metaPutCStr m 0x6020 "missing.txt"
  let m := metaPutCStr m 0x6040 "dir"
  let m := fdWriteBytesAt m 0x6100 [88, 89]
  m

def metaSetup : ProcessTable :=
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := metaProcMem } } }
  { t1 with
      filesystem := [("meta.txt", [97, 98, 99, 100, 101, 102])],
      directories := ["dir"] }

def metaFcntlCheck : Bool :=
  let t := metaSetup
  let (t1, fd) := t.applySyscall 1 (.openat atFdcwd 0x6000 oRdwr 0)
  let (t2, rGetFd0) := t1.applySyscall 1 (.fcntl fd fGetFd 0)
  let (t3, rSetFd1) := t2.applySyscall 1 (.fcntl fd fSetFd fdCloexec)
  let (t4, rGetFd1) := t3.applySyscall 1 (.fcntl fd fGetFd 0)
  let (t5, rSetFd0) := t4.applySyscall 1 (.fcntl fd fSetFd 0)
  let (t6, rGetFd2) := t5.applySyscall 1 (.fcntl fd fGetFd 0)
  let (t7, rGetFl0) := t6.applySyscall 1 (.fcntl fd fGetFl 0)
  let (t8, rSetFl) := t7.applySyscall 1 (.fcntl fd fSetFl oAppend)
  let (t9, rGetFl1) := t8.applySyscall 1 (.fcntl fd fGetFl 0)
  let (t10, rDup) := t9.applySyscall 1 (.fcntl fd fDupFd 7)
  let (t11, rDupClo) := t10.applySyscall 1 (.fcntl fd fDupFdCloexec 8)
  let (_, rDupCloFd) := t11.applySyscall 1 (.fcntl 8 fGetFd 0)
  let (_, rDupArgBad) := t11.applySyscall 1 (.fcntl fd fDupFd 1024)
  let (_, rBadCmd) := t11.applySyscall 1 (.fcntl fd 999 0)
  let (_, rBadFd) := t11.applySyscall 1 (.fcntl 99 fGetFd 0)
  match t11.find? 1 with
  | none => false
  | some p =>
      fd == 3 && rGetFd0 == 0 && rSetFd1 == 0 && rGetFd1 == 1 &&
      rSetFd0 == 0 && rGetFd2 == 0 &&
      rGetFl0 == oRdwr && rSetFl == 0 && rGetFl1 == (oRdwr ||| oAppend) &&
      rDup == 7 && rDupClo == 8 && rDupCloFd == 1 &&
      p.fds.lookup 7 == some { kind := .file 1, cloexec := false } &&
      p.fds.lookup 8 == some { kind := .file 1, cloexec := true } &&
      rDupArgBad == errnoValue einval && rBadCmd == errnoValue einval &&
      rBadFd == errnoValue ebadf

theorem meta_fcntl_dupfd_cloexec_getfl_setfl :
    metaFcntlCheck = true := by
  native_decide

def metaTruncateCheck : Bool :=
  let t := metaSetup
  let (t1, fd) := t.applySyscall 1 (.openat atFdcwd 0x6000 oRdwr 0)
  let (t2, rFt1) := t1.applySyscall 1 (.ftruncate fd 3)
  let (t3, pos1) := t2.applySyscall 1 (.lseek fd 0 seekEnd)
  let (t4, rFt2) := t2.applySyscall 1 (.ftruncate fd 5)
  let (t5, pos2) := t4.applySyscall 1 (.lseek fd 0 seekEnd)
  let (t6, rTrunc) := t4.applySyscall 1 (.truncate 0x6000 2)
  let (t7, rStat) := t6.applySyscall 1 (.fstatat atFdcwd 0x6000 0x7000 0)
  let (_, rNeg) := t6.applySyscall 1 (.ftruncate fd 0xFFFFFFFFFFFFFFFF)
  let (_, rMiss) := t6.applySyscall 1 (.truncate 0x6020 1)
  let (_, rDir) := t6.applySyscall 1 (.truncate 0x6040 1)
  let (_, rFsync) := t6.applySyscall 1 (.fsync fd)
  let (_, rFdatasync) := t6.applySyscall 1 (.fdatasync fd)
  let (_, rFsyncBad) := t6.applySyscall 1 (.fsync 99)
  let (t8, rRdOnlyOpen) := t6.applySyscall 1 (.openat atFdcwd 0x6000 oRdonly 0)
  let (_, rRdOnlyTrunc) := t8.applySyscall 1 (.ftruncate rRdOnlyOpen 1)
  match t7.find? 1 with
  | some p7 =>
      let fs3 := t3.fsFind? "meta.txt"
      let fs5 := t5.fsFind? "meta.txt"
      let fs6 := t6.fsFind? "meta.txt"
      rFt1 == 0 && pos1 == 3 &&
      fs3 == some [97, 98, 99] &&
      rFt2 == 0 && pos2 == 5 &&
      fs5 == some [97, 98, 99, 0, 0] &&
      rTrunc == 0 && fs6 == some [97, 98] &&
      rStat == 0 &&
      p7.machine.cpu.mem.read64 (0x7000 + UInt64.ofNat statSizeOffset) == 2 &&
      rNeg == errnoValue einval && rMiss == errnoValue enoent &&
      rDir == errnoValue eisdir &&
      rFsync == 0 && rFdatasync == 0 && rFsyncBad == errnoValue ebadf &&
      rRdOnlyOpen == 4 && rRdOnlyTrunc == errnoValue ebadf
  | none => false

theorem meta_truncate_ftruncate_fsync :
    metaTruncateCheck = true := by
  native_decide

def metaAppendWriteCheck : Bool :=
  let t := metaSetup
  let (t1, fd) := t.applySyscall 1 (.openat atFdcwd 0x6000 (oRdwr ||| oAppend) 0)
  let (t2, rWr) := t1.applySyscall 1 (.write fd 0x6100 2)
  match t2.find? 1 with
  | none => false
  | some p =>
      let fdDesc := t2.openFiles.lookup 1
      rWr == 2 &&
      t2.fsFind? "meta.txt" == some [97, 98, 99, 100, 101, 102, 88, 89] &&
      fdDesc.map (fun d => d.offset) == some 8 &&
      fdDesc.map (fun d => d.statusFlags &&& fcntlSetFlMask) == some oAppend &&
      p.fds.lookup fd == some { kind := .file 1, cloexec := false }

theorem meta_open_append_and_write_setfl :
    metaAppendWriteCheck = true := by
  native_decide
