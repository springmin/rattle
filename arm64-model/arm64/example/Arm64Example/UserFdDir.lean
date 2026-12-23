-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! Linux fd-based directory/metadata syscalls: fchdir, fstat and faccessat2
    (AT_SYMLINK_NOFOLLOW/AT_EACCESS/AT_EMPTY_PATH) in the Arm64User model. -/

def fdDirDecodeState (nr a0 a1 a2 a3 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3 }

def fdDirConstCheck : Bool :=
  sysFchdir == 50 && sysFstat == 80 && sysFaccessat2 == 439 &&
  atEaccess == 0x200 && atEmptyPath == 0x1000 &&
  faccessat2SupportedFlagsMask == 0x1300 &&
  decodeSyscall (fdDirDecodeState 50 3 0 0 0) == .fchdir 3 &&
  decodeSyscall (fdDirDecodeState 80 3 0x7200 0 0) == .fstat 3 0x7200 &&
  decodeSyscall (fdDirDecodeState 439 atFdcwd 0x6020 4 0) ==
    .faccessat2 atFdcwd 0x6020 4 0

theorem fd_dir_constants_decode : fdDirConstCheck = true := by
  native_decide

def fdDirPutCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

def fdDirMem : Memory :=
  let m := Memory.zero
  let m := fdDirPutCStr m 0x6000 "dir"
  let m := fdDirPutCStr m 0x6010 "dir/sub"
  let m := fdDirPutCStr m 0x6020 "dir/file.txt"
  let m := fdDirPutCStr m 0x6030 "file.txt"
  let m := fdDirPutCStr m 0x6040 "link"
  let m := fdDirPutCStr m 0x6050 "dang"
  let m := fdDirPutCStr m 0x6060 "missing"
  m

def fdDirTable : ProcessTable :=
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := fdDirMem } } }
  { t1 with
      directories := ["dir", "dir/sub"]
      filesystem := [("dir/file.txt", [1, 2, 3, 4])]
      symlinks := [("link", "dir/file.txt"), ("dang", "missing")] }

def fdDirFchdirCheck : Bool :=
  let t := fdDirTable
  let (_, rBad) := t.applySyscall 1 (.fchdir 99)
  let (t1, fdDir) := t.applySyscall 1
    (.openat atFdcwd 0x6000 (oRdonly ||| oDirectory) 0)
  let (t2, rChdir) := t1.applySyscall 1 (.fchdir fdDir)
  let (t3, rGetcwd) := t2.applySyscall 1 (.getcwd 0x7000 64)
  let (t4, fdFile) := t3.applySyscall 1 (.openat atFdcwd 0x6030 oRdonly 0)
  let (t5, rRd) := t4.applySyscall 1 (.read fdFile 0x7100 4)
  let (_, rFileChdir) := t4.applySyscall 1 (.fchdir fdFile)
  match t3.find? 1, t5.find? 1 with
  | some p3, some p5 =>
      let m3 := p3.machine.cpu.mem
      let m5 := p5.machine.cpu.mem
      rBad == errnoValue ebadf && fdDir == 3 && rChdir == 0 &&
      rGetcwd == 5 &&
      fdReadBytesAt m3 0x7000 5 == [47, 100, 105, 114, 0] &&
      fdFile == 4 && rRd == 4 &&
      fdReadBytesAt m5 0x7100 4 == [1, 2, 3, 4] &&
      rFileChdir == errnoValue enotdir
  | _, _ => false

theorem fd_dir_fchdir : fdDirFchdirCheck = true := by
  native_decide

def fdDirFstatCheck : Bool :=
  let t := fdDirTable
  let (_, rBadFd) := t.applySyscall 1 (.fstat 99 0x7200)
  let (t1, fdFile) := t.applySyscall 1
    (.openat atFdcwd 0x6020 oRdonly 0)
  let (_, rFault) := t1.applySyscall 1 (.fstat fdFile 0)
  let (t2, rFile) := t1.applySyscall 1 (.fstat fdFile 0x7200)
  let (t3, fdDir) := t2.applySyscall 1
    (.openat atFdcwd 0x6000 (oRdonly ||| oDirectory) 0)
  let (t4, rDir) := t3.applySyscall 1 (.fstat fdDir 0x7300)
  match t4.find? 1 with
  | none => false
  | some p =>
      let m := p.machine.cpu.mem
      rBadFd == errnoValue ebadf && rFault == errnoValue efault &&
      rFile == 0 && rDir == 0 &&
      m.read32 (0x7200 + UInt64.ofNat statModeOffset) == statFileModeReg &&
      m.read64 (0x7200 + UInt64.ofNat statSizeOffset) == 4 &&
      m.read32 (0x7300 + UInt64.ofNat statModeOffset) == statFileModeDir

theorem fd_dir_fstat : fdDirFstatCheck = true := by
  native_decide

def fdDirFaccessat2Check : Bool :=
  let t := fdDirTable
  let (_, rFile) := t.applySyscall 1
    (.faccessat2 atFdcwd 0x6020 faccessRok 0)
  let (_, rFollow) := t.applySyscall 1
    (.faccessat2 atFdcwd 0x6040 faccessOk 0)
  let (_, rDangling) := t.applySyscall 1
    (.faccessat2 atFdcwd 0x6050 faccessOk 0)
  let (_, rNofollow) := t.applySyscall 1
    (.faccessat2 atFdcwd 0x6050 faccessOk atSymlinkNofollow)
  let (_, rEaccess) := t.applySyscall 1
    (.faccessat2 atFdcwd 0x6020 faccessRok atEaccess)
  let (_, rMissing) := t.applySyscall 1
    (.faccessat2 atFdcwd 0x6060 faccessOk 0)
  let (_, rBadMode) := t.applySyscall 1
    (.faccessat2 atFdcwd 0x6020 8 0)
  let (_, rBadFlags) := t.applySyscall 1
    (.faccessat2 atFdcwd 0x6020 faccessOk 0x400)
  let (_, rEmpty) := t.applySyscall 1
    (.faccessat2 atFdcwd 0x6070 faccessOk 0)
  let (_, rEmptyFault) := t.applySyscall 1
    (.faccessat2 atFdcwd 0x6070 faccessOk atEmptyPath)
  let (t1, fdFile) := t.applySyscall 1
    (.openat atFdcwd 0x6020 oRdonly 0)
  let (_, rEmptyFd) := t1.applySyscall 1
    (.faccessat2 fdFile 0x6070 faccessOk atEmptyPath)
  rFile == 0 && rFollow == 0 && rDangling == errnoValue enoent &&
  rNofollow == 0 && rEaccess == 0 && rMissing == errnoValue enoent &&
  rBadMode == errnoValue einval && rBadFlags == errnoValue einval &&
  rEmpty == errnoValue enoent && rEmptyFault == errnoValue ebadf &&
  rEmptyFd == 0

theorem fd_dir_faccessat2 : fdDirFaccessat2Check = true := by
  native_decide
