-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! fchmodat2(452): flags validation, symlink handling, AT_EMPTY_PATH,
    dirfd-relative resolution and ownership checks. -/

def fc2DecodeState (nr a0 a1 a2 a3 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3 }

def fc2ConstCheck : Bool :=
  sysFchmodat2 == 452 && fchmodat2SupportedFlagsMask == 0x1100 &&
  atSymlinkNofollow == 0x100 && atEmptyPath == 0x1000 &&
  decodeSyscall (fc2DecodeState 452 atFdcwd 0x6000 0x1A4 0) ==
    .fchmodat2 atFdcwd 0x6000 0x1A4 0 &&
  decodeSyscall (fc2DecodeState 452 3 0x6010 0x180 0x1000) ==
    .fchmodat2 3 0x6010 0x180 0x1000

theorem fchmodat2_constants_and_decode : fc2ConstCheck = true := by
  native_decide

def fc2PutCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

def fc2Mem : Memory :=
  let m := Memory.zero
  let m := fc2PutCStr m 0x6000 "file.txt"
  let m := fc2PutCStr m 0x6010 "dir"
  let m := fc2PutCStr m 0x6020 "inner.txt"
  let m := fc2PutCStr m 0x6030 "link"
  let m := fc2PutCStr m 0x6040 "missing"
  let m := fc2PutCStr m 0x6050 "dir/inner.txt"
  let m := fc2PutCStr m 0x6060 ""
  m

def fc2Table : ProcessTable :=
  let base : ProcessTable :=
    { filesystem := [("file.txt", [1, 2, 3]), ("dir/inner.txt", [4, 5])],
      directories := ["dir"],
      symlinks := [("link", "file.txt")] }
  let (t, _) := base.spawn
    { machine := { cpu := { mem := fc2Mem } } }
  t

private def fc2ModeAt (t : ProcessTable) (pathPtr buf : UInt64) :
    ProcessTable × UInt64 × Option UInt32 :=
  let (t', r) := t.applySyscall 1 (.fstatat atFdcwd pathPtr buf 0)
  match t'.find? 1 with
  | none => (t', r, none)
  | some p =>
      if r == 0 then
        (t', r, some (p.machine.cpu.mem.read32
          (buf + UInt64.ofNat statModeOffset)))
      else (t', r, none)

def fc2RootCheck : Bool :=
  let t := fc2Table
  let (_, rBadFlags) := t.applySyscall 1 (.fchmodat2 atFdcwd 0x6000 0x180 0x80000000)
  let (_, rNull) := t.applySyscall 1 (.fchmodat2 atFdcwd 0 0x180 0)
  let (_, rMissing) := t.applySyscall 1 (.fchmodat2 atFdcwd 0x6040 0x180 0)
  let (tNormal, rNormal) := t.applySyscall 1 (.fchmodat2 atFdcwd 0x6000 0x180 0)
  let (tNormal, rNormalStat, modeNormal) := fc2ModeAt tNormal 0x6000 0x7000
  let (tHigh, rHigh) := t.applySyscall 1 (.fchmodat2 atFdcwd 0x6000 0x101A0 0)
  let (tHigh, rHighStat, modeHigh) := fc2ModeAt tHigh 0x6000 0x7010
  let (tDir, rDir) := t.applySyscall 1 (.fchmodat2 atFdcwd 0x6010 0x1C0 0)
  let (tDir, rDirStat, modeDir) := fc2ModeAt tDir 0x6010 0x7020
  let (tFollow, rFollow) := t.applySyscall 1 (.fchmodat2 atFdcwd 0x6030 0x1A4 0)
  let (tFollow, rFollowStat, modeFollow) := fc2ModeAt tFollow 0x6000 0x7030
  let (tNoFollowLink, rNoFollowLink) :=
    t.applySyscall 1 (.fchmodat2 atFdcwd 0x6030 0x180 atSymlinkNofollow)
  let (tNoFollowLink, rNoFollowStat, modeNoFollowLink) :=
    fc2ModeAt tNoFollowLink 0x6000 0x7040
  let (tNoFollowFile, rNoFollowFile) :=
    t.applySyscall 1 (.fchmodat2 atFdcwd 0x6000 0x184 atSymlinkNofollow)
  let (tNoFollowFile, rNoFollowFileStat, modeNoFollowFile) :=
    fc2ModeAt tNoFollowFile 0x6000 0x7050
  let (tOpen, fdFile) := t.applySyscall 1 (.openat atFdcwd 0x6000 oRdonly 0)
  let (_, rEmptyNoFlag) := tOpen.applySyscall 1 (.fchmodat2 fdFile 0x6060 0x1A0 0)
  let (tEmpty, rEmpty) :=
    tOpen.applySyscall 1 (.fchmodat2 fdFile 0x6060 0x180 atEmptyPath)
  let (tEmpty, rEmptyStat, modeEmpty) := fc2ModeAt tEmpty 0x6000 0x7060
  let (_, rEmptyBadFd) :=
    tOpen.applySyscall 1 (.fchmodat2 999 0x6060 0x1A0 atEmptyPath)
  let (tDirOpen, fdDir) := t.applySyscall 1 (.openat atFdcwd 0x6010 oRdonly 0)
  let (tRel, rRel) :=
    tDirOpen.applySyscall 1 (.fchmodat2 fdDir 0x6020 0x180 0)
  let (tRel, rRelStat, modeRel) := fc2ModeAt tRel 0x6050 0x7070
  let (_, rRelBadFd) :=
    tDirOpen.applySyscall 1 (.fchmodat2 998 0x6020 0x180 0)
  let (_, rRelNotDir) :=
    tOpen.applySyscall 1 (.fchmodat2 fdFile 0x6020 0x180 0)
  rBadFlags == errnoValue einval && rNull == errnoValue efault &&
  rMissing == errnoValue enoent &&
  rNormal == 0 && rNormalStat == 0 && modeNormal == some 0x8180 &&
  rHigh == 0 && rHighStat == 0 && modeHigh == some 0x81A0 &&
  rDir == 0 && rDirStat == 0 && modeDir == some 0x41C0 &&
  rFollow == 0 && rFollowStat == 0 && modeFollow == some 0x81A4 &&
  rNoFollowLink == errnoValue eopnotsupp &&
  rNoFollowStat == 0 && modeNoFollowLink == some 0x81A4 &&
  rNoFollowFile == 0 && rNoFollowFileStat == 0 &&
  modeNoFollowFile == some 0x8184 &&
  rEmptyNoFlag == errnoValue enoent &&
  rEmpty == 0 && rEmptyStat == 0 && modeEmpty == some 0x8180 &&
  rEmptyBadFd == errnoValue ebadf &&
  fdFile == 3 && fdDir == 3 &&
  rRel == 0 && rRelStat == 0 && modeRel == some 0x8180 &&
  rRelBadFd == errnoValue ebadf && rRelNotDir == errnoValue enotdir

theorem fchmodat2_root_semantics : fc2RootCheck = true := by
  native_decide

def fc2NonRootCheck : Bool :=
  let (t, _) := fc2Table.applySyscall 1 (.setuid 1000)
  let (_, rPath) := t.applySyscall 1 (.fchmodat2 atFdcwd 0x6000 0x180 0)
  let (tOpen, fd) := t.applySyscall 1 (.openat atFdcwd 0x6000 oRdonly 0)
  let (_, rEmpty) := tOpen.applySyscall 1 (.fchmodat2 fd 0x6060 0x180 atEmptyPath)
  let (_, rNoFollow) :=
    t.applySyscall 1 (.fchmodat2 atFdcwd 0x6000 0x180 atSymlinkNofollow)
  rPath == errnoValue eperm && rEmpty == errnoValue eperm &&
  rNoFollow == errnoValue eperm

theorem fchmodat2_nonroot_eperm : fc2NonRootCheck = true := by
  native_decide
