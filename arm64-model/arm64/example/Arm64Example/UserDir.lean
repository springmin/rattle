-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! Linux directory/path syscalls: mkdirat, symlinkat, readlinkat, getdents64,
    unlinkat, directory/symlink fstatat metadata and openat directory/symlink
    semantics in the Arm64User model. -/

def dirDecodeState (nr a0 a1 a2 a3 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3 }

def dirConstCheck : Bool :=
  sysMkdirat == 34 && sysUnlinkat == 35 && sysSymlinkat == 36 &&
  sysGetdents64 == 61 && sysReadlinkat == 78 &&
  oDirectory == 0x4000 && openatSupportedFlagsMask == 0x84643 &&
  atRemoveDir == 0x200 && atSymlinkNofollow == 0x100 &&
  dirent64NameOffset == 19 && dtDir == 4 && dtReg == 8 && dtLnk == 10 &&
  statFileModeDir == 0x41ED && statFileModeLnk == 0xA1FF &&
  eexist == 17 && enotdir == 20 && eisdir == 21 && enotempty == 39 &&
  direntReclen "a" == 24 && direntReclen "file.txt" == 32 &&
  decodeSyscall (dirDecodeState 34 atFdcwd 0x6000 0 0) == .mkdirat atFdcwd 0x6000 0 &&
  decodeSyscall (dirDecodeState 35 atFdcwd 0x6000 0 0) == .unlinkat atFdcwd 0x6000 0 &&
  decodeSyscall (dirDecodeState 36 0x6040 atFdcwd 0x6050 0) ==
    .symlinkat 0x6040 atFdcwd 0x6050 &&
  decodeSyscall (dirDecodeState 61 3 0x7000 4096 0) ==
    .getdents64 3 0x7000 4096 &&
  decodeSyscall (dirDecodeState 78 atFdcwd 0x6050 0x7200 32) ==
    .readlinkat atFdcwd 0x6050 0x7200 32

theorem dir_constants_and_decode : dirConstCheck = true := by
  native_decide

def putCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

def dirProcMem : Memory :=
  let m := Memory.zero
  let m := putCStr m 0x6000 "dir"
  let m := putCStr m 0x6010 "dir/file.txt"
  let m := putCStr m 0x6030 "dir/sub"
  let m := putCStr m 0x6040 "file.txt"
  let m := putCStr m 0x6050 "dir/link"
  let m := fdWriteBytesAt m 0x6100 [97, 98, 99]
  m

def dirSetup : ProcessTable :=
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := dirProcMem } } }
  t1

partial def readDirName (mem : Memory) (base : UInt64) (i : Nat)
    (acc : List UInt8) : String :=
  let b := mem.read8 (base + UInt64.ofNat dirent64NameOffset + UInt64.ofNat i)
  if b == 0 then String.fromUTF8! (ByteArray.mk acc.toArray)
  else readDirName mem base (i + 1) (acc ++ [b])

partial def readDirentsGo (mem : Memory) (addr : UInt64) (total : Nat)
    (off : Nat) (fuel : Nat) : List (String × UInt8) :=
  if fuel == 0 || off >= total then []
  else
    let base := addr + UInt64.ofNat off
    let reclen := (mem.read8 (base + 16)).toNat |||
      ((mem.read8 (base + 17)).toNat <<< 8)
    let dtype := mem.read8 (base + 18)
    (readDirName mem base 0 [], dtype) :: readDirentsGo mem addr total (off + reclen) (fuel - 1)

def readDirents (mem : Memory) (addr : UInt64) (total : Nat) : List (String × UInt8) :=
  readDirentsGo mem addr total 0 32

def dirHasEntry (entries : List (String × UInt8)) (name : String) (dtype : UInt8) : Bool :=
  entries.any (fun e => e.1 == name && e.2 == dtype)

def dirCreateListCheck : Bool :=
  let t := dirSetup
  let (t1, rMkdir) := t.applySyscall 1 (.mkdirat atFdcwd 0x6000 0x1ED)
  let (_, rDup) := t1.applySyscall 1 (.mkdirat atFdcwd 0x6000 0x1ED)
  let (t2, rSub) := t1.applySyscall 1 (.mkdirat atFdcwd 0x6030 0x1ED)
  let (t3, fdFile) := t2.applySyscall 1 (.openat atFdcwd 0x6010 (oCreat ||| oRdwr) 0x1A4)
  let (t4, rWr) := t3.applySyscall 1 (.write fdFile 0x6100 3)
  let (t5, rPos) := t4.applySyscall 1 (.lseek fdFile 0 seekSet)
  let (t6, rRd) := t5.applySyscall 1 (.read fdFile 0x6200 3)
  let (t7, _) := t6.applySyscall 1 (.close fdFile)
  let (t8, fdDir) := t7.applySyscall 1 (.openat atFdcwd 0x6000 (oRdonly ||| oDirectory) 0)
  let (t9, rDents) := t8.applySyscall 1 (.getdents64 fdDir 0x7000 4096)
  let (_, rEof) := t9.applySyscall 1 (.getdents64 fdDir 0x7800 4096)
  let (t10, rSubStat) := t8.applySyscall 1 (.fstatat atFdcwd 0x6030 0x7300 0)
  let (_, rNotDir) := t.applySyscall 1
    (.mkdirat atFdcwd 0x6010 0x1ED)
  match t6.find? 1, t9.find? 1, t10.find? 1 with
  | some p6, some p9, some p10 =>
      let entries := readDirents p9.machine.cpu.mem 0x7000 rDents.toNat
      let m6 := p6.machine.cpu.mem
      rMkdir == 0 && rDup == errnoValue eexist && rSub == 0 &&
      fdFile == 3 && rWr == 3 && rPos == 0 && rRd == 3 &&
      fdDir == 3 && rDents >= 24 && rEof == 0 &&
      fdReadBytesAt m6 0x6200 3 == [97, 98, 99] &&
      dirHasEntry entries "." dtDir && dirHasEntry entries ".." dtDir &&
      dirHasEntry entries "file.txt" dtReg && dirHasEntry entries "sub" dtDir &&
      rSubStat == 0 &&
      p10.machine.cpu.mem.read32 (0x7300 + UInt64.ofNat statModeOffset) == statFileModeDir &&
      p10.machine.cpu.mem.read32 (0x7300 + UInt64.ofNat statNlinkOffset) == 2 &&
      rNotDir == errnoValue enoent
  | _, _, _ => false

theorem dir_mkdir_file_getdents_fstat : dirCreateListCheck = true := by
  native_decide

def dirSymlinkReadCheck : Bool :=
  let t := dirSetup
  let (t1, _) := t.applySyscall 1 (.mkdirat atFdcwd 0x6000 0x1ED)
  let (t2, fdFile) := t1.applySyscall 1 (.openat atFdcwd 0x6010 (oCreat ||| oRdwr) 0x1A4)
  let (t3, _) := t2.applySyscall 1 (.write fdFile 0x6100 3)
  let (t4, _) := t3.applySyscall 1 (.close fdFile)
  let (t5, rLink) := t4.applySyscall 1 (.symlinkat 0x6040 atFdcwd 0x6050)
  let (_, rDupLink) := t5.applySyscall 1 (.symlinkat 0x6040 atFdcwd 0x6050)
  let (t6, rReadLink) := t5.applySyscall 1 (.readlinkat atFdcwd 0x6050 0x7200 32)
  let (t6b, rTrunc) := t6.applySyscall 1 (.readlinkat atFdcwd 0x6050 0x7240 3)
  let (_, rBadLink) := t6b.applySyscall 1 (.readlinkat atFdcwd 0x6010 0x7200 32)
  let (_, rMissing) := t6b.applySyscall 1 (.readlinkat atFdcwd 0x6060 0x7200 32)
  let (t7, fdLink) := t6b.applySyscall 1 (.openat atFdcwd 0x6050 oRdonly 0)
  let (t8, rRd) := t7.applySyscall 1 (.read fdLink 0x6200 3)
  let (t9, rLstat) := t6b.applySyscall 1
    (.fstatat atFdcwd 0x6050 0x7400 atSymlinkNofollow)
  let (t10, rStatFollow) := t6b.applySyscall 1 (.fstatat atFdcwd 0x6050 0x7500 0)
  match t6b.find? 1, t8.find? 1, t9.find? 1, t10.find? 1 with
  | some p6, some p8, some p9, some p10 =>
      let m6 := p6.machine.cpu.mem
      let m8 := p8.machine.cpu.mem
      let m9 := p9.machine.cpu.mem
      let m10 := p10.machine.cpu.mem
      rLink == 0 && rDupLink == errnoValue eexist &&
      fdLink == 3 && rRd == 3 &&
      fdReadBytesAt m8 0x6200 3 == [97, 98, 99] &&
      rReadLink == 8 &&
      String.fromUTF8! (ByteArray.mk (fdReadBytesAt m6 0x7200 8).toArray) == "file.txt" &&
      rTrunc == 3 &&
      String.fromUTF8! (ByteArray.mk (fdReadBytesAt m6 0x7240 3).toArray) == "fil" &&
      rBadLink == errnoValue einval && rMissing == errnoValue enoent &&
      rLstat == 0 &&
      m9.read32 (0x7400 + UInt64.ofNat statModeOffset) == statFileModeLnk &&
      m9.read64 (0x7400 + UInt64.ofNat statSizeOffset) == 8 &&
      rStatFollow == 0 &&
      m10.read32 (0x7500 + UInt64.ofNat statModeOffset) == statFileModeReg &&
      m10.read64 (0x7500 + UInt64.ofNat statSizeOffset) == 3
  | _, _, _, _ => false

theorem dir_symlink_readlink_open_follow_fstat : dirSymlinkReadCheck = true := by
  native_decide

def dirUnlinkCheck : Bool :=
  let t := dirSetup
  let (t1, _) := t.applySyscall 1 (.mkdirat atFdcwd 0x6000 0x1ED)
  let (t2, _) := t1.applySyscall 1 (.mkdirat atFdcwd 0x6030 0x1ED)
  let (t3, fdFile) := t2.applySyscall 1 (.openat atFdcwd 0x6010 (oCreat ||| oRdwr) 0x1A4)
  let (t4, _) := t3.applySyscall 1 (.close fdFile)
  let (t5, _) := t4.applySyscall 1 (.symlinkat 0x6040 atFdcwd 0x6050)
  let (_, rUnlinkDir) := t5.applySyscall 1 (.unlinkat atFdcwd 0x6000 0)
  let (_, rNotDir) := t5.applySyscall 1 (.unlinkat atFdcwd 0x6010 atRemoveDir)
  let (_, rNotEmpty) := t5.applySyscall 1 (.unlinkat atFdcwd 0x6000 atRemoveDir)
  let (_, rBadFlags) := t5.applySyscall 1 (.unlinkat atFdcwd 0x6010 0x400)
  let (t6, rUnlinkLink) := t5.applySyscall 1 (.unlinkat atFdcwd 0x6050 0)
  let (_, rLinkAgain) := t6.applySyscall 1 (.unlinkat atFdcwd 0x6050 0)
  let (t7, rUnlinkFile) := t6.applySyscall 1 (.unlinkat atFdcwd 0x6010 0)
  let (t8, rUnlinkSub) := t7.applySyscall 1 (.unlinkat atFdcwd 0x6030 atRemoveDir)
  let (t9, rUnlinkDir2) := t8.applySyscall 1 (.unlinkat atFdcwd 0x6000 atRemoveDir)
  let (_, rOpenGone) := t9.applySyscall 1
    (.openat atFdcwd 0x6000 (oRdonly ||| oDirectory) 0)
  rUnlinkDir == errnoValue eisdir && rNotDir == errnoValue enotdir &&
  rNotEmpty == errnoValue enotempty && rBadFlags == errnoValue einval &&
  rUnlinkLink == 0 && rLinkAgain == errnoValue enoent &&
  rUnlinkFile == 0 && rUnlinkSub == 0 && rUnlinkDir2 == 0 &&
  rOpenGone == errnoValue enoent &&
  t9.directories.isEmpty && t9.filesystem.isEmpty && t9.symlinks.isEmpty

theorem dir_unlinkat_file_link_directory_errors : dirUnlinkCheck = true := by
  native_decide
