-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! fchown(55)/fchownat(54): ownership storage and stat/statx reporting,
    -1 sentinel partial updates, symlink nofollow/follow, AT_EMPTY_PATH,
    dirfd-relative resolution, rename remapping and DAC ownership checks. -/

def chDecodeState (nr a0 a1 a2 a3 a4 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3
      |>.set (x 4) a4 }

def chConstCheck : Bool :=
  sysFchownat == 54 && sysFchown == 55 &&
  decodeSyscall (chDecodeState 54 atFdcwd 0x6000 1000 2000 0) ==
    .fchownat atFdcwd 0x6000 1000 2000 0 &&
  decodeSyscall (chDecodeState 55 3 1000 2000 0 0) ==
    .fchown 3 1000 2000

theorem fchown_constants_and_decode : chConstCheck = true := by
  native_decide

def chPutCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

def chMem : Memory :=
  let m := Memory.zero
  let m := chPutCStr m 0x6000 "file.txt"
  let m := chPutCStr m 0x6010 "dir"
  let m := chPutCStr m 0x6020 "inner.txt"
  let m := chPutCStr m 0x6030 "link"
  let m := chPutCStr m 0x6040 "missing"
  let m := chPutCStr m 0x6050 "moved.txt"
  let m := chPutCStr m 0x6060 ""
  let m := chPutCStr m 0x6070 "dir/inner.txt"
  m

def chTable : ProcessTable :=
  let base : ProcessTable :=
    { filesystem := [("file.txt", [1, 2, 3]), ("dir/inner.txt", [4, 5])],
      directories := ["dir"],
      symlinks := [("link", "file.txt")] }
  let (t, _) := base.spawn
    { machine := { cpu := { mem := chMem } } }
  t

private def chOwnerAt (t : ProcessTable) (pathPtr buf flags : UInt64) :
    ProcessTable × UInt64 × UInt32 × UInt32 :=
  let (t', r) := t.applySyscall 1 (.fstatat atFdcwd pathPtr buf flags)
  match t'.find? 1 with
  | none => (t', r, 0, 0)
  | some p =>
      if r == 0 then
        (t', r,
          p.machine.cpu.mem.read32 (buf + UInt64.ofNat statUidOffset),
          p.machine.cpu.mem.read32 (buf + UInt64.ofNat statGidOffset))
      else (t', r, 0, 0)

private def chFstatOwnerAt (t : ProcessTable) (fd buf : UInt64) :
    ProcessTable × UInt64 × UInt32 × UInt32 :=
  let (t', r) := t.applySyscall 1 (.fstat fd buf)
  match t'.find? 1 with
  | none => (t', r, 0, 0)
  | some p =>
      if r == 0 then
        (t', r,
          p.machine.cpu.mem.read32 (buf + UInt64.ofNat statUidOffset),
          p.machine.cpu.mem.read32 (buf + UInt64.ofNat statGidOffset))
      else (t', r, 0, 0)

private def chStatxOwnerAt (t : ProcessTable) (pathPtr buf : UInt64) :
    ProcessTable × UInt64 × UInt32 × UInt32 :=
  let (t', r) := t.applySyscall 1 (.statx atFdcwd pathPtr 0 0 buf)
  match t'.find? 1 with
  | none => (t', r, 0, 0)
  | some p =>
      if r == 0 then
        (t', r,
          p.machine.cpu.mem.read32 (buf + UInt64.ofNat stxUidOffset),
          p.machine.cpu.mem.read32 (buf + UInt64.ofNat stxGidOffset))
      else (t', r, 0, 0)

def chRootCheck : Bool :=
  let t := chTable
  let (_, rBadFlags) :=
    t.applySyscall 1 (.fchownat atFdcwd 0x6000 1000 2000 0x8000)
  let (_, rNull) := t.applySyscall 1 (.fchownat atFdcwd 0 1000 2000 0)
  let (_, rMissing) := t.applySyscall 1 (.fchownat atFdcwd 0x6040 1000 2000 0)
  let (_, rBadDirfd) := t.applySyscall 1 (.fchownat 999 0x6000 1000 2000 0)
  let (tFile, rFile) := t.applySyscall 1 (.fchownat atFdcwd 0x6000 1000 2000 0)
  let (_, rStatFile, uidFile, gidFile) := chOwnerAt tFile 0x6000 0x7000 0
  let (_, rStatxFile, xuidFile, xgidFile) := chStatxOwnerAt tFile 0x6000 0x7100
  let (tOpen, fd) := tFile.applySyscall 1 (.openat atFdcwd 0x6000 oRdonly 0)
  let (tFd, rFd) := tOpen.applySyscall 1 (.fchown fd 2000 3000)
  let (_, rFstat, uidFd, gidFd) := chFstatOwnerAt tFd fd 0x7200
  let (tPart, rPart1) :=
    tFd.applySyscall 1 (.fchown fd 0xFFFFFFFFFFFFFFFF 4000)
  let (_, rFstatPart, uidPart, gidPart) := chFstatOwnerAt tPart fd 0x7210
  let (tPart2, rPart2) :=
    tPart.applySyscall 1 (.fchown fd 3000 0xFFFFFFFF)
  let (_, rFstatPart2, uidPart2, gidPart2) := chFstatOwnerAt tPart2 fd 0x7220
  let (tLink, rLink) :=
    tFile.applySyscall 1 (.fchownat atFdcwd 0x6030 7000 8000 atSymlinkNofollow)
  let (_, rLinkNoFollow, luid, lgid) :=
    chOwnerAt tLink 0x6030 0x7300 atSymlinkNofollow
  let (_, rTargetAfterLink, tuid, tgid) :=
    chOwnerAt tLink 0x6000 0x7310 0
  let (tFollow, rFollow) :=
    tLink.applySyscall 1 (.fchownat atFdcwd 0x6030 5000 6000 0)
  let (_, rTargetAfterFollow, tuid2, tgid2) :=
    chOwnerAt tFollow 0x6000 0x7320 0
  let (_, rLinkOwner, luid2, lgid2) :=
    chOwnerAt tFollow 0x6030 0x7330 atSymlinkNofollow
  let (tDir, rDir) :=
    tFile.applySyscall 1 (.fchownat atFdcwd 0x6010 111 222 0)
  let (_, rDirStat, duid, dgid) := chOwnerAt tDir 0x6010 0x7340 0
  let (tDirOpen, fdDir) := tDir.applySyscall 1 (.openat atFdcwd 0x6010 oRdonly 0)
  let (tRel, rRel) := tDirOpen.applySyscall 1 (.fchownat fdDir 0x6020 333 444 0)
  let (_, rRelStat, ruid, rgid) := chOwnerAt tRel 0x6070 0x7350 0
  let (_, rRelNotDir) :=
    tOpen.applySyscall 1 (.fchownat fd 0x6020 333 444 0)
  let (tEmpty, rEmpty) :=
    tOpen.applySyscall 1 (.fchownat fd 0x6060 555 666 atEmptyPath)
  let (_, rFstatEmpty, euid, egid) := chFstatOwnerAt tEmpty fd 0x7360
  let (_, rEmptyNoFlag) := tOpen.applySyscall 1 (.fchownat fd 0x6060 555 666 0)
  let (_, rEmptyBadFd) :=
    tOpen.applySyscall 1 (.fchownat 777 0x6060 555 666 atEmptyPath)
  let (tRen, rRename) :=
    tFile.applySyscall 1 (.renameat atFdcwd 0x6000 atFdcwd 0x6050)
  let (_, rMoved, muid, mgid) := chOwnerAt tRen 0x6050 0x7370 0
  rBadFlags == errnoValue einval && rNull == errnoValue efault &&
  rMissing == errnoValue enoent && rBadDirfd == errnoValue ebadf &&
  rFile == 0 && rStatFile == 0 && uidFile == 1000 && gidFile == 2000 &&
  rStatxFile == 0 && xuidFile == 1000 && xgidFile == 2000 &&
  fd == 3 && rFd == 0 && rFstat == 0 && uidFd == 2000 && gidFd == 3000 &&
  rPart1 == 0 && rFstatPart == 0 && uidPart == 2000 && gidPart == 4000 &&
  rPart2 == 0 && rFstatPart2 == 0 && uidPart2 == 3000 && gidPart2 == 4000 &&
  rLink == 0 && rLinkNoFollow == 0 && luid == 7000 && lgid == 8000 &&
  rTargetAfterLink == 0 && tuid == 1000 && tgid == 2000 &&
  rFollow == 0 && rTargetAfterFollow == 0 && tuid2 == 5000 && tgid2 == 6000 &&
  rLinkOwner == 0 && luid2 == 7000 && lgid2 == 8000 &&
  rDir == 0 && rDirStat == 0 && duid == 111 && dgid == 222 &&
  rRel == 0 && rRelStat == 0 && ruid == 333 && rgid == 444 &&
  rRelNotDir == errnoValue enotdir &&
  rEmpty == 0 && rFstatEmpty == 0 && euid == 555 && egid == 666 &&
  rEmptyNoFlag == errnoValue enoent && rEmptyBadFd == errnoValue ebadf &&
  rRename == 0 && rMoved == 0 && muid == 1000 && mgid == 2000

theorem fchown_root_semantics : chRootCheck = true := by
  native_decide

def chNonRootCheck : Bool :=
  let t := chTable
  let (tOwned, rSetup) := t.applySyscall 1 (.fchownat atFdcwd 0x6000 1000 2000 0)
  let (tGid, _) := tOwned.applySyscall 1 (.setgid 1000)
  let (tNon, _) := tGid.applySyscall 1 (.setuid 1000)
  let (tNonOpen, nfd) := tNon.applySyscall 1 (.openat atFdcwd 0x6000 oRdonly 0)
  let (_, rNonOther) :=
    tNon.applySyscall 1 (.fchownat atFdcwd 0x6070 1000 1000 0)
  let (tOwnerOk, rOwnerGid) :=
    tNonOpen.applySyscall 1 (.fchown nfd 0xFFFFFFFF 1000)
  let (_, rOwnerStat, ouid, ogid) := chFstatOwnerAt tOwnerOk nfd 0x7400
  let (_, rOwnerUid) :=
    tOwnerOk.applySyscall 1 (.fchown nfd 2000 0xFFFFFFFF)
  let (_, rOwnerBadGid) :=
    tOwnerOk.applySyscall 1 (.fchown nfd 0xFFFFFFFF 3000)
  let (tNon2, nfd2) := tNon.applySyscall 1 (.openat atFdcwd 0x6070 oRdonly 0)
  let (_, rNonFd) := tNon2.applySyscall 1 (.fchown nfd2 0 0)
  rSetup == 0 && rNonOther == errnoValue eperm &&
  rOwnerGid == 0 && rOwnerStat == 0 && ouid == 1000 && ogid == 1000 &&
  rOwnerUid == errnoValue eperm && rOwnerBadGid == errnoValue eperm &&
  rNonFd == errnoValue eperm

theorem fchown_nonroot_permissions : chNonRootCheck = true := by
  native_decide
