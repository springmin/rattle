-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! Extended attributes: setxattr/lsetxattr/fsetxattr, getxattr/lgetxattr/
    fgetxattr, listxattr/llistxattr/flistxattr, removexattr/lremovexattr/
    fremovexattr with value/list size queries, ERANGE, EEXIST/ENODATA flags,
    fd validation, rename persistence and unlink removal. -/

def xaState (nr a0 a1 a2 a3 a4 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3
      |>.set (x 4) a4 }

def xaConstCheck : Bool :=
  sysSetxattr == 5 && sysLsetxattr == 6 && sysFsetxattr == 7 &&
  sysGetxattr == 8 && sysLgetxattr == 9 && sysFgetxattr == 10 &&
  sysListxattr == 11 && sysLlistxattr == 12 && sysFlistxattr == 13 &&
  sysRemovexattr == 14 && sysLremovexattr == 15 && sysFremovexattr == 16 &&
  xattrCreate == 1 && xattrReplace == 2 && xattrSupportedFlagsMask == 3 &&
  xattrNameMaxLen == 255 && xattrValueMaxLen == 65536 && enodata == 61 &&
  decodeSyscall (xaState 5 0x6000 0x6100 0x6200 5 0) ==
    .setxattr 0x6000 0x6100 0x6200 5 0 &&
  decodeSyscall (xaState 7 3 0x6100 0x6200 5 1) ==
    .fsetxattr 3 0x6100 0x6200 5 1 &&
  decodeSyscall (xaState 10 3 0x6100 0x6300 8 0) ==
    .fgetxattr 3 0x6100 0x6300 8 &&
  decodeSyscall (xaState 13 3 0x6340 32 0 0) ==
    .flistxattr 3 0x6340 32 &&
  decodeSyscall (xaState 16 3 0x6100 0 0 0) ==
    .fremovexattr 3 0x6100

theorem xattr_constants_and_decode : xaConstCheck = true := by
  native_decide

def xaPutCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

def xaMem : Memory :=
  let m := Memory.zero
  let m := xaPutCStr m 0x6000 "x.txt"
  let m := xaPutCStr m 0x6010 "y.txt"
  let m := xaPutCStr m 0x6020 "missing"
  let m := xaPutCStr m 0x6100 "user.a"
  let m := xaPutCStr m 0x6110 "user.b"
  let m := xaPutCStr m 0x6120 "user.missing"
  let m := xaPutCStr m 0x6130 ""
  let m := xaPutCStr m 0x6140 "user.f"
  let m := xaPutCStr m 0x6150 "user.rename"
  let m := xaPutCStr m 0x6160 "user.unlink"
  let m := xaPutCStr m 0x6170 "user.exec"
  let m := xaPutCStr m 0x6200 "hello"
  let m := xaPutCStr m 0x6210 "xy"
  let m := xaPutCStr m 0x6220 "abc"
  m

def xaSetup : ProcessTable :=
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := xaMem } } }
  { t1 with filesystem := [("x.txt", [1])] }

private def xaMemOf (t : ProcessTable) : Memory :=
  match t.find? 1 with
  | some p => p.machine.cpu.mem
  | none => Memory.zero

def xaCheck : Bool :=
  let t := xaSetup
  let (tOpen, fd) := t.applySyscall 1 (.openat atFdcwd 0x6000 oRdwr 0)
  let (tSetA, rSetA) := tOpen.applySyscall 1
    (.setxattr 0x6000 0x6100 0x6200 5 0)
  let (_, rGetSize) := tSetA.applySyscall 1
    (.getxattr 0x6000 0x6100 0 0)
  let (tGet, rGet) := tSetA.applySyscall 1
    (.getxattr 0x6000 0x6100 0x6300 5)
  let mGet := xaMemOf tGet
  let (_, rGetSmall) := tSetA.applySyscall 1
    (.getxattr 0x6000 0x6100 0x6300 3)
  let (_, rGetNull) := tSetA.applySyscall 1
    (.getxattr 0x6000 0x6100 0 5)
  let (_, rGetMiss) := tSetA.applySyscall 1
    (.getxattr 0x6000 0x6120 0x6300 0)
  let (_, rCreateDup) := tSetA.applySyscall 1
    (.setxattr 0x6000 0x6100 0x6200 5 xattrCreate)
  let (_, rReplaceMiss) := tSetA.applySyscall 1
    (.setxattr 0x6000 0x6120 0x6200 5 xattrReplace)
  let (_, rBadFlags) := tSetA.applySyscall 1
    (.setxattr 0x6000 0x6100 0x6200 5 4)
  let (_, rSetNullVal) := tSetA.applySyscall 1
    (.setxattr 0x6000 0x6100 0 5 0)
  let (_, rSetMissPath) := tSetA.applySyscall 1
    (.setxattr 0x6020 0x6100 0x6200 5 0)
  let (_, rSetEmptyName) := tSetA.applySyscall 1
    (.setxattr 0x6000 0x6130 0x6200 5 0)
  let (tSetB, rSetB) := tSetA.applySyscall 1
    (.setxattr 0x6000 0x6110 0x6210 2 0)
  let (_, rListSize) := tSetB.applySyscall 1
    (.listxattr 0x6000 0 0)
  let (tList, rList) := tSetB.applySyscall 1
    (.listxattr 0x6000 0x6340 14)
  let mList := xaMemOf tList
  let (_, rListSmall) := tSetB.applySyscall 1
    (.listxattr 0x6000 0x6340 10)
  let (_, rListNull) := tSetB.applySyscall 1
    (.listxattr 0x6000 0 14)
  let (tRm, rRm) := tList.applySyscall 1 (.removexattr 0x6000 0x6100)
  let (_, rRmAgain) := tRm.applySyscall 1 (.removexattr 0x6000 0x6100)
  let (tLset, rLset) := tRm.applySyscall 1
    (.lsetxattr 0x6000 0x6140 0x6220 3 0)
  let (tFget, rFget) := tLset.applySyscall 1
    (.fgetxattr fd 0x6140 0x6300 3)
  let mFget := xaMemOf tFget
  let (_, rFlistSize) := tFget.applySyscall 1 (.flistxattr fd 0 0)
  let (tFrm, rFrm) := tFget.applySyscall 1 (.fremovexattr fd 0x6140)
  let (_, rFgetMiss) := tFrm.applySyscall 1
    (.fgetxattr fd 0x6140 0x6300 3)
  let (_, rBadFd) := t.applySyscall 1
    (.fgetxattr 99 0x6140 0x6300 3)
  let (_, rStdoutFd) := t.applySyscall 1
    (.fsetxattr 1 0x6140 0x6220 3 0)
  let (tRenSrc, rRenSrc) := tRm.applySyscall 1
    (.setxattr 0x6000 0x6150 0x6210 2 0)
  let (tRen, rRen) := tRenSrc.applySyscall 1
    (.renameat atFdcwd 0x6000 atFdcwd 0x6010)
  let (_, rRenGet) := tRen.applySyscall 1
    (.getxattr 0x6010 0x6150 0x6300 2)
  let (_, rOldGone) := tRen.applySyscall 1
    (.getxattr 0x6000 0x6150 0x6300 2)
  let (tUn, rUn) := tOpen.applySyscall 1
    (.setxattr 0x6000 0x6160 0x6210 2 0)
  let (tUnlink, rUnlink) := tUn.applySyscall 1
    (.unlinkat atFdcwd 0x6000 0)
  let (_, rUnGone) := tUnlink.applySyscall 1
    (.getxattr 0x6000 0x6160 0x6300 2)
  rSetA == 0 && rGetSize == 5 && rGet == 5 &&
  fdReadBytesAt mGet 0x6300 5 == "hello".toUTF8.toList &&
  rGetSmall == errnoValue erange && rGetNull == errnoValue efault &&
  rGetMiss == errnoValue enodata && rCreateDup == errnoValue eexist &&
  rReplaceMiss == errnoValue enodata && rBadFlags == errnoValue einval &&
  rSetNullVal == errnoValue efault &&
  rSetMissPath == errnoValue enoent && rSetEmptyName == errnoValue erange &&
  rSetB == 0 && rListSize == 14 && rList == 14 &&
  fdReadBytesAt mList 0x6340 14 ==
    ("user.a".toUTF8.toList ++ [0] ++ "user.b".toUTF8.toList ++ [0]) &&
  rListSmall == errnoValue erange && rListNull == errnoValue efault &&
  rRm == 0 && rRmAgain == errnoValue enodata &&
  rLset == 0 && rFget == 3 &&
  fdReadBytesAt mFget 0x6300 3 == "abc".toUTF8.toList &&
  rFlistSize > 0 && rFrm == 0 && rFgetMiss == errnoValue enodata &&
  rBadFd == errnoValue ebadf && rStdoutFd == errnoValue ebadf &&
  rRenSrc == 0 && rRen == 0 && rRenGet == 2 && rOldGone == errnoValue enoent &&
  rUn == 0 && rUnlink == 0 && rUnGone == errnoValue enoent

theorem xattr_semantics : xaCheck = true := by
  native_decide
