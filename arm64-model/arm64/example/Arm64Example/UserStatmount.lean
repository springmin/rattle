-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! statmount(457) and listmount(458) core subset: mnt_id_req validation,
    statmount fixed fields/request-mask filtering/string offsets and size,
    listmount root enumeration/pagination/reverse ordering and error paths. -/

def stmDecodeState (nr a0 a1 a2 a3 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3 }

def stmConstCheck : Bool :=
  sysStatmount == 457 && sysListmount == 458 && mntIdReqSizeVer0 == 24 &&
  lsmtRoot == 0xFFFFFFFFFFFFFFFF && statmountSupportedMask == 63 &&
  statmountStructSize == 512 && statmountStrOffset == 512 &&
  statmountFsTypeOffset == 36 && statmountMntRootOffset == 104 &&
  statmountMntPointOffset == 108 && listmountReverse == 1 &&
  eoverflow == 75 &&
  decodeSyscall (stmDecodeState 457 0x7000 0x8000 1024 0) ==
    .statmount 0x7000 0x8000 1024 0 &&
  decodeSyscall (stmDecodeState 458 0x7100 0x9000 4 1) ==
    .listmount 0x7100 0x9000 4 1

theorem statmount_constants_and_decode : stmConstCheck = true := by
  native_decide

def stmPutCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

def stmReq (m : Memory) (addr mntId param : UInt64) : Memory :=
  let m := m.write32 addr 24
  let m := m.write32 (addr + 4) 0
  let m := m.write64 (addr + 8) mntId
  m.write64 (addr + 16) param

def stmMemory : Memory :=
  let m := Memory.zero
  let m := stmPutCStr m 0x6000 "tmpfs"
  let m := stmPutCStr m 0x60F0 ""
  let m := stmPutCStr m 0x6100 "/"
  let m := stmReq m 0x7000 1 63
  let m := stmReq m 0x7020 1 2
  let m := stmReq m 0x7040 1 8
  let m := (stmReq m 0x7060 1 63).write32 0x7064 1
  let m := (stmReq m 0x7080 1 63).write32 0x7080 23
  let m := stmReq m 0x70A0 1 64
  let m := stmReq m 0x70C0 99 63
  let m := stmReq m 0x70E0 lsmtRoot 63
  let m := stmReq m 0x7100 lsmtRoot 0
  let m := stmReq m 0x7120 lsmtRoot 1
  let m := stmReq m 0x7140 1 0
  let m := stmReq m 0x7160 99 0
  let m := (stmReq m 0x7180 lsmtRoot 0).write32 0x7184 1
  m.write32 0x71A0 23

def stmMem (t : ProcessTable) : Memory :=
  match t.find? 1 with
  | some p => p.machine.cpu.mem
  | none => Memory.zero

def stmCheck : Bool :=
  let (t0, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := stmMemory } } }
  let (tFs, _) := t0.applySyscall 1 (.fsopen 0x6000 0)
  let (tCreated, _) := tFs.applySyscall 1 (.fsconfig 3 fsconfigCmdCreate 0 0 0)
  let (tMount, _) := tCreated.applySyscall 1 (.fsmount 3 0 mountAttrNodev)
  let (tOne, _) := tMount.applySyscall 1
    (.moveMount 4 0x60F0 atFdcwd 0x6100 moveMountFEmptyPath)
  let (tTwo, rOpen) := tOne.applySyscall 1 (.openTree atFdcwd 0x6100 0)
  -- statmount full mask
  let (tAll, rAll) := tOne.applySyscall 1
    (.statmount 0x7000 0x8000 1024 0)
  let mAll := stmMem tAll
  let allOk := rAll == 0 &&
    mAll.read32 0x8000 == 522 &&
    mAll.read64 0x8008 == 63 &&
    mAll.read32 0x8010 == 0 && mAll.read32 0x8014 == 1 &&
    mAll.read64 0x8018 == 0x01021994 &&
    mAll.read32 0x8020 == 0 &&
    mAll.read32 0x8024 == 0 &&
    mAll.read64 0x8028 == 1 && mAll.read64 0x8030 == 0 &&
    mAll.read32 0x8038 == 1 && mAll.read32 0x803C == 0 &&
    mAll.read64 0x8040 == mountAttrNodev &&
    mAll.read64 0x8048 == 0 && mAll.read64 0x8050 == 0 &&
    mAll.read64 0x8058 == 0 && mAll.read64 0x8060 == 0 &&
    mAll.read32 0x8068 == 6 && mAll.read32 0x806C == 8 &&
    readCStringAt mAll 0x8200 == some "tmpfs" &&
    readCStringAt mAll 0x8206 == some "/" &&
    readCStringAt mAll 0x8208 == some "."
  -- basic-only mask: total 512, no strings, fixed fields only
  let (tBasic, rBasic) := tOne.applySyscall 1
    (.statmount 0x7020 0x8000 1024 0)
  let mBasic := stmMem tBasic
  let basicOk := rBasic == 0 && mBasic.read32 0x8000 == 512 &&
    mBasic.read64 0x8008 == 2 &&
    mBasic.read64 0x8028 == 1 && mBasic.read64 0x8040 == mountAttrNodev &&
    mBasic.read32 0x8024 == 0
  -- root-only mask: root string at offset 0, total 514
  let (tRoot, rRoot) := tOne.applySyscall 1
    (.statmount 0x7040 0x8000 1024 0)
  let mRoot := stmMem tRoot
  let rootOk := rRoot == 0 && mRoot.read32 0x8000 == 514 &&
    mRoot.read64 0x8008 == 8 && mRoot.read32 0x8068 == 0 &&
    readCStringAt mRoot 0x8200 == some "/"
  -- LSMT_ROOT special id maps to mount 1
  let (tLsmt, rLsmt) := tOne.applySyscall 1
    (.statmount 0x70E0 0x8000 1024 0)
  let lsmtOk := rLsmt == 0 && (stmMem tLsmt).read64 0x8028 == 1
  -- statmount validation errors
  let (_, rBadSpare) := tOne.applySyscall 1 (.statmount 0x7060 0x8000 1024 0)
  let (_, rSmallReq) := tOne.applySyscall 1 (.statmount 0x7080 0x8000 1024 0)
  let (_, rBadMask) := tOne.applySyscall 1 (.statmount 0x70A0 0x8000 1024 0)
  let (_, rMissing) := tOne.applySyscall 1 (.statmount 0x70C0 0x8000 1024 0)
  let (_, rSmallBuf) := tOne.applySyscall 1 (.statmount 0x7000 0x8000 521 0)
  let (_, rBadFlags) := tOne.applySyscall 1 (.statmount 0x7000 0x8000 1024 1)
  let (_, rNullReq) := tOne.applySyscall 1 (.statmount 0 0x8000 1024 0)
  let (_, rNullBuf) := tOne.applySyscall 1 (.statmount 0x7000 0 1024 0)
  let statErrors := rBadSpare == errnoValue einval &&
    rSmallReq == errnoValue einval && rBadMask == errnoValue einval &&
    rMissing == errnoValue enoent && rSmallBuf == errnoValue eoverflow &&
    rBadFlags == errnoValue einval && rNullReq == errnoValue efault &&
    rNullBuf == errnoValue efault
  -- listmount single/two mount tables
  let (tList1, rList1) := tOne.applySyscall 1
    (.listmount 0x7100 0x9000 4 0)
  let list1Ok := rList1 == 1 && (stmMem tList1).read64 0x9000 == 1
  let (tList2, rList2) := tTwo.applySyscall 1
    (.listmount 0x7100 0x9000 4 0)
  let mList2 := stmMem tList2
  let list2Ok := rOpen == 5 && rList2 == 2 && mList2.read64 0x9000 == 1 &&
    mList2.read64 0x9008 == 2
  let (tRev, rRev) := tTwo.applySyscall 1
    (.listmount 0x7100 0x9000 4 listmountReverse)
  let mRev := stmMem tRev
  let revOk := rRev == 2 && mRev.read64 0x9000 == 2 &&
    mRev.read64 0x9008 == 1
  let (tLimit, rLimit) := tTwo.applySyscall 1
    (.listmount 0x7100 0x9000 1 0)
  let limitOk := rLimit == 1 && (stmMem tLimit).read64 0x9000 == 1
  let (tAfter, rAfter) := tTwo.applySyscall 1
    (.listmount 0x7120 0x9000 4 0)
  let afterOk := rAfter == 1 && (stmMem tAfter).read64 0x9000 == 2
  let (_, rParent) := tTwo.applySyscall 1
    (.listmount 0x7140 0x9000 4 0)
  let parentOk := rParent == 0
  -- listmount validation errors
  let (_, rListMissing) := tTwo.applySyscall 1
    (.listmount 0x7160 0x9000 4 0)
  let (_, rListBadSpare) := tTwo.applySyscall 1
    (.listmount 0x7180 0x9000 4 0)
  let (_, rListSmallReq) := tTwo.applySyscall 1
    (.listmount 0x71A0 0x9000 4 0)
  let (_, rListBadFlags) := tTwo.applySyscall 1
    (.listmount 0x7100 0x9000 4 2)
  let (_, rListNullReq) := tTwo.applySyscall 1
    (.listmount 0 0x9000 4 0)
  let (_, rListNullIds) := tTwo.applySyscall 1
    (.listmount 0x7100 0 4 0)
  let listErrors := rListMissing == errnoValue enoent &&
    rListBadSpare == errnoValue einval &&
    rListSmallReq == errnoValue einval &&
    rListBadFlags == errnoValue einval &&
    rListNullReq == errnoValue efault &&
    rListNullIds == errnoValue efault
  allOk && basicOk && rootOk && lsmtOk && statErrors &&
  list1Ok && list2Ok && revOk && limitOk && afterOk && parentOk &&
  listErrors

theorem statmount_core_semantics : stmCheck = true := by
  native_decide
