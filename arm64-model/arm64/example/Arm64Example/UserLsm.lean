-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! LSM user API core: lsm_list_modules(461) module ID enumeration/size query,
    lsm_get_self_attr(459) fixed capability/landlock contexts with size query
    and flags/attr validation, lsm_set_self_attr(460) lsm_ctx validation and
    per-process last-set context metadata. -/

def lsmDecodeState (nr a0 a1 a2 a3 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3 }

def lsmConstCheck : Bool :=
  sysLsmGetSelfAttr == 459 && sysLsmSetSelfAttr == 460 &&
  sysLsmListModules == 461 && lsmIdCapability == 100 &&
  lsmIdLandlock == 110 && lsmAttrCurrent == 100 &&
  lsmAttrExec == 101 && lsmFlagSingle == 1 &&
  lsmCtxHeaderSize == 32 && lsmCtxEntrySize == 48 &&
  lsmListModulesSize == 16 &&
  decodeSyscall (lsmDecodeState 459 100 0x3300 0x3110 0) ==
    .lsmGetSelfAttr 100 0x3300 0x3110 0 &&
  decodeSyscall (lsmDecodeState 460 100 0x3400 48 0) ==
    .lsmSetSelfAttr 100 0x3400 48 0 &&
  decodeSyscall (lsmDecodeState 461 0x3200 0x3100 0 0) ==
    .lsmListModules 0x3200 0x3100 0

theorem lsm_constants_and_decode : lsmConstCheck = true := by
  native_decide

def lsmPutCtx (m : Memory) (addr id flags len ctxLen : UInt64) : Memory :=
  let m := (m.write64 addr id).write64 (addr + 8) flags
  (m.write64 (addr + 16) len).write64 (addr + 24) ctxLen

def lsmPutStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList ++ [0]
  fdWriteBytesAt m addr bytes

def lsmMemory : Memory :=
  let m := Memory.zero
  let m := (m.write64 0x3100 16).write64 0x3108 0
  let m := (m.write64 0x3110 96).write64 0x3118 48
  let m := (m.write64 0x3120 0).write64 0x3128 0
  let m := lsmPutCtx m 0x3400 100 0 48 11
  let m := lsmPutStr m 0x3420 "capability"
  let m := lsmPutCtx m 0x3440 110 0 48 9
  let m := lsmPutStr m 0x3460 "landlock"
  let m := lsmPutCtx m 0x3480 100 1 48 11
  let m := lsmPutCtx m 0x34C0 99 0 48 11
  let m := lsmPutCtx m 0x3500 100 0 31 1
  let m := lsmPutCtx m 0x3540 100 0 64 11
  let m := lsmPutCtx m 0x3580 100 0 48 17
  m |> fun mm => lsmPutCtx mm 0x35C0 100 0 4128 4097

def lsmCheck : Bool :=
  let (t0, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := lsmMemory } } }
  -- list modules
  let (tList, rList) := t0.applySyscall 1
    (.lsmListModules 0x3200 0x3100 0)
  let mList := (tList.find? 1).map (fun p => p.machine.cpu.mem) |>.getD Memory.zero
  let listOk := rList == 0 && mList.read64 0x3100 == 16 &&
    mList.read64 0x3200 == 100 && mList.read64 0x3208 == 110
  let (tListSmall, rListSmall) := t0.applySyscall 1
    (.lsmListModules 0x3200 0x3108 0)
  let mListSmall := (tListSmall.find? 1).map (fun p => p.machine.cpu.mem) |>.getD Memory.zero
  let listSmallOk := rListSmall == errnoValue erange && mListSmall.read64 0x3108 == 16
  let (_, rListBadFlags) := t0.applySyscall 1
    (.lsmListModules 0x3200 0x3100 1)
  let (_, rListNullIds) := t0.applySyscall 1
    (.lsmListModules 0 0x3100 0)
  let (_, rListNullSize) := t0.applySyscall 1
    (.lsmListModules 0x3200 0 0)
  -- get current contexts
  let (tGet, rGet) := t0.applySyscall 1
    (.lsmGetSelfAttr lsmAttrCurrent 0x3300 0x3110 0)
  let mGet := (tGet.find? 1).map (fun p => p.machine.cpu.mem) |>.getD Memory.zero
  let getOk := rGet == 0 && mGet.read64 0x3110 == 96 &&
    mGet.read64 0x3300 == 100 && mGet.read64 0x3308 == 0 &&
    mGet.read64 0x3310 == 48 && mGet.read64 0x3318 == 11 &&
    readCStringAt mGet 0x3320 == some "capability" &&
    mGet.read8 (0x3300 + 43) == 0 &&
    mGet.read64 0x3330 == 110 && mGet.read64 0x3338 == 0 &&
    mGet.read64 0x3340 == 48 && mGet.read64 0x3348 == 9 &&
    readCStringAt mGet 0x3350 == some "landlock"
  let (tSingle, rSingle) := t0.applySyscall 1
    (.lsmGetSelfAttr lsmAttrCurrent 0x3300 0x3118 lsmFlagSingle)
  let mSingle := (tSingle.find? 1).map (fun p => p.machine.cpu.mem) |>.getD Memory.zero
  let singleOk := rSingle == 0 && mSingle.read64 0x3118 == 48 &&
    mSingle.read64 0x3300 == 100 && mSingle.read64 0x3310 == 48 &&
    mSingle.read64 0x3330 == 0
  let (tQuery, rQuery) := t0.applySyscall 1
    (.lsmGetSelfAttr lsmAttrCurrent 0 0x3120 0)
  let mQuery := (tQuery.find? 1).map (fun p => p.machine.cpu.mem) |>.getD Memory.zero
  let queryOk := rQuery == errnoValue erange && mQuery.read64 0x3120 == 96
  let (_, rGetNullCtx) := t0.applySyscall 1
    (.lsmGetSelfAttr lsmAttrCurrent 0 0x3110 0)
  let (_, rGetNullSize) := t0.applySyscall 1
    (.lsmGetSelfAttr lsmAttrCurrent 0x3300 0 0)
  let (_, rGetBadAttr) := t0.applySyscall 1
    (.lsmGetSelfAttr 99 0x3300 0x3110 0)
  let (_, rGetBadFlags) := t0.applySyscall 1
    (.lsmGetSelfAttr lsmAttrCurrent 0x3300 0x3110 2)
  let (tExec, rExec) := t0.applySyscall 1
    (.lsmGetSelfAttr lsmAttrExec 0x3300 0x3128 0)
  let mExec := (tExec.find? 1).map (fun p => p.machine.cpu.mem) |>.getD Memory.zero
  let execOk := rExec == 0 && mExec.read64 0x3128 == 0
  -- set self attr success and metadata update
  let (tSetCap, rSetCap) := t0.applySyscall 1
    (.lsmSetSelfAttr lsmAttrCurrent 0x3400 48 0)
  let setCapOk := rSetCap == 0 &&
    match tSetCap.find? 1 with
    | some p => p.lsmAttrSet == lsmAttrCurrent && p.lsmCtxId == lsmIdCapability &&
        p.lsmCtxLen == 11
    | none => false
  let (tSetLl, rSetLl) := t0.applySyscall 1
    (.lsmSetSelfAttr lsmAttrExec 0x3440 48 0)
  let setLlOk := rSetLl == 0 &&
    match tSetLl.find? 1 with
    | some p => p.lsmAttrSet == lsmAttrExec && p.lsmCtxId == lsmIdLandlock &&
        p.lsmCtxLen == 9
    | none => false
  -- set validation errors and unchanged state
  let (_, rSetBadFlags) := t0.applySyscall 1
    (.lsmSetSelfAttr lsmAttrCurrent 0x3400 48 1)
  let (_, rSetBadAttr) := t0.applySyscall 1
    (.lsmSetSelfAttr 99 0x3400 48 0)
  let (_, rSetNullCtx) := t0.applySyscall 1
    (.lsmSetSelfAttr lsmAttrCurrent 0 48 0)
  let (_, rSetSmallSize) := t0.applySyscall 1
    (.lsmSetSelfAttr lsmAttrCurrent 0x3400 31 0)
  let (_, rSetBadCtxFlags) := t0.applySyscall 1
    (.lsmSetSelfAttr lsmAttrCurrent 0x3480 48 0)
  let (tBadId, rSetBadId) := t0.applySyscall 1
    (.lsmSetSelfAttr lsmAttrCurrent 0x34C0 48 0)
  let (_, rSetSmallLen) := t0.applySyscall 1
    (.lsmSetSelfAttr lsmAttrCurrent 0x3500 48 0)
  let (_, rSetLenBig) := t0.applySyscall 1
    (.lsmSetSelfAttr lsmAttrCurrent 0x3540 48 0)
  let (_, rSetBadCtxLen) := t0.applySyscall 1
    (.lsmSetSelfAttr lsmAttrCurrent 0x3580 48 0)
  let (_, rSetHugeCtx) := t0.applySyscall 1
    (.lsmSetSelfAttr lsmAttrCurrent 0x35C0 5000 0)
  let badIdUnchanged :=
    match tBadId.find? 1 with
    | some p => p.lsmAttrSet == 0 && p.lsmCtxId == 0
    | none => false
  listOk && listSmallOk &&
  rListBadFlags == errnoValue einval &&
  rListNullIds == errnoValue efault &&
  rListNullSize == errnoValue efault &&
  getOk && singleOk && queryOk &&
  rGetNullCtx == errnoValue efault &&
  rGetNullSize == errnoValue efault &&
  rGetBadAttr == errnoValue einval &&
  rGetBadFlags == errnoValue einval && execOk &&
  setCapOk && setLlOk &&
  rSetBadFlags == errnoValue einval &&
  rSetBadAttr == errnoValue einval &&
  rSetNullCtx == errnoValue efault &&
  rSetSmallSize == errnoValue einval &&
  rSetBadCtxFlags == errnoValue einval &&
  rSetBadId == errnoValue einval && badIdUnchanged &&
  rSetSmallLen == errnoValue einval &&
  rSetLenBig == errnoValue einval &&
  rSetBadCtxLen == errnoValue einval &&
  rSetHugeCtx == errnoValue einval

theorem lsm_core_semantics : lsmCheck = true := by
  native_decide
