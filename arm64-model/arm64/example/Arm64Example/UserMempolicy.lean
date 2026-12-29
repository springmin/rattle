-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! Memory policy core: set_mempolicy(237), get_mempolicy(236) and
    mbind(235) mode/node-mask validation, nodemask truncation and per-process
    policy/range state updates. -/

def mpolDecodeState (nr a0 a1 a2 a3 a4 a5 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3
      |>.set (x 4) a4
      |>.set (x 5) a5 }

def mpolConstCheck : Bool :=
  sysMbind == 235 && sysGetMempolicy == 236 && sysSetMempolicy == 237 &&
  mpolDefault == 0 && mpolBind == 2 && mpolInterleave == 3 &&
  mpolLocal == 4 && mpolMax == 6 && mpolFStaticNodes == 0x8000 &&
  mpolModeFlagsMask == 0xE000 && mpolMFSupportedFlagsMask == 7 &&
  decodeSyscall (mpolDecodeState 235 0x1000 0x2000 2 0x6000 64 3) ==
    .mbind 0x1000 0x2000 2 0x6000 64 3 &&
  decodeSyscall (mpolDecodeState 236 0x6100 0x6108 64 0 0 0) ==
    .getMempolicy 0x6100 0x6108 64 0 0 &&
  decodeSyscall (mpolDecodeState 237 2 0x6000 64 0 0 0) ==
    .setMempolicy 2 0x6000 64

theorem mempolicy_constants_and_decode : mpolConstCheck = true := by
  native_decide

def mpolMemory : Memory :=
  let m := Memory.zero
  let m := (m.write64 0x6000 3).write64 0x6008 4
  let m := (m.write64 0x6010 0).write64 0x6018 16
  m

def mpolCheck : Bool :=
  let (t, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := mpolMemory } } }
  -- set_mempolicy success modes and state updates.
  let (tBind, rBind) := t.applySyscall 1 (.setMempolicy mpolBind 0x6000 64)
  let bindOk := rBind == 0 &&
    (match tBind.find? 1 with
     | some p => p.mempolicyMode == mpolBind && p.mempolicyNodes == 3
     | none => false)
  let (tDef, rDef) := t.applySyscall 1 (.setMempolicy mpolDefault 0 0)
  let defOk := rDef == 0 &&
    (match tDef.find? 1 with
     | some p => p.mempolicyMode == 0 && p.mempolicyNodes == 0
     | none => false)
  let (tLocal, rLocal) := t.applySyscall 1 (.setMempolicy mpolLocal 0 0)
  let localOk := rLocal == 0 &&
    (match tLocal.find? 1 with
     | some p => p.mempolicyMode == mpolLocal && p.mempolicyNodes == 0
     | none => false)
  let (tFlag, rFlag) := t.applySyscall 1
    (.setMempolicy (mpolBind ||| mpolFStaticNodes) 0x6000 64)
  let flagOk := rFlag == 0 &&
    (match tFlag.find? 1 with
     | some p => p.mempolicyMode == 32770 && p.mempolicyNodes == 3
     | none => false)
  let (tPref, rPref) := t.applySyscall 1 (.setMempolicy mpolPreferred 0x6008 64)
  let prefOk := rPref == 0 &&
    (match tPref.find? 1 with
     | some p => p.mempolicyMode == mpolPreferred && p.mempolicyNodes == 4
     | none => false)
  let (_, rBadMode) := t.applySyscall 1 (.setMempolicy 6 0x6000 64)
  let (_, rBadFlag) := t.applySyscall 1 (.setMempolicy 4096 0x6000 64)
  let (_, rNullMask) := t.applySyscall 1 (.setMempolicy mpolBind 0 64)
  let (_, rZeroMax) := t.applySyscall 1 (.setMempolicy mpolBind 0x6000 0)
  let (_, rBigMax) := t.applySyscall 1 (.setMempolicy mpolBind 0x6000 65)
  let (_, rEmpty) := t.applySyscall 1 (.setMempolicy mpolBind 0x6010 64)
  let (_, rBadMask) := t.applySyscall 1 (.setMempolicy mpolBind 0x6018 4)
  let (_, rDefMask) := t.applySyscall 1 (.setMempolicy mpolDefault 0x6000 0)
  let setErrors := rBadMode == errnoValue einval &&
    rBadFlag == errnoValue einval && rNullMask == errnoValue efault &&
    rZeroMax == errnoValue einval && rBigMax == errnoValue einval &&
    rEmpty == errnoValue einval && rBadMask == errnoValue einval &&
    rDefMask == errnoValue einval
  -- get_mempolicy reading back policy/nodemask and errors.
  let (tGet, rGet) := tBind.applySyscall 1
    (.getMempolicy 0x6100 0x6108 64 0 0)
  let mGet := match tGet.find? 1 with
    | some p => p.machine.cpu.mem | none => Memory.zero
  let getOk := rGet == 0 && (mGet.read32 0x6100).toNat == 2 &&
    (mGet.read64 0x6108).toNat == 3
  let (tMax1, rMax1) := tBind.applySyscall 1
    (.getMempolicy 0x6100 0x6108 1 0 0)
  let mMax1 := match tMax1.find? 1 with
    | some p => p.machine.cpu.mem | none => Memory.zero
  let max1Ok := rMax1 == 0 && (mMax1.read32 0x6100).toNat == 2 &&
    (mMax1.read64 0x6108).toNat == 1
  let (tModeOnly, rModeOnly) := tBind.applySyscall 1
    (.getMempolicy 0x6100 0 0 0 0)
  let mModeOnly := match tModeOnly.find? 1 with
    | some p => p.machine.cpu.mem | none => Memory.zero
  let modeOnlyOk := rModeOnly == 0 && (mModeOnly.read32 0x6100).toNat == 2
  let (tMaskOnly, rMaskOnly) := tBind.applySyscall 1
    (.getMempolicy 0 0x6108 64 0 0)
  let mMaskOnly := match tMaskOnly.find? 1 with
    | some p => p.machine.cpu.mem | none => Memory.zero
  let maskOnlyOk := rMaskOnly == 0 && (mMaskOnly.read64 0x6108).toNat == 3
  let (_, rGetNull) := tBind.applySyscall 1 (.getMempolicy 0 0 0 0 0)
  let (_, rGetBadFlags) := tBind.applySyscall 1
    (.getMempolicy 0x6100 0x6108 64 0 1)
  let (_, rGetZeroMax) := tBind.applySyscall 1
    (.getMempolicy 0x6100 0x6108 0 0 0)
  let (_, rGetBigMax) := tBind.applySyscall 1
    (.getMempolicy 0x6100 0x6108 65 0 0)
  let (_, rGetNullMaskMax) := tBind.applySyscall 1
    (.getMempolicy 0x6100 0 64 0 0)
  let getErrors := rGetNull == errnoValue efault &&
    rGetBadFlags == errnoValue einval &&
    rGetZeroMax == errnoValue einval &&
    rGetBigMax == errnoValue einval &&
    rGetNullMaskMax == errnoValue einval
  -- mbind success and errors.
  let (tMbind, rMbind) := t.applySyscall 1
    (.mbind 0x1000 0x2000 mpolInterleave 0x6000 64 3)
  let mbindOk := rMbind == 0 &&
    (match tMbind.find? 1 with
     | some p => p.mbindStart == 0x1000 && p.mbindLen == 0x2000 &&
         p.mbindMode == mpolInterleave && p.mbindNodes == 3 && p.mbindFlags == 3
     | none => false)
  let (tMbindDef, rMbindDef) := t.applySyscall 1
    (.mbind 0x1000 0x2000 mpolDefault 0 0 0)
  let mbindDefOk := rMbindDef == 0 &&
    (match tMbindDef.find? 1 with
     | some p => p.mbindMode == 0 && p.mbindNodes == 0 && p.mbindFlags == 0
     | none => false)
  let (_, rMbindBadAddr) := t.applySyscall 1
    (.mbind 0x1001 0x2000 mpolBind 0x6000 64 0)
  let (_, rMbindZeroLen) := t.applySyscall 1
    (.mbind 0x1000 0 mpolBind 0x6000 64 0)
  let (_, rMbindBadFlags) := t.applySyscall 1
    (.mbind 0x1000 0x2000 mpolBind 0x6000 64 8)
  let (_, rMbindBadMode) := t.applySyscall 1
    (.mbind 0x1000 0x2000 6 0x6000 64 0)
  let (_, rMbindNullMask) := t.applySyscall 1
    (.mbind 0x1000 0x2000 mpolBind 0 64 0)
  let (_, rMbindEmpty) := t.applySyscall 1
    (.mbind 0x1000 0x2000 mpolBind 0x6010 64 0)
  let (_, rMbindBadMask) := t.applySyscall 1
    (.mbind 0x1000 0x2000 mpolBind 0x6018 4 0)
  let mbindErrors := rMbindBadAddr == errnoValue einval &&
    rMbindZeroLen == errnoValue einval &&
    rMbindBadFlags == errnoValue einval &&
    rMbindBadMode == errnoValue einval &&
    rMbindNullMask == errnoValue efault &&
    rMbindEmpty == errnoValue einval &&
    rMbindBadMask == errnoValue einval
  bindOk && defOk && localOk && flagOk && prefOk && setErrors &&
  getOk && max1Ok && modeOnlyOk && maskOnlyOk && getErrors &&
  mbindOk && mbindDefOk && mbindErrors

theorem mempolicy_core_semantics : mpolCheck = true := by
  native_decide
