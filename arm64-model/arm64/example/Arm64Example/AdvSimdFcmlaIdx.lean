-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD FCMLA by element: 4S complex pairs with S index, 4H/8H
    complex pairs with H index, all four rotations and indexed source
    selection restrictions. -/

def advFcmlaIdx (bits : UInt32) (q : Bool) (index rot : UInt32)
    (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vFcmlaIdx bits q index rot vd vn vm)))

def fcmlaIdxEncodingSamples : List (Instr × UInt32) :=
  [ (advFcmlaIdx 32 true 0 0 (x 0) (x 1) (x 2), 0x6F821020)
  , (advFcmlaIdx 32 true 1 0 (x 0) (x 1) (x 2), 0x6F821820)
  , (advFcmlaIdx 32 true 0 1 (x 0) (x 1) (x 2), 0x6F823020)
  , (advFcmlaIdx 32 true 0 2 (x 0) (x 1) (x 2), 0x6F825020)
  , (advFcmlaIdx 32 true 0 3 (x 0) (x 1) (x 2), 0x6F827020)
  , (advFcmlaIdx 32 true 1 3 (x 0) (x 1) (x 2), 0x6F827820)
  , (advFcmlaIdx 16 false 0 0 (x 0) (x 1) (x 2), 0x2F421020)
  , (advFcmlaIdx 16 false 1 1 (x 0) (x 1) (x 2), 0x2F623020)
  , (advFcmlaIdx 16 true 0 0 (x 0) (x 1) (x 2), 0x6F421020)
  , (advFcmlaIdx 16 true 1 0 (x 0) (x 1) (x 2), 0x6F621020)
  , (advFcmlaIdx 16 true 2 0 (x 0) (x 1) (x 2), 0x6F421820)
  , (advFcmlaIdx 16 true 3 0 (x 0) (x 1) (x 2), 0x6F621820)
  , (advFcmlaIdx 16 true 3 3 (x 0) (x 1) (x 2), 0x6F627820)
  , (advFcmlaIdx 32 true 1 2 (x 5) (x 7) (x 11), 0x6F8B58E5)
  ]

theorem adv_fcmla_idx_encodings :
    fcmlaIdxEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    encode (advFcmlaIdx 32 false 0 0 (x 0) (x 1) (x 2)) = 0 ∧
    encode (advFcmlaIdx 32 true 2 0 (x 0) (x 1) (x 2)) = 0 ∧
    encode (advFcmlaIdx 16 false 2 0 (x 0) (x 1) (x 2)) = 0 ∧
    decode? 0x2F821020 = none ∧
    decode? 0x6FA21020 = none := by
  native_decide

def fcFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def fcRun (vd vn vm : VReg) (instr : Instr) : VReg :=
  let s0 : State := { pc := 0xB000, fp := fcFp [(0, vd), (1, vn), (2, vm)] }
  match exec s0 instr with
  | .running s' => s'.fp.getV (x 0)
  | _ => {}

def fcWords (v : VReg) : List UInt64 :=
  [vWord32 v 0, vWord32 v 1, vWord32 v 2, vWord32 v 3]

def fcSvn : VReg := { lo := 0x400000003F800000, hi := 0x4080000040400000 }
def fcSvm : VReg := { lo := 0x40C0000040A00000, hi := 0x4100000040E00000 }
def fcSvd : VReg := { lo := 0x41A0000041200000, hi := 0x4220000041F00000 }
def fcHvn : VReg := { lo := 0x4400420040003C00, hi := 0x4800470046004500 }
def fcHvm : VReg := { lo := 0x4A00498049004880, hi := 0x4C004B804B004A80 }
def fcHvd : VReg := { lo := 0x5E405CB05A405640, hi := 0x6240617860B05FD0 }

def fcIdxExecCheck : Bool :=
  fcWords (fcRun fcSvd fcSvn fcSvm
    (advFcmlaIdx 32 true 0 0 (x 0) (x 1) (x 2))) ==
      [0x41700000, 0x41D00000, 0x42340000, 0x42680000] &&
  fcWords (fcRun fcSvd fcSvn fcSvm
    (advFcmlaIdx 32 true 1 0 (x 0) (x 1) (x 2))) ==
      [0x41880000, 0x41E00000, 0x424C0000, 0x42800000] &&
  fcWords (fcRun fcSvd fcSvn fcSvm
    (advFcmlaIdx 32 true 0 1 (x 0) (x 1) (x 2))) ==
      [0xC0000000, 0x41F00000, 0x40C00000, 0x42700000] &&
  fcWords (fcRun fcSvd fcSvn fcSvm
    (advFcmlaIdx 32 true 1 1 (x 0) (x 1) (x 2))) ==
      [0xC0C00000, 0x42080000, 0xC0000000, 0x42880000] &&
  fcWords (fcRun fcSvd fcSvn fcSvm
    (advFcmlaIdx 32 true 0 2 (x 0) (x 1) (x 2))) ==
      [0x40A00000, 0x41600000, 0x41700000, 0x41B00000] &&
  fcWords (fcRun fcSvd fcSvn fcSvm
    (advFcmlaIdx 32 true 0 3 (x 0) (x 1) (x 2))) ==
      [0x41B00000, 0x41200000, 0x42580000, 0x41A00000] &&
  fcWords (fcRun fcHvd fcHvn fcHvm
    (advFcmlaIdx 16 false 0 0 (x 0) (x 1) (x 2))) ==
      [0x5A9056D0, 0x5EB85D1C, 0, 0] &&
  fcWords (fcRun fcHvd fcHvn fcHvm
    (advFcmlaIdx 16 false 1 1 (x 0) (x 1) (x 2))) ==
      [0x5AF054C0, 0x5EF05BE0, 0, 0] &&
  fcWords (fcRun fcHvd fcHvn fcHvm
    (advFcmlaIdx 16 true 0 0 (x 0) (x 1) (x 2))) ==
      [0x5A9056D0, 0x5EB85D1C, 0x61146042, 0x62CC61F6] &&
  fcWords (fcRun fcHvd fcHvn fcHvm
    (advFcmlaIdx 16 true 1 0 (x 0) (x 1) (x 2))) ==
      [0x5AA056F0, 0x5ED05D34, 0x61286056, 0x62E86212] &&
  fcWords (fcRun fcHvd fcHvn fcHvm
    (advFcmlaIdx 16 true 2 0 (x 0) (x 1) (x 2))) ==
      [0x5AB05710, 0x5EE85D4C, 0x613C606A, 0x6304622E] &&
  fcWords (fcRun fcHvd fcHvn fcHvm
    (advFcmlaIdx 16 true 3 1 (x 0) (x 1) (x 2))) ==
      [0x5B305440, 0x5F305B60, 0x61645E50, 0x63306078] &&
  fcWords (fcRun fcHvd fcHvn fcHvm
    (advFcmlaIdx 16 true 1 2 (x 0) (x 1) (x 2))) ==
      [0x59E05590, 0x5DB05C2C, 0x60385EF4, 0x619860DE] &&
  fcWords (fcRun fcHvd fcHvn fcHvm
    (advFcmlaIdx 16 true 3 3 (x 0) (x 1) (x 2))) ==
      [0x59505820, 0x5D505DB0, 0x5FF860A8, 0x61506278]

theorem adv_fcmla_idx_execution : fcIdxExecCheck = true := by
  native_decide

theorem adv_fcmla_idx_access_requires_fa64 :
    miscNeedsFa64 (.smeZtOp (.vFcmlaIdx 16 true 2 1 (x 0) (x 1) (x 2))) = true ∧
    instrNeedsFa64 (advFcmlaIdx 32 true 1 2 (x 0) (x 1) (x 2)) = true := by
  native_decide
