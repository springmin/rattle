-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD FCMLA complex multiply-accumulate: 2S/4S and 4H/8H vector
    forms, rotations #0/#90/#180/#270, fused FP16/FP32 lanes and 2S/4H
    upper-half zeroing. -/

def advFcmla (bits : UInt32) (q : Bool) (rot : UInt32)
    (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vFcmla bits q rot vd vn vm)))

def fcmlaEncodingSamples : List (Instr × UInt32) :=
  [ (advFcmla 32 true 0 (x 0) (x 1) (x 2), 0x6E82C420)
  , (advFcmla 32 true 1 (x 0) (x 1) (x 2), 0x6E82CC20)
  , (advFcmla 32 true 2 (x 0) (x 1) (x 2), 0x6E82D420)
  , (advFcmla 32 true 3 (x 0) (x 1) (x 2), 0x6E82DC20)
  , (advFcmla 32 false 0 (x 0) (x 1) (x 2), 0x2E82C420)
  , (advFcmla 16 false 0 (x 0) (x 1) (x 2), 0x2E42C420)
  , (advFcmla 16 true 1 (x 0) (x 1) (x 2), 0x6E42CC20)
  , (advFcmla 16 false 2 (x 0) (x 1) (x 2), 0x2E42D420)
  , (advFcmla 16 true 3 (x 0) (x 1) (x 2), 0x6E42DC20)
  ]

theorem adv_fcmla_encodings :
    fcmlaEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    encode (advFcmla 16 false 4 (x 0) (x 1) (x 2)) = 0 := by
  native_decide

def fcmlaFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def fcmlaRun (vd vn vm : VReg) (instr : Instr) : VReg :=
  let s0 : State := { pc := 0x9000, fp := fcmlaFp [(0, vd), (1, vn), (2, vm)] }
  match exec s0 instr with
  | .running s' => s'.fp.getV (x 0)
  | _ => {}

def fcmlaWords (v : VReg) : List UInt64 :=
  [vWord32 v 0, vWord32 v 1, vWord32 v 2, vWord32 v 3]

def fcmlaExecCheck : Bool :=
  let svn : VReg := { lo := 0x400000003F800000, hi := 0x4080000040400000 }
  let svm : VReg := { lo := 0x40C0000040A00000, hi := 0x4100000040E00000 }
  let svd : VReg := { lo := 0x41A0000041200000, hi := 0x4220000041F00000 }
  let hvn : VReg := { lo := 0x4400420040003C00, hi := 0x4800470046004500 }
  let hvm : VReg := { lo := 0x4800470046004500, hi := 0x4A00498049004880 }
  let hvd : VReg := { lo := 0x51004F804D004900, hi := 0x5500546053805240 }
  fcmlaWords (fcmlaRun svd svn svm (advFcmla 32 true 0 (x 0) (x 1) (x 2))) ==
    [0x41700000, 0x41D00000, 0x424C0000, 0x42800000] &&
  fcmlaWords (fcmlaRun svd svn svm (advFcmla 32 true 1 (x 0) (x 1) (x 2))) ==
    [0xC0000000, 0x41F00000, 0xC0000000, 0x42880000] &&
  fcmlaWords (fcmlaRun svd svn svm (advFcmla 32 true 2 (x 0) (x 1) (x 2))) ==
    [0x40A00000, 0x41600000, 0x41100000, 0x41800000] &&
  fcmlaWords (fcmlaRun svd svn svm (advFcmla 32 true 3 (x 0) (x 1) (x 2))) ==
    [0x41B00000, 0x41200000, 0x42780000, 0x41400000] &&
  fcmlaWords (fcmlaRun svd svn svm (advFcmla 32 false 0 (x 0) (x 1) (x 2))) ==
    [0x41700000, 0x41D00000, 0x00000000, 0x00000000] &&
  fcmlaWords (fcmlaRun hvd hvn hvm (advFcmla 16 true 0 (x 0) (x 1) (x 2))) ==
    [0x4E804B80, 0x54005260, 0x56E055F0, 0x59205898] &&
  fcmlaWords (fcmlaRun hvd hvn hvm (advFcmla 16 true 1 (x 0) (x 1) (x 2))) ==
    [0x4F80C000, 0x5440C000, 0x5720C900, 0x5940CE80] &&
  fcmlaWords (fcmlaRun hvd hvn hvm (advFcmla 16 true 2 (x 0) (x 1) (x 2))) ==
    [0x4B004500, 0x4C004880, 0x49004500, 0xC400C700] &&
  fcmlaWords (fcmlaRun hvd hvn hvm (advFcmla 16 true 3 (x 0) (x 1) (x 2))) ==
    [0x49004D80, 0x4A0053C0, 0x460056E0, 0xC8005930] &&
  fcmlaWords (fcmlaRun hvd hvn hvm (advFcmla 16 false 0 (x 0) (x 1) (x 2))) ==
    [0x4E804B80, 0x54005260, 0x00000000, 0x00000000]

theorem adv_fcmla_execution : fcmlaExecCheck = true := by
  native_decide

theorem adv_fcmla_access_requires_fa64 :
    miscNeedsFa64 (.smeZtOp (.vFcmla 32 true 1 (x 0) (x 1) (x 2))) = true ∧
    instrNeedsFa64 (advFcmla 16 false 2 (x 0) (x 1) (x 2)) = true := by
  native_decide
