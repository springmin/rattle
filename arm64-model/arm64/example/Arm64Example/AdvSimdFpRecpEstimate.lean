-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD scalar/vector FP16/FP32/FP64 reciprocal and reciprocal-square-root
    estimates: FRECPE and FRSQRTE for H/S/D scalar and vector forms. -/

def advFpRecpH (isSqrt q scalar : Bool) (vd vn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vFpRecpH isSqrt q scalar vd vn)))

def advFpRecpSD (isSqrt sizeD q scalar : Bool) (vd vn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vFpRecpSD isSqrt sizeD q scalar vd vn)))

def recpEstEncodingSamples : List (Instr × UInt32) :=
  [ (advFpRecpH false false false (x 0) (x 1), 0x0EF9D820)
  , (advFpRecpH false true false (x 0) (x 1), 0x4EF9D820)
  , (advFpRecpH true false false (x 0) (x 1), 0x2EF9D820)
  , (advFpRecpH true true false (x 0) (x 1), 0x6EF9D820)
  , (advFpRecpH false true true (x 0) (x 1), 0x5EF9D820)
  , (advFpRecpH true true true (x 0) (x 1), 0x7EF9D820)
  , (advFpRecpH false true true (x 5) (x 7), 0x5EF9D8E5)
  , (advFpRecpH true true true (x 5) (x 7), 0x7EF9D8E5)
  , (advFpRecpSD false false false false (x 0) (x 1), 0x0EA1D820)
  , (advFpRecpSD false false true false (x 0) (x 1), 0x4EA1D820)
  , (advFpRecpSD false false true true (x 0) (x 1), 0x5EA1D820)
  , (advFpRecpSD true false false false (x 0) (x 1), 0x2EA1D820)
  , (advFpRecpSD true false true false (x 0) (x 1), 0x6EA1D820)
  , (advFpRecpSD true false true true (x 0) (x 1), 0x7EA1D820)
  , (advFpRecpSD false true true false (x 0) (x 1), 0x4EE1D820)
  , (advFpRecpSD false true true true (x 0) (x 1), 0x5EE1D820)
  , (advFpRecpSD true true true false (x 0) (x 1), 0x6EE1D820)
  , (advFpRecpSD true true true true (x 0) (x 1), 0x7EE1D820)
  , (advFpRecpSD false false true true (x 5) (x 7), 0x5EA1D8E5)
  , (advFpRecpSD true true true true (x 5) (x 7), 0x7EE1D8E5)
  ]

theorem adv_fp_recp_estimate_invalid_encodings :
    decode? 0x1EA1D820 = none ∧ decode? 0x0EE1D820 = none ∧
    decode? 0x1EE1D820 = none := by
  decide

theorem adv_fp_recp_estimate_encodings :
    recpEstEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

def recpEstFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def recpEstRun (fp : FpState) (instr : Instr) : FpState :=
  let s0 : State := { pc := 0x1000, fp := fp }
  match exec s0 instr with
  | .running s' => s'.fp
  | _ => {}

def recpEstScalarCheck : Bool :=
  let checkRecip (inp out : UInt64) : Bool :=
    let inV : VReg := { lo := inp, hi := 0xFFFFFFFFFFFFFFFF }
    let outV := (recpEstRun (recpEstFp [(0, {}), (1, inV)])
      (advFpRecpH false true true (x 0) (x 1))).getV (x 0)
    outV.lo == out && outV.hi == 0
  let checkRsqrt (inp out : UInt64) : Bool :=
    let inV : VReg := { lo := inp, hi := 0xFFFFFFFFFFFFFFFF }
    let outV := (recpEstRun (recpEstFp [(0, {}), (1, inV)])
      (advFpRecpH true true true (x 0) (x 1))).getV (x 0)
    outV.lo == out && outV.hi == 0
  checkRecip 0x3C00 0x3BFC &&
  checkRecip 0x4000 0x37FC &&
  checkRecip 0x3800 0x3FFC &&
  checkRecip 0x0400 0x73FC &&
  checkRecip 0x7C00 0 &&
  checkRecip 0xFC00 0x8000 &&
  checkRecip 0x0000 0x7C00 &&
  checkRecip 0x8000 0xFC00 &&
  checkRecip 0x0001 0x7C00 &&
  checkRecip 0x03FF 0x7400 &&
  checkRecip 0x0100 0x7BFC &&
  checkRecip 0x7BFF 0x0100 &&
  checkRecip 0x7C01 0x7E01 &&
  checkRecip 0xFE00 0xFE00 &&
  checkRsqrt 0x3C00 0x3BFC &&
  checkRsqrt 0x4000 0x39A4 &&
  checkRsqrt 0x3400 0x3FFC &&
  checkRsqrt 0x7C00 0 &&
  checkRsqrt 0xFC00 0x7E00 &&
  checkRsqrt 0x0000 0x7C00 &&
  checkRsqrt 0x8000 0xFC00 &&
  checkRsqrt 0x8001 0x7E00 &&
  checkRsqrt 0x0001 0x6BFC &&
  checkRsqrt 0x03FF 0x5800 &&
  checkRsqrt 0x7C01 0x7E01 &&
  checkRsqrt 0xFC01 0xFE01

def recpEstScalarSDCheck : Bool :=
  let checkS (isSqrt : Bool) (inp out : UInt64) : Bool :=
    let inV : VReg := { lo := inp ||| 0xDEADBEEF00000000, hi := 0xFFFFFFFFFFFFFFFF }
    let outV := (recpEstRun (recpEstFp [(0, {}), (1, inV)])
      (advFpRecpSD isSqrt false true true (x 0) (x 1))).getV (x 0)
    outV.lo == out && outV.hi == 0
  let checkD (isSqrt : Bool) (inp out : UInt64) : Bool :=
    let inV : VReg := { lo := inp, hi := 0xFFFFFFFFFFFFFFFF }
    let outV := (recpEstRun (recpEstFp [(0, {}), (1, inV)])
      (advFpRecpSD isSqrt true true true (x 0) (x 1))).getV (x 0)
    outV.lo == out && outV.hi == 0
  checkS false 0x3F800000 0x3F7F8000 &&
  checkS false 0x40000000 0x3EFF8000 &&
  checkS false 0x3F000000 0x3FFF8000 &&
  checkS false 0xBF800000 0xBF7F8000 &&
  checkS false 0x00000000 0x7F800000 &&
  checkS false 0x80000000 0xFF800000 &&
  checkS false 0x7F800000 0x00000000 &&
  checkS false 0xFF800000 0x80000000 &&
  checkS false 0x00000001 0x7F800000 &&
  checkS false 0x007FFFFF 0x7E800000 &&
  checkS false 0x00800000 0x7E7F8000 &&
  checkS false 0x7F7FFFFF 0x00200000 &&
  checkS false 0x7F800001 0x7FC00001 &&
  checkS false 0xFFC00001 0xFFC00001 &&
  checkS true 0x3F800000 0x3F7F8000 &&
  checkS true 0x40000000 0x3F348000 &&
  checkS true 0x3F000000 0x3FB48000 &&
  checkS true 0xBF800000 0x7FC00000 &&
  checkS true 0x00000000 0x7F800000 &&
  checkS true 0x80000000 0xFF800000 &&
  checkS true 0x7F800000 0 &&
  checkS true 0xFF800000 0x7FC00000 &&
  checkS true 0x00000001 0x64B48000 &&
  checkS true 0x007FFFFF 0x5F000000 &&
  checkD false 0x3FF0000000000000 0x3FEFF00000000000 &&
  checkD false 0x4000000000000000 0x3FDFF00000000000 &&
  checkD false 0x3FE0000000000000 0x3FFFF00000000000 &&
  checkD false 0xBFF0000000000000 0xBFEFF00000000000 &&
  checkD false 0x0000000000000000 0x7FF0000000000000 &&
  checkD false 0x8000000000000000 0xFFF0000000000000 &&
  checkD false 0x7FF0000000000000 0 &&
  checkD false 0xFFF0000000000000 0x8000000000000000 &&
  checkD false 0x0000000000000001 0x7FF0000000000000 &&
  checkD false 0x000FFFFFFFFFFFFF 0x7FD0000000000000 &&
  checkD false 0x0010000000000000 0x7FCFF00000000000 &&
  checkD false 0x7FEFFFFFFFFFFFFF 0x0004000000000000 &&
  checkD false 0x7FF0000000000001 0x7FF8000000000001 &&
  checkD false 0xFFF8000000000001 0xFFF8000000000001 &&
  checkD true 0x3FF0000000000000 0x3FEFF00000000000 &&
  checkD true 0x4000000000000000 0x3FE6900000000000 &&
  checkD true 0x3FE0000000000000 0x3FF6900000000000 &&
  checkD true 0xBFF0000000000000 0x7FF8000000000000 &&
  checkD true 0x0000000000000000 0x7FF0000000000000 &&
  checkD true 0x8000000000000000 0xFFF0000000000000 &&
  checkD true 0x7FF0000000000000 0 &&
  checkD true 0xFFF0000000000000 0x7FF8000000000000 &&
  checkD true 0x0000000000000001 0x617FF00000000000 &&
  checkD true 0x000FFFFFFFFFFFFF 0x5FE0000000000000 &&
  checkD true 0x0010000000000000 0x5FDFF00000000000 &&
  checkD true 0x7FEFFFFFFFFFFFFF 0x1FF0000000000000

theorem adv_fp_recp_estimate_scalar_execution :
    recpEstScalarCheck = true ∧ recpEstScalarSDCheck = true := by
  native_decide

def recpEstVecFp : FpState :=
  recpEstFp [
    (0, {}),
    (1, { lo := 0xbc00380040003c00, hi := 0 }),
    (2, { lo := 0x7c00340040003c00, hi := 0x000100007c01bc00 }),
    (3, { lo := 0x7c00340040003c00, hi := 0x000100007c01bc00 })
  ]

theorem adv_fp_recp_estimate_vector_execution :
    let out4 := recpEstRun recpEstVecFp
      (advFpRecpH false false false (x 4) (x 1))
    let out8s := recpEstRun recpEstVecFp
      (advFpRecpH true true false (x 5) (x 2))
    let out8r := recpEstRun recpEstVecFp
      (advFpRecpH false true false (x 6) (x 3))
    out4.getV (x 4) = { lo := 0xbbfc3ffc37fc3bfc, hi := 0 } ∧
    out8s.getV (x 5) = { lo := 0x3ffc39a43bfc, hi := 0x6bfc7c007e017e00 } ∧
    out8r.getV (x 6) = { lo := 0x43fc37fc3bfc, hi := 0x7c007c007e01bbfc } := by
  native_decide

def recpEstVecSDFp : FpState :=
  recpEstFp [
    (0, {}),
    (1, { lo := 0x400000003F800000, hi := 0xBF8000003F000000 }),
    (2, { lo := 0x3FF0000000000000, hi := 0x4000000000000000 })
  ]

theorem adv_fp_recp_estimate_vector_sd_execution :
    let out2s := recpEstRun recpEstVecSDFp
      (advFpRecpSD false false false false (x 4) (x 1))
    let out4s := recpEstRun recpEstVecSDFp
      (advFpRecpSD false false true false (x 5) (x 1))
    let out4sr := recpEstRun recpEstVecSDFp
      (advFpRecpSD true false true false (x 6) (x 1))
    let out2d := recpEstRun recpEstVecSDFp
      (advFpRecpSD false true true false (x 7) (x 2))
    let out2dr := recpEstRun recpEstVecSDFp
      (advFpRecpSD true true true false (x 8) (x 2))
    out2s.getV (x 4) = { lo := 0x3EFF80003F7F8000, hi := 0 } ∧
    out4s.getV (x 5) = { lo := 0x3EFF80003F7F8000, hi := 0xBF7F80003FFF8000 } ∧
    out4sr.getV (x 6) = { lo := 0x3F3480003F7F8000, hi := 0x7FC000003FB48000 } ∧
    out2d.getV (x 7) = { lo := 0x3FEFF00000000000, hi := 0x3FDFF00000000000 } ∧
    out2dr.getV (x 8) = { lo := 0x3FEFF00000000000, hi := 0x3FE6900000000000 } := by
  native_decide

theorem adv_fp_recp_estimate_fa64_access :
    miscNeedsFa64 (.smeZtOp (.vFpRecpH false true true (x 0) (x 1))) = true ∧
    instrNeedsFa64 (advFpRecpH true true false (x 0) (x 1)) = true ∧
    miscNeedsFa64 (.smeZtOp (.vFpRecpSD false true true true (x 0) (x 1))) = true ∧
    instrNeedsFa64 (advFpRecpSD true false true false (x 0) (x 1)) = true := by
  native_decide
