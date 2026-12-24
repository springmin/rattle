-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD scalar/vector FP16 reciprocal and reciprocal-square-root
    estimates: FRECPE (H) and FRSQRTE (H), 4H/8H vector and scalar Hd. -/

def advFpRecpH (isSqrt q scalar : Bool) (vd vn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vFpRecpH isSqrt q scalar vd vn)))

def recpEstEncodingSamples : List (Instr × UInt32) :=
  [ (advFpRecpH false false false (x 0) (x 1), 0x0EF9D820)
  , (advFpRecpH false true false (x 0) (x 1), 0x4EF9D820)
  , (advFpRecpH true false false (x 0) (x 1), 0x2EF9D820)
  , (advFpRecpH true true false (x 0) (x 1), 0x6EF9D820)
  , (advFpRecpH false true true (x 0) (x 1), 0x5EF9D820)
  , (advFpRecpH true true true (x 0) (x 1), 0x7EF9D820)
  , (advFpRecpH false true true (x 5) (x 7), 0x5EF9D8E5)
  , (advFpRecpH true true true (x 5) (x 7), 0x7EF9D8E5)
  ]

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

theorem adv_fp_recp_estimate_scalar_execution :
    recpEstScalarCheck = true := by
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

theorem adv_fp_recp_estimate_fa64_access :
    miscNeedsFa64 (.smeZtOp (.vFpRecpH false true true (x 0) (x 1))) = true ∧
    instrNeedsFa64 (advFpRecpH true true false (x 0) (x 1)) = true := by
  native_decide
