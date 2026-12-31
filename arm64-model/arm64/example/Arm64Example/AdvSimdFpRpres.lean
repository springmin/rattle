-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_AFP + FEAT_RPRES: FPCR.AH alternate reciprocal/reciprocal-square-root
    estimate behavior, including 12-bit FP32 mantissa estimates. -/

theorem rpres_constants :
    fpcrFizBit = 1 ∧ fpcrAhBit = 2 ∧ fpcrNepBit = 4 ∧ fpcrAfpMask = 7 ∧
    fpcrWritableMaskFor true = 0x07C8BF07 ∧
    fpcrWritableMaskFor false = 0x07C8BF00 ∧
    recipEstimate12 2048 = 8190 ∧
    recipEstimate12 2049 = 8186 ∧
    recipEstimate12 3072 = 5460 ∧
    recipEstimate12 4095 = 4097 := by
  native_decide

theorem rsqrt_estimate12_samples :
    recipSqrtEstimate12 1024 = 8190 ∧
    recipSqrtEstimate12 2047 = 5793 ∧
    recipSqrtEstimate12 2048 = 5791 ∧
    recipSqrtEstimate12 4095 = 4097 := by
  native_decide

def rpFp (xs : List (Nat × VReg)) (fpcr : UInt64 := 0) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} }
    fpcr := fpcr }

def rpRun (fp : FpState) (instr : Instr)
    (featAfp : Bool := true) (featRpres : Bool := true) : FpState :=
  let s0 : State := { pc := 0x1000, fp := fp, featAfp := featAfp, featRpres := featRpres }
  match exec s0 instr with
  | .running s' => s'.fp
  | _ => {}

def rpInstrSD (isSqrt sizeD : Bool) (vd vn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vFpRecpSD isSqrt sizeD true true vd vn)))

def rpInstrVecSD (isSqrt sizeD : Bool) (vd vn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vFpRecpSD isSqrt sizeD true false vd vn)))

def rpCheckS (isSqrt : Bool) (fpcr : UInt64) (featAfp featRpres : Bool)
    (inp out : UInt64) : Bool :=
  let inV : VReg := { lo := inp ||| 0xDEADBEEF00000000, hi := 0xFFFFFFFFFFFFFFFF }
  let outV := (rpRun (rpFp [(0, {}), (1, inV)] fpcr)
    (rpInstrSD isSqrt false (x 0) (x 1)) featAfp featRpres).getV (x 0)
  outV.lo == out && outV.hi == 0

def rpCheckD (isSqrt : Bool) (fpcr : UInt64) (featAfp featRpres : Bool)
    (inp out : UInt64) : Bool :=
  let inV : VReg := { lo := inp, hi := 0xFFFFFFFFFFFFFFFF }
  let outV := (rpRun (rpFp [(0, {}), (1, inV)] fpcr)
    (rpInstrSD isSqrt true (x 0) (x 1)) featAfp featRpres).getV (x 0)
  outV.lo == out && outV.hi == 0

def rpScalarCheck : Bool :=
  let ah := fpcrAhBit
  -- FPCR.AH=1 with AFP+RPRES: 12-bit FP32 estimates.
  rpCheckS false ah true true 0x3F800000 0x3F7FF000 &&
  rpCheckS false ah true true 0x40000000 0x3EFFF000 &&
  rpCheckS false ah true true 0x40400000 0x3EAAA000 &&
  rpCheckS false ah true true 0xBF800000 0xBF7FF000 &&
  rpCheckS false ah true true 0x00800000 0x7E7FF000 &&
  rpCheckS false ah true true 0x7E7FFFFF 0x00800800 &&
  rpCheckS true ah true true 0x3F800000 0x3F7FF000 &&
  rpCheckS true ah true true 0x40000000 0x3F34F800 &&
  rpCheckS true ah true true 0x40400000 0x3F13C800 &&
  rpCheckS true ah true true 0xBF800000 0x7FC00000 &&
  rpCheckS true ah true true 0x7F7FFFFF 0x1F800800 &&
  rpCheckS true ah true true 0x7E7FFFFF 0x20000800 &&
  -- FEAT_AFP flush-to-zero: denormal inputs and tiny reciprocal results.
  rpCheckS false ah true true 0x00000001 0x7F800000 &&
  rpCheckS false ah true true 0x807FFFFF 0xFF800000 &&
  rpCheckS false ah true true 0x7E800000 0x00000000 &&
  rpCheckS false ah true true 0x7F7FFFFF 0x00000000 &&
  rpCheckS true ah true true 0x00000001 0x7F800000 &&
  rpCheckS true ah true true 0x807FFFFF 0xFF800000 &&
  -- Special values and NaN quieting in alternate mode.
  rpCheckS false ah true true 0x7F800000 0x00000000 &&
  rpCheckS false ah true true 0xFF800000 0x80000000 &&
  rpCheckS false ah true true 0x7F800001 0x7FC00001 &&
  rpCheckS true ah true true 0x7F800000 0x00000000 &&
  rpCheckS true ah true true 0xFF800000 0x7FC00000 &&
  rpCheckS true ah true true 0x7F800001 0x7FC00001 &&
  -- FPCR.AH=0 keeps standard 8-bit estimates.
  rpCheckS false 0 true true 0x3F800000 0x3F7F8000 &&
  rpCheckS false 0 true true 0x40000000 0x3EFF8000 &&
  rpCheckS true 0 true true 0x40000000 0x3F348000 &&
  -- Without FEAT_AFP, FPCR.AH has no effect.
  rpCheckS false ah false true 0x3F800000 0x3F7F8000 &&
  rpCheckS false ah false true 0x00000001 0x7F800000 &&
  -- Without FEAT_RPRES, AH flush behavior remains but 8-bit precision is used.
  rpCheckS false ah true false 0x3F800000 0x3F7F8000 &&
  rpCheckS false ah true false 0x00000001 0x7F800000 &&
  rpCheckS true ah true false 0x40000000 0x3F348000 &&
  rpCheckS true ah true false 0x00000001 0x7F800000

def rpDoubleCheck : Bool :=
  let ah := fpcrAhBit
  rpCheckD false ah true true 0x3FF0000000000000 0x3FEFF00000000000 &&
  rpCheckD false ah true true 0x4000000000000000 0x3FDFF00000000000 &&
  rpCheckD false ah true true 0x0000000000000001 0x7FF0000000000000 &&
  rpCheckD false ah true true 0x8000000000000001 0xFFF0000000000000 &&
  rpCheckD false ah true true 0x7FEFFFFFFFFFFFFF 0x0000000000000000 &&
  rpCheckD false ah true true 0x7FD0000000000000 0x0000000000000000 &&
  rpCheckD false ah true true 0x7FCFFFFFFFFFFFFF 0x0010000000000000 &&
  rpCheckD false ah true true 0x0000000000000000 0x7FF0000000000000 &&
  rpCheckD false ah true true 0x8000000000000000 0xFFF0000000000000 &&
  rpCheckD false ah true true 0x7FF0000000000000 0x0000000000000000 &&
  rpCheckD false ah true true 0xFFF0000000000000 0x8000000000000000 &&
  rpCheckD false ah true true 0x7FF0000000000001 0x7FF8000000000001 &&
  rpCheckD true ah true true 0x3FF0000000000000 0x3FEFF00000000000 &&
  rpCheckD true ah true true 0x4000000000000000 0x3FE6900000000000 &&
  rpCheckD true ah true true 0xBFF0000000000000 0x7FF8000000000000 &&
  rpCheckD true ah true true 0x0000000000000001 0x7FF0000000000000 &&
  rpCheckD true ah true true 0x8000000000000001 0xFFF0000000000000 &&
  rpCheckD true ah true true 0x7FEFFFFFFFFFFFFF 0x1FF0000000000000 &&
  rpCheckD true ah true true 0x7FD0000000000000 0x1FFFF00000000000 &&
  rpCheckD true ah true true 0x7FCFFFFFFFFFFFFF 0x2000000000000000 &&
  rpCheckD true ah true true 0x7FF0000000000000 0x0000000000000000 &&
  rpCheckD true ah true true 0xFFF0000000000000 0x7FF8000000000000 &&
  -- FPCR.AH=0 keeps standard double estimates and normalizes denormals.
  rpCheckD false 0 true true 0x3FF0000000000000 0x3FEFF00000000000 &&
  rpCheckD false 0 true true 0x7FEFFFFFFFFFFFFF 0x0004000000000000 &&
  rpCheckD true 0 true true 0x0000000000000001 0x617FF00000000000

def rpVecFp : FpState :=
  rpFp [(0, {}), (1, { lo := 0x400000003F800000, hi := 0xBF80000040400000 })]
    fpcrAhBit

theorem rpres_scalar_execution :
    rpScalarCheck = true ∧ rpDoubleCheck = true := by
  native_decide

theorem rpres_vector_execution :
    let rec4 := rpRun rpVecFp (rpInstrVecSD false false (x 4) (x 1))
    let rsqrt4 := rpRun rpVecFp (rpInstrVecSD true false (x 5) (x 1))
    rec4.getV (x 4) =
      { lo := 0x3EFFF0003F7FF000, hi := 0xBF7FF0003EAAA000 } ∧
    rsqrt4.getV (x 5) =
      { lo := 0x3F34F8003F7FF000, hi := 0x7FC000003F13C800 } := by
  native_decide
