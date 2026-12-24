-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD widening multiply-accumulate/subtract:
    SMLAL/UMLAL/SMLSL/UMLSL and high-half variants. -/

def advMulLong (isUnsigned isSub isHigh : Bool) (srcBits : UInt32)
    (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vMulLong isUnsigned isSub isHigh srcBits vd vn vm)))

def mulLongEncodingSamples : List (Instr × UInt32) :=
  [ (advMulLong false false false 8 (x 0) (x 1) (x 2), 0x0E228020)
  , (advMulLong false false true 8 (x 0) (x 1) (x 2), 0x4E228020)
  , (advMulLong true false false 8 (x 0) (x 1) (x 2), 0x2E228020)
  , (advMulLong true false true 8 (x 0) (x 1) (x 2), 0x6E228020)
  , (advMulLong false true false 8 (x 0) (x 1) (x 2), 0x0E22A020)
  , (advMulLong true true true 8 (x 0) (x 1) (x 2), 0x6E22A020)
  , (advMulLong false false false 16 (x 0) (x 1) (x 2), 0x0E628020)
  , (advMulLong false false true 16 (x 0) (x 1) (x 2), 0x4E628020)
  , (advMulLong true false false 16 (x 0) (x 1) (x 2), 0x2E628020)
  , (advMulLong false true true 16 (x 0) (x 1) (x 2), 0x4E62A020)
  , (advMulLong false false false 32 (x 0) (x 1) (x 2), 0x0EA28020)
  , (advMulLong false false true 32 (x 0) (x 1) (x 2), 0x4EA28020)
  , (advMulLong true false false 32 (x 0) (x 1) (x 2), 0x2EA28020)
  , (advMulLong true true true 32 (x 0) (x 1) (x 2), 0x6EA2A020)
  ]

theorem adv_mul_long_encodings :
    mulLongEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

theorem adv_mul_long_invalid_decoding :
    decode? 0x0EE28020 = none := by
  native_decide

def mulLongFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def mulLongRun (fp : FpState) (instr : Instr) : FpState :=
  let s0 : State := { pc := 0x1000, fp := fp }
  match exec s0 instr with
  | .running s' => s'.fp
  | _ => {}

def mulLongState : FpState :=
  mulLongFp [
    (1, { lo := 0x55FE02FF807F0100, hi := 0x302010C040F00FAA }),
    (2, { lo := 0xAA02FE017F8002FF, hi := 0x0302018040201055 }),
    (3, { lo := 0x80007FFFFFFF0001, hi := 0x80010100FFFF1234 }),
    (4, { lo := 0x80007FFF00010000, hi := 0x4000ABCD1234FFFF }),
    (5, { lo := 0x000100010002FFFF, hi := 0xC00010000010FFFF }),
    (6, { lo := 0xFFFFFFFF00000001, hi := 0x800000007FFFFFFF }),
    (7, { lo := 0x7FFFFFFF00000000, hi := 0xFFFFFFFF80000000 }),
    (8, { lo := 0x00000002FFFFFFFF, hi := 0x0000000100000003 }),
    (9, { lo := 1, hi := 0x7FFFFFFFFFFFFFFF })
  ]

theorem adv_mul_long_execution :
    let b1 := mulLongRun mulLongState
      (advMulLong false false false 8 (x 3) (x 1) (x 2))
    let b2 := mulLongRun mulLongState
      (advMulLong false false true 8 (x 3) (x 1) (x 2))
    let b3 := mulLongRun mulLongState
      (advMulLong true false false 8 (x 3) (x 1) (x 2))
    let b4 := mulLongRun mulLongState
      (advMulLong false true false 8 (x 3) (x 1) (x 2))
    let h1 := mulLongRun mulLongState
      (advMulLong false false false 16 (x 6) (x 4) (x 5))
    let h2 := mulLongRun mulLongState
      (advMulLong false false true 16 (x 6) (x 4) (x 5))
    let h3 := mulLongRun mulLongState
      (advMulLong true false false 16 (x 6) (x 4) (x 5))
    let s1 := mulLongRun mulLongState
      (advMulLong false false false 32 (x 9) (x 7) (x 8))
    let s2 := mulLongRun mulLongState
      (advMulLong true false true 32 (x 9) (x 7) (x 8))
    let s3 := mulLongRun mulLongState
      (advMulLong true true false 32 (x 9) (x 7) (x 8))
    b1.getV (x 3) = { lo := 0x4080407F00010001, hi := 0x637300FCFFFB1233 } ∧
    b2.getV (x 3) = { lo := 0x90007DFF00EFE373, hi := 0x80910140000F3234 } ∧
    b3.getV (x 3) = { lo := 0xBF80BF7F00010001, hi := 0xB87302FC01FB1333 } ∧
    b4.getV (x 3) = { lo := 0xBF80BF7FFFFD0001, hi := 0x9C8F010400031235 } ∧
    h1.getV (x 6) = { lo := 0x0000000100000001, hi := 0x7FFF800080007FFE } ∧
    h2.getV (x 6) = { lo := 0x0001233F00000002, hi := 0x700000007ABCCFFF } ∧
    h3.getV (x 6) = { lo := 0x0000000100000001, hi := 0x8000800080007FFE } ∧
    s1.getV (x 9) = { lo := 0x0000000000000001, hi := 0x80000000FFFFFFFD } ∧
    s2.getV (x 9) = { lo := 0x0000000180000001, hi := 0x80000000FFFFFFFE } ∧
    s3.getV (x 9) = { lo := 0x0000000000000001, hi := 0x7FFFFFFF00000001 } := by
  native_decide
