-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD FP16 <-> FP32 widening/narrowing conversions:
    FCVTL/FCVTL2 (H -> S) and FCVTN/FCVTN2 (S -> H). -/

def advFpHWiden (high : Bool) (vd vn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vFpHWiden high vd vn)))

def advFpHNarrow (high : Bool) (vd vn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vFpHNarrow high vd vn)))

def fpHWidenNarrowEncodingSamples : List (Instr × UInt32) :=
  [ (advFpHWiden false (x 0) (x 1), 0x0E217820)
  , (advFpHWiden true (x 0) (x 1), 0x4E217820)
  , (advFpHNarrow false (x 0) (x 1), 0x0E216820)
  , (advFpHNarrow true (x 0) (x 1), 0x4E216820)
  ]

theorem adv_fp16_widen_narrow_encodings :
    fpHWidenNarrowEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

def fpHWidenNarrowFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def fpHWidenNarrowRun (fp : FpState) (instr : Instr) : FpState :=
  let s0 : State := { pc := 0x1000, fp := fp }
  match exec s0 instr with
  | .running s' => s'.fp
  | _ => {}

def fpHWidenNarrowState : FpState :=
  fpHWidenNarrowFp [
    (1, { lo := 0x80003800BC003C00, hi := 0x0001420040000000 }),
    (2, { lo := 0xFC007C007C0B7E0A, hi := 0x03FF0400FBFF7BFF }),
    (3, { lo := 0xBF8000003F800000, hi := 0x800000003F000000 }),
    (4, { lo := 0x7F80000B7FC0000A, hi := 0xFF8000007F800000 }),
    (5, { lo := 0x402000003FC00000, hi := 0x477FF00033800000 }),
    (6, { lo := 0xAAAAAAAAAAAAAAAA, hi := 0 }),
    (7, { lo := 0xAAAAAAAAAAAAAAAA, hi := 0 }),
    (8, { lo := 0xAAAAAAAAAAAAAAAA, hi := 0 })
  ]

theorem adv_fp16_widen_narrow_execution :
    let w1 := fpHWidenNarrowRun fpHWidenNarrowState
      (advFpHWiden false (x 20) (x 1))
    let w2 := fpHWidenNarrowRun fpHWidenNarrowState
      (advFpHWiden true (x 21) (x 1))
    let w3 := fpHWidenNarrowRun fpHWidenNarrowState
      (advFpHWiden false (x 22) (x 2))
    let w4 := fpHWidenNarrowRun fpHWidenNarrowState
      (advFpHWiden true (x 23) (x 2))
    let n1 := fpHWidenNarrowRun fpHWidenNarrowState
      (advFpHNarrow false (x 7) (x 3))
    let n2 := fpHWidenNarrowRun fpHWidenNarrowState
      (advFpHNarrow true (x 8) (x 3))
    let n3 := fpHWidenNarrowRun fpHWidenNarrowState
      (advFpHNarrow false (x 6) (x 4))
    let n4 := fpHWidenNarrowRun fpHWidenNarrowState
      (advFpHNarrow true (x 6) (x 4))
    let n5 := fpHWidenNarrowRun fpHWidenNarrowState
      (advFpHNarrow false (x 6) (x 5))
    w1.getV (x 20) = { lo := 0xBF8000003F800000, hi := 0x800000003F000000 } ∧
    w2.getV (x 21) = { lo := 0x4000000000000000, hi := 0x3380000040400000 } ∧
    w3.getV (x 22) = { lo := 0x7FC160007FC14000, hi := 0xFF8000007F800000 } ∧
    w4.getV (x 23) = { lo := 0xC77FE000477FE000, hi := 0x387FC00038800000 } ∧
    n1.getV (x 7) = { lo := 0x80003800BC003C00, hi := 0 } ∧
    n2.getV (x 8) = { lo := 0xAAAAAAAAAAAAAAAA, hi := 0x80003800BC003C00 } ∧
    n3.getV (x 6) = { lo := 0xFC007C007E007E00, hi := 0 } ∧
    n4.getV (x 6) = { lo := 0xAAAAAAAAAAAAAAAA, hi := 0xFC007C007E007E00 } ∧
    n5.getV (x 6) = { lo := 0x7C00000141003E00, hi := 0 } := by
  native_decide
