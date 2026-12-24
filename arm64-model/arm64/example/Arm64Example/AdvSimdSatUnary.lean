-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD saturating unary/accumulate instructions:
    SQABS/SQNEG and SUQADD/USQADD for B/H/S/D lanes. -/

def advSatUnary (kind : VSatUnaryKind) (size : VecSize)
    (vd vn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vSatUnary kind size vd vn)))

def satUnaryEncodingSamples : List (Instr × UInt32) :=
  [ (advSatUnary .sqabs .b8 (x 0) (x 1), 0x0E207820)
  , (advSatUnary .sqabs .b16 (x 0) (x 1), 0x4E207820)
  , (advSatUnary .sqabs .h4 (x 0) (x 1), 0x0E607820)
  , (advSatUnary .sqabs .h8 (x 0) (x 1), 0x4E607820)
  , (advSatUnary .sqabs .s2 (x 0) (x 1), 0x0EA07820)
  , (advSatUnary .sqabs .s4 (x 0) (x 1), 0x4EA07820)
  , (advSatUnary .sqabs .d2 (x 0) (x 1), 0x4EE07820)
  , (advSatUnary .sqneg .b8 (x 0) (x 1), 0x2E207820)
  , (advSatUnary .sqneg .b16 (x 0) (x 1), 0x6E207820)
  , (advSatUnary .sqneg .h4 (x 0) (x 1), 0x2E607820)
  , (advSatUnary .sqneg .s2 (x 0) (x 1), 0x2EA07820)
  , (advSatUnary .sqneg .d2 (x 0) (x 1), 0x6EE07820)
  , (advSatUnary .suqadd .b8 (x 0) (x 1), 0x0E203820)
  , (advSatUnary .suqadd .b16 (x 0) (x 1), 0x4E203820)
  , (advSatUnary .suqadd .h4 (x 0) (x 1), 0x0E603820)
  , (advSatUnary .suqadd .h8 (x 0) (x 1), 0x4E603820)
  , (advSatUnary .suqadd .s2 (x 0) (x 1), 0x0EA03820)
  , (advSatUnary .suqadd .s4 (x 0) (x 1), 0x4EA03820)
  , (advSatUnary .suqadd .d2 (x 0) (x 1), 0x4EE03820)
  , (advSatUnary .usqadd .b8 (x 0) (x 1), 0x2E203820)
  , (advSatUnary .usqadd .b16 (x 0) (x 1), 0x6E203820)
  , (advSatUnary .usqadd .h4 (x 0) (x 1), 0x2E603820)
  , (advSatUnary .usqadd .h8 (x 0) (x 1), 0x6E603820)
  , (advSatUnary .usqadd .s2 (x 0) (x 1), 0x2EA03820)
  , (advSatUnary .usqadd .s4 (x 0) (x 1), 0x6EA03820)
  , (advSatUnary .usqadd .d2 (x 0) (x 1), 0x6EE03820)
  ]

theorem adv_sat_unary_encodings :
    satUnaryEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

theorem adv_sat_unary_invalid_decoding :
    decode? 0x0EE07820 = none := by
  native_decide

def satUnaryFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def satUnaryRun (fp : FpState) (instr : Instr) : FpState :=
  let s0 : State := { pc := 0x1000, fp := fp }
  match exec s0 instr with
  | .running s' => s'.fp
  | _ => {}

def satUnaryState : FpState :=
  satUnaryFp [
    (1, { lo := 0xFE0281FF807F0100, hi := 0xF00FAA55827EC040 }),
    (2, { lo := 0x7F7FFF01807F8000, hi := 0x0FF055AA7EC04040 }),
    (3, { lo := 0x80007FFF00010000, hi := 0xFFFE00028001FFFF }),
    (4, { lo := 0x80007FFF80000000, hi := 0x7FFF7FFFFFFF0001 }),
    (5, { lo := 0x0000000100000000, hi := 0x800000007FFFFFFF }),
    (6, { lo := 0x80000000FFFFFFFF, hi := 0x0000000200000001 }),
    (7, { lo := 0x8000000000000000, hi := 0x7FFFFFFFFFFFFFFF }),
    (8, { lo := 0xFFFFFFFFFFFFFFFF, hi := 0x0000000000000001 })
  ]

theorem adv_sat_unary_low_execution :
    let b1 := satUnaryRun satUnaryState
      (advSatUnary .sqabs .b8 (x 20) (x 1))
    let b2 := satUnaryRun satUnaryState
      (advSatUnary .sqneg .b8 (x 21) (x 1))
    let b3 := satUnaryRun satUnaryState
      (advSatUnary .suqadd .b8 (x 2) (x 1))
    let b4 := satUnaryRun satUnaryState
      (advSatUnary .usqadd .b8 (x 2) (x 1))
    let h1 := satUnaryRun satUnaryState
      (advSatUnary .sqabs .h4 (x 24) (x 3))
    let h2 := satUnaryRun satUnaryState
      (advSatUnary .sqneg .h4 (x 25) (x 3))
    let h3 := satUnaryRun satUnaryState
      (advSatUnary .suqadd .h4 (x 4) (x 3))
    let h4 := satUnaryRun satUnaryState
      (advSatUnary .usqadd .h4 (x 4) (x 3))
    b1.getV (x 20) = { lo := 0x02027F017F7F0100, hi := 0 } ∧
    b2.getV (x 21) = { lo := 0x02FE7F017F81FF00, hi := 0 } ∧
    b3.getV (x 2) = { lo := 0x7F7F7F7F007F8100, hi := 0 } ∧
    b4.getV (x 2) = { lo := 0x7D81800000FE8100, hi := 0 } ∧
    h1.getV (x 24) = { lo := 0x7FFF7FFF00010000, hi := 0 } ∧
    h2.getV (x 25) = { lo := 0x7FFF8001FFFF0000, hi := 0 } ∧
    h3.getV (x 4) = { lo := 0x00007FFF80010000, hi := 0 } ∧
    h4.getV (x 4) = { lo := 0x0000FFFE80010000, hi := 0 } := by
  native_decide

theorem adv_sat_unary_high_execution :
    let s1 := satUnaryRun satUnaryState
      (advSatUnary .sqabs .s4 (x 20) (x 5))
    let s2 := satUnaryRun satUnaryState
      (advSatUnary .sqneg .s4 (x 21) (x 5))
    let s3 := satUnaryRun satUnaryState
      (advSatUnary .suqadd .s4 (x 6) (x 5))
    let s4 := satUnaryRun satUnaryState
      (advSatUnary .usqadd .s4 (x 6) (x 5))
    let d1 := satUnaryRun satUnaryState
      (advSatUnary .sqabs .d2 (x 24) (x 7))
    let d2 := satUnaryRun satUnaryState
      (advSatUnary .sqneg .d2 (x 25) (x 7))
    let d3 := satUnaryRun satUnaryState
      (advSatUnary .suqadd .d2 (x 8) (x 7))
    let d4 := satUnaryRun satUnaryState
      (advSatUnary .usqadd .d2 (x 8) (x 7))
    s1.getV (x 20) = { lo := 0x0000000100000000, hi := 0x7FFFFFFF7FFFFFFF } ∧
    s2.getV (x 21) = { lo := 0xFFFFFFFF00000000, hi := 0x7FFFFFFF80000001 } ∧
    s3.getV (x 6) = { lo := 0x80000001FFFFFFFF, hi := 0x7FFFFFFF7FFFFFFF } ∧
    s4.getV (x 6) = { lo := 0x80000001FFFFFFFF, hi := 0x0000000080000000 } ∧
    d1.getV (x 24) = { lo := 0x7FFFFFFFFFFFFFFF, hi := 0x7FFFFFFFFFFFFFFF } ∧
    d2.getV (x 25) = { lo := 0x7FFFFFFFFFFFFFFF, hi := 0x8000000000000001 } ∧
    d3.getV (x 8) = { lo := 0x7FFFFFFFFFFFFFFF, hi := 0x7FFFFFFFFFFFFFFF } ∧
    d4.getV (x 8) = { lo := 0x7FFFFFFFFFFFFFFF, hi := 0x8000000000000000 } := by
  native_decide
