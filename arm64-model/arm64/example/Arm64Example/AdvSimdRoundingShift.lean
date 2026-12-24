-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD rounding variable shifts SRSHL/URSHL for all vector sizes. -/

def advShiftVecRound (unsigned : Bool) (size : VecSize) (rd rn rm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vShiftVecRound unsigned size rd rn rm)))

def shiftVecRoundEncodingSamples : List (Instr × UInt32) :=
  [ (advShiftVecRound false .b8 (x 0) (x 1) (x 2), 0x0E225420)
  , (advShiftVecRound false .b16 (x 0) (x 1) (x 2), 0x4E225420)
  , (advShiftVecRound false .h4 (x 0) (x 1) (x 2), 0x0E625420)
  , (advShiftVecRound false .h8 (x 0) (x 1) (x 2), 0x4E625420)
  , (advShiftVecRound false .s2 (x 0) (x 1) (x 2), 0x0EA25420)
  , (advShiftVecRound false .s4 (x 0) (x 1) (x 2), 0x4EA25420)
  , (advShiftVecRound false .d2 (x 0) (x 1) (x 2), 0x4EE25420)
  , (advShiftVecRound true .b8 (x 0) (x 1) (x 2), 0x2E225420)
  , (advShiftVecRound true .b16 (x 0) (x 1) (x 2), 0x6E225420)
  , (advShiftVecRound true .h4 (x 0) (x 1) (x 2), 0x2E625420)
  , (advShiftVecRound true .h8 (x 0) (x 1) (x 2), 0x6E625420)
  , (advShiftVecRound true .s2 (x 0) (x 1) (x 2), 0x2EA25420)
  , (advShiftVecRound true .s4 (x 0) (x 1) (x 2), 0x6EA25420)
  , (advShiftVecRound true .d2 (x 0) (x 1) (x 2), 0x6EE25420)
  ]

theorem adv_shift_vec_round_encodings :
    shiftVecRoundEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

theorem adv_shift_vec_round_invalid_decoding :
    decode? 0x0EE05400 = none := by
  native_decide

def shiftRoundFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def shiftRoundRun (rn rm : VReg) (instr : Instr) : FpState :=
  let fp := shiftRoundFp [(1, rn), (2, rm)]
  let s0 : State := { pc := 0x1000, fp := fp }
  match exec s0 instr with
  | .running s' => s'.fp
  | _ => {}

theorem adv_shift_vec_round_execution :
    let r1 := shiftRoundRun { lo := 0x02C0407F01FF8180, hi := 0x02C0407F01FF8180 } { lo := 0x08070100FFFCF9F8, hi := 0xF106FA03FDFEF709 } (advShiftVecRound false .b16 (x 3) (x 1) (x 2))
    let r2 := shiftRoundRun { lo := 0x02C0407F01FF8180, hi := 0x02C0407F01FF8180 } { lo := 0x08070100FFFCF9F8, hi := 0xF106FA03FDFEF709 } (advShiftVecRound true .b16 (x 3) (x 1) (x 2))
    let r3 := shiftRoundRun { lo := 0x02C0407F01FF8180, hi := 0x0000000000000000 } { lo := 0x08070100FFFCF9F8, hi := 0x0000000000000000 } (advShiftVecRound false .b8 (x 3) (x 1) (x 2))
    let r4 := shiftRoundRun { lo := 0x02C0407F01FF8180, hi := 0x0000000000000000 } { lo := 0x08070100FFFCF9F8, hi := 0x0000000000000000 } (advShiftVecRound true .b8 (x 3) (x 1) (x 2))
    let r5 := shiftRoundRun { lo := 0x0001FFFF80018000, hi := 0x0002C00040007FFF } { lo := 0xFFFFFFF8FFF1FFF0, hi := 0x0010000F00010000 } (advShiftVecRound false .h8 (x 3) (x 1) (x 2))
    let r6 := shiftRoundRun { lo := 0x0001FFFF80018000, hi := 0x0002C00040007FFF } { lo := 0xFFFFFFF8FFF1FFF0, hi := 0x0010000F00010000 } (advShiftVecRound true .h8 (x 3) (x 1) (x 2))
    let r7 := shiftRoundRun { lo := 0x0001FFFF80018000, hi := 0x0000000000000000 } { lo := 0x000F0000FFF8FFF0, hi := 0x0000000000000000 } (advShiftVecRound false .h4 (x 3) (x 1) (x 2))
    let r8 := shiftRoundRun { lo := 0x0001FFFF80018000, hi := 0x0000000000000000 } { lo := 0x000F0000FFF8FFF0, hi := 0x0000000000000000 } (advShiftVecRound true .h4 (x 3) (x 1) (x 2))
    let r9 := shiftRoundRun { lo := 0x8000000180000000, hi := 0x00000001FFFFFFFF } { lo := 0xFFFFFFE1FFFFFFE0, hi := 0xFFFFFFFFFFFFFFF0 } (advShiftVecRound false .s4 (x 3) (x 1) (x 2))
    let r10 := shiftRoundRun { lo := 0x8000000180000000, hi := 0x00000001FFFFFFFF } { lo := 0xFFFFFFE1FFFFFFE0, hi := 0xFFFFFFFFFFFFFFF0 } (advShiftVecRound true .s4 (x 3) (x 1) (x 2))
    let r11 := shiftRoundRun { lo := 0x7FFFFFFF80000000, hi := 0x0000000000000000 } { lo := 0x0000001FFFFFFFE0, hi := 0x0000000000000000 } (advShiftVecRound false .s2 (x 3) (x 1) (x 2))
    let r12 := shiftRoundRun { lo := 0x7FFFFFFF80000000, hi := 0x0000000000000000 } { lo := 0x0000001FFFFFFFE0, hi := 0x0000000000000000 } (advShiftVecRound true .s2 (x 3) (x 1) (x 2))
    let r13 := shiftRoundRun { lo := 0xFFFFFFFFFFFFFFFF, hi := 0x8000000000000000 } { lo := 0xFFFFFFFFFFFFFFFF, hi := 0xFFFFFFFFFFFFFFC0 } (advShiftVecRound false .d2 (x 3) (x 1) (x 2))
    let r14 := shiftRoundRun { lo := 0xFFFFFFFFFFFFFFFF, hi := 0x8000000000000000 } { lo := 0xFFFFFFFFFFFFFFFF, hi := 0xFFFFFFFFFFFFFFC0 } (advShiftVecRound true .d2 (x 3) (x 1) (x 2))
    let r15 := shiftRoundRun { lo := 0x8000000000000000, hi := 0x7FFFFFFFFFFFFFFF } { lo := 0xFFFFFFFFFFFFFFC1, hi := 0x000000000000003F } (advShiftVecRound false .d2 (x 3) (x 1) (x 2))
    let r16 := shiftRoundRun { lo := 0x8000000000000000, hi := 0x7FFFFFFFFFFFFFFF } { lo := 0xFFFFFFFFFFFFFFC1, hi := 0x000000000000003F } (advShiftVecRound true .d2 (x 3) (x 1) (x 2))
    let r17 := shiftRoundRun { lo := 0x0000000000000001, hi := 0xFFFFFFFFFFFFFFFF } { lo := 0x0000000000000040, hi := 0xFFFFFFFFFFFFFFBF } (advShiftVecRound false .d2 (x 3) (x 1) (x 2))
    let r18 := shiftRoundRun { lo := 0x0000000000000001, hi := 0xFFFFFFFFFFFFFFFF } { lo := 0x0000000000000040, hi := 0xFFFFFFFFFFFFFFBF } (advShiftVecRound true .d2 (x 3) (x 1) (x 2))
    r1.getV (x 3) = { lo := 0x0000807F0100FF00, hi := 0x000001F800000000 } ∧
    r2.getV (x 3) = { lo := 0x0000807F01100101, hi := 0x000001F800400000 } ∧
    r3.getV (x 3) = { lo := 0x0000807F0100FF00, hi := 0x0000000000000000 } ∧
    r4.getV (x 3) = { lo := 0x0000807F01100101, hi := 0x0000000000000000 } ∧
    r5.getV (x 3) = { lo := 0x00010000FFFF0000, hi := 0x0000000080007FFF } ∧
    r6.getV (x 3) = { lo := 0x0001010000010001, hi := 0x0000000080007FFF } ∧
    r7.getV (x 3) = { lo := 0x8000FFFFFF800000, hi := 0x0000000000000000 } ∧
    r8.getV (x 3) = { lo := 0x8000FFFF00800001, hi := 0x0000000000000000 } ∧
    r9.getV (x 3) = { lo := 0xFFFFFFFF00000000, hi := 0x0000000100000000 } ∧
    r10.getV (x 3) = { lo := 0x0000000100000001, hi := 0x0000000100010000 } ∧
    r11.getV (x 3) = { lo := 0x8000000000000000, hi := 0x0000000000000000 } ∧
    r12.getV (x 3) = { lo := 0x8000000000000001, hi := 0x0000000000000000 } ∧
    r13.getV (x 3) = { lo := 0x0000000000000000, hi := 0x0000000000000000 } ∧
    r14.getV (x 3) = { lo := 0x8000000000000000, hi := 0x0000000000000001 } ∧
    r15.getV (x 3) = { lo := 0xFFFFFFFFFFFFFFFF, hi := 0x8000000000000000 } ∧
    r16.getV (x 3) = { lo := 0x0000000000000001, hi := 0x8000000000000000 } ∧
    r17.getV (x 3) = { lo := 0x0000000000000000, hi := 0x0000000000000000 } ∧
    r18.getV (x 3) = { lo := 0x0000000000000000, hi := 0x0000000000000000 } := by
  native_decide
