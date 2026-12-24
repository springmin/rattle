-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD absolute-difference accumulate SABA/UABA and saturating
    variable vector shifts SQSHL/UQSHL/SQRSHL/UQRSHL. -/

def advAba (isUnsigned : Bool) (size : VecSize)
    (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vAba isUnsigned size vd vn vm)))

def advShiftSat (isUnsigned isRounding : Bool) (size : VecSize)
    (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vShiftSat isUnsigned isRounding size vd vn vm)))

def abaShiftEncodingSamples : List (Instr × UInt32) :=
  [ (advAba false .b8 (x 0) (x 1) (x 2), 0x0E227C20)
  , (advAba false .b16 (x 0) (x 1) (x 2), 0x4E227C20)
  , (advAba false .h4 (x 0) (x 1) (x 2), 0x0E627C20)
  , (advAba false .h8 (x 0) (x 1) (x 2), 0x4E627C20)
  , (advAba true .b8 (x 0) (x 1) (x 2), 0x2E227C20)
  , (advAba true .s4 (x 0) (x 1) (x 2), 0x6EA27C20)
  , (advShiftSat false false .b8 (x 0) (x 1) (x 2), 0x0E224C20)
  , (advShiftSat false false .h4 (x 0) (x 1) (x 2), 0x0E624C20)
  , (advShiftSat false false .d2 (x 0) (x 1) (x 2), 0x4EE24C20)
  , (advShiftSat true false .b16 (x 0) (x 1) (x 2), 0x6E224C20)
  , (advShiftSat true false .s4 (x 0) (x 1) (x 2), 0x6EA24C20)
  , (advShiftSat false true .b8 (x 0) (x 1) (x 2), 0x0E225C20)
  , (advShiftSat false true .h8 (x 0) (x 1) (x 2), 0x4E625C20)
  , (advShiftSat false true .d2 (x 0) (x 1) (x 2), 0x4EE25C20)
  , (advShiftSat true true .b8 (x 0) (x 1) (x 2), 0x2E225C20)
  , (advShiftSat true true .s4 (x 0) (x 1) (x 2), 0x6EA25C20)
  , (advShiftSat true true .d2 (x 0) (x 1) (x 2), 0x6EE25C20)
  ]

theorem adv_aba_shift_encodings :
    abaShiftEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

theorem adv_aba_shift_invalid_decoding :
    decode? 0x0EE27C20 = none := by
  native_decide

def abaShiftFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def abaShiftRun (fp : FpState) (instr : Instr) : FpState :=
  let s0 : State := { pc := 0x1000, fp := fp }
  match exec s0 instr with
  | .running s' => s'.fp
  | _ => {}

def abaShiftState : FpState :=
  abaShiftFp [
    (1, { lo := 0x55C040FF807F0100, hi := 0x08817EF00FFE02AA }),
    (2, { lo := 0x7F7FFF01807F8000, hi := 0x0FF055AA7EC04040 }),
    (3, { lo := 0x01FF0180800001FF, hi := 0x2211F00F0201AA55 }),
    (4, { lo := 0x80007FFFFFFF0001, hi := 0x80010100FFFF1234 }),
    (5, { lo := 0x80007FFF00010000, hi := 0x4000ABCD1234FFFF }),
    (6, { lo := 0x7FFF8000FFFEFFFF, hi := 0xC000000300020001 }),
    (7, { lo := 0xFFFFFFFF00000001, hi := 0x800000007FFFFFFF }),
    (8, { lo := 0x8000000000000000, hi := 0x000000017FFFFFFF }),
    (9, { lo := 0x7FFFFFFFFFFFFFFF, hi := 0xFFFFFFFF00000001 }),
    (10, { lo := 0x55C040FF807F0100, hi := 0x08817EF00FFE02AA }),
    (11, { lo := 0xFEFF090807020100, hi := 0x06050403F7F8F9FD }),
    (12, { lo := 0x80007FFF00010000, hi := 0x4000ABCD1234FFFF }),
    (13, { lo := 0x000F000200010000, hi := 0xFFFEFFFF00110010 }),
    (14, { lo := 0x8000000000000000, hi := 0x000000017FFFFFFF }),
    (15, { lo := 0x0000001F00000000, hi := 0xFFFFFFFF00000020 }),
    (16, { lo := 0x8000000000000000, hi := 1 }),
    (17, { lo := 1, hi := 0xFFFFFFFFFFFFFFFF })
  ]

theorem adv_aba_execution :
    let b1 := abaShiftRun abaShiftState
      (advAba false .b8 (x 1) (x 2) (x 3))
    let b2 := abaShiftRun abaShiftState
      (advAba true .b8 (x 1) (x 2) (x 3))
    let h1 := abaShiftRun abaShiftState
      (advAba false .h8 (x 4) (x 5) (x 6))
    let h2 := abaShiftRun abaShiftState
      (advAba true .h8 (x 4) (x 5) (x 6))
    b1.getV (x 1) = { lo := 0xD340428080FE8201, hi := 0 } ∧
    b2.getV (x 1) = { lo := 0xD3403E7E80FE80FF, hi := 0 } ∧
    h1.getV (x 4) = { lo := 0x7FFF7FFE00020002, hi := 0x0001553612311236 } ∧
    h2.getV (x 4) = { lo := 0x80018000FFFC0000, hi := 0x0001ACCA12311232 } := by
  native_decide

theorem adv_shift_sat_execution :
    let s1 := abaShiftRun abaShiftState
      (advShiftSat false false .b8 (x 20) (x 10) (x 11))
    let s2 := abaShiftRun abaShiftState
      (advShiftSat true false .b16 (x 21) (x 10) (x 11))
    let s3 := abaShiftRun abaShiftState
      (advShiftSat false true .h8 (x 22) (x 12) (x 13))
    let s4 := abaShiftRun abaShiftState
      (advShiftSat true true .s4 (x 23) (x 14) (x 15))
    let s5 := abaShiftRun abaShiftState
      (advShiftSat false false .d2 (x 24) (x 16) (x 17))
    let s6 := abaShiftRun abaShiftState
      (advShiftSat true true .d2 (x 25) (x 16) (x 17))
    s1.getV (x 20) = { lo := 0x15E07F80807F0200, hi := 0 } ∧
    s2.getV (x 21) = { lo := 0x1560FFFFFFFF0200, hi := 0xFFFFFFFF00000015 } ∧
    s3.getV (x 22) = { lo := 0x80007FFF00020000, hi := 0x1000D5E77FFF8000 } ∧
    s4.getV (x 23) = { lo := 0xFFFFFFFF00000000, hi := 0x00000001FFFFFFFF } ∧
    s5.getV (x 24) = { lo := 0x8000000000000000, hi := 0 } ∧
    s6.getV (x 25) = { lo := 0xFFFFFFFFFFFFFFFF, hi := 0x0000000000000001 } := by
  native_decide
