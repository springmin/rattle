-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD FP compare-with-zero instructions:
    FCMEQ/FCMGT/FCMGE/FCMLE/FCMLT #0.0 for H/S/D lanes. -/

def advFpCmpZero (size : VecSize) (kind : VecFpCmpKind) (rd rn : Reg) : Instr :=
  .vFp (.cmpZero size kind rd rn)

def fpCmpZeroEncodingSamples : List (Instr × UInt32) :=
  [ (advFpCmpZero .h4 .fcmeq (x 0) (x 1), 0x0EF8D820)
  , (advFpCmpZero .h8 .fcmeq (x 0) (x 1), 0x4EF8D820)
  , (advFpCmpZero .h4 .fcmgt (x 0) (x 1), 0x0EF8C820)
  , (advFpCmpZero .h4 .fcmge (x 0) (x 1), 0x2EF8C820)
  , (advFpCmpZero .h4 .fcmle (x 0) (x 1), 0x2EF8D820)
  , (advFpCmpZero .h4 .fcmlt (x 0) (x 1), 0x0EF8E820)
  , (advFpCmpZero .s2 .fcmeq (x 0) (x 1), 0x0EA0D820)
  , (advFpCmpZero .s4 .fcmeq (x 0) (x 1), 0x4EA0D820)
  , (advFpCmpZero .s2 .fcmgt (x 0) (x 1), 0x0EA0C820)
  , (advFpCmpZero .s4 .fcmgt (x 0) (x 1), 0x4EA0C820)
  , (advFpCmpZero .s2 .fcmge (x 0) (x 1), 0x2EA0C820)
  , (advFpCmpZero .s4 .fcmge (x 0) (x 1), 0x6EA0C820)
  , (advFpCmpZero .s2 .fcmle (x 0) (x 1), 0x2EA0D820)
  , (advFpCmpZero .s4 .fcmle (x 0) (x 1), 0x6EA0D820)
  , (advFpCmpZero .s2 .fcmlt (x 0) (x 1), 0x0EA0E820)
  , (advFpCmpZero .s4 .fcmlt (x 0) (x 1), 0x4EA0E820)
  , (advFpCmpZero .d2 .fcmeq (x 0) (x 1), 0x4EE0D820)
  , (advFpCmpZero .d2 .fcmgt (x 0) (x 1), 0x4EE0C820)
  , (advFpCmpZero .d2 .fcmge (x 0) (x 1), 0x6EE0C820)
  , (advFpCmpZero .d2 .fcmle (x 0) (x 1), 0x6EE0D820)
  , (advFpCmpZero .d2 .fcmlt (x 0) (x 1), 0x4EE0E820)
  ]

theorem adv_fp_cmp_zero_encodings :
    fpCmpZeroEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

theorem adv_fp_cmp_zero_invalid_decoding :
    decode? 0x0EE0D820 = none := by
  native_decide

def fpCmpZeroFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def fpCmpZeroRun (fp : FpState) (instr : Instr) : FpState :=
  let s0 : State := { pc := 0x1000, fp := fp }
  match exec s0 instr with
  | .running s' => s'.fp
  | _ => {}

def fpCmpZeroState : FpState :=
  fpCmpZeroFp [
    (1, { lo := 0x80000000BC003C00, hi := 0xB8003800FC007C00 }),
    (2, { lo := 0x03FF00017C0B7E0A, hi := 0x80010400FBFF7BFF }),
    (3, { lo := 0xBF8000003F800000, hi := 0x8000000000000000 }),
    (4, { lo := 0xFF8000007F800000, hi := 0x7F80000B7FC0000A }),
    (5, { lo := 0x3FF0000000000000, hi := 0xBFF0000000000000 }),
    (6, { lo := 0, hi := 0x8000000000000000 }),
    (7, { lo := 0x7FF0000000000000, hi := 0xFFF0000000000000 }),
    (8, { lo := 0x7FF800000000000A, hi := 0x7FF000000000000B })
  ]

theorem adv_fp_cmp_zero_h_execution :
    let c1 := fpCmpZeroRun fpCmpZeroState
      (advFpCmpZero .h4 .fcmeq (x 20) (x 1))
    let c2 := fpCmpZeroRun fpCmpZeroState
      (advFpCmpZero .h8 .fcmgt (x 21) (x 1))
    let c3 := fpCmpZeroRun fpCmpZeroState
      (advFpCmpZero .h4 .fcmge (x 22) (x 1))
    let c4 := fpCmpZeroRun fpCmpZeroState
      (advFpCmpZero .h8 .fcmle (x 23) (x 1))
    let c5 := fpCmpZeroRun fpCmpZeroState
      (advFpCmpZero .h4 .fcmlt (x 24) (x 1))
    let c6 := fpCmpZeroRun fpCmpZeroState
      (advFpCmpZero .h8 .fcmle (x 25) (x 2))
    let c7 := fpCmpZeroRun fpCmpZeroState
      (advFpCmpZero .h8 .fcmeq (x 26) (x 2))
    c1.getV (x 20) = { lo := 0xFFFFFFFF00000000, hi := 0 } ∧
    c2.getV (x 21) = { lo := 0x000000000000FFFF, hi := 0x0000FFFF0000FFFF } ∧
    c3.getV (x 22) = { lo := 0xFFFFFFFF0000FFFF, hi := 0 } ∧
    c4.getV (x 23) = { lo := 0xFFFFFFFFFFFF0000, hi := 0xFFFF0000FFFF0000 } ∧
    c5.getV (x 24) = { lo := 0x00000000FFFF0000, hi := 0 } ∧
    c6.getV (x 25) = { lo := 0, hi := 0xFFFF0000FFFF0000 } ∧
    c7.getV (x 26) = { lo := 0, hi := 0 } := by
  native_decide

theorem adv_fp_cmp_zero_sd_execution :
    let s1 := fpCmpZeroRun fpCmpZeroState
      (advFpCmpZero .s4 .fcmeq (x 20) (x 3))
    let s2 := fpCmpZeroRun fpCmpZeroState
      (advFpCmpZero .s2 .fcmgt (x 21) (x 3))
    let s3 := fpCmpZeroRun fpCmpZeroState
      (advFpCmpZero .s4 .fcmge (x 22) (x 3))
    let s4 := fpCmpZeroRun fpCmpZeroState
      (advFpCmpZero .s4 .fcmle (x 23) (x 3))
    let s5 := fpCmpZeroRun fpCmpZeroState
      (advFpCmpZero .s2 .fcmlt (x 24) (x 3))
    let s6 := fpCmpZeroRun fpCmpZeroState
      (advFpCmpZero .s4 .fcmgt (x 25) (x 4))
    let d1 := fpCmpZeroRun fpCmpZeroState
      (advFpCmpZero .d2 .fcmeq (x 26) (x 5))
    let d2 := fpCmpZeroRun fpCmpZeroState
      (advFpCmpZero .d2 .fcmgt (x 27) (x 5))
    let d3 := fpCmpZeroRun fpCmpZeroState
      (advFpCmpZero .d2 .fcmeq (x 28) (x 6))
    let d4 := fpCmpZeroRun fpCmpZeroState
      (advFpCmpZero .d2 .fcmge (x 29) (x 6))
    let d5 := fpCmpZeroRun fpCmpZeroState
      (advFpCmpZero .d2 .fcmlt (x 30) (x 6))
    let d6 := fpCmpZeroRun fpCmpZeroState
      (advFpCmpZero .d2 .fcmle (x 31) (x 7))
    let d7 := fpCmpZeroRun fpCmpZeroState
      (advFpCmpZero .d2 .fcmgt (x 0) (x 8))
    s1.getV (x 20) = { lo := 0, hi := 0xFFFFFFFFFFFFFFFF } ∧
    s2.getV (x 21) = { lo := 0x00000000FFFFFFFF, hi := 0 } ∧
    s3.getV (x 22) = { lo := 0x00000000FFFFFFFF, hi := 0xFFFFFFFFFFFFFFFF } ∧
    s4.getV (x 23) = { lo := 0xFFFFFFFF00000000, hi := 0xFFFFFFFFFFFFFFFF } ∧
    s5.getV (x 24) = { lo := 0xFFFFFFFF00000000, hi := 0 } ∧
    s6.getV (x 25) = { lo := 0x00000000FFFFFFFF, hi := 0 } ∧
    d1.getV (x 26) = { lo := 0, hi := 0 } ∧
    d2.getV (x 27) = { lo := 0xFFFFFFFFFFFFFFFF, hi := 0 } ∧
    d3.getV (x 28) = { lo := 0xFFFFFFFFFFFFFFFF, hi := 0xFFFFFFFFFFFFFFFF } ∧
    d4.getV (x 29) = { lo := 0xFFFFFFFFFFFFFFFF, hi := 0xFFFFFFFFFFFFFFFF } ∧
    d5.getV (x 30) = { lo := 0, hi := 0 } ∧
    d6.getV (x 31) = { lo := 0, hi := 0xFFFFFFFFFFFFFFFF } ∧
    d7.getV (x 0) = { lo := 0, hi := 0 } := by
  native_decide
