-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD FP16 vector comparisons, conversions, rounding and
    float-to-integer conversions for 4H/8H lanes, plus FACGE for S/D. -/

def advFpCmp (size : VecSize) (kind : VecFpCmpKind) (rd rn rm : Reg) : Instr :=
  .vFp (.cmp size kind rd rn rm)

def advFpCvt (size : VecSize) (kind : VecFpCvtKind) (rd rn : Reg) : Instr :=
  .vFp (.cvt size kind rd rn)

def advFpRint (size : VecSize) (mode : FRintSKind) (rd rn : Reg) : Instr :=
  .vFp (.rint size mode rd rn)

def advFpCvtInt (size : VecSize) (mode : FCvtIntSKind) (rd rn : Reg) : Instr :=
  .vFp (.cvtInt size mode rd rn)

def fpHConvertCompareEncodingSamples : List (Instr × UInt32) :=
  [ (advFpCmp .h4 .fcmeq (x 0) (x 1) (x 2), 0x0E422420)
  , (advFpCmp .h4 .fcmgt (x 0) (x 1) (x 2), 0x2EC22420)
  , (advFpCmp .h8 .fcmgt (x 0) (x 1) (x 2), 0x6EC22420)
  , (advFpCmp .h4 .fcmge (x 0) (x 1) (x 2), 0x2E422420)
  , (advFpCmp .h4 .facge (x 0) (x 1) (x 2), 0x2E422C20)
  , (advFpCmp .h4 .facgt (x 0) (x 1) (x 2), 0x2EC22C20)
  , (advFpCmp .s2 .facge (x 0) (x 1) (x 2), 0x2E22EC20)
  , (advFpCmp .s4 .facge (x 0) (x 1) (x 2), 0x6E22EC20)
  , (advFpCmp .d2 .facge (x 0) (x 1) (x 2), 0x6E62EC20)
  , (advFpCvt .h4 .scvtf (x 0) (x 1), 0x0E79D820)
  , (advFpCvt .h8 .scvtf (x 0) (x 1), 0x4E79D820)
  , (advFpCvt .h4 .ucvtf (x 0) (x 1), 0x2E79D820)
  , (advFpCvt .h4 .fcvtzs (x 0) (x 1), 0x0EF9B820)
  , (advFpCvt .h4 .fcvtzu (x 0) (x 1), 0x2EF9B820)
  , (advFpRint .h4 .n (x 0) (x 1), 0x0E798820)
  , (advFpRint .h8 .n (x 0) (x 1), 0x4E798820)
  , (advFpRint .h4 .p (x 0) (x 1), 0x0EF98820)
  , (advFpRint .h4 .m (x 0) (x 1), 0x0E799820)
  , (advFpRint .h4 .z (x 0) (x 1), 0x0EF99820)
  , (advFpRint .h4 .a (x 0) (x 1), 0x2E798820)
  , (advFpRint .h4 .x (x 0) (x 1), 0x2E799820)
  , (advFpRint .h4 .i (x 0) (x 1), 0x2EF99820)
  , (advFpCvtInt .h4 .ns (x 0) (x 1), 0x0E79A820)
  , (advFpCvtInt .h8 .ns (x 0) (x 1), 0x4E79A820)
  , (advFpCvtInt .h4 .nu (x 0) (x 1), 0x2E79A820)
  , (advFpCvtInt .h4 .ps (x 0) (x 1), 0x0EF9A820)
  , (advFpCvtInt .h4 .pu (x 0) (x 1), 0x2EF9A820)
  , (advFpCvtInt .h4 .ms (x 0) (x 1), 0x0E79B820)
  , (advFpCvtInt .h4 .mu (x 0) (x 1), 0x2E79B820)
  , (advFpCvtInt .h4 .as (x 0) (x 1), 0x0E79C820)
  , (advFpCvtInt .h4 .au (x 0) (x 1), 0x2E79C820)
  ]

theorem adv_fp16_convert_compare_encodings :
    fpHConvertCompareEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

def fpHCcFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def fpHCcRun (fp : FpState) (instr : Instr) : FpState :=
  let s0 : State := { pc := 0x1000, fp := fp }
  match exec s0 instr with
  | .running s' => s'.fp
  | _ => {}

def fpHConvertCompareState : FpState :=
  fpHCcFp [
    (1, { lo := 0xBE003E00BC003C00, hi := 0xC000355540003800 }),
    (2, { lo := 0x80007C0B3C007E0A, hi := 0x03FFFC007C000000 }),
    (3, { lo := 0xE4007BFF78007000, hi := 0x3C01FBFFF800EC00 }),
    (4, { lo := 0x40000000C0000000, hi := 0 }),
    (5, { lo := 0xC000000040400000, hi := 0 }),
    (6, { lo := 0xC000000000000000, hi := 0x4000000000000000 }),
    (7, { lo := 0x4008000000000000, hi := 0xC000000000000000 })
  ]

theorem adv_fp16_compare_execution :
    let c1 := fpHCcRun fpHConvertCompareState
      (advFpCmp .h4 .fcmeq (x 20) (x 1) (x 2))
    let c2 := fpHCcRun fpHConvertCompareState
      (advFpCmp .h8 .fcmge (x 21) (x 1) (x 2))
    let c3 := fpHCcRun fpHConvertCompareState
      (advFpCmp .h4 .facge (x 22) (x 1) (x 2))
    let c4 := fpHCcRun fpHConvertCompareState
      (advFpCmp .h8 .facgt (x 23) (x 1) (x 2))
    let c5 := fpHCcRun fpHConvertCompareState
      (advFpCmp .h4 .fcmgt (x 24) (x 2) (x 3))
    let c6 := fpHCcRun fpHConvertCompareState
      (advFpCmp .h8 .fcmge (x 25) (x 2) (x 3))
    let c7 := fpHCcRun fpHConvertCompareState
      (advFpCmp .s2 .facge (x 26) (x 4) (x 5))
    let c8 := fpHCcRun fpHConvertCompareState
      (advFpCmp .d2 .facge (x 27) (x 6) (x 7))
    c1.getV (x 20) = { lo := 0, hi := 0 } ∧
    c2.getV (x 21) = { lo := 0, hi := 0x0000FFFF0000FFFF } ∧
    c3.getV (x 22) = { lo := 0xFFFF0000FFFF0000, hi := 0 } ∧
    c4.getV (x 23) = { lo := 0xFFFF000000000000, hi := 0xFFFF00000000FFFF } ∧
    c5.getV (x 24) = { lo := 0xFFFF000000000000, hi := 0 } ∧
    c6.getV (x 25) = { lo := 0xFFFF000000000000, hi := 0x00000000FFFFFFFF } ∧
    c7.getV (x 26) = { lo := 0xFFFFFFFF00000000, hi := 0 } ∧
    c8.getV (x 27) = { lo := 0, hi := 0xFFFFFFFFFFFFFFFF } := by
  native_decide

theorem adv_fp16_convert_rint_execution :
    let v1 := fpHCcRun fpHConvertCompareState
      (advFpCvt .h4 .scvtf (x 20) (x 1))
    let v2 := fpHCcRun fpHConvertCompareState
      (advFpCvt .h8 .ucvtf (x 21) (x 1))
    let v3 := fpHCcRun fpHConvertCompareState
      (advFpCvt .h4 .fcvtzs (x 22) (x 1))
    let v4 := fpHCcRun fpHConvertCompareState
      (advFpCvt .h8 .fcvtzu (x 23) (x 1))
    let v5 := fpHCcRun fpHConvertCompareState
      (advFpCvt .h4 .fcvtzs (x 24) (x 3))
    let v6 := fpHCcRun fpHConvertCompareState
      (advFpCvt .h4 .fcvtzu (x 25) (x 3))
    let r1 := fpHCcRun fpHConvertCompareState
      (advFpRint .h4 .n (x 26) (x 1))
    let r2 := fpHCcRun fpHConvertCompareState
      (advFpRint .h4 .p (x 27) (x 1))
    let r3 := fpHCcRun fpHConvertCompareState
      (advFpRint .h4 .m (x 28) (x 1))
    let r4 := fpHCcRun fpHConvertCompareState
      (advFpRint .h4 .z (x 29) (x 1))
    let r5 := fpHCcRun fpHConvertCompareState
      (advFpRint .h4 .a (x 30) (x 1))
    let r6 := fpHCcRun fpHConvertCompareState
      (advFpRint .h8 .x (x 31) (x 1))
    let r7 := fpHCcRun fpHConvertCompareState
      (advFpRint .h4 .i (x 0) (x 1))
    let r8 := fpHCcRun fpHConvertCompareState
      (advFpRint .h4 .n (x 20) (x 2))
    v1.getV (x 20) = { lo := 0xF42073C0F4407380, hi := 0 } ∧
    v2.getV (x 21) = { lo := 0x79F073C079E07380, hi := 0x7A0072AB74007300 } ∧
    v3.getV (x 22) = { lo := 0xFFFF0001FFFF0001, hi := 0 } ∧
    v4.getV (x 23) = { lo := 0x0000000100000001, hi := 0x0000000000020000 } ∧
    v5.getV (x 24) = { lo := 0xFC007FFF7FFF2000, hi := 0 } ∧
    v6.getV (x 25) = { lo := 0x0000FFE080002000, hi := 0 } ∧
    r1.getV (x 26) = { lo := 0xC0004000BC003C00, hi := 0 } ∧
    r2.getV (x 27) = { lo := 0xBC004000BC003C00, hi := 0 } ∧
    r3.getV (x 28) = { lo := 0xC0003C00BC003C00, hi := 0 } ∧
    r4.getV (x 29) = { lo := 0xBC003C00BC003C00, hi := 0 } ∧
    r5.getV (x 30) = { lo := 0xC0004000BC003C00, hi := 0 } ∧
    r6.getV (x 31) = { lo := 0xC0004000BC003C00, hi := 0xC000000040000000 } ∧
    r7.getV (x 0) = { lo := 0xC0004000BC003C00, hi := 0 } ∧
    r8.getV (x 20) = { lo := 0x80007E0B3C007E0A, hi := 0 } := by
  native_decide

theorem adv_fp16_cvt_int_execution :
    let i1 := fpHCcRun fpHConvertCompareState
      (advFpCvtInt .h4 .ns (x 20) (x 1))
    let i2 := fpHCcRun fpHConvertCompareState
      (advFpCvtInt .h4 .nu (x 21) (x 1))
    let i3 := fpHCcRun fpHConvertCompareState
      (advFpCvtInt .h4 .ps (x 22) (x 1))
    let i4 := fpHCcRun fpHConvertCompareState
      (advFpCvtInt .h4 .pu (x 23) (x 1))
    let i5 := fpHCcRun fpHConvertCompareState
      (advFpCvtInt .h4 .ms (x 24) (x 1))
    let i6 := fpHCcRun fpHConvertCompareState
      (advFpCvtInt .h4 .mu (x 25) (x 1))
    let i7 := fpHCcRun fpHConvertCompareState
      (advFpCvtInt .h4 .as (x 26) (x 1))
    let i8 := fpHCcRun fpHConvertCompareState
      (advFpCvtInt .h4 .au (x 27) (x 1))
    let i9 := fpHCcRun fpHConvertCompareState
      (advFpCvtInt .h4 .ns (x 28) (x 3))
    let i10 := fpHCcRun fpHConvertCompareState
      (advFpCvtInt .h4 .nu (x 29) (x 3))
    let i11 := fpHCcRun fpHConvertCompareState
      (advFpCvtInt .h4 .as (x 30) (x 3))
    let i12 := fpHCcRun fpHConvertCompareState
      (advFpCvtInt .h4 .au (x 31) (x 3))
    i1.getV (x 20) = { lo := 0xFFFE0002FFFF0001, hi := 0 } ∧
    i2.getV (x 21) = { lo := 0x0000000200000001, hi := 0 } ∧
    i3.getV (x 22) = { lo := 0xFFFF0002FFFF0001, hi := 0 } ∧
    i4.getV (x 23) = { lo := 0x0000000200000001, hi := 0 } ∧
    i5.getV (x 24) = { lo := 0xFFFE0001FFFF0001, hi := 0 } ∧
    i6.getV (x 25) = { lo := 0x0000000100000001, hi := 0 } ∧
    i7.getV (x 26) = { lo := 0xFFFE0002FFFF0001, hi := 0 } ∧
    i8.getV (x 27) = { lo := 0x0000000200000001, hi := 0 } ∧
    i9.getV (x 28) = { lo := 0xFC007FFF7FFF2000, hi := 0 } ∧
    i10.getV (x 29) = { lo := 0x0000FFE080002000, hi := 0 } ∧
    i11.getV (x 30) = { lo := 0xFC007FFF7FFF2000, hi := 0 } ∧
    i12.getV (x 31) = { lo := 0x0000FFE080002000, hi := 0 } := by
  native_decide
