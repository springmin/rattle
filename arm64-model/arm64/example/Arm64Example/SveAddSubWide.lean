-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE2 add/subtract wide (bottom/top) SADDWB/SADDWT/SSUBWB/SSUBWT and
    unsigned UADDWB/UADDWT/USUBWB/USUBWT: encodings, decode/encode round
    trips, signed/unsigned wrapping at H/S/D widths and bottom/top source
    element selection. -/

def sawInstr (unsigned subtract top : Bool) (bits : UInt32)
    (zd zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.smeExt (.sveAddSubWide unsigned subtract top bits
    zd zn zm))))

def sawEncodingSamples : List (Instr × UInt32) :=
  [ (sawInstr false false false 16 (x 0) (x 1) (x 2), 0x45424020)
  , (sawInstr false false true 32 (x 3) (x 4) (x 5), 0x45854483)
  , (sawInstr false true false 64 (x 6) (x 7) (x 8), 0x45C850E6)
  , (sawInstr false true true 16 (x 9) (x 10) (x 11), 0x454B5549)
  , (sawInstr true false false 32 (x 12) (x 13) (x 14), 0x458E49AC)
  , (sawInstr true false true 64 (x 15) (x 16) (x 17), 0x45D14E0F)
  , (sawInstr true true false 16 (x 18) (x 19) (x 20), 0x45545A72)
  , (sawInstr true true true 32 (x 21) (x 22) (x 23), 0x45975ED5)
  ]

theorem sve_add_sub_wide_encodings :
    sawEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (sawInstr false false false 16 (x 31) (x 30) (x 29))) =
      some (sawInstr false false false 16 (x 31) (x 30) (x 29)) ∧
    decode? (encode (sawInstr false true true 32 (x 31) (x 30) (x 29))) =
      some (sawInstr false true true 32 (x 31) (x 30) (x 29)) ∧
    decode? (encode (sawInstr true true false 64 (x 31) (x 30) (x 29))) =
      some (sawInstr true true false 64 (x 31) (x 30) (x 29)) := by
  decide +kernel

def sawZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def sawCheck : Nat → List UInt64 → Nat → ZReg → Bool
  | _, [], _, _ => true
  | bits, e :: es, i, z => (z.getLane bits i == e) && sawCheck bits es (i + 1) z

def sawZnH : ZReg :=
  sawZVec 16 [0x0001, 0xFFFE, 0x7FFF, 0x8000,
              0x0005, 0xFFFA, 0x0064, 0xFF9C]
def sawZmH : ZReg :=
  sawZVec 8 [0x80, 0x7F, 0xFF, 0x01, 0x7F, 0x80, 0x02, 0xFE,
             0x0A, 0xF6, 0x64, 0x9C, 0x32, 0xCE, 0x05, 0xFB]

def sawZnS : ZReg :=
  sawZVec 32 [0x00000001, 0xFFFFFFFE, 0x7FFFFFFF, 0x80000000]
def sawZmS : ZReg :=
  sawZVec 16 [0x8000, 0x7FFF, 0xFFFF, 0x0001,
              0x1234, 0xEDCC, 0x7FFF, 0x8000]

def sawZnD : ZReg :=
  sawZVec 64 [0x0000000000000001, 0xFFFFFFFFFFFFFFFF]
def sawZmD : ZReg :=
  sawZVec 32 [0x80000000, 0x7FFFFFFF, 0xFFFFFFFF, 0x00000001]

theorem sve_add_sub_wide_semantics_h :
    sawCheck 16 [0xFF81, 0xFFFD, 0x807E, 0x8002,
                 0x000F, 0x005E, 0x0096, 0xFFA1] 0
      (sveAddSubWideZ false false false 16 128 sawZnH sawZmH) = true ∧
    sawCheck 16 [0x0080, 0xFFFF, 0x7F7F, 0x7FFE,
                 0xFFFB, 0xFF96, 0x0032, 0xFF97] 0
      (sveAddSubWideZ false false true 16 128 sawZnH sawZmH) = true ∧
    sawCheck 16 [0x0081, 0xFFFF, 0x7F80, 0x7FFE,
                 0xFFFB, 0xFF96, 0x0032, 0xFF97] 0
      (sveAddSubWideZ false true false 16 128 sawZnH sawZmH) = true ∧
    sawCheck 16 [0xFF82, 0xFFFD, 0x807F, 0x8002,
                 0x000F, 0x005E, 0x0096, 0xFFA1] 0
      (sveAddSubWideZ false true true 16 128 sawZnH sawZmH) = true ∧
    sawCheck 16 [0x0081, 0x00FD, 0x807E, 0x8002,
                 0x000F, 0x005E, 0x0096, 0xFFA1] 0
      (sveAddSubWideZ true false false 16 128 sawZnH sawZmH) = true ∧
    sawCheck 16 [0x0080, 0xFFFF, 0x807F, 0x80FE,
                 0x00FB, 0x0096, 0x0132, 0x0097] 0
      (sveAddSubWideZ true false true 16 128 sawZnH sawZmH) = true ∧
    sawCheck 16 [0xFF81, 0xFEFF, 0x7F80, 0x7FFE,
                 0xFFFB, 0xFF96, 0x0032, 0xFF97] 0
      (sveAddSubWideZ true true false 16 128 sawZnH sawZmH) = true ∧
    sawCheck 16 [0xFF82, 0xFFFD, 0x7F7F, 0x7F02,
                 0xFF0F, 0xFF5E, 0xFF96, 0xFEA1] 0
      (sveAddSubWideZ true true true 16 128 sawZnH sawZmH) = true := by
  native_decide

theorem sve_add_sub_wide_semantics_sd :
    sawCheck 32 [0xFFFF8001, 0xFFFFFFFD, 0x80001233, 0x80007FFF] 0
      (sveAddSubWideZ false false false 32 128 sawZnS sawZmS) = true ∧
    sawCheck 32 [0x00008000, 0xFFFFFFFF, 0x7FFFEDCB, 0x7FFF8000] 0
      (sveAddSubWideZ false false true 32 128 sawZnS sawZmS) = true ∧
    sawCheck 32 [0x00008001, 0xFFFFFFFF, 0x7FFFEDCB, 0x7FFF8001] 0
      (sveAddSubWideZ false true false 32 128 sawZnS sawZmS) = true ∧
    sawCheck 32 [0xFFFF8002, 0xFFFFFFFD, 0x80001233, 0x80008000] 0
      (sveAddSubWideZ false true true 32 128 sawZnS sawZmS) = true ∧
    sawCheck 32 [0x00008001, 0x0000FFFD, 0x80001233, 0x80007FFF] 0
      (sveAddSubWideZ true false false 32 128 sawZnS sawZmS) = true ∧
    sawCheck 32 [0x00008000, 0xFFFFFFFF, 0x8000EDCB, 0x80008000] 0
      (sveAddSubWideZ true false true 32 128 sawZnS sawZmS) = true ∧
    sawCheck 32 [0xFFFF8001, 0xFFFEFFFF, 0x7FFFEDCB, 0x7FFF8001] 0
      (sveAddSubWideZ true true false 32 128 sawZnS sawZmS) = true ∧
    sawCheck 32 [0xFFFF8002, 0xFFFFFFFD, 0x7FFF1233, 0x7FFF8000] 0
      (sveAddSubWideZ true true true 32 128 sawZnS sawZmS) = true ∧
    sawCheck 64 [0xFFFFFFFF80000001, 0xFFFFFFFFFFFFFFFE] 0
      (sveAddSubWideZ false false false 64 128 sawZnD sawZmD) = true ∧
    sawCheck 64 [0x0000000080000000, 0x0000000000000000] 0
      (sveAddSubWideZ false false true 64 128 sawZnD sawZmD) = true ∧
    sawCheck 64 [0x0000000080000001, 0x0000000000000000] 0
      (sveAddSubWideZ false true false 64 128 sawZnD sawZmD) = true ∧
    sawCheck 64 [0xFFFFFFFF80000002, 0xFFFFFFFFFFFFFFFE] 0
      (sveAddSubWideZ false true true 64 128 sawZnD sawZmD) = true ∧
    sawCheck 64 [0x0000000080000001, 0x00000000FFFFFFFE] 0
      (sveAddSubWideZ true false false 64 128 sawZnD sawZmD) = true ∧
    sawCheck 64 [0x0000000080000000, 0x0000000000000000] 0
      (sveAddSubWideZ true false true 64 128 sawZnD sawZmD) = true ∧
    sawCheck 64 [0xFFFFFFFF80000001, 0xFFFFFFFF00000000] 0
      (sveAddSubWideZ true true false 64 128 sawZnD sawZmD) = true ∧
    sawCheck 64 [0xFFFFFFFF80000002, 0xFFFFFFFFFFFFFFFE] 0
      (sveAddSubWideZ true true true 64 128 sawZnD sawZmD) = true := by
  native_decide
