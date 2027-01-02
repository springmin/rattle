-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 ZA widening BFloat16-to-single BFMLAL/BFMLSL over 1/2/4
    double-vector groups (zzv/zzw) and indexed forms with 3-bit halfword
    selection, including BFMLSL sign negation and fused single rounding. -/

def zbfInstr (isSub : Bool) (form : SmeZaDotForm) (nreg : UInt32)
    (wv : Reg) (offset : UInt32) (zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.smeExt (.zaBfmlal isSub form nreg wv offset zn zm))))

def zbfIdxInstr (isSub : Bool) (nreg : UInt32) (wv : Reg)
    (offset : UInt32) (zn zm : Reg) (index : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.smeExt (.zaBfmlalIdx isSub nreg wv offset zn zm index))))

def zbfEncodingSamples : List (Instr × UInt32) :=
  [ (zbfInstr false .zzv 1 (x 8) 0 (x 0) (x 2), 0xC1220C10)
  , (zbfInstr false .zzv 2 (x 10) 4 (x 0) (x 2), 0xC1224812)
  , (zbfInstr false .zzv 4 (x 9) 2 (x 4) (x 8), 0xC1382891)
  , (zbfInstr false .zzw 2 (x 10) 4 (x 0) (x 2), 0xC1A24812)
  , (zbfInstr false .zzw 4 (x 11) 6 (x 4) (x 8), 0xC1A96893)
  , (zbfInstr true .zzv 1 (x 8) 0 (x 0) (x 2), 0xC1220C18)
  , (zbfInstr true .zzv 2 (x 10) 4 (x 0) (x 2), 0xC122481A)
  , (zbfInstr true .zzv 4 (x 9) 2 (x 4) (x 8), 0xC1382899)
  , (zbfInstr true .zzw 2 (x 10) 4 (x 0) (x 2), 0xC1A2481A)
  , (zbfInstr true .zzw 4 (x 11) 6 (x 4) (x 8), 0xC1A9689B)
  , (zbfIdxInstr false 1 (x 8) 0 (x 0) (x 2) 0, 0xC1821010)
  , (zbfIdxInstr false 2 (x 10) 4 (x 0) (x 2) 3, 0xC1925416)
  , (zbfIdxInstr false 4 (x 9) 2 (x 4) (x 8) 7, 0xC198BC95)
  , (zbfIdxInstr true 1 (x 8) 0 (x 0) (x 2) 0, 0xC1821018)
  , (zbfIdxInstr true 2 (x 10) 4 (x 0) (x 2) 3, 0xC192541E)
  , (zbfIdxInstr true 4 (x 9) 2 (x 4) (x 8) 7, 0xC198BC9D)
  ]

theorem sme_za_bfmlal_encodings :
    zbfEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (zbfInstr false .zzv 1 (x 11) 14 (x 31) (x 15))) =
      some (zbfInstr false .zzv 1 (x 11) 14 (x 31) (x 15)) ∧
    decode? (encode (zbfInstr false .zzw 4 (x 8) 2 (x 28) (x 28))) =
      some (zbfInstr false .zzw 4 (x 8) 2 (x 28) (x 28)) ∧
    decode? (encode (zbfIdxInstr true 1 (x 11) 14 (x 31) (x 15) 7)) =
      some (zbfIdxInstr true 1 (x 11) 14 (x 31) (x 15) 7) ∧
    decode? (encode (zbfIdxInstr false 2 (x 10) 6 (x 30) (x 14) 5)) =
      some (zbfIdxInstr false 2 (x 10) 6 (x 30) (x 14) 5) ∧
    decode? (encode (zbfIdxInstr true 4 (x 9) 4 (x 28) (x 12) 6)) =
      some (zbfIdxInstr true 4 (x 9) 4 (x 28) (x 12) 6) := by
  decide +kernel

def zbfZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def zbfSveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

def zbfSetRows (sme : SmeState) : List (Nat × ZReg) → SmeState
  | [] => sme
  | (r, v) :: rest => zbfSetRows (smeSetRow sme r v) rest

def zbfSve : SveState :=
  zbfSveFrom 128 (fun r =>
    match r with
    | 0 => zbfZVec 16 [0x3F80, 0x4000, 0x3F00, 0x4080,
                       0xBF80, 0x3FC0, 0x4040, 0x3E80]
    | 2 => zbfZVec 16 [0x4000, 0x4080, 0x4100, 0x3F80,
                       0x3F00, 0xC000, 0x3FC0, 0x4080]
    | _ => ZReg.zero)

def zbfSme : SmeState :=
  zbfSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(4, zbfZVec 32 [0x3F800000, 0x40000000, 0x40400000, 0x40800000]),
     (5, ZReg.zero),
     (6, zbfZVec 32 [0x12345678, 0, 0, 0])]

theorem sme_za_bfmlal_semantics_vec :
    let a := smeZaBfmlalState false .zzv 1 128 5 0 0 2
      zbfSve zbfSme
    let s := smeZaBfmlalState true .zzv 1 128 5 0 0 2
      zbfSve zbfSme
    (smeGetRow a 4).getLane 32 0 = 0x40400000 ∧
    (smeGetRow a 4).getLane 32 1 = 0x40C00000 ∧
    (smeGetRow a 4).getLane 32 2 = 0x40200000 ∧
    (smeGetRow a 4).getLane 32 3 = 0x41080000 ∧
    (smeGetRow a 5).getLane 32 0 = 0x41000000 ∧
    (smeGetRow a 5).getLane 32 1 = 0x40800000 ∧
    (smeGetRow a 5).getLane 32 2 = 0xC0400000 ∧
    (smeGetRow a 5).getLane 32 3 = 0x3F800000 ∧
    (smeGetRow a 6).getLane 32 0 = 0x12345678 ∧
    (smeGetRow s 4).getLane 32 0 = 0xBF800000 ∧
    (smeGetRow s 4).getLane 32 1 = 0xC0000000 ∧
    (smeGetRow s 4).getLane 32 2 = 0x40600000 ∧
    (smeGetRow s 4).getLane 32 3 = 0xBF000000 ∧
    (smeGetRow s 5).getLane 32 0 = 0xC1000000 ∧
    (smeGetRow s 5).getLane 32 1 = 0xC0800000 ∧
    (smeGetRow s 5).getLane 32 2 = 0x40400000 ∧
    (smeGetRow s 5).getLane 32 3 = 0xBF800000 := by
  native_decide

theorem sme_za_bfmlal_semantics_idx :
    let a := smeZaBfmlalIdxState false 1 128 5 0 0 2 7
      zbfSve zbfSme
    let s := smeZaBfmlalIdxState true 1 128 5 0 0 2 7
      zbfSve zbfSme
    (smeGetRow a 4).getLane 32 0 = 0x40A00000 ∧
    (smeGetRow a 4).getLane 32 1 = 0x40800000 ∧
    (smeGetRow a 4).getLane 32 2 = 0xBF800000 ∧
    (smeGetRow a 4).getLane 32 3 = 0x41800000 ∧
    (smeGetRow a 5).getLane 32 0 = 0x41000000 ∧
    (smeGetRow a 5).getLane 32 1 = 0x41800000 ∧
    (smeGetRow a 5).getLane 32 2 = 0x40C00000 ∧
    (smeGetRow a 5).getLane 32 3 = 0x3F800000 ∧
    (smeGetRow s 4).getLane 32 0 = 0xC0400000 ∧
    (smeGetRow s 4).getLane 32 1 = 0 ∧
    (smeGetRow s 4).getLane 32 2 = 0x40E00000 ∧
    (smeGetRow s 4).getLane 32 3 = 0xC1000000 ∧
    (smeGetRow s 5).getLane 32 0 = 0xC1000000 ∧
    (smeGetRow s 5).getLane 32 1 = 0xC1800000 ∧
    (smeGetRow s 5).getLane 32 2 = 0xC0C00000 ∧
    (smeGetRow s 5).getLane 32 3 = 0xBF800000 := by
  native_decide
