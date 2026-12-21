-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 multi-vector floating-point conversions: FCVT/FCVTL half-to-single
    widening (contiguous/deinterleaved) and FCVTN/BFCVT/BFCVTN
    single-to-half/BFloat16 narrowing (interleaved/contiguous). -/

def fmcWidenInstr (kind : SmeFpCvtWidenKind) (zd zn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.fpCvtWiden kind zd zn)))

def fmcNarrowInstr (kind : SmeFpCvtNarrowKind) (zd zn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.fpCvtNarrow kind zd zn)))

def fmcEncodingSamples : List (Instr × UInt32) :=
  [ (fmcWidenInstr .fcvt (x 0) (x 0), 0xC1A0E000)
  , (fmcWidenInstr .fcvt (x 4) (x 5), 0xC1A0E0A4)
  , (fmcWidenInstr .fcvtl (x 6) (x 17), 0xC1A0E227)
  , (fmcNarrowInstr .fcvtn (x 4) (x 2), 0xC120E064)
  , (fmcNarrowInstr .fcvtn (x 31) (x 30), 0xC120E3FF)
  , (fmcNarrowInstr .bfcvt (x 5) (x 6), 0xC160E0C5)
  , (fmcNarrowInstr .bfcvt (x 31) (x 0), 0xC160E01F)
  , (fmcNarrowInstr .bfcvtn (x 6) (x 10), 0xC160E166)
  , (fmcNarrowInstr .bfcvtn (x 31) (x 30), 0xC160E3FF)
  ]

theorem sme_fp_cvt_encodings :
    fmcEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (fmcWidenInstr .fcvtl (x 30) (x 31))) =
      some (fmcWidenInstr .fcvtl (x 30) (x 31)) ∧
    decode? (encode (fmcNarrowInstr .bfcvtn (x 17) (x 24))) =
      some (fmcNarrowInstr .bfcvtn (x 17) (x 24)) ∧
    -- odd destination group is rejected for widening
    encode (fmcWidenInstr .fcvt (x 3) (x 0)) = 0 ∧
    encode (fmcWidenInstr .fcvtl (x 7) (x 2)) = 0 ∧
    -- odd source group is rejected for narrowing
    encode (fmcNarrowInstr .fcvtn (x 0) (x 1)) = 0 ∧
    encode (fmcNarrowInstr .bfcvt (x 1) (x 3)) = 0 ∧
    encode (fmcNarrowInstr .bfcvtn (x 2) (x 31)) = 0 := by
  decide +kernel

theorem sme_fp_cvt_scalar_helpers :
    fp16ToFloat32Bits 0x3C00 = 0x3F800000 ∧
    fp16ToFloat32Bits 0xC000 = 0xC0000000 ∧
    fp16ToFloat32Bits 0x0001 = 0x33800000 ∧
    fp16ToFloat32Bits 0x8000 = 0x80000000 ∧
    fp16ToFloat32Bits 0x7C00 = 0x7F800000 ∧
    fp16ToFloat32Bits 0x7E00 = 0x7FC00000 ∧
    f32ToFp16Bits 0x3F800000 = 0x3C00 ∧
    f32ToFp16Bits 0xC0000000 = 0xC000 ∧
    f32ToFp16Bits 0x33800000 = 0x0001 ∧
    f32ToFp16Bits 0x33000000 = 0x0000 ∧
    f32ToFp16Bits 0x33400000 = 0x0001 ∧
    f32ToFp16Bits 0x7F800000 = 0x7C00 ∧
    f32ToFp16Bits 0xFF800000 = 0xFC00 ∧
    f32ToFp16Bits 0x7FC00000 = 0x7E00 ∧
    f32ToBf16Bits 0x3F800000 = 0x3F80 ∧
    f32ToBf16Bits 0x3F808000 = 0x3F80 ∧
    f32ToBf16Bits 0x3F818000 = 0x3F82 ∧
    f32ToBf16Bits 0xC0200000 = 0xC020 ∧
    f32ToBf16Bits 0x7F7F8000 = 0x7F80 ∧
    f32ToBf16Bits 0x7FC00000 = 0x7FC0 ∧
    f32ToBf16Bits 0x7F800001 = 0x7FC0 ∧
    f32ToBf16Bits 0x80000000 = 0x8000 := by
  decide +kernel

def fmcZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def fmcSveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

def fmcHalfSrc : ZReg :=
  fmcZVec 16 [0x3C00, 0x4000, 0xC000, 0x3800,
              0x0000, 0x8000, 0x7C00, 0x7E00]

def fmcSingleSrc0 : ZReg :=
  fmcZVec 32 [0x3F800000, 0x40000000, 0xC0000000, 0x3F000000]

def fmcSingleSrc1 : ZReg :=
  fmcZVec 32 [0x00000000, 0x80000000, 0x7F800000, 0x7FC00000]

theorem sme_fp_cvt_widen_semantics :
    let sve := fmcSveFrom 128 (fun r =>
      if r == 2 then fmcHalfSrc else ZReg.zero)
    let cont := smeFpCvtWidenState .fcvt 128 4 2 sve
    let dint := smeFpCvtWidenState .fcvtl 128 6 2 sve
    -- FCVT contiguous split: low four then high four half lanes
    (cont.getZ (x 4)).getLane 32 0 = 0x3F800000 ∧
    (cont.getZ (x 4)).getLane 32 1 = 0x40000000 ∧
    (cont.getZ (x 4)).getLane 32 2 = 0xC0000000 ∧
    (cont.getZ (x 4)).getLane 32 3 = 0x3F000000 ∧
    (cont.getZ (x 5)).getLane 32 0 = 0x00000000 ∧
    (cont.getZ (x 5)).getLane 32 1 = 0x80000000 ∧
    (cont.getZ (x 5)).getLane 32 2 = 0x7F800000 ∧
    (cont.getZ (x 5)).getLane 32 3 = 0x7FC00000 ∧
    -- FCVTL deinterleaved: even lanes to Z(6), odd lanes to Z(7)
    (dint.getZ (x 6)).getLane 32 0 = 0x3F800000 ∧
    (dint.getZ (x 6)).getLane 32 1 = 0xC0000000 ∧
    (dint.getZ (x 6)).getLane 32 2 = 0x00000000 ∧
    (dint.getZ (x 6)).getLane 32 3 = 0x7F800000 ∧
    (dint.getZ (x 7)).getLane 32 0 = 0x40000000 ∧
    (dint.getZ (x 7)).getLane 32 1 = 0x3F000000 ∧
    (dint.getZ (x 7)).getLane 32 2 = 0x80000000 ∧
    (dint.getZ (x 7)).getLane 32 3 = 0x7FC00000 := by
  native_decide

theorem sme_fp_cvt_narrow_semantics :
    let sve := fmcSveFrom 128 (fun r =>
      match r with
      | 2 => fmcSingleSrc0
      | 3 => fmcSingleSrc1
      | _ => ZReg.zero)
    let fn := smeFpCvtNarrowState .fcvtn 128 4 2 sve
    let bf := smeFpCvtNarrowState .bfcvt 128 5 2 sve
    let bfn := smeFpCvtNarrowState .bfcvtn 128 6 2 sve
    -- FCVTN interleaves source vectors lane by lane into half lanes
    (fn.getZ (x 4)).getLane 16 0 = 0x3C00 ∧
    (fn.getZ (x 4)).getLane 16 1 = 0x0000 ∧
    (fn.getZ (x 4)).getLane 16 2 = 0x4000 ∧
    (fn.getZ (x 4)).getLane 16 3 = 0x8000 ∧
    (fn.getZ (x 4)).getLane 16 4 = 0xC000 ∧
    (fn.getZ (x 4)).getLane 16 5 = 0x7C00 ∧
    (fn.getZ (x 4)).getLane 16 6 = 0x3800 ∧
    (fn.getZ (x 4)).getLane 16 7 = 0x7E00 ∧
    -- BFCVT places the first source in the low half, second in the high half
    (bf.getZ (x 5)).getLane 16 0 = 0x3F80 ∧
    (bf.getZ (x 5)).getLane 16 1 = 0x4000 ∧
    (bf.getZ (x 5)).getLane 16 2 = 0xC000 ∧
    (bf.getZ (x 5)).getLane 16 3 = 0x3F00 ∧
    (bf.getZ (x 5)).getLane 16 4 = 0x0000 ∧
    (bf.getZ (x 5)).getLane 16 5 = 0x8000 ∧
    (bf.getZ (x 5)).getLane 16 6 = 0x7F80 ∧
    (bf.getZ (x 5)).getLane 16 7 = 0x7FC0 ∧
    -- BFCVTN interleaves BFloat16 results lane by lane
    (bfn.getZ (x 6)).getLane 16 0 = 0x3F80 ∧
    (bfn.getZ (x 6)).getLane 16 1 = 0x0000 ∧
    (bfn.getZ (x 6)).getLane 16 2 = 0x4000 ∧
    (bfn.getZ (x 6)).getLane 16 3 = 0x8000 ∧
    (bfn.getZ (x 6)).getLane 16 4 = 0xC000 ∧
    (bfn.getZ (x 6)).getLane 16 5 = 0x7F80 ∧
    (bfn.getZ (x 6)).getLane 16 6 = 0x3F00 ∧
    (bfn.getZ (x 6)).getLane 16 7 = 0x7FC0 := by
  native_decide

def fmcRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_fp_cvt_exec_semantics :
    let sve := fmcSveFrom 128 (fun r =>
      match r with
      | 2 => fmcSingleSrc0
      | 3 => fmcSingleSrc1
      | _ => ZReg.zero)
    let s0 : State := { pc := 0x2000, sve := sve }
    let rn := fmcRun s0 (fmcNarrowInstr .fcvtn (x 4) (x 2))
    let rwSource := fmcSveFrom 128 (fun r =>
      if r == 2 then fmcHalfSrc else ZReg.zero)
    let rw := fmcRun { pc := 0x3000, sve := rwSource }
      (fmcWidenInstr .fcvtl (x 6) (x 2))
    rn.pc = 0x2004 ∧ rn.sve.vl = 128 ∧
    (rn.sve.getZ (x 4)).getLane 16 0 = 0x3C00 ∧
    (rn.sve.getZ (x 4)).getLane 16 7 = 0x7E00 ∧
    rw.pc = 0x3004 ∧
    (rw.sve.getZ (x 6)).getLane 32 1 = 0xC0000000 ∧
    (rw.sve.getZ (x 7)).getLane 32 3 = 0x7FC00000 := by
  native_decide

def fmcSystemState (sm : Bool) (cpacr : UInt64) : MachineState :=
  { cpu := { sme := { sm := sm } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100,
             smcrEl1 := 1, smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem sme_fp_cvt_system_access :
    let opW := .smeZtOp (.fpCvtWiden .fcvtl (x 0) (x 0))
    let opN := .smeZtOp (.fpCvtNarrow .bfcvtn (x 0) (x 0))
    accessTrapOfMisc? (fmcSystemState true 0) opW =
      some { kind := .sme .accessTrap, target := .el1 } ∧
    accessTrapOfMisc? (fmcSystemState false 0x03330000) opW =
      some { kind := .sme .notStreaming, target := .el1 } ∧
    accessTrapOfMisc? (fmcSystemState true 0x03330000) opW = none ∧
    accessTrapOfMisc? (fmcSystemState true 0) opN =
      some { kind := .sme .accessTrap, target := .el1 } ∧
    accessTrapOfMisc? (fmcSystemState false 0x03330000) opN =
      some { kind := .sme .notStreaming, target := .el1 } ∧
    accessTrapOfMisc? (fmcSystemState true 0x03330000) opN = none := by
  native_decide
