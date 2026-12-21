-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2/SME2.1 multi-vector floating-point absolute maximum/minimum
    (FAMAX/FAMIN, FEAT_FAMINMAX) over two/four vector groups. -/

def fmxInstr (op : SmeMultiVecOp) (bits nreg : UInt32)
    (dn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.multiVec true op bits nreg dn zm)))

def fmxEncodingSamples : List (Instr × UInt32) :=
  [ (fmxInstr .famax 16 2 (x 4) (x 2), 0xC162B144)
  , (fmxInstr .famin 16 2 (x 4) (x 2), 0xC162B145)
  , (fmxInstr .famax 32 4 (x 8) (x 12), 0xC1ACB948)
  , (fmxInstr .famin 64 4 (x 8) (x 12), 0xC1ECB949)
  ]

theorem sme_famax_famin_encodings :
    fmxEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (fmxInstr .famax 64 2 (x 14) (x 10))) =
      some (fmxInstr .famax 64 2 (x 14) (x 10)) ∧
    decode? (encode (fmxInstr .famin 32 2 (x 6) (x 24))) =
      some (fmxInstr .famin 32 2 (x 6) (x 24)) ∧
    -- size=00 is reserved for FAMAX/FAMIN
    decode? 0xC120B140 = none ∧
    decode? 0xC120B141 = none ∧
    -- four-register reserved low bit
    decode? 0xC120B942 = none ∧
    decode? 0xC120B943 = none ∧
    -- FAMAX/FAMIN are zzw-only; zzv width encoding has bit 21 clear
    decode? 0xC120B040 = none := by
  decide +kernel

theorem sme_famax_famin_lane_semantics :
    -- F16: results are positive magnitudes and compare absolute values.
    smeMultiVecLane .famax 16 0xC200 0x4000 = 0x4200 ∧
    smeMultiVecLane .famin 16 0xC200 0x4000 = 0x4000 ∧
    smeMultiVecLane .famax 16 0xB800 0x3400 = 0x3800 ∧
    smeMultiVecLane .famin 16 0xB800 0x3400 = 0x3400 ∧
    smeMultiVecLane .famax 16 0xFC00 0x3C00 = 0x7C00 ∧
    smeMultiVecLane .famin 16 0xFC00 0x3C00 = 0x3C00 ∧
    smeMultiVecLane .famax 16 0x7E00 0x3C00 = 0x7E00 ∧
    smeMultiVecLane .famin 16 0x8000 0x0000 = 0x0000 ∧
    -- F32
    smeMultiVecLane .famax 32 0xC0400000 0x40000000 = 0x40400000 ∧
    smeMultiVecLane .famin 32 0xC0400000 0x40000000 = 0x40000000 ∧
    smeMultiVecLane .famax 32 0xFF800000 0x3F800000 = 0x7F800000 ∧
    smeMultiVecLane .famin 32 0xBF000000 0x3E800000 = 0x3E800000 ∧
    smeMultiVecLane .famax 32 0x7FC00000 0x3F800000 = 0x7FC00000 ∧
    smeMultiVecLane .famin 32 0x7FC00000 0x3F800000 = 0x7FC00000 ∧
    -- F64
    smeMultiVecLane .famax 64 0xC008000000000000 0x4000000000000000 =
      0x4008000000000000 ∧
    smeMultiVecLane .famin 64 0xC008000000000000 0x4000000000000000 =
      0x4000000000000000 ∧
    smeMultiVecLane .famax 64 0xC014000000000000 0x3FF8000000000000 =
      0x4014000000000000 ∧
    smeMultiVecLane .famin 64 0x7FF8000000000000 0x3FF0000000000000 =
      0x7FF8000000000000 ∧
    -- equal absolute values return a positive magnitude
    smeMultiVecLane .famax 32 0xC0000000 0x40000000 = 0x40000000 := by
  native_decide

def fmxZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def fmxSveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

theorem sme_famax_famin_multi_vector_semantics :
    let s16 := fmxSveFrom 128 (fun r =>
      match r with
      | 2 => fmxZVec 16 [0x4000, 0x3400, 0x3C00, 0x3C00,
                          0x3C00, 0x3C00, 0x3C00, 0x3C00]
      | 3 => fmxZVec 16 [0x3400, 0xB800, 0x3C00, 0x3C00,
                          0x3C00, 0x3C00, 0x3C00, 0x3C00]
      | 4 => fmxZVec 16 [0xC200, 0xB800, 0x7E00, 0xFC00,
                          0x0000, 0x4200, 0x7C00, 0x3C00]
      | 5 => fmxZVec 16 [0x4000, 0x3400, 0x3C00, 0x3C00,
                          0x8000, 0x3C00, 0x3C00, 0x3C00]
      | _ => ZReg.zero)
    let rMax16 := smeMultiVecState true .famax 16 2 128 4 2 s16
    let rMin16 := smeMultiVecState true .famin 16 2 128 4 2 s16
    let s32 := fmxSveFrom 128 (fun r =>
      match r with
      | 8 => fmxZVec 32 [0xC0400000, 0xBF000000]
      | 9 => fmxZVec 32 [0xFF800000, 0xC0000000]
      | 10 => fmxZVec 32 [0x7FC00000, 0x00000000]
      | 11 => fmxZVec 32 [0x3F800000, 0x40800000]
      | 12 => fmxZVec 32 [0x40000000, 0x3E800000]
      | 13 => fmxZVec 32 [0x3F800000, 0x40000000]
      | 14 => fmxZVec 32 [0x3F800000, 0x3F800000]
      | 15 => fmxZVec 32 [0x40000000, 0x40400000]
      | _ => ZReg.zero)
    let rMax32 := smeMultiVecState true .famax 32 4 128 8 12 s32
    let rMin32 := smeMultiVecState true .famin 32 4 128 8 12 s32
    (rMax16.getZ (x 4)).getLane 16 0 = 0x4200 ∧
    (rMax16.getZ (x 4)).getLane 16 1 = 0x3800 ∧
    (rMax16.getZ (x 4)).getLane 16 2 = 0x7E00 ∧
    (rMax16.getZ (x 4)).getLane 16 3 = 0x7C00 ∧
    (rMax16.getZ (x 4)).getLane 16 4 = 0x3C00 ∧
    (rMax16.getZ (x 4)).getLane 16 5 = 0x4200 ∧
    (rMax16.getZ (x 4)).getLane 16 6 = 0x7C00 ∧
    (rMax16.getZ (x 5)).getLane 16 0 = 0x4000 ∧
    (rMax16.getZ (x 5)).getLane 16 1 = 0x3800 ∧
    (rMin16.getZ (x 4)).getLane 16 0 = 0x4000 ∧
    (rMin16.getZ (x 4)).getLane 16 1 = 0x3400 ∧
    (rMin16.getZ (x 4)).getLane 16 3 = 0x3C00 ∧
    (rMin16.getZ (x 4)).getLane 16 4 = 0x0000 ∧
    (rMin16.getZ (x 5)).getLane 16 0 = 0x3400 ∧
    (rMax32.getZ (x 8)).getLane 32 0 = 0x40400000 ∧
    (rMax32.getZ (x 8)).getLane 32 1 = 0x3F000000 ∧
    (rMax32.getZ (x 9)).getLane 32 0 = 0x7F800000 ∧
    (rMax32.getZ (x 9)).getLane 32 1 = 0x40000000 ∧
    (rMax32.getZ (x 10)).getLane 32 0 = 0x7FC00000 ∧
    (rMax32.getZ (x 11)).getLane 32 0 = 0x40000000 ∧
    (rMax32.getZ (x 11)).getLane 32 1 = 0x40800000 ∧
    (rMin32.getZ (x 8)).getLane 32 0 = 0x40000000 ∧
    (rMin32.getZ (x 8)).getLane 32 1 = 0x3E800000 ∧
    (rMin32.getZ (x 9)).getLane 32 0 = 0x3F800000 ∧
    (rMin32.getZ (x 11)).getLane 32 0 = 0x3F800000 ∧
    (rMin32.getZ (x 11)).getLane 32 1 = 0x40400000 := by
  native_decide
