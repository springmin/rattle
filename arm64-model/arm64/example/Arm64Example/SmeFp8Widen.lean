-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2.1 multi-vector FP8 widening conversions: F1CVT/F2CVT/BF1CVT/BF2CVT
    and deinterleaved F1CVTL/F2CVTL/BF1CVTL/BF2CVTL with FPMR F8S1/F8S2,
    LSCALE/LSCALE2 scaling, FP16/BFloat16 rounding and access checks. -/

def fpwInstr (kind : SmeFp8WidenKind) (zd zn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.fp8Widen kind zd zn)))

def fpwEncodingSamples : List (Instr × UInt32) :=
  [ (fpwInstr .f1cvt (x 4) (x 5), 0xC126E0A4)
  , (fpwInstr .f2cvt (x 8) (x 6), 0xC1A6E0C8)
  , (fpwInstr .f1cvtl (x 4) (x 5), 0xC126E0A5)
  , (fpwInstr .f2cvtl (x 8) (x 6), 0xC1A6E0C9)
  , (fpwInstr .bf1cvt (x 10) (x 7), 0xC166E0EA)
  , (fpwInstr .bf2cvt (x 10) (x 7), 0xC1E6E0EA)
  , (fpwInstr .bf1cvtl (x 10) (x 7), 0xC166E0EB)
  , (fpwInstr .bf2cvtl (x 10) (x 7), 0xC1E6E0EB)
  ]

theorem sme_fp8_widen_encodings :
    fpwEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (fpwInstr .f1cvt (x 2) (x 31))) =
      some (fpwInstr .f1cvt (x 2) (x 31)) ∧
    decode? (encode (fpwInstr .bf2cvtl (x 30) (x 17))) =
      some (fpwInstr .bf2cvtl (x 30) (x 17)) ∧
    -- odd destination register is rejected by the encoder
    encode (fpwInstr .f1cvt (x 3) (x 0)) = 0 ∧
    encode (fpwInstr .f2cvtl (x 7) (x 0)) = 0 := by
  decide +kernel

theorem sme_fp8_widen_fp16_semantics :
    -- default F8S1 = E5M2, LSCALE=0
    fp8ConvertFPBits false 0x3C 0 = 0x3C00 ∧
    fp8ConvertFPBits false 0x40 0 = 0x4000 ∧
    fp8ConvertFPBits false 0x38 0 = 0x3800 ∧
    fp8ConvertFPBits false 0xBC 0 = 0xBC00 ∧
    fp8ConvertFPBits false 0x01 0 = 0x0100 ∧
    fp8ConvertFPBits false 0x7C 0 = 0x7C00 ∧
    fp8ConvertFPBits false 0xFC 0 = 0xFC00 ∧
    fp8ConvertFPBits false 0x7E 0 = 0x7E00 ∧
    fp8ConvertFPBits false 0x00 0 = 0x0000 ∧
    fp8ConvertFPBits false 0x80 0 = 0x8000 ∧
    -- F8S1 = E4M3 (bit0)
    fp8ConvertFPBits false 0x38 1 = 0x3C00 ∧
    fp8ConvertFPBits false 0x7E 1 = 0x5F00 ∧
    fp8ConvertFPBits false 0x7F 1 = 0x7E00 ∧
    -- F8S2 selects E4M3 when bits[5:3] == 1
    fp8ConvertFPBits false 0x38 1 = 0x3C00 ∧
    fp8ConvertFPBits true 0x38 1 = 0x3800 ∧
    fp8ConvertFPBits true 0x38 8 = 0x3C00 ∧
    -- LSCALE and LSCALE2 downscaling
    fp8ConvertFPBits false 0x40 (((2 : UInt64)) <<< 16) = 0x3800 ∧
    fp8ConvertFPBits true 0x40 (((1 : UInt64)) <<< 32) = 0x3C00 ∧
    -- LSCALE for FP16 uses only the low 4 bits
    fp8ConvertFPBits false 0x40 (((16 : UInt64)) <<< 16) = 0x4000 ∧
    -- subnormal output, rounding to even, and underflow to signed zero
    fp8ConvertFPBits false 0x01 (((6 : UInt64)) <<< 16) = 0x0004 ∧
    fp8ConvertFPBits false 0x01 (((8 : UInt64)) <<< 16) = 0x0001 ∧
    fp8ConvertFPBits false 0x01 (((9 : UInt64)) <<< 16) = 0x0000 ∧
    fp8ConvertFPBits false 0x03 (((9 : UInt64)) <<< 16) = 0x0002 ∧
    fp8ConvertFPBits false 0x81 (((15 : UInt64)) <<< 16) = 0x8000 ∧
    fp8ConvertFPBits false 0x01 (((15 : UInt64)) <<< 16) = 0x0000 ∧
    -- E4M3 subnormal downscaled to FP16 subnormal
    fp8ConvertFPBits false 0x01 (((15 : UInt64)) <<< 16 ||| 1) = 0x0001 ∧
    fp8ConvertFPBits false 0x02 (((15 : UInt64)) <<< 16 ||| 1) = 0x0002 := by
  decide +kernel

theorem sme_fp8_widen_bf16_semantics :
    fp8ConvertBFBits false 0x3C 0 = 0x3F80 ∧
    fp8ConvertBFBits false 0x40 0 = 0x4000 ∧
    fp8ConvertBFBits false 0x38 0 = 0x3F00 ∧
    fp8ConvertBFBits false 0xBC 0 = 0xBF80 ∧
    fp8ConvertBFBits false 0x01 0 = 0x3780 ∧
    fp8ConvertBFBits false 0x7C 0 = 0x7F80 ∧
    fp8ConvertBFBits false 0xFC 0 = 0xFF80 ∧
    fp8ConvertBFBits false 0x7E 0 = 0x7FC0 ∧
    fp8ConvertBFBits false 0x00 0 = 0x0000 ∧
    fp8ConvertBFBits false 0x80 0 = 0x8000 ∧
    -- F8S1/F8S2 E4M3 selection
    fp8ConvertBFBits false 0x38 1 = 0x3F80 ∧
    fp8ConvertBFBits true 0x38 1 = 0x3F00 ∧
    fp8ConvertBFBits true 0x38 8 = 0x3F80 ∧
    -- LSCALE/LSCALE2 use 6 bits for BFloat16
    fp8ConvertBFBits false 0x40 (((16 : UInt64)) <<< 16) = 0x3800 ∧
    fp8ConvertBFBits true 0x40 (((16 : UInt64)) <<< 32) = 0x3800 ∧
    fp8ConvertBFBits false 0x40 (((16 : UInt64)) <<< 16) ≠ 0x4000 ∧
    -- 6-bit LSCALE/LSCALE2 fields include bit 5 and allow max scaling 63
    fp8ConvertBFBits false 0x40 (((32 : UInt64)) <<< 16) = 0x3000 ∧
    fp8ConvertBFBits false 0x01 (((63 : UInt64)) <<< 16) = 0x1800 ∧
    fp8ConvertBFBits true 0x01 (((63 : UInt64)) <<< 32) = 0x1800 := by
  decide +kernel

def fpwZVec8 (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane 8 i v)
  go 0 vals ZReg.zero

def fpwSveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

def fpwBytes : List UInt64 :=
  [0x3C, 0x40, 0x38, 0x3E, 0xBC, 0xC0, 0xB8, 0xBE,
   0x44, 0x48, 0x34, 0x32, 0x01, 0x7C, 0x7E, 0x00]

theorem sme_fp8_widen_multi_vector_layouts :
    let sve := fpwSveFrom 128 (fun r =>
      if r == 2 then fpwZVec8 fpwBytes else ZReg.zero)
    let nonLong := smeFp8WidenState .f1cvt 128 4 2 0 sve
    let long := smeFp8WidenState .f1cvtl 128 6 2 0 sve
    let bf := smeFp8WidenState .bf1cvt 128 8 2 0 sve
    -- non-long: contiguous low/high half split
    (nonLong.getZ (x 4)).getLane 16 0 = 0x3C00 ∧
    (nonLong.getZ (x 4)).getLane 16 1 = 0x4000 ∧
    (nonLong.getZ (x 4)).getLane 16 7 = 0xBE00 ∧
    (nonLong.getZ (x 5)).getLane 16 0 = 0x4400 ∧
    (nonLong.getZ (x 5)).getLane 16 1 = 0x4800 ∧
    (nonLong.getZ (x 5)).getLane 16 3 = 0x3200 ∧
    (nonLong.getZ (x 5)).getLane 16 4 = 0x0100 ∧
    (nonLong.getZ (x 5)).getLane 16 5 = 0x7C00 ∧
    (nonLong.getZ (x 5)).getLane 16 6 = 0x7E00 ∧
    (nonLong.getZ (x 5)).getLane 16 7 = 0x0000 ∧
    -- long: two-way deinterleaved even/odd bytes
    (long.getZ (x 6)).getLane 16 0 = 0x3C00 ∧
    (long.getZ (x 6)).getLane 16 1 = 0x3800 ∧
    (long.getZ (x 6)).getLane 16 7 = 0x7E00 ∧
    (long.getZ (x 7)).getLane 16 0 = 0x4000 ∧
    (long.getZ (x 7)).getLane 16 1 = 0x3E00 ∧
    (long.getZ (x 7)).getLane 16 7 = 0x0000 ∧
    -- BF16 widening result
    (bf.getZ (x 8)).getLane 16 0 = 0x3F80 ∧
    (bf.getZ (x 8)).getLane 16 1 = 0x4000 ∧
    (bf.getZ (x 8)).getLane 16 2 = 0x3F00 ∧
    (bf.getZ (x 8)).getLane 16 4 = 0xBF80 ∧
    (bf.getZ (x 9)).getLane 16 0 = 0x4080 ∧
    (bf.getZ (x 9)).getLane 16 4 = 0x3780 ∧
    (bf.getZ (x 9)).getLane 16 6 = 0x7FC0 := by
  native_decide

theorem sme_fp8_widen_f2_and_bf2_selection :
    let sve := fpwSveFrom 128 (fun r =>
      if r == 3 then fpwZVec8
        [0x38, 0x38, 0x38, 0x38, 0x38, 0x38, 0x38, 0x38,
         0x38, 0x38, 0x38, 0x38, 0x38, 0x38, 0x38, 0x38]
      else ZReg.zero)
    -- F8S2=E4M3 via bit3, LSCALE2=1 downscales 1.0 to 0.5
    let r2 := smeFp8WidenState .f2cvt 128 10 3 (((8 : UInt64)) ||| ((1 : UInt64) <<< 32)) sve
    let rbf2 := smeFp8WidenState .bf2cvt 128 12 3 (((8 : UInt64)) ||| ((1 : UInt64) <<< 32)) sve
    (r2.getZ (x 10)).getLane 16 0 = 0x3800 ∧
    (r2.getZ (x 11)).getLane 16 0 = 0x3800 ∧
    (rbf2.getZ (x 12)).getLane 16 0 = 0x3F00 ∧
    (rbf2.getZ (x 13)).getLane 16 0 = 0x3F00 := by
  native_decide

def fpwSystemState (sm : Bool) (scr hcrx : UInt64) : MachineState :=
  { cpu := { sme := { sm := sm } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := 0x03330000, cptrEl3 := 0x1100,
             smcrEl1 := smcrEzt0Bit ||| 1,
             smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             scrEl3 := scr, hcrxEl2 := hcrx,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem sme_fp8_widen_system_access :
    let op := .smeZtOp (.fp8Widen .f1cvt (x 0) (x 0))
    let enabledScr := scrHxenBit ||| scrEnfpmBit
    let noFpmr := fpwSystemState true 0 0
    let notSm := fpwSystemState false enabledScr hcrxEnfpmBit
    let allow := fpwSystemState true enabledScr hcrxEnfpmBit
    accessTrapOfMisc? noFpmr op =
      some { kind := .undefinedInstruction, target := .el1 } ∧
    accessTrapOfMisc? notSm op =
      some { kind := .sme .notStreaming, target := .el1 } ∧
    accessTrapOfMisc? allow op = none := by
  native_decide
