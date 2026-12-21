-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE single-vector FP8 conversions: F1CVT/F2CVT/BF1CVT/BF2CVT and
    top F1CVTLT/F2CVTLT/BF1CVTLT/BF2CVTLT widening, FCVTN/BFCVTN
    FP16/BF16 narrowing, and FCVTNB/FCVTNT FP32 narrowing with FPMR
    format/scaling controls and SVE/FPMR access checks. -/

def sfpInstr (kind : SveFp8CvtKind) (zd zn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.sveFp8Cvt kind zd zn)))

def sfpEncodingSamples : List (Instr × UInt32) :=
  [ (sfpInstr .f1cvt (x 4) (x 5), 0x650830A4)
  , (sfpInstr .f2cvt (x 8) (x 6), 0x650834C8)
  , (sfpInstr .bf1cvt (x 10) (x 7), 0x650838EA)
  , (sfpInstr .bf2cvt (x 12) (x 9), 0x65083D2C)
  , (sfpInstr .f1cvtlt (x 14) (x 11), 0x6509316E)
  , (sfpInstr .f2cvtlt (x 16) (x 13), 0x650935B0)
  , (sfpInstr .bf1cvtlt (x 18) (x 15), 0x650939F2)
  , (sfpInstr .bf2cvtlt (x 20) (x 17), 0x65093E34)
  , (sfpInstr .fcvtn (x 4) (x 2), 0x650A3044)
  , (sfpInstr .bfcvtn (x 8) (x 6), 0x650A38C8)
  , (sfpInstr .fcvtnt (x 12) (x 10), 0x650A3D4C)
  , (sfpInstr .fcvtnb (x 16) (x 14), 0x650A35D0)
  ]

theorem sve_fp8_cvt_encodings :
    sfpEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (sfpInstr .f1cvtlt (x 31) (x 18))) =
      some (sfpInstr .f1cvtlt (x 31) (x 18)) ∧
    decode? (encode (sfpInstr .fcvtn (x 30) (x 28))) =
      some (sfpInstr .fcvtn (x 30) (x 28)) ∧
    decode? (encode (sfpInstr .fcvtnb (x 1) (x 20))) =
      some (sfpInstr .fcvtnb (x 1) (x 20)) ∧
    -- narrow two-register source pairs require an aligned Zn
    encode (sfpInstr .fcvtn (x 0) (x 1)) = 0 ∧
    encode (sfpInstr .bfcvtn (x 0) (x 3)) = 0 ∧
    encode (sfpInstr .fcvtnt (x 0) (x 5)) = 0 ∧
    encode (sfpInstr .fcvtnb (x 0) (x 31)) = 0 := by
  decide +kernel

def sfpZ8 (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane 8 i v)
  go 0 vals ZReg.zero

def sfpH (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane 16 i v)
  go 0 vals ZReg.zero

def sfpS (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane 32 i v)
  go 0 vals ZReg.zero

def sfpSve (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

def sfpBytes (z : ZReg) (n : Nat) : List UInt64 :=
  List.ofFn (fun i : Fin n => z.getLane 8 i.val)

def sfpLanes16 (z : ZReg) (n : Nat) : List UInt64 :=
  List.ofFn (fun i : Fin n => z.getLane 16 i.val)

def sfpFp8Bytes : List UInt64 :=
  [0x3C, 0x40, 0x38, 0x3E, 0xBC, 0xC0, 0xB8, 0xBE,
   0x44, 0x48, 0x34, 0x32, 0x01, 0x7C, 0x7E, 0x00]

theorem sve_fp8_widen_even_top_semantics :
    let sve := sfpSve 128 (fun _ => sfpZ8 sfpFp8Bytes)
    let f1 := sveFp8CvtState .f1cvt 128 0 0 0 sve
    let f1t := sveFp8CvtState .f1cvtlt 128 2 0 0 sve
    let bf1 := sveFp8CvtState .bf1cvt 128 4 0 0 sve
    let bf1t := sveFp8CvtState .bf1cvtlt 128 6 0 0 sve
    sfpLanes16 (f1.getZ (x 0)) 8 =
      [0x3C00, 0x3800, 0xBC00, 0xB800,
       0x4400, 0x3400, 0x0100, 0x7E00] ∧
    sfpLanes16 (f1t.getZ (x 2)) 8 =
      [0x4000, 0x3E00, 0xC000, 0xBE00,
       0x4800, 0x3200, 0x7C00, 0x0000] ∧
    sfpLanes16 (bf1.getZ (x 4)) 8 =
      [0x3F80, 0x3F00, 0xBF80, 0xBF00,
       0x4080, 0x3E80, 0x3780, 0x7FC0] ∧
    sfpLanes16 (bf1t.getZ (x 6)) 8 =
      [0x4000, 0x3FC0, 0xC000, 0xBFC0,
       0x4100, 0x3E40, 0x7F80, 0x0000] := by
  native_decide

theorem sve_fp8_f2_bf2_selection_and_scaling :
    let even := sfpSve 128 (fun _ => sfpZ8 (List.replicate 16 0x38))
    let mixed := sfpSve 128 (fun _ =>
      sfpZ8 [0x00, 0x40, 0x00, 0x40, 0x00, 0x40, 0x00, 0x40,
             0x00, 0x40, 0x00, 0x40, 0x00, 0x40, 0x00, 0x40])
    let scaled : UInt64 := (8 : UInt64) ||| ((1 : UInt64) <<< 32)
    -- F2CVT uses F8S2=E4M3 when bit 3 is set; 0x38 is 1.0 in E4M3
    -- and 0.5 in E5M2, and LSCALE2=1 downscales to 0.5.
    let f2e4 := sveFp8CvtState .f2cvt 128 0 0 8 even
    let f2e5 := sveFp8CvtState .f2cvt 128 0 0 0 even
    let f2s := sveFp8CvtState .f2cvt 128 0 0 scaled even
    let bf2e4 := sveFp8CvtState .bf2cvt 128 2 0 8 even
    let bf2e5 := sveFp8CvtState .bf2cvt 128 2 0 0 even
    let bf2s := sveFp8CvtState .bf2cvt 128 2 0 scaled even
    -- F2CVTLT/BF2CVTLT select odd source bytes.
    let f2t := sveFp8CvtState .f2cvtlt 128 4 0 8 mixed
    let f2even := sveFp8CvtState .f2cvt 128 4 0 8 mixed
    let bf2t := sveFp8CvtState .bf2cvtlt 128 6 0 8 mixed
    (f2e4.getZ (x 0)).getLane 16 0 = 0x3C00 ∧
    (f2e4.getZ (x 0)).getLane 16 7 = 0x3C00 ∧
    (f2e5.getZ (x 0)).getLane 16 0 = 0x3800 ∧
    (f2s.getZ (x 0)).getLane 16 0 = 0x3800 ∧
    (bf2e4.getZ (x 2)).getLane 16 0 = 0x3F80 ∧
    (bf2e5.getZ (x 2)).getLane 16 0 = 0x3F00 ∧
    (bf2s.getZ (x 2)).getLane 16 0 = 0x3F00 ∧
    (f2t.getZ (x 4)).getLane 16 0 = 0x4000 ∧
    (f2t.getZ (x 4)).getLane 16 7 = 0x4000 ∧
    (f2even.getZ (x 4)).getLane 16 0 = 0x0000 ∧
    (bf2t.getZ (x 6)).getLane 16 0 = 0x4000 ∧
    (bf2t.getZ (x 6)).getLane 16 7 = 0x4000 := by
  native_decide

theorem sve_fp8_fcvtn_bfcvtn_semantics :
    let sve1 := sfpSve 128 (fun r =>
      match r with
      | 2 => sfpH [0x3C00, 0x4000, 0x3800, 0xBC00,
                    0x0000, 0x7E00, 0x7C00, 0x4200]
      | 3 => sfpH [0x4400, 0x3400, 0xB800, 0x4600,
                    0x4800, 0x3E00, 0xC000, 0x3000]
      | _ => ZReg.zero)
    let r1 := sveFp8CvtState .fcvtn 128 0 2 0 sve1
    let sve2 := sfpSve 128 (fun r =>
      match r with
      | 4 => sfpH [0x3F80, 0x4000, 0x7FC0, 0x7F80,
                    0xBF80, 0x0000, 0x4040, 0x3F00]
      | 5 => sfpH [0x4080, 0x3F00, 0x4000, 0x3F80,
                    0xBF80, 0x7FC0, 0x4040, 0x3F80]
      | _ => ZReg.zero)
    let r2 := sveFp8CvtState .bfcvtn 128 0 4 0 sve2
    sfpBytes (r1.getZ (x 0)) 16 =
      [0x3C, 0x44, 0x40, 0x34, 0x38, 0xB8, 0xBC, 0x46,
       0x00, 0x48, 0x7E, 0x3E, 0x7C, 0xC0, 0x42, 0x30] ∧
    sfpBytes (r2.getZ (x 0)) 16 =
      [0x3C, 0x44, 0x40, 0x38, 0x7E, 0x40, 0x7C, 0x3C,
       0xBC, 0xBC, 0x00, 0x7E, 0x42, 0x42, 0x38, 0x3C] := by
  native_decide

def sfpF32Sve : SveState :=
  sfpSve 128 (fun r =>
    match r with
    | 6 => sfpS [0x3F800000, 0x40000000, 0x40400000, 0x40800000]
    | 7 => sfpS [0x40A00000, 0x3F000000, 0x3E800000, 0x41000000]
    | 8 => sfpZ8 (List.replicate 16 0xAA)
    | _ => ZReg.zero)

theorem sve_fp8_fcvtnt_fcvtnb_semantics :
    let bottom := sveFp8CvtState .fcvtnb 128 0 6 0 sfpF32Sve
    let top := sveFp8CvtState .fcvtnt 128 8 6 0 sfpF32Sve
    let topScaled := sveFp8CvtState .fcvtnt 128 8 6
      ((1 : UInt64) <<< 24) sfpF32Sve
    sfpBytes (bottom.getZ (x 0)) 16 =
      [0x3C, 0x00, 0x45, 0x00, 0x40, 0x00, 0x38, 0x00,
       0x42, 0x00, 0x34, 0x00, 0x44, 0x00, 0x48, 0x00] ∧
    sfpBytes (top.getZ (x 8)) 16 =
      [0xAA, 0x3C, 0xAA, 0x45, 0xAA, 0x40, 0xAA, 0x38,
       0xAA, 0x42, 0xAA, 0x34, 0xAA, 0x44, 0xAA, 0x48] ∧
    sfpBytes (topScaled.getZ (x 8)) 16 =
      [0xAA, 0x40, 0xAA, 0x49, 0xAA, 0x44, 0xAA, 0x3C,
       0xAA, 0x46, 0xAA, 0x38, 0xAA, 0x48, 0xAA, 0x4C] := by
  native_decide

theorem sve_fp8_cvt_vl256_semantics :
    let highBytes : List UInt64 :=
      [0x00, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
       0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x3C]
    let sveW := sfpSve 256 (fun r =>
      if r == 0 then sfpZ8 (List.replicate 16 0x00 ++ highBytes)
      else ZReg.zero)
    let wt := sveFp8CvtState .f1cvtlt 256 2 0 0 sveW
    let sveN := sfpSve 256 (fun r =>
      match r with
      | 4 => sfpH (List.replicate 8 0 ++ [0x4400] ++ List.replicate 7 0)
      | 5 => sfpH (List.replicate 8 0 ++ [0x3C00] ++ List.replicate 7 0)
      | _ => ZReg.zero)
    let nr := sveFp8CvtState .fcvtn 256 6 4 0 sveN
    (wt.getZ (x 2)).getLane 16 8 = 0x4000 ∧
    (wt.getZ (x 2)).getLane 16 15 = 0x3C00 ∧
    (nr.getZ (x 6)).getLane 8 16 = 0x44 ∧
    (nr.getZ (x 6)).getLane 8 17 = 0x3C ∧
    (nr.getZ (x 6)).getLane 8 0 = 0x00 := by
  native_decide

def sfpRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sve_fp8_cvt_exec_semantics :
    let sve1 := sfpSve 128 (fun r =>
      match r with
      | 2 => sfpH [0x3C00, 0x4000, 0x3800, 0xBC00,
                    0x0000, 0x7E00, 0x7C00, 0x4200]
      | 3 => sfpH [0x4400, 0x3400, 0xB800, 0x4600,
                    0x4800, 0x3E00, 0xC000, 0x3000]
      | _ => ZReg.zero)
    let s : State := { pc := 0x2000, sve := sve1 }
    let r := sfpRun s (sfpInstr .fcvtn (x 0) (x 2))
    r.pc = 0x2004 ∧ r.sve.vl = 128 ∧
    (r.sve.getZ (x 0)).getLane 8 0 = 0x3C ∧
    (r.sve.getZ (x 0)).getLane 8 1 = 0x44 ∧
    (r.sve.getZ (x 0)).getLane 8 15 = 0x30 := by
  native_decide

def sfpSystemState (sm : Bool) (cpacr : UInt64) (scr hcrx : UInt64) :
    MachineState :=
  { cpu := { sme := { sm := sm } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100,
             smcrEl1 := smcrEzt0Bit,
             smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             scrEl3 := scr, hcrxEl2 := hcrx,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000,
             vbarEl3 := 0x600000 } }

theorem sve_fp8_cvt_system_access :
    let op := .smeZtOp (.sveFp8Cvt .fcvtn (x 0) (x 2))
    let enabledScr := scrHxenBit ||| scrEnfpmBit
    accessTrapOfMisc? (sfpSystemState false 0x03330000 0 0) op =
      some { kind := .undefinedInstruction, target := .el1 } ∧
    accessTrapOfMisc? (sfpSystemState false 0x03330000
      enabledScr hcrxEnfpmBit) op = none ∧
    accessTrapOfMisc? (sfpSystemState true 0x03330000
      enabledScr hcrxEnfpmBit) op = none ∧
    accessTrapOfMisc? (sfpSystemState false 0
      enabledScr hcrxEnfpmBit) op =
      some { kind := .sveAccess, target := .el1 } ∧
    accessTrapOfMisc? (sfpSystemState true 0
      enabledScr hcrxEnfpmBit) op =
      some { kind := .sme .accessTrap, target := .el1 } ∧
    accessTrapOfMisc? (sfpSystemState false 0 0 0) op =
      some { kind := .undefinedInstruction, target := .el1 } := by
  native_decide
