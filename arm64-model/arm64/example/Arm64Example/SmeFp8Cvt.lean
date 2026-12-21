-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE/SME2 multi-vector FP8 narrowing conversions FCVT/BFCVT (2 sources)
    and FCVT/FCVTN (4 sources), with FPMR.F8D/NSCALE/OSC controls. -/

def fpcInstr (kind : SmeFp8CvtKind) (zd zn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.fp8Cvt kind zd zn)))

def fpcEncodingSamples : List (Instr × UInt32) :=
  [ (fpcInstr .fcvt16 (x 0) (x 0), 0xC124E000)
  , (fpcInstr .fcvt16 (x 17) (x 6), 0xC124E0D1)
  , (fpcInstr .bfcvt16 (x 31) (x 28), 0xC164E39F)
  , (fpcInstr .fcvt32 (x 5) (x 12), 0xC134E185)
  , (fpcInstr .fcvtn32 (x 31) (x 20), 0xC134E2BF)
  ]

theorem sme_fp8_cvt_encodings :
    fpcEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (fpcInstr .bfcvt16 (x 9) (x 14))) =
      some (fpcInstr .bfcvt16 (x 9) (x 14)) ∧
    decode? (encode (fpcInstr .fcvt32 (x 3) (x 24))) =
      some (fpcInstr .fcvt32 (x 3) (x 24)) := by
  decide +kernel

def fpcZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def fpcSveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

def fpcBytes (z : ZReg) (n : Nat) : List UInt64 :=
  List.ofFn (fun i : Fin n => z.getLane 8 i.val)

theorem sme_fp8_fcvt16_semantics :
    let sve : SveState :=
      fpcSveFrom 128 (fun r =>
        match r with
        | 0 => fpcZVec 16 [0x3C00, 0x4000, 0x3800, 0xBC00,
                            0x0000, 0x7E00, 0x7C00, 0x4200]
        | 1 => fpcZVec 16 [0x4400, 0x3400, 0xB800, 0x4600,
                            0x4800, 0x3E00, 0xC000, 0x3000]
        | 2 => fpcZVec 16 [0x6000, 0x7BFF, 0xE000, 0, 0, 0, 0, 0]
        | _ => ZReg.zero)
    let e5 := smeFp8CvtState .fcvt16 128 1 0 0 sve
    let e4 := smeFp8CvtState .fcvt16 128 1 0 0x40 sve
    let sat := smeFp8CvtState .fcvt16 128 3 2 0x8040 sve
    let ovf := smeFp8CvtState .fcvt16 128 3 2 0x40 sve
    let scP := smeFp8CvtState .fcvt16 128 1 0 ((1 : UInt64) <<< 24) sve
    let scN := smeFp8CvtState .fcvt16 128 1 0 ((31 : UInt64) <<< 24) sve
    fpcBytes (e5.getZ (x 1)) 16 =
      [0x3C, 0x40, 0x38, 0xBC, 0x00, 0x7E, 0x7C, 0x42,
       0x44, 0x34, 0xB8, 0x46, 0x48, 0x3E, 0xC0, 0x30] ∧
    (e4.getZ (x 1)).getLane 8 0 = 0x38 ∧
    (e4.getZ (x 1)).getLane 8 1 = 0x40 ∧
    (e4.getZ (x 1)).getLane 8 3 = 0xB8 ∧
    (e4.getZ (x 1)).getLane 8 5 = 0x7F ∧
    (e4.getZ (x 1)).getLane 8 6 = 0x7F ∧
    (e4.getZ (x 1)).getLane 8 7 = 0x44 ∧
    (sat.getZ (x 3)).getLane 8 0 = 0x7E ∧
    (sat.getZ (x 3)).getLane 8 1 = 0x7E ∧
    (sat.getZ (x 3)).getLane 8 2 = 0xFE ∧
    (ovf.getZ (x 3)).getLane 8 0 = 0x7F ∧
    (ovf.getZ (x 3)).getLane 8 2 = 0xFF ∧
    (scP.getZ (x 1)).getLane 8 0 = 0x40 ∧
    (scN.getZ (x 1)).getLane 8 0 = 0x38 := by
  native_decide

theorem sme_fp8_bfcvt16_semantics :
    let sve : SveState :=
      fpcSveFrom 128 (fun r =>
        match r with
        | 0 => fpcZVec 16 [0x3F80, 0x4000, 0x7FC0, 0x7F80,
                            0xBF80, 0x0000, 0x4040, 0x3F00]
        | 1 => fpcZVec 16 [0x4080, 0x3F00, 0, 0, 0, 0, 0, 0]
        | _ => ZReg.zero)
    let r0 := smeFp8CvtState .bfcvt16 128 1 0 0 sve
    let rP := smeFp8CvtState .bfcvt16 128 1 0 ((1 : UInt64) <<< 24) sve
    let rN := smeFp8CvtState .bfcvt16 128 1 0 ((0xFF : UInt64) <<< 24) sve
    fpcBytes (r0.getZ (x 1)) 9 =
      [0x3C, 0x40, 0x7E, 0x7C, 0xBC, 0x00, 0x42, 0x38, 0x44] ∧
    (rP.getZ (x 1)).getLane 8 0 = 0x40 ∧
    (rN.getZ (x 1)).getLane 8 0 = 0x38 := by
  native_decide

theorem sme_fp8_fcvt32_and_fcvtn32_semantics :
    let sve : SveState :=
      fpcSveFrom 128 (fun r =>
        match r with
        | 0 => fpcZVec 32 [0x3F800000, 0x40000000, 0x40400000, 0x40800000]
        | 1 => fpcZVec 32 [0x40A00000, 0x3F000000, 0x3E800000, 0x41000000]
        | 2 => fpcZVec 32 [0x00000000, 0x7FC00000, 0xBF800000, 0x3FC00000]
        | 3 => fpcZVec 32 [0x41800000, 0xBE800000, 0x40C00000, 0x3E000000]
        | _ => ZReg.zero)
    let cont := smeFp8CvtState .fcvt32 128 5 0 0 sve
    let intr := smeFp8CvtState .fcvtn32 128 6 0 0 sve
    let scN := smeFp8CvtState .fcvt32 128 5 0 ((0xFF : UInt64) <<< 24) sve
    let scP := smeFp8CvtState .fcvt32 128 5 0 ((1 : UInt64) <<< 24) sve
    fpcBytes (cont.getZ (x 5)) 16 =
      [0x3C, 0x40, 0x42, 0x44,
       0x45, 0x38, 0x34, 0x48,
       0x00, 0x7E, 0xBC, 0x3E,
       0x4C, 0xB4, 0x46, 0x30] ∧
    fpcBytes (intr.getZ (x 6)) 16 =
      [0x3C, 0x45, 0x00, 0x4C,
       0x40, 0x38, 0x7E, 0xB4,
       0x42, 0x34, 0xBC, 0x46,
       0x44, 0x48, 0x3E, 0x30] ∧
    (scN.getZ (x 5)).getLane 8 0 = 0x38 ∧
    (scP.getZ (x 5)).getLane 8 0 = 0x40 := by
  native_decide

def fpcRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_fp8_cvt_exec_semantics :
    let sve : SveState :=
      fpcSveFrom 128 (fun r =>
        match r with
        | 0 => fpcZVec 16 [0x3C00, 0x4000, 0x3800, 0xBC00,
                            0x0000, 0x7E00, 0x7C00, 0x4200]
        | 1 => fpcZVec 16 [0x4400, 0x3400, 0xB800, 0x4600,
                            0x4800, 0x3E00, 0xC000, 0x3000]
        | _ => ZReg.zero)
    let s : State := { pc := 0x2000, sve := sve }
    let r := fpcRun s (fpcInstr .fcvt16 (x 1) (x 0))
    r.pc = 0x2004 ∧ r.sve.vl = 128 ∧
    (r.sve.getZ (x 1)).getLane 8 0 = 0x3C ∧
    (r.sve.getZ (x 1)).getLane 8 8 = 0x44 := by
  native_decide

def fpcSystemState (sm : Bool) (scr hcrx : UInt64) : MachineState :=
  { cpu := { sme := { sm := sm } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := 0x03330000, cptrEl3 := 0x1100,
             smcrEl1 := smcrEzt0Bit ||| 1,
             smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             scrEl3 := scr, hcrxEl2 := hcrx,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem sme_fp8_cvt_system_access :
    let op := .smeZtOp (.fp8Cvt .fcvt16 (x 0) (x 0))
    let enabledScr := scrHxenBit ||| scrEnfpmBit
    let noFpmr := fpcSystemState true 0 0
    let notSm := fpcSystemState false enabledScr hcrxEnfpmBit
    let allow := fpcSystemState true enabledScr hcrxEnfpmBit
    accessTrapOfMisc? noFpmr op =
      some { kind := .undefinedInstruction, target := .el1 } ∧
    accessTrapOfMisc? notSm op =
      some { kind := .sme .notStreaming, target := .el1 } ∧
    accessTrapOfMisc? allow op = none := by
  native_decide
