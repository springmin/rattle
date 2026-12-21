-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 FP8 vertical dot products FVDOT (FP8->FP16), FVDOTB and FVDOTT
    (FP8->FP32) over ZA vectors with indexed source pairs. -/

def fvInstr (kind : SmeFvdotKind) (wv : Reg) (offset : UInt32)
    (zn zm : Reg) (index : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.fvdot kind wv offset zn zm index)))

def fvEncodingSamples : List (Instr × UInt32) :=
  [ (fvInstr .f16 (x 8) 0 (x 0) (x 4) 0, 0xC1D41020)
  , (fvInstr .b32 (x 8) 0 (x 0) (x 4) 0, 0xC1D40800)
  , (fvInstr .t32 (x 8) 0 (x 0) (x 4) 0, 0xC1D40810)
  , (fvInstr .f16 (x 11) 7 (x 30) (x 15) 7, 0xC1DF7FEF)
  , (fvInstr .b32 (x 11) 7 (x 30) (x 15) 3, 0xC1DF6FCF)
  , (fvInstr .t32 (x 11) 7 (x 30) (x 15) 3, 0xC1DF6FDF)
  , (fvInstr .f16 (x 10) 5 (x 12) (x 7) 5, 0xC1D759AD)
  , (fvInstr .b32 (x 10) 5 (x 12) (x 7) 2, 0xC1D74D85)
  ]

theorem sme_fvdot_encodings :
    fvEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (fvInstr .t32 (x 9) 3 (x 16) (x 11) 1)) =
      some (fvInstr .t32 (x 9) 3 (x 16) (x 11) 1) := by
  decide +kernel

def fvZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def fvSveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

def fvSetRows (sme : SmeState) : List (Nat × ZReg) → SmeState
  | [] => sme
  | (r, v) :: rest => fvSetRows (smeSetRow sme r v) rest

theorem sme_fvdot_semantics_16 :
    let sve : SveState :=
      fvSveFrom 128 (fun r =>
        match r with
        | 0 => fvZVec 8 (List.ofFn (fun i : Fin 16 =>
                  if i.val % 2 == 0 then 0x3C else 0x40))
        | 1 => fvZVec 8 (List.ofFn (fun i : Fin 16 =>
                  if i.val % 2 == 0 then 0x40 else 0x3C))
        | 4 => fvZVec 8 [0x3C, 0x40, 0, 0, 0, 0, 0x40, 0x38,
                          0, 0, 0, 0, 0, 0, 0, 0]
        | _ => ZReg.zero)
    let oldRow0 := fvZVec 16 [0x4200, 0, 0, 0, 0, 0, 0, 0]
    let oldRow7 := fvZVec 16 [0x4200, 0, 0, 0, 0, 0, 0, 0]
    let old : SmeState :=
      fvSetRows { sm := true, zaActive := true }
        [(0, oldRow0), (7, oldRow7)]
    let a := smeFvdotState .f16 128 0 0 0 4 0 0 sve old
    let i3 := smeFvdotState .f16 128 0 0 0 4 3 0 sve old
    let win := smeFvdotState .f16 128 3 4 0 4 0 0 sve old
    let fmt := smeFvdotState .f16 128 0 0 0 4 0 1 sve old
    (smeGetRow a 0).getLane 16 0 = 0x4800 ∧
    (smeGetRow a 0).getLane 16 1 = 0x4500 ∧
    (smeGetRow a 8).getLane 16 0 = 0x4400 ∧
    (smeGetRow i3 0).getLane 16 0 = 0x4600 ∧
    (smeGetRow win 7).getLane 16 0 = 0x4800 ∧
    (smeGetRow win 15).getLane 16 0 = 0x4400 ∧
    (smeGetRow fmt 0).getLane 16 0 = 0x4840 := by
  native_decide

theorem sme_fvdot_semantics_32 :
    let sve : SveState :=
      fvSveFrom 128 (fun r =>
        match r with
        | 0 => fvZVec 8 ([0x3C, 0x40, 0x3C, 0x40] ++ List.replicate 12 0)
        | 1 => fvZVec 8 ([0x40, 0x3C, 0x40, 0x3C] ++ List.replicate 12 0)
        | 4 => fvZVec 8 ([0x3C, 0x40, 0x40, 0x38,
                           0, 0, 0, 0, 0x38, 0x3C, 0x40, 0x40] ++
                          List.replicate 4 0)
        | _ => ZReg.zero)
    let oldRow0 := fvZVec 32 [0x40400000, 0, 0, 0]
    let old : SmeState :=
      fvSetRows { sm := true, zaActive := true } [(0, oldRow0)]
    let b0 := smeFvdotState .b32 128 0 0 0 4 0 0 sve old
    let bR1 := smeFvdotState .b32 128 0 0 0 4 0 0 sve old
    let b2 := smeFvdotState .b32 128 0 0 0 4 2 0 sve old
    let t0 := smeFvdotState .t32 128 0 0 0 4 0 0 sve old
    let t2 := smeFvdotState .t32 128 0 0 0 4 2 0 sve old
    (smeGetRow b0 0).getLane 32 0 = 0x41000000 ∧
    (smeGetRow bR1 4).getLane 32 0 = 0x40800000 ∧
    (smeGetRow b2 0).getLane 32 0 = 0x40B00000 ∧
    (smeGetRow t0 0).getLane 32 0 = 0x40C00000 ∧
    (smeGetRow t2 0).getLane 32 0 = 0x41100000 := by
  native_decide

def fvRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_fvdot_exec_semantics :
    let sve : SveState :=
      fvSveFrom 128 (fun r =>
        match r with
        | 0 => fvZVec 8 (List.ofFn (fun i : Fin 16 =>
                  if i.val % 2 == 0 then 0x3C else 0x40))
        | 1 => fvZVec 8 (List.ofFn (fun i : Fin 16 =>
                  if i.val % 2 == 0 then 0x40 else 0x3C))
        | 4 => fvZVec 8 [0x3C, 0x40, 0, 0, 0, 0, 0x40, 0x38,
                          0, 0, 0, 0, 0, 0, 0, 0]
        | _ => ZReg.zero)
    let old : SmeState :=
      fvSetRows { sm := true, zaActive := true }
        [(0, fvZVec 16 [0x4200, 0, 0, 0, 0, 0, 0, 0])]
    let s : State := { pc := 0x2000, sve := sve, sme := old }
    let r := fvRun s (fvInstr .f16 (x 8) 0 (x 0) (x 4) 0)
    r.pc = 0x2004 ∧ r.sve.vl = 128 ∧
    (smeGetRow r.sme 0).getLane 16 0 = 0x4800 := by
  native_decide

def fvSystemState (sm za : Bool) (scr hcrx : UInt64) : MachineState :=
  { cpu := { sme := { sm := sm, zaActive := za } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := 0x03330000, cptrEl3 := 0x1100,
             smcrEl1 := smcrEzt0Bit ||| 1,
             smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             scrEl3 := scr, hcrxEl2 := hcrx,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem sme_fvdot_system_access :
    let op := .smeZtOp (.fvdot .f16 (x 8) 0 (x 0) (x 4) 0)
    let enabledScr := scrHxenBit ||| scrEnfpmBit
    let noFpmr := fvSystemState true true 0 0
    let notSm := fvSystemState false true enabledScr hcrxEnfpmBit
    let inactiveZa := fvSystemState true false enabledScr hcrxEnfpmBit
    let allow := fvSystemState true true enabledScr hcrxEnfpmBit
    accessTrapOfMisc? noFpmr op =
      some { kind := .undefinedInstruction, target := .el1 } ∧
    accessTrapOfMisc? notSm op =
      some { kind := .sme .notStreaming, target := .el1 } ∧
    accessTrapOfMisc? inactiveZa op =
      some { kind := .sme .inactiveZA, target := .el1 } ∧
    accessTrapOfMisc? allow op = none := by
  native_decide
