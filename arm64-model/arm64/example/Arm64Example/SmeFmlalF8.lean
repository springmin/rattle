-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 FP8 widening FMLAL (FP8 to FP16) multiple and single vector /
    multiple vectors / indexed forms over double-vector groups. -/

def fmlfInstr (form : SmeZaDotForm) (nreg : UInt32) (wv : Reg)
    (offset : UInt32) (zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.zaFmlalF8 form nreg wv offset zn zm)))

def fmlfIdxInstr (nreg : UInt32) (wv : Reg) (offset : UInt32)
    (zn zm : Reg) (index : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.zaFmlalF8Idx nreg wv offset zn zm index)))

def fmlfEncodingSamples : List (Instr × UInt32) :=
  [ (fmlfInstr .zzv 1 (x 8) 0 (x 0) (x 4), 0xC1340C00)
  , (fmlfInstr .zzv 2 (x 10) 6 (x 5) (x 7), 0xC12748A7)
  , (fmlfInstr .zzv 4 (x 11) 4 (x 7) (x 9), 0xC13968E6)
  , (fmlfInstr .zzw 2 (x 9) 4 (x 6) (x 8), 0xC1A828E2)
  , (fmlfInstr .zzw 4 (x 8) 2 (x 8) (x 12), 0xC1AD0921)
  , (fmlfIdxInstr 1 (x 11) 14 (x 31) (x 15) 15, 0xC1CFEFEF)
  , (fmlfIdxInstr 2 (x 10) 4 (x 10) (x 7) 13, 0xC1975D76)
  , (fmlfIdxInstr 4 (x 8) 2 (x 12) (x 6) 9, 0xC19699A5)
  ]

theorem sme_fmlal_f8_encodings :
    fmlfEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (fmlfInstr .zzv 1 (x 9) 6 (x 17) (x 11))) =
      some (fmlfInstr .zzv 1 (x 9) 6 (x 17) (x 11)) ∧
    decode? (encode (fmlfIdxInstr 2 (x 10) 4 (x 14) (x 9) 6)) =
      some (fmlfIdxInstr 2 (x 10) 4 (x 14) (x 9) 6) := by
  decide +kernel

def fmlfZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def fmlfSveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

def fmlfSetRows (sme : SmeState) : List (Nat × ZReg) → SmeState
  | [] => sme
  | (r, v) :: rest => fmlfSetRows (smeSetRow sme r v) rest

def fmlfRowOld (v : UInt64) : ZReg :=
  fmlfZVec 16 [v, 0, 0, 0, 0, 0, 0, 0]

theorem sme_fmlal_f8_v_semantics :
    let alt : ZReg := fmlfZVec 8 (List.ofFn (fun i : Fin 16 =>
      if i.val % 2 == 0 then 0x3C else 0x40))
    let sve1 : SveState :=
      fmlfSveFrom 128 (fun r =>
        match r with | 0 => alt | 4 => alt | _ => ZReg.zero)
    let old1 : SmeState :=
      fmlfSetRows { sm := true, zaActive := true }
        [(0, fmlfRowOld 0x4200), (1, fmlfRowOld 0x4200),
         (2, fmlfRowOld 0x4500)]
    let a := smeZaFmlalF8State .zzv 1 128 0 0 0 4 0 sve1 old1
    let fmt := smeZaFmlalF8State .zzv 1 128 0 0 0 4 1 sve1 old1
    let win := smeZaFmlalF8State .zzv 1 128 1 4 0 4 0 sve1 old1
    let z2 := fmlfZVec 8 (List.ofFn (fun i : Fin 16 =>
      if i.val % 2 == 0 then 0x3C else 0x40))
    let z3 := fmlfZVec 8 (List.ofFn (fun i : Fin 16 =>
      if i.val % 2 == 0 then 0x42 else 0x44))
    let sve2 : SveState :=
      fmlfSveFrom 128 (fun r =>
        match r with | 2 => z2 | 3 => z3 | 4 => alt | _ => ZReg.zero)
    let old2 : SmeState :=
      fmlfSetRows { sm := true, zaActive := true }
        [(0, fmlfRowOld 0x4200), (1, fmlfRowOld 0x4200),
         (8, fmlfRowOld 0x4200), (9, fmlfRowOld 0x4200)]
    let b := smeZaFmlalF8State .zzv 2 128 0 0 2 4 0 sve2 old2
    (smeGetRow a 0).getLane 16 0 = 0x4400 ∧
    (smeGetRow a 0).getLane 16 1 = 0x3C00 ∧
    (smeGetRow a 1).getLane 16 0 = 0x4700 ∧
    (smeGetRow a 2).getLane 16 0 = 0x4500 ∧
    (smeGetRow fmt 0).getLane 16 0 = 0x4480 ∧
    (smeGetRow win 4).getLane 16 0 = 0x3C00 ∧
    (smeGetRow win 5).getLane 16 0 = 0x4400 ∧
    (smeGetRow b 0).getLane 16 0 = 0x4400 ∧
    (smeGetRow b 1).getLane 16 0 = 0x4700 ∧
    (smeGetRow b 8).getLane 16 0 = 0x4600 ∧
    (smeGetRow b 9).getLane 16 0 = 0x4980 := by
  native_decide

theorem sme_fmlal_f8_w_and_indexed_semantics :
    let alt : ZReg := fmlfZVec 8 (List.ofFn (fun i : Fin 16 =>
      if i.val % 2 == 0 then 0x3C else 0x40))
    let z1 := fmlfZVec 8 (List.ofFn (fun i : Fin 16 =>
      if i.val % 2 == 0 then 0x42 else 0x44))
    let z5 := fmlfZVec 8 (List.ofFn (fun i : Fin 16 =>
      if i.val % 2 == 0 then 0x3C else 0x3C))
    let svew : SveState :=
      fmlfSveFrom 128 (fun r =>
        match r with
        | 0 => alt | 1 => z1 | 4 => alt | 5 => z5 | _ => ZReg.zero)
    let oldw : SmeState :=
      fmlfSetRows { sm := true, zaActive := true }
        [(0, fmlfRowOld 0x4200), (1, fmlfRowOld 0x4200),
         (8, fmlfRowOld 0x4200), (9, fmlfRowOld 0x4200)]
    let w := smeZaFmlalF8State .zzw 2 128 0 0 0 4 0 svew oldw
    let zi := fmlfZVec 8 ([0x40, 0x3C, 0x40, 0x3C] ++ List.replicate 12 0)
    let z4i := fmlfZVec 8 ([0, 0, 0, 0, 0, 0x3C] ++ List.replicate 10 0)
    let svei : SveState :=
      fmlfSveFrom 128 (fun r =>
        match r with | 0 => zi | 4 => z4i | _ => ZReg.zero)
    let oldi : SmeState :=
      fmlfSetRows { sm := true, zaActive := true }
        [(0, fmlfRowOld 0x4200), (1, fmlfRowOld 0x4200)]
    let ix := smeZaFmlalF8IdxState 1 128 0 0 0 4 5 0 svei oldi
    let z4b := fmlfZVec 8 ([0,0,0,0,0,0,0,0,0,0x3C] ++ List.replicate 6 0)
    let z3b := fmlfZVec 8 ([0x40, 0x3C] ++ List.replicate 14 0)
    let sve2 : SveState :=
      fmlfSveFrom 128 (fun r =>
        match r with | 2 => zi | 3 => z3b | 4 => z4b | _ => ZReg.zero)
    let old2 : SmeState :=
      fmlfSetRows { sm := true, zaActive := true }
        [(0, fmlfRowOld 0x4200), (1, fmlfRowOld 0x4200),
         (8, fmlfRowOld 0x4200), (9, fmlfRowOld 0x4200)]
    let ix2 := smeZaFmlalF8IdxState 2 128 0 0 2 4 9 0 sve2 old2
    (smeGetRow w 0).getLane 16 0 = 0x4400 ∧
    (smeGetRow w 1).getLane 16 0 = 0x4700 ∧
    (smeGetRow w 8).getLane 16 0 = 0x4600 ∧
    (smeGetRow w 9).getLane 16 0 = 0x4700 ∧
    (smeGetRow ix 0).getLane 16 0 = 0x4500 ∧
    (smeGetRow ix 0).getLane 16 1 = 0x4000 ∧
    (smeGetRow ix 1).getLane 16 0 = 0x4400 ∧
    (smeGetRow ix 1).getLane 16 1 = 0x3C00 ∧
    (smeGetRow ix2 0).getLane 16 0 = 0x4500 ∧
    (smeGetRow ix2 8).getLane 16 0 = 0x4500 ∧
    (smeGetRow ix2 9).getLane 16 0 = 0x4400 := by
  native_decide

def fmlfRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_fmlal_f8_exec_semantics :
    let alt : ZReg := fmlfZVec 8 (List.ofFn (fun i : Fin 16 =>
      if i.val % 2 == 0 then 0x3C else 0x40))
    let sve : SveState :=
      fmlfSveFrom 128 (fun r =>
        match r with | 0 => alt | 4 => alt | _ => ZReg.zero)
    let sme : SmeState :=
      fmlfSetRows { sm := true, zaActive := true }
        [(0, fmlfRowOld 0x4200), (1, fmlfRowOld 0x4200)]
    let s : State := { pc := 0x2000, sve := sve, sme := sme }
    let r := fmlfRun s (fmlfInstr .zzv 1 (x 8) 0 (x 0) (x 4))
    r.pc = 0x2004 ∧ r.sve.vl = 128 ∧
    (smeGetRow r.sme 0).getLane 16 0 = 0x4400 ∧
    (smeGetRow r.sme 1).getLane 16 0 = 0x4700 := by
  native_decide

def fmlfSystemState (sm za : Bool) (scr hcrx : UInt64) : MachineState :=
  { cpu := { sme := { sm := sm, zaActive := za } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := 0x03330000, cptrEl3 := 0x1100,
             smcrEl1 := smcrEzt0Bit ||| 1,
             smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             scrEl3 := scr, hcrxEl2 := hcrx,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem sme_fmlal_f8_system_access :
    let op1 := .smeZtOp (.zaFmlalF8 .zzv 1 (x 8) 0 (x 0) (x 4))
    let op2 := .smeZtOp (.zaFmlalF8Idx 1 (x 8) 0 (x 0) (x 4) 5)
    let enabledScr := scrHxenBit ||| scrEnfpmBit
    let noFpmr := fmlfSystemState true true 0 0
    let notSm := fmlfSystemState false true enabledScr hcrxEnfpmBit
    let inactiveZa := fmlfSystemState true false enabledScr hcrxEnfpmBit
    let allow := fmlfSystemState true true enabledScr hcrxEnfpmBit
    accessTrapOfMisc? noFpmr op1 =
      some { kind := .undefinedInstruction, target := .el1 } ∧
    accessTrapOfMisc? noFpmr op2 =
      some { kind := .undefinedInstruction, target := .el1 } ∧
    accessTrapOfMisc? notSm op1 =
      some { kind := .sme .notStreaming, target := .el1 } ∧
    accessTrapOfMisc? inactiveZa op2 =
      some { kind := .sme .inactiveZA, target := .el1 } ∧
    accessTrapOfMisc? allow op1 = none ∧
    accessTrapOfMisc? allow op2 = none := by
  native_decide
