-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE predicate loop-control instructions: PFIRST, PNEXT, CTERMEQ and
    WHILERW/WHILEWR with PredTest NZCV flags. -/

def plPfirst (pg pdn : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.svePfirst pg pdn)))

def plPnext (bits pv pdn : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.svePnext bits pv pdn)))

def plCtermeq (bits : UInt32) (rn rm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.sveCtermeq bits rn rm)))

def plWhileMem (isRead : Bool) (bits pd : UInt32) (rn rm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.sveWhileMem isRead bits pd rn rm)))

def plEncodingSamples : List (Instr × UInt32) :=
  [ (plPfirst 10 3, 0x2558C143)
  , (plPnext 8 5 3, 0x2519C4A3)
  , (plPnext 16 6 4, 0x2559C4C4)
  , (plPnext 32 7 5, 0x2599C4E5)
  , (plPnext 64 8 6, 0x25D9C506)
  , (plCtermeq 32 (x 1) (x 2), 0x25A22020)
  , (plCtermeq 64 (x 3) (x 4), 0x25E42060)
  , (plCtermeq 32 (x 31) (x 30), 0x25BE23E0)
  , (plWhileMem true 8 3 (x 1) (x 2), 0x25223033)
  , (plWhileMem true 16 4 (x 3) (x 4), 0x25643074)
  , (plWhileMem true 32 5 (x 31) (x 30), 0x25BE33F5)
  , (plWhileMem true 64 6 (x 5) (x 6), 0x25E630B6)
  , (plWhileMem false 8 7 (x 7) (x 8), 0x252830E7)
  , (plWhileMem false 32 9 (x 9) (x 10), 0x25AA3129)
  , (plWhileMem false 64 10 (x 11) (x 12), 0x25EC316A)
  ]

theorem sve_pl_encodings :
    plEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    encode (plPfirst 16 0) = 0 ∧
    encode (plPnext 24 0 0) = 0 ∧
    encode (plPnext 8 0 16) = 0 ∧
    encode (plCtermeq 16 (x 0) (x 0)) = 0 ∧
    encode (plCtermeq 32 (x 0) (x 0)) = 0x25A02000 ∧
    encode (plWhileMem true 24 0 (x 0) (x 0)) = 0 ∧
    encode (plWhileMem false 8 16 (x 0) (x 0)) = 0 := by
  decide +kernel

def plPred (is : List Nat) : PReg :=
  let rec go : List Nat → PReg → PReg
    | [], acc => acc
    | i :: rest, acc => go rest (acc.setBit i)
  go is PReg.zero

def plSve (vl : Nat) (ps : List (Nat × PReg)) : SveState :=
  { vl := vl
    p := fun i =>
      match ps.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => PReg.zero }

def plRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sve_pfirst_exec :
    let pg := plPred [2, 5]
    let old := plPred [0]
    let s0 : State :=
      { pc := 0x2000, sve := plSve 128 [(0, pg), (1, old)] }
    let r := plRun s0 (plPfirst 0 1)
    let res := r.sve.getP 1
    let sEmpty : State :=
      { pc := 0x2000, sve := plSve 128 [(0, PReg.zero), (1, old)] }
    let rEmpty := plRun sEmpty (plPfirst 0 1)
    r.pc = 0x2004 ∧
    res.getBit 0 = true ∧ res.getBit 2 = true ∧
    res.getBit 1 = false ∧ res.getBit 5 = false ∧
    r.flags.n = true ∧ r.flags.z = false ∧
    r.flags.c = true ∧ r.flags.v = false ∧
    (rEmpty.sve.getP 1).getBit 0 = true ∧
    (rEmpty.sve.getP 1).getBit 2 = false ∧
    rEmpty.flags.n = false ∧ rEmpty.flags.z = true ∧
    rEmpty.flags.c = true ∧ rEmpty.flags.v = false := by
  native_decide

theorem sve_pnext_exec :
    let pv := plPred [8, 12]
    let old := plPred [0, 4]
    let s0 : State :=
      { pc := 0x2000, sve := plSve 128 [(2, pv), (3, old)] }
    let r := plRun s0 (plPnext 16 2 3)
    let res := r.sve.getP 3
    let pv2 := plPred [6, 10]
    let s1 : State :=
      { pc := 0x2000, sve := plSve 128 [(2, pv2), (3, PReg.zero)] }
    let r1 := plRun s1 (plPnext 16 2 3)
    let res1 := r1.sve.getP 3
    r.pc = 0x2004 ∧
    res.getBit 8 = true ∧ res.getBit 0 = false ∧
    res.getBit 4 = false ∧ res.getBit 12 = false ∧
    r.flags.n = true ∧ r.flags.z = false ∧
    r.flags.c = true ∧ r.flags.v = false ∧
    res1.getBit 6 = true ∧ res1.getBit 8 = false ∧
    r1.flags.n = true ∧ r1.flags.z = false ∧
    r1.flags.c = true ∧ r1.flags.v = false := by
  native_decide

theorem sve_ctermeq_exec :
    let s0 : State :=
      { pc := 0x2000
        flags := { n := false, z := true, c := true, v := true } }
    let s0 := (s0.setReg (x 1) 0x00000000FFFFFFFF).setReg
      (x 2) 0x12345678FFFFFFFF
    let r32 := plRun s0 (plCtermeq 32 (x 1) (x 2))
    let r64 := plRun s0 (plCtermeq 64 (x 1) (x 2))
    let s1 : State :=
      { pc := 0x2000
        flags := { n := true, z := false, c := false, v := false } }
    let s1 := (s1.setReg (x 3) 1).setReg (x 4) 2
    let r64b := plRun s1 (plCtermeq 64 (x 3) (x 4))
    r32.pc = 0x2004 ∧
    r32.flags.n = true ∧ r32.flags.v = false ∧
    r32.flags.z = true ∧ r32.flags.c = true ∧
    r64.flags.n = false ∧ r64.flags.v = false ∧
    r64.flags.z = true ∧ r64.flags.c = true ∧
    r64b.flags.n = false ∧ r64b.flags.v = true ∧
    r64b.flags.z = false ∧ r64b.flags.c = false := by
  native_decide

theorem sve_while_rw_exec :
    let s0 : State :=
      { pc := 0x2000, sve := plSve 128 [] }
    let s0 := (s0.setReg (x 1) 0x1000).setReg (x 2) 0x100C
    let r := plRun s0 (plWhileMem true 32 4 (x 1) (x 2))
    let res := r.sve.getP 4
    let sEq : State :=
      { pc := 0x2000, sve := plSve 128 [] }
    let sEq := (sEq.setReg (x 1) 0x1000).setReg (x 2) 0x1000
    let rEq := plRun sEq (plWhileMem true 32 4 (x 1) (x 2))
    let resEq := rEq.sve.getP 4
    r.pc = 0x2004 ∧
    res.getBit 0 = true ∧ res.getBit 4 = true ∧
    res.getBit 8 = true ∧ res.getBit 12 = false ∧
    r.flags.n = true ∧ r.flags.z = false ∧
    r.flags.c = true ∧ r.flags.v = false ∧
    resEq.getBit 0 = true ∧ resEq.getBit 4 = true ∧
    resEq.getBit 8 = true ∧ resEq.getBit 12 = true ∧
    rEq.flags.n = true ∧ rEq.flags.z = false ∧
    rEq.flags.c = false ∧ rEq.flags.v = false := by
  native_decide

theorem sve_while_wr_exec :
    let s0 : State :=
      { pc := 0x2000, sve := plSve 128 [] }
    let s0 := (s0.setReg (x 1) 0x1000).setReg (x 2) 0x100A
    let r := plRun s0 (plWhileMem false 32 4 (x 1) (x 2))
    let res := r.sve.getP 4
    let sNeg : State :=
      { pc := 0x2000, sve := plSve 128 [] }
    let sNeg := (sNeg.setReg (x 1) 0x2000).setReg (x 2) 0x1FF0
    let rNeg := plRun sNeg (plWhileMem false 32 4 (x 1) (x 2))
    let resNeg := rNeg.sve.getP 4
    r.pc = 0x2004 ∧
    res.getBit 0 = true ∧ res.getBit 4 = true ∧
    res.getBit 8 = false ∧ res.getBit 12 = false ∧
    r.flags.n = true ∧ r.flags.z = false ∧
    r.flags.c = true ∧ r.flags.v = false ∧
    resNeg.getBit 0 = true ∧ resNeg.getBit 4 = true ∧
    resNeg.getBit 8 = true ∧ resNeg.getBit 12 = true ∧
    rNeg.flags.n = true ∧ rNeg.flags.z = false ∧
    rNeg.flags.c = false ∧ rNeg.flags.v = false := by
  native_decide

def plSystemState (sm : Bool) (cpacr : UInt64) : MachineState :=
  { cpu := { sme := { sm := sm } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100 } }

theorem sve_pl_access_checks :
    let pfirst := .smeZtOp (.svePfirst 0 1)
    let pnext := .smeZtOp (.svePnext 16 2 3)
    let ctermeq := .smeZtOp (.sveCtermeq 32 (x 1) (x 2))
    let whileMem := .smeZtOp (.sveWhileMem true 32 4 (x 1) (x 2))
    sveMiscNonStreaming? pfirst = some false ∧
    sveMiscNonStreaming? pnext = some false ∧
    sveMiscNonStreaming? ctermeq = some false ∧
    sveMiscNonStreaming? whileMem = some false ∧
    accessTrapOfMisc? (plSystemState false 0x03330000) pfirst = none ∧
    accessTrapOfMisc? (plSystemState false 0x03330000) whileMem = none ∧
    accessTrapOfMisc? (plSystemState false 0) pnext =
      some { kind := .sveAccess, target := .el1 } ∧
    accessTrapOfMisc? (plSystemState false 0) ctermeq =
      some { kind := .sveAccess, target := .el1 } ∧
    accessTrapOfMisc? (plSystemState true 0) whileMem =
      some { kind := .sme .accessTrap, target := .el1 } := by
  native_decide
