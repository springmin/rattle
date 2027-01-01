-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE predicate PUNPKLO/PUNPKHI unpacking and RDFFRS first-fault register
    read with PredTest flags: encodings, decode/encode round trips, low/high
    half bit placement into widened predicate elements, FFR governing-mask
    AND and NZCV updates. -/

def svePunpkInstr (hi : Bool) (pd pn : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.svePredUnpk hi pd pn)))

def sveRdffrsInstr (pd pg : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.sveRdffrs pd pg)))

theorem sve_pred_misc_encodings :
    encode (svePunpkInstr false 0 1) = 0x05304020 ∧
    decode? 0x05304020 = some (svePunpkInstr false 0 1) ∧
    encode (svePunpkInstr true 2 3) = 0x05314062 ∧
    decode? 0x05314062 = some (svePunpkInstr true 2 3) ∧
    encode (sveRdffrsInstr 0 1) = 0x2558F020 ∧
    decode? 0x2558F020 = some (sveRdffrsInstr 0 1) ∧
    encode (sveRdffrsInstr 2 3) = 0x2558F062 ∧
    decode? 0x2558F062 = some (sveRdffrsInstr 2 3) := by
  decide +kernel

def mkP (bits : List Nat) : PReg :=
  bits.foldl (fun p i => p.setBit i) PReg.zero

def svePmRun (s : State) (i : Instr) : State :=
  let s0 := { s with pc := 0x2000, mem := Memory.write32 s.mem 0x2000 (encode i) }
  match step s0 with
  | .running s' => s'
  | _ => {}

def svePmState : State :=
  let pn := mkP [1, 3, 6, 9, 14]
  let pg := mkP [0, 2, 4, 6]
  let ffr := mkP [0, 1, 4, 5, 8]
  let sve : SveState :=
    let s : SveState := { vl := 128, ffr := ffr }
    let s := s.setP 2 pn
    let s := s.setP 3 pg
    s
  { pc := 0x2000, sve := sve,
    flags := { n := false, z := false, c := false, v := true } }

theorem sve_pred_unpk_semantics :
    let lo := svePmRun svePmState (svePunpkInstr false 0 2)
    let hi := svePmRun svePmState (svePunpkInstr true 1 2)
    lo.sve.getP 0 = mkP [2, 6, 12] ∧
    hi.sve.getP 1 = mkP [2, 12] ∧
    lo.pc = 0x2004 ∧
    lo.flags = svePmState.flags := by
  native_decide

theorem sve_rdffrs_semantics :
    let r := svePmRun svePmState (sveRdffrsInstr 0 3)
    let z := svePmRun
      { svePmState with sve := svePmState.sve.setP 4 (mkP [3, 6]) }
      (sveRdffrsInstr 5 4)
    r.sve.getP 0 = mkP [0, 4] ∧
    r.flags = { n := true, z := false, c := true, v := false } ∧
    z.sve.getP 5 = PReg.zero ∧
    z.flags = { n := false, z := true, c := true, v := false } := by
  native_decide
