-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE predicate break family BRKAS/BRKBS/BRKPA/BRKPB/BRKPAS/BRKPBS/
    BRKN/BRKNS: encodings, decode/encode round trips, break propagation
    semantics, last-active gating, predicate result flags and PSTATE NZCV
    updates for the setting-flags variants. -/

def svePbInstr (kind : SvePredBreakKind) (pd pg pn pm : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.svePredBreak kind pd pg pn pm)))

theorem sve_pred_break_encodings :
    encode (svePbInstr .brkas 4 5 6 0) = 0x255054C4 ∧
    decode? 0x255054C4 = some (svePbInstr .brkas 4 5 6 0) ∧
    encode (svePbInstr .brkbs 4 5 6 0) = 0x25D054C4 ∧
    decode? 0x25D054C4 = some (svePbInstr .brkbs 4 5 6 0) ∧
    encode (svePbInstr .brkpa 4 5 6 7) = 0x2507D4C4 ∧
    decode? 0x2507D4C4 = some (svePbInstr .brkpa 4 5 6 7) ∧
    encode (svePbInstr .brkpb 4 5 6 7) = 0x2507D4D4 ∧
    decode? 0x2507D4D4 = some (svePbInstr .brkpb 4 5 6 7) ∧
    encode (svePbInstr .brkpas 4 5 6 7) = 0x2547D4C4 ∧
    decode? 0x2547D4C4 = some (svePbInstr .brkpas 4 5 6 7) ∧
    encode (svePbInstr .brkpbs 4 5 6 7) = 0x2547D4D4 ∧
    decode? 0x2547D4D4 = some (svePbInstr .brkpbs 4 5 6 7) ∧
    encode (svePbInstr .brkn 4 5 6 4) = 0x251854C4 ∧
    decode? 0x251854C4 = some (svePbInstr .brkn 4 5 6 4) ∧
    encode (svePbInstr .brkns 4 5 6 4) = 0x255854C4 ∧
    decode? 0x255854C4 = some (svePbInstr .brkns 4 5 6 4) := by
  decide +kernel

def mkP (bits : List Nat) : PReg :=
  bits.foldl (fun p i => p.setBit i) PReg.zero

def rangeP (n : Nat) : PReg := mkP (List.range n)

def spbRun (s : State) (i : Instr) : State :=
  let s0 := { s with pc := 0x2000, mem := Memory.write32 s.mem 0x2000 (encode i) }
  match step s0 with
  | .running s' => s'
  | _ => {}

def spbState : State :=
  let sve : SveState :=
    let s : SveState := {}
    let s := s.setP 1 (rangeP 8)      -- Pg bits 0..7
    let s := s.setP 2 (mkP [2, 7])    -- Pn path with last active true
    let s := s.setP 3 (mkP [2])       -- Pn path with last active false
    let s := s.setP 4 (mkP [3])       -- Pm breaks at element 3
    let s := s.setP 5 (mkP [1, 6])    -- old destination for BRKN
    s
  { pc := 0x2000, sve := sve,
    flags := { n := false, z := false, c := false, v := true } }

theorem sve_pred_break_propagation :
    let pa := spbRun spbState (svePbInstr .brkpa 0 1 2 4)
    let pb := spbRun spbState (svePbInstr .brkpb 0 1 2 4)
    let paF := spbRun spbState (svePbInstr .brkpa 0 1 3 4)
    let pbF := spbRun spbState (svePbInstr .brkpb 0 1 3 4)
    (pa.sve.getP 0) = rangeP 4 ∧
    (pb.sve.getP 0) = rangeP 3 ∧
    paF.sve.getP 0 = PReg.zero ∧
    pbF.sve.getP 0 = PReg.zero ∧
    pa.flags = spbState.flags := by
  native_decide

theorem sve_pred_break_flags :
    let kas := spbRun spbState (svePbInstr .brkas 0 1 2 0)
    let kbs := spbRun spbState (svePbInstr .brkbs 0 1 2 0)
    let pas := spbRun spbState (svePbInstr .brkpas 0 1 2 4)
    let pbs := spbRun spbState (svePbInstr .brkpbs 0 1 2 4)
    kas.sve.getP 0 = rangeP 3 ∧
    kbs.sve.getP 0 = rangeP 2 ∧
    pas.sve.getP 0 = rangeP 4 ∧
    pbs.sve.getP 0 = rangeP 3 ∧
    kas.flags = { n := true, z := false, c := true, v := false } ∧
    kbs.flags = { n := true, z := false, c := true, v := false } ∧
    pas.flags = { n := true, z := false, c := true, v := false } ∧
    pbs.flags = { n := true, z := false, c := true, v := false } := by
  native_decide

theorem sve_pred_break_next :
    let keep := spbRun spbState (svePbInstr .brkn 5 1 2 5)
    let zero := spbRun spbState (svePbInstr .brkn 5 1 3 5)
    let keepF := spbRun spbState (svePbInstr .brkn 5 1 2 5)
    let zeroS := spbRun spbState (svePbInstr .brkns 5 1 3 5)
    keep.sve.getP 5 = mkP [1, 6] ∧
    zero.sve.getP 5 = PReg.zero ∧
    zero.sve.getP 4 = mkP [3] ∧
    keep.sve.getP 1 = rangeP 8 ∧
    keep.flags = spbState.flags ∧
    zeroS.sve.getP 5 = PReg.zero ∧
    zeroS.flags = { n := false, z := true, c := true, v := false } := by
  native_decide
