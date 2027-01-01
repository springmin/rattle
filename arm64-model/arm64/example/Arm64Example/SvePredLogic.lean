-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE predicate logical instructions: AND/ORR/EOR/BIC, NAND/NOR/ORN,
    flag-setting ANDS/ORRS/EORS/BICS/NANDS/NORS/ORNS and NOTS/MOVS aliases,
    with encodings, decode/encode round trips, governing-predicate masking,
    boolean results and PredTest NZCV flags. -/

def splInstr (op : SvePredLogicKind) (pd pg pn pm : UInt32) : Instr :=
  .vFp (.misc (.svePredLogic op pd pg pn pm))

def splSInstr (op : SvePredLogicKind) (pd pg pn pm : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.svePredLogicSetFlags op pd pg pn pm)))

theorem sve_pred_logic_encodings :
    encode (splInstr .and 0 1 2 3) = 0x25034440 ∧
    decode? 0x25034440 = some (splInstr .and 0 1 2 3) ∧
    encode (splInstr .orr 0 1 2 3) = 0x25834440 ∧
    decode? 0x25834440 = some (splInstr .orr 0 1 2 3) ∧
    encode (splInstr .eor 0 1 2 3) = 0x25034640 ∧
    decode? 0x25034640 = some (splInstr .eor 0 1 2 3) ∧
    encode (splInstr .bic 0 1 2 3) = 0x25034450 ∧
    decode? 0x25034450 = some (splInstr .bic 0 1 2 3) ∧
    encode (splInstr .nand 0 1 2 3) = 0x25834650 ∧
    decode? 0x25834650 = some (splInstr .nand 0 1 2 3) ∧
    encode (splInstr .nor 0 1 2 3) = 0x25834640 ∧
    decode? 0x25834640 = some (splInstr .nor 0 1 2 3) ∧
    encode (splInstr .orn 0 1 2 3) = 0x25834450 ∧
    decode? 0x25834450 = some (splInstr .orn 0 1 2 3) ∧
    encode (splSInstr .and 0 1 2 3) = 0x25434440 ∧
    decode? 0x25434440 = some (splSInstr .and 0 1 2 3) ∧
    encode (splSInstr .orr 0 1 2 3) = 0x25C34440 ∧
    decode? 0x25C34440 = some (splSInstr .orr 0 1 2 3) ∧
    encode (splSInstr .eor 0 1 2 3) = 0x25434640 ∧
    decode? 0x25434640 = some (splSInstr .eor 0 1 2 3) ∧
    encode (splSInstr .bic 0 1 2 3) = 0x25434450 ∧
    decode? 0x25434450 = some (splSInstr .bic 0 1 2 3) ∧
    encode (splSInstr .nand 0 1 2 3) = 0x25C34650 ∧
    decode? 0x25C34650 = some (splSInstr .nand 0 1 2 3) ∧
    encode (splSInstr .nor 0 1 2 3) = 0x25C34640 ∧
    decode? 0x25C34640 = some (splSInstr .nor 0 1 2 3) ∧
    encode (splSInstr .orn 0 1 2 3) = 0x25C34450 ∧
    decode? 0x25C34450 = some (splSInstr .orn 0 1 2 3) ∧
    decode? 0x25414640 = some (splSInstr .eor 0 1 2 1) ∧
    decode? 0x25424440 = some (splSInstr .and 0 1 2 2) := by
  decide +kernel

def mkP (bits : List Nat) : PReg :=
  bits.foldl (fun p i => p.setBit i) PReg.zero

def rangeP (n : Nat) : PReg := mkP (List.range n)

def splRun (s : State) (i : Instr) : State :=
  let s0 := { s with pc := 0x2000, mem := Memory.write32 s.mem 0x2000 (encode i) }
  match step s0 with
  | .running s' => s'
  | _ => {}

def splState : State :=
  let sve : SveState :=
    let s : SveState := {}
    let s := s.setP 1 (rangeP 8)      -- Pg bits 0..7
    let s := s.setP 2 (mkP [0, 1, 3, 5])
    let s := s.setP 3 (mkP [1, 2, 3, 6])
    s
  { pc := 0x2000, sve := sve,
    flags := { n := false, z := false, c := false, v := true } }

theorem sve_pred_logic_semantics :
    let a := splRun splState (splInstr .and 0 1 2 3)
    let o := splRun splState (splInstr .orr 0 1 2 3)
    let e := splRun splState (splInstr .eor 0 1 2 3)
    let b := splRun splState (splInstr .bic 0 1 2 3)
    let na := splRun splState (splInstr .nand 0 1 2 3)
    let no := splRun splState (splInstr .nor 0 1 2 3)
    let orn := splRun splState (splInstr .orn 0 1 2 3)
    a.sve.getP 0 = mkP [1, 3] ∧
    o.sve.getP 0 = mkP [0, 1, 2, 3, 5, 6] ∧
    e.sve.getP 0 = mkP [0, 2, 5, 6] ∧
    b.sve.getP 0 = mkP [0, 5] ∧
    na.sve.getP 0 = mkP [0, 2, 4, 5, 6, 7] ∧
    no.sve.getP 0 = mkP [4, 7] ∧
    orn.sve.getP 0 = mkP [0, 1, 3, 4, 5, 7] ∧
    a.flags = splState.flags := by
  native_decide

theorem sve_pred_logic_flags :
    let a := splRun splState (splSInstr .and 0 1 2 3)
    let e := splRun splState (splSInstr .eor 0 1 2 3)
    let nots := splRun splState (splSInstr .eor 0 1 2 1)
    let nand := splRun splState (splSInstr .nand 0 1 2 3)
    a.sve.getP 0 = mkP [1, 3] ∧
    e.sve.getP 0 = mkP [0, 2, 5, 6] ∧
    nots.sve.getP 0 = mkP [2, 4, 6, 7] ∧
    nand.sve.getP 0 = mkP [0, 2, 4, 5, 6, 7] ∧
    a.flags = { n := false, z := false, c := true, v := false } ∧
    e.flags = { n := true, z := false, c := true, v := false } ∧
    nots.flags = { n := false, z := false, c := false, v := false } ∧
    nand.flags = { n := true, z := false, c := false, v := false } := by
  native_decide
