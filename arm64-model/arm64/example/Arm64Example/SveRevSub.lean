-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE/SVE2 reversed subtract family SUBR (vectors/immediate), SQSUBR and
    UQSUBR: encodings, decode/encode round trips, reversed operand order
    (second source minus first source), immediate forms and saturating
    signed/unsigned results with inactive lane preservation. -/

def svePredSubrInstr (bits pg : UInt32) (zd zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.svePredSubr bits pg zd zm)))

def sveImmSubrInstr (shift8 : Bool) (bits : UInt32) (zd : Reg)
    (imm8 : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.sveImmSubr shift8 bits zd imm8)))

def sveSatSubrInstr (unsigned : Bool) (bits pg : UInt32)
    (zd zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.sveSatSubr unsigned bits pg zd zm)))

theorem sve_rev_sub_encodings :
    encode (svePredSubrInstr 32 1 (x 0) (x 1)) = 0x04830420 ∧
    decode? 0x04830420 = some (svePredSubrInstr 32 1 (x 0) (x 1)) ∧
    encode (svePredSubrInstr 64 3 (x 5) (x 10)) = 0x04C30D45 ∧
    decode? 0x04C30D45 = some (svePredSubrInstr 64 3 (x 5) (x 10)) ∧
    encode (sveImmSubrInstr false 32 (x 0) 5) = 0x25A3C0A0 ∧
    decode? 0x25A3C0A0 = some (sveImmSubrInstr false 32 (x 0) 5) ∧
    encode (sveImmSubrInstr false 8 (x 2) 255) = 0x2523DFE2 ∧
    decode? 0x2523DFE2 = some (sveImmSubrInstr false 8 (x 2) 255) ∧
    encode (sveImmSubrInstr true 16 (x 4) 5) = 0x2563E0A4 ∧
    decode? 0x2563E0A4 = some (sveImmSubrInstr true 16 (x 4) 5) ∧
    encode (sveImmSubrInstr false 64 (x 31) 7) = 0x25E3C0FF ∧
    decode? 0x25E3C0FF = some (sveImmSubrInstr false 64 (x 31) 7) := by
  decide +kernel

theorem sve_sat_subr_encodings :
    encode (sveSatSubrInstr false 32 1 (x 0) (x 1)) = 0x449E8420 ∧
    decode? 0x449E8420 = some (sveSatSubrInstr false 32 1 (x 0) (x 1)) ∧
    encode (sveSatSubrInstr true 64 2 (x 0) (x 3)) = 0x44DF8860 ∧
    decode? 0x44DF8860 = some (sveSatSubrInstr true 64 2 (x 0) (x 3)) ∧
    encode (sveSatSubrInstr false 8 7 (x 4) (x 9)) = 0x441E9D24 ∧
    decode? 0x441E9D24 = some (sveSatSubrInstr false 8 7 (x 4) (x 9)) ∧
    encode (sveSatSubrInstr true 16 0 (x 6) (x 2)) = 0x445F8046 ∧
    decode? 0x445F8046 = some (sveSatSubrInstr true 16 0 (x 6) (x 2)) := by
  decide +kernel

def mkP (bits : List Nat) : PReg :=
  bits.foldl (fun p i => p.setBit i) PReg.zero

def zOfAux (bits : Nat) (vals : List UInt64) (i : Nat) (z : ZReg) : ZReg :=
  match vals with
  | [] => z
  | v :: rest => zOfAux bits rest (i + 1) (z.setLane bits i v)

def zOf (bits : Nat) (vals : List UInt64) : ZReg :=
  zOfAux bits vals 0 ZReg.zero

def revSubPredRun (zd zm : ZReg) (i : Instr) : State :=
  let sve : SveState :=
    let s : SveState := { vl := 128 }
    let s := s.setP 1 (mkP [0, 8])
    let s := s.setZ (x 3) zd
    let s := s.setZ (x 4) zm
    s
  let mem := Memory.write32 Memory.zero 0x2000 (encode i)
  let s0 : State := { pc := 0x2000, sve := sve, mem := mem }
  match step s0 with
  | .running s' => s'
  | _ => {}

def revSubImmRun (zd : ZReg) (i : Instr) : State :=
  let sve : SveState :=
    let s : SveState := { vl := 128 }
    s.setZ (x 3) zd
  let mem := Memory.write32 Memory.zero 0x2000 (encode i)
  let s0 : State := { pc := 0x2000, sve := sve, mem := mem }
  match step s0 with
  | .running s' => s'
  | _ => {}

def lanes4 (z : ZReg) : List UInt64 :=
  [z.getLane 32 0, z.getLane 32 1, z.getLane 32 2, z.getLane 32 3]

theorem sve_pred_subr_semantics :
    let r := revSubPredRun
      (zOf 32 [10, 0x63, 0xFFFFFFF0, 0x37])
      (zOf 32 [3, 0, 20, 0])
      (svePredSubrInstr 32 1 (x 3) (x 4))
    lanes4 (r.sve.getZ (x 3)) =
      [0xFFFFFFF9, 0x00000063, 0x00000024, 0x00000037] ∧
    r.pc = 0x2004 := by
  native_decide

theorem sve_sat_subr_semantics :
    let sq := revSubPredRun
      (zOf 32 [0x7FFFFFFF, 0x63, 0x80000000, 0x37])
      (zOf 32 [0x80000000, 0, 0x7FFFFFFF, 0])
      (sveSatSubrInstr false 32 1 (x 3) (x 4))
    let uq := revSubPredRun
      (zOf 32 [10, 0x63, 5, 0x37])
      (zOf 32 [20, 0, 0xFFFFFFFF, 0])
      (sveSatSubrInstr true 32 1 (x 3) (x 4))
    lanes4 (sq.sve.getZ (x 3)) =
      [0x80000000, 0x00000063, 0x7FFFFFFF, 0x00000037] ∧
    lanes4 (uq.sve.getZ (x 3)) =
      [0x0000000A, 0x00000063, 0xFFFFFFFA, 0x00000037] ∧
    sq.pc = 0x2004 := by
  native_decide

theorem sve_imm_subr_semantics :
    let zd := zOf 32 [10, 0xFFFFFFFF, 0x80000000, 0]
    let r := revSubImmRun zd (sveImmSubrInstr false 32 (x 3) 5)
    let s := revSubImmRun zd (sveImmSubrInstr true 32 (x 3) 5)
    lanes4 (r.sve.getZ (x 3)) =
      [0xFFFFFFFB, 0x00000006, 0x80000005, 0x00000005] ∧
    lanes4 (s.sve.getZ (x 3)) =
      [0x000004F6, 0x00000501, 0x80000500, 0x00000500] ∧
    r.pc = 0x2004 := by
  native_decide
