-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE reversed rounding and saturating shifts SRSHLR/URSHLR/SQSHLR/
    UQSHLR/SQRSHLR/UQRSHLR: encodings, decode/encode round trips,
    shift-count-from-first-source operand order, saturation and inactive
    lane preservation. -/

def sveRshlRevInstr (unsigned : Bool) (bits pg : UInt32)
    (zd zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.sveRshlRev unsigned bits pg zd zm)))

def sveQshlRevInstr (unsigned : Bool) (bits pg : UInt32)
    (zd zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.sveQshlRev unsigned bits pg zd zm)))

def sveQrshlRevInstr (unsigned : Bool) (bits pg : UInt32)
    (zd zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.sveQrshlRev unsigned bits pg zd zm)))

theorem sve_rev_sat_shift_encodings :
    encode (sveRshlRevInstr false 32 1 (x 0) (x 1)) = 0x44868420 ∧
    decode? 0x44868420 = some (sveRshlRevInstr false 32 1 (x 0) (x 1)) ∧
    encode (sveRshlRevInstr true 32 1 (x 0) (x 1)) = 0x44878420 ∧
    decode? 0x44878420 = some (sveRshlRevInstr true 32 1 (x 0) (x 1)) ∧
    encode (sveQshlRevInstr false 32 1 (x 0) (x 1)) = 0x448C8420 ∧
    decode? 0x448C8420 = some (sveQshlRevInstr false 32 1 (x 0) (x 1)) ∧
    encode (sveQshlRevInstr true 32 1 (x 0) (x 1)) = 0x448D8420 ∧
    decode? 0x448D8420 = some (sveQshlRevInstr true 32 1 (x 0) (x 1)) ∧
    encode (sveQrshlRevInstr false 32 1 (x 0) (x 1)) = 0x448E8420 ∧
    decode? 0x448E8420 = some (sveQrshlRevInstr false 32 1 (x 0) (x 1)) ∧
    encode (sveQrshlRevInstr true 32 1 (x 0) (x 1)) = 0x448F8420 ∧
    decode? 0x448F8420 = some (sveQrshlRevInstr true 32 1 (x 0) (x 1)) := by
  decide +kernel

theorem sve_rev_sat_shift_var_encodings :
    encode (sveQshlRevInstr false 16 5 (x 3) (x 9)) = 0x444C9523 ∧
    decode? 0x444C9523 = some (sveQshlRevInstr false 16 5 (x 3) (x 9)) ∧
    encode (sveQrshlRevInstr true 64 3 (x 2) (x 5)) = 0x44CF8CA2 ∧
    decode? 0x44CF8CA2 = some (sveQrshlRevInstr true 64 3 (x 2) (x 5)) ∧
    encode (sveRshlRevInstr false 8 7 (x 4) (x 1)) = 0x44069C24 ∧
    decode? 0x44069C24 = some (sveRshlRevInstr false 8 7 (x 4) (x 1)) ∧
    encode (sveRshlRevInstr true 8 7 (x 4) (x 1)) = 0x44079C24 ∧
    decode? 0x44079C24 = some (sveRshlRevInstr true 8 7 (x 4) (x 1)) ∧
    encode (sveQrshlRevInstr false 32 2 (x 6) (x 7)) = 0x448E88E6 ∧
    decode? 0x448E88E6 = some (sveQrshlRevInstr false 32 2 (x 6) (x 7)) ∧
    encode (sveQshlRevInstr true 64 0 (x 8) (x 9)) = 0x44CD8128 ∧
    decode? 0x44CD8128 = some (sveQshlRevInstr true 64 0 (x 8) (x 9)) := by
  decide +kernel

def mkP (bits : List Nat) : PReg :=
  bits.foldl (fun p i => p.setBit i) PReg.zero

def zOfAux (bits : Nat) (vals : List UInt64) (i : Nat) (z : ZReg) : ZReg :=
  match vals with
  | [] => z
  | v :: rest => zOfAux bits rest (i + 1) (z.setLane bits i v)

def zOf (bits : Nat) (vals : List UInt64) : ZReg :=
  zOfAux bits vals 0 ZReg.zero

def revSatRun (zd zm : ZReg) (i : Instr) : State :=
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

def lanes4 (z : ZReg) : List UInt64 :=
  [z.getLane 32 0, z.getLane 32 1, z.getLane 32 2, z.getLane 32 3]

theorem sve_rev_round_shift_semantics :
    let zdr := zOf 32 [2, 0x11223344, 0xFFFFFFFE, 0x55]
    let zmr := zOf 32 [3, 0, 0xFFFFFFFD, 0]
    let sr := revSatRun zdr zmr
      (sveRshlRevInstr false 32 1 (x 3) (x 4))
    let ur := revSatRun zdr (zOf 32 [3, 0, 7, 0])
      (sveRshlRevInstr true 32 1 (x 3) (x 4))
    lanes4 (sr.sve.getZ (x 3)) =
      [0x0000000C, 0x11223344, 0xFFFFFFFF, 0x00000055] ∧
    lanes4 (ur.sve.getZ (x 3)) =
      [0x0000000C, 0x11223344, 0x00000002, 0x00000055] ∧
    sr.pc = 0x2004 := by
  native_decide

theorem sve_rev_saturating_shift_semantics :
    let zds := zOf 32 [30, 0x11, 0xFFFFFFFF, 0x55]
    let sq := revSatRun zds (zOf 32 [2, 0, 0xFFFFFFF0, 0])
      (sveQshlRevInstr false 32 1 (x 3) (x 4))
    let uq := revSatRun (zOf 32 [31, 0x11, 0xFFFFFFFF, 0x55])
      (zOf 32 [2, 0, 0xFFFFFFF0, 0])
      (sveQshlRevInstr true 32 1 (x 3) (x 4))
    lanes4 (sq.sve.getZ (x 3)) =
      [0x7FFFFFFF, 0x00000011, 0xFFFFFFF8, 0x00000055] ∧
    lanes4 (uq.sve.getZ (x 3)) =
      [0xFFFFFFFF, 0x00000011, 0x7FFFFFF8, 0x00000055] ∧
    sq.pc = 0x2004 := by
  native_decide

theorem sve_rev_sat_round_shift_semantics :
    let sq := revSatRun (zOf 32 [30, 0x11, 0xFFFFFFFE, 0x55])
      (zOf 32 [3, 0, 0xFFFFFFFD, 0])
      (sveQrshlRevInstr false 32 1 (x 3) (x 4))
    let uq := revSatRun (zOf 32 [31, 0x11, 0xFFFFFFFE, 0x55])
      (zOf 32 [2, 0, 7, 0])
      (sveQrshlRevInstr true 32 1 (x 3) (x 4))
    lanes4 (sq.sve.getZ (x 3)) =
      [0x7FFFFFFF, 0x00000011, 0xFFFFFFFF, 0x00000055] ∧
    lanes4 (uq.sve.getZ (x 3)) =
      [0xFFFFFFFF, 0x00000011, 0x00000002, 0x00000055] ∧
    sq.pc = 0x2004 := by
  native_decide
