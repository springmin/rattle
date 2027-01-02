-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE2 saturating scalar/vector increments and decrements by predicate
    constraint element count times immediate multiplier:
    SQINC/SQDEC/UQINC/UQDEC scalar 32/64-bit and vector forms. -/

def sveSatIncDecScalarInstr (unsigned isDec : Bool) (bits : UInt32)
    (sf64 : Bool) (rd : Reg) (imm4 pattern : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.sveSatIncDecScalar unsigned isDec bits sf64
    rd imm4 pattern)))

def sveSatIncDecVecInstr (unsigned isDec : Bool) (bits : UInt32)
    (zd : Reg) (imm4 pattern : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.sveSatIncDecVec unsigned isDec bits zd
    imm4 pattern)))

theorem sve_sat_incdec_scalar_encodings :
    encode (sveSatIncDecScalarInstr false false 8 true (x 0) 2 0) =
      0x0432F000 ∧
    decode? 0x0432F000 =
      some (sveSatIncDecScalarInstr false false 8 true (x 0) 2 0) ∧
    encode (sveSatIncDecScalarInstr false true 8 true (x 0) 2 0) =
      0x0432F800 ∧
    decode? 0x0432F800 =
      some (sveSatIncDecScalarInstr false true 8 true (x 0) 2 0) ∧
    encode (sveSatIncDecScalarInstr true false 8 true (x 0) 2 0) =
      0x0432F400 ∧
    decode? 0x0432F400 =
      some (sveSatIncDecScalarInstr true false 8 true (x 0) 2 0) ∧
    encode (sveSatIncDecScalarInstr true true 64 true (x 2) 3 0) =
      0x04F3FC02 ∧
    decode? 0x04F3FC02 =
      some (sveSatIncDecScalarInstr true true 64 true (x 2) 3 0) ∧
    encode (sveSatIncDecScalarInstr false true 8 false (x 6) 2 0) =
      0x0422F806 ∧
    decode? 0x0422F806 =
      some (sveSatIncDecScalarInstr false true 8 false (x 6) 2 0) := by
  decide +kernel

theorem sve_sat_incdec_vec_encodings :
    encode (sveSatIncDecVecInstr false false 16 (x 0) 2 0) = 0x0462C000 ∧
    decode? 0x0462C000 =
      some (sveSatIncDecVecInstr false false 16 (x 0) 2 0) ∧
    encode (sveSatIncDecVecInstr false false 32 (x 0) 2 0) = 0x04A2C000 ∧
    decode? 0x04A2C000 =
      some (sveSatIncDecVecInstr false false 32 (x 0) 2 0) ∧
    encode (sveSatIncDecVecInstr false false 64 (x 0) 2 0) = 0x04E2C000 ∧
    decode? 0x04E2C000 =
      some (sveSatIncDecVecInstr false false 64 (x 0) 2 0) ∧
    encode (sveSatIncDecVecInstr true false 64 (x 0) 2 0) = 0x04E2C400 ∧
    decode? 0x04E2C400 =
      some (sveSatIncDecVecInstr true false 64 (x 0) 2 0) ∧
    encode (sveSatIncDecVecInstr false true 64 (x 0) 2 0) = 0x04E2C800 ∧
    decode? 0x04E2C800 =
      some (sveSatIncDecVecInstr false true 64 (x 0) 2 0) ∧
    encode (sveSatIncDecVecInstr true true 64 (x 0) 2 0) = 0x04E2CC00 ∧
    decode? 0x04E2CC00 =
      some (sveSatIncDecVecInstr true true 64 (x 0) 2 0) := by
  decide +kernel

def zOfAux (bits : Nat) (vals : List UInt64) (i : Nat) (z : ZReg) : ZReg :=
  match vals with
  | [] => z
  | v :: rest => zOfAux bits rest (i + 1) (z.setLane bits i v)

def zOf (bits : Nat) (vals : List UInt64) : ZReg :=
  zOfAux bits vals 0 ZReg.zero

def satScalarRun (rd : Reg) (old : UInt64) (i : Instr) : State :=
  let mem := Memory.write32 Memory.zero 0x2000 (encode i)
  let s0 : State := { pc := 0x2000, sve := { vl := 128 }, mem := mem }
  let s0 := s0.setReg rd old
  match step s0 with
  | .running s' => s'
  | _ => {}

def satVecRun (zd : ZReg) (i : Instr) : State :=
  let sve : SveState :=
    let s : SveState := { vl := 128 }
    s.setZ (x 3) zd
  let mem := Memory.write32 Memory.zero 0x2000 (encode i)
  let s0 : State := { pc := 0x2000, sve := sve, mem := mem }
  match step s0 with
  | .running s' => s'
  | _ => {}

theorem sve_sat_incdec_scalar_semantics :
    let inc := satScalarRun (x 3) 0xFFFFFFFFFFFFFFF0
      (sveSatIncDecScalarInstr false false 8 true (x 3) 1 31)
    let sat := satScalarRun (x 3) 0x7FFFFFFFFFFFFFFF
      (sveSatIncDecScalarInstr false false 8 true (x 3) 1 31)
    let dec := satScalarRun (x 3) 0
      (sveSatIncDecScalarInstr false true 8 true (x 3) 1 31)
    let zd := satScalarRun (x 3) 10
      (sveSatIncDecScalarInstr true true 8 true (x 3) 1 31)
    let zu := satScalarRun (x 3) 0xFFFFFFFFFFFFFFF0
      (sveSatIncDecScalarInstr true false 8 true (x 3) 1 31)
    let s32 := satScalarRun (x 3) 0x12345678FFFFFFF0
      (sveSatIncDecScalarInstr false true 8 false (x 3) 1 31)
    let u32 := satScalarRun (x 3) 0xABCD1234FFFFFFF0
      (sveSatIncDecScalarInstr true false 8 false (x 3) 1 31)
    let pat := satScalarRun (x 3) 1
      (sveSatIncDecScalarInstr false false 8 true (x 3) 0 4)
    inc.getReg (x 3) = 0x10 ∧
    sat.getReg (x 3) = 0x7FFFFFFFFFFFFFFF ∧
    dec.getReg (x 3) = 0xFFFFFFFFFFFFFFE0 ∧
    zd.getReg (x 3) = 0 ∧
    zu.getReg (x 3) = 0xFFFFFFFFFFFFFFFF ∧
    s32.getReg (x 3) = 0xFFFFFFFFFFFFFFD0 ∧
    u32.getReg (x 3) = 0x00000000FFFFFFFF ∧
    pat.getReg (x 3) = 5 ∧
    inc.pc = 0x2004 := by
  native_decide

def lanesOf (bits : Nat) (z : ZReg) : List UInt64 :=
  (List.range (128 / bits)).map fun i => z.getLane bits i

theorem sve_sat_incdec_vec_semantics :
    let inc := satVecRun
      (zOf 64 [0xFFFFFFFFFFFFFFFC, 0x7FFFFFFFFFFFFFFE])
      (sveSatIncDecVecInstr false false 64 (x 3) 3 31)
    let uinc := satVecRun
      (zOf 64 [0xFFFFFFFFFFFFFFFA, 0x7FFFFFFFFFFFFFFE])
      (sveSatIncDecVecInstr true false 64 (x 3) 3 31)
    let dec := satVecRun
      (zOf 32 [0x80000000, 10, 0, 0xFFFFFFFF])
      (sveSatIncDecVecInstr false true 32 (x 3) 1 31)
    lanesOf 64 (inc.sve.getZ (x 3)) =
      [0x0000000000000004, 0x7FFFFFFFFFFFFFFF] ∧
    lanesOf 64 (uinc.sve.getZ (x 3)) =
      [0xFFFFFFFFFFFFFFFF, 0x8000000000000006] ∧
    lanesOf 32 (dec.sve.getZ (x 3)) =
      [0x80000000, 0x00000002, 0xFFFFFFF8, 0xFFFFFFF7] ∧
    inc.pc = 0x2004 := by
  native_decide
