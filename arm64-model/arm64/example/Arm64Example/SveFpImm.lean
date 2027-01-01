-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE predicated floating-point immediate family (FADD/FSUB/FMUL/FSUBR/
    FMAX/FMIN/FMAXNM/FMINNM) and the vector FSUBR reversed subtract:
    encodings, decode/encode round trips, immediate constant selection
    (0.5/1.0, 0.5/2.0, 0.0/1.0), merging predication and reversed operands. -/

def sveFpImmInstr (op : SveFpImmOp) (size : VecSize) (immOne : Bool)
    (pg : UInt32) (zd : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.sveFpPredImm op size immOne pg zd)))

def sveFpSubrInstr (size : VecSize) (pg : UInt32) (zd zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.sveFpSubr size pg zd zm)))

theorem sve_fp_imm_encodings :
    encode (sveFpImmInstr .fadd .h8 false 3 (x 2)) = 0x65588C02 ∧
    decode? 0x65588C02 = some (sveFpImmInstr .fadd .h8 false 3 (x 2)) ∧
    encode (sveFpImmInstr .fsub .s4 true 1 (x 5)) = 0x65998425 ∧
    decode? 0x65998425 = some (sveFpImmInstr .fsub .s4 true 1 (x 5)) ∧
    encode (sveFpImmInstr .fsubr .d2 false 7 (x 31)) = 0x65DB9C1F ∧
    decode? 0x65DB9C1F = some (sveFpImmInstr .fsubr .d2 false 7 (x 31)) ∧
    encode (sveFpImmInstr .fmul .s4 true 2 (x 9)) = 0x659A8829 ∧
    decode? 0x659A8829 = some (sveFpImmInstr .fmul .s4 true 2 (x 9)) ∧
    encode (sveFpImmInstr .fmaxnm .h8 true 4 (x 12)) = 0x655C902C ∧
    decode? 0x655C902C = some (sveFpImmInstr .fmaxnm .h8 true 4 (x 12)) ∧
    encode (sveFpImmInstr .fminnm .d2 false 5 (x 17)) = 0x65DD9411 ∧
    decode? 0x65DD9411 = some (sveFpImmInstr .fminnm .d2 false 5 (x 17)) ∧
    encode (sveFpImmInstr .fmax .s4 true 6 (x 21)) = 0x659E9835 ∧
    decode? 0x659E9835 = some (sveFpImmInstr .fmax .s4 true 6 (x 21)) ∧
    encode (sveFpImmInstr .fmin .s4 false 0 (x 30)) = 0x659F801E ∧
    decode? 0x659F801E = some (sveFpImmInstr .fmin .s4 false 0 (x 30)) := by
  decide +kernel

theorem sve_fp_subr_encodings :
    encode (sveFpSubrInstr .s4 5 (x 3) (x 9)) = 0x65839523 ∧
    decode? 0x65839523 = some (sveFpSubrInstr .s4 5 (x 3) (x 9)) ∧
    encode (sveFpSubrInstr .h8 7 (x 1) (x 30)) = 0x65439FC1 ∧
    decode? 0x65439FC1 = some (sveFpSubrInstr .h8 7 (x 1) (x 30)) ∧
    encode (sveFpSubrInstr .d2 0 (x 6) (x 31)) = 0x65C383E6 ∧
    decode? 0x65C383E6 = some (sveFpSubrInstr .d2 0 (x 6) (x 31)) := by
  decide +kernel

def mkP (bits : List Nat) : PReg :=
  bits.foldl (fun p i => p.setBit i) PReg.zero

def z32 (a b c d : UInt64) : ZReg :=
  let z : ZReg := ZReg.zero
  let z := z.setLane 32 0 a
  let z := z.setLane 32 1 b
  let z := z.setLane 32 2 c
  z.setLane 32 3 d

def sveFpImmRun (s : State) (i : Instr) : State :=
  let s0 := { s with pc := 0x2000, mem := Memory.write32 s.mem 0x2000 (encode i) }
  match step s0 with
  | .running s' => s'
  | _ => {}

def sveFpImmState (zd zm : ZReg) : State :=
  let sve : SveState :=
    let s : SveState := { vl := 128 }
    let s := s.setP 1 (mkP [0, 8])
    let s := s.setZ (x 3) zd
    let s := s.setZ (x 4) zm
    s
  { pc := 0x2000, sve := sve }

def zOne : ZReg := z32 0x3F800000 0x40000000 0x40800000 0x41000000
def zTwo : ZReg := z32 0x40400000 0x41200000 0x40A00000 0x40000000

theorem sve_fp_imm_semantics :
    let s := sveFpImmState zOne zTwo
    let run := sveFpImmRun s
    let a := run (sveFpImmInstr .fadd .s4 false 1 (x 3))
    let sb := run (sveFpImmInstr .fsub .s4 true 1 (x 3))
    let r := run (sveFpImmInstr .fsubr .s4 true 1 (x 3))
    let m := run (sveFpImmInstr .fmul .s4 true 1 (x 3))
    let ma := run (sveFpImmInstr .fmax .s4 true 1 (x 3))
    let mi := run (sveFpImmInstr .fmin .s4 false 1 (x 3))
    let lanes (z : ZReg) := [z.getLane 32 0, z.getLane 32 1,
      z.getLane 32 2, z.getLane 32 3]
    lanes (a.sve.getZ (x 3)) = [0x3FC00000, 0x40000000, 0x40900000, 0x41000000] ∧
    lanes (sb.sve.getZ (x 3)) = [0x00000000, 0x40000000, 0x40400000, 0x41000000] ∧
    lanes (r.sve.getZ (x 3)) = [0x00000000, 0x40000000, 0xC0400000, 0x41000000] ∧
    lanes (m.sve.getZ (x 3)) = [0x40000000, 0x40000000, 0x41000000, 0x41000000] ∧
    lanes (ma.sve.getZ (x 3)) = [0x3F800000, 0x40000000, 0x40800000, 0x41000000] ∧
    lanes (mi.sve.getZ (x 3)) = [0x00000000, 0x40000000, 0x00000000, 0x41000000] ∧
    a.pc = 0x2004 := by
  native_decide

theorem sve_fp_subr_vector_semantics :
    let s := sveFpImmState zOne zTwo
    let r := sveFpImmRun s (sveFpSubrInstr .s4 1 (x 3) (x 4))
    let z := r.sve.getZ (x 3)
    [z.getLane 32 0, z.getLane 32 1, z.getLane 32 2, z.getLane 32 3] =
      [0x40000000, 0x40000000, 0x3F800000, 0x41000000] ∧
    r.pc = 0x2004 := by
  native_decide
