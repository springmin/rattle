-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE reversed variable shifts (ASRR/LSRR/LSLR), reversed integer divides
    (SDIVR/UDIVR) and ASRD arithmetic shift right for divide: encodings,
    decode/encode round trips, reversed operand roles, inactive lane
    preservation and rounding toward zero. -/

def sveAsrdInstr (bits pg : UInt32) (zd : Reg) (amount : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.sveAsrd bits pg zd amount)))

def sveVarShiftRevInstr (kind : SveShiftKind) (bits pg : UInt32)
    (zd zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.sveVarShiftRev kind bits pg zd zm)))

def sveDivRevInstr (unsigned : Bool) (bits pg : UInt32)
    (zd zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.sveDivRev unsigned bits pg zd zm)))

theorem sve_rev_arith_encodings :
    encode (sveAsrdInstr 8 1 (x 0) 1) = 0x040485E0 ∧
    decode? 0x040485E0 = some (sveAsrdInstr 8 1 (x 0) 1) ∧
    encode (sveAsrdInstr 8 1 (x 0) 8) = 0x04048500 ∧
    decode? 0x04048500 = some (sveAsrdInstr 8 1 (x 0) 8) ∧
    encode (sveAsrdInstr 16 5 (x 3) 7) = 0x04049723 ∧
    decode? 0x04049723 = some (sveAsrdInstr 16 5 (x 3) 7) ∧
    encode (sveAsrdInstr 32 1 (x 0) 3) = 0x044487A0 ∧
    decode? 0x044487A0 = some (sveAsrdInstr 32 1 (x 0) 3) ∧
    encode (sveAsrdInstr 64 7 (x 31) 64) = 0x04849C1F ∧
    decode? 0x04849C1F = some (sveAsrdInstr 64 7 (x 31) 64) := by
  decide +kernel

theorem sve_rev_shift_div_encodings :
    encode (sveVarShiftRevInstr .asr 32 1 (x 0) (x 1)) = 0x04948420 ∧
    decode? 0x04948420 = some (sveVarShiftRevInstr .asr 32 1 (x 0) (x 1)) ∧
    encode (sveVarShiftRevInstr .lsr 32 1 (x 0) (x 1)) = 0x04958420 ∧
    decode? 0x04958420 = some (sveVarShiftRevInstr .lsr 32 1 (x 0) (x 1)) ∧
    encode (sveVarShiftRevInstr .lsl 32 1 (x 0) (x 1)) = 0x04978420 ∧
    decode? 0x04978420 = some (sveVarShiftRevInstr .lsl 32 1 (x 0) (x 1)) ∧
    encode (sveVarShiftRevInstr .asr 16 3 (x 2) (x 4)) = 0x04548C82 ∧
    decode? 0x04548C82 = some (sveVarShiftRevInstr .asr 16 3 (x 2) (x 4)) ∧
    encode (sveVarShiftRevInstr .lsl 64 6 (x 5) (x 9)) = 0x04D79925 ∧
    decode? 0x04D79925 = some (sveVarShiftRevInstr .lsl 64 6 (x 5) (x 9)) ∧
    encode (sveDivRevInstr false 32 1 (x 0) (x 1)) = 0x04960420 ∧
    decode? 0x04960420 = some (sveDivRevInstr false 32 1 (x 0) (x 1)) ∧
    encode (sveDivRevInstr true 32 1 (x 0) (x 1)) = 0x04970420 ∧
    decode? 0x04970420 = some (sveDivRevInstr true 32 1 (x 0) (x 1)) ∧
    encode (sveDivRevInstr true 64 3 (x 2) (x 5)) = 0x04D70CA2 ∧
    decode? 0x04D70CA2 = some (sveDivRevInstr true 64 3 (x 2) (x 5)) := by
  decide +kernel

def mkP (bits : List Nat) : PReg :=
  bits.foldl (fun p i => p.setBit i) PReg.zero

def z32 (a b c d : UInt64) : ZReg :=
  let z : ZReg := ZReg.zero
  let z := z.setLane 32 0 a
  let z := z.setLane 32 1 b
  let z := z.setLane 32 2 c
  z.setLane 32 3 d

def sveRevState (zd zm : ZReg) : State :=
  let sve : SveState :=
    let s : SveState := { vl := 128 }
    let s := s.setP 1 (mkP [0, 8])
    let s := s.setZ (x 3) zd
    let s := s.setZ (x 4) zm
    s
  { pc := 0x2000, sve := sve }

def sveRevRun (s : State) (i : Instr) : State :=
  let s0 := { s with mem := Memory.write32 s.mem 0x2000 (encode i) }
  match step s0 with
  | .running s' => s'
  | _ => {}

def lanes4 (z : ZReg) : List UInt64 :=
  [z.getLane 32 0, z.getLane 32 1, z.getLane 32 2, z.getLane 32 3]

theorem sve_asrd_semantics :
    let s := sveRevState (z32 0xFFFFFFFD 7 0xFFFFFFFB 16) ZReg.zero
    let r1 := sveRevRun s (sveAsrdInstr 32 1 (x 3) 1)
    let r2 := sveRevRun s (sveAsrdInstr 32 1 (x 3) 32)
    lanes4 (r1.sve.getZ (x 3)) = [0xFFFFFFFF, 7, 0xFFFFFFFE, 16] ∧
    lanes4 (r2.sve.getZ (x 3)) = [0, 7, 0, 16] ∧
    r1.pc = 0x2004 := by
  native_decide

theorem sve_rev_shift_semantics :
    let lsl := sveRevRun (sveRevState (z32 3 0x55 8 0x77)
      (z32 1 0 0xABCD1234 0))
      (sveVarShiftRevInstr .lsl 32 1 (x 3) (x 4))
    let lsr := sveRevRun (sveRevState (z32 4 0x55 31 0x77)
      (z32 0x80000000 0 0xFFFFFFFF 0))
      (sveVarShiftRevInstr .lsr 32 1 (x 3) (x 4))
    let asr := sveRevRun (sveRevState (z32 2 0x55 31 0x77)
      (z32 0xFFFFFFF0 0 0x80000000 0))
      (sveVarShiftRevInstr .asr 32 1 (x 3) (x 4))
    lanes4 (lsl.sve.getZ (x 3)) = [8, 0x55, 0xCD123400, 0x77] ∧
    lanes4 (lsr.sve.getZ (x 3)) = [0x08000000, 0x55, 1, 0x77] ∧
    lanes4 (asr.sve.getZ (x 3)) = [0xFFFFFFFC, 0x55, 0xFFFFFFFF, 0x77] ∧
    lsl.pc = 0x2004 := by
  native_decide

theorem sve_rev_shift_clamp_semantics :
    let lsl := sveRevRun (sveRevState (z32 32 0x55 100 0x77)
      (z32 0xFFFFFFFF 0 1 0))
      (sveVarShiftRevInstr .lsl 32 1 (x 3) (x 4))
    let asr := sveRevRun (sveRevState (z32 32 0x55 100 0x77)
      (z32 0x7FFFFFFF 0 0x80000000 0))
      (sveVarShiftRevInstr .asr 32 1 (x 3) (x 4))
    lanes4 (lsl.sve.getZ (x 3)) = [0, 0x55, 0, 0x77] ∧
    lanes4 (asr.sve.getZ (x 3)) = [0, 0x55, 0xFFFFFFFF, 0x77] := by
  native_decide

theorem sve_rev_div_semantics :
    let ud := sveRevRun (sveRevState (z32 2 0x55 5 0x77)
      (z32 17 0 100 0))
      (sveDivRevInstr true 32 1 (x 3) (x 4))
    let sd := sveRevRun (sveRevState
      (z32 2 0x55 0xFFFFFFFB 0x77)
      (z32 0xFFFFFFEF 0 100 0))
      (sveDivRevInstr false 32 1 (x 3) (x 4))
    let dz := sveRevRun (sveRevState (z32 0 0x55 5 0x77)
      (z32 17 0 100 0))
      (sveDivRevInstr true 32 1 (x 3) (x 4))
    lanes4 (ud.sve.getZ (x 3)) = [8, 0x55, 20, 0x77] ∧
    lanes4 (sd.sve.getZ (x 3)) = [0xFFFFFFF8, 0x55, 0xFFFFFFEC, 0x77] ∧
    lanes4 (dz.sve.getZ (x 3)) = [0, 0x55, 20, 0x77] ∧
    ud.pc = 0x2004 := by
  native_decide
