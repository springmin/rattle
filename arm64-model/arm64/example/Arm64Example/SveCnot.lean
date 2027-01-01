-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE CNOT predicated boolean inversion: merging and SVE2p2 zeroing
    encodings, decode/encode round trips, zero/non-zero to boolean inversion,
    merging destination preservation and zeroing inactive lanes. -/

def sveCnotInstr (merging : Bool) (bits pg : UInt32) (zd zn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.sveCnot merging bits pg zd zn)))

theorem sve_cnot_encodings :
    encode (sveCnotInstr true 8 1 (x 0) (x 2)) = 0x041BA440 ∧
    decode? 0x041BA440 = some (sveCnotInstr true 8 1 (x 0) (x 2)) ∧
    encode (sveCnotInstr true 16 1 (x 0) (x 2)) = 0x045BA440 ∧
    decode? 0x045BA440 = some (sveCnotInstr true 16 1 (x 0) (x 2)) ∧
    encode (sveCnotInstr true 32 4 (x 3) (x 5)) = 0x049BB0A3 ∧
    decode? 0x049BB0A3 = some (sveCnotInstr true 32 4 (x 3) (x 5)) ∧
    encode (sveCnotInstr true 64 4 (x 3) (x 5)) = 0x04DBB0A3 ∧
    decode? 0x04DBB0A3 = some (sveCnotInstr true 64 4 (x 3) (x 5)) ∧
    encode (sveCnotInstr false 8 1 (x 0) (x 2)) = 0x040BA440 ∧
    decode? 0x040BA440 = some (sveCnotInstr false 8 1 (x 0) (x 2)) ∧
    encode (sveCnotInstr false 32 4 (x 3) (x 5)) = 0x048BB0A3 ∧
    decode? 0x048BB0A3 = some (sveCnotInstr false 32 4 (x 3) (x 5)) := by
  decide +kernel

def mkP (bits : List Nat) : PReg :=
  bits.foldl (fun p i => p.setBit i) PReg.zero

def z32 (a b c d : UInt64) : ZReg :=
  let z : ZReg := ZReg.zero
  let z := z.setLane 32 0 a
  let z := z.setLane 32 1 b
  let z := z.setLane 32 2 c
  z.setLane 32 3 d

def sveCnotRun (s : State) (i : Instr) : State :=
  let s0 := { s with pc := 0x2000, mem := Memory.write32 s.mem 0x2000 (encode i) }
  match step s0 with
  | .running s' => s'
  | _ => {}

def sveCnotState : State :=
  let sve : SveState :=
    let s : SveState := { vl := 128 }
    let s := s.setP 1 (mkP [0, 8])
    let s := s.setZ (x 2) (z32 0 7 5 0)
    let s := s.setZ (x 3) (z32 0x10 0x20 0x30 0x40)
    s
  { pc := 0x2000, sve := sve }

theorem sve_cnot_semantics :
    let m := sveCnotRun sveCnotState (sveCnotInstr true 32 1 (x 3) (x 2))
    let z := sveCnotRun sveCnotState (sveCnotInstr false 32 1 (x 3) (x 2))
    let zr := m.sve.getZ (x 3)
    let zz := z.sve.getZ (x 3)
    [zr.getLane 32 0, zr.getLane 32 1, zr.getLane 32 2, zr.getLane 32 3] =
      [1, 0x20, 0, 0x40] ∧
    [zz.getLane 32 0, zz.getLane 32 1, zz.getLane 32 2, zz.getLane 32 3] =
      [1, 0, 0, 0] ∧
    m.sve.vl = 128 ∧
    m.pc = 0x2004 := by
  native_decide
