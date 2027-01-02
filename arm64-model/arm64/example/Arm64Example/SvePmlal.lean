-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE2 PMLAL multi-vector polynomial multiply long and accumulate:
    encodings, decode/encode round trips, 128-bit carry-less products of
    even/odd 64-bit lanes accumulated into consecutive destination Z
    register pairs and multi-chunk VL handling. -/

def svePmlalInstr (zda zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.smeExt (.pmlal zda zn zm))))

theorem sve_pmlal_encodings :
    encode (svePmlalInstr (x 0) (x 2) (x 3)) = 0x4523FC40 ∧
    decode? 0x4523FC40 = some (svePmlalInstr (x 0) (x 2) (x 3)) ∧
    encode (svePmlalInstr (x 4) (x 6) (x 7)) = 0x4527FCC4 ∧
    decode? 0x4527FCC4 = some (svePmlalInstr (x 4) (x 6) (x 7)) ∧
    encode (svePmlalInstr (x 30) (x 31) (x 29)) = 0x453DFFFE ∧
    decode? 0x453DFFFE = some (svePmlalInstr (x 30) (x 31) (x 29)) := by
  decide +kernel

def zOfAux (bits : Nat) (vals : List UInt64) (i : Nat) (z : ZReg) : ZReg :=
  match vals with
  | [] => z
  | v :: rest => zOfAux bits rest (i + 1) (z.setLane bits i v)

def zOf (bits : Nat) (vals : List UInt64) : ZReg :=
  zOfAux bits vals 0 ZReg.zero

def pmlalRun (vl : Nat) (z1 z2 zn zm : ZReg) (i : Instr) : State :=
  let sve : SveState :=
    let s : SveState := { vl := vl }
    let s := s.setZ (x 2) z1
    let s := s.setZ (x 3) z2
    let s := s.setZ (x 5) zn
    let s := s.setZ (x 6) zm
    s
  let mem := Memory.write32 Memory.zero 0x2000 (encode i)
  let s0 : State := { pc := 0x2000, sve := sve, mem := mem }
  match step s0 with
  | .running s' => s'
  | _ => {}

theorem sve_pmlal_semantics :
    let r := pmlalRun 128
      (zOf 64 [0x10, 0x20])
      (zOf 64 [0x30, 0x40])
      (zOf 64 [0x8000000000000000, 3])
      (zOf 64 [0x8000000000000000, 3])
      (svePmlalInstr (x 2) (x 5) (x 6))
    (r.sve.getZ (x 2)).getWord 0 = 0x10 ∧
    (r.sve.getZ (x 2)).getWord 1 = 0x4000000000000020 ∧
    (r.sve.getZ (x 3)).getWord 0 = 0x35 ∧
    (r.sve.getZ (x 3)).getWord 1 = 0x40 ∧
    r.pc = 0x2004 := by
  native_decide

theorem sve_pmlal_vl256_semantics :
    let r := pmlalRun 256
      (zOf 64 [0x10, 0x20, 0x30, 0x40])
      (zOf 64 [0x50, 0x60, 0x70, 0x80])
      (zOf 64 [1, 2, 3, 4])
      (zOf 64 [1, 1, 1, 1])
      (svePmlalInstr (x 2) (x 5) (x 6))
    [ (r.sve.getZ (x 2)).getWord 0, (r.sve.getZ (x 2)).getWord 1,
      (r.sve.getZ (x 2)).getWord 2, (r.sve.getZ (x 2)).getWord 3 ] =
      [0x11, 0x20, 0x33, 0x40] ∧
    [ (r.sve.getZ (x 3)).getWord 0, (r.sve.getZ (x 3)).getWord 1,
      (r.sve.getZ (x 3)).getWord 2, (r.sve.getZ (x 3)).getWord 3 ] =
      [0x52, 0x60, 0x74, 0x80] ∧
    r.pc = 0x2004 := by
  native_decide
