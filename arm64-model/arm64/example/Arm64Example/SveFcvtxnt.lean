-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE2 FCVTXNT double-to-single round-to-odd conversion into the odd
    32-bit elements: merging and zeroing encodings, decode/encode round
    trips, even-element preservation, odd-half update/zeroing and partial
    predicates. -/

def sveFpCvtXntInstr (zeroing : Bool) (pg : UInt32)
    (zd zn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.sveFpCvtXnt zeroing pg zd zn)))

theorem sve_fcvtxnt_encodings :
    encode (sveFpCvtXntInstr false 1 (x 0) (x 1)) = 0x640AA420 ∧
    decode? 0x640AA420 = some (sveFpCvtXntInstr false 1 (x 0) (x 1)) ∧
    encode (sveFpCvtXntInstr false 2 (x 3) (x 4)) = 0x640AA883 ∧
    decode? 0x640AA883 = some (sveFpCvtXntInstr false 2 (x 3) (x 4)) ∧
    encode (sveFpCvtXntInstr false 7 (x 31) (x 30)) = 0x640ABFDF ∧
    decode? 0x640ABFDF = some (sveFpCvtXntInstr false 7 (x 31) (x 30)) := by
  decide +kernel

theorem sve_fcvtxnt_zeroing_encodings :
    encode (sveFpCvtXntInstr true 1 (x 0) (x 1)) = 0x6402A420 ∧
    decode? 0x6402A420 = some (sveFpCvtXntInstr true 1 (x 0) (x 1)) ∧
    encode (sveFpCvtXntInstr true 2 (x 3) (x 4)) = 0x6402A883 ∧
    decode? 0x6402A883 = some (sveFpCvtXntInstr true 2 (x 3) (x 4)) ∧
    encode (sveFpCvtXntInstr true 7 (x 31) (x 30)) = 0x6402BFDF ∧
    decode? 0x6402BFDF = some (sveFpCvtXntInstr true 7 (x 31) (x 30)) := by
  decide +kernel

def mkP (bits : List Nat) : PReg :=
  bits.foldl (fun p i => p.setBit i) PReg.zero

def zOfAux (bits : Nat) (vals : List UInt64) (i : Nat) (z : ZReg) : ZReg :=
  match vals with
  | [] => z
  | v :: rest => zOfAux bits rest (i + 1) (z.setLane bits i v)

def zOf (bits : Nat) (vals : List UInt64) : ZReg :=
  zOfAux bits vals 0 ZReg.zero

def fcvtxntRun (predBits : List Nat) (zd zn : ZReg)
    (i : Instr) : State :=
  let sve : SveState :=
    let s : SveState := { vl := 128 }
    let s := s.setP 1 (mkP predBits)
    let s := s.setZ (x 3) zd
    let s := s.setZ (x 4) zn
    s
  let mem := Memory.write32 Memory.zero 0x2000 (encode i)
  let s0 : State := { pc := 0x2000, sve := sve, mem := mem }
  match step s0 with
  | .running s' => s'
  | _ => {}

def lanes4 (z : ZReg) : List UInt64 :=
  [z.getLane 32 0, z.getLane 32 1, z.getLane 32 2, z.getLane 32 3]

theorem sve_fcvtxnt_semantics :
    let zd := zOf 32 [0x11111111, 0x22222222, 0x33333333, 0x44444444]
    let zn := zOf 64 [0x3FF0000000000000, 0x3FF0000008000000]
    let all := fcvtxntRun [0, 8] zd zn
      (sveFpCvtXntInstr false 1 (x 3) (x 4))
    let prt := fcvtxntRun [0] zd zn
      (sveFpCvtXntInstr false 1 (x 3) (x 4))
    let pzero := fcvtxntRun [0] zd zn
      (sveFpCvtXntInstr true 1 (x 3) (x 4))
    lanes4 (all.sve.getZ (x 3)) =
      [0x11111111, 0x3F800000, 0x33333333, 0x3F800001] ∧
    lanes4 (prt.sve.getZ (x 3)) =
      [0x11111111, 0x3F800000, 0x33333333, 0x44444444] ∧
    lanes4 (pzero.sve.getZ (x 3)) =
      [0x11111111, 0x3F800000, 0x33333333, 0] ∧
    all.pc = 0x2004 := by
  native_decide
