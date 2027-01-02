-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE non-saturating vector increment/decrement by predicate count
    (INCD/INCH/INCW and DECD/DECH/DECW): encodings, decode/encode round
    trips, pattern and MUL immediate scaling, H/S/D wrapping and B
    rejection. -/

def sivInstr (isDec : Bool) (bits : UInt32) (zd : Reg)
    (pattern imm4 : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.smeExt (.sveCountVec isDec bits zd pattern imm4))))

theorem sve_incdec_vec_encodings :
    encode (sivInstr false 64 (x 0) 31 0) = 0x04F0C3E0 ∧
    decode? 0x04F0C3E0 = some (sivInstr false 64 (x 0) 31 0) ∧
    encode (sivInstr false 16 (x 1) 31 0) = 0x0470C3E1 ∧
    decode? 0x0470C3E1 = some (sivInstr false 16 (x 1) 31 0) ∧
    encode (sivInstr false 32 (x 2) 31 0) = 0x04B0C3E2 ∧
    decode? 0x04B0C3E2 = some (sivInstr false 32 (x 2) 31 0) ∧
    encode (sivInstr true 64 (x 3) 31 0) = 0x04F0C7E3 ∧
    decode? 0x04F0C7E3 = some (sivInstr true 64 (x 3) 31 0) ∧
    encode (sivInstr true 16 (x 4) 31 0) = 0x0470C7E4 ∧
    decode? 0x0470C7E4 = some (sivInstr true 16 (x 4) 31 0) ∧
    encode (sivInstr true 32 (x 5) 31 0) = 0x04B0C7E5 ∧
    decode? 0x04B0C7E5 = some (sivInstr true 32 (x 5) 31 0) ∧
    encode (sivInstr false 16 (x 6) 5 2) = 0x0472C0A6 ∧
    decode? 0x0472C0A6 = some (sivInstr false 16 (x 6) 5 2) ∧
    encode (sivInstr false 8 (x 0) 1 0) = 0 := by
  decide +kernel

def sivZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def sivLanes (bits : Nat) (z : ZReg) (n : Nat) : List UInt64 :=
  List.ofFn (fun i : Fin n => z.getLane bits i.val)

def sivRun (vl : Nat) (zd : ZReg) (i : Instr) : State :=
  let sve : SveState :=
    let s := ({ vl := vl } : SveState)
    s.setZ (x 0) zd
  let mem := Memory.write32 Memory.zero 0x2000 (encode i)
  let s0 : State := { pc := 0x2000, sve := sve, mem := mem }
  match step s0 with
  | .running s' => s'
  | _ => {}

theorem sve_incdec_vec_semantics :
    let d := sivZVec 64 [10, 0xFFFFFFFFFFFFFFFF]
    let di := sivRun 128 d (sivInstr false 64 (x 0) 31 0)
    let dd := sivRun 128 d (sivInstr true 64 (x 0) 31 0)
    let h := sivZVec 16 [100, 200, 300, 400, 500, 600, 700, 800]
    let hi := sivRun 128 h (sivInstr false 16 (x 0) 1 2)
    let hd := sivRun 128 h (sivInstr true 16 (x 0) 1 2)
    di.pc = 0x2004 ∧
    sivLanes 64 (di.sve.getZ (x 0)) 2 = [12, 1] ∧
    sivLanes 64 (dd.sve.getZ (x 0)) 2 = [8, 0xFFFFFFFFFFFFFFFD] ∧
    sivLanes 16 (hi.sve.getZ (x 0)) 8 =
      [103, 203, 303, 403, 503, 603, 703, 803] ∧
    sivLanes 16 (hd.sve.getZ (x 0)) 8 =
      [97, 197, 297, 397, 497, 597, 697, 797] := by
  native_decide
