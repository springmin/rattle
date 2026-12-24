-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD vector RBIT for 8B and 16B lanes. -/

def advRbit (size : VecSize) (rd rn : Reg) : Instr :=
  .vUnary size .rbit rd rn

def rbitEncodingSamples : List (Instr × UInt32) :=
  [ (advRbit .b8 (x 0) (x 1), 0x2E605820)
  , (advRbit .b16 (x 0) (x 1), 0x6E605820)
  ]

theorem adv_rbit_encodings :
    rbitEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

def rbitFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def rbitRun (fp : FpState) (instr : Instr) : FpState :=
  let s0 : State := { pc := 0x1000, fp := fp }
  match exec s0 instr with
  | .running s' => s'.fp
  | _ => {}

def rbitState : FpState :=
  rbitFp [
    (1, { lo := 0x8040201008040201, hi := 0xCC33F00FA55A00FF }),
    (8, { lo := 0xFFFFFFFFFFFFFFFF, hi := 0xFFFFFFFFFFFFFFFF })
  ]

theorem adv_rbit_execution :
    let s1 := rbitRun rbitState (advRbit .b8 (x 20) (x 1))
    let s2 := rbitRun rbitState (advRbit .b16 (x 21) (x 1))
    s1.getV (x 20) = { lo := 0x0102040810204080, hi := 0 } ∧
    s2.getV (x 21) = { lo := 0x0102040810204080, hi := 0x33CC0FF0A55A00FF } := by
  native_decide
