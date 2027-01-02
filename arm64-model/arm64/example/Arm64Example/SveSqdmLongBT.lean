-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE2 SQDMLALBT/SQDMLSLBT signed saturating doubling complex-independent
    multiply-add/subtract with bottom first source and top second source:
    encodings, decode/encode round trips, product saturation, accumulation
    saturation and subtract form. -/

def sveSqdmLongBTInstr (subtract : Bool) (bits : UInt32)
    (zda zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.sveSqdmLongBT subtract bits zda zn zm)))

theorem sve_sqdm_long_bt_encodings :
    encode (sveSqdmLongBTInstr false 32 (x 0) (x 1) (x 2)) = 0x44820820 ∧
    decode? 0x44820820 = some (sveSqdmLongBTInstr false 32 (x 0) (x 1) (x 2)) ∧
    encode (sveSqdmLongBTInstr true 64 (x 0) (x 1) (x 2)) = 0x44C20C20 ∧
    decode? 0x44C20C20 = some (sveSqdmLongBTInstr true 64 (x 0) (x 1) (x 2)) ∧
    encode (sveSqdmLongBTInstr false 16 (x 3) (x 4) (x 5)) = 0x44450883 ∧
    decode? 0x44450883 = some (sveSqdmLongBTInstr false 16 (x 3) (x 4) (x 5)) ∧
    encode (sveSqdmLongBTInstr true 64 (x 31) (x 30) (x 29)) = 0x44DD0FDF ∧
    decode? 0x44DD0FDF = some (sveSqdmLongBTInstr true 64 (x 31) (x 30) (x 29)) := by
  decide +kernel

def zOfAux (bits : Nat) (vals : List UInt64) (i : Nat) (z : ZReg) : ZReg :=
  match vals with
  | [] => z
  | v :: rest => zOfAux bits rest (i + 1) (z.setLane bits i v)

def zOf (bits : Nat) (vals : List UInt64) : ZReg :=
  zOfAux bits vals 0 ZReg.zero

def sqdmBTState (zda zn zm : ZReg) (i : Instr) : State :=
  let sve : SveState :=
    let s : SveState := { vl := 128 }
    let s := s.setZ (x 3) zda
    let s := s.setZ (x 4) zn
    let s := s.setZ (x 5) zm
    s
  let mem := Memory.write32 Memory.zero 0x2000 (encode i)
  let s0 : State := { pc := 0x2000, sve := sve, mem := mem }
  match step s0 with
  | .running s' => s'
  | _ => {}

def lanes4 (z : ZReg) : List UInt64 :=
  [z.getLane 32 0, z.getLane 32 1, z.getLane 32 2, z.getLane 32 3]

theorem sve_sqdm_long_bt_semantics :
    let zda := zOf 32 [100, 10, 0x80000000, 0x7FFFFFFF]
    let zn := zOf 16 [3, 99, 0x8000, 99, 30000, 99, 0xFFFC, 99]
    let zm := zOf 16 [88, 2, 88, 0x8000, 88, 0xB1E0, 88, 5]
    let add := sqdmBTState zda zn zm
      (sveSqdmLongBTInstr false 32 (x 3) (x 4) (x 5))
    let sub := sqdmBTState zda zn zm
      (sveSqdmLongBTInstr true 32 (x 3) (x 4) (x 5))
    lanes4 (add.sve.getZ (x 3)) =
      [0x00000070, 0x7FFFFFFF, 0x80000000, 0x7FFFFFD7] ∧
    lanes4 (sub.sve.getZ (x 3)) =
      [0x00000058, 0x8000000B, 0xC7868C00, 0x7FFFFFFF] ∧
    add.pc = 0x2004 := by
  native_decide
