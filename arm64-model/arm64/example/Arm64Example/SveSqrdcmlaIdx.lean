-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE2 SQRDCMLAH (indexed) saturating rounding doubling complex integer
    multiply-add high: encodings, decode/encode round trips, segment-indexed
    source selection, doubled product rounding and signed saturation. -/

def sveSqrdcmlaIdxInstr (bits index rot : UInt32) (zda zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.sveSqrdcmlaIdx bits index rot zda zn zm)))

theorem sve_sqrdcmla_idx_encodings :
    encode (sveSqrdcmlaIdxInstr 16 3 2 (x 0) (x 1) (x 2)) = 0x44BA7820 ∧
    decode? 0x44BA7820 = some (sveSqrdcmlaIdxInstr 16 3 2 (x 0) (x 1) (x 2)) ∧
    encode (sveSqrdcmlaIdxInstr 32 0 0 (x 0) (x 1) (x 2)) = 0x44E27020 ∧
    decode? 0x44E27020 = some (sveSqrdcmlaIdxInstr 32 0 0 (x 0) (x 1) (x 2)) ∧
    encode (sveSqrdcmlaIdxInstr 32 1 1 (x 0) (x 1) (x 2)) = 0x44F27420 ∧
    decode? 0x44F27420 = some (sveSqrdcmlaIdxInstr 32 1 1 (x 0) (x 1) (x 2)) := by
  decide +kernel

def zOfAux (bits : Nat) (vals : List UInt64) (i : Nat) (z : ZReg) : ZReg :=
  match vals with
  | [] => z
  | v :: rest => zOfAux bits rest (i + 1) (z.setLane bits i v)

def zOf (bits : Nat) (vals : List UInt64) : ZReg :=
  zOfAux bits vals 0 ZReg.zero

def sveSqRun (zda zn zm : ZReg) (i : Instr) : State :=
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

def z16Lanes (z : ZReg) : List UInt64 :=
  (List.range 8).map fun i => z.getLane 16 i

theorem sve_sqrdcmla_idx_rounding_semantics :
    let zda := zOf 16 [10, 20, 30, 40, 50, 60, 70, 80]
    let zn := zOf 16 [200, 0, 30000, 0, 0xFF38, 0, 0x8AD0, 0]
    let zm := zOf 16 [0, 0, 100, 50, 0, 0, 0, 0]
    let r := sveSqRun zda zn zm (sveSqrdcmlaIdxInstr 16 1 0 (x 3) (x 4) (x 5))
    z16Lanes (r.sve.getZ (x 3)) =
      [0x000B, 0x0014, 0x007A, 0x0056, 0x0031, 0x003C, 0xFFEA, 0x0022] ∧
    r.pc = 0x2004 := by
  native_decide

theorem sve_sqrdcmla_idx_saturation_semantics :
    let zda := zOf 16 [0x7FFF, 0x8000, 0x8000, 0x7FFF, 0, 0, 0, 0]
    let zn := zOf 16 [0x7FFF, 0, 0x8000, 0, 0, 0, 0, 0]
    let zm := zOf 16 [0x7FFF, 0x8001, 0, 0, 0, 0, 0, 0]
    let r0 := sveSqRun zda zn zm
      (sveSqrdcmlaIdxInstr 16 0 0 (x 3) (x 4) (x 5))
    let r2 := sveSqRun zda zn zm
      (sveSqrdcmlaIdxInstr 16 0 2 (x 3) (x 4) (x 5))
    z16Lanes (r0.sve.getZ (x 3)) =
      [0x7FFF, 0x8000, 0x8000, 0x7FFF, 0, 0, 0, 0] ∧
    z16Lanes (r2.sve.getZ (x 3)) =
      [0x0001, 0xFFFE, 0xFFFF, 0x0000, 0, 0, 0, 0] := by
  native_decide
