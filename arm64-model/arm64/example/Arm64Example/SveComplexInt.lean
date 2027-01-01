-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE2 complex integer CMLA (vectors/indexed) and CDOT (vectors/indexed):
    encodings, decode/encode round trips, complex rotation immediate
    selection, segment indexing for indexed forms, signed widening dot
    products and signed accumulation. -/

def sveCmlaIdxInstr (bits index rot : UInt32) (zda zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.sveCmlaIdx bits index rot zda zn zm)))

def sveCdotInstr (bits rot : UInt32) (zda zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.sveCdot bits rot zda zn zm)))

def sveCdotIdxInstr (bits index rot : UInt32) (zda zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.sveCdotIdx bits index rot zda zn zm)))

theorem sve_cdot_encodings :
    encode (sveCdotInstr 32 3 (x 0) (x 1) (x 2)) = 0x44821C20 ∧
    decode? 0x44821C20 = some (sveCdotInstr 32 3 (x 0) (x 1) (x 2)) ∧
    encode (sveCdotInstr 64 2 (x 0) (x 1) (x 2)) = 0x44C21820 ∧
    decode? 0x44C21820 = some (sveCdotInstr 64 2 (x 0) (x 1) (x 2)) := by
  decide +kernel

theorem sve_complex_int_indexed_encodings :
    encode (sveCmlaIdxInstr 16 3 1 (x 0) (x 1) (x 2)) = 0x44BA6420 ∧
    decode? 0x44BA6420 = some (sveCmlaIdxInstr 16 3 1 (x 0) (x 1) (x 2)) ∧
    encode (sveCmlaIdxInstr 32 1 1 (x 3) (x 4) (x 5)) = 0x44F56483 ∧
    decode? 0x44F56483 = some (sveCmlaIdxInstr 32 1 1 (x 3) (x 4) (x 5)) ∧
    encode (sveCdotIdxInstr 32 3 1 (x 3) (x 4) (x 5)) = 0x44BD4483 ∧
    decode? 0x44BD4483 = some (sveCdotIdxInstr 32 3 1 (x 3) (x 4) (x 5)) ∧
    encode (sveCdotIdxInstr 64 1 3 (x 0) (x 1) (x 2)) = 0x44F24C20 ∧
    decode? 0x44F24C20 = some (sveCdotIdxInstr 64 1 3 (x 0) (x 1) (x 2)) := by
  decide +kernel

def zOfAux (bits : Nat) (vals : List UInt64) (i : Nat) (z : ZReg) : ZReg :=
  match vals with
  | [] => z
  | v :: rest => zOfAux bits rest (i + 1) (z.setLane bits i v)

def zOf (bits : Nat) (vals : List UInt64) : ZReg :=
  zOfAux bits vals 0 ZReg.zero

def sveCpxRun (zda zn zm : ZReg) (i : Instr) : State :=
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

theorem sve_cmla_indexed_semantics :
    let zda := zOf 16 [10, 20, 30, 40, 50, 60, 70, 80]
    let zn := zOf 16 [2, 99, 3, 99, 4, 99, 5, 99]
    let zm := zOf 16 [0, 0, 7, 11, 0, 0, 0, 0]
    let r := sveCpxRun zda zn zm (sveCmlaIdxInstr 16 1 0 (x 3) (x 4) (x 5))
    [ (r.sve.getZ (x 3)).getLane 16 0, (r.sve.getZ (x 3)).getLane 16 1,
      (r.sve.getZ (x 3)).getLane 16 2, (r.sve.getZ (x 3)).getLane 16 3,
      (r.sve.getZ (x 3)).getLane 16 4, (r.sve.getZ (x 3)).getLane 16 5,
      (r.sve.getZ (x 3)).getLane 16 6, (r.sve.getZ (x 3)).getLane 16 7 ] =
      [24, 42, 51, 73, 78, 104, 105, 135] ∧
    r.pc = 0x2004 := by
  native_decide

theorem sve_cdot_vector_semantics :
    let zda32 := zOf 32 [100, 200, 300, 400]
    let znb := zOf 8 [2, 3, 4, 5, 2, 3, 4, 5, 2, 3, 4, 5, 2, 3, 4, 5]
    let zmb := zOf 8 [7, 11, 13, 17, 7, 11, 13, 17, 7, 11, 13, 17, 7, 11, 13, 17]
    let r0 := sveCpxRun zda32 znb zmb (sveCdotInstr 32 0 (x 3) (x 4) (x 5))
    let r90 := sveCpxRun zda32 znb zmb (sveCdotInstr 32 1 (x 3) (x 4) (x 5))
    let zda64 := zOf 64 [100, 200]
    let znh := zOf 16 [2, 0xFFFF, 4, 5, 2, 0xFFFF, 4, 5]
    let zmh := zOf 16 [7, 11, 0xFFF3, 17, 7, 11, 0xFFF3, 17]
    let r64 := sveCpxRun zda64 znh zmh (sveCdotInstr 64 0 (x 3) (x 4) (x 5))
    [ (r0.sve.getZ (x 3)).getLane 32 0, (r0.sve.getZ (x 3)).getLane 32 1,
      (r0.sve.getZ (x 3)).getLane 32 2, (r0.sve.getZ (x 3)).getLane 32 3 ] =
      [48, 148, 248, 348] ∧
    [ (r90.sve.getZ (x 3)).getLane 32 0, (r90.sve.getZ (x 3)).getLane 32 1,
      (r90.sve.getZ (x 3)).getLane 32 2, (r90.sve.getZ (x 3)).getLane 32 3 ] =
      [276, 376, 476, 576] ∧
    [ (r64.sve.getZ (x 3)).getLane 64 0,
      (r64.sve.getZ (x 3)).getLane 64 1 ] =
      [0xFFFFFFFFFFFFFFF4, 88] ∧
    r0.pc = 0x2004 := by
  native_decide

theorem sve_cdot_indexed_semantics :
    let zda := zOf 32 [100, 200, 300, 400]
    let znb := zOf 8 [2, 3, 4, 5, 2, 3, 4, 5, 2, 3, 4, 5, 2, 3, 4, 5]
    let zmb := zOf 8 [0, 0, 0, 0, 0, 0, 0, 0, 7, 11, 13, 17, 0, 0, 0, 0]
    let r := sveCpxRun zda znb zmb (sveCdotIdxInstr 32 2 0 (x 3) (x 4) (x 5))
    [ (r.sve.getZ (x 3)).getLane 32 0, (r.sve.getZ (x 3)).getLane 32 1,
      (r.sve.getZ (x 3)).getLane 32 2, (r.sve.getZ (x 3)).getLane 32 3 ] =
      [48, 148, 248, 348] ∧
    r.pc = 0x2004 := by
  native_decide
