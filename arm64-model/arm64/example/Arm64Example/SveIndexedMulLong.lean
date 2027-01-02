-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE2 indexed widening multiply-accumulate/subtract SMLALB/T, SMLSLB/T,
    UMLALB/T, UMLSLB/T, SQDMLALB/T, SQDMLSLB/T and indexed SQRDMLAH/SH:
    encodings, decode/encode round trips, indexed source selection,
    signed/unsigned product accumulation and saturating forms. -/

def mlalIdxInstr (u s t : Bool) (bits : UInt32) (zda zn zm : Reg)
    (index : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.smeExt (.mlalIdx u s t bits zda zn zm index))))

def sqdmlalIdxInstr (s t : Bool) (bits : UInt32) (zda zn zm : Reg)
    (index : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.smeExt (.sqdmlalIdx s t bits zda zn zm index))))

def sqrdmlIdxInstr (s : Bool) (bits : UInt32) (zda zn zm : Reg)
    (index : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.smeExt (.sqrdmlIdx s bits zda zn zm index))))

theorem sve_indexed_mlal_encodings :
    encode (mlalIdxInstr false false false 32 (x 0) (x 1) (x 2) 3) =
      0x44AA8820 ∧
    decode? 0x44AA8820 =
      some (mlalIdxInstr false false false 32 (x 0) (x 1) (x 2) 3) ∧
    encode (mlalIdxInstr false false true 64 (x 0) (x 1) (x 2) 1) =
      0x44E28C20 ∧
    decode? 0x44E28C20 =
      some (mlalIdxInstr false false true 64 (x 0) (x 1) (x 2) 1) ∧
    encode (mlalIdxInstr false true false 32 (x 0) (x 1) (x 2) 3) =
      0x44AAA820 ∧
    decode? 0x44AAA820 =
      some (mlalIdxInstr false true false 32 (x 0) (x 1) (x 2) 3) ∧
    encode (mlalIdxInstr true false false 32 (x 0) (x 1) (x 2) 3) =
      0x44AA9820 ∧
    decode? 0x44AA9820 =
      some (mlalIdxInstr true false false 32 (x 0) (x 1) (x 2) 3) := by
  decide +kernel

theorem sve_indexed_sqdmlal_encodings :
    encode (sqdmlalIdxInstr false false 32 (x 0) (x 1) (x 2) 3) =
      0x44AA2820 ∧
    decode? 0x44AA2820 =
      some (sqdmlalIdxInstr false false 32 (x 0) (x 1) (x 2) 3) ∧
    encode (sqdmlalIdxInstr false true 64 (x 0) (x 1) (x 2) 1) =
      0x44E22C20 ∧
    decode? 0x44E22C20 =
      some (sqdmlalIdxInstr false true 64 (x 0) (x 1) (x 2) 1) ∧
    encode (sqdmlalIdxInstr true false 32 (x 0) (x 1) (x 2) 3) =
      0x44AA3820 ∧
    decode? 0x44AA3820 =
      some (sqdmlalIdxInstr true false 32 (x 0) (x 1) (x 2) 3) := by
  decide +kernel

theorem sve_indexed_sqrdml_encodings :
    encode (sqrdmlIdxInstr false 16 (x 0) (x 1) (x 2) 3) = 0x443A1020 ∧
    decode? 0x443A1020 =
      some (sqrdmlIdxInstr false 16 (x 0) (x 1) (x 2) 3) ∧
    encode (sqrdmlIdxInstr false 32 (x 0) (x 1) (x 2) 1) = 0x44AA1020 ∧
    decode? 0x44AA1020 =
      some (sqrdmlIdxInstr false 32 (x 0) (x 1) (x 2) 1) ∧
    encode (sqrdmlIdxInstr true 64 (x 0) (x 1) (x 2) 1) = 0x44F21420 ∧
    decode? 0x44F21420 =
      some (sqrdmlIdxInstr true 64 (x 0) (x 1) (x 2) 1) := by
  decide +kernel

def zOfAux (bits : Nat) (vals : List UInt64) (i : Nat) (z : ZReg) : ZReg :=
  match vals with
  | [] => z
  | v :: rest => zOfAux bits rest (i + 1) (z.setLane bits i v)

def zOf (bits : Nat) (vals : List UInt64) : ZReg :=
  zOfAux bits vals 0 ZReg.zero

def idxMulRun (zda zn zm : ZReg) (i : Instr) : State :=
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

theorem sve_mlal_idx_semantics :
    let zda := zOf 32 [10, 20, 30, 40]
    let zn := zOf 16 [2, 6, 3, 7, 4, 8, 5, 9]
    let zm := zOf 16 [0, 0, 0, 7, 0, 0, 0, 0]
    let b := idxMulRun zda zn zm
      (mlalIdxInstr false false false 32 (x 3) (x 4) (x 5) 3)
    let t := idxMulRun zda zn zm
      (mlalIdxInstr false false true 32 (x 3) (x 4) (x 5) 3)
    let s := idxMulRun zda zn zm
      (mlalIdxInstr false true false 32 (x 3) (x 4) (x 5) 3)
    lanes4 (b.sve.getZ (x 3)) =
      [0x00000018, 0x00000029, 0x0000003A, 0x0000004B] ∧
    lanes4 (t.sve.getZ (x 3)) =
      [0x00000034, 0x00000045, 0x00000056, 0x00000067] ∧
    lanes4 (s.sve.getZ (x 3)) =
      [0xFFFFFFFC, 0xFFFFFFFF, 0x00000002, 0x00000005] ∧
    b.pc = 0x2004 := by
  native_decide

theorem sve_sqdmlal_idx_semantics :
    let zda := zOf 32 [100, 0xFFFFFFFB, 0x7FFFFFFF, 10]
    let zn := zOf 16 [0x8000, 0, 0x64, 0, 0xC8, 0, 0x12C, 0]
    let zm := zOf 16 [0, 0, 0x8000, 0, 0, 0, 0, 0]
    let a := idxMulRun zda zn zm
      (sqdmlalIdxInstr false false 32 (x 3) (x 4) (x 5) 2)
    let s := idxMulRun zda zn zm
      (sqdmlalIdxInstr true false 32 (x 3) (x 4) (x 5) 2)
    lanes4 (a.sve.getZ (x 3)) =
      [0x7FFFFFFF, 0xFF9BFFFB, 0x7F37FFFF, 0xFED4000A] ∧
    lanes4 (s.sve.getZ (x 3)) =
      [0x80000065, 0x0063FFFB, 0x7FFFFFFF, 0x012C000A] ∧
    a.pc = 0x2004 := by
  native_decide

theorem sve_sqrdml_idx_semantics :
    let zda := zOf 32 [100, 0xFFFFFF9C, 0x7FFFFFFF, 0x80000000]
    let zn := zOf 32 [0x40000000, 0x60000000, 0x7FFFFFFF, 0xC0000000]
    let zm := zOf 32 [0, 2, 0, 0]
    let ah := idxMulRun zda zn zm
      (sqrdmlIdxInstr false 32 (x 3) (x 4) (x 5) 1)
    let sh := idxMulRun zda zn zm
      (sqrdmlIdxInstr true 32 (x 3) (x 4) (x 5) 1)
    lanes4 (ah.sve.getZ (x 3)) =
      [0x00000065, 0xFFFFFF9E, 0x7FFFFFFF, 0x80000000] ∧
    lanes4 (sh.sve.getZ (x 3)) =
      [0x00000063, 0xFFFFFF9B, 0x7FFFFFFD, 0x80000001] ∧
    ah.pc = 0x2004 := by
  native_decide
