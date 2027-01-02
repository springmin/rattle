-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE2 SSUBLTB signed subtract long (top - bottom):
    encodings, decode/encode round trips, odd-first-source minus
    even-second-source selection and sign-widened destination. -/

def sveSubLtbInstr (bits : UInt32) (zd zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.smeExt (.subltb bits zd zn zm))))

theorem sve_sub_ltb_encodings :
    encode (sveSubLtbInstr 16 (x 0) (x 1) (x 2)) = 0x45428C20 ∧
    decode? 0x45428C20 = some (sveSubLtbInstr 16 (x 0) (x 1) (x 2)) ∧
    encode (sveSubLtbInstr 32 (x 0) (x 1) (x 2)) = 0x45828C20 ∧
    decode? 0x45828C20 = some (sveSubLtbInstr 32 (x 0) (x 1) (x 2)) ∧
    encode (sveSubLtbInstr 64 (x 0) (x 1) (x 2)) = 0x45C28C20 ∧
    decode? 0x45C28C20 = some (sveSubLtbInstr 64 (x 0) (x 1) (x 2)) ∧
    encode (sveSubLtbInstr 64 (x 31) (x 30) (x 29)) = 0x45DD8FDF ∧
    decode? 0x45DD8FDF = some (sveSubLtbInstr 64 (x 31) (x 30) (x 29)) := by
  decide +kernel

def zOfAux (bits : Nat) (vals : List UInt64) (i : Nat) (z : ZReg) : ZReg :=
  match vals with
  | [] => z
  | v :: rest => zOfAux bits rest (i + 1) (z.setLane bits i v)

def zOf (bits : Nat) (vals : List UInt64) : ZReg :=
  zOfAux bits vals 0 ZReg.zero

def subLtbRun (zn zm : ZReg) (i : Instr) : State :=
  let sve : SveState :=
    let s : SveState := { vl := 128 }
    let s := s.setZ (x 4) zn
    let s := s.setZ (x 5) zm
    s
  let mem := Memory.write32 Memory.zero 0x2000 (encode i)
  let s0 : State := { pc := 0x2000, sve := sve, mem := mem }
  match step s0 with
  | .running s' => s'
  | _ => {}

theorem sve_sub_ltb_semantics :
    let zn := zOf 16 [0, 16, 0, 0xFFF0, 0, 100, 0, 0x8000]
    let zm := zOf 16 [5, 0, 3, 0, 20, 0, 0x8000, 0]
    let r := subLtbRun zn zm (sveSubLtbInstr 32 (x 3) (x 4) (x 5))
    [ (r.sve.getZ (x 3)).getLane 32 0,
      (r.sve.getZ (x 3)).getLane 32 1,
      (r.sve.getZ (x 3)).getLane 32 2,
      (r.sve.getZ (x 3)).getLane 32 3 ] =
      [0x0000000B, 0xFFFFFFED, 0x00000050, 0x00000000] ∧
    r.pc = 0x2004 := by
  native_decide
