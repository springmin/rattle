-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE ADDPL scalar predicate-length arithmetic and PTRUES predicate
    initialization with First/None/!Last flag setting: encodings,
    decode/encode round trips, predicate-length scaling, SP destination
    updates, pattern results and flags. -/

def addPlInstr (xd xn : Reg) (imm6 : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.addPl xd xn imm6)))

def ptruesInstr (bits pattern pd : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.svePtrues bits pattern pd)))

theorem sve_pred_util_encodings :
    encode (addPlInstr (x 0) (x 1) 1) = 0x04615020 ∧
    decode? 0x04615020 = some (addPlInstr (x 0) (x 1) 1) ∧
    encode (addPlInstr (x 5) (x 10) 2) = 0x046A5045 ∧
    decode? 0x046A5045 = some (addPlInstr (x 5) (x 10) 2) ∧
    encode (addPlInstr (x 5) (x 10) 0x3F) = 0x046A57E5 ∧
    decode? 0x046A57E5 = some (addPlInstr (x 5) (x 10) 0x3F) ∧
    encode (addPlInstr (x 31) (x 31) 0x20) = 0x047F541F ∧
    decode? 0x047F541F = some (addPlInstr (x 31) (x 31) 0x20) ∧
    encode (ptruesInstr 8 31 0) = 0x2519E3E0 ∧
    decode? 0x2519E3E0 = some (ptruesInstr 8 31 0) ∧
    encode (ptruesInstr 32 31 2) = 0x2599E3E2 ∧
    decode? 0x2599E3E2 = some (ptruesInstr 32 31 2) ∧
    encode (ptruesInstr 64 31 3) = 0x25D9E3E3 ∧
    decode? 0x25D9E3E3 = some (ptruesInstr 64 31 3) ∧
    encode (ptruesInstr 8 4 0) = 0x2519E080 ∧
    decode? 0x2519E080 = some (ptruesInstr 8 4 0) ∧
    encode (ptruesInstr 8 0 0) = 0x2519E000 ∧
    decode? 0x2519E000 = some (ptruesInstr 8 0 0) ∧
    encode (ptruesInstr 8 30 0) = 0x2519E3C0 ∧
    decode? 0x2519E3C0 = some (ptruesInstr 8 30 0) := by
  decide +kernel

def sveUtilRun (s : State) (i : Instr) : State :=
  let s0 := { s with pc := 0x2000, mem := Memory.write32 s.mem 0x2000 (encode i) }
  match step s0 with
  | .running s' => s'
  | _ => {}

def sveUtilState : State :=
  { pc := 0x2000, sve := { vl := 128 },
    sp := 0x1000,
    flags := { n := false, z := false, c := false, v := true },
    regs := (RegFile.zero.set (x 3) 0x100).set (x 4) 0x1000 }

theorem sve_addpl_semantics :
    let r1 := sveUtilRun sveUtilState (addPlInstr (x 2) (x 3) 3)
    let r2 := sveUtilRun sveUtilState (addPlInstr (x 5) (x 4) 0x3F)
    let rsp := sveUtilRun sveUtilState (addPlInstr (x 31) (x 31) 0x20)
    r1.getReg (x 2) = 0x106 ∧
    r2.getReg (x 5) = 0xFFE ∧
    rsp.sp = 0xFC0 ∧
    r1.flags = sveUtilState.flags := by
  native_decide

def mkP (bits : List Nat) : PReg :=
  bits.foldl (fun p i => p.setBit i) PReg.zero

theorem sve_ptrues_semantics :
    let vl4 := sveUtilRun sveUtilState (ptruesInstr 8 4 1)
    let all4s := sveUtilRun sveUtilState (ptruesInstr 32 31 2)
    let none := sveUtilRun sveUtilState (ptruesInstr 8 13 3)
    let pow2 := sveUtilRun sveUtilState (ptruesInstr 8 0 4)
    vl4.sve.getP 1 = mkP [0, 1, 2, 3] ∧
    all4s.sve.getP 2 = mkP [0, 4, 8, 12] ∧
    none.sve.getP 3 = PReg.zero ∧
    pow2.sve.getP 4 = mkP (List.range 16) ∧
    vl4.flags = { n := true, z := false, c := false, v := false } ∧
    all4s.flags = { n := true, z := false, c := false, v := false } ∧
    none.flags = { n := false, z := true, c := true, v := false } ∧
    pow2.flags = { n := true, z := false, c := false, v := false } := by
  native_decide
