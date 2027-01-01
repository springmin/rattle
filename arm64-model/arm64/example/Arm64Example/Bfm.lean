-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! BFM/BFI/BFC/BFXIL bitfield move instruction family: 32/64-bit
    encodings, decode/encode round trips, field extraction/insertion for
    both S >= R and S < R cases, destination preservation, zero-source BFC
    forms, and W-register zero extension. -/

abbrev bfmInstr (rd rn : Reg) (immr imms : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.bfm rd rn immr imms)))

abbrev bfmWInstr (rd rn : Reg) (immr imms : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.bfmW rd rn immr imms)))

theorem bfm_encodings :
    encode (bfmInstr (x 0) (x 1) 3 5) = 0xB3431420 ∧
    decode? 0xB3431420 = some (bfmInstr (x 0) (x 1) 3 5) ∧
    encode (bfmInstr (x 0) (x 1) 61 4) = 0xB37D1020 ∧
    decode? 0xB37D1020 = some (bfmInstr (x 0) (x 1) 61 4) ∧
    encode (bfmInstr (x 2) (x 3) 7 15) = 0xB3473C62 ∧
    decode? 0xB3473C62 = some (bfmInstr (x 2) (x 3) 7 15) ∧
    encode (bfmInstr (x 6) (x 31) 56 11) = 0xB3782FE6 ∧
    decode? 0xB3782FE6 = some (bfmInstr (x 6) (x 31) 56 11) ∧
    encode (bfmInstr (x 7) (x 8) 44 11) = 0xB36C2D07 ∧
    decode? 0xB36C2D07 = some (bfmInstr (x 7) (x 8) 44 11) ∧
    encode (bfmInstr (x 9) (x 10) 5 10) = 0xB3452949 ∧
    decode? 0xB3452949 = some (bfmInstr (x 9) (x 10) 5 10) ∧
    encode (bfmWInstr (x 4) (x 5) 6 8) = 0x330620A4 ∧
    decode? 0x330620A4 = some (bfmWInstr (x 4) (x 5) 6 8) ∧
    encode (bfmWInstr (x 11) (x 31) 28 7) = 0x331C1FEB ∧
    decode? 0x331C1FEB = some (bfmWInstr (x 11) (x 31) 28 7) := by
  decide +kernel

def bfmRun (s : State) (i : Instr) : State :=
  let s0 := { s with pc := 0x2000, mem := Memory.write32 s.mem 0x2000 (encode i) }
  match step s0 with
  | .running s' => s'
  | _ => {}

theorem bfm_semantics :
    let regs : RegFile :=
      let r := RegFile.zero
      let r := r.set (x 0) 0xFFFFFFFF0000FFFF
      let r := r.set (x 1) 0xABCDEF0123456789
      let r := r.set (x 2) 0x1122334455667788
      let r := r.set (x 3) 0xFEDCBA9876543210
      let r := r.set (x 4) 0x12345678
      let r := r.set (x 5) 0xAABBCCDD
      let r := r.set (x 6) 0xFFFFFFFFFFFFFFFF
      let r := r.set (x 11) 0xFFFFFF00
      let r := r.set (x 12) 0x89ABCDEF
      r
    let s0 : State :=
      { pc := 0x2000, flags := { n := true, z := true, c := false, v := true },
        regs := regs }
    let bfi := bfmRun s0 (bfmInstr (x 0) (x 1) 61 4)
    let bfxil := bfmRun s0 (bfmInstr (x 2) (x 3) 7 15)
    let bfc := bfmRun s0 (bfmInstr (x 6) (x 31) 56 11)
    let w1 := bfmRun s0 (bfmWInstr (x 4) (x 5) 6 8)
    let w2 := bfmRun s0 (bfmWInstr (x 11) (x 12) 28 4)
    bfi.pc = 0x2004 ∧
    bfi.getReg (x 0) = 0xFFFFFFFF0000FF4F ∧
    bfxil.getReg (x 2) = 0x1122334455667664 ∧
    bfc.getReg (x 6) = 0xFFFFFFFFFFF000FF ∧
    w1.getReg (x 4) = 0x1234567B ∧
    w2.getReg (x 11) = 0x00000000FFFFFEF0 ∧
    bfi.flags = s0.flags ∧
    bfi.getReg (x 1) = 0xABCDEF0123456789 ∧
    bfxil.getReg (x 3) = 0xFEDCBA9876543210 := by
  native_decide
