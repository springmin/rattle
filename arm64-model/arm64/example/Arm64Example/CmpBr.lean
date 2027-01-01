-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_CMPBR compare-and-branch instruction family: CB<cc> immediate
    and register 32/64-bit forms, CBB<cc>/CBH<cc> byte and halfword register
    forms, signed/unsigned/equality comparisons, PC-relative branch targets,
    invalid cc encodings, and flag preservation. -/

def cbImm (is64 : Bool) (cc imm6 imm9 : UInt32) (rt : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.cmpBrImm is64 cc imm6 imm9 rt)))

def cbReg (is64 : Bool) (cc : UInt32) (rm : Reg)
    (imm9 : UInt32) (rt : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.cmpBrReg is64 cc rm imm9 rt)))

def cbSmall (isHalf : Bool) (cc : UInt32) (rm : Reg)
    (imm9 : UInt32) (rt : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.cmpBrSmall isHalf cc rm imm9 rt)))

def cbEncodingSamples : List (Instr × UInt32) :=
  [ (cbImm false 0 5 1 (x 1), 0x75028021)
  , (cbImm true 1 0x3F 0x1FF (x 2), 0xF53FBFE2)
  , (cbImm true 2 0x15 0x10 (x 30), 0xF54A821E)
  , (cbReg true 1 (x 4) 2 (x 3), 0xF4240043)
  , (cbReg false 2 (x 6) 0x1FE (x 5), 0x74463FC5)
  , (cbReg true 7 (x 8) 0 (x 9), 0xF4E80009)
  , (cbSmall false 0 (x 2) 1 (x 1), 0x74028021)
  , (cbSmall true 6 (x 4) 0x1FE (x 3), 0x74C4FFC3)
  , (cbSmall true 3 (x 10) 0x7F (x 11), 0x746ACFEB)
  ]

theorem cmpbr_encodings :
    cbEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    encode (cbImm true 4 0 0 (x 0)) = 0 ∧
    encode (cbImm false 5 0 0 (x 0)) = 0 ∧
    encode (cbReg true 4 (x 0) 0 (x 0)) = 0 ∧
    encode (cbSmall false 5 (x 0) 0 (x 0)) = 0 ∧
    decode? 0x75800000 = none ∧
    decode? 0x74A00000 = none ∧
    decode? 0x74808000 = none := by
  decide +kernel

def cbRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s' | _ => {}

theorem cmpbr_exec_semantics :
    let fl : Flags := { n := true, z := true, c := true, v := true }
    let regs : RegFile :=
      let r := RegFile.zero
      let r := r.set (x 1) 0xFFFFFFFFFFFFFFFF
      let r := r.set (x 2) 0x0000000000000006
      let r := r.set (x 3) 0x0000000000000001
      let r := r.set (x 4) 0x00000000FFFFFFFF
      let r := r.set (x 5) 0x0000000100000000
      let r := r.set (x 6) 0x000000000000002A
      let r := r.set (x 7) 0x000000000000002B
      let r := r.set (x 8) 0xFFFFFF02
      let r := r.set (x 9) 0x00000001
      let r := r.set (x 10) 0x000000000000FFFF
      let r := r.set (x 11) 0x0000000000000000
      let r := r.set (x 12) 0x000000000000FFFE
      r
    let s0 : State := { pc := 0x2000, flags := fl, btype := 3, regs := regs }
    let gt64 := cbRun s0 (cbImm true 0 5 2 (x 2))
    let gt64False := cbRun s0 (cbImm true 0 6 2 (x 1))
    let lt64 := cbRun s0 (cbImm true 1 6 2 (x 1))
    let gt32u := cbRun s0 (cbImm false 2 1 2 (x 2))
    let gt32uTrunc := cbRun s0 (cbImm false 2 1 2 (x 5))
    let lo32u := cbRun s0 (cbImm false 3 1 2 (x 5))
    let eqImm := cbRun s0 (cbImm true 6 0x2A 2 (x 6))
    let neImm := cbRun s0 (cbImm true 7 0x2A 2 (x 7))
    let ge64 := cbRun s0 (cbReg true 1 (x 2) 2 (x 1))
    let ge64True := cbRun s0 (cbReg true 1 (x 1) 2 (x 2))
    let hi32u := cbRun s0 (cbReg false 2 (x 3) 2 (x 4))
    let hs32u := cbRun s0 (cbReg false 3 (x 4) 2 (x 3))
    let hs32uTrunc := cbRun s0 (cbReg false 3 (x 3) 2 (x 5))
    let bgt := cbRun s0 (cbSmall false 0 (x 9) 2 (x 8))
    let bgtFail := cbRun s0 (cbSmall false 0 (x 9) 2 (x 12))
    let hge := cbRun s0 (cbSmall true 1 (x 11) 2 (x 10))
    let hgeTrue := cbRun s0 (cbSmall true 1 (x 12) 2 (x 11))
    let heq := cbRun s0 (cbSmall true 6 (x 11) 2 (x 11))
    gt64.pc = 0x2008 ∧
    gt64False.pc = 0x2004 ∧
    lt64.pc = 0x2008 ∧
    gt32u.pc = 0x2008 ∧
    gt32uTrunc.pc = 0x2004 ∧
    lo32u.pc = 0x2008 ∧
    eqImm.pc = 0x2008 ∧
    neImm.pc = 0x2008 ∧
    ge64.pc = 0x2004 ∧
    ge64True.pc = 0x2008 ∧
    hi32u.pc = 0x2008 ∧
    hs32u.pc = 0x2004 ∧
    hs32uTrunc.pc = 0x2004 ∧
    bgt.pc = 0x2008 ∧
    bgtFail.pc = 0x2004 ∧
    hge.pc = 0x2004 ∧
    hgeTrue.pc = 0x2008 ∧
    heq.pc = 0x2008 ∧
    gt64.flags = fl ∧ gt64False.flags = fl ∧ ge64.flags = fl ∧
    gt64.btype = 0 ∧ gt64False.btype = 0 ∧
    gt64.getReg (x 2) = 6 ∧ gt64.getReg (x 1) = 0xFFFFFFFFFFFFFFFF := by
  native_decide
