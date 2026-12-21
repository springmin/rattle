-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! MTE tag-memory and tag-manipulation instructions: ADDG/SUBG, IRG, GMI,
    STG/LDG, STZG/ST2G/STZ2G and STGP. -/

def mtAddSubG (isSub : Bool) (imm6 imm4 : UInt32)
    (rd rn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.mteAddSubG isSub imm6 imm4 rd rn)))

def mtIrg (rd rn rm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.mteIrg rd rn rm)))

def mtGmi (rd rn rm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.mteGmi rd rn rm)))

def mtMem (kind : MteMemKind) (post pre : Bool) (imm9 : UInt32)
    (rt rn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.mteMem kind post pre imm9 rt rn)))

def mtStgp (post pre : Bool) (simm7 : UInt32)
    (rt rt2 rn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.mteStgp post pre simm7 rt rt2 rn)))

def mtEncodingSamples : List (Instr × UInt32) :=
  [ (mtAddSubG false 1 2 (x 0) (x 1), 0x91810820)
  , (mtAddSubG true 2 5 (x 31) (x 31), 0xD18217FF)
  , (mtIrg (x 3) (x 4) (x 31), 0x9ADF1083)
  , (mtGmi (x 5) (x 6) (x 7), 0x9AC714C5)
  , (mtMem .stg false false 0 (x 0) (x 1), 0xD9200820)
  , (mtMem .stg true false 1 (x 0) (x 1), 0xD9201420)
  , (mtMem .stg false true 0x1FF (x 0) (x 1), 0xD93FFC20)
  , (mtMem .ldg false false 2 (x 2) (x 3), 0xD9602062)
  , (mtMem .stzg false false 0 (x 0) (x 1), 0xD9600820)
  , (mtMem .st2g false true 1 (x 0) (x 1), 0xD9A01C20)
  , (mtMem .stz2g true false 0x1FF (x 0) (x 1), 0xD9FFF420)
  , (mtStgp false true 2 (x 0) (x 1) (x 2), 0x69810440)
  ]

theorem mte_tag_encodings :
    mtEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    encode (mtAddSubG false 64 0 (x 0) (x 1)) = 0 ∧
    encode (mtAddSubG false 0 16 (x 0) (x 1)) = 0 ∧
    encode (mtMem .stg true true 0 (x 0) (x 1)) = 0 ∧
    encode (mtMem .ldg true false 0 (x 0) (x 1)) = 0 ∧
    encode (mtMem .stg false false 0x200 (x 0) (x 1)) = 0 ∧
    encode (mtStgp true true 0 (x 0) (x 1) (x 2)) = 0 ∧
    encode (mtStgp false false 0x80 (x 0) (x 1) (x 2)) = 0 := by
  decide +kernel

def mtRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem mte_add_sub_irg_gmi_exec :
    let base : UInt64 := 0x0A00000000001234
    let s0 : State :=
      ({ pc := 0x2000, mteEnabled := true } : State).setReg (x 1) base
    let rAdd := mtRun s0 (mtAddSubG false 1 2 (x 0) (x 1))
    let rSub := mtRun s0 (mtAddSubG true 1 2 (x 0) (x 1))
    let sEx : State :=
      ({ s0 with gcrEl1Exclude := 0x1000 } : State)
    let rEx := mtRun sEx (mtAddSubG false 1 2 (x 0) (x 1))
    let sOff : State :=
      ({ s0 with mteEnabled := false } : State)
    let rOff := mtRun sOff (mtAddSubG false 1 2 (x 0) (x 1))
    let sIrg : State :=
      ({ pc := 0x2000, mteEnabled := true } : State).setReg
        (x 4) 0x0B00000000002000
    let rIrg := mtRun sIrg (mtIrg (x 3) (x 4) (x 31))
    let sIrgEx : State :=
      ({ pc := 0x2000, mteEnabled := true } : State).setReg
        (x 4) 0x0B00000000002000 |>.setReg (x 5) 0x2
    let rIrgEx := mtRun sIrgEx (mtIrg (x 3) (x 4) (x 5))
    let sGmi : State :=
      ({ pc := 0x2000 } : State).setReg (x 6) 0x0A00000000000000
        |>.setReg (x 7) 1
    let rGmi := mtRun sGmi (mtGmi (x 5) (x 6) (x 7))
    rAdd.pc = 0x2004 ∧
    rAdd.getReg (x 0) = 0x0C00000000001244 ∧
    rSub.getReg (x 0) = 0x0C00000000001224 ∧
    rEx.getReg (x 0) = 0x0D00000000001244 ∧
    rOff.getReg (x 0) = 0x0000000000001244 ∧
    rIrg.getReg (x 3) = 0x0100000000002000 ∧
    rIrg.rgsrEl1Tag = 1 ∧
    rIrgEx.getReg (x 3) = 0x0200000000002000 ∧
    rIrgEx.rgsrEl1Tag = 2 ∧
    rGmi.getReg (x 5) = 0x401 := by
  native_decide

theorem mte_stg_ldg_exec :
    let stgData : UInt64 := 0x0500000000000000
    let s0 : State :=
      ({ pc := 0x2000, mteEnabled := true } : State)
        |>.setReg (x 0) stgData |>.setReg (x 1) 0x1000
    let rStg := mtRun s0 (mtMem .stg false false 0 (x 0) (x 1))
    let rPost := mtRun s0 (mtMem .stg true false 1 (x 0) (x 1))
    let rPre := mtRun s0 (mtMem .stg false true 1 (x 0) (x 1))
    let sLdg : State :=
      ({ pc := 0x2000, mteEnabled := true } : State)
        |>.setMteTag 0x2020 0xB
        |>.setReg (x 2) 0xF123456789ABCDEF
        |>.setReg (x 3) 0x2000
    let rLdg := mtRun sLdg (mtMem .ldg false false 2 (x 2) (x 3))
    rStg.pc = 0x2004 ∧
    rStg.getMteTag 0x1000 = 5 ∧
    rStg.getReg (x 1) = 0x1000 ∧
    rPost.getMteTag 0x1000 = 5 ∧
    rPost.getReg (x 1) = 0x1010 ∧
    rPre.getMteTag 0x1010 = 5 ∧
    rPre.getMteTag 0x1000 = 0 ∧
    rPre.getReg (x 1) = 0x1010 ∧
    rLdg.getReg (x 2) = 0xFB23456789ABCDEF := by
  native_decide

theorem mte_zero_and_pair_exec :
    let initMem : Memory :=
      Memory.write64 (Memory.write64 Memory.zero 0x3000 0xFFFFFFFFFFFFFFFF)
        0x3008 0xFFFFFFFFFFFFFFFF
    let initMem := Memory.write64 initMem 0x3010 0x123456789ABCDEF0
    let sZ : State :=
      ({ pc := 0x2000, mteEnabled := true, mem := initMem } : State)
        |>.setReg (x 0) 0x0700000000000000 |>.setReg (x 1) 0x3000
    let rZ := mtRun sZ (mtMem .stzg false false 0 (x 0) (x 1))
    let s2 : State :=
      ({ pc := 0x2000 } : State)
        |>.setReg (x 0) 0x0900000000000000 |>.setReg (x 1) 0x4000
    let r2 := mtRun s2 (mtMem .st2g false false 0 (x 0) (x 1))
    let initMem2 : Memory :=
      Memory.write64 (Memory.write64 Memory.zero 0x5000 0x1111111111111111)
        0x5018 0x2222222222222222
    let initMem2 := Memory.write64 initMem2 0x5020 0x3333333333333333
    let sz2 : State :=
      ({ pc := 0x2000, mem := initMem2 } : State)
        |>.setReg (x 0) 0x0400000000000000 |>.setReg (x 1) 0x5000
    let rZ2 := mtRun sz2 (mtMem .stz2g false false 0 (x 0) (x 1))
    let sP : State :=
      ({ pc := 0x2000 } : State)
        |>.setReg (x 0) 0x1111222233334444
        |>.setReg (x 1) 0x5555666677778888
        |>.setReg (x 2) 0x0C00000000006000
    let rP := mtRun sP (mtStgp false true 1 (x 0) (x 1) (x 2))
    rZ.pc = 0x2004 ∧
    rZ.getMteTag 0x3000 = 7 ∧
    rZ.mem.read64 0x3000 = 0 ∧
    rZ.mem.read64 0x3008 = 0 ∧
    rZ.mem.read64 0x3010 = 0x123456789ABCDEF0 ∧
    r2.getMteTag 0x4000 = 9 ∧
    r2.getMteTag 0x4010 = 9 ∧
    rZ2.getMteTag 0x5000 = 4 ∧
    rZ2.getMteTag 0x5010 = 4 ∧
    rZ2.mem.read64 0x5000 = 0 ∧
    rZ2.mem.read64 0x5018 = 0 ∧
    rZ2.mem.read64 0x5020 = 0x3333333333333333 ∧
    rP.getReg (x 2) = 0x0C00000000006010 ∧
    rP.mem.read64 0x0C00000000006010 = 0x1111222233334444 ∧
    rP.mem.read64 0x0C00000000006018 = 0x5555666677778888 ∧
    rP.getMteTag 0x0C00000000006010 = 0xC := by
  native_decide

theorem mte_tag_helpers :
    mteTagOfAddress 0x0A00000000001234 = 0xA ∧
    mteAddressWithTag 0xF123456789ABCDEF 0xB = 0xFB23456789ABCDEF ∧
    mteGranuleAlign 0x123F = 0x1230 ∧
    mteChooseNonExcludedTag 0xA 2 0 = 0xC ∧
    mteChooseNonExcludedTag 0xA 2 0x1000 = 0xD ∧
    mteChooseNonExcludedTag 0xA 15 0xFFFF = 0 ∧
    mteChooseNonExcludedTag 0xA 3 0x1080 = 0xE := by
  native_decide
