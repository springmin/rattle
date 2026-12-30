-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! MTE multiple-granule tag operations: LDGM/STGM 64-byte block tags with
    address-selected 16-bit slice, and STZGM tag+zero 64-byte DCZ block. -/

def mtBlkMem (kind : MteMemKind) (rt rn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.mteMem kind false false 0 rt rn)))

def mteBlockEncodingSamples : List (Instr × UInt32) :=
  [ (mtBlkMem .ldgm (x 0) (x 1), 0xD9E00020)
  , (mtBlkMem .stgm (x 0) (x 1), 0xD9A00020)
  , (mtBlkMem .stzgm (x 0) (x 1), 0xD9200020)
  , (mtBlkMem .ldgm (x 2) (x 3), 0xD9E00062)
  , (mtBlkMem .stgm (x 2) (x 3), 0xD9A00062)
  , (mtBlkMem .stzgm (x 2) (x 3), 0xD9200062)
  ]

theorem mte_block_encodings :
    mteBlockEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    encode (.vFp (.misc (.smeZtOp (.mteMem .ldgm true false 0 (x 0) (x 1))))) = 0 ∧
    encode (.vFp (.misc (.smeZtOp (.mteMem .stgm false false 1 (x 0) (x 1))))) = 0 ∧
    encode (.vFp (.misc (.smeZtOp (.mteMem .stzgm false true 0 (x 0) (x 1))))) = 0 := by
  decide +kernel

def mteBlockMem : Memory :=
  let m0 := Memory.zero.write64 0x5000 0x0123456789ABCDEF
  let m1 := m0.write64 0x5080 0xFFFFFFFFFFFFFFFF
  let m2 := m1.write64 0x50A0 0xFFFFFFFFFFFFFFFF
  let m3 := m2.write64 0x50B8 0xFFFFFFFFFFFFFFFF
  m3.write64 0x50C0 0x1122334455667788

def mteBlockBase : State :=
  { pc := 0x2000, mteEnabled := true, mem := mteBlockMem }

def mteBlockRun (st : State) (i : Instr) : State :=
  match exec st i with
  | .running s' => s'
  | _ => {}

theorem mte_ldgm_stgm_stzgm_exec :
    let s0 := mteBlockBase
    let sSlice0 := mteBlockRun
      ((s0.setReg (x 0) 0x4321).setReg (x 1) 0x5000)
      (mtBlkMem .stgm (x 0) (x 1))
    let rLoad0 := mteBlockRun (sSlice0.setReg (x 1) 0x5000) (mtBlkMem .ldgm (x 2) (x 1))
    let sSlice1 := mteBlockRun
      ((sSlice0.setReg (x 0) 0x87650000).setReg (x 1) 0x5040)
      (mtBlkMem .stgm (x 0) (x 1))
    let rLoad1 := mteBlockRun (sSlice1.setReg (x 1) 0x5040) (mtBlkMem .ldgm (x 2) (x 1))
    let rStill0 := mteBlockRun (sSlice1.setReg (x 1) 0x5000) (mtBlkMem .ldgm (x 2) (x 1))
    let sAlign := mteBlockRun
      ((s0.setReg (x 0) 0x9876).setReg (x 1) 0x5008)
      (mtBlkMem .stgm (x 0) (x 1))
    let rAlign := mteBlockRun (sAlign.setReg (x 1) 0x503F) (mtBlkMem .ldgm (x 2) (x 1))
    let sZero := mteBlockRun
      ((s0.setReg (x 0) 0x0F0000000000000A).setReg (x 1) 0x5080)
      (mtBlkMem .stzgm (x 0) (x 1))
    let rZero := mteBlockRun (sZero.setReg (x 1) 0x5080) (mtBlkMem .ldgm (x 2) (x 1))
    rLoad0.getReg (x 2) = 0x4321 ∧
    sSlice0.getMteTag 0x5000 = 1 ∧
    sSlice0.getMteTag 0x5010 = 2 ∧
    sSlice0.getMteTag 0x5020 = 3 ∧
    sSlice0.getMteTag 0x5030 = 4 ∧
    sSlice0.mem.read64 0x5000 = 0x0123456789ABCDEF ∧
    rLoad1.getReg (x 2) = 0x87650000 ∧
    sSlice1.getMteTag 0x5040 = 5 ∧
    sSlice1.getMteTag 0x5050 = 6 ∧
    sSlice1.getMteTag 0x5060 = 7 ∧
    sSlice1.getMteTag 0x5070 = 8 ∧
    rStill0.getReg (x 2) = 0x4321 ∧
    rAlign.getReg (x 2) = 0x9876 ∧
    sZero.getMteTag 0x5080 = 0xA ∧
    sZero.getMteTag 0x5090 = 0xA ∧
    sZero.getMteTag 0x50A0 = 0xA ∧
    sZero.getMteTag 0x50B0 = 0xA ∧
    sZero.mem.read64 0x5080 = 0 ∧
    sZero.mem.read64 0x50A0 = 0 ∧
    sZero.mem.read64 0x50B8 = 0 ∧
    sZero.mem.read64 0x50C0 = 0x1122334455667788 ∧
    rZero.getReg (x 2) = 0x0000AAAA00000000 := by
  native_decide
