-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_LSUI remaining unprivileged instructions: LDTP/STTP signed offset,
    pre-index and post-index pair transfers, LDTNP/STTNP non-temporal pair
    transfers, and LDTXR non-acquire unprivileged exclusive loads, including
    UAO/PAN-sensitive stage-1 MMU privilege. -/

def lsuiPairI (isLoad : Bool) (mode : PairMode)
    (rt rt2 rn : Reg) (imm7 : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.unprivPair isLoad mode rt rt2 rn imm7)))

def lsuiLdtxrI (bits : UInt32) (rt rn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.unprivExclLoadPlain bits rt rn)))

def lsuiPairEncodingSamples : List (Instr × UInt32) :=
  [ (lsuiPairI true .pre (x 0) (x 1) (x 2) 1, 0xE9C08440)
  , (lsuiPairI true .post (x 0) (x 1) (x 2) 0x7E, 0xE8FF0440)
  , (lsuiPairI true .offset (x 3) (x 4) (x 5) 0x7F, 0xE97F90A3)
  , (lsuiPairI true .noAlloc (x 0) (x 1) (x 2) 0, 0xE8400440)
  , (lsuiPairI false .pre (x 0) (x 1) (x 2) 1, 0xE9808440)
  , (lsuiPairI false .post (x 0) (x 1) (x 2) 0x7E, 0xE8BF0440)
  , (lsuiPairI false .offset (x 3) (x 4) (x 5) 0x7F, 0xE93F90A3)
  , (lsuiPairI false .noAlloc (x 0) (x 1) (x 2) 0, 0xE8000440)
  , (lsuiLdtxrI 64 (x 0) (x 1), 0xC95F7C20)
  , (lsuiLdtxrI 32 (x 2) (x 3), 0x895F7C62)
  ]

theorem lsui_pair_encodings :
    lsuiPairEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    encode (lsuiPairI true .offset (x 0) (x 1) (x 2) 0x80) = 0 ∧
    encode (lsuiLdtxrI 16 (x 0) (x 1)) = 0 ∧
    encode (lsuiLdtxrI 64 (x 0) (x 1)) = 0xC95F7C20 ∧
    decode? 0xC95F7C20 = some (lsuiLdtxrI 64 (x 0) (x 1)) := by
  decide +kernel

def lsuiPairRun (s : State) (i : Instr) : State :=
  let s0 := { s with pc := 0x2000,
                     mem := Memory.write32 s.mem 0x2000 (encode i) }
  match step s0 with
  | .running s' => s'
  | _ => {}

theorem lsui_pair_pure_exec :
    let m0 : Memory :=
      let mem := Memory.write64 Memory.zero 0x9000 0x1111111111111111
      let mem := mem.write64 0x9008 0x2222222222222222
      let mem := mem.write64 0x9010 0x3333333333333333
      let mem := mem.write64 0x8FF8 0x4444444444444444
      let mem := mem.write64 0xB000 0x5555555555555555
      mem.write64 0xB008 0x6666666666666666
    let regsLoad := ((RegFile.zero.set (x 3) 0xAAAA).set (x 4) 0xBBBB).set
      (x 5) 0x9000
    let rLoadOff := lsuiPairRun { mem := m0, regs := regsLoad }
      (lsuiPairI true .offset (x 3) (x 4) (x 5) 1)
    let rLoadPre := lsuiPairRun { mem := m0, regs := regsLoad }
      (lsuiPairI true .pre (x 3) (x 4) (x 5) 1)
    let rLoadPost := lsuiPairRun { mem := m0, regs := regsLoad }
      (lsuiPairI true .post (x 3) (x 4) (x 5) 0x7E)
    let rLoadNt := lsuiPairRun
      { mem := m0, regs := regsLoad.set (x 5) 0x9000 }
      (lsuiPairI true .noAlloc (x 3) (x 4) (x 5) 0x7F)
    let regsStore := (((RegFile.zero.set (x 3) 0xAAAAAAAAAAAAAAAA).set
      (x 4) 0xBBBBBBBBBBBBBBBB).set (x 5) 0xB000)
    let rStoreOff := lsuiPairRun { mem := m0, regs := regsStore }
      (lsuiPairI false .offset (x 3) (x 4) (x 5) 1)
    let rStorePre := lsuiPairRun { mem := m0, regs := regsStore }
      (lsuiPairI false .pre (x 3) (x 4) (x 5) 1)
    let rStorePost := lsuiPairRun { mem := m0, regs := regsStore }
      (lsuiPairI false .post (x 3) (x 4) (x 5) 0x7E)
    let rStoreNt := lsuiPairRun { mem := m0, regs := regsStore }
      (lsuiPairI false .noAlloc (x 3) (x 4) (x 5) 0)
    let mX := Memory.write64 Memory.zero 0x9000 0x0123456789ABCDEF
    let regsX := ((RegFile.zero.set (x 2) 0xC0DE).set (x 1) 0x9000)
    let rX64 := lsuiPairRun { mem := mX, regs := regsX }
      (lsuiLdtxrI 64 (x 2) (x 1))
    let rX32 := lsuiPairRun
      { mem := Memory.write64 Memory.zero 0x9000 0xD000000012345678
        regs := regsX }
      (lsuiLdtxrI 32 (x 2) (x 1))
    rLoadOff.getReg (x 3) = 0x2222222222222222 ∧
    rLoadOff.getReg (x 4) = 0x3333333333333333 ∧
    rLoadOff.getReg (x 5) = 0x9000 ∧
    rLoadOff.pc = 0x2004 ∧
    rLoadPre.getReg (x 3) = 0x2222222222222222 ∧
    rLoadPre.getReg (x 4) = 0x3333333333333333 ∧
    rLoadPre.getReg (x 5) = 0x9008 ∧
    rLoadPost.getReg (x 3) = 0x1111111111111111 ∧
    rLoadPost.getReg (x 4) = 0x2222222222222222 ∧
    rLoadPost.getReg (x 5) = 0x8FF0 ∧
    rLoadNt.getReg (x 3) = 0x4444444444444444 ∧
    rLoadNt.getReg (x 4) = 0x1111111111111111 ∧
    rLoadNt.getReg (x 5) = 0x9000 ∧
    rStoreOff.mem.read64 0xB008 = 0xAAAAAAAAAAAAAAAA ∧
    rStoreOff.mem.read64 0xB010 = 0xBBBBBBBBBBBBBBBB ∧
    rStoreOff.getReg (x 5) = 0xB000 ∧
    rStorePre.mem.read64 0xB008 = 0xAAAAAAAAAAAAAAAA ∧
    rStorePre.mem.read64 0xB010 = 0xBBBBBBBBBBBBBBBB ∧
    rStorePre.getReg (x 5) = 0xB008 ∧
    rStorePost.mem.read64 0xB000 = 0xAAAAAAAAAAAAAAAA ∧
    rStorePost.mem.read64 0xB008 = 0xBBBBBBBBBBBBBBBB ∧
    rStorePost.getReg (x 5) = 0xAFF0 ∧
    rStoreNt.mem.read64 0xB000 = 0xAAAAAAAAAAAAAAAA ∧
    rStoreNt.mem.read64 0xB008 = 0xBBBBBBBBBBBBBBBB ∧
    rStoreNt.getReg (x 5) = 0xB000 ∧
    rX64.getReg (x 2) = 0x0123456789ABCDEF ∧
    rX64.exclusive = some 0x9000 ∧
    rX32.getReg (x 2) = 0x0000000012345678 ∧
    rX32.exclusive = some 0x9000 := by
  native_decide

def lsuiPairMmuMem (leaf : UInt64) (instr : UInt32)
    (oldLo oldHi : UInt64) : Memory :=
  let mem := Memory.zero.write64 0x1000 0x2003
  let mem := mem.write64 0x2000 0x3003
  let mem := mem.write64 0x3000 0x4003
  let mem := mem.write64 0x4008 leaf
  let mem := mem.write64 0x8000 oldLo
  let mem := mem.write64 0x8008 oldHi
  let mem := mem.write32 0x400000 instr
  mem.write32 0x400004 (encode .nop)

def lsuiPairMmuState (leaf : UInt64) (instr : UInt32)
    (oldLo oldHi x2 x3 : UInt64) (pan uao : Bool) : MachineState :=
  { cpu := { pc := 0x400000, sp := 0x7FFF_F000,
             mem := lsuiPairMmuMem leaf instr oldLo oldHi,
             regs := (((RegFile.zero.set (x 1) 0x1000).set (x 2) x2).set
               (x 3) x3) }
    sys := { currentEl := .el1,
             pstate := { el := .el1, spSel := true, i := true,
                         pan := pan, uao := uao },
             vbarEl1 := 0x500000, sctlrEl1 := 1, ttbr0El1 := 0x1000 } }

def lsuiPairMmuStep (m : MachineState) : MachineState :=
  match stepSystemMmu m with
  | .running m' => m'
  | _ => {}

def lsuiPairLeafUser : UInt64 := 0x8443
def lsuiPairLeafPriv : UInt64 := 0x8403

theorem lsui_pair_unpriv_mmu_uao_and_pan :
    let oldLo := 0x1111111111111111
    let oldHi := 0x2222222222222222
    let wLoad := encode (lsuiPairI true .offset (x 2) (x 3) (x 1) 0)
    let wStore := encode (lsuiPairI false .offset (x 2) (x 3) (x 1) 0)
    let wX := encode (lsuiLdtxrI 64 (x 2) (x 1))
    let rLoadUser := lsuiPairMmuStep
      (lsuiPairMmuState lsuiPairLeafUser wLoad oldLo oldHi 0xDEAD 0xBEEF false false)
    let rLoadPrivFault := lsuiPairMmuStep
      (lsuiPairMmuState lsuiPairLeafPriv wLoad oldLo oldHi 0xDEAD 0xBEEF false false)
    let rLoadPrivUao := lsuiPairMmuStep
      (lsuiPairMmuState lsuiPairLeafPriv wLoad oldLo oldHi 0xDEAD 0xBEEF false true)
    let rLoadUserPan := lsuiPairMmuStep
      (lsuiPairMmuState lsuiPairLeafUser wLoad oldLo oldHi 0xDEAD 0xBEEF true true)
    let rStoreUser := lsuiPairMmuStep
      (lsuiPairMmuState lsuiPairLeafUser wStore oldLo oldHi
        0xAAAAAAAAAAAAAAAA 0xBBBBBBBBBBBBBBBB false false)
    let rStorePrivFault := lsuiPairMmuStep
      (lsuiPairMmuState lsuiPairLeafPriv wStore oldLo oldHi
        0xAAAAAAAAAAAAAAAA 0xBBBBBBBBBBBBBBBB false false)
    let rStorePrivUao := lsuiPairMmuStep
      (lsuiPairMmuState lsuiPairLeafPriv wStore oldLo oldHi
        0xAAAAAAAAAAAAAAAA 0xBBBBBBBBBBBBBBBB false true)
    let rXUser := lsuiPairMmuStep
      (lsuiPairMmuState lsuiPairLeafUser wX oldLo oldHi 0xDEAD 0xBEEF false false)
    let rXPrivFault := lsuiPairMmuStep
      (lsuiPairMmuState lsuiPairLeafPriv wX oldLo oldHi 0xDEAD 0xBEEF false false)
    let rXPrivUao := lsuiPairMmuStep
      (lsuiPairMmuState lsuiPairLeafPriv wX oldLo oldHi 0xDEAD 0xBEEF false true)
    rLoadUser.cpu.pc = 0x400004 ∧
    rLoadUser.cpu.getReg (x 2) = oldLo ∧
    rLoadUser.cpu.getReg (x 3) = oldHi ∧
    rLoadUser.tlb.entries.length = 1 ∧
    rLoadPrivFault.cpu.pc = 0x500200 ∧
    rLoadPrivFault.sys.esrEl1 = 0x9000000F ∧
    rLoadPrivFault.cpu.getReg (x 2) = 0xDEAD ∧
    rLoadPrivFault.cpu.getReg (x 3) = 0xBEEF ∧
    rLoadPrivUao.cpu.pc = 0x400004 ∧
    rLoadPrivUao.cpu.getReg (x 2) = oldLo ∧
    rLoadPrivUao.cpu.getReg (x 3) = oldHi ∧
    rLoadUserPan.cpu.pc = 0x500200 ∧
    rLoadUserPan.sys.esrEl1 = 0x9000000F ∧
    rStoreUser.cpu.pc = 0x400004 ∧
    rStoreUser.cpu.mem.read64 0x8000 = 0xAAAAAAAAAAAAAAAA ∧
    rStoreUser.cpu.mem.read64 0x8008 = 0xBBBBBBBBBBBBBBBB ∧
    rStorePrivFault.cpu.pc = 0x500200 ∧
    rStorePrivFault.sys.esrEl1 = 0x9000000F ∧
    rStorePrivFault.cpu.mem.read64 0x8000 = oldLo ∧
    rStorePrivFault.cpu.mem.read64 0x8008 = oldHi ∧
    rStorePrivUao.cpu.pc = 0x400004 ∧
    rStorePrivUao.cpu.mem.read64 0x8000 = 0xAAAAAAAAAAAAAAAA ∧
    rStorePrivUao.cpu.mem.read64 0x8008 = 0xBBBBBBBBBBBBBBBB ∧
    rXUser.cpu.pc = 0x400004 ∧
    rXUser.cpu.getReg (x 2) = oldLo ∧
    rXUser.cpu.exclusive = some 0x1000 ∧
    rXPrivFault.cpu.pc = 0x500200 ∧
    rXPrivFault.sys.esrEl1 = 0x9000000F ∧
    rXPrivFault.cpu.getReg (x 2) = 0xDEAD ∧
    rXPrivUao.cpu.pc = 0x400004 ∧
    rXPrivUao.cpu.getReg (x 2) = oldLo ∧
    rXPrivUao.cpu.exclusive = some 0x1000 := by
  native_decide
