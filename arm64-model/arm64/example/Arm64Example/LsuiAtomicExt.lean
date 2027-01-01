-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_LSUI unprivileged compare-and-swap and exclusive instructions:
    CAST/CASAT/CASLT/CASALT, CASPT/CASPAT/CASPALT/CASPLT,
    LDATXR and STTXR/STLTXR with encodings, 64/128-bit compare-swap
    semantics, exclusive monitor load/store, and UAO/PAN-sensitive
    unprivileged stage-1 MMU privilege. -/

def lsuiCasI (isPair acquire release : Bool) (rs rt rn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.unprivCas isPair acquire release rs rt rn)))

def lsuiExclLoadI (bits : UInt32) (rt rn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.unprivExclLoad bits rt rn)))

def lsuiExclStoreI (bits : UInt32) (release : Bool)
    (ws rt rn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.unprivExclStore bits release ws rt rn)))

def lsuiExtEncodingSamples : List (Instr × UInt32) :=
  [ (lsuiCasI false false false (x 0) (x 1) (x 2), 0xC9807C41)
  , (lsuiCasI false true false (x 0) (x 1) (x 2), 0xC9C07C41)
  , (lsuiCasI false false true (x 0) (x 1) (x 2), 0xC980FC41)
  , (lsuiCasI false true true (x 0) (x 1) (x 2), 0xC9C0FC41)
  , (lsuiCasI false false false (x 31) (x 1) (x 2), 0xC99F7C41)
  , (lsuiCasI true false false (x 0) (x 2) (x 4), 0x49807C82)
  , (lsuiCasI true true false (x 0) (x 2) (x 4), 0x49C07C82)
  , (lsuiCasI true false true (x 0) (x 2) (x 4), 0x4980FC82)
  , (lsuiCasI true true true (x 0) (x 2) (x 4), 0x49C0FC82)
  , (lsuiExclLoadI 64 (x 0) (x 1), 0xC95FFC20)
  , (lsuiExclLoadI 32 (x 2) (x 3), 0x895FFC62)
  , (lsuiExclStoreI 64 false (x 2) (x 0) (x 1), 0xC9027C20)
  , (lsuiExclStoreI 32 true (x 2) (x 0) (x 1), 0x8902FC20)
  , (lsuiExclStoreI 64 true (x 3) (x 5) (x 6), 0xC903FCC5)
  ]

theorem lsui_ext_encodings :
    lsuiExtEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    encode (lsuiCasI true false false (x 1) (x 2) (x 4)) = 0 ∧
    encode (lsuiCasI true false false (x 0) (x 3) (x 4)) = 0 ∧
    decode? 0x49817C82 = none ∧
    decode? 0x49807C81 = none := by
  native_decide

def lsuiExtRun (s : State) (i : Instr) : State :=
  let s0 := { s with pc := 0x2000,
                     mem := Memory.write32 s.mem 0x2000 (encode i) }
  match step s0 with
  | .running s' => s'
  | _ => {}

theorem lsui_ext_pure_semantics :
    let old : UInt64 := 0x1122334455667788
    let newVal : UInt64 := 0xAABBCCDDEEFF0011
    let mCast := Memory.write64 Memory.zero 0x9000 old
    let rCastOk := lsuiExtRun
      { mem := mCast
        regs := (((RegFile.zero.set (x 2) old).set (x 3) newVal).set
          (x 1) 0x9000) }
      (lsuiCasI false false false (x 2) (x 3) (x 1))
    let rCastFail := lsuiExtRun
      { mem := mCast
        regs := (((RegFile.zero.set (x 2) 0x1111222233334444).set
          (x 3) newVal).set (x 1) 0x9000) }
      (lsuiCasI false true false (x 2) (x 3) (x 1))
    let oldLo : UInt64 := 0x1111111111111111
    let oldHi : UInt64 := 0x2222222222222222
    let mPair := (Memory.write64 Memory.zero 0x9000 oldLo).write64 0x9008 oldHi
    let rPairOk := lsuiExtRun
      { mem := mPair
        regs := (((((RegFile.zero.set (x 2) oldLo).set (x 3) oldHi).set
          (x 4) 0xAAAAAAAAAAAAAAAA).set (x 5) 0xBBBBBBBBBBBBBBBB).set
          (x 6) 0x9000) }
      (lsuiCasI true false false (x 2) (x 4) (x 6))
    let rPairFail := lsuiExtRun
      { mem := mPair
        regs := (((((RegFile.zero.set (x 2) 1).set (x 3) 2).set
          (x 4) 3).set (x 5) 4).set (x 6) 0x9000) }
      (lsuiCasI true false false (x 2) (x 4) (x 6))
    let mExcl := Memory.write64 Memory.zero 0x9000 0x0123456789ABCDEF
    let rLoad64 := lsuiExtRun
      { mem := mExcl
        regs := ((RegFile.zero.set (x 1) 0x9000).set (x 0) 0xC0DE) }
      (lsuiExclLoadI 64 (x 0) (x 1))
    let mExcl32 := Memory.write64 Memory.zero 0x9000 0xD000000012345678
    let rLoad32 := lsuiExtRun
      { mem := mExcl32
        regs := ((RegFile.zero.set (x 1) 0x9000).set (x 0) 0xC0DE) }
      (lsuiExclLoadI 32 (x 0) (x 1))
    let rStoreOk := lsuiExtRun
      { mem := mExcl, exclusive := some 0x9000
        regs := (((RegFile.zero.set (x 1) 0x9000).set (x 2) 0xDEAD).set
          (x 3) 0x1122334455667788) }
      (lsuiExclStoreI 64 false (x 2) (x 3) (x 1))
    let rStoreFail := lsuiExtRun
      { mem := mExcl, exclusive := none
        regs := (((RegFile.zero.set (x 1) 0x9000).set (x 2) 0xDEAD).set
          (x 3) 0x1122334455667788) }
      (lsuiExclStoreI 64 false (x 2) (x 3) (x 1))
    let rStoreRelOk := lsuiExtRun
      { mem := mExcl, exclusive := some 0x9000
        regs := (((RegFile.zero.set (x 1) 0x9000).set (x 2) 0xDEAD).set
          (x 3) 0x1122334455667788) }
      (lsuiExclStoreI 64 true (x 2) (x 3) (x 1))
    rCastOk.pc = 0x2004 ∧
    rCastOk.getReg (x 2) = old ∧
    rCastOk.mem.read64 0x9000 = newVal ∧
    rCastFail.getReg (x 2) = old ∧
    rCastFail.mem.read64 0x9000 = old ∧
    rPairOk.getReg (x 2) = oldLo ∧
    rPairOk.getReg (x 3) = oldHi ∧
    rPairOk.mem.read64 0x9000 = 0xAAAAAAAAAAAAAAAA ∧
    rPairOk.mem.read64 0x9008 = 0xBBBBBBBBBBBBBBBB ∧
    rPairFail.getReg (x 2) = oldLo ∧
    rPairFail.getReg (x 3) = oldHi ∧
    rPairFail.mem.read64 0x9000 = oldLo ∧
    rPairFail.mem.read64 0x9008 = oldHi ∧
    rLoad64.getReg (x 0) = 0x0123456789ABCDEF ∧
    rLoad64.exclusive = some 0x9000 ∧
    rLoad32.getReg (x 0) = 0x0000000012345678 ∧
    rLoad32.exclusive = some 0x9000 ∧
    rStoreOk.getReg (x 2) = 0 ∧
    rStoreOk.mem.read64 0x9000 = 0x1122334455667788 ∧
    rStoreOk.exclusive = none ∧
    rStoreFail.getReg (x 2) = 1 ∧
    rStoreFail.mem.read64 0x9000 = 0x0123456789ABCDEF ∧
    rStoreFail.exclusive = none ∧
    rStoreRelOk.getReg (x 2) = 0 ∧
    rStoreRelOk.mem.read64 0x9000 = 0x1122334455667788 ∧
    rStoreRelOk.exclusive = none := by
  native_decide

def lsuiExtMmuMem (leaf : UInt64) (instr : UInt32) (old : UInt64) : Memory :=
  let mem := Memory.zero.write64 0x1000 0x2003
  let mem := mem.write64 0x2000 0x3003
  let mem := mem.write64 0x3000 0x4003
  let mem := mem.write64 0x4008 leaf
  let mem := mem.write64 0x8000 old
  let mem := mem.write32 0x400000 instr
  mem.write32 0x400004 (encode .nop)

def lsuiExtMmuState (leaf : UInt64) (instr : UInt32) (old : UInt64)
    (r2 r3 r4 : UInt64) (pan uao : Bool) : MachineState :=
  { cpu := { pc := 0x400000, sp := 0x7FFF_F000,
             mem := lsuiExtMmuMem leaf instr old,
             regs := ((((RegFile.zero.set (x 1) 0x1000).set (x 2) r2).set
               (x 3) r3).set (x 4) r4) }
    sys := { currentEl := .el1,
             pstate := { el := .el1, spSel := true, i := true,
                         pan := pan, uao := uao },
             vbarEl1 := 0x500000, sctlrEl1 := 1, ttbr0El1 := 0x1000 } }

def lsuiExtMmuStep (m : MachineState) : MachineState :=
  match stepSystemMmu m with
  | .running m' => m'
  | _ => {}

def lsuiExtLeafUser : UInt64 := 0x8443
def lsuiExtLeafPriv : UInt64 := 0x8403

theorem lsui_ext_unpriv_mmu_uao_and_pan :
    let old := 0x1111111111111111
    let newVal := 0x2222222222222222
    let wCast := encode (lsuiCasI false false false (x 2) (x 3) (x 1))
    let rCastUser := lsuiExtMmuStep
      (lsuiExtMmuState lsuiExtLeafUser wCast old old newVal 0xDEAD false false)
    let rCastPrivFault := lsuiExtMmuStep
      (lsuiExtMmuState lsuiExtLeafPriv wCast old 0xAAAA newVal 0xDEAD false false)
    let rCastPrivUao := lsuiExtMmuStep
      (lsuiExtMmuState lsuiExtLeafPriv wCast old old newVal 0xDEAD false true)
    let rCastUserPan := lsuiExtMmuStep
      (lsuiExtMmuState lsuiExtLeafUser wCast old old newVal 0xDEAD true true)
    let rLoadUser := lsuiExtMmuStep
      (lsuiExtMmuState lsuiExtLeafUser
        (encode (lsuiExclLoadI 64 (x 4) (x 1))) old old newVal 0xDEAD false false)
    let rLoadPrivFault := lsuiExtMmuStep
      (lsuiExtMmuState lsuiExtLeafPriv
        (encode (lsuiExclLoadI 64 (x 4) (x 1))) old old newVal 0xDEAD false false)
    let rStoreUser := lsuiExtMmuStep
      { lsuiExtMmuState lsuiExtLeafUser
          (encode (lsuiExclStoreI 64 false (x 2) (x 3) (x 1)))
          old old newVal 0xDEAD false false with
        cpu := { (lsuiExtMmuState lsuiExtLeafUser
          (encode (lsuiExclStoreI 64 false (x 2) (x 3) (x 1)))
          old old newVal 0xDEAD false false).cpu with
          exclusive := some 0x1000 } }
    rCastUser.cpu.pc = 0x400004 ∧
    rCastUser.cpu.getReg (x 2) = old ∧
    rCastUser.cpu.mem.read64 0x8000 = newVal ∧
    rCastUser.tlb.entries.length = 1 ∧
    rCastPrivFault.cpu.pc = 0x500200 ∧
    rCastPrivFault.sys.farEl1 = 0x1000 ∧
    rCastPrivFault.sys.elrEl1 = 0x400000 ∧
    rCastPrivFault.sys.esrEl1 = 0x9000000F ∧
    rCastPrivFault.cpu.getReg (x 2) = 0xAAAA ∧
    rCastPrivFault.cpu.mem.read64 0x8000 = old ∧
    rCastPrivUao.cpu.pc = 0x400004 ∧
    rCastPrivUao.cpu.mem.read64 0x8000 = newVal ∧
    rCastUserPan.cpu.pc = 0x500200 ∧
    rCastUserPan.sys.esrEl1 = 0x9000000F ∧
    rCastUserPan.cpu.mem.read64 0x8000 = old ∧
    rLoadUser.cpu.pc = 0x400004 ∧
    rLoadUser.cpu.getReg (x 4) = old ∧
    rLoadUser.cpu.exclusive = some 0x1000 ∧
    rLoadUser.tlb.entries.length = 1 ∧
    rLoadPrivFault.cpu.pc = 0x500200 ∧
    rLoadPrivFault.sys.esrEl1 = 0x9000000F ∧
    rLoadPrivFault.cpu.getReg (x 4) = 0xDEAD ∧
    rStoreUser.cpu.pc = 0x400004 ∧
    rStoreUser.cpu.getReg (x 2) = 0 ∧
    rStoreUser.cpu.mem.read64 0x8000 = newVal ∧
    rStoreUser.cpu.exclusive = none := by
  native_decide
