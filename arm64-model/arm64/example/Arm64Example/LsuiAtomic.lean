-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_LSUI unprivileged atomic instructions LDTADD/LDTCLR/LDTSET and the
    STTADD/STTCLR/STTSET aliases: encodings, acquire/release variants,
    32/64-bit read-modify-write semantics, and UAO-sensitive MMU privilege. -/

def lsuiI (bits : UInt32) (op : AtomicOp) (acquire release : Bool)
    (rs rt rn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.unprivAtomicOp bits op acquire release rs rt rn)))

def lsuiEncodingSamples : List (Instr × UInt32) :=
  [ (lsuiI 32 .ldadd false false (x 1) (x 2) (x 3), 0x19210462)
  , (lsuiI 64 .ldadd false false (x 1) (x 2) (x 3), 0x59210462)
  , (lsuiI 32 .ldadd true false (x 1) (x 2) (x 3), 0x19A10462)
  , (lsuiI 64 .ldadd false true (x 1) (x 2) (x 3), 0x59610462)
  , (lsuiI 64 .ldadd true true (x 1) (x 2) (x 3), 0x59E10462)
  , (lsuiI 32 .ldclr false false (x 1) (x 2) (x 3), 0x19211462)
  , (lsuiI 64 .ldclr false true (x 1) (x 2) (x 3), 0x59611462)
  , (lsuiI 32 .ldset false false (x 1) (x 2) (x 3), 0x19213462)
  , (lsuiI 64 .ldset true true (x 1) (x 2) (x 3), 0x59E13462)
  , (lsuiI 32 .ldadd false false (x 1) (x 31) (x 3), 0x1921047F)
  , (lsuiI 64 .ldadd false true (x 1) (x 31) (x 3), 0x5961047F)
  , (lsuiI 64 .ldclr false false (x 1) (x 31) (x 3), 0x5921147F)
  , (lsuiI 64 .ldset false false (x 1) (x 31) (x 3), 0x5921347F)
  ]

theorem lsui_encodings :
    lsuiEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? 0x19212462 = none ∧
    decode? 0x59212462 = none := by
  native_decide

def lsuiRun (s : State) (i : Instr) : State :=
  let s0 := { s with pc := 0x2000,
                     mem := Memory.write32 s.mem 0x2000 (encode i) }
  match step s0 with
  | .running s' => s'
  | _ => {}

theorem lsui_pure_semantics :
    let m32 := Memory.write64 Memory.zero 0x9000 0x11223344FFFFFFFE
    let rAdd32 := lsuiRun
      { mem := m32
        regs := (((RegFile.zero.set (x 1) 0xFFFFFFFF00000003).set
          (x 2) 0xAAAA).set (x 3) 0x9000) }
      (lsuiI 32 .ldadd false false (x 1) (x 2) (x 3))
    let rClr64 := lsuiRun
      { mem := Memory.write64 Memory.zero 0x9000 0xFFFFFFFFFFFFFFFF
        regs := ((RegFile.zero.set (x 1) 0x0000FFFF0000FFFF).set
          (x 3) 0x9000).set (x 2) 0 }
      (lsuiI 64 .ldclr false false (x 1) (x 2) (x 3))
    let rSet64 := lsuiRun
      { mem := Memory.write64 Memory.zero 0x9000 0x00000000F0000000
        regs := ((RegFile.zero.set (x 1) 0x8000000080000000).set
          (x 3) 0x9000).set (x 2) 0 }
      (lsuiI 64 .ldset false false (x 1) (x 2) (x 3))
    let rAlias := lsuiRun
      { mem := m32
        regs := (((RegFile.zero.set (x 1) 0xFFFFFFFF00000003).set
          (x 2) 0xAAAA).set (x 3) 0x9000) }
      (lsuiI 32 .ldadd false false (x 1) (x 31) (x 3))
    rAdd32.getReg (x 2) = 0x00000000FFFFFFFE ∧
    rAdd32.getReg (x 3) = 0x9000 ∧
    rAdd32.pc = 0x2004 ∧
    rAdd32.mem.read64 0x9000 = 0x1122334400000001 ∧
    rClr64.getReg (x 2) = 0xFFFFFFFFFFFFFFFF ∧
    rClr64.mem.read64 0x9000 = 0xFFFF0000FFFF0000 ∧
    rSet64.getReg (x 2) = 0x00000000F0000000 ∧
    rSet64.mem.read64 0x9000 = 0x80000000F0000000 ∧
    rAlias.getReg (x 2) = 0xAAAA ∧
    rAlias.getReg (x 31) = 0 ∧
    rAlias.mem.read64 0x9000 = 0x1122334400000001 := by
  native_decide

def lsuiMmuMem (leaf : UInt64) (instr : UInt32) (old : UInt64) : Memory :=
  let mem := Memory.zero.write64 0x1000 0x2003
  let mem := mem.write64 0x2000 0x3003
  let mem := mem.write64 0x3000 0x4003
  let mem := mem.write64 0x4008 leaf
  let mem := mem.write64 0x8000 old
  let mem := mem.write32 0x400000 instr
  mem.write32 0x400004 (encode .nop)

def lsuiMmuState (leaf : UInt64) (instr : UInt32) (old operand : UInt64)
    (pan uao : Bool) : MachineState :=
  { cpu := { pc := 0x400000, sp := 0x7FFF_F000,
             mem := lsuiMmuMem leaf instr old,
             regs := (((RegFile.zero.set (x 1) 0x1000).set (x 3) operand).set
               (x 4) 0xDEAD) }
    sys := { currentEl := .el1,
             pstate := { el := .el1, spSel := true, i := true,
                         pan := pan, uao := uao },
             vbarEl1 := 0x500000, sctlrEl1 := 1, ttbr0El1 := 0x1000 } }

def lsuiMmuStep (m : MachineState) : MachineState :=
  match stepSystemMmu m with
  | .running m' => m'
  | _ => {}

def lsuiLeafUser : UInt64 := 0x8443
def lsuiLeafPriv : UInt64 := 0x8403

theorem lsui_unpriv_mmu_uao_and_pan :
    let wAdd := encode (lsuiI 32 .ldadd false false (x 3) (x 4) (x 1))
    let wSet := encode (lsuiI 64 .ldset false false (x 3) (x 4) (x 1))
    let old := 0x11223344FFFFFFFE
    let rUser := lsuiMmuStep
      (lsuiMmuState lsuiLeafUser wAdd old 3 false false)
    let rPrivFault := lsuiMmuStep
      (lsuiMmuState lsuiLeafPriv wAdd old 3 false false)
    let rPrivUao := lsuiMmuStep
      (lsuiMmuState lsuiLeafPriv wAdd old 3 false true)
    let rUserPan := lsuiMmuStep
      (lsuiMmuState lsuiLeafUser wAdd old 3 true true)
    let rUserUaoNoPan := lsuiMmuStep
      (lsuiMmuState lsuiLeafUser wAdd old 3 false true)
    let rSet64 := lsuiMmuStep
      (lsuiMmuState lsuiLeafUser wSet 0x1122334455667788
        0x8000000000000001 false false)
    rUser.cpu.pc = 0x400004 ∧
    rUser.cpu.getReg (x 4) = 0x00000000FFFFFFFE ∧
    rUser.cpu.mem.read64 0x8000 = 0x1122334400000001 ∧
    rUser.tlb.entries.length = 1 ∧
    rPrivFault.cpu.pc = 0x500200 ∧
    rPrivFault.sys.farEl1 = 0x1000 ∧
    rPrivFault.sys.elrEl1 = 0x400000 ∧
    rPrivFault.sys.esrEl1 = 0x9000000F ∧
    rPrivFault.cpu.getReg (x 4) = 0xDEAD ∧
    rPrivFault.cpu.mem.read64 0x8000 = old ∧
    rPrivUao.cpu.pc = 0x400004 ∧
    rPrivUao.cpu.getReg (x 4) = 0x00000000FFFFFFFE ∧
    rPrivUao.cpu.mem.read64 0x8000 = 0x1122334400000001 ∧
    rUserPan.cpu.pc = 0x500200 ∧
    rUserPan.sys.esrEl1 = 0x9000000F ∧
    rUserPan.cpu.getReg (x 4) = 0xDEAD ∧
    rUserPan.cpu.mem.read64 0x8000 = old ∧
    rUserUaoNoPan.cpu.pc = 0x400004 ∧
    rUserUaoNoPan.cpu.getReg (x 4) = 0x00000000FFFFFFFE ∧
    rUserUaoNoPan.cpu.mem.read64 0x8000 = 0x1122334400000001 ∧
    rSet64.cpu.pc = 0x400004 ∧
    rSet64.cpu.getReg (x 4) = 0x1122334455667788 ∧
    rSet64.cpu.mem.read64 0x8000 = 0x9122334455667789 := by
  native_decide
