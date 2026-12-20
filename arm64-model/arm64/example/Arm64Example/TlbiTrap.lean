-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! TLBI VMALLE1/VAE1 execution and HCR_EL2.TTLB EL1 traps. -/

theorem tlbi_vmalle1_encodes :
    encode (.vFp (.misc (.tlbi false false (x 31)))) = 0xD508871F := by
  decide +kernel

theorem tlbi_vmalle1is_encodes :
    encode (.vFp (.misc (.tlbi false true (x 31)))) = 0xD508831F := by
  decide +kernel

theorem tlbi_vae1_encodes :
    encode (.vFp (.misc (.tlbi true false (x 5)))) = 0xD5088725 := by
  decide +kernel

theorem tlbi_vae1is_encodes :
    encode (.vFp (.misc (.tlbi true true (x 5)))) = 0xD5088325 := by
  decide +kernel

theorem tlbi_roundtrips :
    decode? (encode (.vFp (.misc (.tlbi false false (x 31))))) =
      some (.vFp (.misc (.tlbi false false (x 31)))) ∧
    decode? (encode (.vFp (.misc (.tlbi false true (x 31))))) =
      some (.vFp (.misc (.tlbi false true (x 31)))) ∧
    decode? (encode (.vFp (.misc (.tlbi true false (x 5))))) =
      some (.vFp (.misc (.tlbi true false (x 5)))) ∧
    decode? (encode (.vFp (.misc (.tlbi true true (x 5))))) =
      some (.vFp (.misc (.tlbi true true (x 5)))) := by
  decide +kernel

def tlbiVmalleProgram : Memory :=
  let mem := Memory.zero.write32 0x2000
    (encode (.vFp (.misc (.tlbi false false (x 31)))))
  mem.write32 0x2004 (encode .nop)

def tlbiVaeProgram : Memory :=
  let mem := Memory.zero.write32 0x2000
    (encode (.vFp (.misc (.tlbi true false (x 1)))))
  mem.write32 0x2004 (encode .nop)

def tlbiVaeIsProgram : Memory :=
  let mem := Memory.zero.write32 0x2000
    (encode (.vFp (.misc (.tlbi true true (x 1)))))
  mem.write32 0x2004 (encode .nop)

def tlbiTwoEntries : TlbState :=
  (({ } : TlbState).insert 0x1000 0x8000 0x403).insert 0x2000 0x9000 0x403

def tlbiState (el : ExceptionLevel) (hcr : UInt64) (mem : Memory)
    (tlb : TlbState := tlbiTwoEntries) : MachineState :=
  { cpu := { pc := 0x2000, mem := mem,
             regs := RegFile.zero.set (x 1) 0x1234 }
    sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 }
    tlb := tlb }

def tlbiStep (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem tlbi_vmalle1_el1_invalidates_all :
    let r := tlbiStep (tlbiState .el1 0 tlbiVmalleProgram)
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x2004 ∧
    r.tlb.entries = [] := by
  native_decide

theorem tlbi_vae1_el1_invalidates_one_page :
    let r := tlbiStep (tlbiState .el1 0 tlbiVaeProgram)
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x2004 ∧
    r.tlb.lookup 0x1000 = none ∧
    r.tlb.lookup 0x2000 = some { vaPage := 0x2000, paPage := 0x9000, attrs := 0x403 } ∧
    r.tlb.entries.length = 1 := by
  native_decide

theorem tlbi_vae1is_el1_invalidates_one_page :
    let r := tlbiStep (tlbiState .el1 0 tlbiVaeIsProgram)
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x2004 ∧
    r.tlb.lookup 0x1000 = none ∧
    r.tlb.lookup 0x2000 = some { vaPage := 0x2000, paPage := 0x9000, attrs := 0x403 } := by
  native_decide

theorem tlbi_ttlb_vmalle1_traps_el2 :
    let r := tlbiStep (tlbiState .el1 hcrTtlbBit tlbiVmalleProgram)
    r.sys.currentEl = .el2 ∧
    r.cpu.pc = 0x800400 ∧
    r.sys.elrEl2 = 0x2004 ∧
    r.sys.esrEl2 = esrForTlbiTrap false false (x 31) ∧
    r.sys.spsrEl2.el = .el1 ∧
    r.sys.pstate.i = true ∧
    r.tlb.entries.length = 2 := by
  native_decide

theorem tlbi_ttlb_vae1_traps_el2 :
    let r := tlbiStep (tlbiState .el1 hcrTtlbBit tlbiVaeProgram)
    r.sys.currentEl = .el2 ∧
    r.cpu.pc = 0x800400 ∧
    r.sys.elrEl2 = 0x2004 ∧
    r.sys.esrEl2 = esrForTlbiTrap true false (x 1) ∧
    r.tlb.lookup 0x1000 = some { vaPage := 0x1000, paPage := 0x8000, attrs := 0x403 } ∧
    r.tlb.entries.length = 2 := by
  native_decide

theorem tlbi_el0_traps_el1 :
    let r := tlbiStep (tlbiState .el0 0 tlbiVmalleProgram)
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x400400 ∧
    r.sys.elrEl1 = 0x2004 ∧
    r.sys.esrEl1 = esrForTlbiTrap false false (x 31) ∧
    r.tlb.entries.length = 2 := by
  native_decide

theorem tlbi_ttlb_el2_executes :
    let r := tlbiStep (tlbiState .el2 hcrTtlbBit tlbiVmalleProgram)
    r.sys.currentEl = .el2 ∧
    r.cpu.pc = 0x2004 ∧
    r.tlb.entries = [] := by
  native_decide
