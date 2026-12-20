-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! HCR_EL2.TDZ trap and DC ZVA cache-line zeroing. -/

theorem hcr_tdz_bit :
    hcrTdzBit = 0x10000000 := by
  decide +kernel

theorem dc_zva_encoding_and_roundtrip :
    encode (.vFp (.misc (.dcZva (x 0)))) = 0xD50B7420 ∧
    encode (.vFp (.misc (.dcZva (x 5)))) = 0xD50B7425 ∧
    encode (.vFp (.misc (.dcZva (x 31)))) = 0xD50B743F ∧
    decode? (encode (.vFp (.misc (.dcZva (x 5))))) =
      some (.vFp (.misc (.dcZva (x 5)))) ∧
    decode? (encode (.vFp (.misc (.dcZva (x 31))))) =
      some (.vFp (.misc (.dcZva (x 31)))) := by
  decide +kernel

theorem dc_zva_block_bytes :
    dcZvaBlockBytes = 64 := by
  decide +kernel

def hcrTdzState (el : ExceptionLevel) (hcr : UInt64) : MachineState :=
  { sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem hcr_tdz_pure_matrix :
    dcZvaTrapsToEl2 (hcrTdzState .el1 hcrTdzBit) = true ∧
    dcZvaTrapsToEl2 (hcrTdzState .el0 hcrTdzBit) = true ∧
    dcZvaTrapsToEl2 (hcrTdzState .el1 0) = false ∧
    dcZvaTrapsToEl2 (hcrTdzState .el0 0) = false ∧
    dcZvaTrapsToEl2 (hcrTdzState .el2 hcrTdzBit) = false ∧
    dcZvaTrapsToEl2 (hcrTdzState .el3 hcrTdzBit) = false := by
  decide +kernel

def hcrTdzProgram : Memory :=
  let mem := Memory.zero.write32 0x2000 (encode (.vFp (.misc (.dcZva (x 1)))))
  let mem := mem.write32 0x2004 (encode .nop)
  let mem := mem.write64 0x2FF8 0x5555555555555555
  let mem := mem.write64 0x3040 0x5555555555555555
  let mem := (((((((mem.write64 0x3000 0xAAAAAAAAAAAAAAAA).write64 0x3008 0xAAAAAAAAAAAAAAAA)
    |>.write64 0x3010 0xAAAAAAAAAAAAAAAA).write64 0x3018 0xAAAAAAAAAAAAAAAA)
    |>.write64 0x3020 0xAAAAAAAAAAAAAAAA).write64 0x3028 0xAAAAAAAAAAAAAAAA)
    |>.write64 0x3030 0xAAAAAAAAAAAAAAAA).write64 0x3038 0xAAAAAAAAAAAAAAAA
  mem

def hcrTdzMachine (el : ExceptionLevel) (hcr : UInt64) : MachineState :=
  { cpu := { pc := 0x2000, mem := hcrTdzProgram,
             regs := RegFile.zero.set (x 1) 0x3000 }
    sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr,
             sctlrEl1 := sctlrDzeBit,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def hcrTdzStep (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem hcr_tdz_el1_dc_zva_traps_to_el2 :
    let r := hcrTdzStep (hcrTdzMachine .el1 hcrTdzBit)
    r.sys.currentEl = .el2 ∧
    r.cpu.pc = 0x800400 ∧
    r.sys.elrEl2 = 0x2004 ∧
    r.sys.esrEl2 = esrForDcZvaTrap (x 1) ∧
    r.sys.spsrEl2.el = .el1 ∧
    r.sys.pstate.i = true ∧
    r.cpu.mem.read64 0x3000 = 0xAAAAAAAAAAAAAAAA ∧
    r.cpu.mem.read64 0x3038 = 0xAAAAAAAAAAAAAAAA ∧
    r.cpu.mem.read64 0x2FF8 = 0x5555555555555555 := by
  native_decide

theorem hcr_tdz_el0_dc_zva_traps_to_el2 :
    let r := hcrTdzStep (hcrTdzMachine .el0 hcrTdzBit)
    r.sys.currentEl = .el2 ∧
    r.cpu.pc = 0x800400 ∧
    r.sys.elrEl2 = 0x2004 ∧
    r.sys.esrEl2 = esrForDcZvaTrap (x 1) ∧
    r.sys.spsrEl2.el = .el0 ∧
    r.cpu.mem.read64 0x3000 = 0xAAAAAAAAAAAAAAAA := by
  native_decide

theorem hcr_tdz_off_dc_zva_zeros_block :
    let r := hcrTdzStep (hcrTdzMachine .el1 0)
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x2004 ∧
    r.cpu.mem.read64 0x3000 = 0 ∧
    r.cpu.mem.read64 0x3038 = 0 ∧
    r.cpu.mem.read64 0x2FF8 = 0x5555555555555555 ∧
    r.cpu.mem.read64 0x3040 = 0x5555555555555555 := by
  native_decide

theorem hcr_tdz_el2_dc_zva_not_trapped :
    let r := hcrTdzStep (hcrTdzMachine .el2 hcrTdzBit)
    r.sys.currentEl = .el2 ∧
    r.cpu.pc = 0x2004 ∧
    r.cpu.mem.read64 0x3000 = 0 ∧
    r.cpu.mem.read64 0x3038 = 0 := by
  native_decide

theorem hcr_tdz_el3_dc_zva_not_trapped :
    let r := hcrTdzStep (hcrTdzMachine .el3 hcrTdzBit)
    r.sys.currentEl = .el3 ∧
    r.cpu.pc = 0x2004 ∧
    r.cpu.mem.read64 0x3000 = 0 ∧
    r.cpu.mem.read64 0x3038 = 0 := by
  native_decide

theorem dc_zva_unaligned_zeros_containing_block :
    let s : State :=
      { mem := hcrTdzProgram, regs := RegFile.zero.set (x 1) 0x3011 }
    let r := dcZvaState s (x 1)
    r.mem.read64 0x3000 = 0 ∧
    r.mem.read64 0x3038 = 0 ∧
    r.mem.read64 0x2FF8 = 0x5555555555555555 ∧
    r.mem.read64 0x3040 = 0x5555555555555555 := by
  native_decide

theorem dc_zva_esr_fields :
    esrForDcZvaTrap (x 31) = 0x6317D09F := by
  decide +kernel


/-! DCZID_EL0, SCTLR_EL1.DZE and MMU permission/fault handling for DC ZVA. -/

theorem sctlr_dze_bit :
    sctlrDzeBit = 0x4000 := by
  decide +kernel

theorem dczid_el0_code_and_encoding :
    SysRegId.code .dczidEl0 = 0xD53B00E0 ∧
    encode (.mrs (x 0) .dczidEl0) = 0xD53B00E0 ∧
    encode (.mrs (x 5) .dczidEl0) = 0xD53B00E5 ∧
    decode? (encode (.mrs (x 5) .dczidEl0)) =
      some (.mrs (x 5) .dczidEl0) := by
  decide +kernel

theorem dczid_default_and_block_sizes :
    ({} : SystemRegs).dczidEl0 = 4 ∧
    dcZvaBlockBytesOf 4 = 64 ∧
    dcZvaBlockBytesOf 7 = 512 := by
  decide +kernel

def dczidReadProgram : Memory :=
  let mem := Memory.zero.write32 0x2000 (encode (.mrs (x 5) .dczidEl0))
  mem.write32 0x2004 (encode .nop)

def dczidReadState (v : UInt64) : MachineState :=
  { cpu := { pc := 0x2000, mem := dczidReadProgram }
    sys := { currentEl := .el0, pstate := { el := .el0 }, dczidEl0 := v,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem dczid_el0_readable_at_el0 :
    let r := hcrTdzStep (dczidReadState 7)
    r.sys.currentEl = .el0 ∧
    r.cpu.pc = 0x2004 ∧
    r.cpu.getReg (x 5) = 7 ∧
    r.sys.dczidEl0 = 7 := by
  native_decide

def hcrTdzDzeOffMachine (el : ExceptionLevel) (hcr sctlr : UInt64) : MachineState :=
  let m := hcrTdzMachine el hcr
  { m with sys := { m.sys with sctlrEl1 := sctlr } }

theorem dc_zva_el0_dze_off_undefined :
    let r := hcrTdzStep (hcrTdzDzeOffMachine .el0 hcrTdzBit 0)
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x400400 ∧
    r.sys.elrEl1 = 0x2004 ∧
    r.sys.esrEl1 = esrForUndefinedInstruction ∧
    r.sys.esrEl1 = 0x02000000 ∧
    r.sys.spsrEl1.el = .el0 ∧
    r.sys.pstate.i = true ∧
    r.cpu.mem.read64 0x3000 = 0xAAAAAAAAAAAAAAAA := by
  native_decide

theorem dc_zva_el0_dze_off_undefined_even_with_tdz :
    let r := hcrTdzStep (hcrTdzDzeOffMachine .el0 hcrTdzBit 0)
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x400400 ∧
    r.sys.esrEl1 = 0x02000000 ∧
    r.cpu.mem.read64 0x3000 = 0xAAAAAAAAAAAAAAAA := by
  native_decide

theorem dc_zva_el1_ignores_dze_off :
    let r := hcrTdzStep (hcrTdzDzeOffMachine .el1 0 0)
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x2004 ∧
    r.cpu.mem.read64 0x3000 = 0 := by
  native_decide

def dczid512Program : Memory :=
  let mem := Memory.zero.write32 0x2000 (encode (.vFp (.misc (.dcZva (x 1)))))
  let mem := mem.write32 0x2004 (encode .nop)
  let mem := mem.write64 0x2FF8 0x5555555555555555
  let mem := mem.write64 0x3200 0x5555555555555555
  let mem := mem.write64 0x3000 0xAAAAAAAAAAAAAAAA
  mem.write64 0x31F8 0xAAAAAAAAAAAAAAAA

def dczid512Machine : MachineState :=
  let m := hcrTdzMachine .el1 0
  { m with
      cpu := { m.cpu with mem := dczid512Program }
      sys := { m.sys with dczidEl0 := 7 } }

theorem dc_zva_uses_dczid_block_size_512 :
    let r := hcrTdzStep dczid512Machine
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x2004 ∧
    r.cpu.mem.read64 0x3000 = 0 ∧
    r.cpu.mem.read64 0x31F8 = 0 ∧
    r.cpu.mem.read64 0x2FF8 = 0x5555555555555555 ∧
    r.cpu.mem.read64 0x3200 = 0x5555555555555555 := by
  native_decide

def mmuDcZvaProgram (leaf : UInt64) : Memory :=
  let mem := Memory.zero.write64 0x1000 0x2003
  let mem := mem.write64 0x2000 0x3003
  let mem := mem.write64 0x3000 0x4003
  let mem := mem.write64 0x4008 leaf
  let mem := mem.write64 0x7FF8 0x5555555555555555
  let mem := mem.write64 0x8000 0xAAAAAAAAAAAAAAAA
  let mem := mem.write64 0x8038 0xAAAAAAAAAAAAAAAA
  let mem := mem.write64 0x8040 0x5555555555555555
  let mem := mem.write32 0x400000 (encode (.vFp (.misc (.dcZva (x 1)))))
  mem.write32 0x400004 (encode .nop)

def mmuDcZvaMachine (leaf : UInt64) (va : UInt64) : MachineState :=
  { cpu := { pc := 0x400000, sp := 0x7FFFF000, mem := mmuDcZvaProgram leaf,
             regs := RegFile.zero.set (x 1) va }
    sys := { currentEl := .el1, pstate := { el := .el1, spSel := true, i := false },
             vbarEl1 := 0x500000, sctlrEl1 := 1, ttbr0El1 := 0x1000 } }

def mmuDcZvaStep (m : MachineState) : MachineState :=
  match stepSystemMmu m with
  | .running m' => m'
  | _ => {}

theorem dc_zva_mmu_translated_zero :
    let r := mmuDcZvaStep (mmuDcZvaMachine 0x8403 0x1000)
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x400004 ∧
    r.cpu.mem.read64 0x8000 = 0 ∧
    r.cpu.mem.read64 0x8038 = 0 ∧
    r.cpu.mem.read64 0x7FF8 = 0x5555555555555555 ∧
    r.cpu.mem.read64 0x8040 = 0x5555555555555555 ∧
    r.tlb.entries.length = 1 := by
  native_decide

theorem dc_zva_mmu_permission_fault :
    let r := mmuDcZvaStep (mmuDcZvaMachine 0x8483 0x1000)
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x500200 ∧
    r.sys.elrEl1 = 0x400004 ∧
    r.sys.farEl1 = 0x1000 ∧
    r.sys.esrEl1 = 0x9000000F ∧
    r.sys.pstate.d = true ∧
    r.cpu.mem.read64 0x8000 = 0xAAAAAAAAAAAAAAAA ∧
    r.cpu.mem.read64 0x7FF8 = 0x5555555555555555 := by
  native_decide

theorem dc_zva_mmu_translation_fault :
    let r := mmuDcZvaStep (mmuDcZvaMachine 0x8403 0x9000)
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x500200 ∧
    r.sys.elrEl1 = 0x400004 ∧
    r.sys.farEl1 = 0x9000 ∧
    r.sys.esrEl1 = 0x90000004 ∧
    r.sys.pstate.d = true ∧
    r.cpu.mem.read64 0x8000 = 0xAAAAAAAAAAAAAAAA := by
  native_decide
