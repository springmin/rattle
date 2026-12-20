-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! HCR_EL2.TACR trap for EL1 ACTLR_EL1 accesses. -/

theorem hcr_tacr_bit :
    hcrTacrBit = 0x200000 := by
  decide +kernel

theorem actlr_el1_code_and_encoding :
    SysRegId.code .actlrEl1 = 0xD5381020 ∧
    encode (.msr .actlrEl1 (x 7)) = 0xD5181027 ∧
    encode (.mrs (x 5) .actlrEl1) = 0xD5381025 := by
  decide +kernel

theorem actlr_el1_roundtrip :
    decode? (encode (.msr .actlrEl1 (x 7))) = some (.msr .actlrEl1 (x 7)) ∧
    decode? (encode (.mrs (x 5) .actlrEl1)) = some (.mrs (x 5) .actlrEl1) := by
  decide +kernel

def hcrTacrState (el : ExceptionLevel) (hcr : UInt64) : MachineState :=
  { sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem hcr_tacr_trap_pure_matrix :
    let t := hcrTacrState .el1 hcrTacrBit
    let off := hcrTacrState .el1 0
    sysRegTrapTarget t .actlrEl1 true = .toEl2 ∧
    sysRegTrapTarget t .actlrEl1 false = .toEl2 ∧
    sysRegTrapTarget off .actlrEl1 true = .none ∧
    sysRegTrapTarget off .actlrEl1 false = .none ∧
    sysRegTrapTarget (hcrTacrState .el0 hcrTacrBit) .actlrEl1 false = .toEl1 ∧
    sysRegTrapTarget (hcrTacrState .el0 hcrTacrBit) .actlrEl1 true = .toEl1 ∧
    sysRegTrapTarget t .sctlrEl1 true = .none ∧
    sysRegTrapTarget t .mairEl1 false = .none ∧
    sysRegTrapTarget t .ttbr0El1 true = .none ∧
    sysRegTrapTarget (hcrTacrState .el2 hcrTacrBit) .actlrEl1 true = .none ∧
    sysRegTrapTarget (hcrTacrState .el3 hcrTacrBit) .actlrEl1 false = .none := by
  decide +kernel

def hcrTacrStep (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def tacrWriteProgram : Memory :=
  let mem := Memory.zero.write32 0x2000 (encode (.msr .actlrEl1 (x 1)))
  mem.write32 0x2004 (encode .nop)

def tacrWriteState (hcr : UInt64) : MachineState :=
  { cpu := { pc := 0x2000, mem := tacrWriteProgram,
             regs := (RegFile.zero.set (x 1) 0x1234) }
    sys := { currentEl := .el1, pstate := { el := .el1 }, hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem hcr_tacr_actlr_write_traps_el2 :
    let r := hcrTacrStep (tacrWriteState hcrTacrBit)
    r.sys.currentEl = .el2 ∧
    r.cpu.pc = 0x800400 ∧
    r.sys.elrEl2 = 0x2004 ∧
    r.sys.esrEl2 = esrForSysRegTrap .actlrEl1 true (x 1) ∧
    r.sys.spsrEl2.el = .el1 ∧
    r.sys.pstate.i = true ∧
    r.sys.actlrEl1 = 0 := by
  native_decide

theorem hcr_tacr_off_allows_actlr_write :
    let r := hcrTacrStep (tacrWriteState 0)
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x2004 ∧
    r.sys.actlrEl1 = 0x1234 := by
  native_decide

def tacrReadProgram : Memory :=
  let mem := Memory.zero.write32 0x2000 (encode (.mrs (x 0) .actlrEl1))
  mem.write32 0x2004 (encode .nop)

def tacrReadState (hcr : UInt64) : MachineState :=
  { cpu := { pc := 0x2000, mem := tacrReadProgram }
    sys := { currentEl := .el1, pstate := { el := .el1 }, hcrEl2 := hcr,
             actlrEl1 := 0xABCD, vbarEl1 := 0x400000,
             vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem hcr_tacr_actlr_read_traps_el2 :
    let r := hcrTacrStep (tacrReadState hcrTacrBit)
    r.sys.currentEl = .el2 ∧
    r.cpu.pc = 0x800400 ∧
    r.sys.elrEl2 = 0x2004 ∧
    r.sys.esrEl2 = esrForSysRegTrap .actlrEl1 false (x 0) ∧
    r.sys.actlrEl1 = 0xABCD ∧
    r.cpu.getReg (x 0) = 0 := by
  native_decide

theorem hcr_tacr_off_allows_actlr_read :
    let r := hcrTacrStep (tacrReadState 0)
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x2004 ∧
    r.cpu.getReg (x 0) = 0xABCD ∧
    r.sys.actlrEl1 = 0xABCD := by
  native_decide

def tacrEl0ReadProgram : Memory :=
  Memory.zero.write32 0x2000 (encode (.mrs (x 0) .actlrEl1))

def tacrEl0ReadState : MachineState :=
  { cpu := { pc := 0x2000, mem := tacrEl0ReadProgram }
    sys := { currentEl := .el0, pstate := { el := .el0 },
             hcrEl2 := hcrTacrBit, actlrEl1 := 0xBEEF,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem hcr_tacr_el0_actlr_read_traps_el1 :
    let r := hcrTacrStep tacrEl0ReadState
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x400400 ∧
    r.sys.elrEl1 = 0x2004 ∧
    r.sys.esrEl1 = esrForSysRegTrap .actlrEl1 false (x 0) ∧
    r.cpu.getReg (x 0) = 0 := by
  native_decide
