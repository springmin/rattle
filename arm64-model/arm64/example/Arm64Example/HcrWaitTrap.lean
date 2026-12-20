-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! HCR_EL2.TWI/TWE traps for EL1 WFI/WFE. -/

def hcrWaitState (el : ExceptionLevel) (hcr : UInt64) : MachineState :=
  { sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem hcr_twi_twe_bits :
    hcrTwiBit = 0x2000 ∧ hcrTweBit = 0x4000 ∧ esrForWaitTrap = 0x06000000 := by
  decide +kernel

theorem hcr_wait_trap_matrix :
    let twi := hcrWaitState .el1 hcrTwiBit
    let twe := hcrWaitState .el1 hcrTweBit
    let both := hcrWaitState .el1 (hcrTwiBit ||| hcrTweBit)
    waitTrapsToEl2 twi false = true ∧
    waitTrapsToEl2 twi true = false ∧
    waitTrapsToEl2 twe true = true ∧
    waitTrapsToEl2 twe false = false ∧
    waitTrapsToEl2 both false = true ∧
    waitTrapsToEl2 both true = true ∧
    waitTrapsToEl2 (hcrWaitState .el1 0) false = false ∧
    waitTrapsToEl2 (hcrWaitState .el0 (hcrTwiBit ||| hcrTweBit)) false = false ∧
    waitTrapsToEl2 (hcrWaitState .el2 (hcrTwiBit ||| hcrTweBit)) true = false ∧
    waitTrapsToEl2 (hcrWaitState .el3 (hcrTwiBit ||| hcrTweBit)) false = false := by
  decide +kernel

def hcrWaitStep (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def hcrWfiProgram : Memory :=
  let mem := Memory.zero.write32 0x2000 (encode (.vFp (.misc (.hint 3))))
  mem.write32 0x2004 (encode .nop)

def hcrWfeProgram : Memory :=
  let mem := Memory.zero.write32 0x2000 (encode (.vFp (.misc (.hint 2))))
  mem.write32 0x2004 (encode .nop)

def hcrWaitExecState (el : ExceptionLevel) (hcr : UInt64) (mem : Memory) : MachineState :=
  { cpu := { pc := 0x2000, mem := mem }
    sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem hcr_twi_wfi_traps_el2 :
    let r := hcrWaitStep (hcrWaitExecState .el1 hcrTwiBit hcrWfiProgram)
    r.sys.currentEl = .el2 ∧
    r.cpu.pc = 0x800400 ∧
    r.sys.elrEl2 = 0x2004 ∧
    r.sys.esrEl2 = esrForWaitTrap ∧
    r.sys.spsrEl2.el = .el1 ∧
    r.sys.pstate.i = true := by
  native_decide

theorem hcr_twe_wfe_traps_el2 :
    let r := hcrWaitStep (hcrWaitExecState .el1 hcrTweBit hcrWfeProgram)
    r.sys.currentEl = .el2 ∧
    r.cpu.pc = 0x800400 ∧
    r.sys.elrEl2 = 0x2004 ∧
    r.sys.esrEl2 = esrForWaitTrap ∧
    r.sys.spsrEl2.el = .el1 := by
  native_decide

theorem hcr_twi_only_wfi_not_wfe :
    let r := hcrWaitStep (hcrWaitExecState .el1 hcrTwiBit hcrWfeProgram)
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x2004 := by
  native_decide

theorem hcr_twe_only_wfe_not_wfi :
    let r := hcrWaitStep (hcrWaitExecState .el1 hcrTweBit hcrWfiProgram)
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x2004 := by
  native_decide

theorem hcr_wait_no_trap_is_noop :
    let r := hcrWaitStep (hcrWaitExecState .el1 0 hcrWfiProgram)
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x2004 := by
  native_decide

theorem hcr_wait_el2_not_trapped :
    let r := hcrWaitStep (hcrWaitExecState .el2 hcrTwiBit hcrWfiProgram)
    r.sys.currentEl = .el2 ∧
    r.cpu.pc = 0x2004 := by
  native_decide
