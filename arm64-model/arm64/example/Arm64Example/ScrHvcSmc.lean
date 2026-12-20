-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SCR_EL3.HCE and SCR_EL3.SMD disabling HVC/SMC at EL0/EL1. -/

theorem scr_hce_smd_bits :
    scrSmdBit = 0x80 ∧ scrHceBit = 0x100 := by
  decide +kernel

def hvcDisableProgram : Memory :=
  let mem := Memory.zero.write32 0x3000 (encode (.vFp (.misc (.hvc 0x1234))))
  mem.write32 0x3004 (encode .nop)

def hvcDisableState (el : ExceptionLevel) (scr : UInt64) (spSel : Bool) : MachineState :=
  { cpu := { pc := 0x3000, mem := hvcDisableProgram }
    sys := { currentEl := el, pstate := { el := el, spSel := spSel }, scrEl3 := scr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def hvcStep (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem scr_hce_enabled_hvc_enters_el2 :
    let r := hvcStep (hvcDisableState .el1 scrHceBit true)
    r.sys.currentEl = .el2 ∧
    r.cpu.pc = 0x800400 ∧
    r.sys.elrEl2 = 0x3004 ∧
    r.sys.esrEl2 = 0x5A001234 := by
  native_decide

theorem scr_hce_disabled_hvc_el1_undefined_to_el1 :
    let r := hvcStep (hvcDisableState .el1 0 true)
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x400200 ∧
    r.sys.elrEl1 = 0x3004 ∧
    r.sys.esrEl1 = esrForUndefinedInstruction ∧
    r.sys.esrEl1 = 0x02000000 ∧
    r.sys.pstate.i = true := by
  native_decide

theorem scr_hce_disabled_hvc_el0_undefined_to_el1 :
    let r := hvcStep (hvcDisableState .el0 0 false)
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x400400 ∧
    r.sys.elrEl1 = 0x3004 ∧
    r.sys.esrEl1 = 0x02000000 ∧
    r.sys.spsrEl1.el = .el0 := by
  native_decide

theorem scr_smd_only_hvc_el1_enabled :
    let r := hvcStep (hvcDisableState .el1 scrSmdBit true)
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x400200 ∧
    r.sys.esrEl1 = 0x02000000 := by
  native_decide

def smcDisableProgram : Memory :=
  let mem := Memory.zero.write32 0x4000 (encode (.vFp (.misc (.smc 0xABCD))))
  mem.write32 0x4004 (encode .nop)

def smcDisableState (el : ExceptionLevel) (scr hcr : UInt64) (spSel : Bool) :
    MachineState :=
  { cpu := { pc := 0x4000, mem := smcDisableProgram }
    sys := { currentEl := el, pstate := { el := el, spSel := spSel }, scrEl3 := scr,
             hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def smcStep (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem scr_smd_disabled_smc_el1_undefined_to_el1 :
    let r := smcStep (smcDisableState .el1 scrSmdBit 0 true)
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x400200 ∧
    r.sys.elrEl1 = 0x4004 ∧
    r.sys.esrEl1 = esrForUndefinedInstruction ∧
    r.sys.pstate.i = true := by
  native_decide

theorem scr_smd_disabled_smc_el0_undefined_to_el1 :
    let r := smcStep (smcDisableState .el0 scrSmdBit 0 false)
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x400400 ∧
    r.sys.elrEl1 = 0x4004 ∧
    r.sys.esrEl1 = 0x02000000 ∧
    r.sys.spsrEl1.el = .el0 := by
  native_decide

theorem scr_smd_disabled_precedes_hcr_tsc_trap :
    let r := smcStep (smcDisableState .el1 scrSmdBit hcrTscBit true)
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x400200 ∧
    r.sys.esrEl1 = 0x02000000 ∧
    r.sys.elrEl1 = 0x4004 := by
  native_decide

theorem scr_smd_off_smc_el1_enters_el3 :
    let r := smcStep (smcDisableState .el1 0 0 true)
    r.sys.currentEl = .el3 ∧
    r.cpu.pc = 0x600400 ∧
    r.sys.elrEl3 = 0x4004 ∧
    r.sys.esrEl3 = 0x5E00ABCD := by
  native_decide

theorem scr_smd_disabled_smc_el2_still_enters_el3 :
    let r := smcStep (smcDisableState .el2 scrSmdBit 0 true)
    r.sys.currentEl = .el3 ∧
    r.cpu.pc = 0x600400 ∧
    r.sys.elrEl3 = 0x4004 ∧
    r.sys.spsrEl3.el = .el2 := by
  native_decide
