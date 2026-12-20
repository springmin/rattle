-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! HCR_EL2.TSC SMC trap and HCR_EL2.TTLB TLB-maintenance trap predicate. -/

def hcrSmcState (el : ExceptionLevel) (hcr : UInt64) : MachineState :=
  { sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem hcr_tsc_ttlb_bits :
    hcrTscBit = 0x80000 ∧ hcrTtlbBit = 0x2000000 := by
  decide +kernel

theorem hcr_smc_ttlb_trap_matrix :
    let el1Tsc := hcrSmcState .el1 hcrTscBit
    let el1Ttlb := hcrSmcState .el1 hcrTtlbBit
    let el0 := hcrSmcState .el0 (hcrTscBit ||| hcrTtlbBit)
    let el2 := hcrSmcState .el2 (hcrTscBit ||| hcrTtlbBit)
    let el3 := hcrSmcState .el3 (hcrTscBit ||| hcrTtlbBit)
    smcTrapsToEl2 el1Tsc = true ∧
    smcTrapsToEl2 (hcrSmcState .el1 0) = false ∧
    smcTrapsToEl2 el1Ttlb = false ∧
    smcTrapsToEl2 el0 = false ∧
    smcTrapsToEl2 el2 = false ∧
    smcTrapsToEl2 el3 = false ∧
    ttlbTrapsToEl2 el1Ttlb = true ∧
    ttlbTrapsToEl2 (hcrSmcState .el1 0) = false ∧
    ttlbTrapsToEl2 el1Tsc = false ∧
    ttlbTrapsToEl2 el0 = false ∧
    ttlbTrapsToEl2 el2 = false ∧
    ttlbTrapsToEl2 el3 = false := by
  decide +kernel

def hcrSmcStep (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def hcrSmcProgram : Memory :=
  let mem := Memory.zero.write32 0x2000 (encode (.vFp (.misc (.smc 0x1234))))
  mem.write32 0x2004 (encode .nop)

def hcrSmcExecState (el : ExceptionLevel) (hcr : UInt64) : MachineState :=
  { cpu := { pc := 0x2000, mem := hcrSmcProgram }
    sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem hcr_tsc_smc_el1_traps_el2 :
    let r := hcrSmcStep (hcrSmcExecState .el1 hcrTscBit)
    r.sys.currentEl = .el2 ∧
    r.cpu.pc = 0x800400 ∧
    r.sys.elrEl2 = 0x2004 ∧
    r.sys.esrEl2 = esrForSmc 0x1234 ∧
    r.sys.spsrEl2.el = .el1 ∧
    r.sys.pstate.i = true := by
  native_decide

theorem hcr_no_tsc_smc_el1_goes_el3 :
    let r := hcrSmcStep (hcrSmcExecState .el1 0)
    r.sys.currentEl = .el3 ∧
    r.cpu.pc = 0x600400 ∧
    r.sys.elrEl3 = 0x2004 ∧
    r.sys.esrEl3 = esrForSmc 0x1234 ∧
    r.sys.spsrEl3.el = .el1 ∧
    r.sys.security = .secure := by
  native_decide

theorem hcr_ttlb_only_smc_el1_still_goes_el3 :
    let r := hcrSmcStep (hcrSmcExecState .el1 hcrTtlbBit)
    r.sys.currentEl = .el3 ∧
    r.cpu.pc = 0x600400 := by
  native_decide

theorem hcr_tsc_smc_el2_goes_el3 :
    let r := hcrSmcStep (hcrSmcExecState .el2 hcrTscBit)
    r.sys.currentEl = .el3 ∧
    r.cpu.pc = 0x600400 ∧
    r.sys.spsrEl3.el = .el2 := by
  native_decide
