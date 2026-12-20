-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! HCR_EL2.TGE routing EL0 exceptions to EL2. -/

def hcrTgeState (el : ExceptionLevel) (hcr : UInt64) : MachineState :=
  { cpu := { pc := 0x1000, flags := { n := true, c := true } }
    sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem hcr_tge_bit_value :
    hcrTgeBit = 0x08000000 := by
  decide +kernel

theorem hcr_tge_routing_matrix :
    let el0Tge := hcrTgeState .el0 hcrTgeBit
    let el0NoTge := hcrTgeState .el0 0
    let el1Tge := hcrTgeState .el1 hcrTgeBit
    exceptionTargetsEl2 el0Tge .synchronous = true ∧
    exceptionTargetsEl2 el0Tge .irq = true ∧
    exceptionTargetsEl2 el0Tge .fiq = true ∧
    exceptionTargetsEl2 el0Tge .serror = true ∧
    exceptionTargetsEl2 el0NoTge .synchronous = false ∧
    exceptionTargetsEl2 el0NoTge .irq = false ∧
    exceptionTargetsEl2 el1Tge .synchronous = false ∧
    exceptionTargetsEl2 el1Tge .irq = false ∧
    exceptionTargetsEl2 (hcrTgeState .el2 0) .synchronous = true ∧
    exceptionTargetsEl2 (hcrTgeState .el3 hcrTgeBit) .synchronous = false := by
  decide +kernel

theorem hcr_tge_svc_enters_el2 :
    let r := takeException (hcrTgeState .el0 hcrTgeBit) .synchronous .lowerA64 0x56000042
    r.sys.currentEl = .el2 ∧
    r.cpu.pc = 0x800400 ∧
    r.sys.elrEl2 = 0x1000 ∧
    r.sys.esrEl2 = 0x56000042 ∧
    r.sys.spsrEl2.el = .el0 ∧
    r.sys.spsrEl2.n = true ∧
    r.sys.pstate.el = .el2 ∧
    r.sys.pstate.i = true := by
  decide +kernel

theorem hcr_tge_irq_vector_and_eret :
    let r := takeException (hcrTgeState .el0 hcrTgeBit) .irq .lowerA64
    r.sys.currentEl = .el2 ∧
    r.cpu.pc = 0x800480 ∧
    r.sys.elrEl2 = 0x1000 ∧
    (eret r).cpu.pc = 0x1000 ∧
    (eret r).sys.currentEl = .el0 ∧
    (eret r).cpu.flags.n = true := by
  decide +kernel

theorem hcr_tge_el0_el1_state_access_routes_to_el2 :
    let r := takeException (hcrTgeState .el0 hcrTgeBit) .serror .lowerA64 0x2F000000
    r.sys.currentEl = .el2 ∧
    r.cpu.pc = 0x800580 ∧
    r.sys.esrEl2 = 0x2F000000 ∧
    r.sys.farEl2 = 0 := by
  decide +kernel

theorem scr_el3_async_precedes_tge :
    let m :=
      { hcrTgeState .el0 (hcrTgeBit ||| hcrImoBit) with
          sys := { (hcrTgeState .el0 (hcrTgeBit ||| hcrImoBit)).sys with
            scrEl3 := scrIrqBit, security := .nonSecure } }
    let r := takeException m .irq .lowerA64 0x22
    r.sys.currentEl = .el3 ∧
    r.cpu.pc = 0x600480 ∧
    r.sys.security = .secure := by
  decide +kernel
