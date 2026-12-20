-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! HCR_EL2 IMO/FMO/AMO routing and EL2 exception entry/return. -/

def hcrRouteBase (hcr : UInt64) : MachineState :=
  { cpu := { pc := 0x1000, flags := { n := true, z := false, c := true, v := false } }
    sys := { currentEl := .el1, pstate := { el := .el1, spSel := true },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000,
             hcrEl2 := hcr } }

theorem hcr_routing_bit_values :
    hcrFmoBit = 8 ∧ hcrImoBit = 16 ∧ hcrAmoBit = 32 := by
  decide +kernel

theorem exception_targets_el2_matrix :
    exceptionTargetsEl2 (hcrRouteBase hcrImoBit) .irq = true ∧
    exceptionTargetsEl2 (hcrRouteBase hcrImoBit) .fiq = false ∧
    exceptionTargetsEl2 (hcrRouteBase hcrFmoBit) .fiq = true ∧
    exceptionTargetsEl2 (hcrRouteBase hcrAmoBit) .serror = true ∧
    exceptionTargetsEl2 (hcrRouteBase 0) .irq = false ∧
    exceptionTargetsEl2 (hcrRouteBase hcrImoBit) .synchronous = false ∧
    exceptionTargetsEl2
      { hcrRouteBase hcrImoBit with sys := { (hcrRouteBase hcrImoBit).sys with currentEl := .el3 } }
      .irq = false := by
  decide +kernel

def irqRoute2 : MachineState :=
  takeException (hcrRouteBase hcrImoBit) .irq .lowerA64 0x1234 0x5678

theorem hcr_imo_routes_irq_to_el2 :
    irqRoute2.sys.currentEl = .el2 ∧
    irqRoute2.cpu.pc = 0x800480 ∧
    irqRoute2.sys.elrEl2 = 0x1000 ∧
    irqRoute2.sys.spsrEl2.el = .el1 ∧
    irqRoute2.sys.spsrEl2.n = true ∧
    irqRoute2.sys.pstate.el = .el2 ∧
    (irqRoute2.sys.pstate.d && irqRoute2.sys.pstate.a &&
      irqRoute2.sys.pstate.i && irqRoute2.sys.pstate.f) ∧
    irqRoute2.sys.esrEl2 = 0x1234 ∧
    irqRoute2.sys.farEl2 = 0x5678 := by
  decide +kernel

theorem hcr_imo_routed_irq_eret :
    let r := eret irqRoute2
    r.cpu.pc = 0x1000 ∧ r.sys.currentEl = .el1 ∧
      r.cpu.flags.n = true ∧ r.cpu.flags.c = true := by
  decide +kernel

theorem hcr_fmo_serror_vectors :
    let fiq := takeException (hcrRouteBase hcrFmoBit) .fiq .lowerA64
    let serr := takeException (hcrRouteBase hcrAmoBit) .serror .lowerA64
    fiq.sys.currentEl = .el2 ∧ fiq.cpu.pc = 0x800500 ∧
    serr.sys.currentEl = .el2 ∧ serr.cpu.pc = 0x800580 := by
  decide +kernel

theorem hcr_non_routed_kinds_stay_el1 :
    let fiq := takeException (hcrRouteBase hcrImoBit) .fiq .lowerA64
    let sync := takeException (hcrRouteBase (hcrImoBit ||| hcrFmoBit ||| hcrAmoBit))
      .synchronous .lowerA64
    fiq.sys.currentEl = .el1 ∧ fiq.cpu.pc = 0x400500 ∧
    sync.sys.currentEl = .el1 ∧ sync.cpu.pc = 0x400400 := by
  decide +kernel

theorem scr_el3_precedes_hcr_el2_routing :
    let m :=
      { hcrRouteBase (hcrImoBit ||| hcrFmoBit) with
          sys := { (hcrRouteBase (hcrImoBit ||| hcrFmoBit)).sys with
            scrEl3 := scrIrqBit ||| scrNsBit, security := .nonSecure } }
    let r := takeException m .irq .lowerA64 0x2222
    r.sys.currentEl = .el3 ∧ r.cpu.pc = 0x600480 ∧
    r.sys.security = .secure := by
  decide +kernel

def el2ExecState : MachineState :=
  { cpu := { pc := 0x2000, flags := { z := true } }
    sys := { currentEl := .el2, pstate := { el := .el2, spSel := true },
             vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem el2_exception_stays_el2 :
    let r := takeException el2ExecState .irq .currentSPx 0x33
    r.sys.currentEl = .el2 ∧ r.cpu.pc = 0x800280 ∧
    r.sys.elrEl2 = 0x2000 ∧ r.sys.spsrEl2.el = .el2 ∧
    (eret r).cpu.pc = 0x2000 ∧ (eret r).sys.currentEl = .el2 := by
  decide +kernel
