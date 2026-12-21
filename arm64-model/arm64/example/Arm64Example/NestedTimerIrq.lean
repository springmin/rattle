-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Nested virtual timer interrupt routing: CNTHCTL_EL2 masking and access
    control, CNTP/CNTV expiry, HCR_EL2 IMO/FMO/AMO and VI/VF/VSE interaction,
    EL1/EL2 routing targets, and vGIC virtual interrupt gating. -/

def ntState (el : ExceptionLevel) (hcr : UInt64) : MachineState :=
  { cpu := { pc := 0x1000, sp := 0x7FFF_F000,
             mem := Memory.zero.write32 0x1000 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000,
             hcrEl2 := hcr } }

def ntPState (el : ExceptionLevel) (hcr : UInt64) : MachineState :=
  { ntState el hcr with timer := { cntpct := 1, cntpCval := 1, cntpCtl := 1 } }

def ntVState (el : ExceptionLevel) (hcr : UInt64) : MachineState :=
  { ntState el hcr with vtimer := { cntpct := 1, cntpCval := 1, cntpCtl := 1 } }

def ntBothState (el : ExceptionLevel) (hcr : UInt64) : MachineState :=
  { ntState el hcr with
      timer := { cntpct := 1, cntpCval := 1, cntpCtl := 1 }
      vtimer := { cntpct := 1, cntpCval := 1, cntpCtl := 1 } }

theorem cnthctl_el2_bits_and_valid_mask :
    cnthctlEcvBit = 0x1000 ∧
    cnthctlEl1NvpctBit = 0x8000 ∧
    cnthctlEl1NvvctBit = 0x10000 ∧
    cnthctlCntvMaskBit = 0x40000 ∧
    cnthctlCntpMaskBit = 0x80000 ∧
    cnthctlEl2ValidMask = 0xFFFFF ∧
    (let m := writeSysReg { sys := { currentEl := .el2, pstate := { el := .el2 } } }
      .cnthctlEl2 0xFFFFFFFFFFFFFFFF
     m.sys.cnthctlEl2 = 0xFFFFF ∧
     readSysReg m .cnthctlEl2 = 0xFFFFF) ∧
    (let m := writeSysReg { sys := { currentEl := .el2, pstate := { el := .el2 } } }
      .cnthctlEl2 0x4444
     m.sys.cnthctlEl2 = 0x4444) := by
  decide +kernel

theorem virtual_interrupt_pending_matrix :
    let s := ntState
    let v := ntVState
    virtualIrqRoutingEnabled (s .el0 hcrImoBit) = true ∧
    virtualIrqRoutingEnabled (s .el1 hcrImoBit) = true ∧
    virtualIrqRoutingEnabled (s .el2 hcrImoBit) = false ∧
    virtualIrqRoutingEnabled (s .el0 (hcrImoBit ||| hcrTgeBit)) = false ∧
    virtualIrqRoutingEnabled (s .el0 0) = false ∧
    virtualIrqPending (v .el0 hcrImoBit) = true ∧
    virtualIrqPending (v .el1 hcrImoBit) = true ∧
    virtualIrqPending (v .el0 0) = false ∧
    virtualIrqPending (v .el0 (hcrImoBit ||| hcrTgeBit)) = false ∧
    virtualIrqPending (v .el2 hcrImoBit) = false ∧
    virtualIrqPending (s .el0 (hcrImoBit ||| hcrViBit)) = true ∧
    virtualIrqPending (s .el0 hcrViBit) = false ∧
    virtualFiqPending (s .el0 (hcrFmoBit ||| hcrVfBit)) = true ∧
    virtualFiqPending (s .el0 hcrVfBit) = false ∧
    virtualFiqPending (s .el0 hcrFmoBit) = false ∧
    virtualFiqPending (s .el2 (hcrFmoBit ||| hcrVfBit)) = false ∧
    virtualSerrorPending (s .el0 (hcrAmoBit ||| hcrVseBit)) = true ∧
    virtualSerrorPending (s .el0 hcrVseBit) = false ∧
    virtualSerrorPending (s .el0 hcrAmoBit) = false ∧
    virtualSerrorPending (s .el2 (hcrAmoBit ||| hcrVseBit)) = false := by
  decide +kernel

theorem cnthctl_timer_mask_matrix :
    let v := ntVState .el0 hcrImoBit
    let maskedV := { v with sys := { v.sys with cnthctlEl2 := cnthctlCntvMaskBit } }
    let maskedP := { v with sys := { v.sys with cnthctlEl2 := cnthctlCntpMaskBit } }
    let nsMasked := { maskedV with sys := { maskedV.sys with security := .nonSecure } }
    virtualTimerPending v = true ∧
    virtualTimerPending maskedV = false ∧
    physicalTimerPending v = false ∧
    (let p := ntPState .el0 hcrImoBit
     let pMasked := { p with sys := { p.sys with cnthctlEl2 := cnthctlCntpMaskBit } }
     physicalTimerPending p = true ∧ physicalTimerPending pMasked = false) ∧
    virtualTimerPending maskedP = true ∧
    virtualTimerPending nsMasked = true := by
  decide +kernel

theorem physical_timer_l1_l2_routing :
    let el1 := tickAndService (ntPState .el0 0) 1
    let el2 := tickAndService (ntPState .el0 hcrImoBit) 1
    let el1sp := tickAndService (ntPState .el1 hcrImoBit) 1
    el1.sys.currentEl = .el1 ∧
    el1.cpu.pc = 0x400480 ∧
    el1.sys.elrEl1 = 0x1000 ∧
    el1.gic.active &&& gicBit 30 ≠ 0 ∧
    el1.gic.pending = 0 ∧
    el1.sys.pstate.i = true ∧
    el2.sys.currentEl = .el2 ∧
    el2.cpu.pc = 0x800480 ∧
    el2.sys.elrEl2 = 0x1000 ∧
    el2.sys.elrEl1 = 0 ∧
    el2.gic.active &&& gicBit 30 ≠ 0 ∧
    el1sp.sys.currentEl = .el2 ∧
    el1sp.cpu.pc = 0x800280 ∧
    el1sp.sys.elrEl2 = 0x1000 := by
  native_decide

theorem virtual_timer_injection_routing :
    let virq := tickAndService (ntVState .el0 hcrImoBit) 1
    let phys := tickAndService (ntVState .el0 0) 1
    let tge := tickAndService (ntVState .el0 (hcrImoBit ||| hcrTgeBit)) 1
    let el2 := tickAndService (ntVState .el2 hcrImoBit) 1
    let both := tickAndService (ntBothState .el0 hcrImoBit) 1
    virq.sys.currentEl = .el1 ∧
    virq.cpu.pc = 0x400480 ∧
    virq.sys.elrEl1 = 0x1000 ∧
    virq.sys.pstate.i = true ∧
    virq.gic.active = 0 ∧
    virq.vtimer.pendingIrq = true ∧
    phys.sys.currentEl = .el1 ∧
    phys.cpu.pc = 0x400480 ∧
    phys.gic.active &&& gicBit 27 ≠ 0 ∧
    phys.vtimer.pendingIrq = true ∧
    tge.sys.currentEl = .el2 ∧
    tge.cpu.pc = 0x800480 ∧
    tge.gic.active &&& gicBit 27 ≠ 0 ∧
    el2.sys.currentEl = .el2 ∧
    el2.cpu.pc = 0x800280 ∧
    el2.gic.active &&& gicBit 27 ≠ 0 ∧
    both.sys.currentEl = .el2 ∧
    both.cpu.pc = 0x800480 ∧
    both.sys.elrEl2 = 0x1000 ∧
    both.gic.active &&& gicBit 30 ≠ 0 ∧
    both.vtimer.pendingIrq = true ∧
    both.timer.pendingIrq = true := by
  native_decide

theorem hcr_vi_forced_virtual_irq :
    let fired := tickAndService (ntState .el0 (hcrImoBit ||| hcrViBit)) 1
    let noImo := tickAndService (ntState .el0 hcrViBit) 1
    let maskedM := { ntState .el0 (hcrImoBit ||| hcrViBit) with
      sys := { (ntState .el0 (hcrImoBit ||| hcrViBit)).sys with
        pstate := { el := .el0, i := true, spSel := true } } }
    let masked := tickAndService maskedM 1
    let atEl2 := tickAndService (ntState .el2 (hcrImoBit ||| hcrViBit)) 1
    let hostEl0 := tickAndService (ntState .el0 (hcrImoBit ||| hcrViBit ||| hcrTgeBit)) 1
    fired.sys.currentEl = .el1 ∧
    fired.cpu.pc = 0x400480 ∧
    fired.sys.elrEl1 = 0x1000 ∧
    fired.sys.pstate.i = true ∧
    fired.gic.active = 0 ∧
    noImo.sys.currentEl = .el0 ∧ noImo.cpu.pc = 0x1000 ∧
    masked.sys.currentEl = .el0 ∧ masked.cpu.pc = 0x1000 ∧
    atEl2.sys.currentEl = .el2 ∧ atEl2.cpu.pc = 0x1000 ∧
    hostEl0.sys.currentEl = .el0 ∧ hostEl0.cpu.pc = 0x1000 := by
  native_decide

theorem hcr_vf_vse_forced_virtual_interrupts :
    let fiq := tickAndService (ntState .el0 (hcrFmoBit ||| hcrVfBit)) 1
    let noFmo := tickAndService (ntState .el0 hcrVfBit) 1
    let fiqMaskedM := { ntState .el0 (hcrFmoBit ||| hcrVfBit) with
      sys := { (ntState .el0 (hcrFmoBit ||| hcrVfBit)).sys with
        pstate := { el := .el0, f := true, spSel := true } } }
    let fiqMasked := tickAndService fiqMaskedM 1
    let serr := tickAndService (ntState .el0 (hcrAmoBit ||| hcrVseBit)) 1
    let noAmo := tickAndService (ntState .el0 hcrVseBit) 1
    let serrMaskedM := { ntState .el0 (hcrAmoBit ||| hcrVseBit) with
      sys := { (ntState .el0 (hcrAmoBit ||| hcrVseBit)).sys with
        pstate := { el := .el0, a := true, spSel := true } } }
    let serrMasked := tickAndService serrMaskedM 1
    fiq.sys.currentEl = .el1 ∧
    fiq.cpu.pc = 0x400500 ∧
    fiq.sys.pstate.f = true ∧
    fiq.gic.active = 0 ∧
    noFmo.sys.currentEl = .el0 ∧ noFmo.cpu.pc = 0x1000 ∧
    fiqMasked.sys.currentEl = .el0 ∧ fiqMasked.cpu.pc = 0x1000 ∧
    serr.sys.currentEl = .el1 ∧
    serr.cpu.pc = 0x400580 ∧
    serr.sys.pstate.a = true ∧
    serr.gic.active = 0 ∧
    noAmo.sys.currentEl = .el0 ∧ noAmo.cpu.pc = 0x1000 ∧
    serrMasked.sys.currentEl = .el0 ∧ serrMasked.cpu.pc = 0x1000 := by
  native_decide

theorem virtual_interrupt_priority_matrix :
    let all := tickAndService (ntState .el0
      (hcrImoBit ||| hcrFmoBit ||| hcrAmoBit ||| hcrViBit ||| hcrVfBit ||| hcrVseBit)) 1
    let fiqIrq := tickAndService (ntState .el0
      (hcrImoBit ||| hcrFmoBit ||| hcrViBit ||| hcrVfBit)) 1
    let irqOnly := tickAndService (ntState .el0
      (hcrImoBit ||| hcrViBit)) 1
    all.sys.currentEl = .el1 ∧ all.cpu.pc = 0x400580 ∧ all.sys.pstate.a = true ∧
    fiqIrq.sys.currentEl = .el1 ∧ fiqIrq.cpu.pc = 0x400500 ∧
    fiqIrq.sys.pstate.f = true ∧
    irqOnly.sys.currentEl = .el1 ∧ irqOnly.cpu.pc = 0x400480 ∧
    irqOnly.sys.pstate.i = true := by
  native_decide

def ntvBase (el2hcr : UInt64) (pstate : PState := { el := .el1 })
    (vgic : GicState := ({} : GicState).raiseIrq 27) : VirtMachineState :=
  { host :=
      { cpu := { pc := 0x1000, sp := 0x7FFF_F000, mem := Memory.zero }
        sys := { currentEl := .el1, pstate := pstate,
                 vbarEl1 := 0x400000, vbarEl2 := 0x800000,
                 security := .secure } }
    el2 := { hcrEl2 := el2hcr, vbarEl2 := 0x800000, inGuest := true }
    vgic := vgic
    vtimer := {} }

theorem nested_vgic_hcr_gating :
    let noImo := (ntvBase hcrVmBit).deliverPendingIrq
    let imo := (ntvBase (hcrVmBit ||| hcrImoBit)).deliverPendingIrq
    let forcedNoImo := ((ntvBase hcrVmBit (vgic := ({} : GicState))).forceVirtualIrq).deliverPendingIrq
    let forced := ((ntvBase (hcrVmBit ||| hcrImoBit) (vgic := ({} : GicState))).forceVirtualIrq).deliverPendingIrq
    let fiqNoFmo := ((ntvBase hcrVmBit (vgic := ({} : GicState))).forceVirtualFiq).deliverPendingIrq
    let fiq := ((ntvBase (hcrVmBit ||| hcrFmoBit) (vgic := ({} : GicState))).forceVirtualFiq).deliverPendingIrq
    let serrNoAmo := ((ntvBase hcrVmBit (vgic := ({} : GicState))).forceVirtualSerror).deliverPendingIrq
    let serr := ((ntvBase (hcrVmBit ||| hcrAmoBit) (vgic := ({} : GicState))).forceVirtualSerror).deliverPendingIrq
    noImo.host.cpu.pc = 0x1000 ∧ noImo.host.sys.currentEl = .el1 ∧
    noImo.vgic.pendingIrq? = some 27 ∧ noImo.vgic.active = 0 ∧
    imo.host.cpu.pc = 0x400080 ∧ imo.host.sys.currentEl = .el1 ∧
    imo.host.sys.pstate.i = true ∧ imo.vgic.active &&& gicBit 27 ≠ 0 ∧
    forcedNoImo.host.cpu.pc = 0x1000 ∧ forcedNoImo.host.sys.currentEl = .el1 ∧
    forced.host.cpu.pc = 0x400080 ∧ forced.host.sys.currentEl = .el1 ∧
    forced.host.sys.pstate.i = true ∧
    fiqNoFmo.host.cpu.pc = 0x1000 ∧
    fiq.host.cpu.pc = 0x400100 ∧ fiq.host.sys.currentEl = .el1 ∧
    fiq.host.sys.pstate.f = true ∧
    serrNoAmo.host.cpu.pc = 0x1000 ∧
    serr.host.cpu.pc = 0x400180 ∧ serr.host.sys.currentEl = .el1 ∧
    serr.host.sys.pstate.a = true := by
  native_decide

theorem nested_virt_timer_cnthctl_mask :
    let vt := { cntpct := 1, cntpCval := 1, cntpCtl := 1 }
    let v0 : VirtMachineState :=
      { (ntvBase (hcrVmBit ||| hcrImoBit) { el := .el1 } ({} : GicState)) with
          vtimer := vt }
    let masked := { v0 with host := { v0.host with
      sys := { v0.host.sys with cnthctlEl2 := cnthctlCntvMaskBit } } }
    let ns := { masked with host := { masked.host with
      sys := { masked.host.sys with security := .nonSecure } } }
    let del := v0.tickVirt 1
    let maskedDel := masked.tickVirt 1
    let nsDel := ns.tickVirt 1
    del.host.cpu.pc = 0x400080 ∧
    del.host.sys.currentEl = .el1 ∧
    del.vgic.active &&& gicBit 27 ≠ 0 ∧
    maskedDel.host.cpu.pc = 0x1000 ∧
    maskedDel.vgic.pendingIrq? = none ∧
    nsDel.host.cpu.pc = 0x400080 ∧
    nsDel.vgic.active &&& gicBit 27 ≠ 0 := by
  native_decide

theorem nested_timer_fire_from_sysreg_tick :
    let mem := Memory.zero.write32 0x2000 (encode .nop)
    let m : MachineState :=
      { cpu := { pc := 0x2000, mem := mem }
        sys := { currentEl := .el0, pstate := { el := .el0, i := false },
                 hcrEl2 := hcrVmBit ||| hcrImoBit,
                 vbarEl1 := 0x400000, vbarEl2 := 0x800000,
                 cntkctlEl1 := 0x303 }
        vtimer := { cntpct := 0, cntpCval := 1, cntpCtl := 1 }
        timer := { cntpct := 0, cntpCval := 10, cntpCtl := 1 } }
    let r := match stepSystemWithSysRegs m with
      | .running m' => m'
      | _ => {}
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x400480 ∧
    r.sys.elrEl1 = 0x2004 ∧
    r.vtimer.pendingIrq = true ∧
    r.timer.pendingIrq = false ∧
    r.gic.active = 0 := by
  native_decide
