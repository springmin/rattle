-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

def vgicMemory : Memory :=
  ((Memory.zero.write32 0x1000 (encode .nop)).write32 0x1004 (encode .nop)).write32
    0x1008 (encode .nop)

def vgicStart : VirtMachineState :=
  let host : MachineState :=
    { cpu := { pc := 0x1000, sp := 0x7FFF_F000, mem := vgicMemory }
      sys := { currentEl := .el2, pstate := { el := .el2, i := false }, vbarEl1 := 0x400000 } }
  let el2 : El2State := { hcrEl2 := hcrVmBit ||| hcrImoBit ||| hcrFmoBit ||| hcrAmoBit, vbarEl2 := 0x800000 }
  ({ host := host, el2 := el2, vgic := ({} : GicState), vtimer := ({} : GenericTimer) } : VirtMachineState).enterGuestVirt 0x1000 { el := .el1 }

def vgicAfterIrq : VirtMachineState := vgicStart.injectVirtIrq 5

theorem virt_irq_enters_guest_vector :
    vgicAfterIrq.host.cpu.pc = 0x400080 ∧
    vgicAfterIrq.host.sys.currentEl = .el1 ∧
    vgicAfterIrq.host.sys.pstate.i = true ∧
    vgicAfterIrq.host.sys.elrEl1 = 0x1000 ∧
    vgicAfterIrq.vgic.active &&& gicBit 5 ≠ 0 ∧
    vgicAfterIrq.el2.inGuest = true := by
  decide +kernel

theorem virt_irq_masked_stays_pending :
    let v0 := { vgicStart with host := { vgicStart.host with
      sys := { vgicStart.host.sys with pstate := { el := .el1, i := true } } } }
    let v := v0.injectVirtIrq 5
    v.host.cpu.pc = 0x1000 ∧ v.vgic.pendingIrq? = some 5 ∧ v.vgic.active = 0 := by
  decide +kernel

def vgicTimerState : VirtMachineState :=
  let v0 := vgicStart
  { v0 with vtimer := GenericTimer.setTimer {} 2 true false }

theorem virt_timer_not_due_first :
    let v := match vstep vgicTimerState with | .running v => v | _ => {}
    v.host.cpu.pc = 0x1004 ∧ v.vtimer.pendingIrq = false := by
  decide +kernel

theorem virt_timer_irq_at_cval :
    let v1 := match vstep vgicTimerState with | .running v => v | _ => {}
    let v2 := match vstep v1 with | .running v => v | _ => {}
    v2.vtimer.pendingIrq = true ∧
    v2.host.cpu.pc = 0x400080 ∧
    v2.vgic.active &&& gicBit 27 ≠ 0 ∧
    v2.host.sys.elrEl1 = 0x1008 := by
  decide +kernel

theorem virt_guest_exit_to_el2 :
    let v := vgicAfterIrq.trapIrqToEl2Virt
    v.host.sys.currentEl = .el2 ∧
    v.host.cpu.pc = 0x800480 ∧
    v.el2.inGuest = false ∧
    v.el2.elrEl2 = 0x400080 := by
  decide +kernel

#eval vgicAfterIrq.host.cpu.pc

def vgicForcedIrqBase : VirtMachineState :=
  let v0 := vgicStart
  { v0 with
      host := { v0.host with
        sys := { v0.host.sys with
          pstate := { el := .el1, i := false, f := false } } } }

def vgicForcedIrq : VirtMachineState :=
  (vgicForcedIrqBase.forceVirtualIrq).deliverPendingIrq

theorem virt_forced_vi_delivers_irq :
    vgicForcedIrq.host.cpu.pc = 0x400080 ∧
    vgicForcedIrq.host.sys.currentEl = .el1 ∧
    vgicForcedIrq.host.sys.pstate.i = true ∧
    vgicForcedIrq.host.sys.elrEl1 = 0x1000 ∧
    vgicForcedIrq.el2.inGuest = true ∧
    vgicForcedIrq.el2.hasForcedVirtualIrq = true := by
  native_decide

theorem virt_forced_vi_masked_stays :
    let v := ({ vgicForcedIrqBase with
      host := { vgicForcedIrqBase.host with
        sys := { vgicForcedIrqBase.host.sys with
          pstate := { el := .el1, i := true, f := false } } } }.forceVirtualIrq).deliverPendingIrq
    v.host.cpu.pc = 0x1000 ∧ v.host.sys.elrEl1 = 0 ∧ v.el2.inGuest = true := by
  native_decide

def vgicForcedFiq : VirtMachineState :=
  let v0 := { vgicForcedIrqBase with
      host := { vgicForcedIrqBase.host with
        sys := { vgicForcedIrqBase.host.sys with
          pstate := { el := .el1, i := true, f := false } } } }
  (v0.forceVirtualFiq).deliverPendingIrq

theorem virt_forced_vf_delivers_fiq :
    vgicForcedFiq.host.cpu.pc = 0x400100 ∧
    vgicForcedFiq.host.sys.currentEl = .el1 ∧
    vgicForcedFiq.host.sys.pstate.f = true ∧
    vgicForcedFiq.host.sys.elrEl1 = 0x1000 ∧
    vgicForcedFiq.el2.inGuest = true := by
  native_decide

def vgicForcedIrqVstep : VirtOutcome :=
  vstep { vgicForcedIrqBase with
      el2 := vgicForcedIrqBase.el2.forceVirtualIrq,
      host := { vgicForcedIrqBase.host with
        sys := { vgicForcedIrqBase.host.sys with
          pstate := { el := .el1, i := false, f := false } } } }

def vgicForcedIrqVstepCheck : Bool :=
  match vgicForcedIrqVstep with
  | .running v => v.host.cpu.pc == 0x400080 && v.host.sys.elrEl1 == 0x1004
  | _ => false

theorem virt_forced_irq_vstep_delivery : vgicForcedIrqVstepCheck = true := by
  native_decide

/-! Guest virtual CPU interface IAR/EOIR handling through vstep. -/

def vgicGuestMem : Memory :=
  let mem := Memory.zero.write32 0x400000 (encode .nop)
  let mem := mem.write32 0x400080 (encode (.mrs (x 0) .iccIar1El1))
  let mem := mem.write32 0x400084 (encode (.msr .iccEoir1El1 (x 0)))
  let mem := mem.write32 0x400088 (encode .nop)
  mem.write32 0x1000 (encode .nop)

def vgicGuestStart (gic : GicState := {}) : VirtMachineState :=
  { host :=
      { cpu := { pc := 0x1000, sp := 0x7FFF_F000, mem := vgicGuestMem }
        sys := { currentEl := .el1, pstate := { el := .el1, i := false },
                 vbarEl1 := 0x400000 } }
    el2 := { hcrEl2 := hcrVmBit ||| hcrImoBit ||| hcrFmoBit ||| hcrAmoBit, vbarEl2 := 0x800000, inGuest := true }
    vgic := gic
    vtimer := {} }

def vgicGuestStep (v : VirtMachineState) : VirtMachineState :=
  match vstep v with
  | .running v' => v'
  | _ => {}

-- Deliver a list-register virtual IRQ, then guest reads IAR and writes EOIR.
def vgicGuestIrqDelivered : VirtMachineState :=
  (vgicGuestStart.injectVirtualIrqLr 0 42).deliverPendingIrq

def vgicGuestAfterIar : VirtMachineState := vgicGuestStep vgicGuestIrqDelivered
def vgicGuestAfterEoi : VirtMachineState := vgicGuestStep vgicGuestAfterIar

theorem vgic_guest_iar_eoi_roundtrip :
    vgicGuestAfterIar.host.cpu.getReg (x 0) = 42 ∧
    vgicGuestAfterIar.host.cpu.pc = 0x400084 ∧
    (vgicGuestAfterIar.vgic.listReg? 0).map (fun lr => lr.state) = some lrStateActiveBit ∧
    vgicGuestAfterEoi.host.cpu.pc = 0x400088 ∧
    (vgicGuestAfterEoi.vgic.listReg? 0).map (fun lr => lr.state) = some 0 ∧
    vgicGuestAfterEoi.vgic.activeListIrq? = none ∧
    vgicGuestAfterEoi.vgic.lastAck = 42 := by
  native_decide

-- Masked guest acknowledges a pending list-register IRQ directly via IAR.
def vgicGuestMaskedPending : VirtMachineState :=
  let v0 := vgicGuestStart (gic := ({} : GicState).injectListIrq 1 17)
  { v0 with host := { v0.host with
      cpu := { v0.host.cpu with pc := 0x400080 },
      sys := { v0.host.sys with pstate := { el := .el1, i := true } } } }

def vgicGuestMaskedAfterIar := vgicGuestStep vgicGuestMaskedPending
def vgicGuestMaskedAfterEoi := vgicGuestStep vgicGuestMaskedAfterIar

theorem vgic_guest_masked_iar_eoi :
    vgicGuestMaskedAfterIar.host.cpu.getReg (x 0) = 17 ∧
    (vgicGuestMaskedAfterIar.vgic.listReg? 1).map (fun lr => lr.state) = some lrStateActiveBit ∧
    vgicGuestMaskedAfterEoi.host.cpu.pc = 0x400088 ∧
    (vgicGuestMaskedAfterEoi.vgic.listReg? 1).map (fun lr => lr.state) = some 0 ∧
    vgicGuestMaskedAfterEoi.vgic.activeListIrq? = none := by
  native_decide

def vgicGuestSpuriousCheck : Bool :=
  let v0 := { vgicGuestStart with host := { (vgicGuestStart.host) with
      cpu := { (vgicGuestStart.host.cpu) with pc := 0x400080 },
      sys := { (vgicGuestStart.host.sys) with pstate := { el := .el1, i := true } } } }
  let v1 := vgicGuestStep v0
  v1.host.cpu.getReg (x 0) == 1023 && v1.host.cpu.pc == 0x400084

theorem vgic_guest_spurious_iar : vgicGuestSpuriousCheck = true := by
  native_decide

/-! Virtual GIC maintenance interrupt on guest EOI / LR-empty conditions. -/

def vgicMaintGuest (ichHcr : UInt64) : VirtMachineState :=
  let v0 := vgicGuestStart
  { v0 with host := { v0.host with
      sys := { v0.host.sys with ichHcrEl2 := ichHcr } } }

def vgicMaintBase (ichHcr : UInt64) : VirtMachineState :=
  let v0 := vgicMaintGuest ichHcr
  (v0.injectVirtualIrqLr 0 42).deliverPendingIrq

def vgicMaintAfterIar (ichHcr : UInt64) : VirtMachineState :=
  vgicGuestStep (vgicMaintBase ichHcr)

def vgicMaintAfterEoi (ichHcr : UInt64) : VirtMachineState :=
  vgicGuestStep (vgicMaintAfterIar ichHcr)

theorem vgic_maintenance_trap_on_eoi_uie :
    let v := vgicMaintAfterEoi (ichHcrEnBit ||| ichHcrUieBit)
    v.host.sys.currentEl = .el2 ∧
    v.host.cpu.pc = 0x800480 ∧
    v.el2.inGuest = false ∧
    v.el2.elrEl2 = 0x400088 ∧
    v.vgic.maintenancePending = false ∧
    v.vgic.activeListIrq? = none := by
  native_decide

theorem vgic_no_maintenance_without_uie :
    let v := vgicMaintAfterEoi ichHcrEnBit
    v.host.sys.currentEl = .el1 ∧
    v.host.cpu.pc = 0x400088 ∧
    v.el2.inGuest = true ∧
    v.vgic.maintenancePending = false := by
  native_decide

theorem vgic_maintenance_trap_on_lr_empty :
    let v := vgicMaintAfterEoi (ichHcrEnBit ||| ichHcrLrEnpieBit)
    v.host.sys.currentEl = .el2 ∧
    v.host.cpu.pc = 0x800480 ∧
    v.el2.inGuest = false ∧
    v.vgic.maintenancePending = false := by
  native_decide

/-! Guest virtual CPU interface RPR/HPPIR1/DIR through vstep. -/

def vgicGuestRegsMem : Memory :=
  let mem := Memory.zero.write32 0x1000 (encode .nop)
  let mem := mem.write32 0x1010 (encode (.mrs (x 0) .iccHppir1El1))
  let mem := mem.write32 0x1014 (encode (.mrs (x 1) .iccRprEl1))
  let mem := mem.write32 0x1018 (encode (.mrs (x 2) .iccIar1El1))
  let mem := mem.write32 0x101C (encode (.mrs (x 3) .iccRprEl1))
  let mem := mem.write32 0x1020 (encode (.mrs (x 4) .iccHppir1El1))
  let mem := mem.write32 0x1024 (encode (.msr .iccDirEl1 (x 2)))
  let mem := mem.write32 0x1028 (encode (.mrs (x 5) .iccRprEl1))
  mem.write32 0x102C (encode .nop)

def vgicGuestRegsGic : GicState :=
  { ({} : GicState) with
      listRegs := [{ vintid := 42, priority := 0x80, state := lrStatePendingBit }] }

def vgicGuestRegsStart : VirtMachineState :=
  { host :=
      { cpu := { pc := 0x1010, sp := 0x7FFF_F000, mem := vgicGuestRegsMem }
        sys := { currentEl := .el1, pstate := { el := .el1, i := true },
                 vbarEl1 := 0x400000 } }
    el2 := { hcrEl2 := hcrVmBit ||| hcrImoBit ||| hcrFmoBit ||| hcrAmoBit, vbarEl2 := 0x800000, inGuest := true }
    vgic := vgicGuestRegsGic
    vtimer := {} }

def vgicGuestRegsRun (v : VirtMachineState) : Nat → VirtMachineState
  | 0 => v
  | n + 1 => vgicGuestRegsRun (vgicGuestStep v) n

def vgicGuestRegsAfter := vgicGuestRegsRun vgicGuestRegsStart 7

theorem vgic_guest_hppir_rpr_dir_roundtrip :
    vgicGuestRegsAfter.host.cpu.getReg (x 0) = 42 ∧
    vgicGuestRegsAfter.host.cpu.getReg (x 1) = 0xFF ∧
    vgicGuestRegsAfter.host.cpu.getReg (x 2) = 42 ∧
    vgicGuestRegsAfter.host.cpu.getReg (x 3) = 0x80 ∧
    vgicGuestRegsAfter.host.cpu.getReg (x 4) = 1023 ∧
    vgicGuestRegsAfter.host.cpu.getReg (x 5) = 0xFF ∧
    (vgicGuestRegsAfter.vgic.listReg? 0).map (fun lr => lr.state) = some 0 ∧
    vgicGuestRegsAfter.host.cpu.pc = 0x102C := by
  native_decide

/-! Memory-backed LPI/ITS guest integration and virtual-timer LPI routing. -/

def vgicLpiGuestGic : GicState :=
  let g := ({} : GicState).setLpiConfig 8192 true 0x80
  let g := { g with gicrPropbaser := 0x500000, gicrPendbaser := 0x501000,
                    itsCbaser := 0x600000 }
  g.setItsEnabled true

def vgicLpiGuestMem : Memory :=
  let mem := Memory.zero.write32 0x2000 (encode (.mrs (x 0) .iccIar1El1))
  let mem := mem.write32 0x2004 (encode (.msr .iccEoir1El1 (x 0)))
  mem.write32 0x2008 (encode .nop)

def vgicLpiGuestStart : VirtMachineState :=
  let v0 : VirtMachineState :=
    { host :=
        { cpu := { pc := 0x2000, sp := 0x7FFF_F000, mem := vgicLpiGuestMem }
          sys := { currentEl := .el1, pstate := { el := .el1, i := true },
                   vbarEl1 := 0x400000 } }
      el2 := { hcrEl2 := hcrVmBit ||| hcrImoBit ||| hcrFmoBit ||| hcrAmoBit, vbarEl2 := 0x800000, inGuest := true }
      vgic := vgicLpiGuestGic
      vtimer := {} }
  v0.syncGuestLpiTables

def vgicLpiGuestAfterMap : VirtMachineState :=
  (vgicLpiGuestStart.guestItsSubmit (.mapd 0x1234)).guestItsSubmit
    (.mapti 0x1234 5 8192)

def vgicLpiGuestAfterDoorbell : VirtMachineState :=
  vgicLpiGuestAfterMap.guestItsDoorbell 0x1234 5

def vgicLpiGuestAfterIar : VirtMachineState := vgicGuestStep vgicLpiGuestAfterDoorbell
def vgicLpiGuestAfterEoi : VirtMachineState := vgicGuestStep vgicLpiGuestAfterIar

theorem vgic_guest_memory_its_lpi_ack_eoi :
    vgicLpiGuestStart.host.cpu.mem.read8 0x500000 = 0x81 ∧
    (vgicLpiGuestAfterMap.vgic.itsTranslate 0x1234 5).1 = some 8192 ∧
    vgicLpiGuestAfterDoorbell.vgic.pendingLpi? = some 8192 ∧
    vgicLpiGuestAfterDoorbell.host.cpu.mem.read8 0x501000 = 1 ∧
    vgicLpiGuestAfterIar.host.cpu.getReg (x 0) = 8192 ∧
    vgicLpiGuestAfterIar.host.cpu.pc = 0x2004 ∧
    vgicLpiGuestAfterIar.vgic.activeLpi? = some 8192 ∧
    vgicLpiGuestAfterEoi.host.cpu.pc = 0x2008 ∧
    vgicLpiGuestAfterEoi.vgic.activeLpi? = none := by
  native_decide

def vgicLpiGuestUnmaskedStart : VirtMachineState :=
  { vgicLpiGuestStart with host := { vgicLpiGuestStart.host with
      sys := { vgicLpiGuestStart.host.sys with
        pstate := { el := .el1, i := false } } } }

def vgicLpiGuestUnmaskedAfterMap : VirtMachineState :=
  (vgicLpiGuestUnmaskedStart.guestItsSubmit (.mapd 0x1234)).guestItsSubmit
    (.mapti 0x1234 5 8192)

def vgicLpiGuestUnmaskedDelivered : VirtMachineState :=
  vgicLpiGuestUnmaskedAfterMap.guestItsDoorbell 0x1234 5

theorem vgic_guest_memory_its_lpi_exception :
    vgicLpiGuestUnmaskedDelivered.host.cpu.pc = 0x400080 ∧
    vgicLpiGuestUnmaskedDelivered.host.sys.elrEl1 = 0x2000 ∧
    vgicLpiGuestUnmaskedDelivered.host.sys.pstate.i = true ∧
    vgicLpiGuestUnmaskedDelivered.vgic.activeLpi? = some 8192 ∧
    vgicLpiGuestUnmaskedDelivered.vgic.pendingLpi? = none ∧
    vgicLpiGuestUnmaskedDelivered.host.cpu.mem.read8 0x501000 = 0 := by
  native_decide

def vgicTimerLpiState : VirtMachineState :=
  let g : GicState := { gicrPendbaser := 0x501000 }
  let g := g.setLpiConfig 8192 true 0x80
  { host :=
      { cpu := { pc := 0x1000, sp := 0x7FFF_F000, mem := Memory.zero }
        sys := { currentEl := .el1, pstate := { el := .el1, i := true } } }
    el2 := { hcrEl2 := hcrVmBit ||| hcrImoBit ||| hcrFmoBit ||| hcrAmoBit, inGuest := false }
    vgic := g
    vtimer := GenericTimer.setTimer {} 2 true false
    vtimerLpi := some 8192 }

def vgicTimerLpiTick1 := vgicTimerLpiState.tickVirt 1
def vgicTimerLpiTick2 := vgicTimerLpiTick1.tickVirt 1

theorem vgic_timer_lpi_router :
    vgicTimerLpiTick1.vtimer.pendingIrq = false ∧
    vgicTimerLpiTick2.vtimer.pendingIrq = true ∧
    vgicTimerLpiTick2.vgic.pendingLpi? = some 8192 ∧
    (vgicTimerLpiTick2.vgic.pending &&& gicBit 27) = 0 ∧
    vgicTimerLpiTick2.host.cpu.mem.read8 0x501000 = 1 := by
  native_decide

/-! Guest vGIC path with multi-level Device Table and ITT memory tables. -/

def vgicLpiMlMem : Memory :=
  vgicLpiGuestMem.write64 0x700048 0x8000000000710000  -- L1[9] valid -> L2 at 0x710000

def vgicLpiMlGic : GicState :=
  { vgicLpiGuestGic with itsDeviceBaser := 0xC107000000700000 }

def vgicLpiMlStart : VirtMachineState :=
  let v0 : VirtMachineState :=
    { host :=
        { cpu := { pc := 0x2000, sp := 0x7FFF_F000, mem := vgicLpiMlMem }
          sys := { currentEl := .el1, pstate := { el := .el1, i := true },
                   vbarEl1 := 0x400000 } }
      el2 := { hcrEl2 := hcrVmBit ||| hcrImoBit ||| hcrFmoBit ||| hcrAmoBit, vbarEl2 := 0x800000, inGuest := true }
      vgic := vgicLpiMlGic
      vtimer := {} }
  v0.syncGuestLpiTables

def vgicLpiMlAfterMap : VirtMachineState :=
  (vgicLpiMlStart.guestItsSubmit (.mapdAt 0x1234 0x720000 4)).guestItsSubmit
    (.mapti 0x1234 5 8192)

def vgicLpiMlAfterDoorbell : VirtMachineState :=
  vgicLpiMlAfterMap.guestItsDoorbell 0x1234 5

def vgicLpiMlAfterIar : VirtMachineState := vgicGuestStep vgicLpiMlAfterDoorbell
def vgicLpiMlAfterEoi : VirtMachineState := vgicGuestStep vgicLpiMlAfterIar

theorem vgic_guest_multilevel_its_lpi :
    vgicLpiMlAfterMap.host.cpu.mem.read64 0x7101A0 = 0x1C8007 ∧
    vgicLpiMlAfterMap.host.cpu.mem.read64 0x72003C = 0x8003 ∧
    vgicLpiMlAfterMap.vgic.itsMemoryLookup vgicLpiMlAfterMap.host.cpu.mem 0x1234 5 =
      some 8192 ∧
    vgicLpiMlAfterDoorbell.vgic.pendingLpi? = some 8192 ∧
    vgicLpiMlAfterDoorbell.host.cpu.mem.read8 0x501000 = 1 ∧
    vgicLpiMlAfterIar.host.cpu.getReg (x 0) = 8192 ∧
    vgicLpiMlAfterIar.vgic.activeLpi? = some 8192 ∧
    vgicLpiMlAfterEoi.vgic.activeLpi? = none := by
  native_decide

/-! Guest vGIC/ITS path with strict ITS tables through stage-2 guest MMU. -/

def vgicMmuStage2Mem : Memory :=
  let m := Memory.zero
  -- L0[0] -> L1 at 0x31000 (0x31003)
  let m := m.write8 0x30000 0x03
  let m := m.write8 0x30001 0x10
  let m := m.write8 0x30002 0x03
  -- L1[0] -> L2 at 0x32000 (0x32003)
  let m := m.write8 0x31000 0x03
  let m := m.write8 0x31001 0x20
  let m := m.write8 0x31002 0x03
  -- L2[3] 2MB block: IPA 0x600000..0x7FFFFF -> PA 0x200000..0x3FFFFF (0x200401)
  let m := m.write8 0x32018 0x01
  let m := m.write8 0x32019 0x04
  let m := m.write8 0x3201A 0x20
  -- GPA 0x700048: DTE L1[9] = 0x8000000000710000 valid -> L2 GPA 0x710000
  let m := m.write8 0x30004A 0x71
  let m := m.write8 0x30004F 0x80
  m.write8 0x350000 0x81                       -- GPA 0x750000: LPI 8192 config enabled, prio 0x80

def vgicMmuGic : GicState :=
  let g : GicState := { }
  let g := { g with itsCbaser := 0x600000,
                    itsDeviceBaser := 0xC107000000700000,
                    itsCollectionBaser := 0x8407000000730000,
                    itsVpeBaser := 0x8207000000740000,
                    gicrPropbaser := 0x750000,
                    gicrPendbaser := 0x751000 }
  g.setItsEnabled true

def vgicMmuBase : VirtMachineState :=
  { host :=
      { cpu := { pc := 0x1000, sp := 0x7FFF_F000, mem := vgicMmuStage2Mem }
        sys := { currentEl := .el1, pstate := { el := .el1, i := true },
                 vbarEl1 := 0x400000 } }
    el2 := { hcrEl2 := hcrVmBit ||| hcrImoBit ||| hcrFmoBit ||| hcrAmoBit, vbarEl2 := 0x800000, vttbrEl2 := 0x30000,
             inGuest := true }
    vgic := vgicMmuGic
    vtimer := {} }

def vgicMmuAfterMapc : VirtMachineState :=
  vgicMmuBase.guestItsSubmitMmu [(0x730008, 8)] (.mapc 1 3)

def vgicMmuAfterMapd : VirtMachineState :=
  vgicMmuAfterMapc.guestItsSubmitMmu [(0x7101A0, 8)]
    (.mapdAt 0x1234 0x720000 4)

def vgicMmuAfterMapti : VirtMachineState :=
  vgicMmuAfterMapd.guestItsSubmitMmu [(0x72003C, 12)]
    (.maptiIcid 0x1234 5 8192 1)

def vgicMmuAfterDoorbell : VirtMachineState :=
  vgicMmuAfterMapti.guestItsDoorbellMmu [(0x751000, 1)] 0x1234 5

theorem vgic_guest_stage2_its_mmu_mapc :
    vgicMmuAfterMapc.host.cpu.mem.read64 0x330008 = 7 ∧
    vgicMmuAfterMapc.host.cpu.mem.read64 0x730008 = 0 ∧
    vgicMmuAfterMapc.gpaTranslate 0x730008 .write = some 0x330008 ∧
    (vgicMmuAfterMapc.vgic.itsCollection? 1).map (fun c => c.rdbase) = some 3 ∧
    vgicMmuAfterMapc.vgic.itsCwriter = 32 ∧
    vgicMmuAfterMapc.vgic.itsCreadr = 32 := by
  native_decide

/-! GICv4 guest vPE/vLPI integration through guest memory and stage-2 MMU. -/

def vgicV4Gic : GicState :=
  let g : GicState := { }
  let g := { g with itsCbaser := 0x600000,
                    itsDeviceBaser := 0xC107000000700000,
                    itsCollectionBaser := 0x8407000000730000,
                    itsVpeBaser := 0x8207000000740000 }
  g.setItsEnabled true

def vgicV4Mem : Memory :=
  let m := Memory.zero.write64 0x700048 0x8000000000710000
  m.write32 0x2000 (encode .nop)

def vgicV4Start : VirtMachineState :=
  { host :=
      { cpu := { pc := 0x2000, sp := 0x7FFF_F000, mem := vgicV4Mem }
        sys := { currentEl := .el1, pstate := { el := .el1, i := false },
                 vbarEl1 := 0x400000 } }
    el2 := { hcrEl2 := hcrVmBit ||| hcrImoBit ||| hcrFmoBit ||| hcrAmoBit, vbarEl2 := 0x800000, inGuest := true }
    vgic := vgicV4Gic
    vtimer := {} }

def vgicV4AfterSetup : VirtMachineState :=
  vgicV4Start.guestItsSubmit (.mapdAt 0x1234 0x720000 4)
    |>.guestItsSubmit (.mapc 1 3)
    |>.guestItsSubmit (.vmapp 3 0x800000 16 5 true false false 0 1023)
    |>.guestItsSubmit (.vmapti 0x1234 5 3 8192 1023)

def vgicV4AfterDoorbell : VirtMachineState :=
  vgicV4AfterSetup.guestItsDoorbell 0x1234 5

theorem vgic_guest_gicv4_vlpi_flow :
    vgicV4AfterSetup.host.cpu.mem.read64 0x7101A0 = 0x1C8007 ∧
    vgicV4AfterSetup.host.cpu.mem.read64 0x730008 = 7 ∧
    vgicV4AfterSetup.host.cpu.mem.read64 0x740018 = 0x14000000201F ∧
    vgicV4AfterSetup.host.cpu.mem.read64 0x72003C = 0x3000000008001 ∧
    vgicV4AfterSetup.host.cpu.mem.read32 0x720044 = 1023 ∧
    vgicV4AfterSetup.vgic.itsMemoryLookupVirtual
      vgicV4AfterSetup.host.cpu.mem 0x1234 5 = some (8192, 3, 1023) ∧
    vgicV4AfterSetup.vgic.itsMemoryLookup
      vgicV4AfterSetup.host.cpu.mem 0x1234 5 = none ∧
    vgicV4AfterDoorbell.host.cpu.pc = 0x400080 ∧
    vgicV4AfterDoorbell.host.sys.currentEl = .el1 ∧
    vgicV4AfterDoorbell.host.sys.pstate.i = true ∧
    vgicV4AfterDoorbell.host.sys.elrEl1 = 0x2000 ∧
    vgicV4AfterDoorbell.vgic.pendingVlpi? = none ∧
    vgicV4AfterDoorbell.vgic.activeVlpi? = some (3, 8192) ∧
    vgicV4AfterDoorbell.vgic.pendingLpi? = none := by
  native_decide

def vgicMmuAfterVmapp : VirtMachineState :=
  vgicMmuBase.guestItsSubmitMmu [(0x740018, 8)]
    (.vmapp 3 0x800000 16 5 true false false 0 1023)

theorem vgic_guest_stage2_gicv4_vmapp :
    vgicMmuAfterVmapp.host.cpu.mem.read64 0x340018 = 0x14000000201F ∧
    vgicMmuAfterVmapp.host.cpu.mem.read64 0x740018 = 0 ∧
    vgicMmuAfterVmapp.gpaTranslate 0x740018 .write = some 0x340018 ∧
    (vgicMmuAfterVmapp.vgic.itsVpe? 3).map (fun v => v.rdbase) = some 5 ∧
    (vgicMmuAfterVmapp.vgic.itsVpe? 3).map (fun v => v.sizeBits) = some 16 := by
  native_decide

/-! GICv4.1 VPROPBASER/VPENDBASER virtual LPI table integration in guest vGIC. -/

def vgicV4VptGic : GicState :=
  { vgicV4Gic with gicrVpropbaser := 0x52000F,
                     gicrVpendbaser := 0x8000000000530000,
                     vpeActive := true, runningVpe := 3 }

def vgicV4VptMem : Memory :=
  let m := vgicV4Mem
  m.write8 0x520000 0x41

def vgicV4VptStart : VirtMachineState :=
  { host :=
      { cpu := { pc := 0x2000, sp := 0x7FFF_F000, mem := vgicV4VptMem }
        sys := { currentEl := .el1, pstate := { el := .el1, i := true },
                 vbarEl1 := 0x400000 } }
    el2 := { hcrEl2 := hcrVmBit ||| hcrImoBit ||| hcrFmoBit ||| hcrAmoBit, vbarEl2 := 0x800000, inGuest := true }
    vgic := vgicV4VptGic
    vtimer := {} }

def vgicV4VptAfterSetup : VirtMachineState :=
  vgicV4VptStart.guestItsSubmit (.mapdAt 0x1234 0x720000 4)
    |>.guestItsSubmit (.mapc 1 3)
    |>.guestItsSubmit (.vmapp 3 0x800000 16 5 true false false 0 1023)
    |>.guestItsSubmit (.vmapti 0x1234 5 3 8192 1023)

def vgicV4VptAfterDoorbell : VirtMachineState :=
  vgicV4VptAfterSetup.guestItsDoorbell 0x1234 5

theorem vgic_guest_gicv4_vlpi_vpt_tables :
    vgicV4VptAfterSetup.host.cpu.mem.read64 0x72003C = 0x3000000008001 ∧
    vgicV4VptAfterSetup.vgic.gicrVpropbaser = 0x52000F ∧
    vgicV4VptAfterSetup.vgic.gicrVpendbaser = 0x8000000000800000 ∧
    vgicV4VptAfterDoorbell.vgic.pendingVlpi? = some (3, 8192) ∧
    vgicV4VptAfterDoorbell.host.cpu.mem.read8 0x800000 = 1 ∧
    vgicV4VptAfterDoorbell.host.cpu.mem.read8 0x530000 = 0 ∧
    (vgicV4VptAfterDoorbell.vgic.vlpiEntry? 3 8192).map
      (fun e => (e.enabled, e.priority, e.pending)) = some (true, 0x40, true) ∧
    vgicV4VptAfterDoorbell.vgic.vlpiConfigBase = 0x520000 ∧
    vgicV4VptAfterDoorbell.vgic.vlpiPendingBase = 0x800000 ∧
    vgicV4VptAfterDoorbell.vgic.vpeActive = true ∧
    vgicV4VptAfterDoorbell.vgic.gicrVpendbaser = 0xA000000000800000 ∧
    (vgicV4VptAfterDoorbell.vgic.gicrVpendbaser &&& vptDirtyBit) = 0 ∧
    (vgicV4VptAfterDoorbell.vgic.gicrVpendbaser &&& vptPendingLastBit) != 0 := by
  native_decide

/-! GICv4.1 VSGI guest delivery through vGIC. -/

def vgicV4VsgiStart : VirtMachineState :=
  { host :=
      { cpu := { pc := 0x2000, sp := 0x7FFF_F000, mem := vgicV4VptMem }
        sys := { currentEl := .el1, pstate := { el := .el1, i := false },
                 vbarEl1 := 0x400000 } }
    el2 := { hcrEl2 := hcrVmBit ||| hcrImoBit ||| hcrFmoBit ||| hcrAmoBit, vbarEl2 := 0x800000, inGuest := true }
    vgic := vgicV4VptGic
    vtimer := {} }

def vgicV4VsgiDelivered : VirtMachineState :=
  vgicV4VsgiStart.guestItsSubmit
      (.vmapp 3 0x800000 16 5 true false false 0 1023)
    |>.guestItsSubmit (.vsgi 3 2 0xA true true true)
    |>.deliverPendingIrq

theorem vgic_guest_gicv4_vsgi_delivery :
    vgicV4VsgiDelivered.host.cpu.pc = 0x400080 ∧
    vgicV4VsgiDelivered.host.sys.currentEl = .el1 ∧
    vgicV4VsgiDelivered.host.sys.pstate.i = true ∧
    vgicV4VsgiDelivered.host.sys.elrEl1 = 0x2000 ∧
    vgicV4VsgiDelivered.vgic.pendingVsgi? 3 = none ∧
    vgicV4VsgiDelivered.vgic.activeVsgi? 3 = some 2 ∧
    vgicV4VsgiDelivered.vgic.pendingVlpi? = none ∧
    (vgicV4VsgiDelivered.vgic.vsgiEntry? 3 2).map
      (fun e => (e.priority, e.group, e.active)) = some (0xA0, true, true) := by
  native_decide
