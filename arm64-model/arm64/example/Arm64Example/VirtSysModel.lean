-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

def vgicLrBase : VirtMachineState :=
  { host :=
      { cpu := { pc := 0x1000, sp := 0x7FFF_F000, mem := Memory.zero }
        sys := { currentEl := .el1, pstate := { el := .el1, i := false },
                 vbarEl1 := 0x400000 } }
    el2 := { hcrEl2 := hcrVmBit ||| hcrImoBit ||| hcrFmoBit ||| hcrAmoBit, vbarEl2 := 0x800000, inGuest := true }
    vgic := {}
    vtimer := {} }

def vgicLrDelivered : VirtMachineState :=
  (vgicLrBase.injectVirtualIrqLr 0 42).deliverPendingIrq

theorem vgic_lr_irq_enters_guest :
    vgicLrDelivered.host.cpu.pc = 0x400080 ∧
    vgicLrDelivered.host.sys.currentEl = .el1 ∧
    vgicLrDelivered.host.sys.pstate.i = true ∧
    vgicLrDelivered.host.sys.elrEl1 = 0x1000 ∧
    vgicLrDelivered.vgic.lastAck = 42 ∧
    (vgicLrDelivered.vgic.listReg? 0).map (fun lr => lr.state) = some lrStateActiveBit ∧
    vgicLrDelivered.vgic.pendingListIrq? = none ∧
    vgicLrDelivered.el2.inGuest = true := by
  native_decide

def vgicLrEoiCheck : Bool :=
  let v := vgicLrDelivered.eoiVirtualIrqLr 42
  ((v.vgic.listReg? 0).map (fun lr => lr.state) == some 0) &&
  v.vgic.pendingListIrq?.isNone

theorem vgic_lr_eoi_clears_active : vgicLrEoiCheck = true := by
  native_decide

def vgicLrMaskedCheck : Bool :=
  let v0 := { vgicLrBase with host := { vgicLrBase.host with
    sys := { vgicLrBase.host.sys with pstate := { el := .el1, i := true } } } }
  let v := (v0.injectVirtualIrqLr 1 7).deliverPendingIrq
  v.host.cpu.pc == 0x1000 &&
  v.vgic.lastAck == 0 &&
  (v.vgic.listReg? 1).map (fun lr => lr.state) == some lrStatePendingBit &&
  (v.vgic.pendingListIrq?).map (fun (idx, lr) => (idx, lr.vintid)) == some (1, 7)

theorem vgic_lr_masked_stays_pending : vgicLrMaskedCheck = true := by
  native_decide

def vgicLrMultiCheck : Bool :=
  let v0 := (vgicLrBase.injectVirtualIrqLr 2 7).injectVirtualIrqLr 0 5
  let v1 := v0.deliverPendingIrq
  let v2 := v1.eoiVirtualIrqLr 5
  (v0.vgic.pendingListIrq?).map (fun (idx, lr) => (idx, lr.vintid)) == some (0, 5) &&
  v1.vgic.lastAck == 5 &&
  v1.host.cpu.pc == 0x400080 &&
  (v1.vgic.listReg? 0).map (fun lr => lr.state) == some lrStateActiveBit &&
  (v1.vgic.listReg? 2).map (fun lr => lr.state) == some lrStatePendingBit &&
  (v1.vgic.pendingListIrq?).map (fun (idx, lr) => (idx, lr.vintid)) == some (2, 7) &&
  (v2.vgic.listReg? 0).map (fun lr => lr.state) == some 0

theorem vgic_lr_priority_and_eoi : vgicLrMultiCheck = true := by
  native_decide

def vtimerGuestMem : Memory :=
  let mem := Memory.zero.write32 0x400000 (encode (.movz (x 1) 4 0))
  let mem := mem.write32 0x400004 (encode (.msr .cntvCvalEl0 (x 1)))
  let mem := mem.write32 0x400008 (encode (.movz (x 2) 1 0))
  let mem := mem.write32 0x40000C (encode (.msr .cntvCtlEl0 (x 2)))
  let mem := mem.write32 0x400010 (encode (.mrs (x 3) .cntvctEl0))
  let mem := mem.write32 0x400014 (encode (.mrs (x 4) .cntvCtlEl0))
  let mem := mem.write32 0x400018 (encode (.mrs (x 5) .vbarEl2))
  let mem := mem.write32 0x40001C (encode (.movz (x 6) 0x1234 0))
  let mem := mem.write32 0x400020 (encode (.msr .farEl2 (x 6)))
  let mem := mem.write32 0x400024 (encode .nop)
  let mem := mem.write32 0x400030 (encode (.movz (x 1) 4 1))
  mem.write32 0x400034 (encode (.msr .vttbrEl2 (x 1)))

def vtimerStart : VirtMachineState :=
  { host :=
      { cpu := { pc := 0x400000, sp := 0x7FFF_F000, mem := vtimerGuestMem }
        sys := { currentEl := .el2, pstate := { el := .el2, i := true },
                 vbarEl1 := 0x500000, sctlrEl1 := 0 } }
    el2 := { hcrEl2 := hcrVmBit ||| hcrImoBit ||| hcrFmoBit ||| hcrAmoBit, vbarEl2 := 0x800000, inGuest := true }
    vgic := {}
    vtimer := {} }

def vtimerStepOk (o : VirtOutcome) : VirtMachineState :=
  match o with
  | .running v => v
  | _ => {}

def vt1 := vtimerStepOk (vstep vtimerStart)
def vt2 := vtimerStepOk (vstep vt1)
def vt3 := vtimerStepOk (vstep vt2)
def vt4 := vtimerStepOk (vstep vt3)
def vt5 := vtimerStepOk (vstep vt4)
def vt6 := vtimerStepOk (vstep vt5)
def vt7 := vtimerStepOk (vstep vt6)
def vt8 := vtimerStepOk (vstep vt7)
def vt9 := vtimerStepOk (vstep vt8)
def vt10 := vtimerStepOk (vstep vt9)

theorem vtimer_sysregs_program :
    vt6.host.cpu.getReg (x 3) = 4 ∧
    vt6.host.cpu.getReg (x 4) = 5 ∧
    vt6.vtimer.cntpCval = 4 ∧
    vt6.vtimer.pendingIrq = true ∧
    vt6.vgic.pendingIrq? = some 27 ∧
    vt6.host.cpu.pc = 0x400018 ∧
    vt10.host.cpu.getReg (x 5) = 0x800000 ∧
    vt10.el2.farEl2 = 0x1234 ∧
    vt10.host.sys.farEl2 = 0x1234 ∧
    vt10.host.cpu.pc = 0x400028 := by
  native_decide

def vtimerIrqStart : VirtMachineState :=
  { vt6 with
      host := { vt6.host with sys := { vt6.host.sys with currentEl := .el0, pstate := { el := .el0, i := false } } },
      el2 := { vt6.el2 with inGuest := true } }

def vtimerIrqDelivered := vtimerIrqStart.deliverPendingIrq

theorem vtimer_pending_irq_delivers_to_guest :
    vtimerIrqDelivered.host.cpu.pc = 0x500480 ∧
    vtimerIrqDelivered.host.sys.currentEl = .el1 ∧
    vtimerIrqDelivered.host.sys.pstate.i = true ∧
    vtimerIrqDelivered.host.sys.elrEl1 = 0x400018 ∧
    vtimerIrqDelivered.vgic.active &&& gicBit 27 ≠ 0 := by
  native_decide

def vttbrWriteStart : VirtMachineState :=
  { host :=
      { cpu := { pc := 0x400030, sp := 0x7FFF_F000, mem := vtimerGuestMem }
        sys := { currentEl := .el2, pstate := { el := .el2, i := true },
                 vbarEl1 := 0x500000, sctlrEl1 := 0 } }
    el2 := { hcrEl2 := hcrVmBit ||| hcrImoBit ||| hcrFmoBit ||| hcrAmoBit, vbarEl2 := 0x800000, inGuest := true, vttbrEl2 := 0x30000 }
    vgic := {}
    vtimer := {}
    vstlb := ({} : TlbState).insert 0x1000 0x9000 0x403 }

def vttbrW1 := vtimerStepOk (vstep vttbrWriteStart)
def vttbrW2 := vtimerStepOk (vstep vttbrW1)

theorem vttbr_msr_invalidates_vstlb :
    vttbrW2.el2.vttbrEl2 = 0x40000 ∧
    vttbrW2.vstlb.entries.length = 0 := by
  native_decide

#eval vt6.host.cpu.getReg (x 3)
