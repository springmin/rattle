-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

def gicSysMem : Memory :=
  let mem := Memory.zero.write32 0x400000 (encode (.mrs (x 0) .iccIar1El1))
  let mem := mem.write32 0x400004 (encode (.msr .iccEoir1El1 (x 0)))
  -- PMR program at 0x400010
  let mem := mem.write32 0x400010 (encode (.movz (x 1) 0x80 0))
  let mem := mem.write32 0x400014 (encode (.msr .iccPmrEl1 (x 1)))
  let mem := mem.write32 0x400018 (encode (.mrs (x 2) .iccPmrEl1))
  -- ICC control register program at 0x400020
  let mem := mem.write32 0x400020 (encode (.movz (x 1) 7 0))
  let mem := mem.write32 0x400024 (encode (.msr .iccSreEl1 (x 1)))
  let mem := mem.write32 0x400028 (encode (.mrs (x 2) .iccSreEl1))
  let mem := mem.write32 0x40002C (encode (.movz (x 3) 1 0))
  let mem := mem.write32 0x400030 (encode (.msr .iccIgrpen1El1 (x 3)))
  let mem := mem.write32 0x400034 (encode (.mrs (x 4) .iccIgrpen1El1))
  let mem := mem.write32 0x400038 (encode (.movz (x 5) 2 0))
  let mem := mem.write32 0x40003C (encode (.msr .iccBpr1El1 (x 5)))
  let mem := mem.write32 0x400040 (encode (.mrs (x 6) .iccBpr1El1))
  let mem := mem.write32 0x400044 (encode (.movz (x 7) 3 0))
  let mem := mem.write32 0x400048 (encode (.msr .iccCtlrEl1 (x 7)))
  let mem := mem.write32 0x40004C (encode (.mrs (x 8) .iccCtlrEl1))
  -- TPIDR/CNTKCTL program at 0x400080
  let mem := mem.write32 0x400080 (encode (.movz (x 1) 0x1234 0))
  let mem := mem.write32 0x400084 (encode (.msr .tpidrEl0 (x 1)))
  let mem := mem.write32 0x400088 (encode (.mrs (x 2) .tpidrEl0))
  let mem := mem.write32 0x40008C (encode (.msr .tpidrEl1 (x 1)))
  let mem := mem.write32 0x400090 (encode (.mrs (x 3) .tpidrEl1))
  let mem := mem.write32 0x400094 (encode (.msr .tpidrroEl0 (x 1)))
  let mem := mem.write32 0x400098 (encode (.mrs (x 4) .tpidrroEl0))
  let mem := mem.write32 0x40009C (encode (.movz (x 5) 5 0))
  let mem := mem.write32 0x4000A0 (encode (.msr .cntkctlEl1 (x 5)))
  mem.write32 0x4000A4 (encode (.mrs (x 6) .cntkctlEl1))

def gicSysStart (gic : GicState := {}) : MachineState :=
  { cpu := { pc := 0x400000, sp := 0x7FFF_F000, mem := gicSysMem }
    sys := { currentEl := .el1, pstate := { el := .el1, spSel := true, i := true } }
    gic := gic }

def runSystemSteps (m : MachineState) : Nat → MachineState
  | 0 => m
  | n + 1 =>
      match stepSystemWithSysRegs m with
      | .running m' => runSystemSteps m' n
      | _ => m

def gicIarStart := gicSysStart ((({} : GicState).raiseIrq 7).raiseIrq 9)
def gicIar1 := runSystemSteps gicIarStart 1
def gicIar2 := runSystemSteps gicIarStart 2

theorem gic_iar_read_and_eoir_write :
    gicIar1.cpu.getReg (x 0) = 7 ∧
    gicIar1.cpu.pc = 0x400004 ∧
    gicIar1.gic.active &&& gicBit 7 ≠ 0 ∧
    gicIar1.gic.pendingIrq? = some 9 ∧
    gicIar2.cpu.pc = 0x400008 ∧
    gicIar2.gic.active = 0 ∧
    gicIar2.gic.pendingIrq? = some 9 := by
  native_decide

def gicSysBase : MachineState := gicSysStart {}

def gicNoPending := runSystemSteps gicSysBase 1

theorem gic_iar_none_returns_1023 :
    gicNoPending.cpu.getReg (x 0) = 1023 ∧
    gicNoPending.gic.active = 0 := by
  native_decide

def pmrStart : MachineState :=
  let m := { gicSysBase with cpu := { gicSysBase.cpu with pc := 0x400010 } }
  { m with sys := { m.sys with security := .nonSecure } }

def pmrAfter := runSystemSteps pmrStart 3

def pmrSecureStart : MachineState :=
  { gicSysBase with cpu := { gicSysBase.cpu with pc := 0x400010 } }

def pmrSecureAfter := runSystemSteps pmrSecureStart 3

theorem gic_icc_pmr_msr_mrs :
    pmrAfter.cpu.getReg (x 1) = 0x80 ∧
    pmrAfter.cpu.getReg (x 2) = 0x80 ∧
    pmrAfter.gic.priorityMask = 0x80 ∧
    pmrAfter.gic.priorityMaskSecure = 0xFF ∧
    pmrAfter.cpu.pc = 0x40001C := by
  native_decide

theorem gic_icc_pmr_secure_bank :
    pmrSecureAfter.cpu.getReg (x 1) = 0x80 ∧
    pmrSecureAfter.cpu.getReg (x 2) = 0x80 ∧
    pmrSecureAfter.gic.priorityMask = 0xFF ∧
    pmrSecureAfter.gic.priorityMaskSecure = 0x80 ∧
    pmrSecureAfter.cpu.pc = 0x40001C := by
  native_decide

def iccCtrlStart : MachineState :=
  { gicSysBase with cpu := { gicSysBase.cpu with pc := 0x400020 } }

def iccCtrlAfter := runSystemSteps iccCtrlStart 12

theorem gic_icc_control_regs :
    iccCtrlAfter.cpu.getReg (x 2) = 7 ∧
    iccCtrlAfter.cpu.getReg (x 4) = 1 ∧
    iccCtrlAfter.cpu.getReg (x 6) = 2 ∧
    iccCtrlAfter.cpu.getReg (x 8) = 3 ∧
    iccCtrlAfter.gic.iccSreEl1 = 7 ∧
    iccCtrlAfter.gic.iccIgrpen1El1 = 1 ∧
    iccCtrlAfter.gic.iccBpr1El1 = 2 ∧
    iccCtrlAfter.gic.iccCtlrEl1 = 3 := by
  native_decide

def tpidrStart : MachineState :=
  { gicSysBase with cpu := { gicSysBase.cpu with pc := 0x400080 } }

def tpidrAfter := runSystemSteps tpidrStart 10

theorem tpidr_and_cntkctl_sysregs :
    tpidrAfter.cpu.getReg (x 2) = 0x1234 ∧
    tpidrAfter.cpu.getReg (x 3) = 0x1234 ∧
    tpidrAfter.cpu.getReg (x 4) = 0x1234 ∧
    tpidrAfter.cpu.getReg (x 6) = 5 ∧
    tpidrAfter.sys.tpidrEl0 = 0x1234 ∧
    tpidrAfter.sys.tpidrEl1 = 0x1234 ∧
    tpidrAfter.sys.tpidrroEl0 = 0x1234 ∧
    tpidrAfter.sys.cntkctlEl1 = 5 ∧
    tpidrAfter.cpu.pc = 0x4000A8 := by
  native_decide

#eval gicIar1.cpu.getReg (x 0)

def gicGateMem : Memory :=
  let mem := Memory.zero.write32 0x400100 (encode (.movz (x 1) 0 0))
  let mem := mem.write32 0x400104 (encode (.msr .iccIgrpen1El1 (x 1)))
  let mem := mem.write32 0x400108 (encode (.mrs (x 0) .iccIar1El1))
  mem.write32 0x40010C (encode .nop)

def gicGateStart : MachineState :=
  { cpu := { pc := 0x400100, sp := 0x7FFF_F000, mem := gicGateMem }
    sys := { currentEl := .el1, pstate := { el := .el1, spSel := true, i := true } }
    gic := ({} : GicState).raiseIrq 7 }

def gicGateAfter := runSystemSteps gicGateStart 3

theorem gic_igrpen1_write_gates_pending_irq :
    gicGateAfter.cpu.getReg (x 0) = 1023 ∧
    gicGateAfter.gic.iccIgrpen1El1 = 0 ∧
    gicGateAfter.gic.pending = gicBit 7 ∧
    gicGateAfter.gic.pendingIrq? = none ∧
    gicGateAfter.cpu.pc = 0x40010C := by
  native_decide

/-! ICC_HPPIR1_EL1, ICC_RPR_EL1 and ICC_DIR_EL1 system-register behavior. -/

def gicStatusMem : Memory :=
  let mem := Memory.zero.write32 0x4000C0 (encode (.mrs (x 0) .iccHppir1El1))
  let mem := mem.write32 0x4000C4 (encode (.mrs (x 1) .iccRprEl1))
  let mem := mem.write32 0x4000C8 (encode (.mrs (x 2) .iccIar1El1))
  let mem := mem.write32 0x4000CC (encode (.mrs (x 3) .iccRprEl1))
  let mem := mem.write32 0x4000D0 (encode (.mrs (x 4) .iccHppir1El1))
  let mem := mem.write32 0x4000D4 (encode (.msr .iccDirEl1 (x 2)))
  let mem := mem.write32 0x4000D8 (encode (.mrs (x 5) .iccRprEl1))
  mem.write32 0x4000DC (encode .nop)

def gicStatusStart : MachineState :=
  let gic := (({} : GicState).setPriority 42 0x40).raiseIrq 42 |>.raiseIrq 7
  { cpu := { pc := 0x4000C0, sp := 0x7FFF_F000, mem := gicStatusMem }
    sys := { currentEl := .el1, pstate := { el := .el1, spSel := true, i := true } }
    gic := gic }

def gicStatusAfter := runSystemSteps gicStatusStart 7

theorem gic_hppir_rpr_dir_sysregs :
    gicStatusAfter.cpu.getReg (x 0) = 42 ∧
    gicStatusAfter.cpu.getReg (x 1) = 0xFF ∧
    gicStatusAfter.cpu.getReg (x 2) = 42 ∧
    gicStatusAfter.cpu.getReg (x 3) = 0x40 ∧
    gicStatusAfter.cpu.getReg (x 4) = 7 ∧
    gicStatusAfter.cpu.getReg (x 5) = 0xFF ∧
    gicStatusAfter.gic.active = 0 ∧
    gicStatusAfter.gic.pending = gicBit 7 ∧
    gicStatusAfter.cpu.pc = 0x4000DC := by
  native_decide

/-! ICC_CTLR_EL1.EOImode=1 splits priority drop (EOIR) from deactivation (DIR). -/

def gicEoiModeMem : Memory :=
  let mem := Memory.zero.write32 0x4000E0 (encode (.mrs (x 0) .iccIar1El1))
  let mem := mem.write32 0x4000E4 (encode (.msr .iccEoir1El1 (x 0)))
  let mem := mem.write32 0x4000E8 (encode (.mrs (x 1) .iccRprEl1))
  let mem := mem.write32 0x4000EC (encode (.msr .iccDirEl1 (x 0)))
  mem.write32 0x4000F0 (encode .nop)

def gicEoiModeStart : MachineState :=
  let gic := { (({} : GicState).setPriority 42 0x40).raiseIrq 42 with iccCtlrEl1 := 2 }
  { cpu := { pc := 0x4000E0, sp := 0x7FFF_F000, mem := gicEoiModeMem }
    sys := { currentEl := .el1, pstate := { el := .el1, spSel := true, i := true } }
    gic := gic }

def gicEoiModeAfterEoi := runSystemSteps gicEoiModeStart 2
def gicEoiModeAfterDir := runSystemSteps gicEoiModeStart 4

theorem gic_eoimode1_eoir_drops_priority_keeps_active :
    gicEoiModeAfterEoi.cpu.getReg (x 0) = 42 ∧
    gicEoiModeAfterEoi.gic.active = gicBit 42 ∧
    gicEoiModeAfterEoi.gic.priorityDropped = gicBit 42 ∧
    gicEoiModeAfterEoi.gic.runningPriority = 0xFF ∧
    gicEoiModeAfterEoi.cpu.pc = 0x4000E8 := by
  native_decide

theorem gic_eoimode1_dir_deactivates_interrupt :
    gicEoiModeAfterDir.cpu.getReg (x 0) = 42 ∧
    gicEoiModeAfterDir.cpu.getReg (x 1) = 0xFF ∧
    gicEoiModeAfterDir.gic.active = 0 ∧
    gicEoiModeAfterDir.gic.priorityDropped = 0 ∧
    gicEoiModeAfterDir.gic.runningPriority = 0xFF ∧
    gicEoiModeAfterDir.cpu.pc = 0x4000F0 := by
  native_decide
