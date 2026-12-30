-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_ECV self-synchronizing counter views CNTPCTSS_EL0 and
    CNTVCTSS_EL0: encodings, EL0 CNTKCTL gating, EL1 HCR_EL2.VM/CNTHCTL
    trapping and value equivalence with CNTPCT_EL0/CNTVCT_EL0. -/

theorem ecv_counter_encodings :
    encode (.mrs (x 0) .cntpctssEl0) = 0xD53BE0A0 ∧
    encode (.mrs (x 1) .cntvctssEl0) = 0xD53BE0C1 ∧
    decode? 0xD53BE0A0 = some (.mrs (x 0) .cntpctssEl0) ∧
    decode? 0xD53BE0C1 = some (.mrs (x 1) .cntvctssEl0) ∧
    decode? (encode (.mrs (x 5) .cntpctssEl0)) =
      some (.mrs (x 5) .cntpctssEl0) ∧
    decode? (encode (.mrs (x 6) .cntvctssEl0)) =
      some (.mrs (x 6) .cntvctssEl0) ∧
    sysRegClass .cntpctssEl0 = .el0Timer ∧
    sysRegClass .cntvctssEl0 = .el0Timer := by
  decide +kernel

def ecvState (el : ExceptionLevel) (cntkctl hcr cnthctl : UInt64)
    (w : UInt32) : MachineState :=
  { cpu := { pc := 0x2000,
             mem := (Memory.zero.write32 0x2000 w).write32 0x2004
               (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, i := true },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000,
             cntkctlEl1 := cntkctl, hcrEl2 := hcr, cnthctlEl2 := cnthctl }
    timer := { cntpct := 0x1234 }
    vtimer := { cntpct := 0x5678 } }

def ecvRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem ecv_el0_counter_reads_and_gating :
    let pctRead := ecvRun (ecvState .el0 3 0 0
      (encode (.mrs (x 0) .cntpctssEl0)))
    let vctRead := ecvRun (ecvState .el0 3 0 0
      (encode (.mrs (x 1) .cntvctssEl0)))
    let pctDenied := ecvRun (ecvState .el0 0 0 0
      (encode (.mrs (x 0) .cntpctssEl0)))
    let vctDenied := ecvRun (ecvState .el0 0 0 0
      (encode (.mrs (x 1) .cntvctssEl0)))
    pctRead.sys.currentEl = .el0 ∧
    pctRead.cpu.pc = 0x2004 ∧
    pctRead.cpu.getReg (x 0) = 0x1234 ∧
    pctRead.cpu.getReg (x 0) =
      (ecvRun (ecvState .el0 3 0 0
        (encode (.mrs (x 0) .cntpctEl0)))).cpu.getReg (x 0) ∧
    vctRead.sys.currentEl = .el0 ∧
    vctRead.cpu.pc = 0x2004 ∧
    vctRead.cpu.getReg (x 1) = 0x5678 ∧
    vctRead.cpu.getReg (x 1) =
      (ecvRun (ecvState .el0 3 0 0
        (encode (.mrs (x 1) .cntvctEl0)))).cpu.getReg (x 1) ∧
    pctDenied.sys.currentEl = .el1 ∧
    pctDenied.cpu.pc = 0x400400 ∧
    pctDenied.sys.esrEl1 = esrForSysRegTrap .cntpctssEl0 false (x 0) ∧
    vctDenied.sys.currentEl = .el1 ∧
    vctDenied.cpu.pc = 0x400400 ∧
    vctDenied.sys.esrEl1 = esrForSysRegTrap .cntvctssEl0 false (x 1) := by
  native_decide

theorem ecv_el1_vm_counter_traps :
    let pctTrap := ecvRun (ecvState .el1 3 hcrVmBit 0
      (encode (.mrs (x 0) .cntpctssEl0)))
    let vctAllowed := ecvRun (ecvState .el1 3 hcrVmBit 0
      (encode (.mrs (x 1) .cntvctssEl0)))
    let vctTrap := ecvRun (ecvState .el1 3 hcrVmBit cnthctlEl1TvctBit
      (encode (.mrs (x 1) .cntvctssEl0)))
    let pctAllowed := ecvRun (ecvState .el1 3 hcrVmBit 3
      (encode (.mrs (x 0) .cntpctssEl0)))
    pctTrap.sys.currentEl = .el2 ∧
    pctTrap.cpu.pc = 0x800400 ∧
    pctTrap.sys.esrEl2 = esrForSysRegTrap .cntpctssEl0 false (x 0) ∧
    vctAllowed.sys.currentEl = .el1 ∧
    vctAllowed.cpu.pc = 0x2004 ∧
    vctAllowed.cpu.getReg (x 1) = 0x5678 ∧
    vctTrap.sys.currentEl = .el2 ∧
    vctTrap.cpu.pc = 0x800400 ∧
    vctTrap.sys.esrEl2 = esrForSysRegTrap .cntvctssEl0 false (x 1) ∧
    pctAllowed.sys.currentEl = .el1 ∧
    pctAllowed.cpu.pc = 0x2004 ∧
    pctAllowed.cpu.getReg (x 0) = 0x1234 := by
  native_decide
