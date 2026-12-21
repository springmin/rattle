-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! CPACR_EL1/CPTR_EL2 format switching and VHE host EL0 timer access. -/

theorem cpacr_cptr_encodings :
    encode (.mrs (x 0) .cpacrEl1) = 0xD5381040 ∧
    encode (.msr .cpacrEl1 (x 1)) = 0xD5181041 ∧
    encode (.mrs (x 0) .cptrEl2) = 0xD53C1140 ∧
    encode (.msr .cptrEl2 (x 1)) = 0xD51C1141 := by
  decide +kernel

theorem cpacr_cptr_roundtrip :
    decode? (encode (.mrs (x 0) .cpacrEl1)) = some (.mrs (x 0) .cpacrEl1) ∧
    decode? (encode (.msr .cpacrEl1 (x 1))) = some (.msr .cpacrEl1 (x 1)) ∧
    decode? (encode (.mrs (x 0) .cptrEl2)) = some (.mrs (x 0) .cptrEl2) ∧
    decode? (encode (.msr .cptrEl2 (x 1))) = some (.msr .cptrEl2 (x 1)) := by
  decide +kernel

def cptrTimerState (el : ExceptionLevel) (hcr cnthctl cntkctl : UInt64) : MachineState :=
  { sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr,
             cnthctlEl2 := cnthctl, cntkctlEl1 := cntkctl,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem cpacr_cptr_privilege_traps :
    sysRegClass .cpacrEl1 = .el1 ∧
    sysRegClass .cptrEl2 = .el2 ∧
    sysRegTrapTarget (cptrTimerState .el0 0 0 0) .cpacrEl1 false = .toEl1 ∧
    sysRegTrapTarget (cptrTimerState .el1 0 0 0) .cpacrEl1 false = .none ∧
    sysRegTrapTarget (cptrTimerState .el0 0 0 0) .cptrEl2 false = .toEl2 ∧
    sysRegTrapTarget (cptrTimerState .el1 0 0 0) .cptrEl2 false = .toEl2 ∧
    sysRegTrapTarget (cptrTimerState .el2 0 0 0) .cptrEl2 false = .none ∧
    sysRegTrapTarget (cptrTimerState .el3 0 0 0) .cptrEl2 false = .none := by
  decide +kernel

def cpState (el : ExceptionLevel) (hcr cpacr cptr : UInt64) : MachineState :=
  { cpu := { pc := 0x2000 }
    sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr,
             cpacrEl1 := cpacr, cptrEl2 := cptr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem cpacr_field_semantics :
    cpacrFpenBits 0 = 0 ∧
    cpacrFpenBits 0x100000 = 1 ∧
    cpacrFpenBits 0x200000 = 2 ∧
    cpacrFpenBits 0x300000 = 3 ∧
    cpacrZenBits 0x030000 = 3 ∧
    cpacrSmenBits 0x03000000 = 3 ∧
    fpAccessEnabledAt (cpState .el0 0 0x100000 0) .el1 = true ∧
    fpAccessEnabledAt (cpState .el0 0 0x100000 0) .el0 = false ∧
    fpAccessEnabledAt (cpState .el0 0 0x300000 0) .el0 = true ∧
    fpAccessEnabledAt (cpState .el0 0 0x200000 0) .el1 = false ∧
    fpAccessEnabledAt (cpState .el0 0 0 0) .el0 = false ∧
    fpAccessEnabledAt (cpState .el0 0 0x300000 0) .el2 = true := by
  decide +kernel

theorem cptr_classic_format_semantics :
    let allow := cpState .el1 0 0x300000 0
    let tfp := cpState .el1 0 0x300000 0x400
    let tz := cpState .el1 0 0x300000 0x100
    let tsm := cpState .el1 0 0x300000 0x1000
    let both := cpState .el1 0 0x300000 0x1400
    cptrEl2FormatVhe allow = false ∧
    cptrEl2FpField allow = 3 ∧
    cptrEl2ZenField allow = 3 ∧
    cptrEl2SmenField allow = 3 ∧
    fpAccessEnabledAt allow .el0 = true ∧
    fpAccessEnabledAt tfp .el0 = false ∧
    fpAccessEnabledAt tfp .el1 = false ∧
    fpAccessEnabledAt tfp .el2 = false ∧
    sveAccessEnabledAt tz .el1 = false ∧
    smeAccessEnabledAt tsm .el1 = false ∧
    sveAccessEnabledAt tz .el1 = false ∧
    fpAccessEnabledAt both .el1 = false ∧
    sveAccessEnabledAt both .el2 = false ∧
    smeAccessEnabledAt both .el2 = false := by
  decide +kernel

theorem cptr_vhe_format_semantics :
    let e2h := hcrE2hBit
    let e2hTge := hcrE2hBit ||| hcrTgeBit
    let allow := cpState .el2 e2h 0x03330000 0x03330000
    let allowHost := cpState .el2 e2hTge 0x03330000 0x03330000
    let el1Only := cpState .el2 e2h 0x03330000 0x00100000
    let el1OnlyHost := cpState .el2 e2hTge 0x03330000 0x00100000
    let none := cpState .el2 e2h 0x03330000 0
    cptrEl2FormatVhe allow = true ∧
    cptrEl2FpField allow = 3 ∧
    cptrEl2ZenField allow = 3 ∧
    cptrEl2SmenField allow = 3 ∧
    fpAccessEnabledAt allow .el2 = true ∧
    sveAccessEnabledAt allow .el2 = true ∧
    smeAccessEnabledAt allow .el2 = true ∧
    fpAccessEnabledAt allowHost .el0 = true ∧
    sveAccessEnabledAt allowHost .el0 = true ∧
    smeAccessEnabledAt allowHost .el0 = true ∧
    fpAccessEnabledAt el1Only .el2 = true ∧
    fpAccessEnabledAt el1Only .el1 = true ∧
    fpAccessEnabledAt el1OnlyHost .el0 = false ∧
    fpAccessEnabledAt el1Only .el0 = true ∧
    fpAccessEnabledAt none .el2 = false ∧
    sveAccessEnabledAt none .el0 = false ∧
    smeAccessEnabledAt none .el1 = false ∧
    -- E2H host EL0 skips CPACR_EL1 and uses CPTR_EL2 VHE format
    fpAccessEnabledAt (cpState .el0 e2hTge 0 0x03330000) .el0 = true ∧
    fpAccessEnabledAt (cpState .el0 e2hTge 0 0) .el0 = false := by
  decide +kernel

theorem vhe_host_el0_timer_matrix :
    let hostBase := cptrTimerState .el0 (hcrE2hBit ||| hcrTgeBit) 0 0
    let h0 := cptrTimerState .el0 (hcrE2hBit ||| hcrTgeBit) 0 0
    let pc := cptrTimerState .el0 (hcrE2hBit ||| hcrTgeBit) 1 0
    let vc := cptrTimerState .el0 (hcrE2hBit ||| hcrTgeBit) 2 0
    let pt := cptrTimerState .el0 (hcrE2hBit ||| hcrTgeBit) 0x200 0
    let vt := cptrTimerState .el0 (hcrE2hBit ||| hcrTgeBit) 0x100 0
    let all := cptrTimerState .el0 (hcrE2hBit ||| hcrTgeBit) 0x303 0
    elIsInHost hostBase .el0 = true ∧
    sysRegTrapTarget h0 .cntpctEl0 false = .toEl2 ∧
    sysRegTrapTarget h0 .cntvctEl0 false = .toEl2 ∧
    sysRegTrapTarget h0 .cntpCvalEl0 false = .toEl2 ∧
    sysRegTrapTarget h0 .cntvCvalEl0 false = .toEl2 ∧
    sysRegTrapTarget pc .cntpctEl0 false = .none ∧
    sysRegTrapTarget pc .cntvctEl0 false = .toEl2 ∧
    sysRegTrapTarget pc .cntpCvalEl0 false = .toEl2 ∧
    sysRegTrapTarget vc .cntvctEl0 false = .none ∧
    sysRegTrapTarget vc .cntpctEl0 false = .toEl2 ∧
    sysRegTrapTarget pt .cntpCvalEl0 false = .none ∧
    sysRegTrapTarget pt .cntpCtlEl0 true = .none ∧
    sysRegTrapTarget pt .cntvCvalEl0 false = .toEl2 ∧
    sysRegTrapTarget vt .cntvCvalEl0 false = .none ∧
    sysRegTrapTarget vt .cntvCtlEl0 true = .none ∧
    sysRegTrapTarget vt .cntpCvalEl0 false = .toEl2 ∧
    sysRegTrapTarget all .cntpctEl0 false = .none ∧
    sysRegTrapTarget all .cntvctEl0 false = .none ∧
    sysRegTrapTarget all .cntpCvalEl0 false = .none ∧
    sysRegTrapTarget all .cntpCtlEl0 true = .none ∧
    sysRegTrapTarget all .cntvCvalEl0 false = .none ∧
    sysRegTrapTarget all .cntvCtlEl0 true = .none ∧
    sysRegTrapTarget all .cntfrqEl0 false = .none ∧
    sysRegTrapTarget all .cntfrqEl0 true = .toEl2 ∧
    -- CNTKCTL_EL1 is ignored for host EL0 timer control
    sysRegTrapTarget (cptrTimerState .el0 (hcrE2hBit ||| hcrTgeBit) 0 0x303) .cntpctEl0 false = .toEl2 := by
  decide +kernel

theorem vhe_host_needs_e2h_and_tge :
    let e2hOnly := cptrTimerState .el0 hcrE2hBit 0 0x303
    let tgeOnly := cptrTimerState .el0 hcrTgeBit 0 0x303
    elIsInHost e2hOnly .el0 = false ∧
    elIsInHost tgeOnly .el0 = false ∧
    sysRegTrapTarget e2hOnly .cntpctEl0 false = .none ∧
    sysRegTrapTarget tgeOnly .cntpctEl0 false = .none := by
  decide +kernel

theorem e2h_nonhost_timer_bit_relocation :
    let vmE2h := hcrVmBit ||| hcrE2hBit
    let base := cptrTimerState .el1 vmE2h 0 0
    let oldPc := cptrTimerState .el1 vmE2h 1 0
    let newPc := cptrTimerState .el1 vmE2h 0x400 0
    let oldPt := cptrTimerState .el1 vmE2h 2 0
    let newPt := cptrTimerState .el1 vmE2h 0x800 0
    sysRegTrapTarget base .cntpctEl0 false = .toEl2 ∧
    sysRegTrapTarget oldPc .cntpctEl0 false = .toEl2 ∧
    sysRegTrapTarget newPc .cntpctEl0 false = .none ∧
    sysRegTrapTarget base .cntpCvalEl0 false = .toEl2 ∧
    sysRegTrapTarget oldPt .cntpCvalEl0 false = .toEl2 ∧
    sysRegTrapTarget newPt .cntpCvalEl0 false = .none := by
  decide +kernel

def cpExecProgram : Memory :=
  let mem := Memory.zero.write32 0x2000 (encode (.msr .cpacrEl1 (x 0)))
  mem.write32 0x2004 (encode (.mrs (x 1) .cpacrEl1))

def cpExecState (el : ExceptionLevel) (x0 : UInt64) : MachineState :=
  { cpu := { pc := 0x2000, mem := cpExecProgram,
             regs := RegFile.zero.set (x 0) x0 }
    sys := { currentEl := el, pstate := { el := el },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem cpacr_el1_exec_roundtrip_el1 :
    let s1 := match stepSystemWithSysRegs (cpExecState .el1 0x300000) with
      | .running m => m
      | _ => {}
    let s2 := match stepSystemWithSysRegs s1 with
      | .running m => m
      | _ => {}
    s1.cpu.pc = 0x2004 ∧ s1.sys.cpacrEl1 = 0x300000 ∧
    s2.cpu.pc = 0x2008 ∧ s2.cpu.getReg (x 1) = 0x300000 := by
  native_decide

theorem cpacr_el1_el0_traps_el1 :
    let s := match stepSystemWithSysRegs (cpExecState .el0 0x300000) with
      | .running m => m
      | _ => {}
    s.sys.currentEl = .el1 ∧
    s.cpu.pc = 0x400400 ∧
    s.sys.elrEl1 = 0x2004 ∧
    s.sys.esrEl1 = esrForSysRegTrap .cpacrEl1 true (x 0) ∧
    s.sys.cpacrEl1 = 0 := by
  native_decide

def cptrExecProgram : Memory :=
  let mem := Memory.zero.write32 0x2000 (encode (.msr .cptrEl2 (x 0)))
  mem.write32 0x2004 (encode (.mrs (x 1) .cptrEl2))

def cptrExecState (el : ExceptionLevel) (x0 : UInt64) : MachineState :=
  { cpu := { pc := 0x2000, mem := cptrExecProgram,
             regs := RegFile.zero.set (x 0) x0 }
    sys := { currentEl := el, pstate := { el := el },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem cptr_el2_exec_roundtrip_el2 :
    let s1 := match stepSystemWithSysRegs (cptrExecState .el2 0x03330000) with
      | .running m => m
      | _ => {}
    let s2 := match stepSystemWithSysRegs s1 with
      | .running m => m
      | _ => {}
    s1.cpu.pc = 0x2004 ∧ s1.sys.cptrEl2 = 0x03330000 ∧
    s2.cpu.pc = 0x2008 ∧ s2.cpu.getReg (x 1) = 0x03330000 := by
  native_decide

theorem cptr_el2_el1_traps_el2 :
    let s := match stepSystemWithSysRegs (cptrExecState .el1 0x400) with
      | .running m => m
      | _ => {}
    s.sys.currentEl = .el2 ∧
    s.cpu.pc = 0x800400 ∧
    s.sys.elrEl2 = 0x2004 ∧
    s.sys.esrEl2 = esrForSysRegTrap .cptrEl2 true (x 0) ∧
    s.sys.cptrEl2 = 0 := by
  native_decide

def vheTimerReadProgram : Memory :=
  Memory.zero.write32 0x2000 (encode (.mrs (x 0) .cntpctEl0))

def vheTimerReadState (hcr cnthctl : UInt64) : MachineState :=
  { cpu := { pc := 0x2000, mem := vheTimerReadProgram }
    sys := { currentEl := .el0, pstate := { el := .el0 },
             hcrEl2 := hcr, cnthctlEl2 := cnthctl,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 }
    timer := { cntpct := 0x1234 } }

theorem vhe_host_cntpct_trap_and_allow :
    let hcr := hcrE2hBit ||| hcrTgeBit
    let trapped := match stepSystemWithSysRegs (vheTimerReadState hcr 0) with
      | .running m => m
      | _ => {}
    let allowed := match stepSystemWithSysRegs (vheTimerReadState hcr 1) with
      | .running m => m
      | _ => {}
    trapped.sys.currentEl = .el2 ∧
    trapped.cpu.pc = 0x800400 ∧
    trapped.sys.elrEl2 = 0x2004 ∧
    trapped.sys.esrEl2 = esrForSysRegTrap .cntpctEl0 false (x 0) ∧
    trapped.cpu.getReg (x 0) = 0 ∧
    allowed.sys.currentEl = .el0 ∧
    allowed.cpu.pc = 0x2004 ∧
    allowed.cpu.getReg (x 0) = 0x1234 := by
  native_decide

def vheTimerWriteProgram : Memory :=
  let mem := Memory.zero.write32 0x2000 (encode (.msr .cntvCvalEl0 (x 1)))
  mem.write32 0x2004 (encode (.mrs (x 2) .cntvCvalEl0))

def vheTimerWriteState (hcr cnthctl : UInt64) : MachineState :=
  { cpu := { pc := 0x2000, mem := vheTimerWriteProgram,
             regs := RegFile.zero.set (x 1) 0x5678 }
    sys := { currentEl := .el0, pstate := { el := .el0 },
             hcrEl2 := hcr, cnthctlEl2 := cnthctl,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem vhe_host_cntv_cval_trap_and_allow :
    let hcr := hcrE2hBit ||| hcrTgeBit
    let trapped := match stepSystemWithSysRegs (vheTimerWriteState hcr 0) with
      | .running m => m
      | _ => {}
    let s1 := match stepSystemWithSysRegs (vheTimerWriteState hcr 0x100) with
      | .running m => m
      | _ => {}
    let s2 := match stepSystemWithSysRegs s1 with
      | .running m => m
      | _ => {}
    trapped.sys.currentEl = .el2 ∧
    trapped.cpu.pc = 0x800400 ∧
    trapped.sys.esrEl2 = esrForSysRegTrap .cntvCvalEl0 true (x 1) ∧
    trapped.vtimer.cntpCval = 0 ∧
    s1.sys.currentEl = .el0 ∧ s1.vtimer.cntpCval = 0x5678 ∧
    s2.sys.currentEl = .el0 ∧ s2.cpu.pc = 0x2008 ∧
    s2.cpu.getReg (x 2) = 0x5678 := by
  native_decide
