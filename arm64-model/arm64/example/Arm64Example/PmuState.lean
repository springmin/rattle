-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! PMUv3 counter state machine: PMCR_EL0 control/reset semantics,
    PMEVCNTR/PMEVTYPER direct and PMXEV indexed access, cycle/event counter
    ticking, PMCR.D 64-cycle divider, PMSWINC software increments, overflow
    flags and PMU PPI 23 interrupt generation. -/

theorem pmu_event_register_encodings :
    encode (.mrs (x 0) (.pmevcntr 0)) = 0xD53BE800 ∧
    encode (.mrs (x 0) (.pmevcntr 1)) = 0xD53BE820 ∧
    encode (.mrs (x 0) (.pmevcntr 15)) = 0xD53BE9E0 ∧
    encode (.mrs (x 0) (.pmevcntr 30)) = 0xD53BEBC0 ∧
    encode (.mrs (x 0) (.pmevtyper 0)) = 0xD53BEC00 ∧
    encode (.mrs (x 0) (.pmevtyper 15)) = 0xD53BEDE0 ∧
    encode (.mrs (x 0) (.pmevtyper 30)) = 0xD53BEFC0 ∧
    encode (.mrs (x 0) .pmxevtyperEl0) = 0xD53B9D20 ∧
    encode (.mrs (x 0) .pmxevcntrEl0) = 0xD53B9D40 ∧
    encode (.msr (.pmevcntr 0) (x 1)) = 0xD51BE801 ∧
    decode? 0xD53BE800 = some (.mrs (x 0) (.pmevcntr 0)) ∧
    decode? 0xD53BE9E0 = some (.mrs (x 0) (.pmevcntr 15)) ∧
    decode? 0xD53BEBC0 = some (.mrs (x 0) (.pmevcntr 30)) ∧
    decode? 0xD53BEC00 = some (.mrs (x 0) (.pmevtyper 0)) ∧
    decode? 0xD53BEDE0 = some (.mrs (x 0) (.pmevtyper 15)) ∧
    decode? 0xD53BEFC0 = some (.mrs (x 0) (.pmevtyper 30)) ∧
    decode? 0xD53B9D20 = some (.mrs (x 0) .pmxevtyperEl0) ∧
    decode? 0xD53B9D40 = some (.mrs (x 0) .pmxevcntrEl0) ∧
    decode? 0xD51BE801 = some (.msr (.pmevcntr 0) (x 1)) ∧
    decode? 0xD53BEFE0 = some (.mrs (x 0) .pmccfiltrEl0) ∧
    decode? (encode (.msr (.pmevtyper 30) (x 3))) =
      some (.msr (.pmevtyper 30) (x 3)) ∧
    sysRegClass (.pmevcntr 7) = .el0 ∧
    sysRegClass (.pmevtyper 7) = .el0 ∧
    sysRegClass .pmxevcntrEl0 = .el0 ∧
    sysRegClass .pmxevtyperEl0 = .el0 := by
  decide +kernel

def pmuMachine : MachineState :=
  { cpu := { pc := 0x2000 }
    sys := { currentEl := .el0, pstate := { el := .el0, i := true } } }

theorem pmu_pmcr_and_pmuserenr_semantics :
    let m0 := pmuMachine
    let m1 := writeSysReg m0 .pmcrEl0 0x420
    let m2 := writeSysReg m0 (.pmevcntr 0) 0x1234
    let m3 := writeSysReg (writeSysReg m2 (.pmevcntr 30) 0x5678)
      .pmccntrEl0 0x9999
    let m4 := writeSysReg m3 .pmovssetEl0 0x80000003
    let mResetE := writeSysReg m4 .pmcrEl0 0x3
    let mSet := writeSysReg m0 (.pmevcntr 0) 0x77
    let mSet := writeSysReg mSet .pmccntrEl0 0x9999
    let mSet := writeSysReg mSet .pmovssetEl0 0x80000003
    let mResetC := writeSysReg mSet .pmcrEl0 0x5
    let mUser := writeSysReg m0 .pmuserenrEl0 0xFFFFFFFF
    readSysReg m0 .pmcrEl0 = 0xF800 ∧
    readSysReg m1 .pmcrEl0 = 0xF820 ∧
    readSysReg mResetE .pmcrEl0 = 0xF801 ∧
    readSysReg mResetE (.pmevcntr 0) = 0 ∧
    readSysReg mResetE (.pmevcntr 30) = 0 ∧
    readSysReg mResetE .pmccntrEl0 = 0x9999 ∧
    readSysReg mResetE .pmovssetEl0 = 0x80000000 ∧
    readSysReg mResetC .pmcrEl0 = 0xF801 ∧
    readSysReg mResetC (.pmevcntr 0) = 0x77 ∧
    readSysReg mResetC .pmccntrEl0 = 0 ∧
    readSysReg mResetC .pmovssetEl0 = 0x3 ∧
    readSysReg mUser .pmuserenrEl0 = 0xF := by
  native_decide

theorem pmu_event_counting_and_swinc :
    let m0 := writeSysReg pmuMachine .pmcrEl0 0x1
    let m1 := writeSysReg m0 (.pmevtyper 0) pmuInstrRetiredEvent
    let m1 := writeSysReg m1 (.pmevtyper 1) pmuCpuCyclesEvent
    let m1 := writeSysReg m1 (.pmevtyper 2) pmuSwIncrEvent
    let m2 := writeSysReg m1 .pmcntensetEl0 0x80000007
    let m3 := tickAndService m2 5
    let m4 := writeSysReg m3 .pmswincEl0 0x7
    let m5 := writeSysReg m4 .pmselrEl0 2
    let m6 := writeSysReg m5 .pmxevtyperEl0 0x11
    let m7 := writeSysReg m5 .pmxevcntrEl0 0x1234
    let mOff := writeSysReg m4 .pmcrEl0 0
    let mOff1 := writeSysReg mOff .pmswincEl0 0xFF
    let mDis := writeSysReg m4 .pmcntenclrEl0 0x4
    let mDis1 := writeSysReg mDis .pmswincEl0 0x4
    let mSel31 := writeSysReg m0 .pmselrEl0 31
    let mCf := writeSysReg mSel31 .pmxevtyperEl0 0x80000000
    let mCc := writeSysReg mCf .pmxevcntrEl0 0x1122334455667788
    readSysReg m3 (.pmevcntr 0) = 5 ∧
    readSysReg m3 (.pmevcntr 1) = 5 ∧
    readSysReg m3 (.pmevcntr 2) = 0 ∧
    readSysReg m3 .pmccntrEl0 = 5 ∧
    readSysReg m4 (.pmevcntr 0) = 5 ∧
    readSysReg m4 (.pmevcntr 1) = 5 ∧
    readSysReg m4 (.pmevcntr 2) = 1 ∧
    readSysReg m5 .pmxevcntrEl0 = 1 ∧
    readSysReg m6 .pmxevtyperEl0 = 0x11 ∧
    readSysReg m7 .pmxevcntrEl0 = 0x1234 ∧
    readSysReg m7 (.pmevcntr 2) = 0x1234 ∧
    readSysReg mOff1 (.pmevcntr 2) = 1 ∧
    readSysReg mDis1 (.pmevcntr 2) = 1 ∧
    readSysReg mCf .pmccfiltrEl0 = 0x80000000 ∧
    readSysReg mCc .pmccntrEl0 = 0x1122334455667788 ∧
    readSysReg mCc .pmxevcntrEl0 = 0x1122334455667788 := by
  native_decide

theorem pmu_overflow_irq_and_divider :
    let m0 := writeSysReg pmuMachine .pmcrEl0 0x1
    let m1 := writeSysReg m0 (.pmevtyper 0) pmuCpuCyclesEvent
    let m2 := writeSysReg m1 (.pmevcntr 0) 0xFFFFFFFF
    let m3 := writeSysReg m2 .pmcntensetEl0 0x1
    let m4 := tickAndService m3 1
    let mlp0 := writeSysReg m0 .pmcrEl0 0x81
    let mlp1 := writeSysReg mlp0 (.pmevtyper 1) pmuCpuCyclesEvent
    let mlp2 := writeSysReg mlp1 (.pmevcntr 1) 0xFFFFFFFF
    let mlp3 := writeSysReg mlp2 .pmcntensetEl0 0x2
    let mlp4 := tickAndService mlp3 1
    let mlp5 := writeSysReg mlp4 (.pmevcntr 1) 0xFFFFFFFFFFFFFFFF
    let mlp6 := tickAndService mlp5 1
    let mc0 := writeSysReg m0 .pmcrEl0 0x41
    let mc1 := writeSysReg mc0 .pmcntensetEl0 0x80000000
    let mc2 := writeSysReg mc1 .pmintensetEl1 0x80000000
    let mc3 := writeSysReg mc2 .pmccntrEl0 0xFFFFFFFFFFFF0000
    let mc4 := tickAndService mc3 0x10000
    let mc5 := writeSysReg mc4 .pmovsclrEl0 0x80000000
    let md0 := writeSysReg pmuMachine .pmcrEl0 0x9
    let md1 := writeSysReg md0 .pmcntensetEl0 0x80000000
    let md2 := writeSysReg md1 .pmccntrEl0 10
    let mdA := tickAndService md2 1
    let mdB := tickAndService mdA 62
    let mdC := tickAndService mdB 1
    readSysReg m4 (.pmevcntr 0) = 0 ∧
    readSysReg m4 .pmovssetEl0 = 0x1 ∧
    m4.gic.pending = 0 ∧
    readSysReg mlp4 (.pmevcntr 1) = 0x100000000 ∧
    readSysReg mlp4 .pmovssetEl0 = 0 ∧
    readSysReg mlp6 (.pmevcntr 1) = 0 ∧
    readSysReg mlp6 .pmovssetEl0 = 0x2 ∧
    readSysReg mc4 .pmccntrEl0 = 0 ∧
    readSysReg mc4 .pmovssetEl0 = 0x80000000 ∧
    mc4.gic.pendingIrq? = some 23 ∧
    readSysReg mc5 .pmovssetEl0 = 0 ∧
    readSysReg mdA .pmccntrEl0 = 10 ∧
    mdA.sys.pmuEvents.dividerAccum = 1 ∧
    readSysReg mdB .pmccntrEl0 = 10 ∧
    mdB.sys.pmuEvents.dividerAccum = 63 ∧
    readSysReg mdC .pmccntrEl0 = 11 ∧
    mdC.sys.pmuEvents.dividerAccum = 0 := by
  native_decide

def pmuExecMem : Memory :=
  let m := Memory.zero.write32 0x2000 (encode (.movz (x 1) 0xA5 0))
  let m := m.write32 0x2004 (encode (.msr (.pmevcntr 5) (x 1)))
  let m := m.write32 0x2008 (encode (.mrs (x 2) (.pmevcntr 5)))
  let m := m.write32 0x200C (encode (.movz (x 3) 1 0))
  let m := m.write32 0x2010 (encode (.msr .pmcrEl0 (x 3)))
  let m := m.write32 0x2014 (encode (.mrs (x 4) .pmcrEl0))
  m

def pmuExecState : MachineState :=
  { cpu := { pc := 0x2000, mem := pmuExecMem }
    sys := { currentEl := .el0, pstate := { el := .el0, i := true } } }

def pmuExecSteps : Nat → MachineState → MachineState
  | 0, m => m
  | n + 1, m =>
      match stepSystemWithSysRegs m with
      | .running m' => pmuExecSteps n m'
      | _ => m

theorem pmu_exec_event_registers :
    let r := pmuExecSteps 6 pmuExecState
    r.cpu.pc = 0x2018 ∧
    r.cpu.getReg (x 2) = 0xA5 ∧
    r.cpu.getReg (x 4) = 0xF801 ∧
    readSysReg r (.pmevcntr 5) = 0xA5 := by
  native_decide

def pmuExcBase (el : ExceptionLevel) : MachineState :=
  { cpu := { pc := 0x2000 }
    sys := { currentEl := el
             pstate := { el := el }
             vbarEl1 := 0x400000
             vbarEl2 := 0x800000
             vbarEl3 := 0x600000
             pmovssetEl0 := 1
             pmintensetEl1 := 1 } }

def pmuExcWith (el : ExceptionLevel) (mdcr3 mdcr2 pmecr : UInt64)
    (pm : Bool := false) : MachineState :=
  let m := writeSysReg (pmuExcBase el) .mdcrEl3 mdcr3
  let m := writeSysReg m .mdcrEl2 mdcr2
  let m := writeSysReg m .pmecrEl1 pmecr
  { m with sys := { m.sys with pstate := { m.sys.pstate with pm := pm } } }

theorem pmu_profiling_exception_and_pmee :
    let m1 := pmuExcWith .el1 ((1 : UInt64) <<< 40) ((1 : UInt64) <<< 40) 7
    let el1Exc := pmuServicePending m1
    let kpmeMasked := pmuServicePending
      (pmuExcWith .el1 ((1 : UInt64) <<< 40) ((1 : UInt64) <<< 40) 3)
    let pmMasked := pmuServicePending
      (pmuExcWith .el1 ((1 : UInt64) <<< 40) ((1 : UInt64) <<< 40) 7 true)
    let el0Exc := pmuServicePending
      (pmuExcWith .el0 ((1 : UInt64) <<< 40) ((1 : UInt64) <<< 40) 7)
    let tgeBase := pmuExcWith .el0 ((1 : UInt64) <<< 40)
      ((1 : UInt64) <<< 40) 7
    let tgeState := { tgeBase with
      sys := { tgeBase.sys with hcrEl2 := hcrTgeBit } }
    let tgeExc := pmuServicePending tgeState
    let el2Exc := pmuServicePending
      (pmuExcWith .el1 ((1 : UInt64) <<< 40) ((3 : UInt64) <<< 40) 0)
    let el3Exc := pmuServicePending
      (pmuExcWith .el1 ((3 : UInt64) <<< 40) 0 0)
    let irqState := pmuServicePending (pmuExcWith .el1 0 0 0)
    let offState := pmuServicePending
      (pmuExcWith .el1 ((1 : UInt64) <<< 40) ((1 : UInt64) <<< 40) 2)
    el1Exc.sys.currentEl = .el1 ∧
    el1Exc.sys.esrEl1 = esrForProfilingException 0 false ∧
    el1Exc.sys.elrEl1 = 0x2000 ∧
    el1Exc.cpu.pc = 0x400000 ∧
    el1Exc.sys.pstate.pm = true ∧
    el1Exc.gic.pendingIrq? = none ∧
    kpmeMasked.sys.currentEl = .el1 ∧ kpmeMasked.cpu.pc = 0x2000 ∧
    kpmeMasked.sys.esrEl1 = 0 ∧ kpmeMasked.gic.pendingIrq? = none ∧
    pmMasked.sys.currentEl = .el1 ∧ pmMasked.cpu.pc = 0x2000 ∧
    pmMasked.sys.esrEl1 = 0 ∧ pmMasked.gic.pendingIrq? = none ∧
    el0Exc.sys.currentEl = .el1 ∧
    el0Exc.sys.esrEl1 = esrForProfilingException 0 false ∧
    el0Exc.sys.elrEl1 = 0x2000 ∧
    el0Exc.cpu.pc = 0x400400 ∧
    el0Exc.sys.pstate.pm = true ∧
    el0Exc.sys.spsrEl1.el = .el0 ∧
    tgeExc.sys.currentEl = .el2 ∧
    tgeExc.sys.esrEl2 = esrForProfilingException 0 false ∧
    tgeExc.cpu.pc = 0x800400 ∧
    el2Exc.sys.currentEl = .el2 ∧
    el2Exc.sys.esrEl2 = esrForProfilingException 0 false ∧
    el2Exc.sys.elrEl2 = 0x2000 ∧
    el2Exc.cpu.pc = 0x800400 ∧
    el2Exc.sys.pstate.pm = true ∧
    el3Exc.sys.currentEl = .el3 ∧
    el3Exc.sys.esrEl3 = esrForProfilingException 0 false ∧
    el3Exc.sys.elrEl3 = 0x2000 ∧
    el3Exc.cpu.pc = 0x600400 ∧
    el3Exc.sys.pstate.pm = true ∧
    irqState.sys.currentEl = .el1 ∧ irqState.cpu.pc = 0x2000 ∧
    irqState.sys.esrEl1 = 0 ∧
    irqState.gic.pendingIrq? = some 23 ∧
    offState.sys.currentEl = .el1 ∧ offState.cpu.pc = 0x2000 ∧
    offState.sys.esrEl1 = 0 ∧ offState.gic.pendingIrq? = none := by
  native_decide
