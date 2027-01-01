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
    sys := { currentEl := .el0, pstate := { el := .el0, i := true }
             mdcrEl3 := mdcrEl3EnPm2Bit ||| mdcrEl3SpmeBit } }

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
    readSysReg mUser .pmuserenrEl0 = 0x7F := by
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
    sys := { currentEl := .el0, pstate := { el := .el0, i := true }
             pmuserenrEl0 := 1 } }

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

theorem pmu_snapshot_register_encodings :
    SysRegId.code .pmsscrEl1 = 0xD5389D60 ∧
    SysRegId.code .pmccntsvrEl1 = 0xD530EBE0 ∧
    SysRegId.code .pmicntsvrEl1 = 0xD530EC00 ∧
    SysRegId.code (.pmevcntsvr 0) = 0xD530E800 ∧
    SysRegId.code (.pmevcntsvr 7) = 0xD530E8E0 ∧
    SysRegId.code (.pmevcntsvr 8) = 0xD530E900 ∧
    SysRegId.code (.pmevcntsvr 16) = 0xD530EA00 ∧
    SysRegId.code (.pmevcntsvr 24) = 0xD530EB00 ∧
    SysRegId.code (.pmevcntsvr 30) = 0xD530EBC0 ∧
    encode (.mrs (x 0) .pmsscrEl1) = 0xD5389D60 ∧
    encode (.msr .pmsscrEl1 (x 1)) = 0xD5189D61 ∧
    encode (.mrs (x 0) .pmccntsvrEl1) = 0xD530EBE0 ∧
    encode (.mrs (x 0) .pmicntsvrEl1) = 0xD530EC00 ∧
    encode (.mrs (x 0) (.pmevcntsvr 0)) = 0xD530E800 ∧
    encode (.mrs (x 0) (.pmevcntsvr 30)) = 0xD530EBC0 ∧
    decode? 0xD5389D60 = some (.mrs (x 0) .pmsscrEl1) ∧
    decode? 0xD5189D61 = some (.msr .pmsscrEl1 (x 1)) ∧
    decode? 0xD530EBE0 = some (.mrs (x 0) .pmccntsvrEl1) ∧
    decode? 0xD530EC00 = some (.mrs (x 0) .pmicntsvrEl1) ∧
    decode? 0xD530E800 = some (.mrs (x 0) (.pmevcntsvr 0)) ∧
    decode? 0xD530E8E0 = some (.mrs (x 0) (.pmevcntsvr 7)) ∧
    decode? 0xD530E900 = some (.mrs (x 0) (.pmevcntsvr 8)) ∧
    decode? 0xD530EA00 = some (.mrs (x 0) (.pmevcntsvr 16)) ∧
    decode? 0xD530EB00 = some (.mrs (x 0) (.pmevcntsvr 24)) ∧
    decode? 0xD530EBC0 = some (.mrs (x 0) (.pmevcntsvr 30)) ∧
    sysRegClass .pmsscrEl1 = .el1 ∧
    sysRegClass .pmccntsvrEl1 = .el1 ∧
    sysRegClass .pmicntsvrEl1 = .el1 ∧
    sysRegClass (.pmevcntsvr 17) = .el1 := by
  decide +kernel

def pmuSnapMachine : MachineState :=
  { cpu := { pc := 0x2000 }
    sys := { currentEl := .el1, pstate := { el := .el1 } } }

theorem pmu_snapshot_capture_semantics :
    let m0 := pmuSnapMachine
    let m1 := writeSysReg m0 (.pmevcntr 0) 0x1111
    let m1 := writeSysReg m1 (.pmevcntr 30) 0x2222
    let m1 := writeSysReg m1 .pmccntrEl0 0x3333
    let m1 := writeSysReg m1 .pmicntrEl0 0x6666
    let allow3 : UInt64 := ((1 : UInt64) <<< 44) ||| ((3 : UInt64) <<< 30)
    let m2 := writeSysReg m1 .mdcrEl3 allow3
    let captured := writeSysReg m2 .pmsscrEl1 1
    let m3 := writeSysReg captured (.pmevcntr 0) 0x4444
    let m3 := writeSysReg m3 .pmccntrEl0 0x5555
    let ignoredZero := writeSysReg m3 .pmsscrEl1 0
    let recaptured := writeSysReg m3 .pmsscrEl1 1
    let disabled := writeSysReg
      (writeSysReg m1 .mdcrEl3 ((1 : UInt64) <<< 44)) .pmsscrEl1 1
    let prohibited := writeSysReg
      (writeSysReg m1 .mdcrEl3
        (((1 : UInt64) <<< 44) ||| ((2 : UInt64) <<< 30))) .pmsscrEl1 1
    let delegatedAllow := writeSysReg
      (writeSysReg (writeSysReg m1 .pmecrEl1 ((3 : UInt64) <<< 3))
        .mdcrEl2 ((1 : UInt64) <<< 30))
      .mdcrEl3 (((1 : UInt64) <<< 44) ||| ((1 : UInt64) <<< 30))
    let delegatedAllow := writeSysReg delegatedAllow .pmsscrEl1 1
    let delegatedProhibit := writeSysReg
      (writeSysReg
        (writeSysReg (writeSysReg m1 .pmecrEl1 ((2 : UInt64) <<< 3))
          .mdcrEl2 ((1 : UInt64) <<< 30))
        .mdcrEl3 (((1 : UInt64) <<< 44) ||| ((1 : UInt64) <<< 30)))
      .pmsscrEl1 1
    let reservedSse := writeSysReg
      (writeSysReg
        (writeSysReg (writeSysReg m1 .pmecrEl1 ((1 : UInt64) <<< 3))
          .mdcrEl2 ((1 : UInt64) <<< 30))
        .mdcrEl3 (((1 : UInt64) <<< 44) ||| ((1 : UInt64) <<< 30)))
      .pmsscrEl1 1
    let osLocked := writeSysReg
      (writeSysReg m1 .oslarEl1 1) .mdcrEl3 allow3
    let osLocked := writeSysReg osLocked .pmsscrEl1 1
    readSysReg m0 .pmsscrEl1 = 0x100000000 ∧
    readSysReg m0 .pmccntsvrEl1 = 0 ∧
    readSysReg m0 .pmicntsvrEl1 = 0 ∧
    readSysReg m0 (.pmevcntsvr 0) = 0 ∧
    readSysReg captured .pmsscrEl1 = 0 ∧
    readSysReg captured .pmccntsvrEl1 = 0x3333 ∧
    readSysReg captured .pmicntsvrEl1 = 0x6666 ∧
    readSysReg captured (.pmevcntsvr 0) = 0x1111 ∧
    readSysReg captured (.pmevcntsvr 30) = 0x2222 ∧
    readSysReg ignoredZero .pmsscrEl1 = 0 ∧
    readSysReg ignoredZero .pmccntsvrEl1 = 0x3333 ∧
    readSysReg ignoredZero (.pmevcntsvr 0) = 0x1111 ∧
    readSysReg recaptured .pmsscrEl1 = 0 ∧
    readSysReg recaptured .pmccntsvrEl1 = 0x5555 ∧
    readSysReg recaptured (.pmevcntsvr 0) = 0x4444 ∧
    readSysReg disabled .pmsscrEl1 = 0x100000000 ∧
    readSysReg disabled .pmicntsvrEl1 = 0 ∧
    readSysReg disabled (.pmevcntsvr 0) = 0 ∧
    readSysReg prohibited .pmsscrEl1 = 0x100000000 ∧
    readSysReg prohibited .pmccntsvrEl1 = 0 ∧
    readSysReg delegatedAllow .pmsscrEl1 = 0 ∧
    readSysReg delegatedAllow .pmccntsvrEl1 = 0x3333 ∧
    readSysReg delegatedAllow .pmicntsvrEl1 = 0x6666 ∧
    readSysReg delegatedAllow (.pmevcntsvr 30) = 0x2222 ∧
    readSysReg delegatedProhibit .pmsscrEl1 = 0x100000000 ∧
    readSysReg delegatedProhibit .pmccntsvrEl1 = 0 ∧
    readSysReg reservedSse .pmsscrEl1 = 0x100000000 ∧
    readSysReg reservedSse .pmccntsvrEl1 = 0 ∧
    readSysReg osLocked .pmsscrEl1 = 0x100000000 ∧
    readSysReg osLocked .pmccntsvrEl1 = 0 := by
  native_decide

theorem pmu_snapshot_brbe_freeze :
    let m0 := pmuSnapMachine
    let m0 := writeSysReg m0 (.pmevcntr 5) 0xABCD
    let allow3 : UInt64 := ((1 : UInt64) <<< 44) ||| ((3 : UInt64) <<< 30)
    let sbrbe3 : UInt64 := (3 : UInt64) <<< 32
    let base := writeSysReg m0 .mdcrEl3 (allow3 ||| sbrbe3)
    let freezeBase := writeSysReg
      (writeSysReg base .brbcrEl1 0x202) .brbcrEl2 0x220
    let freezeBase := { freezeBase with vtimer :=
      { freezeBase.vtimer with cntpct := 0x5678 } }
    let captured := writeSysReg freezeBase .pmsscrEl1 1
    let noEl2Fz := writeSysReg
      (writeSysReg base .brbcrEl1 0x202) .brbcrEl2 0x20
    let noFrozen := writeSysReg noEl2Fz .pmsscrEl1 1
    let noSbrbe := writeSysReg
      (writeSysReg (writeSysReg m0 .mdcrEl3 allow3) .brbcrEl1 0x202)
      .brbcrEl2 0x220
    let notAllowed := writeSysReg noSbrbe .pmsscrEl1 1
    readSysReg freezeBase .brbcrEl1 = 0x202 ∧
    readSysReg freezeBase .brbcrEl2 = 0x220 ∧
    (readSysReg freezeBase .brbfcrEl1 &&& 0x80) = 0 ∧
    captured.sys.pmuEvents.savedCounters.getD 5 0 = 0xABCD ∧
    (readSysReg captured .brbfcrEl1 &&& 0x80) = 0x80 ∧
    readSysReg captured .brbtsEl1 = 0x5678 ∧
    captured.sys.pmuEvents.pmsscrEl1 = 0 ∧
    (readSysReg noFrozen .brbfcrEl1 &&& 0x80) = 0 ∧
    readSysReg noFrozen .brbtsEl1 = 0 ∧
    noFrozen.sys.pmuEvents.pmsscrEl1 = 0 ∧
    (readSysReg notAllowed .brbfcrEl1 &&& 0x80) = 0 ∧
    readSysReg notAllowed .brbtsEl1 = 0 ∧
    notAllowed.sys.pmuEvents.pmsscrEl1 = 0 := by
  native_decide

def pmuSnapProgram (instr : Instr) : Memory :=
  let m := Memory.zero.write32 0x2000 (encode instr)
  m.write32 0x2004 (encode .nop)

def pmuSnapState (el : ExceptionLevel) (instr : Instr)
    (mdcr3 : UInt64 := 0) (mdcr2 : UInt64 := 31)
    (hdfgrtr : UInt64 := 0) (hdfgwtr : UInt64 := 0)
    (fgt2 : Bool := false) : MachineState :=
  { cpu := { pc := 0x2000, mem := pmuSnapProgram instr }
    sys := { currentEl := el
             pstate := { el := el }
             vbarEl1 := 0x400000, vbarEl2 := 0x800000,
             vbarEl3 := 0x600000
             mdcrEl3 := mdcr3
             mdcrEl2 := mdcr2
             scrEl3 := if fgt2 then scrFgten2Bit else 0
             hdfgrtr2El2 := hdfgrtr
             hdfgwtr2El2 := hdfgwtr } }

def pmuSnapStep (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem pmu_snapshot_traps_and_access :
    let allowEnPMSS : UInt64 := (1 : UInt64) <<< 44
    let trapEl3 := pmuSnapStep (pmuSnapState .el1 (.mrs (x 1) .pmsscrEl1))
    let el2Trap := pmuSnapStep (pmuSnapState .el2 (.mrs (x 1) .pmsscrEl1))
    let allowRead := pmuSnapStep
      (pmuSnapState .el1 (.mrs (x 1) .pmsscrEl1) allowEnPMSS)
    let el2Allow := pmuSnapStep
      (pmuSnapState .el2 (.mrs (x 1) .pmccntsvrEl1) allowEnPMSS)
    let el0Undef := pmuSnapStep
      (pmuSnapState .el0 (.mrs (x 1) .pmsscrEl1) allowEnPMSS)
    let writeSavedUndef := pmuSnapStep
      (pmuSnapState .el1 (.msr .pmccntsvrEl1 (x 1)) allowEnPMSS)
    let writeInstrSavedUndef := pmuSnapStep
      (pmuSnapState .el1 (.msr .pmicntsvrEl1 (x 1)) allowEnPMSS)
    let instrSavedAllow := pmuSnapStep
      (pmuSnapState .el1 (.mrs (x 1) .pmicntsvrEl1) allowEnPMSS)
    let instrSavedFgtTrap := pmuSnapStep
      (pmuSnapState .el1 (.mrs (x 1) .pmicntsvrEl1) allowEnPMSS 31
        0 0 true)
    let writePmscr := pmuSnapStep
      (pmuSnapState .el1 (.msr .pmsscrEl1 (x 0)) allowEnPMSS)
    let fgtReadTrap := pmuSnapStep
      (pmuSnapState .el1 (.mrs (x 1) .pmsscrEl1) allowEnPMSS 31 0 0 true)
    let fgtReadAllow := pmuSnapStep
      (pmuSnapState .el1 (.mrs (x 1) .pmsscrEl1) allowEnPMSS 31
        ((1 : UInt64) <<< 7) 0 true)
    let fgtDataTrap := pmuSnapStep
      (pmuSnapState .el1 (.mrs (x 1) (.pmevcntsvr 0)) allowEnPMSS 31
        ((1 : UInt64) <<< 7) 0 true)
    let fgtDataAllow := pmuSnapStep
      (pmuSnapState .el1 (.mrs (x 1) (.pmevcntsvr 0)) allowEnPMSS 31
        ((1 : UInt64) <<< 6) 0 true)
    let fgtWriteTrap := pmuSnapStep
      (pmuSnapState .el1 (.msr .pmsscrEl1 (x 0)) allowEnPMSS 31 0 0 true)
    let fgtWriteAllow := pmuSnapStep
      (pmuSnapState .el1 (.msr .pmsscrEl1 (x 0)) allowEnPMSS 31 0
        ((1 : UInt64) <<< 7) true)
    let fgtOverEl3 := pmuSnapStep
      (pmuSnapState .el1 (.mrs (x 1) .pmsscrEl1) 0 31 0 0 true)
    let hpmnAllow := pmuSnapStep
      (pmuSnapState .el1 (.mrs (x 1) (.pmevcntsvr 3)) allowEnPMSS 4)
    let hpmnTrap := pmuSnapStep
      (pmuSnapState .el1 (.mrs (x 1) (.pmevcntsvr 4)) allowEnPMSS 4)
    let hpmnCycleAllow := pmuSnapStep
      (pmuSnapState .el1 (.mrs (x 1) .pmccntsvrEl1) allowEnPMSS 4)
    trapEl3.sys.currentEl = .el3 ∧
    trapEl3.sys.esrEl3 = esrForSysRegTrap .pmsscrEl1 false (x 1) ∧
    trapEl3.sys.elrEl3 = 0x2004 ∧
    trapEl3.cpu.pc = 0x600400 ∧
    el2Trap.sys.currentEl = .el3 ∧
    el2Trap.sys.esrEl3 = esrForSysRegTrap .pmsscrEl1 false (x 1) ∧
    allowRead.sys.currentEl = .el1 ∧ allowRead.cpu.pc = 0x2004 ∧
    allowRead.cpu.getReg (x 1) = 0x100000000 ∧
    el2Allow.sys.currentEl = .el2 ∧ el2Allow.cpu.pc = 0x2004 ∧
    el0Undef.sys.currentEl = .el1 ∧
    el0Undef.sys.esrEl1 = esrForUndefinedInstruction ∧
    writeSavedUndef.sys.currentEl = .el1 ∧
    writeSavedUndef.sys.esrEl1 = esrForUndefinedInstruction ∧
    writeInstrSavedUndef.sys.currentEl = .el1 ∧
    writeInstrSavedUndef.sys.esrEl1 = esrForUndefinedInstruction ∧
    instrSavedAllow.sys.currentEl = .el1 ∧
    instrSavedAllow.cpu.pc = 0x2004 ∧
    instrSavedFgtTrap.sys.currentEl = .el2 ∧
    instrSavedFgtTrap.sys.esrEl2 =
      esrForSysRegTrap .pmicntsvrEl1 false (x 1) ∧
    writePmscr.sys.currentEl = .el1 ∧ writePmscr.cpu.pc = 0x2004 ∧
    fgtReadTrap.sys.currentEl = .el2 ∧
    fgtReadTrap.sys.esrEl2 = esrForSysRegTrap .pmsscrEl1 false (x 1) ∧
    fgtReadAllow.sys.currentEl = .el1 ∧
    fgtReadAllow.cpu.pc = 0x2004 ∧
    fgtDataTrap.sys.currentEl = .el2 ∧
    fgtDataTrap.sys.esrEl2 =
      esrForSysRegTrap (.pmevcntsvr 0) false (x 1) ∧
    fgtDataAllow.sys.currentEl = .el1 ∧
    fgtDataAllow.cpu.getReg (x 1) = 0 ∧
    fgtWriteTrap.sys.currentEl = .el2 ∧
    fgtWriteTrap.sys.esrEl2 = esrForSysRegTrap .pmsscrEl1 true (x 0) ∧
    fgtWriteAllow.sys.currentEl = .el1 ∧
    fgtWriteAllow.cpu.pc = 0x2004 ∧
    fgtOverEl3.sys.currentEl = .el2 ∧
    fgtOverEl3.sys.esrEl2 = esrForSysRegTrap .pmsscrEl1 false (x 1) ∧
    hpmnAllow.sys.currentEl = .el1 ∧ hpmnAllow.cpu.pc = 0x2004 ∧
    hpmnTrap.sys.currentEl = .el2 ∧
    hpmnTrap.sys.esrEl2 =
      esrForSysRegTrap (.pmevcntsvr 4) false (x 1) ∧
    hpmnCycleAllow.sys.currentEl = .el1 ∧
    hpmnCycleAllow.cpu.pc = 0x2004 := by
  native_decide


def pmuInstrState (el : ExceptionLevel) (security : SecurityState := .secure) :
    MachineState :=
  { cpu := { pc := 0x2000 }
    sys := { currentEl := el
             pstate := { el := el, i := true }
             security := security
             mdcrEl3 := mdcrEl3EnPm2Bit ||| mdcrEl3SpmeBit
             pmcrEl0 := 1
             pmcntensetEl0 := pmuInstrCounterBit } }

theorem pmu_instruction_counter_counting_and_filters :
    let m0 := pmuMachine
    let base0 := pmuInstrState .el0 .secure
    let rDefault := tickAndService base0 5
    let rU := tickAndService
      (writeSysReg base0 .pmicfiltrEl0 ((1 : UInt64) <<< 30)) 5
    let el1Base := pmuInstrState .el1 .secure
    let rEl1 := tickAndService el1Base 5
    let rP := tickAndService
      (writeSysReg el1Base .pmicfiltrEl0 ((1 : UInt64) <<< 31)) 5
    let ns1Base := pmuInstrState .el1 .nonSecure
    let rNs1 := tickAndService ns1Base 5
    let rNs1P := tickAndService
      (writeSysReg ns1Base .pmicfiltrEl0 ((1 : UInt64) <<< 31)) 5
    let rNs1Mismatch := tickAndService
      (writeSysReg ns1Base .pmicfiltrEl0 (((1 : UInt64) <<< 31) |||
        ((1 : UInt64) <<< 29))) 5
    let ns0Base := pmuInstrState .el0 .nonSecure
    let rNs0U := tickAndService
      (writeSysReg ns0Base .pmicfiltrEl0 ((1 : UInt64) <<< 30)) 5
    let rNs0Match := tickAndService
      (writeSysReg ns0Base .pmicfiltrEl0 (((1 : UInt64) <<< 30) |||
        ((1 : UInt64) <<< 28))) 5
    let rNs2Off := tickAndService (pmuInstrState .el2 .nonSecure) 5
    let rNs2On := tickAndService
      (writeSysReg (pmuInstrState .el2 .nonSecure) .pmicfiltrEl0
        ((1 : UInt64) <<< 27)) 5
    let el3Base := pmuInstrState .el3 .secure
    let rEl3 := tickAndService el3Base 5
    let rEl3P := tickAndService
      (writeSysReg el3Base .pmicfiltrEl0 ((1 : UInt64) <<< 31)) 5
    let rEl3Match := tickAndService
      (writeSysReg el3Base .pmicfiltrEl0 (((1 : UInt64) <<< 31) |||
        ((1 : UInt64) <<< 26))) 5
    let off := writeSysReg base0 .pmcrEl0 0
    let rOff := tickAndService off 5
    let dis := writeSysReg base0 .pmcntenclrEl0 pmuInstrCounterBit
    let rDis := tickAndService dis 5
    let w0 := writeSysReg m0 .pmicntrEl0 0x1122334455667788
    readSysReg w0 .pmicntrEl0 = 0x1122334455667788 ∧
    readSysReg rDefault .pmicntrEl0 = 5 ∧
    readSysReg rU .pmicntrEl0 = 0 ∧
    readSysReg rEl1 .pmicntrEl0 = 5 ∧
    readSysReg rP .pmicntrEl0 = 0 ∧
    readSysReg rNs1 .pmicntrEl0 = 5 ∧
    readSysReg rNs1P .pmicntrEl0 = 0 ∧
    readSysReg rNs1Mismatch .pmicntrEl0 = 5 ∧
    readSysReg rNs0U .pmicntrEl0 = 0 ∧
    readSysReg rNs0Match .pmicntrEl0 = 5 ∧
    readSysReg rNs2Off .pmicntrEl0 = 0 ∧
    readSysReg rNs2On .pmicntrEl0 = 5 ∧
    readSysReg rEl3 .pmicntrEl0 = 5 ∧
    readSysReg rEl3P .pmicntrEl0 = 0 ∧
    readSysReg rEl3Match .pmicntrEl0 = 5 ∧
    readSysReg rOff .pmicntrEl0 = 0 ∧
    readSysReg rDis .pmicntrEl0 = 0 := by
  native_decide

theorem pmu_instruction_counter_overflow_and_irq :
    let base := pmuInstrState .el1 .secure
    let ov0 := writeSysReg (writeSysReg base .pmicntrEl0
      0xFFFFFFFFFFFFFFFF) .pmovssetEl0 0
    let ov := tickAndService ov0 1
    let irq0 := writeSysReg ov0 .pmintensetEl1 pmuInstrCounterBit
    let irq := tickAndService irq0 1
    let cleared := writeSysReg ov .pmovsclrEl0 pmuInstrCounterBit
    let kept := tickAndService base 5
    let keptReset := writeSysReg kept .pmcrEl0 3
    let ovReset := writeSysReg ov .pmcrEl0 3
    let maskSet := writeSysReg pmuMachine .pmcntensetEl0
      0xFFFFFFFFFFFFFFFF
    let maskClr := writeSysReg maskSet .pmcntenclrEl0 pmuInstrCounterBit
    let ovSet := writeSysReg pmuMachine .pmovssetEl0
      0xFFFFFFFFFFFFFFFF
    readSysReg ov .pmicntrEl0 = 0 ∧
    readSysReg ov .pmovssetEl0 = 0x100000000 ∧
    readSysReg irq .pmicntrEl0 = 0 ∧
    readSysReg irq .pmovssetEl0 = 0x100000000 ∧
    irq.gic.pendingIrq? = some 23 ∧
    readSysReg cleared .pmovssetEl0 = 0 ∧
    readSysReg kept .pmicntrEl0 = 5 ∧
    readSysReg keptReset .pmicntrEl0 = 5 ∧
    readSysReg ovReset .pmovssetEl0 = 0x100000000 ∧
    readSysReg maskSet .pmcntensetEl0 = 0x1FFFFFFFF ∧
    readSysReg maskClr .pmcntensetEl0 = 0xFFFFFFFF ∧
    readSysReg ovSet .pmovssetEl0 = 0x1FFFFFFFF := by
  native_decide

def pmuCtlState (el : ExceptionLevel) (security : SecurityState := .secure)
    (mdcr2 : UInt64 := 31) (mdcr3 : UInt64 := 0) (dp : Bool := false) :
    MachineState :=
  let m : MachineState :=
    { cpu := { pc := 0x2000 }
      sys := { currentEl := el
               pstate := { el := el, i := true }
               security := security
               mdcrEl2 := mdcr2
               mdcrEl3 := mdcr3 ||| mdcrEl3EnPm2Bit ||| mdcrEl3SpmeBit
               pmcrEl0 := 1 ||| (if dp then pmuPmcrDisableCycleBit else 0)
               pmcntensetEl0 := pmuCycleCounterBit ||| 1 ||| 2 |||
                 pmuInstrCounterBit } }
  let m := writeSysReg m (.pmevtyper 0)
    (pmuCpuCyclesEvent ||| ((1 : UInt64) <<< 24))
  let m := writeSysReg m (.pmevtyper 1)
    (pmuCpuCyclesEvent ||| ((1 : UInt64) <<< 24))
  writeSysReg m .pmccfiltrEl0 ((1 : UInt64) <<< 24)

theorem pmu_cycle_and_event_prohibition_controls :
    let rEl1 := tickAndService (pmuCtlState .el1 .secure 31 0 false) 5
    let rDp := tickAndService (pmuCtlState .el1 .secure 31 0 true) 5
    let rHccd := tickAndService
      (pmuCtlState .el2 .secure (31 ||| mdcrEl2HccdBit) 0 false) 5
    let rHpmd := tickAndService
      (pmuCtlState .el2 .secure (31 ||| mdcrEl2HpmdBit) 0 false) 5
    let rHpmdDp := tickAndService
      (pmuCtlState .el2 .secure (31 ||| mdcrEl2HpmdBit) 0 true) 5
    let rHpmdRange := tickAndService
      (pmuCtlState .el2 .secure
        (1 ||| mdcrEl2HpmdBit ||| mdcrEl2HpmeBit) 0 false) 5
    let rSccdSecure := tickAndService
      (pmuCtlState .el1 .secure 31 mdcrEl3SccdBit false) 5
    let rSccdNs := tickAndService
      (pmuCtlState .el1 .nonSecure 31 mdcrEl3SccdBit false) 5
    let rSccdEl3 := tickAndService
      (pmuCtlState .el3 .secure 31 mdcrEl3SccdBit false) 5
    let dpCr := writeSysReg ({} : MachineState) .pmcrEl0 0x20
    pmuPmcrDisableCycleBit = 0x20 ∧
    mdcrEl2HpmdBit = 0x20000 ∧
    mdcrEl2HccdBit = 0x800000 ∧
    mdcrEl3SccdBit = 0x800000 ∧
    readSysReg dpCr .pmcrEl0 = 0xF820 ∧
    readSysReg rEl1 .pmccntrEl0 = 5 ∧
    readSysReg rEl1 (.pmevcntr 0) = 5 ∧
    readSysReg rEl1 (.pmevcntr 1) = 5 ∧
    readSysReg rEl1 .pmicntrEl0 = 5 ∧
    readSysReg rDp .pmccntrEl0 = 5 ∧
    readSysReg rHccd .pmccntrEl0 = 0 ∧
    readSysReg rHccd (.pmevcntr 0) = 5 ∧
    readSysReg rHccd (.pmevcntr 1) = 5 ∧
    readSysReg rHccd .pmicntrEl0 = 0 ∧
    readSysReg rHpmd .pmccntrEl0 = 5 ∧
    readSysReg rHpmd (.pmevcntr 0) = 0 ∧
    readSysReg rHpmd (.pmevcntr 1) = 0 ∧
    readSysReg rHpmd .pmicntrEl0 = 0 ∧
    readSysReg rHpmdDp .pmccntrEl0 = 0 ∧
    readSysReg rHpmdDp (.pmevcntr 0) = 0 ∧
    readSysReg rHpmdDp .pmicntrEl0 = 0 ∧
    readSysReg rHpmdRange .pmccntrEl0 = 5 ∧
    readSysReg rHpmdRange (.pmevcntr 0) = 0 ∧
    readSysReg rHpmdRange (.pmevcntr 1) = 5 ∧
    readSysReg rHpmdRange .pmicntrEl0 = 0 ∧
    readSysReg rSccdSecure .pmccntrEl0 = 0 ∧
    readSysReg rSccdSecure (.pmevcntr 0) = 5 ∧
    readSysReg rSccdSecure .pmicntrEl0 = 5 ∧
    readSysReg rSccdNs .pmccntrEl0 = 5 ∧
    readSysReg rSccdEl3 .pmccntrEl0 = 0 ∧
    readSysReg rSccdEl3 (.pmevcntr 0) = 5 ∧
    readSysReg rSccdEl3 .pmicntrEl0 = 5 := by
  native_decide


theorem pmu_freeze_on_overflow_and_spe :
    let base := pmuCtlState .el1 .secure 31 0 false
    let fzoBase := writeSysReg base .pmcrEl0
      (pmuPmcrEnableBit ||| pmuPmcrFzoBit)
    let rFzoFirst := tickAndService
      (writeSysReg fzoBase .pmovssetEl0 1) 5
    let rFzoFirstDp := tickAndService
      (writeSysReg (writeSysReg base .pmcrEl0
        (pmuPmcrEnableBit ||| pmuPmcrFzoBit ||| pmuPmcrDisableCycleBit))
        .pmovssetEl0 1) 5
    let rFzoNoFlag := tickAndService fzoBase 5
    let rFzoInstrFlag := tickAndService
      (writeSysReg fzoBase .pmovssetEl0 pmuInstrCounterBit) 5
    let rangeBase := pmuCtlState .el1 .secure
      (1 ||| mdcrEl2HpmeBit) 0 false
    let rFzoSecondOnly := tickAndService
      (writeSysReg (writeSysReg rangeBase .pmcrEl0
        (pmuPmcrEnableBit ||| pmuPmcrFzoBit)) .pmovssetEl0 2) 5
    let hpmfzoBase := pmuCtlState .el1 .secure
      (1 ||| mdcrEl2HpmfzoBit ||| mdcrEl2HpmeBit) 0 false
    let rHpmfzoSecond := tickAndService
      (writeSysReg hpmfzoBase .pmovssetEl0 2) 5
    let rHpmfzoFirstOnly := tickAndService
      (writeSysReg hpmfzoBase .pmovssetEl0 1) 5
    let stopped := writeSysReg
      (writeSysReg base .pmblimitrEl1
        (pmblimitrEBit ||| pmblimitrPmfzBit ||| 0x1000))
      .pmbsrEl1 pmbsrSBit
    let fzsBase := writeSysReg stopped .pmcrEl0
      (pmuPmcrEnableBit ||| pmuPmcrFzsBit)
    let rFzs := tickAndService fzsBase 5
    let rFzsDp := tickAndService
      (writeSysReg fzsBase .pmcrEl0
        (pmuPmcrEnableBit ||| pmuPmcrFzsBit ||| pmuPmcrDisableCycleBit)) 5
    let noPmfz := writeSysReg
      (writeSysReg base .pmblimitrEl1 (pmblimitrEBit ||| 0x1000))
      .pmbsrEl1 pmbsrSBit
    let rFzsNoPmfz := tickAndService
      (writeSysReg noPmfz .pmcrEl0
        (pmuPmcrEnableBit ||| pmuPmcrFzsBit)) 5
    let rFzsNotStopped := tickAndService
      (writeSysReg base .pmcrEl0
        (pmuPmcrEnableBit ||| pmuPmcrFzsBit)) 5
    let hpmfzsBase := pmuCtlState .el1 .secure
      (1 ||| mdcrEl2HpmfzsBit ||| mdcrEl2HpmeBit) 0 false
    let hpmfzsBase := writeSysReg
      (writeSysReg hpmfzsBase .pmblimitrEl1
        (pmblimitrEBit ||| pmblimitrPmfzBit ||| 0x1000))
      .pmbsrEl1 pmbsrSBit
    let rHpmfzs := tickAndService hpmfzsBase 5
    let crBits := writeSysReg ({} : MachineState) .pmcrEl0
      (pmuPmcrFzoBit ||| pmuPmcrFzsBit)
    pmuPmcrFzoBit = 0x200 ∧
    pmuPmcrFzsBit = 0x100000000 ∧
    mdcrEl2HpmfzoBit = 0x20000000 ∧
    mdcrEl2HpmfzsBit = 0x1000000000 ∧
    pmblimitrPmfzBit = 0x20 ∧
    readSysReg crBits .pmcrEl0 = 0x10000FA00 ∧
    readSysReg rFzoFirst .pmccntrEl0 = 5 ∧
    readSysReg rFzoFirst (.pmevcntr 0) = 0 ∧
    readSysReg rFzoFirst (.pmevcntr 1) = 0 ∧
    readSysReg rFzoFirst .pmicntrEl0 = 0 ∧
    readSysReg rFzoFirstDp .pmccntrEl0 = 0 ∧
    readSysReg rFzoFirstDp (.pmevcntr 0) = 0 ∧
    readSysReg rFzoNoFlag .pmccntrEl0 = 5 ∧
    readSysReg rFzoNoFlag (.pmevcntr 0) = 5 ∧
    readSysReg rFzoNoFlag (.pmevcntr 1) = 5 ∧
    readSysReg rFzoNoFlag .pmicntrEl0 = 5 ∧
    readSysReg rFzoInstrFlag (.pmevcntr 0) = 0 ∧
    readSysReg rFzoInstrFlag .pmicntrEl0 = 0 ∧
    readSysReg rFzoSecondOnly (.pmevcntr 0) = 5 ∧
    readSysReg rFzoSecondOnly (.pmevcntr 1) = 5 ∧
    readSysReg rFzoSecondOnly .pmicntrEl0 = 5 ∧
    readSysReg rHpmfzoSecond (.pmevcntr 0) = 5 ∧
    readSysReg rHpmfzoSecond (.pmevcntr 1) = 0 ∧
    readSysReg rHpmfzoSecond .pmicntrEl0 = 5 ∧
    readSysReg rHpmfzoFirstOnly (.pmevcntr 0) = 5 ∧
    readSysReg rHpmfzoFirstOnly (.pmevcntr 1) = 5 ∧
    readSysReg rFzs .pmccntrEl0 = 5 ∧
    readSysReg rFzs (.pmevcntr 0) = 0 ∧
    readSysReg rFzs (.pmevcntr 1) = 0 ∧
    readSysReg rFzs .pmicntrEl0 = 0 ∧
    readSysReg rFzsDp .pmccntrEl0 = 0 ∧
    readSysReg rFzsNoPmfz .pmccntrEl0 = 5 ∧
    readSysReg rFzsNoPmfz (.pmevcntr 0) = 5 ∧
    readSysReg rFzsNoPmfz .pmicntrEl0 = 5 ∧
    readSysReg rFzsNotStopped (.pmevcntr 0) = 5 ∧
    readSysReg rFzsNotStopped .pmicntrEl0 = 5 ∧
    readSysReg rHpmfzs (.pmevcntr 0) = 5 ∧
    readSysReg rHpmfzs (.pmevcntr 1) = 0 ∧
    readSysReg rHpmfzs .pmicntrEl0 = 5 := by
  native_decide


theorem pmu_event_and_cycle_el_filtering :
    let base := pmuCtlState .el1 .secure 31 0 false
    let eventP := writeSysReg base (.pmevtyper 0)
      (pmuCpuCyclesEvent ||| ((1 : UInt64) <<< 31))
    let rEventP := tickAndService eventP 5
    let cycleP := writeSysReg base .pmccfiltrEl0 ((1 : UInt64) <<< 31)
    let rCycleP := tickAndService cycleP 5
    let nsBase := pmuCtlState .el1 .nonSecure 31 0 false
    let nsEventFilt := writeSysReg nsBase (.pmevtyper 0)
      (pmuCpuCyclesEvent ||| ((1 : UInt64) <<< 31))
    let rNsEventFilt := tickAndService nsEventFilt 5
    let nsEventAllow := writeSysReg nsBase (.pmevtyper 0)
      (pmuCpuCyclesEvent ||| ((1 : UInt64) <<< 31) |||
        ((1 : UInt64) <<< 29))
    let rNsEventAllow := tickAndService nsEventAllow 5
    let nsCycleFilt := writeSysReg nsBase .pmccfiltrEl0
      ((1 : UInt64) <<< 31)
    let rNsCycleFilt := tickAndService nsCycleFilt 5
    let el0Base := pmuCtlState .el0 .secure 31 0 false
    let el0Filt := writeSysReg el0Base (.pmevtyper 0)
      (pmuCpuCyclesEvent ||| ((1 : UInt64) <<< 30))
    let rEl0Filt := tickAndService el0Filt 5
    let el0NsBase := pmuCtlState .el0 .nonSecure 31 0 false
    let el0NsFilt := writeSysReg el0NsBase (.pmevtyper 0)
      (pmuCpuCyclesEvent ||| ((1 : UInt64) <<< 30))
    let rEl0NsFilt := tickAndService el0NsFilt 5
    let el0NsAllow := writeSysReg el0NsBase (.pmevtyper 0)
      (pmuCpuCyclesEvent ||| ((1 : UInt64) <<< 30) |||
        ((1 : UInt64) <<< 28))
    let rEl0NsAllow := tickAndService el0NsAllow 5
    let el2Base := pmuCtlState .el2 .nonSecure 31 0 false
    let el2Off := writeSysReg el2Base (.pmevtyper 0) pmuCpuCyclesEvent
    let rEl2Off := tickAndService el2Off 5
    let el2On := writeSysReg el2Base (.pmevtyper 0)
      (pmuCpuCyclesEvent ||| ((1 : UInt64) <<< 27))
    let rEl2On := tickAndService el2On 5
    let swBase := writeSysReg
      (writeSysReg base (.pmevtyper 2)
        ((0 : UInt64) ||| ((1 : UInt64) <<< 31))) .pmcntensetEl0 4
    let rSwFilt := writeSysReg swBase .pmswincEl0 4
    let swAllow := writeSysReg base (.pmevtyper 2) 0
    let swAllow := writeSysReg swAllow .pmcntensetEl0 4
    let rSwAllow := writeSysReg swAllow .pmswincEl0 4
    readSysReg rEventP (.pmevcntr 0) = 0 ∧
    readSysReg rEventP (.pmevcntr 1) = 5 ∧
    readSysReg rEventP .pmccntrEl0 = 5 ∧
    readSysReg rEventP .pmicntrEl0 = 5 ∧
    readSysReg rCycleP .pmccntrEl0 = 0 ∧
    readSysReg rCycleP (.pmevcntr 0) = 5 ∧
    readSysReg rCycleP (.pmevcntr 1) = 5 ∧
    readSysReg rCycleP .pmicntrEl0 = 5 ∧
    readSysReg rNsEventFilt (.pmevcntr 0) = 0 ∧
    readSysReg rNsEventFilt (.pmevcntr 1) = 5 ∧
    readSysReg rNsEventAllow (.pmevcntr 0) = 5 ∧
    readSysReg rNsEventAllow (.pmevcntr 1) = 5 ∧
    readSysReg rNsCycleFilt .pmccntrEl0 = 0 ∧
    readSysReg rNsCycleFilt (.pmevcntr 0) = 5 ∧
    readSysReg rEl0Filt (.pmevcntr 0) = 0 ∧
    readSysReg rEl0Filt (.pmevcntr 1) = 5 ∧
    readSysReg rEl0NsFilt (.pmevcntr 0) = 0 ∧
    readSysReg rEl0NsFilt (.pmevcntr 1) = 5 ∧
    readSysReg rEl0NsAllow (.pmevcntr 0) = 5 ∧
    readSysReg rEl0NsAllow (.pmevcntr 1) = 5 ∧
    readSysReg rEl2Off (.pmevcntr 0) = 0 ∧
    readSysReg rEl2On (.pmevcntr 0) = 5 ∧
    readSysReg rEl2Off (.pmevcntr 1) = 0 ∧
    readSysReg rSwFilt (.pmevcntr 2) = 0 ∧
    readSysReg rSwAllow (.pmevcntr 2) = 1 := by
  native_decide


theorem pmu_second_range_hpme_and_hlp :
    let rangeBase := pmuCtlState .el1 .secure 1 0 false
    let rHpmeOff := tickAndService rangeBase 5
    let withHpme := writeSysReg rangeBase .mdcrEl2
      (1 ||| mdcrEl2HpmeBit)
    let rHpmeOn := tickAndService withHpme 5
    let hlpBase := writeSysReg withHpme .mdcrEl2
      (1 ||| mdcrEl2HpmeBit ||| mdcrEl2HlpBit)
    let ovBase := writeSysReg
      (writeSysReg hlpBase (.pmevcntr 1) 0xFFFFFFFF) (.pmevcntr 0) 0xFFFFFFFF
    let rHlp := tickAndService ovBase 1
    let ovNoHlp := writeSysReg
      (writeSysReg withHpme (.pmevcntr 1) 0xFFFFFFFF) (.pmevcntr 0) 0xFFFFFFFF
    let rNoHlp := tickAndService ovNoHlp 1
    let lpBase := writeSysReg withHpme .pmcrEl0
      (pmuPmcrEnableBit ||| pmuPmcrLongEventBit)
    let lpBase := writeSysReg lpBase (.pmevcntr 0) 0xFFFFFFFF
    let rLp := tickAndService lpBase 1
    let writeHlp := writeSysReg hlpBase (.pmevcntr 1) 0x1122334455667788
    let writeNoHlp := writeSysReg withHpme (.pmevcntr 1) 0x1122334455667788
    let ebepBase := writeSysReg withHpme .mdcrEl3
      (((3 : UInt64) <<< 40) ||| mdcrEl3SpmeBit ||| mdcrEl3EnPm2Bit)
    let ebepBase := writeSysReg ebepBase (.pmevcntr 1) 0xFFFFFFFF
    let rEbepHlp := tickAndService ebepBase 1
    mdcrEl2HpmeBit = 0x80 ∧
    mdcrEl2HlpBit = 0x4000000 ∧
    readSysReg rHpmeOff (.pmevcntr 0) = 5 ∧
    readSysReg rHpmeOff (.pmevcntr 1) = 0 ∧
    readSysReg rHpmeOn (.pmevcntr 0) = 5 ∧
    readSysReg rHpmeOn (.pmevcntr 1) = 5 ∧
    readSysReg rHlp (.pmevcntr 0) = 0 ∧
    readSysReg rHlp (.pmevcntr 1) = 0x100000000 ∧
    readSysReg rHlp .pmovssetEl0 = 1 ∧
    readSysReg rNoHlp (.pmevcntr 0) = 0 ∧
    readSysReg rNoHlp (.pmevcntr 1) = 0 ∧
    readSysReg rNoHlp .pmovssetEl0 = 3 ∧
    readSysReg rLp (.pmevcntr 0) = 0x100000000 ∧
    (readSysReg rLp .pmovssetEl0 &&& 1) = 0 ∧
    readSysReg writeHlp (.pmevcntr 1) = 0x1122334455667788 ∧
    readSysReg writeNoHlp (.pmevcntr 1) = 0x55667788 ∧
    readSysReg rEbepHlp (.pmevcntr 1) = 0x100000000 ∧
    (readSysReg rEbepHlp .pmovssetEl0 &&& 2) = 0 := by
  native_decide

def pmuBrbState (mdcr2 mdcr3 brbcr1 brbcr2 pmovs : UInt64) : MachineState :=
  { cpu := { pc := 0x2000 }
    sys := { currentEl := .el1
             pstate := { el := .el1, i := true }
             mdcrEl2 := mdcr2
             mdcrEl3 := mdcr3
             pmcrEl0 := 1
             pmcntensetEl0 := pmuCycleCounterBit ||| 1 ||| 2 |||
               pmuInstrCounterBit
             pmovssetEl0 := pmovs
             fgt2 := { brbcrEl1 := brbcr1, brbcrEl2 := brbcr2 } } }

theorem pmu_overflow_brbe_freeze :
    let sbrbe3 : UInt64 := (3 : UInt64) <<< 32
    let fzp1 : UInt64 := 0x2 ||| brbcrFzpBit
    let base := pmuBrbState 31 sbrbe3 fzp1 0 1
    let base := { base with timer := { base.timer with cntpct := 0x1234 } }
    let frozen := tickAndService base 0
    let noFzp := tickAndService
      (pmuBrbState 31 sbrbe3 0x2 0 1) 0
    let notAllowed := tickAndService
      (pmuBrbState 31 0 fzp1 0 1) 0
    let instrOv := tickAndService
      (pmuBrbState 31 sbrbe3 fzp1 0 pmuInstrCounterBit) 0
    let secondBase := pmuBrbState
      (1 ||| mdcrEl2HpmeBit) sbrbe3 0x2 brbcrFzpBit 2
    let secondFrozen := tickAndService secondBase 0
    let secondNoFzp2 := tickAndService
      (pmuBrbState (1 ||| mdcrEl2HpmeBit) sbrbe3 0x2 0 2) 0
    let secondFzp1Only := tickAndService
      (pmuBrbState (1 ||| mdcrEl2HpmeBit) sbrbe3 fzp1 0 2) 0
    brbcrFzpBit = 0x100 ∧
    (readSysReg base .brbfcrEl1 &&& 0x80) = 0 ∧
    (readSysReg frozen .brbfcrEl1 &&& 0x80) = 0x80 ∧
    readSysReg frozen .brbtsEl1 = 0x1234 ∧
    (readSysReg noFzp .brbfcrEl1 &&& 0x80) = 0 ∧
    readSysReg noFzp .brbtsEl1 = 0 ∧
    (readSysReg notAllowed .brbfcrEl1 &&& 0x80) = 0 ∧
    (readSysReg instrOv .brbfcrEl1 &&& 0x80) = 0x80 ∧
    (readSysReg secondFrozen .brbfcrEl1 &&& 0x80) = 0x80 ∧
    (readSysReg secondNoFzp2 .brbfcrEl1 &&& 0x80) = 0 ∧
    (readSysReg secondFzp1Only .brbfcrEl1 &&& 0x80) = 0 := by
  native_decide

def pmuTrapState (el : ExceptionLevel) (mdcr2 mdcr3 pmuserenr : UInt64)
    (instr : Instr) : MachineState :=
  { cpu := { pc := 0x2000, mem := pmuSnapProgram instr }
    sys := { currentEl := el
             pstate := { el := el, i := true }
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000
             mdcrEl2 := mdcr2
             mdcrEl3 := mdcr3
             pmuserenrEl0 := pmuserenr } }

theorem pmu_mdcr_tpm_and_tpmcr_traps :
    let tpm2 := 31 ||| mdcrEl2TpmBit
    let tpmcr := 31 ||| mdcrEl2TpmcrBit
    let rMsrPmcr := pmuSnapStep
      (pmuTrapState .el1 tpm2 0 0 (.msr .pmcrEl0 (x 1)))
    let rTpmcrPmcr := pmuSnapStep
      (pmuTrapState .el1 tpmcr 0 0 (.mrs (x 1) .pmcrEl0))
    let rTpmcrPmswinc := pmuSnapStep
      (pmuTrapState .el1 tpmcr 0 0 (.msr .pmswincEl0 (x 1)))
    let rPmceidRead := pmuSnapStep
      (pmuTrapState .el1 tpm2 0 0 (.mrs (x 1) .pmceid0El0))
    let rPmceidWrite := pmuSnapStep
      (pmuTrapState .el1 tpm2 0 0 (.msr .pmceid0El0 (x 1)))
    let rPmicntrRead := pmuSnapStep
      (pmuTrapState .el1 tpm2 0 0 (.mrs (x 1) .pmicntrEl0))
    let rPmicntrWrite := pmuSnapStep
      (pmuTrapState .el1 tpm2 0 0 (.msr .pmicntrEl0 (x 1)))
    let rEl2Tpm2 := pmuSnapStep
      (pmuTrapState .el2 tpm2 0 0 (.mrs (x 1) .pmcrEl0))
    let rEl1Tpm3 := pmuSnapStep
      (pmuTrapState .el1 31 mdcrEl3TpmBit 0 (.mrs (x 1) .pmcrEl0))
    let rEl2Tpm3 := pmuSnapStep
      (pmuTrapState .el2 31 mdcrEl3TpmBit 0 (.mrs (x 1) .pmcrEl0))
    let rEl3Tpm3 := pmuSnapStep
      (pmuTrapState .el3 31 mdcrEl3TpmBit 0 (.mrs (x 1) .pmcrEl0))
    let rBoth := pmuSnapStep
      (pmuTrapState .el1 tpm2 mdcrEl3TpmBit 0 (.mrs (x 1) .pmcrEl0))
    let rEl0Off := pmuSnapStep
      (pmuTrapState .el0 tpm2 0 0 (.mrs (x 1) .pmcrEl0))
    let rEl0On := pmuSnapStep
      (pmuTrapState .el0 tpm2 0 1 (.mrs (x 1) .pmcrEl0))
    let rPmecr := pmuSnapStep
      (pmuTrapState .el1 tpm2 0 0 (.mrs (x 1) .pmecrEl1))
    mdcrEl2TpmcrBit = 0x20 ∧
    mdcrEl2TpmBit = 0x40 ∧
    mdcrEl3TpmBit = 0x40 ∧
    rMsrPmcr.sys.currentEl = .el2 ∧
    rMsrPmcr.sys.esrEl2 = esrForSysRegTrap .pmcrEl0 true (x 1) ∧
    rTpmcrPmcr.sys.currentEl = .el2 ∧
    rTpmcrPmcr.sys.esrEl2 = esrForSysRegTrap .pmcrEl0 false (x 1) ∧
    rTpmcrPmswinc.sys.currentEl = .el1 ∧
    rTpmcrPmswinc.cpu.pc = 0x2004 ∧
    rPmceidRead.sys.currentEl = .el2 ∧
    rPmceidRead.sys.esrEl2 = esrForSysRegTrap .pmceid0El0 false (x 1) ∧
    rPmceidWrite.sys.currentEl = .el1 ∧
    rPmceidWrite.cpu.pc = 0x2004 ∧
    rPmicntrRead.sys.currentEl = .el2 ∧
    rPmicntrRead.sys.esrEl2 = esrForSysRegTrap .pmicntrEl0 false (x 1) ∧
    rPmicntrWrite.sys.currentEl = .el3 ∧
    rPmicntrWrite.sys.esrEl3 = esrForSysRegTrap .pmicntrEl0 true (x 1) ∧
    rEl2Tpm2.sys.currentEl = .el2 ∧
    rEl2Tpm2.cpu.pc = 0x2004 ∧
    rEl1Tpm3.sys.currentEl = .el3 ∧
    rEl1Tpm3.sys.esrEl3 = esrForSysRegTrap .pmcrEl0 false (x 1) ∧
    rEl2Tpm3.sys.currentEl = .el3 ∧
    rEl2Tpm3.sys.esrEl3 = esrForSysRegTrap .pmcrEl0 false (x 1) ∧
    rEl3Tpm3.sys.currentEl = .el3 ∧
    rEl3Tpm3.cpu.pc = 0x2004 ∧
    rBoth.sys.currentEl = .el2 ∧
    rBoth.sys.esrEl2 = esrForSysRegTrap .pmcrEl0 false (x 1) ∧
    rEl0Off.sys.currentEl = .el1 ∧
    rEl0Off.cpu.pc = 0x400400 ∧
    rEl0Off.sys.esrEl1 = esrForSysRegTrap .pmcrEl0 false (x 1) ∧
    rEl0On.sys.currentEl = .el2 ∧
    rEl0On.sys.esrEl2 = esrForSysRegTrap .pmcrEl0 false (x 1) ∧
    rEl0On.cpu.pc = 0x800400 ∧
    rPmecr.sys.currentEl = .el2 ∧
    rPmecr.sys.esrEl2 = esrForSysRegTrap .pmecrEl1 false (x 1) := by
  native_decide

theorem pmu_event_counter_chain :
    let base := pmuCtlState .el1 .secure 31 0 false
    let chain0 :=
      let m := writeSysReg base (.pmevtyper 0) pmuCpuCyclesEvent
      let m := writeSysReg m (.pmevtyper 1) pmuChainEvent
      writeSysReg m (.pmevcntr 0) 0xFFFFFFFF
    let rChain := tickAndService chain0 1
    let noType :=
      let m := writeSysReg chain0 (.pmevtyper 1) 0
      m
    let rNoType := tickAndService noType 1
    let disabled := writeSysReg chain0 .pmcntenclrEl0 2
    let rDisabled := tickAndService disabled 1
    let lp :=
      let m := writeSysReg chain0 .pmcrEl0
        (pmuPmcrEnableBit ||| pmuPmcrLongEventBit)
      m
    let rLp := tickAndService lp 1
    let odd :=
      let m := writeSysReg base (.pmevtyper 1) pmuCpuCyclesEvent
      let m := writeSysReg m (.pmevtyper 2) pmuChainEvent
      let m := writeSysReg m .pmcntensetEl0 4
      let m := writeSysReg m (.pmevcntr 1) 0xFFFFFFFF
      let m := writeSysReg m (.pmevcntr 2) 0
      m
    let rOdd := tickAndService odd 1
    let rangeBase := pmuCtlState .el1 .secure
      (1 ||| mdcrEl2HpmeBit) 0 false
    let rangeChain :=
      let m := writeSysReg rangeBase (.pmevtyper 0) pmuCpuCyclesEvent
      let m := writeSysReg m (.pmevtyper 1) pmuChainEvent
      let m := writeSysReg m (.pmevcntr 0) 0xFFFFFFFF
      let m := writeSysReg m (.pmevcntr 1) 0
      m
    let rRange := tickAndService rangeChain 1
    let filtered := writeSysReg chain0 (.pmevtyper 1)
      (pmuChainEvent ||| ((1 : UInt64) <<< 31))
    let rFiltered := tickAndService filtered 1
    pmuChainEvent = 0x1E ∧
    readSysReg rChain (.pmevcntr 0) = 0 ∧
    readSysReg rChain (.pmevcntr 1) = 1 ∧
    readSysReg rChain .pmovssetEl0 = 1 ∧
    readSysReg rNoType (.pmevcntr 0) = 0 ∧
    readSysReg rNoType (.pmevcntr 1) = 0 ∧
    readSysReg rNoType .pmovssetEl0 = 1 ∧
    readSysReg rDisabled (.pmevcntr 0) = 0 ∧
    readSysReg rDisabled (.pmevcntr 1) = 0 ∧
    readSysReg rLp (.pmevcntr 0) = 0x100000000 ∧
    readSysReg rLp (.pmevcntr 1) = 0 ∧
    readSysReg rLp .pmovssetEl0 = 0 ∧
    readSysReg rOdd (.pmevcntr 1) = 0 ∧
    readSysReg rOdd (.pmevcntr 2) = 0 ∧
    readSysReg rOdd .pmovssetEl0 = 2 ∧
    readSysReg rRange (.pmevcntr 0) = 0 ∧
    readSysReg rRange (.pmevcntr 1) = 0 ∧
    readSysReg rRange .pmovssetEl0 = 1 ∧
    readSysReg rFiltered (.pmevcntr 0) = 0 ∧
    readSysReg rFiltered (.pmevcntr 1) = 0 ∧
    readSysReg rFiltered .pmovssetEl0 = 1 := by
  native_decide

theorem pmu_mdcr_el3_enpm2_traps :
    let enPm2 := mdcrEl3EnPm2Bit
    let tpm2 := 31 ||| mdcrEl2TpmBit
    let rEl2PmecrOff := pmuSnapStep
      (pmuTrapState .el2 31 0 0 (.mrs (x 1) .pmecrEl1))
    let rEl2PmicntrOff := pmuSnapStep
      (pmuTrapState .el2 31 0 0 (.mrs (x 1) .pmicntrEl0))
    let rEl2PmuacrWriteOff := pmuSnapStep
      (pmuTrapState .el2 31 0 0 (.msr .pmuacrEl1 (x 1)))
    let rEl1PmecrOff := pmuSnapStep
      (pmuTrapState .el1 31 0 0 (.mrs (x 1) .pmecrEl1))
    let rEl1PmecrOn := pmuSnapStep
      (pmuTrapState .el1 31 enPm2 0 (.mrs (x 1) .pmecrEl1))
    let rEl2PmecrOn := pmuSnapStep
      (pmuTrapState .el2 31 enPm2 0 (.mrs (x 1) .pmecrEl1))
    let rEl3PmecrOff := pmuSnapStep
      (pmuTrapState .el3 31 0 0 (.mrs (x 1) .pmecrEl1))
    let rEl1PmecrTpm2 := pmuSnapStep
      (pmuTrapState .el1 tpm2 0 0 (.mrs (x 1) .pmecrEl1))
    let rEl1PmicfiltrOff := pmuSnapStep
      (pmuTrapState .el1 31 0 0 (.mrs (x 1) .pmicfiltrEl0))
    let rEl1PmicntrOn := pmuSnapStep
      (pmuTrapState .el1 31 enPm2 0 (.mrs (x 1) .pmicntrEl0))
    let rEl0PmicntrOffNoUser := pmuSnapStep
      (pmuTrapState .el0 31 0 0 (.mrs (x 1) .pmicntrEl0))
    let rEl0PmicntrOffUser := pmuSnapStep
      (pmuTrapState .el0 31 0 1 (.mrs (x 1) .pmicntrEl0))
    let rEl0PmicntrOnUser := pmuSnapStep
      (pmuTrapState .el0 31 enPm2 1 (.mrs (x 1) .pmicntrEl0))
    mdcrEl3EnPm2Bit = 0x80 ∧
    rEl2PmecrOff.sys.currentEl = .el3 ∧
    rEl2PmecrOff.sys.esrEl3 = esrForSysRegTrap .pmecrEl1 false (x 1) ∧
    rEl2PmicntrOff.sys.currentEl = .el3 ∧
    rEl2PmicntrOff.sys.esrEl3 = esrForSysRegTrap .pmicntrEl0 false (x 1) ∧
    rEl2PmuacrWriteOff.sys.currentEl = .el3 ∧
    rEl2PmuacrWriteOff.sys.esrEl3 = esrForSysRegTrap .pmuacrEl1 true (x 1) ∧
    rEl1PmecrOff.sys.currentEl = .el3 ∧
    rEl1PmecrOff.sys.esrEl3 = esrForSysRegTrap .pmecrEl1 false (x 1) ∧
    rEl1PmecrOn.sys.currentEl = .el1 ∧
    rEl1PmecrOn.cpu.pc = 0x2004 ∧
    rEl2PmecrOn.sys.currentEl = .el2 ∧
    rEl2PmecrOn.cpu.pc = 0x2004 ∧
    rEl3PmecrOff.sys.currentEl = .el3 ∧
    rEl3PmecrOff.cpu.pc = 0x2004 ∧
    rEl1PmecrTpm2.sys.currentEl = .el2 ∧
    rEl1PmecrTpm2.sys.esrEl2 = esrForSysRegTrap .pmecrEl1 false (x 1) ∧
    rEl1PmicfiltrOff.sys.currentEl = .el3 ∧
    rEl1PmicfiltrOff.sys.esrEl3 = esrForSysRegTrap .pmicfiltrEl0 false (x 1) ∧
    rEl1PmicntrOn.sys.currentEl = .el1 ∧
    rEl1PmicntrOn.cpu.pc = 0x2004 ∧
    rEl0PmicntrOffNoUser.sys.currentEl = .el1 ∧
    rEl0PmicntrOffNoUser.cpu.pc = 0x400400 ∧
    rEl0PmicntrOffNoUser.sys.esrEl1 =
      esrForSysRegTrap .pmicntrEl0 false (x 1) ∧
    rEl0PmicntrOffUser.sys.currentEl = .el1 ∧
    rEl0PmicntrOffUser.cpu.pc = 0x400400 ∧
    rEl0PmicntrOffUser.sys.esrEl1 =
      esrForSysRegTrap .pmicntrEl0 false (x 1) ∧
    rEl0PmicntrOnUser.sys.currentEl = .el1 ∧
    rEl0PmicntrOnUser.cpu.pc = 0x400400 ∧
    rEl0PmicntrOnUser.sys.esrEl1 =
      esrForSysRegTrap .pmicntrEl0 false (x 1) := by
  native_decide

theorem pmu_mdcr_el3_enpm2_f0_access_mask :
    let el1Off := pmuTrapState .el1 31 0 0 .nop
    let el1On := pmuTrapState .el1 31 mdcrEl3EnPm2Bit 0 .nop
    let el2Off := pmuTrapState .el2 31 0 0 .nop
    let el3Off := pmuTrapState .el3 31 0 0 .nop
    let ctlSet1 := writeSysReg el1Off .pmcntensetEl0 0xFFFFFFFFFFFFFFFF
    let ctlSet1On := writeSysReg el1On .pmcntensetEl0 0xFFFFFFFFFFFFFFFF
    let ctlSet1El3 := writeSysReg el3Off .pmcntensetEl0 0xFFFFFFFFFFFFFFFF
    let ctlPreOn :=
      let seeded := writeSysReg el1On .pmcntensetEl0 pmuInstrCounterBit
      let off := writeSysReg seeded .mdcrEl3 0
      writeSysReg off .pmcntenclrEl0 0xFFFFFFFFFFFFFFFF
    let ctlPreOnAtEl3 :=
      writeSysReg (writeSysReg el3Off .pmcntensetEl0 pmuInstrCounterBit)
        .pmcntenclrEl0 pmuInstrCounterBit
    let ovSet1 := writeSysReg el1Off .pmovssetEl0 0xFFFFFFFFFFFFFFFF
    let ovSet1El3 := writeSysReg el3Off .pmovssetEl0 0xFFFFFFFFFFFFFFFF
    let ovSet1El2Off := writeSysReg el2Off .pmovssetEl0
      0xFFFFFFFFFFFFFFFF
    let ovPreOn :=
      let seeded := writeSysReg el1On .pmovssetEl0 pmuInstrCounterBit
      let off := writeSysReg seeded .mdcrEl3 0
      writeSysReg off .pmovsclrEl0 0xFFFFFFFFFFFFFFFF
    let intSet1 := writeSysReg el1Off .pmintensetEl1 0xFFFFFFFFFFFFFFFF
    let intSet1El3 := writeSysReg el3Off .pmintensetEl1 0xFFFFFFFFFFFFFFFF
    let intSet1El1On := writeSysReg el1On .pmintensetEl1
      0xFFFFFFFFFFFFFFFF
    let intPreOn := writeSysReg
      (writeSysReg el1On .pmintensetEl1 pmuInstrCounterBit)
      .pmintenclrEl1 0xFFFFFFFFFFFFFFFF
    readSysReg ctlSet1 .pmcntensetEl0 = 0xFFFFFFFF ∧
    readSysReg ctlSet1On .pmcntensetEl0 = 0x1FFFFFFFF ∧
    readSysReg ctlSet1El3 .pmcntensetEl0 = 0x1FFFFFFFF ∧
    readSysReg ctlPreOn .pmcntensetEl0 = 0 ∧
    (readSysReg (writeSysReg ctlPreOn .mdcrEl3 mdcrEl3EnPm2Bit)
      .pmcntensetEl0 = pmuInstrCounterBit) ∧
    readSysReg ctlPreOnAtEl3 .pmcntensetEl0 = 0 ∧
    readSysReg ovSet1 .pmovssetEl0 = 0xFFFFFFFF ∧
    readSysReg ovSet1El3 .pmovssetEl0 = 0x1FFFFFFFF ∧
    readSysReg ovSet1El2Off .pmovssetEl0 = 0xFFFFFFFF ∧
    readSysReg ovPreOn .pmovssetEl0 = 0 ∧
    (readSysReg (writeSysReg ovPreOn .mdcrEl3 mdcrEl3EnPm2Bit)
      .pmovssetEl0 = pmuInstrCounterBit) ∧
    readSysReg intSet1 .pmintensetEl1 = 0xFFFFFFFF ∧
    readSysReg intSet1El3 .pmintensetEl1 = 0x1FFFFFFFF ∧
    readSysReg intSet1El1On .pmintensetEl1 = 0x1FFFFFFFF ∧
    readSysReg intPreOn .pmintensetEl1 = 0 := by
  native_decide

def pmuSecState (el : ExceptionLevel) (security : SecurityState)
    (mdcr3 : UInt64) (dp : Bool := false) (hpmd : Bool := false) :
    MachineState :=
  let m : MachineState :=
    { cpu := { pc := 0x2000 }
      sys := { currentEl := el
               pstate := { el := el, i := true }
               security := security
               mdcrEl2 := 1 ||| mdcrEl2HpmeBit |||
                 (if hpmd then mdcrEl2HpmdBit else 0)
               mdcrEl3 := mdcr3 ||| mdcrEl3EnPm2Bit
               pmcrEl0 := 1 ||| (if dp then pmuPmcrDisableCycleBit else 0)
               pmcntensetEl0 := pmuCycleCounterBit ||| 1 ||| 2 |||
                 pmuInstrCounterBit } }
  let m := writeSysReg m (.pmevtyper 0)
    (pmuCpuCyclesEvent ||| ((1 : UInt64) <<< 27))
  let m := writeSysReg m (.pmevtyper 1)
    (pmuCpuCyclesEvent ||| ((1 : UInt64) <<< 27))
  let m := writeSysReg m .pmicfiltrEl0 ((1 : UInt64) <<< 27)
  writeSysReg m .pmccfiltrEl0 ((1 : UInt64) <<< 27)

theorem pmu_mdcr_el3_spme_mpmx_mccd_counting :
    let rEl1SecOff := tickAndService
      (pmuSecState .el1 .secure 0 false) 5
    let rEl1SecOffDp := tickAndService
      (pmuSecState .el1 .secure 0 true) 5
    let rEl1SecMpmx := tickAndService
      (pmuSecState .el1 .secure mdcrEl3MpmxBit false) 5
    let rEl1SecOn := tickAndService
      (pmuSecState .el1 .secure mdcrEl3SpmeBit false) 5
    let rEl2SecOff := tickAndService
      (pmuSecState .el2 .secure 0 true) 5
    let rEl2SecMpmx := tickAndService
      (pmuSecState .el2 .secure mdcrEl3MpmxBit false true) 5
    let rEl2NsOff := tickAndService
      (pmuSecState .el2 .nonSecure 0 true) 5
    let rEl3Off := tickAndService
      (pmuSecState .el3 .secure 0 true) 5
    let rEl3Mpmx1 := tickAndService
      (pmuSecState .el3 .secure mdcrEl3MpmxBit true) 5
    let rEl3Mpmx1Spme := tickAndService
      (pmuSecState .el3 .secure
        (mdcrEl3MpmxBit ||| mdcrEl3SpmeBit) false) 5
    let rEl3Mpmx1SpmeDp := tickAndService
      (pmuSecState .el3 .secure
        (mdcrEl3MpmxBit ||| mdcrEl3SpmeBit) true) 5
    let rEl3Mccd := tickAndService
      (pmuSecState .el3 .secure
        (mdcrEl3SpmeBit ||| mdcrEl3MccdBit) false) 5
    let rEl1Mccd := tickAndService
      (pmuSecState .el1 .secure
        (mdcrEl3SpmeBit ||| mdcrEl3MccdBit) false) 5
    mdcrEl3SpmeBit = 0x20000 ∧
    mdcrEl3SccdBit = 0x800000 ∧
    mdcrEl3MccdBit = 0x400000000 ∧
    mdcrEl3MpmxBit = 0x800000000 ∧
    readSysReg rEl1SecOff (.pmevcntr 0) = 0 ∧
    readSysReg rEl1SecOff (.pmevcntr 1) = 0 ∧
    readSysReg rEl1SecOff .pmicntrEl0 = 0 ∧
    readSysReg rEl1SecOff .pmccntrEl0 = 5 ∧
    readSysReg rEl1SecOffDp (.pmevcntr 0) = 0 ∧
    readSysReg rEl1SecOffDp (.pmevcntr 1) = 0 ∧
    readSysReg rEl1SecOffDp .pmicntrEl0 = 0 ∧
    readSysReg rEl1SecOffDp .pmccntrEl0 = 0 ∧
    readSysReg rEl1SecMpmx (.pmevcntr 0) = 5 ∧
    readSysReg rEl1SecMpmx (.pmevcntr 1) = 5 ∧
    readSysReg rEl1SecMpmx .pmicntrEl0 = 5 ∧
    readSysReg rEl1SecMpmx .pmccntrEl0 = 5 ∧
    readSysReg rEl1SecOn (.pmevcntr 0) = 5 ∧
    readSysReg rEl1SecOn (.pmevcntr 1) = 5 ∧
    readSysReg rEl1SecOn .pmicntrEl0 = 5 ∧
    readSysReg rEl2SecOff (.pmevcntr 0) = 0 ∧
    readSysReg rEl2SecOff (.pmevcntr 1) = 0 ∧
    readSysReg rEl2SecOff .pmicntrEl0 = 0 ∧
    readSysReg rEl2SecOff .pmccntrEl0 = 0 ∧
    readSysReg rEl2SecMpmx (.pmevcntr 0) = 0 ∧
    readSysReg rEl2SecMpmx (.pmevcntr 1) = 5 ∧
    readSysReg rEl2SecMpmx .pmicntrEl0 = 0 ∧
    readSysReg rEl2SecMpmx .pmccntrEl0 = 5 ∧
    readSysReg rEl2NsOff (.pmevcntr 0) = 5 ∧
    readSysReg rEl2NsOff (.pmevcntr 1) = 5 ∧
    readSysReg rEl2NsOff .pmicntrEl0 = 5 ∧
    readSysReg rEl2NsOff .pmccntrEl0 = 5 ∧
    readSysReg rEl3Off (.pmevcntr 0) = 0 ∧
    readSysReg rEl3Off (.pmevcntr 1) = 0 ∧
    readSysReg rEl3Off .pmicntrEl0 = 0 ∧
    readSysReg rEl3Off .pmccntrEl0 = 0 ∧
    readSysReg rEl3Mpmx1 (.pmevcntr 0) = 0 ∧
    readSysReg rEl3Mpmx1 (.pmevcntr 1) = 0 ∧
    readSysReg rEl3Mpmx1 .pmicntrEl0 = 0 ∧
    readSysReg rEl3Mpmx1 .pmccntrEl0 = 0 ∧
    readSysReg rEl3Mpmx1Spme (.pmevcntr 0) = 0 ∧
    readSysReg rEl3Mpmx1Spme (.pmevcntr 1) = 5 ∧
    readSysReg rEl3Mpmx1Spme .pmicntrEl0 = 0 ∧
    readSysReg rEl3Mpmx1Spme .pmccntrEl0 = 5 ∧
    readSysReg rEl3Mpmx1SpmeDp (.pmevcntr 0) = 0 ∧
    readSysReg rEl3Mpmx1SpmeDp (.pmevcntr 1) = 5 ∧
    readSysReg rEl3Mpmx1SpmeDp .pmicntrEl0 = 0 ∧
    readSysReg rEl3Mpmx1SpmeDp .pmccntrEl0 = 0 ∧
    readSysReg rEl3Mccd .pmccntrEl0 = 0 ∧
    readSysReg rEl3Mccd (.pmevcntr 0) = 5 ∧
    readSysReg rEl3Mccd (.pmevcntr 1) = 5 ∧
    readSysReg rEl1Mccd .pmccntrEl0 = 5 ∧
    readSysReg rEl1Mccd (.pmevcntr 0) = 5 := by
  native_decide

theorem pmu_event_type_threshold_filtering :
    let base := pmuCtlState .el1 .secure 31 0 false
    let thOff (th : UInt64) (tc : UInt64) : UInt64 :=
      (th <<< 32) ||| (tc <<< 61)
    let rTick (ty : UInt64) : MachineState :=
      let m := writeSysReg base (.pmevtyper 0) ty
      tickAndService m 5
    let normal := rTick pmuCpuCyclesEvent
    let neV := rTick (pmuCpuCyclesEvent ||| thOff 1 0)
    let eqV := rTick (pmuCpuCyclesEvent ||| thOff 1 2)
    let neCount := rTick (pmuCpuCyclesEvent ||| thOff 1 1)
    let neCountPass := rTick (pmuCpuCyclesEvent ||| thOff 2 1)
    let eqCount := rTick (pmuCpuCyclesEvent ||| thOff 1 3)
    let geV := rTick (pmuCpuCyclesEvent ||| thOff 1 4)
    let ltV := rTick (pmuCpuCyclesEvent ||| thOff 2 6)
    let ltVFails := rTick (pmuCpuCyclesEvent ||| thOff 1 6)
    let nonMatchCount :=
      let m := writeSysReg base (.pmevtyper 0)
        (pmuSwIncrEvent ||| thOff 2 1)
      tickAndService m 5
    let swEqV := writeSysReg base (.pmevtyper 0)
      (pmuSwIncrEvent ||| thOff 1 2)
    let swNeV := writeSysReg base (.pmevtyper 0)
      (pmuSwIncrEvent ||| thOff 1 0)
    let swMatchEq := writePmswincEl0 swEqV 1
    let swMatchNe := writePmswincEl0 swNeV 1
    pmuEventTypeTcShift = 61 ∧
    pmuEventTypeTcMask = 7 ∧
    pmuEventTypeThShift = 32 ∧
    pmuEventTypeThMask = 0xFFF ∧
    readSysReg normal (.pmevcntr 0) = 5 ∧
    readSysReg neV (.pmevcntr 0) = 0 ∧
    readSysReg eqV (.pmevcntr 0) = 5 ∧
    readSysReg neCount (.pmevcntr 0) = 0 ∧
    readSysReg neCountPass (.pmevcntr 0) = 5 ∧
    readSysReg eqCount (.pmevcntr 0) = 5 ∧
    readSysReg geV (.pmevcntr 0) = 5 ∧
    readSysReg ltV (.pmevcntr 0) = 5 ∧
    readSysReg ltVFails (.pmevcntr 0) = 0 ∧
    readSysReg nonMatchCount (.pmevcntr 0) = 5 ∧
    readSysReg swMatchEq (.pmevcntr 0) = 1 ∧
    readSysReg swMatchNe (.pmevcntr 0) = 0 := by
  native_decide
