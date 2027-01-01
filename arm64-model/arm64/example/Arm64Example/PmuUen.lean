-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_PMUv3p9 PMUSERENR_EL0 UEN/TID and PMUACR_EL1 EL0 access
    controls: EN/UEN/ER/CR/SW gating per PMU register, PMCEID TID
    trapping, EL0 PMUSERENR write undefined, UEN PMUACR read-as-zero /
    write-ignore for counters, cycle counter, event type and instruction
    counter registers, control-register read/write masks, PMSWINC
    masking, and FGT2/EnPM2 interaction. -/

def uenState (el : ExceptionLevel) (w : UInt32) (x1 : UInt64 := 0)
    (pmu : UInt64 := 0) (acr : UInt64 := 0x1FFFFFFFF)
    (scr : UInt64 := 0) (hcr : UInt64 := 0)
    (mdcr2 : UInt64 := 0) (mdcr3 : UInt64 := mdcrEl3EnPm2Bit ||| mdcrEl3SpmeBit)
    (hdfgrtr2 : UInt64 := 0x1FFFFFF) (hdfgwtr2 : UInt64 := 0x1FFFFFF)
    (pmcr : UInt64 := 0) (pmcntenset : UInt64 := 0)
    (pmuserenrValue : UInt64 := 0) : MachineState :=
  let m : MachineState :=
    { cpu := { pc := 0x2000
               regs := RegFile.zero.set (x 1) x1
               mem := (Memory.zero.write32 0x2000 w).write32 0x2004
                 (encode .nop) }
      sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
               scrEl3 := scr, hcrEl2 := hcr,
               mdcrEl2 := mdcr2, mdcrEl3 := mdcr3,
               pmuserenrEl0 := pmu, pmcrEl0 := pmcr,
               pmcntensetEl0 := pmcntenset,
               pmccntrEl0 := pmuserenrValue,
               hdfgrtr2El2 := hdfgrtr2, hdfgwtr2El2 := hdfgwtr2,
               vbarEl1 := 0x400000, vbarEl2 := 0x800000,
               vbarEl3 := 0x600000 } }
  let m := { m with sys := { m.sys with fgt2 :=
    { m.sys.fgt2 with pmuacrEl1 := acr, pmicntrEl0 := 0x55, pmicfiltrEl0 := 0x66 } } }
  let m := pmuSetEventCounter m 0 0x11
  let m := pmuSetEventCounter m 1 0x22
  let m := pmuSetEventType m 0 pmuSwIncrEvent
  let m := pmuSetEventType m 1 pmuSwIncrEvent
  m

def uenRunWord (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def uenInstruction (m : MachineState) (instr : Instr) : MachineState :=
  { m with cpu := { m.cpu with
      mem := (m.cpu.mem.write32 0x2000 (encode instr)).write32 0x2004
        (encode .nop) } }

theorem pmu_uen_gate_matrix :
    let p0 := uenState .el0 0 (pmu := 0)
    let pEn := uenState .el0 0 (pmu := 1)
    let pUen := uenState .el0 0 (pmu := 0x10)
    let pEr := uenState .el0 0 (pmu := 0x8)
    let pCr := uenState .el0 0 (pmu := 0x4)
    let pSw := uenState .el0 0 (pmu := 0x2)
    let pEnUen := uenState .el0 0 (pmu := 0x11)
    pmuserenrEnBit = 1 ∧ pmuserenrSwBit = 2 ∧
    pmuserenrCrBit = 4 ∧ pmuserenrErBit = 8 ∧
    pmuserenrUenBit = 16 ∧ pmuserenrIrBit = 32 ∧
    pmuserenrTidBit = 64 ∧
    pmuEl0AccessAllowed p0 .pmcrEl0 false = false ∧
    pmuEl0AccessAllowed pEn .pmcrEl0 false = true ∧
    pmuEl0AccessAllowed pUen .pmcrEl0 false = false ∧
    pmuEl0AccessAllowed pEnUen .pmcrEl0 false = false ∧
    pmuEl0AccessAllowed p0 .pmswincEl0 true = false ∧
    pmuEl0AccessAllowed pSw .pmswincEl0 true = true ∧
    pmuEl0AccessAllowed pUen .pmswincEl0 true = true ∧
    pmuEl0AccessAllowed pEr .pmswincEl0 true = false ∧
    pmuEl0AccessAllowed p0 .pmccntrEl0 false = false ∧
    pmuEl0AccessAllowed pCr .pmccntrEl0 false = true ∧
    pmuEl0AccessAllowed pCr .pmccntrEl0 true = false ∧
    pmuEl0AccessAllowed pEn .pmccntrEl0 true = true ∧
    pmuEl0AccessAllowed pEr .pmselrEl0 false = true ∧
    pmuEl0AccessAllowed pEr .pmselrEl0 true = true ∧
    pmuEl0AccessAllowed pEr (.pmevcntr 0) false = true ∧
    pmuEl0AccessAllowed pEr (.pmevcntr 0) true = false ∧
    pmuEl0AccessAllowed pEn (.pmevcntr 0) true = true ∧
    pmuEl0AccessAllowed pEn (.pmevtyper 0) true = true ∧
    pmuEl0AccessAllowed pEr (.pmevtyper 0) true = false ∧
    pmuEl0AccessAllowed pEn (.pmintensetEl1) false = false ∧
    pmuEl0AccessAllowed pEn .pmicntrEl0 false = false ∧
    pmuEl0AccessAllowed pUen .pmicntrEl0 false = true ∧
    pmuEl0AccessAllowed pEn .pmzrEl0 true = true ∧
    pmuEl0AccessAllowed pUen .pmzrEl0 true = true ∧
    pmuEl0AccessAllowed p0 .pmzrEl0 true = false := by
  native_decide

theorem pmu_uen_traps_tid_and_undefined :
    let pmcrR := encode (.mrs (x 0) .pmcrEl0)
    let pmcrW := encode (.msr .pmcrEl0 (x 1))
    let ceidR := encode (.mrs (x 0) .pmceid0El0)
    let swW := encode (.msr .pmswincEl0 (x 1))
    let ccR := encode (.mrs (x 0) .pmccntrEl0)
    let ccW := encode (.msr .pmccntrEl0 (x 1))
    let evR := encode (.mrs (x 0) (.pmevcntr 0))
    let evW := encode (.msr (.pmevcntr 0) (x 1))
    let userW := encode (.msr .pmuserenrEl0 (x 1))
    let rPmcrOff := uenRunWord (uenState .el0 pmcrR)
    let rPmcrEn := uenRunWord (uenState .el0 pmcrR (pmu := 1))
    let rPmcrUen := uenRunWord (uenState .el0 pmcrR (pmu := 0x11))
    let rPmcrTge := uenRunWord
      (uenState .el0 pmcrR (hcr := hcrTgeBit))
    let rPmcrWrUen := uenRunWord
      (uenState .el0 pmcrW 0x11 (pmu := 0x11))
    let rCeidTid := uenRunWord
      (uenState .el0 ceidR (pmu := 1 ||| 0x40))
    let rCeidTidUen := uenRunWord
      (uenState .el0 ceidR (pmu := 0x10 ||| 0x40))
    let rCeidTidTge := uenRunWord
      (uenState .el0 ceidR (pmu := 0x10 ||| 0x40)
        (hcr := hcrTgeBit))
    let rCeidOk := uenRunWord
      (uenState .el0 ceidR (pmu := 0x10))
    let rSwOk := uenRunWord (uenState .el0 swW 1 (pmu := 2) (pmcr := 1) (pmcntenset := 1))
    let rSwOff := uenRunWord (uenState .el0 swW 1)
    let rCcReadCr := uenRunWord
      (uenState .el0 ccR (pmu := 4) (pmuserenrValue := 0x44))
    let rCcWriteCr := uenRunWord
      (uenState .el0 ccW 0x77 (pmu := 4) (pmuserenrValue := 0x44))
    let rCcWriteEn := uenRunWord
      (uenState .el0 ccW 0x77 (pmu := 1) (pmuserenrValue := 0x44))
    let rEvReadEr := uenRunWord
      (uenState .el0 evR (pmu := 8))
    let rEvWriteEr := uenRunWord
      (uenState .el0 evW 0x77 (pmu := 8))
    let rEvWriteEn := uenRunWord
      (uenState .el0 evW 0x77 (pmu := 1))
    let rUserenrW := uenRunWord
      (uenState .el0 userW 0x7F (pmu := 1))
    let rUserenrR := uenRunWord
      (uenState .el0 (encode (.mrs (x 0) .pmuserenrEl0)) (pmu := 1))
    let rInten := uenRunWord
      (uenState .el0 (encode (.mrs (x 0) .pmintensetEl1)) (pmu := 1))
    let rPicntrOff := uenRunWord
      (uenState .el0 (encode (.mrs (x 0) .pmicntrEl0)) (pmu := 1))
    let rPicntrUen := uenRunWord
      (uenState .el0 (encode (.mrs (x 0) .pmicntrEl0)) (pmu := 0x10))
    rPmcrOff.sys.currentEl = .el1 ∧
    rPmcrOff.cpu.pc = 0x400400 ∧
    rPmcrOff.sys.esrEl1 = esrForSysRegTrap .pmcrEl0 false (x 0) ∧
    rPmcrEn.sys.currentEl = .el0 ∧ rPmcrEn.cpu.pc = 0x2004 ∧
    rPmcrUen.sys.currentEl = .el1 ∧ rPmcrUen.cpu.pc = 0x400400 ∧
    rPmcrTge.sys.currentEl = .el2 ∧ rPmcrTge.cpu.pc = 0x800400 ∧
    rPmcrWrUen.sys.currentEl = .el1 ∧ rPmcrWrUen.cpu.pc = 0x400400 ∧
    rPmcrWrUen.sys.esrEl1 = esrForSysRegTrap .pmcrEl0 true (x 1) ∧
    rCeidTid.sys.currentEl = .el1 ∧ rCeidTid.cpu.pc = 0x400400 ∧
    rCeidTid.sys.esrEl1 = esrForSysRegTrap .pmceid0El0 false (x 0) ∧
    rCeidTidUen.sys.currentEl = .el1 ∧ rCeidTidUen.cpu.pc = 0x400400 ∧
    rCeidTidTge.sys.currentEl = .el2 ∧ rCeidTidTge.cpu.pc = 0x800400 ∧
    rCeidOk.sys.currentEl = .el0 ∧ rCeidOk.cpu.pc = 0x2004 ∧
    rSwOk.sys.currentEl = .el0 ∧ rSwOk.cpu.pc = 0x2004 ∧
    readSysReg rSwOk (.pmevcntr 0) = 0x12 ∧
    rSwOff.sys.currentEl = .el1 ∧ rSwOff.cpu.pc = 0x400400 ∧
    readSysReg rSwOff (.pmevcntr 0) = 0x11 ∧
    rCcReadCr.sys.currentEl = .el0 ∧
    rCcReadCr.cpu.getReg (x 0) = 0x44 ∧
    rCcWriteCr.sys.currentEl = .el1 ∧ rCcWriteCr.cpu.pc = 0x400400 ∧
    readSysReg rCcWriteCr .pmccntrEl0 = 0x44 ∧
    rCcWriteEn.sys.currentEl = .el0 ∧
    readSysReg rCcWriteEn .pmccntrEl0 = 0x77 ∧
    rEvReadEr.sys.currentEl = .el0 ∧
    rEvReadEr.cpu.getReg (x 0) = 0x11 ∧
    rEvWriteEr.sys.currentEl = .el1 ∧ rEvWriteEr.cpu.pc = 0x400400 ∧
    readSysReg rEvWriteEr (.pmevcntr 0) = 0x11 ∧
    rEvWriteEn.sys.currentEl = .el0 ∧
    readSysReg rEvWriteEn (.pmevcntr 0) = 0x77 ∧
    rUserenrW.sys.currentEl = .el1 ∧ rUserenrW.cpu.pc = 0x400400 ∧
    rUserenrW.sys.esrEl1 = esrForUndefinedInstruction ∧
    rUserenrR.sys.currentEl = .el0 ∧
    rUserenrR.cpu.getReg (x 0) = 1 ∧
    rInten.sys.currentEl = .el1 ∧ rInten.cpu.pc = 0x400400 ∧
    rPicntrOff.sys.currentEl = .el1 ∧ rPicntrOff.cpu.pc = 0x400400 ∧
    rPicntrUen.sys.currentEl = .el0 ∧
    rPicntrUen.cpu.getReg (x 0) = 0x55 := by
  native_decide

theorem pmu_uen_acr_register_and_control_effects :
    let wCycle := encode (.msr .pmccntrEl0 (x 1))
    let wCnt0 := encode (.msr (.pmevcntr 0) (x 1))
    let wType0 := encode (.msr (.pmevtyper 0) (x 1))
    let wSw := encode (.msr .pmswincEl0 (x 1))
    let mCnt := uenState .el0 0 (pmu := 0x10)
      (acr := 0x100000001) (pmcr := 1) (pmcntenset := 1)
    let mCntEr := uenState .el0 0 (pmu := 0x18)
      (acr := 0x100000001) (pmcr := 1) (pmcntenset := 1)
    let mCntNoAcr := uenState .el0 0 (pmu := 0x10)
      (acr := 0) (pmcr := 1) (pmcntenset := 1)
    let mInstr := uenState .el0 0 (pmu := 0x10)
      (acr := 0x100000000)
    let mInstrNoF0 := uenState .el0 0 (pmu := 0x10) (acr := 0)
    let mInstrIr := uenState .el0 0 (pmu := 0x30)
      (acr := 0x100000000)
    let mCtrl := uenState .el0 0 (pmu := 0x10)
      (acr := 0x180000001)
    let mCtrlRo := uenState .el0 0 (pmu := 0x3C)
      (acr := 0x1FFFFFFFF)
    let rCycleInfo := uenRunWord
      (uenInstruction (uenState .el0 0 (pmu := 0x10) (acr := 0)
        (pmuserenrValue := 0x44)) (.mrs (x 0) .pmccntrEl0))
    let rCycleWrite := uenRunWord
      (uenState .el0 wCycle 0x77 (pmu := 0x10)
        (acr := 0) (pmuserenrValue := 0x44))
    let rCycleCr := uenRunWord
      (uenState .el0 wCycle 0x77 (pmu := 0x14)
        (acr := 0x80000000) (pmuserenrValue := 0x44))
    let rCycleOk := uenRunWord
      (uenState .el0 wCycle 0x77 (pmu := 0x10)
        (acr := 0x180000000) (pmuserenrValue := 0x44))
    let rCycleOkRead := uenRunWord
      (uenInstruction (uenState .el0 0 (pmu := 0x10)
        (acr := 0x180000000) (pmuserenrValue := 0x77))
        (.mrs (x 0) .pmccntrEl0))
    let rEvCntNoAcr := uenRunWord
      (uenInstruction mCntNoAcr (.mrs (x 0) (.pmevcntr 0)))
    let rEvCntAcr := uenRunWord
      (uenInstruction mCnt (.mrs (x 0) (.pmevcntr 0)))
    let rEvCntEr := uenRunWord
      (uenInstruction mCntEr (.mrs (x 0) (.pmevcntr 0)))
    let rEvCntWrNoAcr := uenRunWord
      (uenState .el0 wCnt0 0x77 (pmu := 0x10) (acr := 0))
    let rEvCntWrOk := uenRunWord
      (uenState .el0 wCnt0 0x77 (pmu := 0x10)
        (acr := 0x1))
    let rEvCntWrEr := uenRunWord
      (uenState .el0 wCnt0 0x77 (pmu := 0x18)
        (acr := 0x1))
    let rEvTypeRd := uenRunWord
      (uenInstruction mCnt (.mrs (x 0) (.pmevtyper 0)))
    let rEvTypeWrNoAcr := uenRunWord
      (uenState .el0 wType0 0x77 (pmu := 0x10) (acr := 0))
    let rEvTypeWrOk := uenRunWord
      (uenState .el0 wType0 0x77 (pmu := 0x10)
        (acr := 0x1))
    let rEvTypeWrEr := uenRunWord
      (uenState .el0 wType0 0x77 (pmu := 0x18)
        (acr := 0x1))
    let rInstrRdNoF0 := uenRunWord
      (uenInstruction mInstrNoF0 (.mrs (x 0) .pmicntrEl0))
    let rInstrRdOk := uenRunWord
      (uenInstruction mInstr (.mrs (x 0) .pmicntrEl0))
    let rInstrRdIr := uenRunWord
      (uenInstruction mInstrIr (.mrs (x 0) .pmicntrEl0))
    let rInstrWrNoF0 := uenRunWord
      (uenState .el0 (encode (.msr .pmicntrEl0 (x 1))) 0x99
        (pmu := 0x10) (acr := 0))
    let rInstrWrIr := uenRunWord
      (uenState .el0 (encode (.msr .pmicntrEl0 (x 1))) 0x99
        (pmu := 0x30) (acr := 0x100000000))
    let rInstrWrOk := uenRunWord
      (uenState .el0 (encode (.msr .pmicntrEl0 (x 1))) 0x99
        (pmu := 0x10) (acr := 0x100000000))
    let mSet := writeSysReg mCtrl .pmcntensetEl0 0xFFFFFFFFFFFFFFFF
    let mSetRo := writeSysReg mCtrlRo .pmcntensetEl0 0xFFFFFFFFFFFFFFFF
    let mOv := writeSysReg mCtrl .pmovssetEl0 0x7
    let mOvRo := writeSysReg mCtrlRo .pmovssetEl0 0x7
    let rSwAcr := uenRunWord (uenState .el0 wSw 1 (pmu := 0x10)
      (acr := 0x1) (pmcr := 1) (pmcntenset := 1))
    let rSwNoAcr := uenRunWord (uenState .el0 wSw 1 (pmu := 0x10)
      (acr := 0) (pmcr := 1) (pmcntenset := 1))
    let rSwNoAcrSw := uenRunWord (uenState .el0 wSw 1 (pmu := 0x12)
      (acr := 0) (pmcr := 1) (pmcntenset := 1))
    rCycleInfo.sys.currentEl = .el0 ∧
    rCycleInfo.cpu.getReg (x 0) = 0 ∧
    rCycleWrite.sys.currentEl = .el0 ∧
    rCycleWrite.sys.pmccntrEl0 = 0x44 ∧
    readSysReg rCycleWrite .pmccntrEl0 = 0 ∧
    rCycleCr.sys.currentEl = .el0 ∧
    readSysReg rCycleCr .pmccntrEl0 = 0x44 ∧
    rCycleOk.sys.currentEl = .el0 ∧
    readSysReg rCycleOk .pmccntrEl0 = 0x77 ∧
    rCycleOkRead.cpu.getReg (x 0) = 0x77 ∧
    rEvCntNoAcr.cpu.getReg (x 0) = 0 ∧
    rEvCntAcr.cpu.getReg (x 0) = 0x11 ∧
    rEvCntEr.cpu.getReg (x 0) = 0x11 ∧
    rEvCntWrNoAcr.sys.pmuEvents.counter 0 = 0x11 ∧
    readSysReg rEvCntWrNoAcr (.pmevcntr 0) = 0 ∧
    readSysReg rEvCntWrOk (.pmevcntr 0) = 0x77 ∧
    readSysReg rEvCntWrEr (.pmevcntr 0) = 0x11 ∧
    rEvTypeRd.cpu.getReg (x 0) = pmuSwIncrEvent ∧
    rEvTypeWrNoAcr.sys.pmuEvents.eventType 0 = pmuSwIncrEvent ∧
    readSysReg rEvTypeWrNoAcr (.pmevtyper 0) = 0 ∧
    readSysReg rEvTypeWrOk (.pmevtyper 0) = 0x77 ∧
    rEvTypeWrEr.sys.pmuEvents.eventType 0 = pmuSwIncrEvent ∧
    readSysReg rEvTypeWrEr (.pmevtyper 0) = 0 ∧
    rInstrRdNoF0.cpu.getReg (x 0) = 0 ∧
    rInstrRdOk.cpu.getReg (x 0) = 0x55 ∧
    rInstrRdIr.cpu.getReg (x 0) = 0x55 ∧
    rInstrWrNoF0.sys.fgt2.pmicntrEl0 = 0x55 ∧
    rInstrWrNoF0.cpu.getReg (x 0) = 0 ∧
    rInstrWrIr.sys.fgt2.pmicntrEl0 = 0x55 ∧
    readSysReg rInstrWrIr .pmicntrEl0 = 0x55 ∧
    readSysReg rInstrWrOk .pmicntrEl0 = 0x99 ∧
    readSysReg mSet .pmcntensetEl0 = 0x180000001 ∧
    readSysReg mSet .pmovssetEl0 = 0 ∧
    readSysReg mSetRo .pmcntensetEl0 = 0 ∧
    readSysReg mOv .pmovssetEl0 = 0x1 ∧
    readSysReg mOvRo .pmovssetEl0 = 0 ∧
    (pmuSetEventCounter (uenState .el0 0 (pmu := 0x10) (acr := 0x1)
      (pmcr := 1) (pmcntenset := 1)) 0 0x11 |>.sys.pmuEvents.counter 0) = 0x11 ∧
    rSwAcr.sys.pmuEvents.counter 0 = 0x12 ∧
    rSwNoAcr.sys.pmuEvents.counter 0 = 0x11 ∧
    rSwNoAcrSw.sys.pmuEvents.counter 0 = 0x12 ∧
    readSysReg rSwAcr (.pmevcntr 0) = 0x12 ∧
    readSysReg rSwNoAcr (.pmevcntr 0) = 0 ∧
    readSysReg rSwNoAcrSw (.pmevcntr 0) = 0 := by
  native_decide
