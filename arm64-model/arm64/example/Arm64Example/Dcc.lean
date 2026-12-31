-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Debug Communications Channel registers MDCCINT_EL1, MDCCSR_EL0,
    DBGDTR_EL0, DBGDTRRX_EL0/DBGDTRTX_EL0, DTRRX/DTRTX transfers and
    MDSCR_EL1.TDCC / MDCR_EL2.TDCC / MDCR_EL3.TDCC access traps. -/

theorem dcc_encodings_and_constants :
    encode (.mrs (x 0) .mdccintEl1) = 0xD5300200 ∧
    encode (.msr .mdccintEl1 (x 1)) = 0xD5100201 ∧
    encode (.mrs (x 0) .mdccsrEl0) = 0xD5330100 ∧
    encode (.msr .mdccsrEl0 (x 1)) = 0xD5130101 ∧
    encode (.mrs (x 0) .dbgdtrEl0) = 0xD5330400 ∧
    encode (.msr .dbgdtrEl0 (x 1)) = 0xD5130401 ∧
    encode (.mrs (x 0) .dbgdtrrxEl0) = 0xD5330500 ∧
    encode (.msr .dbgdtrtxEl0 (x 1)) = 0xD5130501 ∧
    decode? 0xD5300200 = some (.mrs (x 0) .mdccintEl1) ∧
    decode? 0xD5100201 = some (.msr .mdccintEl1 (x 1)) ∧
    decode? 0xD5330100 = some (.mrs (x 0) .mdccsrEl0) ∧
    decode? 0xD5130101 = some (.msr .mdccsrEl0 (x 1)) ∧
    decode? 0xD5330400 = some (.mrs (x 0) .dbgdtrEl0) ∧
    decode? 0xD5130401 = some (.msr .dbgdtrEl0 (x 1)) ∧
    decode? 0xD5330500 = some (.mrs (x 0) .dbgdtrrxEl0) ∧
    decode? 0xD5130501 = some (.msr .dbgdtrtxEl0 (x 1)) ∧
    sysRegClass .mdccintEl1 = .el1 ∧
    sysRegClass .mdccsrEl0 = .el0 ∧
    sysRegClass .dbgdtrEl0 = .el0 ∧
    sysRegClass .dbgdtrrxEl0 = .el0 ∧
    sysRegClass .dbgdtrtxEl0 = .el0 ∧
    dbgMdscrTdccBit = 0x1000 ∧
    mdccintRxBit = 0x40000000 ∧
    mdccintTxBit = 0x20000000 ∧
    mdccintWritableMask = 0x60000000 ∧
    mdccsrRxFullBit = 0x40000000 ∧
    mdccsrTxFullBit = 0x20000000 ∧
    dccDataMask = 0xFFFFFFFF ∧
    mdcrTdccBit = 0x8000000 ∧
    mdcrEl2DebugMask = 0x8000F00 ∧
    mdcrEl3DebugMask = 0x8010600 := by
  decide +kernel

def dccMachine (el : ExceptionLevel) (w : UInt32) (x1 : UInt64 := 0)
    (x4 : UInt64 := 0) (mdscr : UInt64 := 0) (mdcr2 : UInt64 := 31)
    (mdcr3 : UInt64 := 0) (hcr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             regs := ((RegFile.zero.set (x 1) x1).set (x 4) x4)
             mem := Memory.zero.write32 0x2000 w }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             mdscrEl1 := mdscr, mdcrEl2 := mdcr2, mdcrEl3 := mdcr3,
             hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def dccRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem dcc_register_rw_and_status :
    let m0 := dccMachine .el3 0
    let mInt := writeSysReg m0 .mdccintEl1 0xFFFFFFFFFFFFFFFF
    let mIntRx := writeSysReg m0 .mdccintEl1 (mdccintRxBit ||| 1)
    let mSeed := { m0 with sys := { m0.sys with debug :=
      { m0.sys.debug with
          dtrrx := 0x11223344, dtrtx := 0x55667788,
          rxFull := true, txFull := false } } }
    let mWr := writeSysReg m0 .dbgdtrEl0 0xAABBCCDD11223344
    let mWrTx := writeSysReg mWr .dbgdtrtxEl0 0xDEADBEEFCAFEBABE
    readSysReg m0 .mdccsrEl0 = 0 ∧
    readSysReg mInt .mdccintEl1 = 0x60000000 ∧
    readSysReg mIntRx .mdccintEl1 = 0x40000000 ∧
    mInt.sys.debug.mdccintEl1 = 0x60000000 ∧
    readSysReg mSeed .mdccsrEl0 = 0x40000000 ∧
    readSysReg mSeed .dbgdtrEl0 = 0x5566778811223344 ∧
    readSysReg mSeed .dbgdtrrxEl0 = 0x11223344 ∧
    mWr.sys.debug.dtrrx = 0xAABBCCDD ∧
    mWr.sys.debug.dtrtx = 0x11223344 ∧
    mWr.sys.debug.txFull = true ∧
    mWr.sys.debug.rxFull = false ∧
    readSysReg mWr .mdccsrEl0 = 0x20000000 ∧
    mWrTx.sys.debug.dtrrx = 0xAABBCCDD ∧
    mWrTx.sys.debug.dtrtx = 0xCAFEBABE ∧
    mWrTx.sys.debug.txFull = true ∧
    readSysReg (writeSysReg mWrTx .mdccsrEl0 0) .mdccsrEl0 = 0x20000000 ∧
    readSysReg (writeSysReg m0 .mdscrEl1 dbgMdscrTdccBit) .mdscrEl1 =
      0x1000 := by
  native_decide

def dccReadProg : Memory :=
  let m := Memory.zero.write32 0x2000 (encode (.mrs (x 0) .dbgdtrEl0))
  let m := m.write32 0x2004 (encode (.mrs (x 1) .mdccsrEl0))
  let m := m.write32 0x2008 (encode (.mrs (x 2) .dbgdtrrxEl0))
  let m := m.write32 0x200C (encode (.mrs (x 3) .mdccsrEl0))
  let m := m.write32 0x2010 (encode (.msr .dbgdtrEl0 (x 4)))
  let m := m.write32 0x2014 (encode (.mrs (x 5) .mdccsrEl0))
  m.write32 0x2018 (encode .nop)

def dccStepState : MachineState :=
  let m := dccMachine .el0 0 (x4 := 0xAABBCCDD11223344)
  { m with cpu := { m.cpu with mem := dccReadProg },
           sys := { m.sys with debug := { m.sys.debug with
             dtrrx := 0x11223344, dtrtx := 0x55667788,
             rxFull := true, txFull := false } } }

def dccSteps : Nat → MachineState → MachineState
  | 0, m => m
  | n + 1, m =>
      match stepSystemWithSysRegs m with
      | .running m' => dccSteps n m'
      | _ => m

theorem dcc_step_read_and_write_semantics :
    let r := dccSteps 6 dccStepState
    r.cpu.pc = 0x2018 ∧
    r.cpu.getReg (x 0) = 0x5566778811223344 ∧
    r.cpu.getReg (x 1) = 0 ∧
    r.cpu.getReg (x 2) = 0 ∧
    r.cpu.getReg (x 3) = 0 ∧
    r.cpu.getReg (x 5) = 0x20000000 ∧
    r.sys.debug.rxFull = false ∧
    r.sys.debug.txFull = true ∧
    r.sys.debug.dtrrx = 0xAABBCCDD ∧
    r.sys.debug.dtrtx = 0x11223344 ∧
    r.sys.currentEl = .el0 := by
  native_decide

theorem dcc_access_traps :
    let rdSr := encode (.mrs (x 0) .mdccsrEl0)
    let rdInt := encode (.mrs (x 0) .mdccintEl1)
    let rdDtr := encode (.mrs (x 0) .dbgdtrEl0)
    let rdRx := encode (.mrs (x 0) .dbgdtrrxEl0)
    let wrDtr := encode (.msr .dbgdtrEl0 (x 1))
    let wrTx := encode (.msr .dbgdtrtxEl0 (x 1))
    let rEl0MdscrEl1 := dccRun
      (dccMachine .el0 rdSr (mdscr := dbgMdscrTdccBit))
    let rEl0MdscrPri := dccRun
      (dccMachine .el0 rdSr (mdscr := dbgMdscrTdccBit)
        (mdcr3 := mdcrTdccBit ||| mdcrTdaBit))
    let hostHcr := hcrTgeBit
    let rEl0MdscrTge := dccRun
      (dccMachine .el0 rdDtr (mdscr := dbgMdscrTdccBit) (hcr := hostHcr))
    let rEl0Tge := dccRun
      (dccMachine .el0 rdRx (hcr := hostHcr))
    let rEl0Mdcr2Tdcc := dccRun
      (dccMachine .el0 rdSr (mdcr2 := 31 ||| mdcrTdccBit))
    let rEl1Mdcr2Tdcc := dccRun
      (dccMachine .el1 rdSr (mdcr2 := 31 ||| mdcrTdccBit))
    let rEl1Mdcr2Tda := dccRun
      (dccMachine .el1 rdInt (mdcr2 := 31 ||| mdcrTdaBit))
    let rEl1Mdcr2Tde := dccRun
      (dccMachine .el1 wrTx 0xDEADBEEF
        (mdcr2 := 31 ||| mdcrTdeBit))
    let rEl2Mdcr2TdccAllowed := dccRun
      (dccMachine .el2 rdSr (mdcr2 := 31 ||| mdcrTdccBit))
    let rEl2Mdcr3Tdcc := dccRun
      (dccMachine .el2 rdSr (mdcr3 := mdcrTdccBit))
    let rEl1Mdcr3Tdcc := dccRun
      (dccMachine .el1 rdSr (mdcr3 := mdcrTdccBit))
    let rEl1Mdcr3Tda := dccRun
      (dccMachine .el1 rdSr (mdcr3 := mdcrTdaBit))
    let rEl1PriEl2 := dccRun
      (dccMachine .el1 rdSr (mdcr2 := 31 ||| mdcrTdccBit)
        (mdcr3 := mdcrTdccBit))
    let rEl3Allowed := dccRun (dccMachine .el3 rdSr)
    let seeded := (dccMachine .el1 rdDtr
      (mdcr2 := 31 ||| mdcrTdccBit)).sys.debug
    let rSideEffect := dccRun
      { (dccMachine .el1 rdDtr (mdcr2 := 31 ||| mdcrTdccBit)) with
        sys := { (dccMachine .el1 rdDtr
          (mdcr2 := 31 ||| mdcrTdccBit)).sys with
          debug := { seeded with
            dtrrx := 0x11223344, dtrtx := 0x55667788,
            rxFull := true } } }
    let rWriteTrap := dccRun
      (dccMachine .el1 wrDtr 0xAABBCCDD11223344
        (mdcr2 := 31 ||| mdcrTdccBit))
    rEl0MdscrEl1.sys.currentEl = .el1 ∧
    rEl0MdscrEl1.cpu.pc = 0x400400 ∧
    rEl0MdscrEl1.sys.esrEl1 = esrForSysRegTrap .mdccsrEl0 false (x 0) ∧
    rEl0MdscrEl1.cpu.getReg (x 0) = 0 ∧
    rEl0MdscrPri.sys.currentEl = .el1 ∧
    rEl0MdscrPri.cpu.pc = 0x400400 ∧
    rEl0MdscrTge.sys.currentEl = .el2 ∧
    rEl0MdscrTge.cpu.pc = 0x800400 ∧
    rEl0MdscrTge.sys.esrEl2 = esrForSysRegTrap .dbgdtrEl0 false (x 0) ∧
    rEl0Tge.sys.currentEl = .el2 ∧
    rEl0Tge.cpu.pc = 0x800400 ∧
    rEl0Tge.sys.esrEl2 = esrForSysRegTrap .dbgdtrrxEl0 false (x 0) ∧
    rEl0Mdcr2Tdcc.sys.currentEl = .el2 ∧
    rEl0Mdcr2Tdcc.cpu.pc = 0x800400 ∧
    rEl0Mdcr2Tdcc.sys.esrEl2 =
      esrForSysRegTrap .mdccsrEl0 false (x 0) ∧
    rEl1Mdcr2Tdcc.sys.currentEl = .el2 ∧
    rEl1Mdcr2Tdcc.cpu.pc = 0x800400 ∧
    rEl1Mdcr2Tdcc.sys.esrEl2 =
      esrForSysRegTrap .mdccsrEl0 false (x 0) ∧
    rEl1Mdcr2Tda.sys.currentEl = .el2 ∧
    rEl1Mdcr2Tda.cpu.pc = 0x800400 ∧
    rEl1Mdcr2Tda.sys.esrEl2 =
      esrForSysRegTrap .mdccintEl1 false (x 0) ∧
    rEl1Mdcr2Tde.sys.currentEl = .el2 ∧
    rEl1Mdcr2Tde.sys.esrEl2 =
      esrForSysRegTrap .dbgdtrtxEl0 true (x 1) ∧
    rEl1Mdcr2Tde.sys.debug.dtrtx = 0 ∧
    rEl1Mdcr2Tde.sys.debug.txFull = false ∧
    rEl2Mdcr2TdccAllowed.sys.currentEl = .el2 ∧
    rEl2Mdcr2TdccAllowed.cpu.pc = 0x2004 ∧
    rEl2Mdcr2TdccAllowed.cpu.getReg (x 0) = 0 ∧
    rEl2Mdcr3Tdcc.sys.currentEl = .el3 ∧
    rEl2Mdcr3Tdcc.cpu.pc = 0x600400 ∧
    rEl2Mdcr3Tdcc.sys.esrEl3 =
      esrForSysRegTrap .mdccsrEl0 false (x 0) ∧
    rEl1Mdcr3Tdcc.sys.currentEl = .el3 ∧
    rEl1Mdcr3Tdcc.cpu.pc = 0x600400 ∧
    rEl1Mdcr3Tdcc.sys.esrEl3 =
      esrForSysRegTrap .mdccsrEl0 false (x 0) ∧
    rEl1Mdcr3Tda.sys.currentEl = .el3 ∧
    rEl1Mdcr3Tda.sys.esrEl3 =
      esrForSysRegTrap .mdccsrEl0 false (x 0) ∧
    rEl1PriEl2.sys.currentEl = .el2 ∧
    rEl1PriEl2.cpu.pc = 0x800400 ∧
    rEl3Allowed.sys.currentEl = .el3 ∧
    rEl3Allowed.cpu.pc = 0x2004 ∧
    rEl3Allowed.cpu.getReg (x 0) = 0 ∧
    rSideEffect.sys.currentEl = .el2 ∧
    rSideEffect.cpu.pc = 0x800400 ∧
    rSideEffect.cpu.getReg (x 0) = 0 ∧
    rSideEffect.sys.debug.dtrrx = 0x11223344 ∧
    rSideEffect.sys.debug.dtrtx = 0x55667788 ∧
    rSideEffect.sys.debug.rxFull = true ∧
    rWriteTrap.sys.currentEl = .el2 ∧
    rWriteTrap.sys.debug.dtrrx = 0 ∧
    rWriteTrap.sys.debug.dtrtx = 0 ∧
    rWriteTrap.sys.debug.txFull = false := by
  native_decide
