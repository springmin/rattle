-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! OS Lock data-transfer and exception-catch registers OSDTRRX_EL1,
    OSDTRTX_EL1 and OSECCR_EL1: encodings, side-effect-free DTRRX/DTRTX
    access, OS Lock gating of OSECCR_EL1, HFGRTR/HFGWTR bit 10 and
    MDCR TDCC/TDA trap routing. -/

theorem oslock_dtr_encodings_and_maps :
    encode (.mrs (x 0) .osdtrrxEl1) = 0xD5300040 ∧
    encode (.msr .osdtrrxEl1 (x 1)) = 0xD5100041 ∧
    encode (.mrs (x 0) .osdtrtxEl1) = 0xD5300340 ∧
    encode (.msr .osdtrtxEl1 (x 1)) = 0xD5100341 ∧
    encode (.mrs (x 0) .oseccrEl1) = 0xD5300640 ∧
    encode (.msr .oseccrEl1 (x 1)) = 0xD5100641 ∧
    decode? 0xD5300040 = some (.mrs (x 0) .osdtrrxEl1) ∧
    decode? 0xD5100041 = some (.msr .osdtrrxEl1 (x 1)) ∧
    decode? 0xD5300340 = some (.mrs (x 0) .osdtrtxEl1) ∧
    decode? 0xD5100341 = some (.msr .osdtrtxEl1 (x 1)) ∧
    decode? 0xD5300640 = some (.mrs (x 0) .oseccrEl1) ∧
    decode? 0xD5100641 = some (.msr .oseccrEl1 (x 1)) ∧
    sysRegClass .osdtrrxEl1 = .el1 ∧
    sysRegClass .osdtrtxEl1 = .el1 ∧
    sysRegClass .oseccrEl1 = .el1 ∧
    isDccSysReg .osdtrrxEl1 = true ∧
    isDccSysReg .osdtrtxEl1 = true ∧
    isDccSysReg .oseccrEl1 = false ∧
    isGeneralDebugReg .oseccrEl1 = true ∧
    fgtDebugReadBit? .osdtrrxEl1 = none ∧
    fgtDebugReadBit? .osdtrtxEl1 = none ∧
    fgtDebugReadBit? .oseccrEl1 = some 10 ∧
    fgtDebugWriteBit? .osdtrrxEl1 = none ∧
    fgtDebugWriteBit? .osdtrtxEl1 = none ∧
    fgtDebugWriteBit? .oseccrEl1 = some 10 := by
  decide +kernel

def osdtrState (el : ExceptionLevel) (w : UInt32) (x1 : UInt64 := 0)
    (oslar : UInt64 := 0) (mdcr2 : UInt64 := 31)
    (mdcr3 : UInt64 := 0) (scr : UInt64 := 0)
    (hdfgrtr : UInt64 := 0) (hdfgwtr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := Memory.zero.write32 0x2000 w }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             oslarEl1 := oslar, mdcrEl2 := mdcr2, mdcrEl3 := mdcr3,
             scrEl3 := scr, hdfgrtrEl2 := hdfgrtr, hdfgwtrEl2 := hdfgwtr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def osdtrRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem oslock_dtr_rw_and_oseccr_lock :
    let m0 := osdtrState .el3 0
    let seeded := { m0 with sys := { m0.sys with debug :=
      { m0.sys.debug with
          dtrrx := 0x11223344, dtrtx := 0x55667788,
          rxFull := true, txFull := true } } }
    let wRx := writeSysReg seeded .osdtrrxEl1 0xAABBCCDDEEFF0011
    let wTx := writeSysReg wRx .osdtrtxEl1 0x123456789ABCDEF0
    let unlocked := writeSysReg m0 .oseccrEl1 0x1122334455667788
    let locked := writeSysReg (writeSysReg m0 .oslarEl1 1) .oseccrEl1
      0x1122334455667788
    let reLock := writeSysReg (writeSysReg (writeSysReg m0 .oslarEl1 1)
      .oseccrEl1 0x55667788) .oslarEl1 0
    let reLockWrite := writeSysReg reLock .oseccrEl1 0xCAFEBABE
    let reLocked := writeSysReg reLockWrite .oslarEl1 1
    readSysReg seeded .osdtrrxEl1 = 0x11223344 ∧
    readSysReg seeded .osdtrtxEl1 = 0x55667788 ∧
    readSysReg seeded .oseccrEl1 = 0 ∧
    wRx.sys.debug.dtrrx = 0xEEFF0011 ∧
    wRx.sys.debug.dtrtx = 0x55667788 ∧
    wRx.sys.debug.rxFull = true ∧
    wRx.sys.debug.txFull = true ∧
    wTx.sys.debug.dtrrx = 0xEEFF0011 ∧
    wTx.sys.debug.dtrtx = 0x9ABCDEF0 ∧
    wTx.sys.debug.rxFull = true ∧
    wTx.sys.debug.txFull = true ∧
    unlocked.sys.debug.oseccrEl1 = 0 ∧
    readSysReg unlocked .oseccrEl1 = 0 ∧
    locked.sys.debug.oseccrEl1 = 0x55667788 ∧
    readSysReg locked .oseccrEl1 = 0x55667788 ∧
    readSysReg reLock .oseccrEl1 = 0 ∧
    reLockWrite.sys.debug.oseccrEl1 = 0x55667788 ∧
    readSysReg reLocked .oseccrEl1 = 0x55667788 := by
  native_decide

theorem oslock_dtr_access_traps :
    let rdRx := encode (.mrs (x 0) .osdtrrxEl1)
    let wrTx := encode (.msr .osdtrtxEl1 (x 1))
    let rdCr := encode (.mrs (x 0) .oseccrEl1)
    let wrCr := encode (.msr .oseccrEl1 (x 1))
    let rRxEl2 := osdtrRun
      (osdtrState .el1 rdRx (mdcr2 := 31 ||| mdcrTdccBit))
    let rTxEl3 := osdtrRun
      (osdtrState .el1 wrTx 0x123456789ABCDEF0
        (mdcr3 := mdcrTdccBit))
    let rRxEl2Allowed := osdtrRun
      (osdtrState .el2 rdRx (mdcr2 := 31 ||| mdcrTdccBit))
    let rCrTda := osdtrRun
      (osdtrState .el1 wrCr 0x1122334455667788
        (mdcr2 := 31 ||| mdcrTdaBit))
    let rCrTdccAllowed := osdtrRun
      (osdtrState .el1 rdCr (oslar := 1) (mdcr2 := 31 ||| mdcrTdccBit)
        (mdcr3 := mdcrTdccBit))
    let rCrEl3Tda := osdtrRun
      (osdtrState .el2 rdCr (mdcr3 := mdcrTdaBit))
    let fgtOn := scrFgtenBit
    let rCrFgtRead := osdtrRun
      (osdtrState .el1 rdCr (oslar := 1) (scr := fgtOn)
        (hdfgrtr := (1 : UInt64) <<< 10))
    let rCrFgtWrite := osdtrRun
      (osdtrState .el1 wrCr 0x55 (scr := fgtOn)
        (hdfgwtr := (1 : UInt64) <<< 10))
    let rCrFgtOff := osdtrRun
      (osdtrState .el1 rdCr (oslar := 1)
        (hdfgrtr := (1 : UInt64) <<< 10))
    let rCrFgtWrongBit := osdtrRun
      (osdtrState .el1 rdCr (oslar := 1) (scr := fgtOn)
        (hdfgrtr := (1 : UInt64) <<< 9))
    let rRxFgt := osdtrRun
      (osdtrState .el1 rdRx (scr := fgtOn)
        (hdfgrtr := (1 : UInt64) <<< 10))
    let crState := osdtrState .el1 rdCr (oslar := 1)
    let crSeeded := { crState with sys := { crState.sys with debug :=
      { crState.sys.debug with oseccrEl1 := 0x55667788 } } }
    let rCrReadOk := osdtrRun crSeeded
    rRxEl2.sys.currentEl = .el2 ∧
    rRxEl2.cpu.pc = 0x800400 ∧
    rRxEl2.sys.esrEl2 = esrForSysRegTrap .osdtrrxEl1 false (x 0) ∧
    rTxEl3.sys.currentEl = .el3 ∧
    rTxEl3.cpu.pc = 0x600400 ∧
    rTxEl3.sys.esrEl3 = esrForSysRegTrap .osdtrtxEl1 true (x 1) ∧
    rTxEl3.sys.debug.dtrtx = 0 ∧
    rRxEl2Allowed.sys.currentEl = .el2 ∧
    rRxEl2Allowed.cpu.pc = 0x2004 ∧
    rRxEl2Allowed.cpu.getReg (x 0) = 0 ∧
    rCrTda.sys.currentEl = .el2 ∧
    rCrTda.cpu.pc = 0x800400 ∧
    rCrTda.sys.esrEl2 = esrForSysRegTrap .oseccrEl1 true (x 1) ∧
    rCrTda.sys.debug.oseccrEl1 = 0 ∧
    rCrTdccAllowed.sys.currentEl = .el1 ∧
    rCrTdccAllowed.cpu.pc = 0x2004 ∧
    rCrTdccAllowed.cpu.getReg (x 0) = 0 ∧
    rCrEl3Tda.sys.currentEl = .el3 ∧
    rCrEl3Tda.cpu.pc = 0x600400 ∧
    rCrEl3Tda.sys.esrEl3 = esrForSysRegTrap .oseccrEl1 false (x 0) ∧
    rCrFgtRead.sys.currentEl = .el2 ∧
    rCrFgtRead.cpu.pc = 0x800400 ∧
    rCrFgtRead.sys.esrEl2 = esrForSysRegTrap .oseccrEl1 false (x 0) ∧
    rCrFgtWrite.sys.currentEl = .el2 ∧
    rCrFgtWrite.cpu.pc = 0x800400 ∧
    rCrFgtWrite.sys.esrEl2 = esrForSysRegTrap .oseccrEl1 true (x 1) ∧
    rCrFgtWrite.sys.debug.oseccrEl1 = 0 ∧
    rCrFgtOff.sys.currentEl = .el1 ∧
    rCrFgtOff.cpu.pc = 0x2004 ∧
    rCrFgtWrongBit.sys.currentEl = .el1 ∧
    rCrFgtWrongBit.cpu.pc = 0x2004 ∧
    rRxFgt.sys.currentEl = .el1 ∧
    rRxFgt.cpu.pc = 0x2004 ∧
    rCrReadOk.cpu.pc = 0x2004 ∧
    rCrReadOk.cpu.getReg (x 0) = 0x55667788 := by
  native_decide
