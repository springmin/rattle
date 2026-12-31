-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! OS Double Lock and debug control fields: OSLSR_EL1.OSLM implemented
    bits, OSDLR_EL1.DLK and DBGPRCR_EL1.CORENPDRQ writable masks,
    DoubleLockStatus() predicate, and suppression of self-hosted breakpoint and
    software-step debug exceptions while the double lock is active. -/

def odlCtrl (typ priv bas : UInt64) : UInt64 :=
  (1 : UInt64) ||| (priv <<< 1) ||| (typ <<< 3) ||| (bas <<< 5)

def odlMachine (w : UInt32) (osdlr dbgprcr mdscr : UInt64) : MachineState :=
  { cpu := { pc := 0x2000
             mem := (Memory.zero.write32 0x2000 w).write32 0x2004 (encode .nop) }
    sys := { currentEl := .el1, pstate := { el := .el1, spSel := true, i := true },
             osdlrEl1 := osdlr, dbgprcrEl1 := dbgprcr, mdscrEl1 := mdscr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def odlRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem os_double_lock_fields_and_masks :
    oslsrOslmValue = 8 ∧
    osdlrDlkBit = 1 ∧
    dbgprcrCorenpdrqBit = 1 ∧
    oslsrOsLockBit = 2 ∧
    let m0 := odlMachine 0 0 0 0
    let mOdlr := writeSysReg m0 .osdlrEl1 7
    let mPrcr := writeSysReg m0 .dbgprcrEl1 0x1235
    let mLock := writeSysReg m0 .oslarEl1 0xFFFFFFFF
    let mUnlock := writeSysReg mLock .oslarEl1 0
    readSysReg mOdlr .osdlrEl1 = 1 ∧
    readSysReg mPrcr .dbgprcrEl1 = 1 ∧
    readSysReg m0 .osdlrEl1 = 0 ∧
    readSysReg m0 .dbgprcrEl1 = 0 ∧
    readSysReg m0 .oslsrEl1 = 8 ∧
    readSysReg mLock .oslsrEl1 = 0xA ∧
    readSysReg mUnlock .oslsrEl1 = 8 ∧
    readSysReg mLock .oslarEl1 = 1 ∧
    readSysReg (writeSysReg mOdlr .dbgprcrEl1 0x1235) .dbgprcrEl1 = 1 ∧
    (writeSysReg m0 .osdlrEl1 0xFFFFFFFF).sys.osdlrEl1 = 1 ∧
    (writeSysReg m0 .dbgprcrEl1 0xFFFFFFFF).sys.dbgprcrEl1 = 1 := by
  native_decide

theorem os_double_lock_status_predicate :
    let mk (osdlr dbgprcr : UInt64) (halted : Bool := false) : MachineState :=
      { cpu := { halted := halted }
        sys := { osdlrEl1 := osdlr, dbgprcrEl1 := dbgprcr } }
    dbgDoubleLocked (mk 0 0) = false ∧
    dbgDoubleLocked (mk 0 1) = false ∧
    dbgDoubleLocked (mk 1 1) = false ∧
    dbgDoubleLocked (mk 1 0) = true ∧
    dbgDoubleLocked (mk 1 0 true) = false ∧
    dbgOsLocked (mk 1 0) = false ∧
    let locked := writeSysReg (mk 1 0) .oslarEl1 1
    dbgOsLocked locked = true ∧
    dbgDoubleLocked locked = true ∧
    readSysReg locked .oslsrEl1 = 0xA := by
  native_decide

theorem os_double_lock_suppresses_breakpoint_and_step :
    let movz := encode (.movz (x 2) 0x55 0)
    let mBp := writeSysReg
      (writeSysReg (odlMachine movz 0 0 (dbgMdscrMdeBit ||| dbgMdscrKdeBit))
        (.dbgbvr 0) 0x2000) (.dbgbcr 0) (odlCtrl 0 1 0xF)
    let mBpDl := { mBp with sys := { mBp.sys with osdlrEl1 := 1, dbgprcrEl1 := 0 } }
    let mBpDlPrcrOn := { mBpDl with sys := { mBpDl.sys with dbgprcrEl1 := 1 } }
    let rBpDl := odlRun mBpDl
    let rBpDlPrcrOn := odlRun mBpDlPrcrOn
    let mStep := odlMachine movz 0 0
      (dbgMdscrMdeBit ||| dbgMdscrKdeBit ||| dbgMdscrSsBit)
    let mStepDl := { mStep with sys := { mStep.sys with osdlrEl1 := 1, dbgprcrEl1 := 0 } }
    let mStepDlPrcrOn := { mStepDl with sys := { mStepDl.sys with dbgprcrEl1 := 1 } }
    let rStepDl := odlRun mStepDl
    let rStepDlPrcrOn := odlRun mStepDlPrcrOn
    rBpDl.sys.currentEl = .el1 ∧
    rBpDl.cpu.pc = 0x2004 ∧
    rBpDl.cpu.getReg (x 2) = 0x55 ∧
    rBpDl.sys.elrEl1 = 0 ∧
    rBpDlPrcrOn.sys.currentEl = .el1 ∧
    rBpDlPrcrOn.cpu.pc = 0x400200 ∧
    rBpDlPrcrOn.sys.elrEl1 = 0x2000 ∧
    rBpDlPrcrOn.sys.esrEl1 = esrForHwBreakpoint true ∧
    rBpDlPrcrOn.cpu.getReg (x 2) = 0 ∧
    rStepDl.sys.currentEl = .el1 ∧
    rStepDl.cpu.pc = 0x2004 ∧
    rStepDl.cpu.getReg (x 2) = 0x55 ∧
    (rStepDl.sys.mdscrEl1 &&& dbgMdscrSsBit) = dbgMdscrSsBit ∧
    rStepDl.sys.elrEl1 = 0 ∧
    rStepDlPrcrOn.sys.currentEl = .el1 ∧
    rStepDlPrcrOn.cpu.pc = 0x400200 ∧
    rStepDlPrcrOn.sys.elrEl1 = 0x2004 ∧
    rStepDlPrcrOn.sys.esrEl1 = esrForSoftwareStep true ∧
    (rStepDlPrcrOn.sys.mdscrEl1 &&& dbgMdscrSsBit) = 0 ∧
    rStepDlPrcrOn.cpu.getReg (x 2) = 0x55 := by
  native_decide
