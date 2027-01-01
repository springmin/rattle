-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! CNTPS_CTL_EL1/CNTPS_CVAL_EL1/CNTPS_TVAL_EL1 secure EL1 physical timer:
    encodings/decoding, Secure-state and SCR_EL3.{ST,EEL2} access gating,
    EL0/EL2/non-Secure undefined behavior, CVAL/TVAL/CTL storage and
    ISTATUS, signed 32-bit TVAL writes, timer pending condition and PPI 29
    interrupt raising. -/

def stRunWord (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def stState (el : ExceptionLevel) (instr : Instr) (x1 : UInt64 := 0)
    (scr : UInt64 := 0) (security : SecurityState := .secure)
    (cntpct : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := (Memory.zero.write32 0x2000 (encode instr)).write32
               0x2004 (encode .nop) }
    timer := { cntpct := cntpct }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             scrEl3 := scr, security := security,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem cntps_encodings_classes_and_storage :
    encode (.mrs (x 0) .cntpsCtlEl1) = 0xD53FE220 ∧
    encode (.mrs (x 0) .cntpsCvalEl1) = 0xD53FE240 ∧
    encode (.mrs (x 0) .cntpsTvalEl1) = 0xD53FE200 ∧
    decode? 0xD53FE220 = some (.mrs (x 0) .cntpsCtlEl1) ∧
    decode? 0xD53FE240 = some (.mrs (x 0) .cntpsCvalEl1) ∧
    decode? 0xD53FE200 = some (.mrs (x 0) .cntpsTvalEl1) ∧
    sysRegClass .cntpsCtlEl1 = .el1 ∧
    sysRegClass .cntpsCvalEl1 = .el1 ∧
    sysRegClass .cntpsTvalEl1 = .el1 ∧
    scrStBit = 0x800 ∧
    scrEel2Bit = 0x40000 ∧
    readSysReg (writeSysReg ({} : MachineState) .cntpsCvalEl1 0x1234)
      .cntpsCvalEl1 = 0x1234 ∧
    readSysReg (writeSysReg ({} : MachineState) .cntpsCtlEl1 1)
      .cntpsCtlEl1 = 5 ∧
    (writeSysReg ({} : MachineState) .cntpsTvalEl1
      ((0xFFFFFFFFFFFFFFFF : UInt64))).sptimer.cntpCval =
      0xFFFFFFFFFFFFFFFF ∧
    (readSysReg (writeSysReg (stState .el3 .nop (cntpct := 0x100))
      .cntpsTvalEl1 0xFFFFFFFB) .cntpsTvalEl1) = 0xFFFFFFFB ∧
    (writeSysReg (stState .el3 .nop (cntpct := 0x100))
      .cntpsTvalEl1 0xFFFFFFFB).sptimer.cntpCval = 0xFB := by
  native_decide

theorem cntps_access_traps :
        let rEl0 := stRunWord (stState .el0 (.mrs (x 0) .cntpsCtlEl1))
    let rEl1Ns := stRunWord (stState .el1 (.mrs (x 0) .cntpsCtlEl1) 0 0 .nonSecure)
    let rEl1StOff := stRunWord (stState .el1 (.mrs (x 0) .cntpsCtlEl1) 0 0 .secure)
    let rEl1StOn := stRunWord (stState .el1 (.mrs (x 0) .cntpsCtlEl1) 0 scrStBit .secure)
    let rEl1Eel2 := stRunWord (stState .el1 (.mrs (x 0) .cntpsCtlEl1) 0 (scrStBit ||| scrEel2Bit)
      .secure)
    let rEl1Write := stRunWord (stState .el1 (.msr .cntpsCvalEl1 (x 1)) 0x55 scrStBit .secure)
    let rEl2 := stRunWord (stState .el2 (.mrs (x 0) .cntpsCtlEl1) 0 scrStBit .secure)
    let rEl3 := stRunWord (stState .el3 (.msr .cntpsCvalEl1 (x 1)) 0x77 0 .secure)
    rEl0.sys.currentEl = .el1 ∧ rEl0.cpu.pc = 0x400400 ∧
    rEl0.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1Ns.sys.currentEl = .el1 ∧ rEl1Ns.cpu.pc = 0x400200 ∧
    rEl1Ns.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1StOff.sys.currentEl = .el3 ∧ rEl1StOff.cpu.pc = 0x600400 ∧
    rEl1StOff.sys.esrEl3 = esrForSysRegTrap .cntpsCtlEl1 false (x 0) ∧
    rEl1StOn.sys.currentEl = .el1 ∧ rEl1StOn.cpu.pc = 0x2004 ∧
    rEl1Eel2.sys.currentEl = .el1 ∧ rEl1Eel2.cpu.pc = 0x400200 ∧
    rEl1Eel2.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1Write.sys.currentEl = .el1 ∧ rEl1Write.cpu.pc = 0x2004 ∧
    rEl1Write.sptimer.cntpCval = 0x55 ∧
    rEl2.sys.currentEl = .el2 ∧ rEl2.cpu.pc = 0x800200 ∧
    rEl2.sys.esrEl2 = esrForUndefinedInstruction ∧
    rEl3.sys.currentEl = .el3 ∧ rEl3.cpu.pc = 0x2004 ∧
    rEl3.sptimer.cntpCval = 0x77 := by
  native_decide

theorem cntps_timer_condition_istatus_and_ppi29 :
    let m0 := stState .el3 .nop 0 0 .secure 0x100
    let m1 := writeSysReg (writeSysReg m0 .cntpsCvalEl1 0x105)
      .cntpsCtlEl1 1
    let p0 := securePhysicalTimerPending m1
    let m2 := tickAndService m1 5
    let p2 := securePhysicalTimerPending m2
    let ctlAt2 := readSysReg m2 .cntpsCtlEl1
    let mMasked := writeSysReg (writeSysReg m0 .cntpsCvalEl1 0x100)
      .cntpsCtlEl1 3
    let pMasked := securePhysicalTimerPending mMasked
    let mFired := tickAndService (writeSysReg
      (writeSysReg m0 .cntpsCvalEl1 0x100) .cntpsCtlEl1 1) 1
    let mDisabled := writeSysReg m1 .cntpsCtlEl1 0
    p0 = false ∧
    m2.timer.cntpct = 0x105 ∧
    p2 = true ∧
    ctlAt2 = 5 ∧
    pMasked = false ∧
    securePhysicalTimerPending mFired = true ∧
    (mFired.gic.pending &&& gicBit 29) ≠ 0 ∧
    securePhysicalTimerPending mDisabled = false := by
  native_decide
