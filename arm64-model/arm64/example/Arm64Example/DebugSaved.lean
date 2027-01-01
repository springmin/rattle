-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Debug-state registers DLR_EL0 and DSPSR_EL0: encodings, read-only
    storage, Halted()/cpu.halted gating with UNDEFINED in non-debug state,
    full-width DLR storage, DSPSR writable-field mask, and direct
    trapSysRegAccess checks across exception levels. -/

def dbgSavedState (el : ExceptionLevel) (instr : Instr) (x1 : UInt64 := 0)
    (halted : Bool := false) (dlr dspsr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000, halted := halted
             regs := RegFile.zero.set (x 1) x1
             mem := (Memory.zero.write32 0x2000 (encode instr)).write32
               0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             mte := { dlrEl0 := dlr, dspsrEl0 := dspsr },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def dbgSavedRunWord (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem debug_saved_encodings_and_storage :
    dspsrWritableMask = 0x5FBF03FDF ∧
    encode (.mrs (x 0) .dlrEl0) = 0xD53B4520 ∧
    encode (.msr .dlrEl0 (x 1)) = 0xD51B4521 ∧
    encode (.mrs (x 0) .dspsrEl0) = 0xD53B4500 ∧
    encode (.msr .dspsrEl0 (x 1)) = 0xD51B4501 ∧
    decode? 0xD53B4520 = some (.mrs (x 0) .dlrEl0) ∧
    decode? 0xD53B4500 = some (.mrs (x 0) .dspsrEl0) ∧
    decode? 0xD51B4521 = some (.msr .dlrEl0 (x 1)) ∧
    decode? 0xD51B4501 = some (.msr .dspsrEl0 (x 1)) ∧
    sysRegClass .dlrEl0 = .el0 ∧
    sysRegClass .dspsrEl0 = .el0 ∧
    isDebugSavedReg .dlrEl0 = true ∧
    isDebugSavedReg .dspsrEl0 = true ∧
    debugSavedUndefinedAccess (dbgSavedState .el1 .nop (halted := false)) .dlrEl0 = true ∧
    debugSavedUndefinedAccess (dbgSavedState .el1 .nop (halted := true)) .dlrEl0 = false ∧
    readSysReg (dbgSavedState .el0 .nop (halted := true) (dlr := 0x1122334455667788) (dspsr := 0x55))
      .dlrEl0 = 0x1122334455667788 ∧
    readSysReg (dbgSavedState .el0 .nop (halted := true) (dspsr := 0xFFFFFFFFFFFFFFFF))
      .dspsrEl0 = 0x5FBF03FDF ∧
    readSysReg (writeSysReg (dbgSavedState .el0 .nop (halted := true)) .dlrEl0
      0xFFFFFFFFFFFFFFFF) .dlrEl0 = 0xFFFFFFFFFFFFFFFF ∧
    readSysReg (writeSysReg (dbgSavedState .el0 .nop (halted := true)) .dspsrEl0
      0xFFFFFFFFFFFFFFFF) .dspsrEl0 = 0x5FBF03FDF ∧
    readSysReg (writeSysReg (dbgSavedState .el0 .nop (halted := true)) .dspsrEl0 0x40)
      .dspsrEl0 = 0x40 ∧
    trapSysRegAccess (dbgSavedState .el0 .nop (halted := true)) ({} : State)
      .dlrEl0 false (x 0) = none ∧
    trapSysRegAccess (dbgSavedState .el0 .nop (halted := true)) ({} : State)
      .dspsrEl0 true (x 1) = none ∧
    (trapSysRegAccess (dbgSavedState .el0 .nop (halted := false)) ({} : State)
      .dlrEl0 false (x 0)).isSome = true ∧
    (trapSysRegAccess (dbgSavedState .el1 .nop (halted := false)) ({} : State)
      .dspsrEl0 true (x 1)).isSome = true := by
  native_decide

theorem debug_saved_nonhalted_undefined :
    let rEl1 := dbgSavedRunWord (dbgSavedState .el1 (.mrs (x 0) .dlrEl0))
    let rEl0 := dbgSavedRunWord (dbgSavedState .el0 (.mrs (x 0) .dlrEl0))
    let rEl2 := dbgSavedRunWord (dbgSavedState .el2 (.mrs (x 0) .dlrEl0))
    let rEl3 := dbgSavedRunWord (dbgSavedState .el3 (.mrs (x 0) .dlrEl0))
    let rEl1Wr := dbgSavedRunWord (dbgSavedState .el1
      (.msr .dspsrEl0 (x 1)) 0x55)
    let rEl0Wr := dbgSavedRunWord (dbgSavedState .el0
      (.msr .dspsrEl0 (x 1)) 0x55)
    rEl1.sys.currentEl = .el1 ∧ rEl1.cpu.pc = 0x400200 ∧
    rEl1.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl0.sys.currentEl = .el1 ∧ rEl0.cpu.pc = 0x400400 ∧
    rEl0.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl2.sys.currentEl = .el2 ∧ rEl2.cpu.pc = 0x800200 ∧
    rEl2.sys.esrEl2 = esrForUndefinedInstruction ∧
    rEl3.sys.currentEl = .el3 ∧ rEl3.cpu.pc = 0x600200 ∧
    rEl3.sys.esrEl3 = esrForUndefinedInstruction ∧
    rEl1Wr.sys.currentEl = .el1 ∧ rEl1Wr.cpu.pc = 0x400200 ∧
    rEl1Wr.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl0Wr.sys.currentEl = .el1 ∧ rEl0Wr.cpu.pc = 0x400400 ∧
    rEl0Wr.sys.esrEl1 = esrForUndefinedInstruction := by
  native_decide
