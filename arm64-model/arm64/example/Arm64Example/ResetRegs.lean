-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Reset management and reset vector base registers RMR_EL1/2/3 and
    RVBAR_EL1/2/3: encodings, highest-EL=EL3 presence rules, RMR_EL3 RR
    bit storage with RAO/WI AA64 bit, read-only RVBAR_EL3 address, and
    UNDEFINED behavior for absent registers and unarchitected writes. -/

def rstState (el : ExceptionLevel) (w : UInt32) (x1 : UInt64 := 0)
    (rmr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := (Memory.zero.write32 0x2000 w).write32
               0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             mte := { rmrEl3 := rmr },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def rstRunWord (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem reset_mgmt_encodings_and_values :
    rmrEl3RrBit = 2 ∧ rmrEl3Aa64Bit = 1 ∧ rvbarEl3ResetAddress = 0 ∧
    encode (.mrs (x 0) .rmrEl1) = 0xD538C040 ∧
    encode (.mrs (x 0) .rmrEl2) = 0xD53CC040 ∧
    encode (.mrs (x 0) .rmrEl3) = 0xD53EC040 ∧
    encode (.mrs (x 0) .rvbarEl1) = 0xD538C020 ∧
    encode (.mrs (x 0) .rvbarEl2) = 0xD53CC020 ∧
    encode (.mrs (x 0) .rvbarEl3) = 0xD53EC020 ∧
    decode? 0xD538C040 = some (.mrs (x 0) .rmrEl1) ∧
    decode? 0xD53CC040 = some (.mrs (x 0) .rmrEl2) ∧
    decode? 0xD53EC040 = some (.mrs (x 0) .rmrEl3) ∧
    decode? 0xD538C020 = some (.mrs (x 0) .rvbarEl1) ∧
    decode? 0xD53CC020 = some (.mrs (x 0) .rvbarEl2) ∧
    decode? 0xD53EC020 = some (.mrs (x 0) .rvbarEl3) ∧
    sysRegClass .rmrEl1 = .el1 ∧ sysRegClass .rmrEl2 = .el2 ∧
    sysRegClass .rmrEl3 = .el3 ∧ sysRegClass .rvbarEl1 = .el1 ∧
    sysRegClass .rvbarEl2 = .el2 ∧ sysRegClass .rvbarEl3 = .el3 ∧
    readSysReg ({} : MachineState) .rmrEl3 = 1 ∧
    readSysReg (writeSysReg ({} : MachineState) .rmrEl3 2) .rmrEl3 = 3 ∧
    readSysReg (writeSysReg ({} : MachineState) .rmrEl3 0) .rmrEl3 = 1 ∧
    readSysReg (writeSysReg ({} : MachineState) .rmrEl3
      0xFFFFFFFFFFFFFFFF) .rmrEl3 = 3 ∧
    readSysReg ({} : MachineState) .rvbarEl3 = 0 ∧
    readSysReg (writeSysReg ({} : MachineState) .rvbarEl3 0x1000)
      .rvbarEl3 = 0 := by
  native_decide

theorem reset_mgmt_el3_execution :
    let rdRmr := encode (.mrs (x 0) .rmrEl3)
    let wrRmr := encode (.msr .rmrEl3 (x 1))
    let rdRvb := encode (.mrs (x 0) .rvbarEl3)
    let wrRvb := encode (.msr .rvbarEl3 (x 1))
    let rInit := rstRunWord (rstState .el3 rdRmr)
    let rWr2 := rstRunWord (rstState .el3 wrRmr 2)
    let rWr3 := rstRunWord (rstState .el3 wrRmr 3)
    let rRdStored := rstRunWord (rstState .el3 rdRmr 0 2)
    let rRvb := rstRunWord (rstState .el3 rdRvb)
    let rRvbWr := rstRunWord (rstState .el3 wrRvb 0x1000)
    rInit.sys.currentEl = .el3 ∧ rInit.cpu.pc = 0x2004 ∧
    rInit.cpu.getReg (x 0) = 1 ∧
    rWr2.sys.currentEl = .el3 ∧ rWr2.cpu.pc = 0x2004 ∧
    rWr2.sys.mte.rmrEl3 = 2 ∧
    rWr3.sys.mte.rmrEl3 = 2 ∧
    rRdStored.cpu.getReg (x 0) = 3 ∧
    rRvb.sys.currentEl = .el3 ∧ rRvb.cpu.pc = 0x2004 ∧
    rRvb.cpu.getReg (x 0) = 0 ∧
    rRvbWr.sys.currentEl = .el3 ∧ rRvbWr.cpu.pc = 0x600200 ∧
    rRvbWr.sys.esrEl3 = esrForUndefinedInstruction := by
  native_decide

theorem reset_mgmt_undefined_absent_registers :
    let rdRmr1 := encode (.mrs (x 0) .rmrEl1)
    let rdRmr2 := encode (.mrs (x 0) .rmrEl2)
    let rdRvb1 := encode (.mrs (x 0) .rvbarEl1)
    let rdRvb2 := encode (.mrs (x 0) .rvbarEl2)
    let rdRmr3 := encode (.mrs (x 0) .rmrEl3)
    let rdRvb3 := encode (.mrs (x 0) .rvbarEl3)
    let rRmr1El0 := rstRunWord (rstState .el0 rdRmr1)
    let rRmr1El1 := rstRunWord (rstState .el1 rdRmr1)
    let rRmr1El2 := rstRunWord (rstState .el2 rdRmr1)
    let rRmr1El3 := rstRunWord (rstState .el3 rdRmr1)
    let rRmr2El2 := rstRunWord (rstState .el2 rdRmr2)
    let rRvb1El1 := rstRunWord (rstState .el1 rdRvb1)
    let rRvb2El2 := rstRunWord (rstState .el2 rdRvb2)
    let rRmr3El1 := rstRunWord (rstState .el1 rdRmr3)
    let rRmr3El2 := rstRunWord (rstState .el2 rdRmr3)
    let rRmr3El0 := rstRunWord (rstState .el0 rdRmr3)
    let rRvb3El1 := rstRunWord (rstState .el1 rdRvb3)
    let rRvb3El2 := rstRunWord (rstState .el2 rdRvb3)
    rRmr1El0.sys.currentEl = .el1 ∧ rRmr1El0.cpu.pc = 0x400400 ∧
    rRmr1El0.sys.esrEl1 = esrForUndefinedInstruction ∧
    rRmr1El1.sys.currentEl = .el1 ∧ rRmr1El1.cpu.pc = 0x400200 ∧
    rRmr1El1.sys.esrEl1 = esrForUndefinedInstruction ∧
    rRmr1El2.sys.currentEl = .el2 ∧ rRmr1El2.cpu.pc = 0x800200 ∧
    rRmr1El2.sys.esrEl2 = esrForUndefinedInstruction ∧
    rRmr1El3.sys.currentEl = .el3 ∧ rRmr1El3.cpu.pc = 0x600200 ∧
    rRmr1El3.sys.esrEl3 = esrForUndefinedInstruction ∧
    rRmr2El2.sys.currentEl = .el2 ∧ rRmr2El2.cpu.pc = 0x800200 ∧
    rRmr2El2.sys.esrEl2 = esrForUndefinedInstruction ∧
    rRvb1El1.sys.currentEl = .el1 ∧ rRvb1El1.cpu.pc = 0x400200 ∧
    rRvb1El1.sys.esrEl1 = esrForUndefinedInstruction ∧
    rRvb2El2.sys.currentEl = .el2 ∧ rRvb2El2.cpu.pc = 0x800200 ∧
    rRvb2El2.sys.esrEl2 = esrForUndefinedInstruction ∧
    rRmr3El1.sys.currentEl = .el1 ∧ rRmr3El1.cpu.pc = 0x400200 ∧
    rRmr3El1.sys.esrEl1 = esrForUndefinedInstruction ∧
    rRmr3El2.sys.currentEl = .el2 ∧ rRmr3El2.cpu.pc = 0x800200 ∧
    rRmr3El2.sys.esrEl2 = esrForUndefinedInstruction ∧
    rRmr3El0.sys.currentEl = .el1 ∧ rRmr3El0.cpu.pc = 0x400400 ∧
    rRmr3El0.sys.esrEl1 = esrForUndefinedInstruction ∧
    rRvb3El1.sys.currentEl = .el1 ∧ rRvb3El1.cpu.pc = 0x400200 ∧
    rRvb3El1.sys.esrEl1 = esrForUndefinedInstruction ∧
    rRvb3El2.sys.currentEl = .el2 ∧ rRvb3El2.cpu.pc = 0x800200 ∧
    rRvb3El2.sys.esrEl2 = esrForUndefinedInstruction := by
  native_decide
