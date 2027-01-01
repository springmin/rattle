-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! ACTLR_EL2/ACTLR_EL3 and HPFAR_EL2: encodings/decoding, full-width
    storage, EL0/EL1 undefined and EffectiveHCR_EL2.NVx trap behavior for
    the EL2 registers, EL2/EL3 access, ACTLR_EL3 FGWTE3_EL3 bit 0 write
    trap, and ACTLR_EL3 read/other-bit non-trap behavior. -/

def ecrRunWord (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def ecrState (el : ExceptionLevel) (instr : Instr) (x1 : UInt64 := 0)
    (hcr : UInt64 := 0) (fgwte3 : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := (Memory.zero.write32 0x2000 (encode instr)).write32
               0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             hcrEl2 := hcr, fgwte3El3 := fgwte3,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem el2_control_encodings_constants_and_storage :
    actlrEl3Fgwte3Bit = 0 ∧
    encode (.mrs (x 0) .actlrEl2) = 0xD53C1020 ∧
    encode (.mrs (x 0) .actlrEl3) = 0xD53E1020 ∧
    encode (.mrs (x 0) .hpfarEl2) = 0xD53C6080 ∧
    decode? 0xD53C1020 = some (.mrs (x 0) .actlrEl2) ∧
    decode? 0xD53E1020 = some (.mrs (x 0) .actlrEl3) ∧
    decode? 0xD53C6080 = some (.mrs (x 0) .hpfarEl2) ∧
    sysRegClass .actlrEl2 = .el2 ∧
    sysRegClass .actlrEl3 = .el3 ∧
    sysRegClass .hpfarEl2 = .el2 ∧
    readSysReg (writeSysReg ({} : MachineState) .actlrEl2
      0x1122334455667788) .actlrEl2 = 0x1122334455667788 ∧
    readSysReg (writeSysReg ({} : MachineState) .actlrEl3
      0x1122334455667788) .actlrEl3 = 0x1122334455667788 ∧
    readSysReg (writeSysReg ({} : MachineState) .hpfarEl2
      0x000000AAAAAA0000) .hpfarEl2 = 0x000000AAAAAA0000 := by
  native_decide

theorem el2_control_access_traps_nv_and_fgwte3 :
    let rActlr0 := ecrRunWord (ecrState .el0 (.mrs (x 0) .actlrEl2))
    let rActlr1NoNv := ecrRunWord (ecrState .el1 (.mrs (x 0) .actlrEl2))
    let rActlr1Nv := ecrRunWord (ecrState .el1 (.mrs (x 0) .actlrEl2)
      (hcr := hcrNvBit))
    let rHpfar1Nv := ecrRunWord (ecrState .el1 (.msr .hpfarEl2 (x 1))
      0x1234 (hcr := hcrNvBit ||| hcrNv2Bit))
    let rHpfar2W := ecrRunWord (ecrState .el2 (.msr .hpfarEl2 (x 1))
      0x000000AAAAAA0000)
    let rActlr2Rd := ecrRunWord (ecrState .el2 (.mrs (x 0) .actlrEl2))
    let rActlr3Rd := ecrRunWord (ecrState .el3 (.mrs (x 0) .actlrEl3))
    let rActlr3W := ecrRunWord (ecrState .el3 (.msr .actlrEl3 (x 1))
      0x00000000000000FF)
    let rActlr3El1 := ecrRunWord (ecrState .el1 (.mrs (x 0) .actlrEl3))
    let rActlr3El2 := ecrRunWord (ecrState .el2 (.mrs (x 0) .actlrEl3))
    let rTrap0 := ecrRunWord (ecrState .el3 (.msr .actlrEl3 (x 1))
      0x55 (fgwte3 := (1 : UInt64) <<< 0))
    let rTrap1 := ecrRunWord (ecrState .el3 (.msr .actlrEl3 (x 1))
      0x55 (fgwte3 := (1 : UInt64) <<< 1))
    let rRdNoTrap := ecrRunWord (ecrState .el3 (.mrs (x 0) .actlrEl3)
      (fgwte3 := (1 : UInt64) <<< 0))
    let rActlr2El3W := ecrRunWord (ecrState .el3
      (.msr .actlrEl2 (x 1)) 0xAA)
    rActlr0.sys.currentEl = .el1 ∧ rActlr0.cpu.pc = 0x400400 ∧
    rActlr0.sys.esrEl1 = esrForUndefinedInstruction ∧
    rActlr1NoNv.sys.currentEl = .el1 ∧
    rActlr1NoNv.cpu.pc = 0x400200 ∧
    rActlr1NoNv.sys.esrEl1 = esrForUndefinedInstruction ∧
    rActlr1Nv.sys.currentEl = .el2 ∧ rActlr1Nv.cpu.pc = 0x800400 ∧
    rActlr1Nv.sys.esrEl2 = esrForSysRegTrap .actlrEl2 false (x 0) ∧
    rHpfar1Nv.sys.currentEl = .el2 ∧ rHpfar1Nv.cpu.pc = 0x800400 ∧
    rHpfar1Nv.sys.esrEl2 = esrForSysRegTrap .hpfarEl2 true (x 1) ∧
    rHpfar2W.sys.currentEl = .el2 ∧ rHpfar2W.cpu.pc = 0x2004 ∧
    rHpfar2W.sys.fgt2.hpfarEl2 = 0x000000AAAAAA0000 ∧
    rActlr2Rd.sys.currentEl = .el2 ∧ rActlr2Rd.cpu.pc = 0x2004 ∧
    rActlr3Rd.sys.currentEl = .el3 ∧ rActlr3Rd.cpu.pc = 0x2004 ∧
    rActlr3W.sys.currentEl = .el3 ∧ rActlr3W.cpu.pc = 0x2004 ∧
    rActlr3W.sys.fgt2.actlrEl3 = 0xFF ∧
    rActlr3El1.sys.currentEl = .el1 ∧
    rActlr3El1.cpu.pc = 0x400200 ∧
    rActlr3El1.sys.esrEl1 = esrForUndefinedInstruction ∧
    rActlr3El2.sys.currentEl = .el2 ∧
    rActlr3El2.cpu.pc = 0x800200 ∧
    rActlr3El2.sys.esrEl2 = esrForUndefinedInstruction ∧
    rTrap0.sys.currentEl = .el3 ∧ rTrap0.cpu.pc = 0x600400 ∧
    rTrap0.sys.esrEl3 = esrForSysRegTrap .actlrEl3 true (x 1) ∧
    rTrap0.sys.fgt2.actlrEl3 = 0 ∧
    rTrap1.sys.currentEl = .el3 ∧ rTrap1.cpu.pc = 0x2004 ∧
    rTrap1.sys.fgt2.actlrEl3 = 0x55 ∧
    rRdNoTrap.sys.currentEl = .el3 ∧ rRdNoTrap.cpu.pc = 0x2004 ∧
    rActlr2El3W.sys.currentEl = .el3 ∧
    rActlr2El3W.cpu.pc = 0x2004 ∧
    rActlr2El3W.sys.fgt2.actlrEl2 = 0xAA := by
  native_decide
