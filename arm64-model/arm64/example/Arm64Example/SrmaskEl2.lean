-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_SRMASK EL2 control mask registers SCTLRMASK_EL2, ACTLRMASK_EL2,
    CPTRMASK_EL2, SCTLR2MASK_EL2, TCRMASK_EL2 and TCR2MASK_EL2:
    encodings/decoding, full-width storage, EL0/EL1 undefined and NVx
    trap behavior, SCR_EL3.SRMASKEn gating of EL2 access to EL3, EL2
    self-lock write UNDEFINED once the mask is nonzero, and EL3 access. -/

def srmRunWord (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def srmState (el : ExceptionLevel) (instr : Instr) (x1 : UInt64 := 0)
    (scr : UInt64 := 0) (hcr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := (Memory.zero.write32 0x2000 (encode instr)).write32
               0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             scrEl3 := scr, hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem srmask_el2_encodings_classes_and_storage :
    encode (.mrs (x 0) .sctlrMaskEl2) = 0xD53C1400 ∧
    encode (.mrs (x 0) .actlrMaskEl2) = 0xD53C1420 ∧
    encode (.mrs (x 0) .cptrMaskEl2) = 0xD53C1440 ∧
    encode (.mrs (x 0) .sctlr2MaskEl2) = 0xD53C1460 ∧
    encode (.mrs (x 0) .tcrMaskEl2) = 0xD53C2740 ∧
    encode (.mrs (x 0) .tcr2MaskEl2) = 0xD53C2760 ∧
    decode? 0xD53C1400 = some (.mrs (x 0) .sctlrMaskEl2) ∧
    decode? 0xD53C1420 = some (.mrs (x 0) .actlrMaskEl2) ∧
    decode? 0xD53C1440 = some (.mrs (x 0) .cptrMaskEl2) ∧
    decode? 0xD53C1460 = some (.mrs (x 0) .sctlr2MaskEl2) ∧
    decode? 0xD53C2740 = some (.mrs (x 0) .tcrMaskEl2) ∧
    decode? 0xD53C2760 = some (.mrs (x 0) .tcr2MaskEl2) ∧
    sysRegClass .sctlrMaskEl2 = .el2 ∧
    sysRegClass .actlrMaskEl2 = .el2 ∧
    sysRegClass .cptrMaskEl2 = .el2 ∧
    sysRegClass .sctlr2MaskEl2 = .el2 ∧
    sysRegClass .tcrMaskEl2 = .el2 ∧
    sysRegClass .tcr2MaskEl2 = .el2 ∧
    readSysReg (writeSysReg ({} : MachineState) .sctlrMaskEl2 0x11)
      .sctlrMaskEl2 = 0x11 ∧
    readSysReg (writeSysReg ({} : MachineState) .actlrMaskEl2 0x22)
      .actlrMaskEl2 = 0x22 ∧
    readSysReg (writeSysReg ({} : MachineState) .cptrMaskEl2
      0xFFFF0000) .cptrMaskEl2 = 0xFFFF0000 ∧
    readSysReg (writeSysReg ({} : MachineState) .sctlr2MaskEl2 0x44)
      .sctlr2MaskEl2 = 0x44 ∧
    readSysReg (writeSysReg ({} : MachineState) .tcrMaskEl2 0x55)
      .tcrMaskEl2 = 0x55 ∧
    readSysReg (writeSysReg ({} : MachineState) .tcr2MaskEl2 0x66)
      .tcr2MaskEl2 = 0x66 := by
  native_decide

theorem srmask_el2_access_traps_and_self_lock :
        let rEl0 := srmRunWord (srmState .el0 (.mrs (x 0) .cptrMaskEl2))
    let rEl1NoNv := srmRunWord (srmState .el1 (.mrs (x 0) .cptrMaskEl2))
    let rEl1Nv := srmRunWord (srmState .el1 (.msr .cptrMaskEl2 (x 1)) 0x55
      (hcr := hcrNvBit))
    let rEl2Off := srmRunWord (srmState .el2 (.mrs (x 0) .cptrMaskEl2))
    let rEl2OnW := srmRunWord (srmState .el2 (.msr .cptrMaskEl2 (x 1)) 0xFFFF0000
      (scr := scrSrmaskenBit))
    let rEl2Read := srmRunWord (writeSysReg
      (srmState .el2 (.mrs (x 0) .cptrMaskEl2) (scr := scrSrmaskenBit)) .cptrMaskEl2
      0xFFFF0000)
    let rEl2SelfLock := srmRunWord (writeSysReg
      (srmState .el2 (.msr .cptrMaskEl2 (x 1)) 0x1234 (scr := scrSrmaskenBit))
      .cptrMaskEl2 0xFFFF0000)
    let rEl3Off := srmRunWord (srmState .el3 (.mrs (x 0) .cptrMaskEl2))
    let rEl3W := srmRunWord (srmState .el3 (.msr .cptrMaskEl2 (x 1)) 0x12345678)
    let mEl3Over := srmState .el3 (.msr .cptrMaskEl2 (x 1)) 0xFFFF0000
    let mEl3Over := { mEl3Over with sys := { mEl3Over.sys with
      fgt2 := { mEl3Over.sys.fgt2 with cptrMaskEl2 := 0x1111 } } }
    let rEl3Overwrite := srmRunWord mEl3Over
    let rTcr2El2W := srmRunWord (srmState .el2
      (.msr .tcr2MaskEl2 (x 1)) 0x77 (scr := scrSrmaskenBit))
    rEl0.sys.currentEl = .el1 ∧ rEl0.cpu.pc = 0x400400 ∧
    rEl0.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1NoNv.sys.currentEl = .el1 ∧ rEl1NoNv.cpu.pc = 0x400200 ∧
    rEl1NoNv.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1Nv.sys.currentEl = .el2 ∧ rEl1Nv.cpu.pc = 0x800400 ∧
    rEl1Nv.sys.esrEl2 = esrForSysRegTrap .cptrMaskEl2 true (x 1) ∧
    rEl2Off.sys.currentEl = .el3 ∧ rEl2Off.cpu.pc = 0x600400 ∧
    rEl2Off.sys.esrEl3 = esrForSysRegTrap .cptrMaskEl2 false (x 0) ∧
    rEl2OnW.sys.currentEl = .el2 ∧ rEl2OnW.cpu.pc = 0x2004 ∧
    rEl2OnW.sys.fgt2.cptrMaskEl2 = 0xFFFF0000 ∧
    rEl2Read.sys.currentEl = .el2 ∧ rEl2Read.cpu.pc = 0x2004 ∧
    rEl2Read.cpu.getReg (x 0) = 0xFFFF0000 ∧
    rEl2SelfLock.sys.currentEl = .el2 ∧
    rEl2SelfLock.cpu.pc = 0x800200 ∧
    rEl2SelfLock.sys.esrEl2 = esrForUndefinedInstruction ∧
    rEl2SelfLock.sys.fgt2.cptrMaskEl2 = 0xFFFF0000 ∧
    rEl3Off.sys.currentEl = .el3 ∧ rEl3Off.cpu.pc = 0x2004 ∧
    rEl3W.sys.currentEl = .el3 ∧ rEl3W.cpu.pc = 0x2004 ∧
    rEl3W.sys.fgt2.cptrMaskEl2 = 0x12345678 ∧
    rEl3Overwrite.sys.currentEl = .el3 ∧
    rEl3Overwrite.cpu.pc = 0x2004 ∧
    rEl3Overwrite.sys.fgt2.cptrMaskEl2 = 0xFFFF0000 ∧
    rTcr2El2W.sys.currentEl = .el2 ∧
    rTcr2El2W.sys.fgt2.tcr2MaskEl2 = 0x77 := by
  native_decide
