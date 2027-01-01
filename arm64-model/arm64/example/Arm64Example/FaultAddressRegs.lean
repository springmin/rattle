-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_PFAR physical fault address registers MFAR_EL3 and PFAR_EL2:
    encodings/decoding, full-width storage, EL0/EL1 undefined and
    EffectiveHCR_EL2.NVx trap behavior, PFAR_EL3-only access and
    SCR_EL3.PFAREn gating of EL2 PFAR_EL2 access to EL3. -/

def farRunWord (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def farState (el : ExceptionLevel) (instr : Instr) (x1 : UInt64 := 0)
    (scr : UInt64 := 0) (hcr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := (Memory.zero.write32 0x2000 (encode instr)).write32
               0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             scrEl3 := scr, hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem fault_address_encodings_and_storage :
    encode (.mrs (x 0) .mfarEl3) = 0xD53E60A0 ∧
    encode (.mrs (x 0) .pfarEl2) = 0xD53C60A0 ∧
    decode? 0xD53E60A0 = some (.mrs (x 0) .mfarEl3) ∧
    decode? 0xD53C60A0 = some (.mrs (x 0) .pfarEl2) ∧
    sysRegClass .mfarEl3 = .el3 ∧
    sysRegClass .pfarEl2 = .el2 ∧
    readSysReg (writeSysReg ({} : MachineState) .mfarEl3
      0x4000F00012345000) .mfarEl3 = 0x4000F00012345000 ∧
    readSysReg (writeSysReg ({} : MachineState) .pfarEl2
      0x0000F00012345000) .pfarEl2 = 0x0000F00012345000 := by
  native_decide

theorem fault_address_access_traps_and_pfaren :
    let rMfar0 := farRunWord (farState .el0 (.mrs (x 0) .mfarEl3))
    let rMfar1 := farRunWord (farState .el1 (.mrs (x 0) .mfarEl3))
    let rMfar2 := farRunWord (farState .el2 (.mrs (x 0) .mfarEl3))
    let rMfar3W := farRunWord (farState .el3 (.msr .mfarEl3 (x 1))
      0x4000F00012345000)
    let rMfar3R := farRunWord (farState .el3 (.mrs (x 0) .mfarEl3))
    let rPfar0 := farRunWord (farState .el0 (.mrs (x 0) .pfarEl2))
    let rPfar1NoNv := farRunWord (farState .el1 (.mrs (x 0) .pfarEl2))
    let rPfar1Nv := farRunWord (farState .el1 (.msr .pfarEl2 (x 1))
      0x1234 (hcr := hcrNvBit))
    let rPfar2Off := farRunWord (farState .el2 (.mrs (x 0) .pfarEl2))
    let rPfar2On := farRunWord (farState .el2 (.mrs (x 0) .pfarEl2)
      (scr := scrPfarenBit))
    let rPfar2OnW := farRunWord
      (writeSysReg (farState .el2 (.mrs (x 0) .pfarEl2) 0
        (scr := scrPfarenBit)) .pfarEl2 0x0000F00012345000)
    let rPfar3Off := farRunWord (farState .el3 (.mrs (x 0) .pfarEl2))
    rMfar0.sys.currentEl = .el1 ∧ rMfar0.cpu.pc = 0x400400 ∧
    rMfar0.sys.esrEl1 = esrForUndefinedInstruction ∧
    rMfar1.sys.currentEl = .el1 ∧ rMfar1.cpu.pc = 0x400200 ∧
    rMfar1.sys.esrEl1 = esrForUndefinedInstruction ∧
    rMfar2.sys.currentEl = .el2 ∧ rMfar2.cpu.pc = 0x800200 ∧
    rMfar2.sys.esrEl2 = esrForUndefinedInstruction ∧
    rMfar3W.sys.currentEl = .el3 ∧ rMfar3W.cpu.pc = 0x2004 ∧
    rMfar3W.sys.fgt2.mfarEl3 = 0x4000F00012345000 ∧
    rMfar3R.sys.currentEl = .el3 ∧ rMfar3R.cpu.pc = 0x2004 ∧
    rPfar0.sys.currentEl = .el1 ∧ rPfar0.cpu.pc = 0x400400 ∧
    rPfar0.sys.esrEl1 = esrForUndefinedInstruction ∧
    rPfar1NoNv.sys.currentEl = .el1 ∧ rPfar1NoNv.cpu.pc = 0x400200 ∧
    rPfar1NoNv.sys.esrEl1 = esrForUndefinedInstruction ∧
    rPfar1Nv.sys.currentEl = .el2 ∧ rPfar1Nv.cpu.pc = 0x800400 ∧
    rPfar1Nv.sys.esrEl2 = esrForSysRegTrap .pfarEl2 true (x 1) ∧
    rPfar2Off.sys.currentEl = .el3 ∧ rPfar2Off.cpu.pc = 0x600400 ∧
    rPfar2Off.sys.esrEl3 = esrForSysRegTrap .pfarEl2 false (x 0) ∧
    rPfar2On.sys.currentEl = .el2 ∧ rPfar2On.cpu.pc = 0x2004 ∧
    rPfar2OnW.sys.currentEl = .el2 ∧ rPfar2OnW.cpu.pc = 0x2004 ∧
    rPfar2OnW.cpu.getReg (x 0) = 0x0000F00012345000 ∧
    rPfar3Off.sys.currentEl = .el3 ∧ rPfar3Off.cpu.pc = 0x2004 ∧
    rPfar3Off.cpu.getReg (x 0) = 0 := by
  native_decide
