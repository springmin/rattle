-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_VHE TTBR1_EL2 translation table base register: encoding,
    full-width storage, EL0/EL1 undefined and EffectiveHCR_EL2.NVx trap
    behavior, EL2/EL3 direct access, and VHE EL2-host redirection of
    TTBR1_EL1 accesses to TTBR1_EL2. -/

def ttbrRunWord (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def ttbrState (el : ExceptionLevel) (instr : Instr) (x1 : UInt64 := 0)
    (hcr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := (Memory.zero.write32 0x2000 (encode instr)).write32
               0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem ttbr1_el2_encoding_storage_and_vhe_redirect :
    encode (.mrs (x 0) .ttbr1El2) = 0xD53C2020 ∧
    encode (.msr .ttbr1El2 (x 1)) = 0xD51C2021 ∧
    decode? 0xD53C2020 = some (.mrs (x 0) .ttbr1El2) ∧
    decode? 0xD51C2021 = some (.msr .ttbr1El2 (x 1)) ∧
    sysRegClass .ttbr1El2 = .el2 ∧
    readSysReg (writeSysReg ({} : MachineState) .ttbr1El2
      0x1122334455667788) .ttbr1El2 = 0x1122334455667788 ∧
    vheSysRegRedirect (ttbrState .el2 .nop (hcr := hcrE2hBit))
      .ttbr1El1 = .ttbr1El2 ∧
    vheSysRegRedirect (ttbrState .el2 .nop) .ttbr1El1 = .ttbr1El1 ∧
    (readSysReg (writeSysReg (ttbrState .el2 .nop (hcr := hcrE2hBit))
      .ttbr1El1 0x1234) .ttbr1El1) = 0x1234 ∧
    (readSysReg (writeSysReg (ttbrState .el2 .nop (hcr := hcrE2hBit))
      .ttbr1El1 0x1234) .ttbr1El2) = 0x1234 ∧
    (writeSysReg (ttbrState .el2 .nop) .ttbr1El1 0x5678).sys.ttbr1El1 =
      0x5678 ∧
    (writeSysReg (ttbrState .el2 .nop) .ttbr1El1 0x5678).sys.fgt2.ttbr1El2 =
      0 := by
  native_decide

theorem ttbr1_el2_access_traps :
    let rEl0 := ttbrRunWord (ttbrState .el0 (.mrs (x 0) .ttbr1El2))
    let rEl1NoNv := ttbrRunWord (ttbrState .el1 (.mrs (x 0) .ttbr1El2))
    let rEl1Nv := ttbrRunWord (ttbrState .el1 (.msr .ttbr1El2 (x 1))
      0x55 (hcr := hcrNvBit))
    let rEl2W := ttbrRunWord (ttbrState .el2 (.msr .ttbr1El2 (x 1))
      0xCAFEBABE12345678)
    let rEl2R := ttbrRunWord (writeSysReg
      (ttbrState .el2 (.mrs (x 0) .ttbr1El2)) .ttbr1El2 0xABCDEF)
    let rEl3W := ttbrRunWord (ttbrState .el3 (.msr .ttbr1El2 (x 1))
      0x87654321)
    rEl0.sys.currentEl = .el1 ∧ rEl0.cpu.pc = 0x400400 ∧
    rEl0.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1NoNv.sys.currentEl = .el1 ∧ rEl1NoNv.cpu.pc = 0x400200 ∧
    rEl1NoNv.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl1Nv.sys.currentEl = .el2 ∧ rEl1Nv.cpu.pc = 0x800400 ∧
    rEl1Nv.sys.esrEl2 = esrForSysRegTrap .ttbr1El2 true (x 1) ∧
    rEl2W.sys.currentEl = .el2 ∧ rEl2W.cpu.pc = 0x2004 ∧
    rEl2W.sys.fgt2.ttbr1El2 = 0xCAFEBABE12345678 ∧
    rEl2R.sys.currentEl = .el2 ∧ rEl2R.cpu.pc = 0x2004 ∧
    rEl2R.cpu.getReg (x 0) = 0xABCDEF ∧
    rEl3W.sys.currentEl = .el3 ∧ rEl3W.cpu.pc = 0x2004 ∧
    rEl3W.sys.fgt2.ttbr1El2 = 0x87654321 := by
  native_decide
