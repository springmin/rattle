-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Auxiliary feature identification registers ID_AA64AFR0_EL1,
    ID_AA64AFR1_EL1 and ID_AFR0_EL1 (RES0/zero profile values with
    HCR_EL2.TID3/SCR_EL3.TID3 traps), and HACR_EL2 hypervisor auxiliary
    control register access/storage semantics. -/

def aiRunWord (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def aiState (el : ExceptionLevel) (instr : Instr) (x1 : UInt64 := 0)
    (scr : UInt64 := 0) (hcr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := (Memory.zero.write32 0x2000 (encode instr)).write32
               0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             scrEl3 := scr, hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem auxiliary_id_hacr_encodings_chip_and_storage :
    encode (.mrs (x 0) .idAa64Afr0El1) = 0xD5380580 ∧
    encode (.mrs (x 0) .idAa64Afr1El1) = 0xD53805A0 ∧
    encode (.mrs (x 0) .idAfr0El1) = 0xD5380160 ∧
    encode (.mrs (x 0) .hacrEl2) = 0xD53C11E0 ∧
    decode? 0xD5380580 = some (.mrs (x 0) .idAa64Afr0El1) ∧
    decode? 0xD53805A0 = some (.mrs (x 0) .idAa64Afr1El1) ∧
    decode? 0xD5380160 = some (.mrs (x 0) .idAfr0El1) ∧
    decode? 0xD53C11E0 = some (.mrs (x 0) .hacrEl2) ∧
    sysRegClass .idAa64Afr0El1 = .el1 ∧
    sysRegClass .idAa64Afr1El1 = .el1 ∧
    sysRegClass .idAfr0El1 = .el1 ∧
    sysRegClass .hacrEl2 = .el2 ∧
    readSysReg ({} : MachineState) .idAa64Afr0El1 = 0 ∧
    readSysReg ({} : MachineState) .idAa64Afr1El1 = 0 ∧
    readSysReg ({} : MachineState) .idAfr0El1 = 0 ∧
    Chip.neoverseN2.readSysReg? .idAa64Afr0El1 = some 0 ∧
    Chip.neoverseN2.readSysReg? .idAa64Afr1El1 = some 0 ∧
    Chip.neoverseN2.readSysReg? .idAfr0El1 = some 0 ∧
    Chip.cortexA53.readSysReg? .idAa64Afr0El1 = some 0 ∧
    Chip.cortexA53.readSysReg? .idAa64Afr1El1 = some 0 ∧
    Chip.cortexA53.readSysReg? .idAfr0El1 = some 0 ∧
    readSysReg (writeSysReg ({} : MachineState) .hacrEl2
      0x1122334455667788) .hacrEl2 = 0x1122334455667788 := by
  native_decide

theorem auxiliary_id_tid3_traps_and_hacr_access :
    let rAfr0 := aiRunWord (aiState .el1 (.mrs (x 0) .idAa64Afr0El1))
    let rAfr1 := aiRunWord (aiState .el1 (.mrs (x 0) .idAa64Afr1El1))
    let rAfr := aiRunWord (aiState .el1 (.mrs (x 0) .idAfr0El1))
    let rHcrTid3 := aiRunWord (aiState .el1 (.mrs (x 0) .idAa64Afr0El1)
      (hcr := hcrTid3Bit))
    let rScrTid3 := aiRunWord (aiState .el1 (.mrs (x 0) .idAa64Afr1El1)
      (scr := scrTid3Bit))
    let rEl2ScrTid3 := aiRunWord (aiState .el2 (.mrs (x 0) .idAfr0El1)
      (scr := scrTid3Bit))
    let rHacr0 := aiRunWord (aiState .el0 (.mrs (x 0) .hacrEl2))
    let rHacr1NoNv := aiRunWord (aiState .el1 (.mrs (x 0) .hacrEl2))
    let rHacr1Nv := aiRunWord (aiState .el1 (.mrs (x 0) .hacrEl2)
      (hcr := hcrNvBit))
    let rHacr2W := aiRunWord (aiState .el2 (.msr .hacrEl2 (x 1))
      0xCAFEBABE12345678)
    let rHacr3R := aiRunWord (writeSysReg
      (aiState .el3 (.mrs (x 0) .hacrEl2)) .hacrEl2 0xABCDEF)
    rAfr0.sys.currentEl = .el1 ∧ rAfr0.cpu.pc = 0x2004 ∧
    rAfr0.cpu.getReg (x 0) = 0 ∧
    rAfr1.sys.currentEl = .el1 ∧ rAfr1.cpu.pc = 0x2004 ∧
    rAfr1.cpu.getReg (x 0) = 0 ∧
    rAfr.sys.currentEl = .el1 ∧ rAfr.cpu.pc = 0x2004 ∧
    rAfr.cpu.getReg (x 0) = 0 ∧
    rHcrTid3.sys.currentEl = .el2 ∧ rHcrTid3.cpu.pc = 0x800400 ∧
    rHcrTid3.sys.esrEl2 = esrForSysRegTrap .idAa64Afr0El1 false (x 0) ∧
    rScrTid3.sys.currentEl = .el3 ∧ rScrTid3.cpu.pc = 0x600400 ∧
    rScrTid3.sys.esrEl3 = esrForSysRegTrap .idAa64Afr1El1 false (x 0) ∧
    rEl2ScrTid3.sys.currentEl = .el3 ∧
    rEl2ScrTid3.cpu.pc = 0x600400 ∧
    rEl2ScrTid3.sys.esrEl3 = esrForSysRegTrap .idAfr0El1 false (x 0) ∧
    rHacr0.sys.currentEl = .el1 ∧ rHacr0.cpu.pc = 0x400400 ∧
    rHacr0.sys.esrEl1 = esrForUndefinedInstruction ∧
    rHacr1NoNv.sys.currentEl = .el1 ∧ rHacr1NoNv.cpu.pc = 0x400200 ∧
    rHacr1NoNv.sys.esrEl1 = esrForUndefinedInstruction ∧
    rHacr1Nv.sys.currentEl = .el2 ∧ rHacr1Nv.cpu.pc = 0x800400 ∧
    rHacr1Nv.sys.esrEl2 = esrForSysRegTrap .hacrEl2 false (x 0) ∧
    rHacr2W.sys.currentEl = .el2 ∧ rHacr2W.cpu.pc = 0x2004 ∧
    rHacr2W.sys.fgt2.hacrEl2 = 0xCAFEBABE12345678 ∧
    rHacr3R.sys.currentEl = .el3 ∧ rHacr3R.cpu.pc = 0x2004 ∧
    rHacr3R.cpu.getReg (x 0) = 0xABCDEF := by
  native_decide
