-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AArch32 Media and VFP feature registers MVFR0_EL1/MVFR1_EL1/MVFR2_EL1:
    encodings, chip-profile values (FP16-dependent MVFR1), read-only
    storage, HCR_EL2.TID3 and SCR_EL3.TID3 traps, and EL0 trapping. -/

def mvfrRunWord (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def mvfrState (el : ExceptionLevel) (instr : Instr)
    (scr : UInt64 := 0) (hcr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             mem := (Memory.zero.write32 0x2000 (encode instr)).write32
               0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             scrEl3 := scr, hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem mvfr_encodings_profiles_and_storage :
    mvfr0Value = 0x10110222 ∧
    mvfr1Fp16Value = 0x13211111 ∧
    mvfr1NoFp16Value = 0x12111111 ∧
    mvfr2Value = 0x43 ∧
    encode (.mrs (x 0) .mvfr0El1) = 0xD5380300 ∧
    encode (.mrs (x 0) .mvfr1El1) = 0xD5380320 ∧
    encode (.mrs (x 0) .mvfr2El1) = 0xD5380340 ∧
    decode? 0xD5380300 = some (.mrs (x 0) .mvfr0El1) ∧
    decode? 0xD5380320 = some (.mrs (x 0) .mvfr1El1) ∧
    decode? 0xD5380340 = some (.mrs (x 0) .mvfr2El1) ∧
    sysRegClass .mvfr0El1 = .el1 ∧
    sysRegClass .mvfr1El1 = .el1 ∧
    sysRegClass .mvfr2El1 = .el1 ∧
    isScrTid3Reg .mvfr0El1 = true ∧
    isScrTid3Reg .mvfr1El1 = true ∧
    isScrTid3Reg .mvfr2El1 = true ∧
    Chip.neoverseN2.idExtRegs.mvfr0El1 = 0x10110222 ∧
    Chip.neoverseN2.idExtRegs.mvfr1El1 = 0x13211111 ∧
    Chip.neoverseN2.idExtRegs.mvfr2El1 = 0x43 ∧
    Chip.cortexA53.idExtRegs.mvfr1El1 = 0x12111111 ∧
    Chip.cortexA55.idExtRegs.mvfr1El1 = 0x13211111 ∧
    Chip.neoverseN1.idExtRegs.mvfr1El1 = 0x13211111 ∧
    Chip.neoverseN2.readSysReg? .mvfr0El1 = some 0x10110222 ∧
    Chip.neoverseN2.readSysReg? .mvfr1El1 = some 0x13211111 ∧
    Chip.cortexA53.readSysReg? .mvfr1El1 = some 0x12111111 ∧
    Chip.neoverseN2.readSysReg? .mvfr2El1 = some 0x43 ∧
    readSysReg ({} : MachineState) .mvfr0El1 = 0x10110222 ∧
    readSysReg ({} : MachineState) .mvfr1El1 = 0x13211111 ∧
    readSysReg ({} : MachineState) .mvfr2El1 = 0x43 ∧
    (writeSysReg ({} : MachineState) .mvfr0El1 0).idExt =
      ({} : MachineState).idExt := by
  native_decide

theorem mvfr_tid3_traps_and_execution :
    let rEl1 := mvfrRunWord (mvfrState .el1 (.mrs (x 0) .mvfr0El1))
    let rEl1V1 := mvfrRunWord (mvfrState .el1 (.mrs (x 1) .mvfr1El1))
    let rEl1V2 := mvfrRunWord (mvfrState .el1 (.mrs (x 2) .mvfr2El1))
    let rHcr := mvfrRunWord (mvfrState .el1 (.mrs (x 0) .mvfr0El1)
      (hcr := hcrTid3Bit))
    let rScr := mvfrRunWord (mvfrState .el1 (.mrs (x 0) .mvfr0El1)
      (scr := scrTid3Bit))
    let rEl2Scr := mvfrRunWord (mvfrState .el2 (.mrs (x 0) .mvfr0El1)
      (scr := scrTid3Bit))
    let rEl3 := mvfrRunWord (mvfrState .el3 (.mrs (x 0) .mvfr0El1)
      (scr := scrTid3Bit))
    let rEl0 := mvfrRunWord (mvfrState .el0 (.mrs (x 0) .mvfr0El1))
    rEl1.sys.currentEl = .el1 ∧ rEl1.cpu.pc = 0x2004 ∧
    rEl1.cpu.getReg (x 0) = 0x10110222 ∧
    rEl1V1.cpu.getReg (x 1) = 0x13211111 ∧
    rEl1V2.cpu.getReg (x 2) = 0x43 ∧
    rHcr.sys.currentEl = .el2 ∧ rHcr.cpu.pc = 0x800400 ∧
    rHcr.sys.esrEl2 = esrForSysRegTrap .mvfr0El1 false (x 0) ∧
    rScr.sys.currentEl = .el3 ∧ rScr.cpu.pc = 0x600400 ∧
    rScr.sys.esrEl3 = esrForSysRegTrap .mvfr0El1 false (x 0) ∧
    rEl2Scr.sys.currentEl = .el3 ∧ rEl2Scr.cpu.pc = 0x600400 ∧
    rEl2Scr.sys.esrEl3 = esrForSysRegTrap .mvfr0El1 false (x 0) ∧
    rEl3.sys.currentEl = .el3 ∧ rEl3.cpu.pc = 0x2004 ∧
    rEl3.cpu.getReg (x 0) = 0x10110222 ∧
    rEl0.sys.currentEl = .el1 ∧ rEl0.cpu.pc = 0x400400 ∧
    rEl0.sys.esrEl1 = esrForSysRegTrap .mvfr0El1 false (x 0) := by
  native_decide
