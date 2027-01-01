-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! ID_AA64FPFR0_EL1 floating-point feature register: encoding,
    FP8 feature profile bits (F8CVT/F8FMA/F8DP4/F8DP2/E4M3/E5M2 on
    Neoverse-N2, zero on Cortex-A53), HCR_EL2.TID3/SCR_EL3.TID3 traps,
    and read-only storage behavior. -/

def fpfrRunWord (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def fpfrState (el : ExceptionLevel) (instr : Instr)
    (scr : UInt64 := 0) (hcr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             mem := (Memory.zero.write32 0x2000 (encode instr)).write32
               0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             scrEl3 := scr, hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem id_fpfr0_encoding_and_chip_profiles :
    encode (.mrs (x 0) .idAa64Fpfr0El1) = 0xD53804E0 ∧
    decode? 0xD53804E0 = some (.mrs (x 0) .idAa64Fpfr0El1) ∧
    sysRegClass .idAa64Fpfr0El1 = .el1 ∧
    Chip.neoverseN2.idExtRegs.idAa64Fpfr0El1 = 0xF0000003 ∧
    Chip.cortexA53.idExtRegs.idAa64Fpfr0El1 = 0 ∧
    Chip.neoverseN2.readSysReg? .idAa64Fpfr0El1 = some 0xF0000003 ∧
    Chip.cortexA53.readSysReg? .idAa64Fpfr0El1 = some 0 ∧
    (((Chip.neoverseN2.idExtRegs.idAa64Fpfr0El1 >>> 31) &&& 1) = 1) ∧
    (((Chip.neoverseN2.idExtRegs.idAa64Fpfr0El1 >>> 30) &&& 1) = 1) ∧
    (((Chip.neoverseN2.idExtRegs.idAa64Fpfr0El1 >>> 29) &&& 1) = 1) ∧
    (((Chip.neoverseN2.idExtRegs.idAa64Fpfr0El1 >>> 28) &&& 1) = 1) ∧
    (((Chip.neoverseN2.idExtRegs.idAa64Fpfr0El1 >>> 27) &&& 1) = 0) ∧
    (((Chip.neoverseN2.idExtRegs.idAa64Fpfr0El1 >>> 26) &&& 1) = 0) ∧
    (((Chip.neoverseN2.idExtRegs.idAa64Fpfr0El1 >>> 1) &&& 1) = 1) ∧
    (((Chip.neoverseN2.idExtRegs.idAa64Fpfr0El1 >>> 0) &&& 1) = 1) ∧
    readSysReg ({} : MachineState) .idAa64Fpfr0El1 = 0xF0000003 ∧
    (writeSysReg ({} : MachineState) .idAa64Fpfr0El1 0).idExt =
      ({} : MachineState).idExt := by
  native_decide

theorem id_fpfr0_tid3_traps :
    let rd := encode (.mrs (x 0) .idAa64Fpfr0El1)
    let rEl1 := fpfrRunWord (fpfrState .el1 (.mrs (x 0) .idAa64Fpfr0El1))
    let rHcr := fpfrRunWord (fpfrState .el1 (.mrs (x 0) .idAa64Fpfr0El1)
      (hcr := hcrTid3Bit))
    let rScr := fpfrRunWord (fpfrState .el1 (.mrs (x 0) .idAa64Fpfr0El1)
      (scr := scrTid3Bit))
    let rEl2Scr := fpfrRunWord (fpfrState .el2 (.mrs (x 0) .idAa64Fpfr0El1)
      (scr := scrTid3Bit))
    rEl1.sys.currentEl = .el1 ∧ rEl1.cpu.pc = 0x2004 ∧
    rEl1.cpu.getReg (x 0) = 0xF0000003 ∧
    rHcr.sys.currentEl = .el2 ∧ rHcr.cpu.pc = 0x800400 ∧
    rHcr.sys.esrEl2 = esrForSysRegTrap .idAa64Fpfr0El1 false (x 0) ∧
    rScr.sys.currentEl = .el3 ∧ rScr.cpu.pc = 0x600400 ∧
    rScr.sys.esrEl3 = esrForSysRegTrap .idAa64Fpfr0El1 false (x 0) ∧
    rEl2Scr.sys.currentEl = .el3 ∧ rEl2Scr.cpu.pc = 0x600400 ∧
    rEl2Scr.sys.esrEl3 = esrForSysRegTrap .idAa64Fpfr0El1 false (x 0) := by
  native_decide
