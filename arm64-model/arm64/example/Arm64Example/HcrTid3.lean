-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! HCR_EL2.TID3 trap for EL1 ID group 3 register reads. -/

theorem hcr_tid3_bit :
    hcrTid3Bit = 0x40000 := by
  decide +kernel

theorem id_group3_codes_and_roundtrips :
    SysRegId.code .idAa64Pfr0El1 = 0xD5380400 ∧
    SysRegId.code .idAa64Mmfr0El1 = 0xD5380700 ∧
    SysRegId.code .idAa64Isar0El1 = 0xD5380600 ∧
    decode? (encode (.mrs (x 5) .idAa64Pfr0El1)) = some (.mrs (x 5) .idAa64Pfr0El1) ∧
    decode? (encode (.mrs (x 5) .idAa64Mmfr0El1)) = some (.mrs (x 5) .idAa64Mmfr0El1) ∧
    decode? (encode (.mrs (x 5) .idAa64Isar0El1)) = some (.mrs (x 5) .idAa64Isar0El1) := by
  decide +kernel

def hcrTid3State (el : ExceptionLevel) (hcr : UInt64) : MachineState :=
  { sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem hcr_tid3_pure_matrix :
    sysRegTrapTarget (hcrTid3State .el1 hcrTid3Bit) .idAa64Pfr0El1 false = .toEl2 ∧
    sysRegTrapTarget (hcrTid3State .el1 hcrTid3Bit) .idAa64Mmfr0El1 false = .toEl2 ∧
    sysRegTrapTarget (hcrTid3State .el1 hcrTid3Bit) .idAa64Isar0El1 false = .toEl2 ∧
    sysRegTrapTarget (hcrTid3State .el1 0) .idAa64Pfr0El1 false = .none ∧
    sysRegTrapTarget (hcrTid3State .el1 0) .idAa64Mmfr0El1 false = .none ∧
    sysRegTrapTarget (hcrTid3State .el1 0) .idAa64Isar0El1 false = .none ∧
    sysRegTrapTarget (hcrTid3State .el1 hcrTid3Bit) .actlrEl1 false = .none ∧
    sysRegTrapTarget (hcrTid3State .el0 hcrTid3Bit) .idAa64Pfr0El1 false = .toEl1 ∧
    sysRegTrapTarget (hcrTid3State .el2 hcrTid3Bit) .idAa64Pfr0El1 false = .none ∧
    sysRegTrapTarget (hcrTid3State .el3 hcrTid3Bit) .idAa64Pfr0El1 false = .none := by
  decide +kernel

def tid3ReadProgram : Memory :=
  let mem := Memory.zero.write32 0x2000 (encode (.mrs (x 0) .idAa64Pfr0El1))
  mem.write32 0x2004 (encode .nop)

def tid3ReadState (hcr : UInt64) : MachineState :=
  { cpu := { pc := 0x2000, mem := tid3ReadProgram }
    sys := { currentEl := .el1, pstate := { el := .el1 }, hcrEl2 := hcr,
             idAa64Pfr0El1 := 0x0000000012345678,
             idAa64Mmfr0El1 := 0x0000000089ABCDEF,
             idAa64Isar0El1 := 0x1111111122222222,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def tid3Step (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem hcr_tid3_el1_read_traps_el2 :
    let r := tid3Step (tid3ReadState hcrTid3Bit)
    r.sys.currentEl = .el2 ∧
    r.cpu.pc = 0x800400 ∧
    r.sys.elrEl2 = 0x2004 ∧
    r.sys.esrEl2 = esrForSysRegTrap .idAa64Pfr0El1 false (x 0) ∧
    r.sys.spsrEl2.el = .el1 ∧
    r.cpu.getReg (x 0) = 0 := by
  native_decide

theorem hcr_tid3_off_el1_reads_pfr0 :
    let r := tid3Step (tid3ReadState 0)
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x2004 ∧
    r.cpu.getReg (x 0) = 0x0000000012345678 := by
  native_decide

def tid3MmfrProgram : Memory :=
  let mem := Memory.zero.write32 0x2000 (encode (.mrs (x 3) .idAa64Mmfr0El1))
  mem.write32 0x2004 (encode .nop)

def tid3IsarProgram : Memory :=
  let mem := Memory.zero.write32 0x2000 (encode (.mrs (x 4) .idAa64Isar0El1))
  mem.write32 0x2004 (encode .nop)

theorem hcr_tid3_off_reads_mmfr0_and_isar0 :
    let m0 := tid3ReadState 0
    let sMmfr : MachineState :=
      { m0 with cpu := { m0.cpu with mem := tid3MmfrProgram } }
    let sIsar : MachineState :=
      { m0 with cpu := { m0.cpu with mem := tid3IsarProgram } }
    let rMmfr := tid3Step sMmfr
    let rIsar := tid3Step sIsar
    rMmfr.cpu.getReg (x 3) = 0x0000000089ABCDEF ∧
    rIsar.cpu.getReg (x 4) = 0x1111111122222222 := by
  native_decide

theorem hcr_tid3_el1_mmfr0_read_traps_el2 :
    let m0 := tid3ReadState hcrTid3Bit
    let sMmfr : MachineState :=
      { m0 with cpu := { m0.cpu with mem := tid3MmfrProgram } }
    let r := tid3Step sMmfr
    r.sys.currentEl = .el2 ∧
    r.sys.esrEl2 = esrForSysRegTrap .idAa64Mmfr0El1 false (x 3) := by
  native_decide

def scrTidState (el : ExceptionLevel) (scr hcr : UInt64) : MachineState :=
  { sys := { currentEl := el, pstate := { el := el }, scrEl3 := scr,
             hcrEl2 := hcr, vbarEl1 := 0x400000, vbarEl2 := 0x800000,
             vbarEl3 := 0x600000 } }

theorem scr_tid3_tid5_traps :
    scrTid3Bit = 0x400000 ∧
    scrTid5Bit = 0x800000 ∧
    sysRegTrapTarget (scrTidState .el1 scrTid3Bit 0) .idAa64Pfr0El1 false =
      .toEl3 ∧
    sysRegTrapTarget (scrTidState .el1 scrTid3Bit 0) .idAa64Pfr0El1 true =
      .none ∧
    sysRegTrapTarget (scrTidState .el1 scrTid3Bit hcrTid3Bit) .idAa64Pfr0El1
      false = .toEl2 ∧
    sysRegTrapTarget (scrTidState .el1 0 hcrTid3Bit) .idAa64Pfr0El1 false =
      .toEl2 ∧
    sysRegTrapTarget (scrTidState .el2 scrTid3Bit 0) .idAa64Pfr0El1 false =
      .toEl3 ∧
    sysRegTrapTarget (scrTidState .el2 scrTid3Bit 0) .idAa64Pfr0El1 true =
      .none ∧
    sysRegTrapTarget (scrTidState .el3 scrTid3Bit 0) .idAa64Pfr0El1 false =
      .none ∧
    sysRegTrapTarget (scrTidState .el0 scrTid3Bit 0) .idAa64Pfr0El1 false =
      .toEl1 ∧
    sysRegTrapTarget (scrTidState .el1 scrTid3Bit 0) .idPfr0El1 false =
      .toEl3 ∧
    sysRegTrapTarget (scrTidState .el1 scrTid3Bit hcrTid0Bit) .idPfr0El1
      false = .toEl2 ∧
    sysRegTrapTarget (scrTidState .el1 scrTid3Bit 0) .gmidEl1 false =
      .none ∧
    sysRegTrapTarget (scrTidState .el1 scrTid5Bit 0) .gmidEl1 false =
      .toEl3 ∧
    sysRegTrapTarget (scrTidState .el1 scrTid5Bit 0) .gmidEl1 true =
      .none ∧
    sysRegTrapTarget (scrTidState .el1 scrTid5Bit hcrTid5Bit) .gmidEl1 false =
      .toEl2 ∧
    sysRegTrapTarget (scrTidState .el2 scrTid5Bit 0) .gmidEl1 false =
      .toEl3 ∧
    sysRegTrapTarget (scrTidState .el3 scrTid5Bit 0) .gmidEl1 false =
      .none ∧
    sysRegTrapTarget (scrTidState .el0 scrTid5Bit 0) .gmidEl1 false =
      .toEl1 := by
  decide +kernel

theorem scr_tid3_tid5_execution :
    let m0 := tid3ReadState 0
    let sEl1 := { m0 with sys := { m0.sys with scrEl3 := scrTid3Bit } }
    let rEl1 := tid3Step sEl1
    let sEl2 := { sEl1 with
      sys := { sEl1.sys with
        currentEl := .el2
        pstate := { el := .el2 } } }
    let rEl2 := tid3Step sEl2
    let gmidMem :=
      (Memory.zero.write32 0x2000 (encode (.mrs (x 0) .gmidEl1))).write32
        0x2004 (encode .nop)
    let sGmidEl1 : MachineState :=
      { cpu := { pc := 0x2000, mem := gmidMem }
        sys := { currentEl := .el1, pstate := { el := .el1 },
                 scrEl3 := scrTid5Bit, vbarEl1 := 0x400000,
                 vbarEl2 := 0x800000, vbarEl3 := 0x600000,
                 mte := { gmidEl1 := 4 } } }
    let rGmidEl1 := tid3Step sGmidEl1
    let sGmidEl2 := { sGmidEl1 with
      sys := { sGmidEl1.sys with
        currentEl := .el2
        pstate := { el := .el2 } } }
    let rGmidEl2 := tid3Step sGmidEl2
    rEl1.sys.currentEl = .el3 ∧ rEl1.cpu.pc = 0x600400 ∧
    rEl1.sys.esrEl3 = esrForSysRegTrap .idAa64Pfr0El1 false (x 0) ∧
    rEl1.cpu.getReg (x 0) = 0 ∧
    rEl2.sys.currentEl = .el3 ∧ rEl2.cpu.pc = 0x600400 ∧
    rEl2.sys.esrEl3 = esrForSysRegTrap .idAa64Pfr0El1 false (x 0) ∧
    rGmidEl1.sys.currentEl = .el3 ∧ rGmidEl1.cpu.pc = 0x600400 ∧
    rGmidEl1.sys.esrEl3 = esrForSysRegTrap .gmidEl1 false (x 0) ∧
    rGmidEl1.cpu.getReg (x 0) = 0 ∧
    rGmidEl2.sys.currentEl = .el3 ∧ rGmidEl2.cpu.pc = 0x600400 ∧
    rGmidEl2.sys.esrEl3 = esrForSysRegTrap .gmidEl1 false (x 0) := by
  native_decide
