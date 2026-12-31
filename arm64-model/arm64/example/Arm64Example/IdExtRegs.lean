-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Extended AArch64 ID registers: PFR1/DFR0/ISAR1/ISAR2/MMFR1/MMFR2/
    ZFR0/SMFR0 encode/decode, chip-profile values and read-only access. -/

def idExtEncodingSamples : List (SysRegId × UInt32) :=
  [ (.idAa64Pfr1El1, 0xD5380420)
  , (.idAa64Dfr0El1, 0xD5380500)
  , (.idAa64Isar1El1, 0xD5380620)
  , (.idAa64Isar2El1, 0xD5380640)
  , (.idAa64Mmfr1El1, 0xD5380720)
  , (.idAa64Mmfr2El1, 0xD5380740)
  , (.idAa64Zfr0El1, 0xD5380480)
  , (.idAa64Smfr0El1, 0xD53804A0)
  , (.idAa64Pfr2El1, 0xD5380440)
  , (.idAa64Isar3El1, 0xD5380660)
  , (.idAa64Mmfr4El1, 0xD5380780)
  ]

theorem id_ext_encoding_roundtrip :
    idExtEncodingSamples.all (fun p =>
      decide (SysRegId.code p.1 = p.2) &&
      decide (decode? (encode (.mrs (x 5) p.1)) = some (.mrs (x 5) p.1))) = true := by
  native_decide

def idExtProfileCheck : Bool :=
  let n2 := Chip.neoverseN2.idExtRegs
  let a53 := Chip.cortexA53.idExtRegs
  let a64fx := Chip.fujitsuA64fx.idExtRegs
  n2.idAa64Pfr1El1 == 0x1000000100 &&
  n2.idAa64Dfr0El1 == 0x0010000100000006 &&
  ((n2.idAa64Dfr0El1 >>> 52) &&& 0xF) == 1 &&
  ((n2.idAa64Dfr0El1 >>> 32) &&& 0xF) == 1 &&
  n2.idAa64Isar1El1 == 0x0010010001101110 &&
  n2.idAa64Isar2El1 == 0x1000000111110 &&
  ((n2.idAa64Isar2El1 >>> 4) &&& 0xF) == 1 &&
  ((n2.idAa64Isar2El1 >>> 12) &&& 0xF) == 1 &&
  ((n2.idAa64Isar2El1 >>> 16) &&& 0xF) == 1 &&
  ((n2.idAa64Isar2El1 >>> 20) &&& 0xF) == 1 &&
  ((n2.idAa64Isar2El1 >>> 48) &&& 0xF) == 1 &&
  n2.idAa64Mmfr1El1 == 0x100000011112 &&
  ((n2.idAa64Mmfr1El1 >>> 44) &&& 0xF) == 1 &&
  n2.idAa64Mmfr2El1 == 0x11102111111 &&
  n2.idAa64Zfr0El1 == 0x0010000100111112 &&
  n2.idAa64Smfr0El1 == 0 &&
  n2.idAa64Pfr2El1 == 0x100000110 &&
  n2.idAa64Isar3El1 == 0x112 &&
  ((n2.idAa64Isar3El1 >>> 8) &&& 0xF) == 1 &&
  n2.idAa64Mmfr4El1 == 0 &&
  a53.idAa64Pfr2El1 == 0 && a53.idAa64Isar3El1 == 0 &&
  a53.idAa64Pfr1El1 == 0 && a53.idAa64Isar1El1 == 0 &&
  a53.idAa64Isar2El1 == 0 && a53.idAa64Zfr0El1 == 0 &&
  a53.idAa64Mmfr1El1 == 0x11112 &&
  a64fx.idAa64Isar1El1 == 0x101000 &&
  a64fx.idAa64Zfr0El1 == 0x1011 &&
  Chip.neoverseN2.readSysReg? .idAa64Pfr1El1 == some 0x1000000100 &&
  Chip.cortexA53.readSysReg? .idAa64Dfr0El1 == some 6 &&
  Chip.neoverseN2.readSysReg? .idAa64Zfr0El1 ==
    some 0x0010000100111112 &&
  Chip.cortexA53.readSysReg? .idAa64Smfr0El1 == some 0

theorem id_ext_chip_profiles : idExtProfileCheck = true := by
  native_decide

def idExtApplied : MachineState :=
  defaultChip.applyToMachine
    { cpu := { pc := 0x2000, mem := Memory.zero },
      sys := { currentEl := .el1, pstate := { el := .el1 } } }

theorem id_ext_applied_system_and_readonly :
    idExtApplied.idExt.idAa64Pfr1El1 == 0x1000000100 &&
    idExtApplied.idExt.idAa64Isar1El1 == 0x0010010001101110 &&
    idExtApplied.idExt.idAa64Isar2El1 == 0x1000000111110 &&
    idExtApplied.idExt.idAa64Zfr0El1 == 0x0010000100111112 &&
    idExtApplied.idExt.idAa64Pfr2El1 == 0x100000110 &&
    idExtApplied.idExt.idAa64Isar3El1 == 0x112 &&
    readSysReg idExtApplied .idAa64Pfr2El1 == 0x100000110 &&
    readSysReg idExtApplied .idAa64Isar3El1 == 0x112 &&
    readSysReg idExtApplied .idAa64Mmfr4El1 == 0 &&
    readSysReg idExtApplied .idAa64Mmfr1El1 == 0x100000011112 &&
    readSysReg idExtApplied .idAa64Mmfr2El1 == 0x11102111111 &&
    readSysReg idExtApplied .idAa64Smfr0El1 == 0 &&
    (writeSysReg idExtApplied .idAa64Pfr1El1 0).idExt ==
      idExtApplied.idExt &&
    (writeSysReg idExtApplied .idAa64Pfr1El1 0).cpu.pc ==
      idExtApplied.cpu.pc := by
  native_decide

theorem id_ext_tid3_new_registers :
    let m : MachineState :=
      { sys := { currentEl := .el1
                 pstate := { el := .el1 }
                 hcrEl2 := hcrTid3Bit } }
    SysRegId.code .idAa64Pfr2El1 = 0xD5380440 ∧
    SysRegId.code .idAa64Isar3El1 = 0xD5380660 ∧
    SysRegId.code .idAa64Mmfr4El1 = 0xD5380780 ∧
    decode? (encode (.mrs (x 0) .idAa64Pfr2El1)) =
      some (.mrs (x 0) .idAa64Pfr2El1) ∧
    decode? (encode (.mrs (x 0) .idAa64Isar3El1)) =
      some (.mrs (x 0) .idAa64Isar3El1) ∧
    decode? (encode (.mrs (x 0) .idAa64Mmfr4El1)) =
      some (.mrs (x 0) .idAa64Mmfr4El1) ∧
    sysRegTrapTarget m .idAa64Pfr2El1 false = .toEl2 ∧
    sysRegTrapTarget m .idAa64Isar3El1 false = .toEl2 ∧
    sysRegTrapTarget m .idAa64Mmfr4El1 false = .toEl2 := by
  decide +kernel


theorem id_ext_afp_rpres_features :
    featAfpImplemented idExtApplied = true ∧
    featRpresImplemented idExtApplied = true ∧
    featAfpImplemented (Chip.cortexA53.applyToMachine idExtApplied) = false ∧
    featRpresImplemented (Chip.cortexA53.applyToMachine idExtApplied) = false ∧
    (Chip.cortexA53.applyToMachine idExtApplied).cpu.featAfp = false ∧
    (Chip.cortexA53.applyToMachine idExtApplied).cpu.featRpres = false := by
  decide
