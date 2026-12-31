-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Phase 5 CPU feature profiles: chip MIDR signatures, feature lists,
    computed ID_AA64PFR0/ISAR0/MMFR0 values, cache-line/SVE limits,
    profile application to SystemRegs and MIDR_EL1 system-register access. -/

def chipIdentityCheck : Bool :=
  Chip.all.length == 11 &&
  Chip.all.all (fun c =>
    Chip.ofName? c.name == some c &&
    c.name != "" &&
    ((c.midr >>> 24) &&& 0xFF) == c.implementer &&
    ((c.midr >>> 16) &&& 0xF) == 0xF &&
    ((c.midr >>> 4) &&& 0xFFF) == c.partNumber &&
    (c.midr &&& 0xF) == 0) &&
  Chip.all.all (fun c => c.features.all (fun f => c.hasFeature f)) &&
  defaultChip == .neoverseN2 &&
  (.cortexA53 : Chip).midr == 0x410FD030 &&
  (.cortexA57 : Chip).midr == 0x410FD070 &&
  (.cortexA76 : Chip).midr == 0x410FD0B0 &&
  (.neoverseN2 : Chip).midr == 0x410FD490 &&
  (.fujitsuA64fx : Chip).midr == 0x460F0010 &&
  (.ampereAltra : Chip).midr == 0xC00FAC30 &&
  Chip.ofName? "cortex-a53" == some .cortexA53 &&
  Chip.ofName? "neoverse-n2" == some .neoverseN2 &&
  Chip.ofName? "unknown" == none

theorem chip_identity_midr : chipIdentityCheck = true := by
  native_decide

def chipFeatureCheck : Bool :=
  let a53 : Chip := .cortexA53
  let n2 : Chip := .neoverseN2
  let a64fx : Chip := .fujitsuA64fx
  a53.hasFeature .aes && a53.hasFeature .crc32 &&
  !a53.hasFeature .sve && !a53.hasFeature .atomics &&
  n2.hasFeature .sve && n2.hasFeature .sve2 &&
  n2.hasFeature .sha3 && n2.hasFeature .sm4 &&
  n2.hasFeature .mte && n2.hasFeature .gcs &&
  n2.hasFeature .lse128 && n2.hasFeature .mops && n2.hasFeature .rng &&
  n2.hasFeature .hbc && n2.hasFeature .afp && n2.hasFeature .rpres &&
  n2.hasFeature .tlbiw && !a53.hasFeature .tlbiw &&
  n2.hasFeature .amu && n2.hasFeature .amuV1p1 &&
  n2.hasFeature .mpam && !a53.hasFeature .mpam &&
  !a53.hasFeature .amu && !a53.hasFeature .amuV1p1 &&
  !a53.hasFeature .afp && !a53.hasFeature .rpres &&
  !n2.hasFeature .sme &&
  a64fx.hasFeature .sve && !a64fx.hasFeature .sve2 &&
  n2.cacheLineBytes == 64 && a53.cacheLineBytes == 64 &&
  a64fx.cacheLineBytes == 256 &&
  n2.maxSveVlBits == 2048 && a64fx.maxSveVlBits == 512 &&
  a53.maxSveVlBits == 0 &&
  n2.idAa64Pfr0El1 == 0x0030210101111111 &&
  a53.idAa64Pfr0El1 == 0x0000000001111111 &&
  n2.idAa64Isar0El1 == 0x1000011110111110 &&
  a53.idAa64Isar0El1 == 0x0000000000011110 &&
  n2.idAa64Mmfr0El1 == 0x26 && a53.idAa64Mmfr0El1 == 0x25 &&
  ((n2.idAa64Pfr0El1 >>> 32) &&& 0xF) == 1 &&
  ((a53.idAa64Pfr0El1 >>> 32) &&& 0xF) == 0 &&
  ((n2.idAa64Pfr0El1 >>> 44) &&& 0xF) == 2 &&
  ((a53.idAa64Pfr0El1 >>> 44) &&& 0xF) == 0 &&
  ((n2.idAa64Pfr0El1 >>> 40) &&& 0xF) == 1 &&
  ((a53.idAa64Pfr0El1 >>> 40) &&& 0xF) == 0 &&
  ((n2.idAa64Isar0El1 >>> 4) &&& 0xF) == 1 &&
  ((n2.idAa64Isar0El1 >>> 28) &&& 0xF) == 1 &&
  ((a53.idAa64Isar0El1 >>> 28) &&& 0xF) == 0 &&
  (n2.idAa64Mmfr0El1 &&& 0xF) == 6 &&
  (a53.idAa64Mmfr0El1 &&& 0xF) == 5 &&
  n2.readSysReg? .midrEl1 == some 0x410FD490 &&
  n2.readSysReg? .idAa64Isar0El1 == some 0x1000011110111110 &&
  a53.readSysReg? .sctlrEl1 == none

theorem chip_features_id_registers : chipFeatureCheck = true := by
  native_decide

def chipAppliedState : MachineState :=
  let sys := defaultChip.applyToSystem
    { currentEl := .el1, pstate := { el := .el1 }, vbarEl1 := 0x400000 }
  { cpu := { pc := 0x2000
             mem := Memory.zero
               |>.write32 0x2000 (encode (.mrs (x 0) .midrEl1))
               |>.write32 0x2004 (encode (.mrs (x 1) .idAa64Pfr0El1))
               |>.write32 0x2008 (encode (.mrs (x 2) .idAa64Mmfr0El1))
               |>.write32 0x200C (encode (.mrs (x 3) .idAa64Isar0El1))
               |>.write32 0x2010 (encode .nop) }
    sys := sys }

def chipStep (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def chipMrsCheck : Bool :=
  let r := chipStep (chipStep (chipStep (chipStep chipAppliedState)))
  r.sys.currentEl == .el1 &&
  r.cpu.pc == 0x2010 &&
  r.cpu.getReg (x 0) == 0x410FD490 &&
  r.cpu.getReg (x 1) == 0x0030210101111111 &&
  r.cpu.getReg (x 2) == 0x0000000000000026 &&
  r.cpu.getReg (x 3) == 0x1000011110111110 &&
  r.sys.fgt2.midrEl1 == 0x410FD490 &&
  r.sys.idAa64Pfr0El1 == 0x0030210101111111 &&
  r.sys.idAa64Isar0El1 == 0x1000011110111110 &&
  SysRegId.code .midrEl1 == 0xD5380000 &&
  decode? (encode (.mrs (x 5) .midrEl1)) == some (.mrs (x 5) .midrEl1)

theorem chip_apply_system_mrs_profile : chipMrsCheck = true := by
  native_decide
