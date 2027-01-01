-- SPDX-License-Identifier: Apache-2.0
import Arm64.State.System

set_option maxRecDepth 2000

namespace Arm64

/-- CPU implementer field of MIDR_EL1. -/
inductive ChipVendor where
  | arm
  | fujitsu
  | hisilicon
  | ampere
deriving DecidableEq, Repr, Inhabited

/-- Modeled AArch64 processor implementations with MIDR signatures and
    feature profiles. -/
inductive Chip where
  | cortexA53 | cortexA55 | cortexA57 | cortexA72 | cortexA76
  | neoverseN1 | neoverseV1 | neoverseN2
  | ampereAltra
  | fujitsuA64fx
  | kunpeng920
deriving DecidableEq, Repr, Inhabited

/-- Architectural feature choices visible to the chip/profile model. -/
inductive ChipFeature where
  | fp16
  | sve | sve2 | sme | sme2
  | aes | sha1 | sha256 | sha512 | sha3 | sm3 | sm4 | crc32
  | atomics | dotprod | bf16 | i8mm
  | pauth | mte | gcs | lse128 | mops | fpmr | rng | hbc | rprfm | faminmax | cpa
  | afp | rpres | tlbiw | amu | amuV1p1 | mpam | brbe | spe | rme | hdbss | spmu
  | fp8
deriving DecidableEq, Repr, Inhabited

def defaultChip : Chip := .neoverseN2

def Chip.all : List Chip :=
  [.cortexA53, .cortexA55, .cortexA57, .cortexA72, .cortexA76,
   .neoverseN1, .neoverseV1, .neoverseN2,
   .ampereAltra, .fujitsuA64fx, .kunpeng920]

def Chip.name : Chip → String
  | .cortexA53 => "cortex-a53"
  | .cortexA55 => "cortex-a55"
  | .cortexA57 => "cortex-a57"
  | .cortexA72 => "cortex-a72"
  | .cortexA76 => "cortex-a76"
  | .neoverseN1 => "neoverse-n1"
  | .neoverseV1 => "neoverse-v1"
  | .neoverseN2 => "neoverse-n2"
  | .ampereAltra => "ampere-altra"
  | .fujitsuA64fx => "fujitsu-a64fx"
  | .kunpeng920 => "kunpeng-920"

def Chip.ofName? : String → Option Chip
  | "cortex-a53" => some .cortexA53
  | "cortex-a55" => some .cortexA55
  | "cortex-a57" => some .cortexA57
  | "cortex-a72" => some .cortexA72
  | "cortex-a76" => some .cortexA76
  | "neoverse-n1" => some .neoverseN1
  | "neoverse-v1" => some .neoverseV1
  | "neoverse-n2" => some .neoverseN2
  | "ampere-altra" => some .ampereAltra
  | "fujitsu-a64fx" => some .fujitsuA64fx
  | "kunpeng-920" => some .kunpeng920
  | _ => none

def Chip.vendor : Chip → ChipVendor
  | .fujitsuA64fx => .fujitsu
  | .kunpeng920 => .hisilicon
  | .ampereAltra => .ampere
  | _ => .arm

def ChipVendor.implementer : ChipVendor → UInt64
  | .arm => 0x41
  | .fujitsu => 0x46
  | .hisilicon => 0x48
  | .ampere => 0xC0

def Chip.implementer (c : Chip) : UInt64 := c.vendor.implementer

def Chip.partNumber : Chip → UInt64
  | .cortexA53 => 0xD03
  | .cortexA55 => 0xD05
  | .cortexA57 => 0xD07
  | .cortexA72 => 0xD08
  | .cortexA76 => 0xD0B
  | .neoverseN1 => 0xD0C
  | .neoverseV1 => 0xD40
  | .neoverseN2 => 0xD49
  | .ampereAltra => 0xAC3
  | .fujitsuA64fx => 0x001
  | .kunpeng920 => 0xD01

/-- MIDR_EL1 value: implementer, architecture 0xF, part number, revision 0. -/
def Chip.midr (c : Chip) : UInt64 :=
  (c.implementer <<< 24) ||| ((0xF : UInt64) <<< 16) ||| (c.partNumber <<< 4)

def Chip.features : Chip → List ChipFeature
  | .cortexA53 => [.aes, .sha1, .sha256, .crc32]
  | .cortexA55 => [.fp16, .aes, .sha1, .sha256, .crc32, .atomics]
  | .cortexA57 => [.aes, .sha1, .sha256, .crc32]
  | .cortexA72 => [.fp16, .aes, .sha1, .sha256, .crc32]
  | .cortexA76 =>
      [.fp16, .aes, .sha1, .sha256, .sha512, .crc32, .atomics, .dotprod, .pauth]
  | .neoverseN1 =>
      [.fp16, .aes, .sha1, .sha256, .sha512, .crc32, .atomics, .dotprod, .pauth]
  | .neoverseV1 =>
      [.fp16, .sve, .aes, .sha1, .sha256, .sha512, .crc32, .atomics,
       .dotprod, .bf16, .i8mm, .pauth]
  | .neoverseN2 =>
      [.fp16, .sve, .sve2, .aes, .sha1, .sha256, .sha512, .sha3, .sm3, .sm4,
       .crc32, .atomics, .dotprod, .bf16, .i8mm, .pauth, .mte, .gcs,
       .lse128, .mops, .fpmr, .rng, .hbc, .rprfm, .faminmax, .cpa,
       .afp, .rpres, .tlbiw, .amu, .amuV1p1, .mpam, .brbe, .spe, .rme, .hdbss,
       .spmu, .fp8]
  | .ampereAltra =>
      [.fp16, .aes, .sha1, .sha256, .sha512, .crc32, .atomics, .dotprod, .pauth]
  | .fujitsuA64fx =>
      [.fp16, .sve, .aes, .sha1, .sha256, .sha512, .crc32, .atomics]
  | .kunpeng920 =>
      [.fp16, .aes, .sha1, .sha256, .crc32, .atomics]

def Chip.hasFeature (c : Chip) (f : ChipFeature) : Bool :=
  c.features.contains f

def Chip.parange (c : Chip) : UInt64 :=
  match c with
  | .neoverseN1 | .neoverseV1 | .neoverseN2 | .ampereAltra | .fujitsuA64fx => 6
  | _ => 5

/-- Computed ID_AA64PFR0_EL1 value for the profile. -/
def Chip.idAa64Pfr0El1 (c : Chip) : UInt64 :=
  let elFields : UInt64 := 0x1111
  let fp : UInt64 := (1 : UInt64) <<< 16
  let advSimd : UInt64 := (1 : UInt64) <<< 20
  let gic : UInt64 := (1 : UInt64) <<< 24
  let sve : UInt64 := if c.hasFeature .sve then (1 : UInt64) <<< 32 else 0
  let amu : UInt64 :=
    if c.hasFeature .amuV1p1 then (2 : UInt64) <<< 44
    else if c.hasFeature .amu then (1 : UInt64) <<< 44 else 0
  let mpam : UInt64 := if c.hasFeature .mpam then (1 : UInt64) <<< 40 else 0
  let rme : UInt64 := if c.hasFeature .rme then (3 : UInt64) <<< 52 else 0
  elFields ||| fp ||| advSimd ||| gic ||| sve ||| amu ||| mpam ||| rme

/-- Computed ID_AA64ISAR0_EL1 value for the profile. -/
def Chip.idAa64Isar0El1 (c : Chip) : UInt64 :=
  let f (feat : ChipFeature) (shift : Nat) : UInt64 :=
    if c.hasFeature feat then (1 : UInt64) <<< UInt64.ofNat shift else 0
  f .aes 4 ||| f .sha1 8 ||| f .sha256 12 ||| f .crc32 16 |||
    f .atomics 20 ||| f .sha3 28 ||| f .sm3 32 ||| f .sm4 36 |||
    f .dotprod 40 ||| f .rng 60

/-- Computed ID_AA64MMFR0_EL1 value: PARange and 16-bit ASID support. -/
def Chip.idAa64Mmfr0El1 (c : Chip) : UInt64 :=
  c.parange ||| ((2 : UInt64) <<< 4)

def Chip.idExtRegs (c : Chip) : IdExtRegs :=
  let bit (cond : Bool) (shift : Nat) : UInt64 :=
    if cond then (1 : UInt64) <<< UInt64.ofNat shift else 0
  let feats := c.features
  let has (f : ChipFeature) : Bool := feats.contains f
  let pfr1 := bit (has .mte) 8 ||| bit (has .gcs) 36 ||| bit (has .sme) 24
  let isar1 := bit (has .fp16) 12 |||
    (if has .pauth then
      bit true 4 ||| bit true 8 ||| bit true 24 else 0) |||
    bit (has .atomics) 20 ||| bit (has .bf16) 40 |||
    bit (has .i8mm) 52
  let isar2 := (if has .pauth then bit true 12 ||| bit true 8 else 0) |||
    bit (has .mops) 16 ||| bit (has .hbc) 20 ||| bit (has .rprfm) 48 |||
    bit (has .rpres) 4
  let zfr0 :=
    if !has .sve then 0
    else
      let ver : UInt64 := if has .sve2 then 2 else 1
      ver ||| bit (has .aes) 4 ||| bit (has .sha3) 8 |||
        bit (has .sha256) 12 ||| bit (has .sm4) 16 |||
        (if has .sve2 then bit true 20 else 0) |||
        bit (has .bf16) 32 ||| bit (has .i8mm) 52
  let smfr0 : UInt64 :=
    if has .sme then 0x80F100FD00000000 else 0
  let pfr2 : UInt64 :=
    bit (has .fpmr) 32 ||| bit (has .mte) 8 ||| bit (has .mte) 4
  let isar3 : UInt64 :=
    (if has .cpa then (2 : UInt64) else 0) ||| bit (has .faminmax) 4 |||
    bit (has .tlbiw) 8
  let mmfr1Base : UInt64 := if has .hdbss then 0x11114 else 0x11112
  let mmfr1 : UInt64 := mmfr1Base ||| bit (has .afp) 44
  let dfr0 : UInt64 := 0x6 ||| bit (has .brbe) 52 ||| bit (has .spe) 32
  let dfr1 : UInt64 := if has .spmu then (2 : UInt64) <<< 32 else 0
  let dfr2 : UInt64 := if has .spe then 0x0000000000110000 else 0
  let fpfr0 : UInt64 := if has .fp8 then 0xF0000003 else 0
  let mvfr1 : UInt64 :=
    if has .fp16 then mvfr1Fp16Value else mvfr1NoFp16Value
  { idAa64Pfr1El1 := pfr1
    idAa64Dfr0El1 := dfr0
    idAa64Dfr1El1 := dfr1
    idAa64Dfr2El1 := dfr2
    idAa64Isar1El1 := isar1
    idAa64Isar2El1 := isar2
    idAa64Pfr2El1 := pfr2
    idAa64Isar3El1 := isar3
    idAa64Mmfr4El1 := 0
    idAa64Mmfr1El1 := mmfr1
    idAa64Mmfr2El1 := 0x11102111111
    idAa64Zfr0El1 := zfr0
    idAa64Smfr0El1 := smfr0
    idAa64Fpfr0El1 := fpfr0
    mvfr0El1 := mvfr0Value
    mvfr1El1 := mvfr1
    mvfr2El1 := mvfr2Value }

/-- Implementation cache line size in bytes. -/
def Chip.cacheLineBytes : Chip → Nat
  | .fujitsuA64fx => 256
  | _ => 64

/-- Maximum SVE vector length in bits, or 0 when SVE is absent. -/
def Chip.maxSveVlBits : Chip → Nat
  | .fujitsuA64fx => 512
  | .neoverseV1 => 256
  | .neoverseN2 => 2048
  | _ => 0

/-- Apply a chip profile to a system-register state. -/
def Chip.applyToSystem (c : Chip) (sys : SystemRegs) : SystemRegs :=
  { sys with
      fgt2 := { sys.fgt2 with midrEl1 := c.midr }
      idAa64Pfr0El1 := c.idAa64Pfr0El1
      idAa64Mmfr0El1 := c.idAa64Mmfr0El1
      idAa64Isar0El1 := c.idAa64Isar0El1
      revidrEl1 := 0
      aidrEl1 := 0 }

/-- Apply a chip profile to a machine state (system registers plus ID extensions). -/
def Chip.applyToMachine (c : Chip) (m : MachineState) : MachineState :=
  { m with
      cpu := { m.cpu with
        featAfp := c.hasFeature .afp
        featRpres := c.hasFeature .rpres }
      sys := c.applyToSystem m.sys
      idExt := c.idExtRegs }

/-- Read a chip-identifying system register from a profile. -/
def Chip.readSysReg? (c : Chip) (id : SysRegId) : Option UInt64 :=
  match id with
  | .midrEl1 => some c.midr
  | .mpidrEl1 => some 0x80000000
  | .idAa64Pfr0El1 => some c.idAa64Pfr0El1
  | .idAa64Mmfr0El1 => some c.idAa64Mmfr0El1
  | .idAa64Isar0El1 => some c.idAa64Isar0El1
  | .idAa64Pfr1El1 => some c.idExtRegs.idAa64Pfr1El1
  | .idAa64Dfr0El1 => some c.idExtRegs.idAa64Dfr0El1
  | .idAa64Dfr1El1 => some c.idExtRegs.idAa64Dfr1El1
  | .idAa64Dfr2El1 => some c.idExtRegs.idAa64Dfr2El1
  | .idAa64Isar1El1 => some c.idExtRegs.idAa64Isar1El1
  | .idAa64Isar2El1 => some c.idExtRegs.idAa64Isar2El1
  | .idAa64Pfr2El1 => some c.idExtRegs.idAa64Pfr2El1
  | .idAa64Isar3El1 => some c.idExtRegs.idAa64Isar3El1
  | .idAa64Mmfr4El1 => some c.idExtRegs.idAa64Mmfr4El1
  | .idAa64Mmfr1El1 => some c.idExtRegs.idAa64Mmfr1El1
  | .idAa64Mmfr2El1 => some c.idExtRegs.idAa64Mmfr2El1
  | .idAa64Zfr0El1 => some c.idExtRegs.idAa64Zfr0El1
  | .idAa64Smfr0El1 => some c.idExtRegs.idAa64Smfr0El1
  | .idAa64Afr0El1 => some c.idExtRegs.idAa64Afr0El1
  | .idAa64Afr1El1 => some c.idExtRegs.idAa64Afr1El1
  | .idAfr0El1 => some c.idExtRegs.idAfr0El1
  | .idAa64Fpfr0El1 => some c.idExtRegs.idAa64Fpfr0El1
  | .mvfr0El1 => some c.idExtRegs.mvfr0El1
  | .mvfr1El1 => some c.idExtRegs.mvfr1El1
  | .mvfr2El1 => some c.idExtRegs.mvfr2El1
  | .idPfr1El1 => some c.idExtRegs.aarch32.idPfr1El1
  | .idPfr2El1 => some c.idExtRegs.aarch32.idPfr2El1
  | .idDfr0El1 => some c.idExtRegs.aarch32.idDfr0El1
  | .idDfr1El1 => some c.idExtRegs.aarch32.idDfr1El1
  | .idMmfr0El1 => some c.idExtRegs.aarch32.idMmfr0El1
  | .idMmfr1El1 => some c.idExtRegs.aarch32.idMmfr1El1
  | .idMmfr2El1 => some c.idExtRegs.aarch32.idMmfr2El1
  | .idMmfr3El1 => some c.idExtRegs.aarch32.idMmfr3El1
  | .idMmfr4El1 => some c.idExtRegs.aarch32.idMmfr4El1
  | .idMmfr5El1 => some c.idExtRegs.aarch32.idMmfr5El1
  | .idIsar0El1 => some c.idExtRegs.aarch32.idIsar0El1
  | .idIsar1El1 => some c.idExtRegs.aarch32.idIsar1El1
  | .idIsar2El1 => some c.idExtRegs.aarch32.idIsar2El1
  | .idIsar3El1 => some c.idExtRegs.aarch32.idIsar3El1
  | .idIsar4El1 => some c.idExtRegs.aarch32.idIsar4El1
  | .idIsar5El1 => some c.idExtRegs.aarch32.idIsar5El1
  | .idIsar6El1 => some c.idExtRegs.aarch32.idIsar6El1
  | .revidrEl1 => some 0
  | .aidrEl1 => some 0
  | .smidrEl1 => some 0
  | _ => none

end Arm64
