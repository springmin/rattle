-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 multi-vector ZIP/UZP instructions over two/four destination
    registers, with 8/16/32/64-bit and 128-bit elements. -/

def zpInstr (kind : SmeZipUzpKind) (bits nreg : UInt32)
    (zd zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.zipUzp kind bits nreg zd zn zm)))

def zpEncodingSamples : List (Instr × UInt32) :=
  [ (zpInstr .zip 8 2 (x 0) (x 2) (x 3), 0xC123D040)
  , (zpInstr .zip 32 4 (x 4) (x 8) (x 0), 0xC1B6E104)
  , (zpInstr .uzp 16 2 (x 0) (x 2) (x 3), 0xC163D041)
  , (zpInstr .uzp 64 4 (x 4) (x 8) (x 0), 0xC1F6E106)
  , (zpInstr .zip 128 2 (x 0) (x 2) (x 3), 0xC123D440)
  , (zpInstr .zip 128 4 (x 4) (x 8) (x 0), 0xC137E104)
  , (zpInstr .uzp 128 2 (x 0) (x 2) (x 3), 0xC123D441)
  , (zpInstr .uzp 128 4 (x 4) (x 8) (x 0), 0xC137E106)
  ]

theorem sme_zip_uzp_encodings :
    zpEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (zpInstr .zip 16 2 (x 30) (x 31) (x 17))) =
      some (zpInstr .zip 16 2 (x 30) (x 31) (x 17)) ∧
    decode? (encode (zpInstr .uzp 64 4 (x 28) (x 20) (x 0))) =
      some (zpInstr .uzp 64 4 (x 28) (x 20) (x 0)) ∧
    decode? (encode (zpInstr .zip 128 2 (x 12) (x 19) (x 7))) =
      some (zpInstr .zip 128 2 (x 12) (x 19) (x 7)) ∧
    decode? (encode (zpInstr .uzp 128 4 (x 16) (x 24) (x 0))) =
      some (zpInstr .uzp 128 4 (x 16) (x 24) (x 0)) := by
  decide +kernel

def zpZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def zpZWords (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setWord i v)
  go 0 vals ZReg.zero

def zpSveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

def zpByteSve : SveState :=
  zpSveFrom 128 (fun r =>
    match r with
    | 2 => zpZVec 8 [1, 2, 3, 4, 5, 6, 7, 8,
                     9, 10, 11, 12, 13, 14, 15, 16]
    | 3 => zpZVec 8 [101, 102, 103, 104, 105, 106, 107, 108,
                     109, 110, 111, 112, 113, 114, 115, 116]
    | _ => ZReg.zero)

def zpZip4Sve : SveState :=
  zpSveFrom 128 (fun r =>
    match r with
    | 4 => zpZVec 32 [1, 2, 3, 4]
    | 5 => zpZVec 32 [11, 12, 13, 14]
    | 6 => zpZVec 32 [21, 22, 23, 24]
    | 7 => zpZVec 32 [31, 32, 33, 34]
    | _ => ZReg.zero)

def zpUzp4Sve : SveState :=
  zpSveFrom 256 (fun r =>
    match r with
    | 4 => zpZVec 32 [0, 1, 2, 3, 4, 5, 6, 7]
    | 5 => zpZVec 32 [10, 11, 12, 13, 14, 15, 16, 17]
    | 6 => zpZVec 32 [20, 21, 22, 23, 24, 25, 26, 27]
    | 7 => zpZVec 32 [30, 31, 32, 33, 34, 35, 36, 37]
    | _ => ZReg.zero)

def zpQ2Sve : SveState :=
  zpSveFrom 512 (fun r =>
    match r with
    | 2 => zpZWords [1, 2, 3, 4, 9, 10, 11, 12]
    | 3 => zpZWords [5, 6, 7, 8, 13, 14, 15, 16]
    | _ => ZReg.zero)

theorem sme_zip_uzp_group_semantics :
    let zip2 := smeZipUzpState .zip 8 2 128 0 2 3 zpByteSve
    let uzp2 := smeZipUzpState .uzp 8 2 128 0 2 3 zpByteSve
    let zip4 := smeZipUzpState .zip 32 4 128 0 4 0 zpZip4Sve
    let uzp4 := smeZipUzpState .uzp 32 4 256 8 4 0 zpUzp4Sve
    let zipQ := smeZipUzpState .zip 128 2 512 0 2 3 zpQ2Sve
    let uzpQ := smeZipUzpState .uzp 128 2 512 0 2 3 zpQ2Sve
    (zip2.getZ (x 0)).getLane 8 0 = 1 ∧
    (zip2.getZ (x 0)).getLane 8 1 = 101 ∧
    (zip2.getZ (x 0)).getLane 8 14 = 8 ∧
    (zip2.getZ (x 0)).getLane 8 15 = 108 ∧
    (zip2.getZ (x 1)).getLane 8 0 = 9 ∧
    (zip2.getZ (x 1)).getLane 8 1 = 109 ∧
    (zip2.getZ (x 1)).getLane 8 15 = 116 ∧
    (zip2.getZ (x 2)).getLane 8 0 = 1 ∧
    (uzp2.getZ (x 0)).getLane 8 0 = 1 ∧
    (uzp2.getZ (x 0)).getLane 8 1 = 3 ∧
    (uzp2.getZ (x 0)).getLane 8 7 = 15 ∧
    (uzp2.getZ (x 0)).getLane 8 8 = 101 ∧
    (uzp2.getZ (x 0)).getLane 8 15 = 115 ∧
    (uzp2.getZ (x 1)).getLane 8 0 = 2 ∧
    (uzp2.getZ (x 1)).getLane 8 7 = 16 ∧
    (uzp2.getZ (x 1)).getLane 8 8 = 102 ∧
    (uzp2.getZ (x 1)).getLane 8 15 = 116 ∧
    (zip4.getZ (x 0)).getLane 32 0 = 1 ∧
    (zip4.getZ (x 0)).getLane 32 1 = 11 ∧
    (zip4.getZ (x 0)).getLane 32 2 = 21 ∧
    (zip4.getZ (x 0)).getLane 32 3 = 31 ∧
    (zip4.getZ (x 1)).getLane 32 0 = 2 ∧
    (zip4.getZ (x 3)).getLane 32 3 = 34 ∧
    (uzp4.getZ (x 8)).getLane 32 0 = 0 ∧
    (uzp4.getZ (x 8)).getLane 32 1 = 4 ∧
    (uzp4.getZ (x 8)).getLane 32 2 = 10 ∧
    (uzp4.getZ (x 8)).getLane 32 7 = 34 ∧
    (uzp4.getZ (x 9)).getLane 32 0 = 1 ∧
    (uzp4.getZ (x 9)).getLane 32 1 = 5 ∧
    (uzp4.getZ (x 9)).getLane 32 7 = 35 ∧
    (zipQ.getZ (x 0)).getWord 0 = 1 ∧
    (zipQ.getZ (x 0)).getWord 1 = 2 ∧
    (zipQ.getZ (x 0)).getWord 2 = 5 ∧
    (zipQ.getZ (x 0)).getWord 3 = 6 ∧
    (zipQ.getZ (x 0)).getWord 4 = 3 ∧
    (zipQ.getZ (x 0)).getWord 7 = 8 ∧
    (zipQ.getZ (x 1)).getWord 0 = 9 ∧
    (zipQ.getZ (x 1)).getWord 3 = 14 ∧
    (zipQ.getZ (x 1)).getWord 4 = 11 ∧
    (zipQ.getZ (x 1)).getWord 7 = 16 ∧
    (uzpQ.getZ (x 0)).getWord 0 = 1 ∧
    (uzpQ.getZ (x 0)).getWord 1 = 2 ∧
    (uzpQ.getZ (x 0)).getWord 2 = 9 ∧
    (uzpQ.getZ (x 0)).getWord 3 = 10 ∧
    (uzpQ.getZ (x 0)).getWord 4 = 5 ∧
    (uzpQ.getZ (x 0)).getWord 7 = 14 ∧
    (uzpQ.getZ (x 1)).getWord 0 = 3 ∧
    (uzpQ.getZ (x 1)).getWord 2 = 11 ∧
    (uzpQ.getZ (x 1)).getWord 4 = 7 ∧
    (uzpQ.getZ (x 1)).getWord 7 = 16 := by
  native_decide

def zpState (smcr : UInt64) (sve : SveState) : State :=
  { pc := 0x2000
    sve := sve
    smcrEl1 := smcr
    sme := { sm := true } }

def zpRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_zip_uzp_exec_semantics :
    let zip2 := zpRun (zpState (smcrEzt0Bit ||| smcrFa64Bit ||| 15) zpByteSve)
      (zpInstr .zip 8 2 (x 0) (x 2) (x 3))
    let zip4 := zpRun (zpState (smcrEzt0Bit ||| smcrFa64Bit ||| 15) zpZip4Sve)
      (zpInstr .zip 32 4 (x 0) (x 4) (x 0))
    let s256 := zpRun (zpState (smcrEzt0Bit ||| smcrFa64Bit ||| 1) zpUzp4Sve)
      (zpInstr .uzp 32 4 (x 8) (x 4) (x 0))
    zip2.pc = 0x2004 ∧ zip2.sve.vl = 128 ∧
    (zip2.sve.getZ (x 0)).getLane 8 0 = 1 ∧
    (zip2.sve.getZ (x 1)).getLane 8 15 = 116 ∧
    zip4.pc = 0x2004 ∧ zip4.sve.vl = 128 ∧
    (zip4.sve.getZ (x 3)).getLane 32 3 = 34 ∧
    s256.pc = 0x2004 ∧ s256.sve.vl = 256 ∧
    (s256.sve.getZ (x 8)).getLane 32 7 = 34 ∧
    (s256.sve.getZ (x 9)).getLane 32 1 = 5 := by
  native_decide

def zpSysSve : SveState :=
  zpSveFrom 512 (fun r =>
    match r with
    | 2 => (ZReg.zero.setLane 8 0 1).setLane 8 16 9
    | 3 => (ZReg.zero.setLane 8 0 2).setLane 8 16 10
    | _ => ZReg.zero)

def zpSystemState (sm : Bool) (cpacr smcr : UInt64)
    (ins : Instr) : MachineState :=
  { cpu := { pc := 0x2000
             mem := Memory.zero.write32 0x2000 (encode ins)
             sve := zpSysSve
             sme := { sm := sm } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100, smcrEl1 := smcr,
             smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def zpSystemRun (m : MachineState) : MachineState :=
  match stepSystem m with
  | .running m' => m'
  | _ => {}

theorem sme_zip_uzp_system_access_and_exec :
    let ins := zpInstr .zip 8 2 (x 0) (x 2) (x 3)
    let notSm := zpSystemRun (zpSystemState false 0x03330000 0xC000000F ins)
    let cpacrOff := zpSystemRun (zpSystemState true 0 0xC000000F ins)
    let allow := zpSystemRun (zpSystemState true 0x03330000
      (smcrEzt0Bit ||| smcrFa64Bit ||| 1) ins)
    notSm.sys.currentEl = .el1 ∧ notSm.cpu.pc = 0x400000 ∧
    notSm.sys.elrEl1 = 0x2000 ∧
    notSm.sys.esrEl1 = esrForSmeAccessTrap .notStreaming ∧
    cpacrOff.sys.currentEl = .el1 ∧ cpacrOff.cpu.pc = 0x400000 ∧
    cpacrOff.sys.elrEl1 = 0x2000 ∧
    cpacrOff.sys.esrEl1 = esrForSmeAccessTrap .accessTrap ∧
    allow.sys.currentEl = .el1 ∧ allow.cpu.pc = 0x2004 ∧
    allow.cpu.sve.vl = 512 ∧
    (allow.cpu.sve.getZ (x 0)).getLane 8 0 = 1 ∧
    (allow.cpu.sve.getZ (x 0)).getLane 8 1 = 2 ∧
    (allow.cpu.sve.getZ (x 1)).getLane 8 0 = 9 ∧
    (allow.cpu.sve.getZ (x 1)).getLane 8 1 = 10 := by
  native_decide
