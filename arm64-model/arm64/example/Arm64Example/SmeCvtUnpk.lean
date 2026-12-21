-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 multi-vector conversion/rounding (FCVTZS/FCVTZU/SCVTF/UCVTF and
    FRINTA/FRINTM/FRINTN/FRINTP on S groups) and widening unpack
    (SUNPK/UUNPK from B/H/S to H/S/D register groups). -/

def cuCvtInstr (kind : SmeCvtKind) (nreg : UInt32)
    (zd zn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.cvt kind nreg zd zn)))

def cuUnpkInstr (kind : SmeUnpkKind) (bits nreg : UInt32)
    (zd zn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.unpk kind bits nreg zd zn)))

def cuEncodingSamples : List (Instr × UInt32) :=
  [ (cuCvtInstr .fcvtzs 2 (x 0) (x 2), 0xC121E040)
  , (cuCvtInstr .fcvtzu 4 (x 4) (x 8), 0xC131E124)
  , (cuCvtInstr .scvtf 2 (x 0) (x 2), 0xC122E040)
  , (cuCvtInstr .ucvtf 4 (x 4) (x 8), 0xC132E124)
  , (cuCvtInstr .frinta 2 (x 0) (x 2), 0xC1ACE040)
  , (cuCvtInstr .frintm 4 (x 4) (x 8), 0xC1BAE104)
  , (cuCvtInstr .frintn 2 (x 0) (x 2), 0xC1A8E040)
  , (cuCvtInstr .frintp 4 (x 4) (x 8), 0xC1B9E104)
  , (cuUnpkInstr .sunpk 16 2 (x 0) (x 2), 0xC165E040)
  , (cuUnpkInstr .sunpk 32 4 (x 4) (x 8), 0xC1B5E104)
  , (cuUnpkInstr .uunpk 64 2 (x 0) (x 2), 0xC1E5E041)
  , (cuUnpkInstr .uunpk 16 4 (x 4) (x 8), 0xC175E105)
  ]

theorem sme_cvt_unpk_encodings :
    cuEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (cuCvtInstr .frinta 4 (x 16) (x 24))) =
      some (cuCvtInstr .frinta 4 (x 16) (x 24)) ∧
    decode? (encode (cuCvtInstr .ucvtf 2 (x 30) (x 20))) =
      some (cuCvtInstr .ucvtf 2 (x 30) (x 20)) ∧
    decode? (encode (cuUnpkInstr .sunpk 64 4 (x 12) (x 20))) =
      some (cuUnpkInstr .sunpk 64 4 (x 12) (x 20)) ∧
    decode? (encode (cuUnpkInstr .uunpk 32 2 (x 28) (x 31))) =
      some (cuUnpkInstr .uunpk 32 2 (x 28) (x 31)) ∧
    -- Unpack size=00 reserved, and four-register bit 5 / bit 1 fixed zero.
    decode? 0xC125E040 = none ∧
    decode? 0xC1B5E124 = none ∧
    decode? 0xC1B5E106 = none := by
  decide +kernel

theorem sme_cvt_unpk_lane_semantics :
    smeCvtLane .fcvtzs 0x40400000 = 3 ∧
    smeCvtLane .fcvtzs 0xBFC00000 = 0xFFFFFFFF ∧
    smeCvtLane .fcvtzs 0x40300000 = 2 ∧
    smeCvtLane .fcvtzu 0x40800000 = 4 ∧
    smeCvtLane .scvtf 0xFFFFFFFE = 0xC0000000 ∧
    smeCvtLane .ucvtf 3 = 0x40400000 ∧
    smeCvtLane .frinta 0x40200000 = 0x40400000 ∧
    smeCvtLane .frinta 0xC0200000 = 0xC0400000 ∧
    smeCvtLane .frintn 0x40200000 = 0x40000000 ∧
    smeCvtLane .frintn 0x40600000 = 0x40800000 ∧
    smeCvtLane .frintp 0xBFC00000 = 0xBF800000 ∧
    smeCvtLane .frintm 0xBFC00000 = 0xC0000000 ∧
    (smeUnpkHalfZ false 16 128 (ZReg.zero.setLane 8 0 0x80) false).getLane 16 0 =
      0xFF80 ∧
    (smeUnpkHalfZ true 16 128 (ZReg.zero.setLane 8 0 0x80) false).getLane 16 0 =
      0x0080 ∧
    (smeUnpkHalfZ false 32 128 (ZReg.zero.setLane 16 0 0x8000) false).getLane 32 0 =
      0xFFFF8000 ∧
    (smeUnpkHalfZ true 32 128 (ZReg.zero.setLane 16 0 0x8000) false).getLane 32 0 =
      0x00008000 ∧
    (smeUnpkHalfZ false 32 128 (ZReg.zero.setLane 16 4 0x8000) true).getLane 32 0 =
      0xFFFF8000 := by
  native_decide

def cuZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def cuZ32 (l0 l1 l2 l3 : UInt64) : ZReg := cuZVec 32 [l0, l1, l2, l3]

def cuSveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

def cuCvtSve : SveState :=
  cuSveFrom 128 (fun r =>
    match r with
    | 4 => cuZ32 0x3FC00000 0xBFC00000 0x40300000 0xBF000000
    | 5 => cuZ32 0x40800000 0xC0800000 0x00000000 0x41200000
    | 6 => cuZ32 0x3F000000 0xBF000000 0x40600000 0xC0600000
    | 7 => cuZ32 0x42C80000 0xC2C80000 0x3FA00000 0xBFA00000
    | _ => ZReg.zero)

def cuUnpkSve : SveState :=
  cuSveFrom 128 (fun r =>
    match r with
    | 2 => cuZVec 8 [0x80, 0x7F, 0xFF, 0x00, 1, 2, 3, 4,
                     0xFE, 0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70]
    | 8 => cuZVec 16 [0x8000, 0x7FFF, 0xFFFF, 1, 2, 0xFFFE, 3, 0x1234]
    | 9 => cuZVec 16 [0x1111, 0x2222, 0x3333, 0x4444,
                      0x5555, 0x6666, 0x7777, 0x8888]
    | _ => ZReg.zero)

def cuSysSve : SveState :=
  cuSveFrom 512 (fun r =>
    match r with
    | 2 => ZReg.zero.setLane 32 7 0x40400000
    | 10 => ZReg.zero.setLane 8 16 0x80
    | _ => ZReg.zero)

theorem sme_cvt_unpk_group_semantics :
    let cvt := smeCvtState .fcvtzs 4 128 0 4 cuCvtSve
    let sunpk := smeUnpkState false 16 2 128 0 2 cuUnpkSve
    let uunpk := smeUnpkState true 32 4 128 4 8 cuUnpkSve
    (cvt.getZ (x 0)).getLane 32 0 = 1 ∧
    (cvt.getZ (x 0)).getLane 32 1 = 0xFFFFFFFF ∧
    (cvt.getZ (x 0)).getLane 32 2 = 2 ∧
    (cvt.getZ (x 0)).getLane 32 3 = 0 ∧
    (cvt.getZ (x 1)).getLane 32 0 = 4 ∧
    (cvt.getZ (x 1)).getLane 32 1 = 0xFFFFFFFC ∧
    (cvt.getZ (x 1)).getLane 32 3 = 10 ∧
    (cvt.getZ (x 2)).getLane 32 2 = 3 ∧
    (cvt.getZ (x 2)).getLane 32 3 = 0xFFFFFFFD ∧
    (cvt.getZ (x 3)).getLane 32 0 = 100 ∧
    (cvt.getZ (x 3)).getLane 32 1 = 0xFFFFFF9C ∧
    (cvt.getZ (x 3)).getLane 32 2 = 1 ∧
    (cvt.getZ (x 3)).getLane 32 3 = 0xFFFFFFFF ∧
    (cvt.getZ (x 4)).getLane 32 0 = 0x3FC00000 ∧
    (sunpk.getZ (x 0)).getLane 16 0 = 0xFF80 ∧
    (sunpk.getZ (x 0)).getLane 16 1 = 0x007F ∧
    (sunpk.getZ (x 0)).getLane 16 2 = 0xFFFF ∧
    (sunpk.getZ (x 0)).getLane 16 7 = 0x0004 ∧
    (sunpk.getZ (x 1)).getLane 16 0 = 0xFFFE ∧
    (sunpk.getZ (x 1)).getLane 16 1 = 0x0010 ∧
    (sunpk.getZ (x 1)).getLane 16 7 = 0x0070 ∧
    (sunpk.getZ (x 2)).getLane 8 0 = 0x80 ∧
    (uunpk.getZ (x 4)).getLane 32 0 = 0x00008000 ∧
    (uunpk.getZ (x 4)).getLane 32 1 = 0x00007FFF ∧
    (uunpk.getZ (x 4)).getLane 32 2 = 0x0000FFFF ∧
    (uunpk.getZ (x 4)).getLane 32 3 = 0x00000001 ∧
    (uunpk.getZ (x 5)).getLane 32 0 = 0x00000002 ∧
    (uunpk.getZ (x 5)).getLane 32 1 = 0x0000FFFE ∧
    (uunpk.getZ (x 5)).getLane 32 2 = 0x00000003 ∧
    (uunpk.getZ (x 5)).getLane 32 3 = 0x00001234 ∧
    (uunpk.getZ (x 6)).getLane 32 0 = 0x1111 ∧
    (uunpk.getZ (x 6)).getLane 32 3 = 0x4444 ∧
    (uunpk.getZ (x 7)).getLane 32 0 = 0x5555 ∧
    (uunpk.getZ (x 7)).getLane 32 3 = 0x8888 ∧
    (uunpk.getZ (x 8)).getLane 16 0 = 0x8000 := by
  native_decide

def cuState (smcr : UInt64) (sve : SveState) : State :=
  { pc := 0x2000
    sve := sve
    smcrEl1 := smcr
    sme := { sm := true } }

def cuRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_cvt_unpk_exec_semantics :
    let cvt := cuRun (cuState (smcrEzt0Bit ||| smcrFa64Bit ||| 15) cuCvtSve)
      (cuCvtInstr .fcvtzs 4 (x 0) (x 4))
    let sunpk := cuRun (cuState (smcrEzt0Bit ||| smcrFa64Bit ||| 15) cuUnpkSve)
      (cuUnpkInstr .sunpk 16 2 (x 0) (x 2))
    let uunpk := cuRun (cuState (smcrEzt0Bit ||| smcrFa64Bit ||| 15) cuUnpkSve)
      (cuUnpkInstr .uunpk 32 4 (x 4) (x 8))
    let s256 := cuRun (cuState (smcrEzt0Bit ||| smcrFa64Bit ||| 1) cuSysSve)
      (cuCvtInstr .fcvtzs 2 (x 0) (x 2))
    cvt.pc = 0x2004 ∧ cvt.sve.vl = 128 ∧
    (cvt.sve.getZ (x 0)).getLane 32 0 = 1 ∧
    (cvt.sve.getZ (x 3)).getLane 32 1 = 0xFFFFFF9C ∧
    (cvt.sve.getZ (x 4)).getLane 32 0 = 0x3FC00000 ∧
    sunpk.pc = 0x2004 ∧ sunpk.sve.vl = 128 ∧
    (sunpk.sve.getZ (x 0)).getLane 16 0 = 0xFF80 ∧
    (sunpk.sve.getZ (x 1)).getLane 16 0 = 0xFFFE ∧
    (sunpk.sve.getZ (x 2)).getLane 8 0 = 0x80 ∧
    uunpk.pc = 0x2004 ∧ uunpk.sve.vl = 128 ∧
    (uunpk.sve.getZ (x 4)).getLane 32 0 = 0x8000 ∧
    (uunpk.sve.getZ (x 5)).getLane 32 1 = 0xFFFE ∧
    (uunpk.sve.getZ (x 6)).getLane 32 3 = 0x4444 ∧
    (uunpk.sve.getZ (x 7)).getLane 32 3 = 0x8888 ∧
    s256.pc = 0x2004 ∧ s256.sve.vl = 512 ∧
    (s256.sve.getZ (x 0)).getLane 32 7 = 3 := by
  native_decide

def cuSystemState (sm : Bool) (cpacr smcr : UInt64)
    (ins : Instr) : MachineState :=
  { cpu := { pc := 0x2000
             mem := Memory.zero.write32 0x2000 (encode ins)
             sve := cuSysSve
             sme := { sm := sm } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100, smcrEl1 := smcr,
             smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def cuSystemRun (m : MachineState) : MachineState :=
  match stepSystem m with
  | .running m' => m'
  | _ => {}

theorem sme_cvt_unpk_system_access_and_exec :
    let cvtIns := cuCvtInstr .fcvtzs 2 (x 0) (x 2)
    let unpkIns := cuUnpkInstr .sunpk 16 2 (x 0) (x 10)
    let notSmCvt := cuSystemRun (cuSystemState false 0x03330000 0xC000000F cvtIns)
    let cpacrOff := cuSystemRun (cuSystemState true 0 0xC000000F cvtIns)
    let allowCvt := cuSystemRun (cuSystemState true 0x03330000
      (smcrEzt0Bit ||| smcrFa64Bit ||| 1) cvtIns)
    let allowUnpk := cuSystemRun (cuSystemState true 0x03330000
      (smcrEzt0Bit ||| smcrFa64Bit ||| 1) unpkIns)
    notSmCvt.sys.currentEl = .el1 ∧ notSmCvt.cpu.pc = 0x400000 ∧
    notSmCvt.sys.elrEl1 = 0x2000 ∧
    notSmCvt.sys.esrEl1 = esrForSmeAccessTrap .notStreaming ∧
    cpacrOff.sys.currentEl = .el1 ∧ cpacrOff.cpu.pc = 0x400000 ∧
    cpacrOff.sys.elrEl1 = 0x2000 ∧
    cpacrOff.sys.esrEl1 = esrForSmeAccessTrap .accessTrap ∧
    allowCvt.sys.currentEl = .el1 ∧ allowCvt.cpu.pc = 0x2004 ∧
    allowCvt.cpu.sve.vl = 512 ∧
    (allowCvt.cpu.sve.getZ (x 0)).getLane 32 7 = 3 ∧
    allowUnpk.sys.currentEl = .el1 ∧ allowUnpk.cpu.pc = 0x2004 ∧
    allowUnpk.cpu.sve.vl = 512 ∧
    (allowUnpk.cpu.sve.getZ (x 1)).getLane 16 0 = 0xFF80 ∧
    (allowUnpk.cpu.sve.getZ (x 10)).getLane 8 16 = 0x80 := by
  native_decide
