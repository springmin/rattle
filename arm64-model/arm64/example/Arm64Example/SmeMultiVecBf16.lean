-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2/SME2.1 multi-vector BFloat16 arithmetic:
    BFMAX/BFMIN/BFMAXNM/BFMINNM/BFSCALE (in-place Zdn groups) and BFMUL
    (distinct Zd/Zn groups), with zzv/zzw and two/four-register groups. -/

def bmvInstr (zzw : Bool) (op : SmeMultiVecOp) (bits nreg : UInt32)
    (dn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.multiVec zzw op bits nreg dn zm)))

def bmvFmulInstr (zzw : Bool) (bits nreg : UInt32)
    (zd zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.multiVec3 zzw .bfmul bits nreg zd zn zm)))

def bmvEncodingSamples : List (Instr × UInt32) :=
  [ (bmvInstr false .bfmax 16 2 (x 0) (x 2), 0xC122A100)
  , (bmvInstr true .bfmax 16 4 (x 4) (x 8), 0xC128B904)
  , (bmvInstr false .bfmin 16 2 (x 0) (x 14), 0xC12EA101)
  , (bmvInstr false .bfmaxnm 16 2 (x 0) (x 2), 0xC122A120)
  , (bmvInstr true .bfminnm 16 4 (x 4) (x 8), 0xC128B925)
  , (bmvInstr false .bfscale 16 2 (x 0) (x 2), 0xC122A180)
  , (bmvInstr true .bfscale 16 4 (x 4) (x 8), 0xC128B984)
  , (bmvFmulInstr false 16 2 (x 0) (x 2) (x 4), 0xC128E840)
  , (bmvFmulInstr false 16 4 (x 4) (x 8) (x 12), 0xC139E904)
  , (bmvFmulInstr true 16 2 (x 0) (x 2) (x 4), 0xC124E440)
  , (bmvFmulInstr true 16 4 (x 4) (x 8) (x 12), 0xC12DE504)
  ]

theorem sme_multi_vec_bf16_encodings :
    bmvEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (bmvInstr true .bfmin 16 4 (x 12) (x 20))) =
      some (bmvInstr true .bfmin 16 4 (x 12) (x 20)) ∧
    decode? (encode (bmvInstr false .bfscale 16 2 (x 2) (x 14))) =
      some (bmvInstr false .bfscale 16 2 (x 2) (x 14)) ∧
    decode? (encode (bmvFmulInstr false 16 2 (x 6) (x 18) (x 14))) =
      some (bmvFmulInstr false 16 2 (x 6) (x 18) (x 14)) ∧
    decode? (encode (bmvFmulInstr true 16 4 (x 16) (x 24) (x 20))) =
      some (bmvFmulInstr true 16 4 (x 16) (x 24) (x 20)) ∧
    -- Four-register reserved bits and zzw bit 17 remain rejected.
    decode? 0xC128B906 = none ∧
    decode? 0xC139E906 = none ∧
    decode? 0xC139E944 = none ∧
    decode? 0xC12FE504 = none := by
  decide +kernel

theorem sme_multi_vec_bf16_lane_semantics :
    smeMultiVecLane .bfmax 16 0x3F80 0x4000 = 0x4000 ∧
    smeMultiVecLane .bfmin 16 0x3F80 0x4000 = 0x3F80 ∧
    smeMultiVecLane .bfmax 16 0x7FC0 0x3F80 = 0x7FC0 ∧
    smeMultiVecLane .bfmaxnm 16 0x7FC0 0x3F80 = 0x3F80 ∧
    smeMultiVecLane .bfminnm 16 0x7FC0 0x3F80 = 0x3F80 ∧
    smeMultiVecLane .bfscale 16 0x3F80 2 = 0x4080 ∧
    smeMultiVecLane .bfscale 16 0x3F80 0xFFFF = 0x3F00 ∧
    smeMultiVecLane .bfscale 16 0x3F00 2 = 0x4000 ∧
    smeMultiVecLane .bfscale 16 0x4080 0xFFFF = 0x4000 ∧
    smeMultiVec3Lane .bfmul 16 0x3FC0 0x4000 = 0x4040 ∧
    smeMultiVec3Lane .bfmul 16 0x4000 0x3F00 = 0x3F80 ∧
    smeMultiVec3Lane .bfmul 16 0xBF80 0x4000 = 0xC000 ∧
    smeMultiVec3Lane .bfmul 16 0x4000 0x4040 = 0x40C0 := by
  native_decide

def bmvZ16Vec (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane 16 i v)
  go 0 vals ZReg.zero

def bmvSveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

def bmvFmaxSve : SveState :=
  bmvSveFrom 128 (fun r =>
    match r with
    | 0 => bmvZ16Vec [0x3F80, 0xBF80]
    | 1 => bmvZ16Vec [0x4040, 0x0000]
    | 2 => bmvZ16Vec [0x7FC0, 0x4000]
    | 3 => bmvZ16Vec [0x40A0, 0x4080]
    | 4 => bmvZ16Vec [0x4000, 0xC000]
    | 5 => bmvZ16Vec [0x4080, 0x3F80]
    | 6 => bmvZ16Vec [0x4000, 0x4000]
    | 7 => bmvZ16Vec [0x4000, 0x3F00]
    | _ => ZReg.zero)

def bmvFscaleSve : SveState :=
  bmvSveFrom 128 (fun r =>
    match r with
    | 0 => bmvZ16Vec [0x3F80, 0x4000]
    | 1 => bmvZ16Vec [0x3F00, 0x4080]
    | 2 => bmvZ16Vec [2, 0xFFFF]
    | _ => ZReg.zero)

def bmvFmulSve : SveState :=
  bmvSveFrom 128 (fun r =>
    match r with
    | 2 => bmvZ16Vec [0x3FC0, 0x4000]
    | 3 => bmvZ16Vec [0x4080, 0xBF80]
    | 4 => bmvZ16Vec [0x4000, 0x3F00]
    | _ => ZReg.zero)

def bmvFmulZzwSve : SveState :=
  bmvSveFrom 128 (fun r =>
    match r with
    | 8 => bmvZ16Vec [0x3FC0, 0x4000]
    | 9 => bmvZ16Vec [0x4080, 0xBF80]
    | 10 => bmvZ16Vec [0x4000, 0x3F00]
    | 11 => bmvZ16Vec [0x3F00, 0x4040]
    | _ => ZReg.zero)

def bmvVl256Sve : SveState :=
  bmvSveFrom 512 (fun r =>
    match r with
    | 0 => bmvZ16Vec [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x3F80]
    | 4 => bmvZ16Vec [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4040]
    | _ => ZReg.zero)

def bmvSysSve : SveState :=
  bmvSveFrom 512 (fun r =>
    match r with
    | 0 => bmvZ16Vec [0x3F80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x3F80]
    | 2 => bmvZ16Vec [0x3FC0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4000]
    | 4 => bmvZ16Vec [0x4000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x3F00]
    | _ => ZReg.zero)

theorem sme_multi_vec_bf16_group_semantics :
    let fmax := smeMultiVecState true .bfmax 16 4 128 0 4 bmvFmaxSve
    let fscale := smeMultiVecState false .bfscale 16 2 128 0 2 bmvFscaleSve
    let fmul := smeMultiVec3State false .bfmul 16 2 128 0 2 4 bmvFmulSve
    let fmulZzw := smeMultiVec3State true .bfmul 16 2 128 12 8 10 bmvFmulZzwSve
    (fmax.getZ (x 0)).getLane 16 0 = 0x4000 ∧
    (fmax.getZ (x 0)).getLane 16 1 = 0xBF80 ∧
    (fmax.getZ (x 1)).getLane 16 0 = 0x4080 ∧
    (fmax.getZ (x 1)).getLane 16 1 = 0x3F80 ∧
    (fmax.getZ (x 2)).getLane 16 0 = 0x7FC0 ∧
    (fmax.getZ (x 2)).getLane 16 1 = 0x4000 ∧
    (fmax.getZ (x 3)).getLane 16 0 = 0x40A0 ∧
    (fmax.getZ (x 3)).getLane 16 1 = 0x4080 ∧
    (fmax.getZ (x 4)).getLane 16 0 = 0x4000 ∧
    (fscale.getZ (x 0)).getLane 16 0 = 0x4080 ∧
    (fscale.getZ (x 0)).getLane 16 1 = 0x3F80 ∧
    (fscale.getZ (x 1)).getLane 16 0 = 0x4000 ∧
    (fscale.getZ (x 1)).getLane 16 1 = 0x4000 ∧
    (fscale.getZ (x 2)).getLane 16 0 = 2 ∧
    (fmul.getZ (x 0)).getLane 16 0 = 0x4040 ∧
    (fmul.getZ (x 0)).getLane 16 1 = 0x3F80 ∧
    (fmul.getZ (x 1)).getLane 16 0 = 0x4100 ∧
    (fmul.getZ (x 1)).getLane 16 1 = 0xBF00 ∧
    (fmul.getZ (x 2)).getLane 16 0 = 0x3FC0 ∧
    (fmulZzw.getZ (x 12)).getLane 16 0 = 0x4040 ∧
    (fmulZzw.getZ (x 12)).getLane 16 1 = 0x3F80 ∧
    (fmulZzw.getZ (x 13)).getLane 16 0 = 0x4000 ∧
    (fmulZzw.getZ (x 13)).getLane 16 1 = 0xC040 ∧
    (fmulZzw.getZ (x 8)).getLane 16 0 = 0x3FC0 ∧
    (fmulZzw.getZ (x 10)).getLane 16 0 = 0x4000 := by
  native_decide

def bmvState (smcr : UInt64) (sve : SveState) : State :=
  { pc := 0x2000
    sve := sve
    smcrEl1 := smcr
    sme := { sm := true } }

def bmvRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_multi_vec_bf16_exec_semantics :
    let bfmax := bmvRun (bmvState (smcrEzt0Bit ||| smcrFa64Bit ||| 15) bmvFmaxSve)
      (bmvInstr true .bfmax 16 4 (x 0) (x 4))
    let bfmul := bmvRun (bmvState (smcrEzt0Bit ||| smcrFa64Bit ||| 15) bmvFmulSve)
      (bmvFmulInstr false 16 2 (x 0) (x 2) (x 4))
    let s256 := bmvRun (bmvState (smcrEzt0Bit ||| smcrFa64Bit ||| 1) bmvVl256Sve)
      (bmvInstr false .bfmax 16 2 (x 0) (x 4))
    bfmax.pc = 0x2004 ∧ bfmax.sve.vl = 128 ∧
    (bfmax.sve.getZ (x 2)).getLane 16 0 = 0x7FC0 ∧
    (bfmax.sve.getZ (x 3)).getLane 16 1 = 0x4080 ∧
    bfmul.pc = 0x2004 ∧ bfmul.sve.vl = 128 ∧
    (bfmul.sve.getZ (x 0)).getLane 16 0 = 0x4040 ∧
    (bfmul.sve.getZ (x 1)).getLane 16 1 = 0xBF00 ∧
    (bfmul.sve.getZ (x 2)).getLane 16 1 = 0x4000 ∧
    s256.pc = 0x2004 ∧ s256.sve.vl = 512 ∧
    (s256.sve.getZ (x 0)).getLane 16 15 = 0x4040 ∧
    (s256.sve.getZ (x 0)).getLane 16 0 = 0 := by
  native_decide

def bmvSystemState (sm : Bool) (cpacr smcr : UInt64)
    (ins : Instr) : MachineState :=
  { cpu := { pc := 0x2000
             mem := Memory.zero.write32 0x2000 (encode ins)
             sve := bmvSysSve
             sme := { sm := sm } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100, smcrEl1 := smcr,
             smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def bmvSystemRun (m : MachineState) : MachineState :=
  match stepSystem m with
  | .running m' => m'
  | _ => {}

theorem sme_multi_vec_bf16_system_access_and_exec :
    let bfmaxIns := bmvInstr false .bfmax 16 2 (x 0) (x 4)
    let bfmulIns := bmvFmulInstr false 16 2 (x 0) (x 2) (x 4)
    let notSm := bmvSystemRun (bmvSystemState false 0x03330000 0xC000000F bfmaxIns)
    let cpacrOff := bmvSystemRun (bmvSystemState true 0 0xC000000F bfmaxIns)
    let allowBfmax := bmvSystemRun (bmvSystemState true 0x03330000
      (smcrEzt0Bit ||| smcrFa64Bit ||| 1) bfmaxIns)
    let allowBfmul := bmvSystemRun (bmvSystemState true 0x03330000
      (smcrEzt0Bit ||| smcrFa64Bit ||| 1) bfmulIns)
    notSm.sys.currentEl = .el1 ∧ notSm.cpu.pc = 0x400000 ∧
    notSm.sys.elrEl1 = 0x2000 ∧
    notSm.sys.esrEl1 = esrForSmeAccessTrap .notStreaming ∧
    cpacrOff.sys.currentEl = .el1 ∧ cpacrOff.cpu.pc = 0x400000 ∧
    cpacrOff.sys.elrEl1 = 0x2000 ∧
    cpacrOff.sys.esrEl1 = esrForSmeAccessTrap .accessTrap ∧
    allowBfmax.sys.currentEl = .el1 ∧ allowBfmax.cpu.pc = 0x2004 ∧
    allowBfmax.cpu.sve.vl = 512 ∧
    (allowBfmax.cpu.sve.getZ (x 0)).getLane 16 0 = 0x4000 ∧
    (allowBfmax.cpu.sve.getZ (x 0)).getLane 16 15 = 0x3F80 ∧
    (allowBfmax.cpu.sve.getZ (x 4)).getLane 16 15 = 0x3F00 ∧
    allowBfmul.sys.currentEl = .el1 ∧ allowBfmul.cpu.pc = 0x2004 ∧
    allowBfmul.cpu.sve.vl = 512 ∧
    (allowBfmul.cpu.sve.getZ (x 0)).getLane 16 0 = 0x4040 ∧
    (allowBfmul.cpu.sve.getZ (x 0)).getLane 16 15 = 0x3F80 := by
  native_decide
