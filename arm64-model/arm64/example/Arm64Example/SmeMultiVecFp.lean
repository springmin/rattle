-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2/SME2p2 multi-vector floating-point arithmetic:
    FMAX/FMIN/FMAXNM/FMINNM/FSCALE (in-place Zdn group) and FMUL
    (separate Zd/Zn groups), with zzv single-vector and zzw vector-group
    second sources, for H/S/D elements. -/

def mvfInstr (zzw : Bool) (op : SmeMultiVecOp) (bits nreg : UInt32)
    (dn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.multiVec zzw op bits nreg dn zm)))

def mvfFmulInstr (zzw : Bool) (bits nreg : UInt32)
    (zd zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.multiVec3 zzw .fmul bits nreg zd zn zm)))

def mvfEncodingSamples : List (Instr × UInt32) :=
  [ (mvfInstr false .fmax 16 2 (x 0) (x 2), 0xC162A100)
  , (mvfInstr true .fmax 32 4 (x 4) (x 8), 0xC1A8B904)
  , (mvfInstr false .fmin 64 2 (x 0) (x 14), 0xC1EEA101)
  , (mvfInstr true .fmaxnm 16 4 (x 4) (x 8), 0xC168B924)
  , (mvfInstr false .fminnm 32 2 (x 0) (x 1), 0xC1A1A121)
  , (mvfInstr false .fscale 16 2 (x 0) (x 2), 0xC162A180)
  , (mvfInstr true .fscale 32 4 (x 4) (x 8), 0xC1A8B984)
  , (mvfFmulInstr false 16 2 (x 0) (x 2) (x 4), 0xC168E840)
  , (mvfFmulInstr false 32 4 (x 4) (x 8) (x 12), 0xC1B9E904)
  , (mvfFmulInstr true 64 2 (x 0) (x 2) (x 4), 0xC1E4E440)
  , (mvfFmulInstr true 64 4 (x 4) (x 8) (x 12), 0xC1EDE504)
  ]

theorem sme_multi_vec_fp_encodings :
    mvfEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (mvfInstr true .fminnm 64 4 (x 12) (x 20))) =
      some (mvfInstr true .fminnm 64 4 (x 12) (x 20)) ∧
    decode? (encode (mvfInstr false .fscale 16 2 (x 2) (x 14))) =
      some (mvfInstr false .fscale 16 2 (x 2) (x 14)) ∧
    decode? (encode (mvfFmulInstr false 64 2 (x 6) (x 18) (x 14))) =
      some (mvfFmulInstr false 64 2 (x 6) (x 18) (x 14)) ∧
    decode? (encode (mvfFmulInstr true 32 4 (x 16) (x 24) (x 20))) =
      some (mvfFmulInstr true 32 4 (x 16) (x 24) (x 20)) ∧
    -- size=00 encodes the BFloat16 forms rather than B FP elements.
    decode? 0xC120A100 =
      some (mvfInstr false .bfmax 16 2 (x 0) (x 0)) ∧
    decode? 0xC128E840 =
      some (.vFp (.misc (.smeZtOp
        (.multiVec3 false .bfmul 16 2 (x 0) (x 2) (x 4))))) ∧
    -- FMUL four-register reserved bits and zzw bit 17.
    decode? 0xC1B9E906 = none ∧
    decode? 0xC1B9E944 = none ∧
    decode? 0xC1EFE504 = none := by
  decide +kernel

theorem sme_multi_vec_fp_lane_semantics :
    smeMultiVecLane .fmax 32 0x3F800000 0x40000000 = 0x40000000 ∧
    smeMultiVecLane .fmin 32 0x3F800000 0x40000000 = 0x3F800000 ∧
    smeMultiVecLane .fmax 32 0x7FC00000 0x3F800000 = 0x7FC00000 ∧
    smeMultiVecLane .fmaxnm 32 0x7FC00000 0x3F800000 = 0x3F800000 ∧
    smeMultiVecLane .fminnm 32 0x3F800000 0x7FC00000 = 0x3F800000 ∧
    smeMultiVecLane .fminnm 32 0x7FC00000 0x7FC00000 = 0x7FC00000 ∧
    smeMultiVecLane .fmax 16 0x3C00 0x4000 = 0x4000 ∧
    smeMultiVecLane .fmin 16 0x3C00 0x4000 = 0x3C00 ∧
    smeMultiVecLane .fmaxnm 64 0x7FF8000000000000 0x3FF0000000000000 =
      0x3FF0000000000000 ∧
    smeMultiVecLane .fscale 32 0x3F800000 2 = 0x40800000 ∧
    smeMultiVecLane .fscale 32 0x3F800000 0xFFFFFFFF = 0x3F000000 ∧
    smeMultiVecLane .fscale 16 0x3C00 2 = 0x4400 ∧
    smeMultiVecLane .fscale 64 0x4000000000000000 0xFFFFFFFFFFFFFFFF =
      0x3FF0000000000000 ∧
    smeMultiVec3Lane .fmul 32 0x3FC00000 0x40000000 = 0x40400000 ∧
    smeMultiVec3Lane .fmul 16 0x3C00 0x4000 = 0x4000 ∧
    smeMultiVec3Lane .fmul 64 0x4000000000000000 0x3FE0000000000000 =
      0x3FF0000000000000 := by
  native_decide

def mvfZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def mvfZ32 (l0 l1 : UInt64) : ZReg := mvfZVec 32 [l0, l1]

def mvfSveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

def mvfFmaxSve : SveState :=
  mvfSveFrom 128 (fun r =>
    match r with
    | 0 => mvfZ32 0x3F800000 0xBF800000
    | 1 => mvfZ32 0x40400000 0x00000000
    | 2 => mvfZ32 0x7FC00000 0x40000000
    | 3 => mvfZ32 0x40A00000 0x40800000
    | 4 => mvfZ32 0x40000000 0xC0000000
    | 5 => mvfZ32 0x40800000 0x3F800000
    | 6 => mvfZ32 0x40000000 0x40000000
    | 7 => mvfZ32 0x40000000 0x3F000000
    | _ => ZReg.zero)

def mvfFscaleSve : SveState :=
  mvfSveFrom 128 (fun r =>
    match r with
    | 0 => mvfZ32 0x3F800000 0x40000000
    | 1 => mvfZ32 0x40800000 0x3F000000
    | 2 => mvfZ32 1 0xFFFFFFFF
    | _ => ZReg.zero)

def mvfFmulSve : SveState :=
  mvfSveFrom 128 (fun r =>
    match r with
    | 2 => mvfZ32 0x3FC00000 0x40000000
    | 3 => mvfZ32 0x40800000 0xBF800000
    | 4 => mvfZ32 0x40000000 0x3F000000
    | _ => ZReg.zero)

def mvfFmulZzwSve : SveState :=
  mvfSveFrom 128 (fun r =>
    match r with
    | 8 => mvfZ32 0x3FC00000 0x40000000
    | 9 => mvfZ32 0x40800000 0xBF800000
    | 10 => mvfZ32 0x40000000 0x3F000000
    | 11 => mvfZ32 0x3F000000 0x40400000
    | _ => ZReg.zero)

def mvfVl256Sve : SveState :=
  mvfSveFrom 512 (fun r =>
    match r with
    | 0 => mvfZVec 32 [0, 0, 0, 0, 0, 0, 0, 0x3F800000]
    | 4 => mvfZVec 32 [0, 0, 0, 0, 0, 0, 0, 0x40000000]
    | _ => ZReg.zero)

def mvfSysSve : SveState :=
  mvfSveFrom 512 (fun r =>
    match r with
    | 0 => mvfZVec 32 [0x3F800000, 0, 0, 0, 0, 0, 0, 0x3F800000]
    | 2 => mvfZVec 32 [0x3FC00000, 0, 0, 0, 0, 0, 0, 0x40000000]
    | 4 => mvfZVec 32 [0x40000000, 0, 0, 0, 0, 0, 0, 0x3F000000]
    | _ => ZReg.zero)

theorem sme_multi_vec_fp_group_semantics :
    let fmax := smeMultiVecState true .fmax 32 4 128 0 4 mvfFmaxSve
    let fscale := smeMultiVecState false .fscale 32 2 128 0 2 mvfFscaleSve
    let fmul := smeMultiVec3State false .fmul 32 2 128 0 2 4 mvfFmulSve
    let fmulZzw := smeMultiVec3State true .fmul 32 2 128 12 8 10 mvfFmulZzwSve
    (fmax.getZ (x 0)).getLane 32 0 = 0x40000000 ∧
    (fmax.getZ (x 0)).getLane 32 1 = 0xBF800000 ∧
    (fmax.getZ (x 1)).getLane 32 0 = 0x40800000 ∧
    (fmax.getZ (x 1)).getLane 32 1 = 0x3F800000 ∧
    (fmax.getZ (x 2)).getLane 32 0 = 0x7FC00000 ∧
    (fmax.getZ (x 2)).getLane 32 1 = 0x40000000 ∧
    (fmax.getZ (x 3)).getLane 32 0 = 0x40A00000 ∧
    (fmax.getZ (x 3)).getLane 32 1 = 0x40800000 ∧
    (fmax.getZ (x 4)).getLane 32 0 = 0x40000000 ∧
    (fscale.getZ (x 0)).getLane 32 0 = 0x40000000 ∧
    (fscale.getZ (x 0)).getLane 32 1 = 0x3F800000 ∧
    (fscale.getZ (x 1)).getLane 32 0 = 0x41000000 ∧
    (fscale.getZ (x 1)).getLane 32 1 = 0x3E800000 ∧
    (fscale.getZ (x 2)).getLane 32 0 = 1 ∧
    (fmul.getZ (x 0)).getLane 32 0 = 0x40400000 ∧
    (fmul.getZ (x 0)).getLane 32 1 = 0x3F800000 ∧
    (fmul.getZ (x 1)).getLane 32 0 = 0x41000000 ∧
    (fmul.getZ (x 1)).getLane 32 1 = 0xBF000000 ∧
    (fmul.getZ (x 2)).getLane 32 0 = 0x3FC00000 ∧
    (fmulZzw.getZ (x 12)).getLane 32 0 = 0x40400000 ∧
    (fmulZzw.getZ (x 12)).getLane 32 1 = 0x3F800000 ∧
    (fmulZzw.getZ (x 13)).getLane 32 0 = 0x40000000 ∧
    (fmulZzw.getZ (x 13)).getLane 32 1 = 0xC0400000 ∧
    (fmulZzw.getZ (x 8)).getLane 32 0 = 0x3FC00000 ∧
    (fmulZzw.getZ (x 10)).getLane 32 0 = 0x40000000 := by
  native_decide

def mvfState (smcr : UInt64) (sve : SveState) : State :=
  { pc := 0x2000
    sve := sve
    smcrEl1 := smcr
    sme := { sm := true } }

def mvfRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_multi_vec_fp_exec_semantics :
    let fmax := mvfRun (mvfState (smcrEzt0Bit ||| smcrFa64Bit ||| 15) mvfFmaxSve)
      (mvfInstr true .fmax 32 4 (x 0) (x 4))
    let fmul := mvfRun (mvfState (smcrEzt0Bit ||| smcrFa64Bit ||| 15) mvfFmulSve)
      (mvfFmulInstr false 32 2 (x 0) (x 2) (x 4))
    let s256 := mvfRun (mvfState (smcrEzt0Bit ||| smcrFa64Bit ||| 1) mvfVl256Sve)
      (mvfInstr false .fmax 32 2 (x 0) (x 4))
    fmax.pc = 0x2004 ∧ fmax.sve.vl = 128 ∧
    (fmax.sve.getZ (x 2)).getLane 32 0 = 0x7FC00000 ∧
    (fmax.sve.getZ (x 3)).getLane 32 1 = 0x40800000 ∧
    fmul.pc = 0x2004 ∧ fmul.sve.vl = 128 ∧
    (fmul.sve.getZ (x 0)).getLane 32 0 = 0x40400000 ∧
    (fmul.sve.getZ (x 1)).getLane 32 1 = 0xBF000000 ∧
    (fmul.sve.getZ (x 2)).getLane 32 1 = 0x40000000 ∧
    s256.pc = 0x2004 ∧ s256.sve.vl = 512 ∧
    (s256.sve.getZ (x 0)).getLane 32 7 = 0x40000000 ∧
    (s256.sve.getZ (x 0)).getLane 32 0 = 0 := by
  native_decide

def mvfSystemState (sm : Bool) (cpacr smcr : UInt64)
    (ins : Instr) : MachineState :=
  { cpu := { pc := 0x2000
             mem := Memory.zero.write32 0x2000 (encode ins)
             sve := mvfSysSve
             sme := { sm := sm } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100, smcrEl1 := smcr,
             smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def mvfSystemRun (m : MachineState) : MachineState :=
  match stepSystem m with
  | .running m' => m'
  | _ => {}

theorem sme_multi_vec_fp_system_access_and_exec :
    let fmaxIns := mvfInstr false .fmax 32 2 (x 0) (x 4)
    let fmulIns := mvfFmulInstr false 32 2 (x 0) (x 2) (x 4)
    let notSmFmax := mvfSystemRun (mvfSystemState false 0x03330000 0xC000000F fmaxIns)
    let cpacrOff := mvfSystemRun (mvfSystemState true 0 0xC000000F fmaxIns)
    let allowFmax := mvfSystemRun (mvfSystemState true 0x03330000
      (smcrEzt0Bit ||| smcrFa64Bit ||| 1) fmaxIns)
    let allowFmul := mvfSystemRun (mvfSystemState true 0x03330000
      (smcrEzt0Bit ||| smcrFa64Bit ||| 1) fmulIns)
    notSmFmax.sys.currentEl = .el1 ∧ notSmFmax.cpu.pc = 0x400000 ∧
    notSmFmax.sys.elrEl1 = 0x2000 ∧
    notSmFmax.sys.esrEl1 = esrForSmeAccessTrap .notStreaming ∧
    cpacrOff.sys.currentEl = .el1 ∧ cpacrOff.cpu.pc = 0x400000 ∧
    cpacrOff.sys.elrEl1 = 0x2000 ∧
    cpacrOff.sys.esrEl1 = esrForSmeAccessTrap .accessTrap ∧
    allowFmax.sys.currentEl = .el1 ∧ allowFmax.cpu.pc = 0x2004 ∧
    allowFmax.cpu.sve.vl = 512 ∧
    (allowFmax.cpu.sve.getZ (x 0)).getLane 32 0 = 0x40000000 ∧
    (allowFmax.cpu.sve.getZ (x 0)).getLane 32 7 = 0x3F800000 ∧
    (allowFmax.cpu.sve.getZ (x 4)).getLane 32 7 = 0x3F000000 ∧
    allowFmul.sys.currentEl = .el1 ∧ allowFmul.cpu.pc = 0x2004 ∧
    allowFmul.cpu.sve.vl = 512 ∧
    (allowFmul.cpu.sve.getZ (x 0)).getLane 32 0 = 0x40400000 ∧
    (allowFmul.cpu.sve.getZ (x 0)).getLane 32 7 = 0x3F800000 := by
  native_decide
