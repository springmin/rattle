-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 multi-vector integer arithmetic (`SMAX`-style) instructions:
    ADD/SMAX/SMIN/UMAX/UMIN/SQDMULH/SRSHL/URSHL over two/four strided Z
    registers with a single second vector (zzv) or matching second group (zzw). -/

def mvInstr (zzw : Bool) (op : SmeMultiVecOp) (bits nreg : UInt32)
    (dn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.multiVec zzw op bits nreg dn zm)))

def mvEncodingSamples : List (Instr × UInt32) :=
  [ (mvInstr false .add 8 2 (x 0) (x 2), 0xC122A300)
  , (mvInstr false .add 32 4 (x 0) (x 5), 0xC1A5AB00)
  , (mvInstr false .smax 16 2 (x 2) (x 4), 0xC164A002)
  , (mvInstr true .smax 64 4 (x 4) (x 8), 0xC1E8B804)
  , (mvInstr false .smin 8 2 (x 2) (x 4), 0xC124A022)
  , (mvInstr true .smin 32 4 (x 4) (x 8), 0xC1A8B824)
  , (mvInstr false .umax 64 2 (x 2) (x 15), 0xC1EFA003)
  , (mvInstr true .umax 8 4 (x 16) (x 20), 0xC134B811)
  , (mvInstr false .umin 16 2 (x 2) (x 14), 0xC16EA023)
  , (mvInstr true .umin 16 4 (x 8) (x 12), 0xC16CB829)
  , (mvInstr false .sqdmulh 32 2 (x 2) (x 4), 0xC1A4A402)
  , (mvInstr true .sqdmulh 64 4 (x 24) (x 28), 0xC1FCBC18)
  , (mvInstr false .srshl 8 2 (x 2) (x 4), 0xC124A222)
  , (mvInstr true .srshl 16 4 (x 28) (x 0), 0xC160BA3C)
  , (mvInstr false .urshl 32 2 (x 6) (x 8), 0xC1A8A227)
  , (mvInstr true .urshl 64 4 (x 8) (x 16), 0xC1F0BA29)
  ]

theorem sme_multi_vec_instruction_encodings :
    mvEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (mvInstr false .smax 32 2 (x 30) (x 15))) =
      some (mvInstr false .smax 32 2 (x 30) (x 15)) ∧
    decode? (encode (mvInstr true .urshl 16 4 (x 28) (x 20))) =
      some (mvInstr true .urshl 16 4 (x 28) (x 20)) ∧
    -- Four-register encodings reserve bit 1, and zzw four-register reserves bit 17.
    decode? 0xC1A5AB02 = none ∧
    decode? 0xC1EAB804 = none := by
  decide +kernel

theorem sme_multi_vec_lane_semantics :
    smeMultiVecLane .add 8 0xFF 2 = 1 ∧
    smeMultiVecLane .add 64 0xFFFFFFFFFFFFFFFF 1 = 0 ∧
    smeMultiVecLane .smax 8 0x80 0x7F = 0x7F ∧
    smeMultiVecLane .smax 32 0x80000000 0x7FFFFFFF = 0x7FFFFFFF ∧
    smeMultiVecLane .smin 8 0x80 0x7F = 0x80 ∧
    smeMultiVecLane .smin 16 0x8000 0x7FFF = 0x8000 ∧
    smeMultiVecLane .umax 8 0x80 0x7F = 0x80 ∧
    smeMultiVecLane .umin 8 0x80 0x7F = 0x7F ∧
    smeMultiVecLane .umax 64 0xFFFFFFFFFFFFFFFF 0x8000000000000000 =
      0xFFFFFFFFFFFFFFFF ∧
    smeMultiVecLane .umin 64 0xFFFFFFFFFFFFFFFF 0x8000000000000000 =
      0x8000000000000000 ∧
    smeMultiVecLane .sqdmulh 16 0x8000 0x8000 = 0x7FFF ∧
    smeMultiVecLane .sqdmulh 16 0x4000 0x4000 = 0x2000 ∧
    smeMultiVecLane .sqdmulh 8 1 0xFF = 0xFF ∧
    smeMultiVecLane .srshl 8 0xFD 0xFF = 0xFF ∧
    smeMultiVecLane .srshl 8 2 1 = 4 ∧
    smeMultiVecLane .srshl 16 0x8000 0x000F = 0 ∧
    smeMultiVecLane .urshl 8 0x81 0xFF = 0x41 ∧
    smeMultiVecLane .urshl 8 0x80 0xF8 = 1 ∧
    smeMultiVecLane .urshl 8 0x80 0xF7 = 0 ∧
    smeMultiVecLane .urshl 8 0x80 0x08 = 0 := by
  native_decide

def mvZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def mvZ32 (l0 l1 l2 l3 : UInt64) : ZReg := mvZVec 32 [l0, l1, l2, l3]

def mvZ8 (l0 l1 : UInt64) : ZReg := mvZVec 8 [l0, l1]

def mvSveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

def mvAddSve : SveState :=
  mvSveFrom 128 (fun r =>
    match r with
    | 0 => mvZ32 1 2 3 4
    | 1 => mvZ32 5 6 7 8
    | 2 => mvZ32 9 10 11 12
    | 3 => mvZ32 13 14 15 16
    | 4 => mvZ32 100 200 300 400
    | 5 => mvZ32 0xAAAA0005 0xBBBB0005 0xCCCC0005 0xDDDD0005
    | _ => ZReg.zero)

def mvCompareSve : SveState :=
  mvSveFrom 128 (fun r =>
    match r with
    | 8 => mvZ8 0x80 0x7F
    | 9 => mvZ8 0x10 0xF0
    | 10 => mvZ8 0x7F 0x80
    | 11 => mvZ8 0xF0 0x10
    | _ => ZReg.zero)

def mvVl256Sve : SveState :=
  mvSveFrom 256 (fun r =>
    match r with
    | 0 => mvZVec 32 [1, 2, 3, 4, 5, 6, 7, 8]
    | 1 => mvZVec 32 [10, 20, 30, 40, 50, 60, 70, 80]
    | 2 => mvZVec 32 [100, 200, 300, 400, 500, 600, 700, 800]
    | _ => ZReg.zero)

theorem sme_multi_vec_group_semantics :
    let add := smeMultiVecState false .add 32 4 128 0 4 mvAddSve
    let comp := smeMultiVecState true .smax 8 2 128 8 10 mvCompareSve
    let vl256 := smeMultiVecState false .add 32 2 256 0 2 mvVl256Sve
    (add.getZ (x 0)).getLane 32 0 = 101 ∧
    (add.getZ (x 0)).getLane 32 3 = 404 ∧
    (add.getZ (x 1)).getLane 32 1 = 206 ∧
    (add.getZ (x 2)).getLane 32 2 = 311 ∧
    (add.getZ (x 3)).getLane 32 3 = 416 ∧
    (add.getZ (x 4)).getLane 32 0 = 100 ∧
    (add.getZ (x 5)).getLane 32 0 = 0xAAAA0005 ∧
    (add.getZ (x 0)).getLane 32 4 = 0 ∧
    (comp.getZ (x 8)).getLane 8 0 = 0x7F ∧
    (comp.getZ (x 8)).getLane 8 1 = 0x7F ∧
    (comp.getZ (x 9)).getLane 8 0 = 0x10 ∧
    (comp.getZ (x 9)).getLane 8 1 = 0x10 ∧
    (comp.getZ (x 10)).getLane 8 0 = 0x7F ∧
    (comp.getZ (x 11)).getLane 8 0 = 0xF0 ∧
    (vl256.getZ (x 0)).getLane 32 7 = 808 ∧
    (vl256.getZ (x 1)).getLane 32 4 = 550 ∧
    (vl256.getZ (x 1)).getLane 32 7 = 880 := by
  native_decide

def mvState (smcr : UInt64) (sve : SveState) : State :=
  { pc := 0x2000
    sve := sve
    smcrEl1 := smcr
    sme := { sm := true } }

def mvRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_multi_vec_exec_semantics :
    let add := mvRun (mvState (smcrEzt0Bit ||| smcrFa64Bit ||| 15) mvAddSve)
      (mvInstr false .add 32 4 (x 0) (x 4))
    let cmp := mvRun (mvState (smcrEzt0Bit ||| smcrFa64Bit ||| 15) mvCompareSve)
      (mvInstr true .smax 8 2 (x 8) (x 10))
    let s256 := mvRun (mvState (smcrEzt0Bit ||| smcrFa64Bit ||| 1)
        { mvVl256Sve with vl := 512 })
      (mvInstr false .add 32 2 (x 0) (x 2))
    add.pc = 0x2004 ∧ add.sve.vl = 128 ∧
    (add.sve.getZ (x 3)).getLane 32 3 = 416 ∧
    (add.sve.getZ (x 4)).getLane 32 0 = 100 ∧
    cmp.pc = 0x2004 ∧
    (cmp.sve.getZ (x 8)).getLane 8 0 = 0x7F ∧
    (cmp.sve.getZ (x 9)).getLane 8 1 = 0x10 ∧
    s256.pc = 0x2004 ∧ s256.sve.vl = 512 ∧
    (s256.sve.getZ (x 0)).getLane 32 7 = 808 ∧
    (s256.sve.getZ (x 1)).getLane 32 7 = 880 ∧
    (s256.sve.getZ (x 2)).getLane 32 0 = 100 := by
  native_decide

def mvSysSve : SveState :=
  mvSveFrom 512 (fun r =>
    match r with
    | 0 => (ZReg.zero.setLane 32 0 1).setLane 32 7 5
    | 1 => (ZReg.zero.setLane 32 0 2).setLane 32 7 7
    | 2 => (ZReg.zero.setLane 32 0 3).setLane 32 7 10
    | _ => ZReg.zero)

def mvSystemState (sm : Bool) (cpacr smcr : UInt64)
    (ins : Instr) : MachineState :=
  { cpu := { pc := 0x2000
             mem := Memory.zero.write32 0x2000 (encode ins)
             sve := mvSysSve
             sme := { sm := sm } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100, smcrEl1 := smcr,
             smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def mvSystemRun (m : MachineState) : MachineState :=
  match stepSystem m with
  | .running m' => m'
  | _ => {}

theorem sme_multi_vec_system_access_and_exec :
    let ins := mvInstr false .add 32 2 (x 0) (x 2)
    let notSm := mvSystemRun (mvSystemState false 0x03330000 0xC000000F ins)
    let cpacrOff := mvSystemRun (mvSystemState true 0 0xC000000F ins)
    let allow := mvSystemRun (mvSystemState true 0x03330000
      (smcrEzt0Bit ||| smcrFa64Bit ||| 1) ins)
    notSm.sys.currentEl = .el1 ∧ notSm.cpu.pc = 0x400000 ∧
    notSm.sys.elrEl1 = 0x2000 ∧
    notSm.sys.esrEl1 = esrForSmeAccessTrap .notStreaming ∧
    cpacrOff.sys.currentEl = .el1 ∧ cpacrOff.cpu.pc = 0x400000 ∧
    cpacrOff.sys.elrEl1 = 0x2000 ∧
    cpacrOff.sys.esrEl1 = esrForSmeAccessTrap .accessTrap ∧
    allow.sys.currentEl = .el1 ∧ allow.cpu.pc = 0x2004 ∧
    allow.cpu.sve.vl = 512 ∧
    (allow.cpu.sve.getZ (x 0)).getLane 32 0 = 4 ∧
    (allow.cpu.sve.getZ (x 0)).getLane 32 7 = 15 ∧
    (allow.cpu.sve.getZ (x 1)).getLane 32 0 = 5 ∧
    (allow.cpu.sve.getZ (x 1)).getLane 32 7 = 17 ∧
    (allow.cpu.sve.getZ (x 2)).getLane 32 7 = 10 := by
  native_decide
