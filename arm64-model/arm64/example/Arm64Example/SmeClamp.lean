-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 multi-vector clamp instructions FCLAMP/UCLAMP/SCLAMP/BFCLAMP:
    destination 2/4-register group used as third operand, with single source
    vectors Zn and Zm, computing min(max(Zn, Zd), Zm). -/

def clpInstr (kind : SmeClampKind) (bits nreg : UInt32)
    (zd zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.clamp kind bits nreg zd zn zm)))

def clpEncodingSamples : List (Instr × UInt32) :=
  [ (clpInstr .fclamp 16 2 (x 0) (x 2) (x 3), 0xC163C040)
  , (clpInstr .fclamp 32 4 (x 4) (x 8) (x 9), 0xC1A9C904)
  , (clpInstr .sclamp 8 2 (x 0) (x 2) (x 3), 0xC123C440)
  , (clpInstr .sclamp 64 4 (x 4) (x 8) (x 9), 0xC1E9CD04)
  , (clpInstr .uclamp 16 2 (x 0) (x 2) (x 3), 0xC163C441)
  , (clpInstr .uclamp 32 4 (x 4) (x 8) (x 9), 0xC1A9CD05)
  , (clpInstr .bfclamp 16 2 (x 0) (x 2) (x 3), 0xC123C040)
  , (clpInstr .bfclamp 16 4 (x 4) (x 8) (x 9), 0xC129C904)
  ]

theorem sme_clamp_encodings :
    clpEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (clpInstr .fclamp 64 2 (x 30) (x 31) (x 17))) =
      some (clpInstr .fclamp 64 2 (x 30) (x 31) (x 17)) ∧
    decode? (encode (clpInstr .uclamp 8 4 (x 28) (x 31) (x 0))) =
      some (clpInstr .uclamp 8 4 (x 28) (x 31) (x 0)) ∧
    decode? (encode (clpInstr .bfclamp 16 2 (x 16) (x 29) (x 7))) =
      some (clpInstr .bfclamp 16 2 (x 16) (x 29) (x 7)) ∧
    -- Four-register bit 1 reserved.
    decode? 0xC1A9C906 = none ∧
    decode? 0xC129C906 = none := by
  decide +kernel

theorem sme_clamp_lane_semantics :
    smeClampLane .fclamp 32 0x40000000 0x40800000 0x40400000 = 0x40400000 ∧
    smeClampLane .fclamp 32 0x40000000 0x40800000 0x3F800000 = 0x40000000 ∧
    smeClampLane .fclamp 32 0x40000000 0x40400000 0x40800000 = 0x40400000 ∧
    smeClampLane .fclamp 32 0x7FC00000 0x40800000 0x40400000 = 0x40400000 ∧
    smeClampLane .fclamp 32 0x40000000 0x7FC00000 0x40400000 = 0x40400000 ∧
    smeClampLane .fclamp 16 0x3C00 0x4400 0x4000 = 0x4000 ∧
    smeClampLane .sclamp 8 5 10 0x80 = 5 ∧
    smeClampLane .sclamp 8 10 5 0 = 5 ∧
    smeClampLane .sclamp 8 0x80 0x7F 0x80 = 0x80 ∧
    smeClampLane .sclamp 64 0x8000000000000000 0x7FFFFFFFFFFFFFFF
      0x8000000000000000 = 0x8000000000000000 ∧
    smeClampLane .uclamp 8 5 10 0xFF = 10 ∧
    smeClampLane .uclamp 8 10 5 0xFF = 5 ∧
    smeClampLane .uclamp 16 0x8000 0xFFFF 0xFFFF = 0xFFFF ∧
    smeClampLane .bfclamp 16 0x4000 0x4080 0x4040 = 0x4040 ∧
    smeClampLane .bfclamp 16 0x4000 0x4080 0x7FC0 = 0x4000 ∧
    smeClampLane .bfclamp 16 0x3F80 0x4080 0x40A0 = 0x4080 := by
  native_decide

def clpZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def clpSveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

def clpUClampSve : SveState :=
  clpSveFrom 128 (fun r =>
    match r with
    | 0 => clpZVec 8 [0, 50]
    | 1 => clpZVec 8 [20, 250]
    | 2 => clpZVec 8 [7, 150]
    | 3 => clpZVec 8 [255, 255]
    | 8 => clpZVec 8 [5, 200]
    | 9 => clpZVec 8 [10, 100]
    | _ => ZReg.zero)

def clpOverlapSve : SveState :=
  clpSveFrom 128 (fun r =>
    match r with
    | 0 => clpZVec 8 [0, 20]
    | 1 => clpZVec 8 [10, 30]
    | 4 => clpZVec 8 [5, 15]
    | _ => ZReg.zero)

def clpFClampSve : SveState :=
  clpSveFrom 128 (fun r =>
    match r with
    | 0 => clpZVec 32 [0x40400000, 0x40A00000, 0x40400000, 0x40400000]
    | 1 => clpZVec 32 [0x40200000, 0x3F000000, 0x3F800000, 0x40800000]
    | 2 => clpZVec 32 [0x3F800000, 0x40000000, 0x7FC00000, 0x40000000]
    | 3 => clpZVec 32 [0x40800000, 0x40800000, 0x40800000, 0x7FC00000]
    | _ => ZReg.zero)

def clpBfClampSve : SveState :=
  clpSveFrom 128 (fun r =>
    match r with
    | 0 => clpZVec 16 [0x4040, 0x40A0, 0x4040]
    | 1 => clpZVec 16 [0x4020, 0x3F00, 0x3F80]
    | 2 => clpZVec 16 [0x3F80, 0x4000, 0x7FC0]
    | 3 => clpZVec 16 [0x4080, 0x4080, 0x4080]
    | _ => ZReg.zero)

def clpVl256Sve : SveState :=
  clpSveFrom 512 (fun r =>
    match r with
    | 0 => ZReg.zero.setLane 32 7 0x40400000
    | 1 => ZReg.zero.setLane 32 7 0x40A00000
    | 2 => ZReg.zero.setLane 32 7 0x3F800000
    | 3 => ZReg.zero.setLane 32 7 0x40800000
    | _ => ZReg.zero)

theorem sme_clamp_group_semantics :
    let uclamp := smeClampState .uclamp 8 4 128 0 8 9 clpUClampSve
    let overlap := smeClampState .sclamp 8 2 128 0 1 4 clpOverlapSve
    let fclamp := smeClampState .fclamp 32 2 128 0 2 3 clpFClampSve
    let bfclamp := smeClampState .bfclamp 16 2 128 0 2 3 clpBfClampSve
    (uclamp.getZ (x 0)).getLane 8 0 = 5 ∧
    (uclamp.getZ (x 0)).getLane 8 1 = 100 ∧
    (uclamp.getZ (x 1)).getLane 8 0 = 10 ∧
    (uclamp.getZ (x 1)).getLane 8 1 = 100 ∧
    (uclamp.getZ (x 2)).getLane 8 0 = 7 ∧
    (uclamp.getZ (x 2)).getLane 8 1 = 100 ∧
    (uclamp.getZ (x 3)).getLane 8 0 = 10 ∧
    (uclamp.getZ (x 3)).getLane 8 1 = 100 ∧
    (uclamp.getZ (x 8)).getLane 8 0 = 5 ∧
    (uclamp.getZ (x 9)).getLane 8 1 = 100 ∧
    (overlap.getZ (x 0)).getLane 8 0 = 5 ∧
    (overlap.getZ (x 1)).getLane 8 0 = 5 ∧
    (overlap.getZ (x 0)).getLane 8 1 = 15 ∧
    (overlap.getZ (x 1)).getLane 8 1 = 15 ∧
    (fclamp.getZ (x 0)).getLane 32 0 = 0x40400000 ∧
    (fclamp.getZ (x 0)).getLane 32 1 = 0x40800000 ∧
    (fclamp.getZ (x 0)).getLane 32 2 = 0x40400000 ∧
    (fclamp.getZ (x 0)).getLane 32 3 = 0x40400000 ∧
    (fclamp.getZ (x 1)).getLane 32 0 = 0x40200000 ∧
    (fclamp.getZ (x 1)).getLane 32 1 = 0x40000000 ∧
    (fclamp.getZ (x 1)).getLane 32 2 = 0x3F800000 ∧
    (fclamp.getZ (x 1)).getLane 32 3 = 0x40800000 ∧
    (bfclamp.getZ (x 0)).getLane 16 0 = 0x4040 ∧
    (bfclamp.getZ (x 0)).getLane 16 1 = 0x4080 ∧
    (bfclamp.getZ (x 0)).getLane 16 2 = 0x4040 ∧
    (bfclamp.getZ (x 1)).getLane 16 0 = 0x4020 ∧
    (bfclamp.getZ (x 1)).getLane 16 1 = 0x4000 ∧
    (bfclamp.getZ (x 1)).getLane 16 2 = 0x3F80 := by
  native_decide

def clpState (smcr : UInt64) (sve : SveState) : State :=
  { pc := 0x2000
    sve := sve
    smcrEl1 := smcr
    sme := { sm := true } }

def clpRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_clamp_exec_semantics :
    let uclamp := clpRun (clpState (smcrEzt0Bit ||| smcrFa64Bit ||| 15) clpUClampSve)
      (clpInstr .uclamp 8 4 (x 0) (x 8) (x 9))
    let bfclamp := clpRun (clpState (smcrEzt0Bit ||| smcrFa64Bit ||| 15) clpBfClampSve)
      (clpInstr .bfclamp 16 2 (x 0) (x 2) (x 3))
    let s256 := clpRun (clpState (smcrEzt0Bit ||| smcrFa64Bit ||| 1) clpVl256Sve)
      (clpInstr .fclamp 32 2 (x 0) (x 2) (x 3))
    uclamp.pc = 0x2004 ∧ uclamp.sve.vl = 128 ∧
    (uclamp.sve.getZ (x 1)).getLane 8 0 = 10 ∧
    (uclamp.sve.getZ (x 3)).getLane 8 1 = 100 ∧
    bfclamp.pc = 0x2004 ∧ bfclamp.sve.vl = 128 ∧
    (bfclamp.sve.getZ (x 0)).getLane 16 0 = 0x4040 ∧
    (bfclamp.sve.getZ (x 1)).getLane 16 2 = 0x3F80 ∧
    s256.pc = 0x2004 ∧ s256.sve.vl = 512 ∧
    (s256.sve.getZ (x 0)).getLane 32 7 = 0x40400000 ∧
    (s256.sve.getZ (x 1)).getLane 32 7 = 0x40800000 ∧
    (s256.sve.getZ (x 0)).getLane 32 0 = 0 := by
  native_decide

def clpSystemState (sm : Bool) (cpacr smcr : UInt64)
    (ins : Instr) : MachineState :=
  { cpu := { pc := 0x2000
             mem := Memory.zero.write32 0x2000 (encode ins)
             sve := clpVl256Sve
             sme := { sm := sm } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100, smcrEl1 := smcr,
             smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def clpSystemRun (m : MachineState) : MachineState :=
  match stepSystem m with
  | .running m' => m'
  | _ => {}

theorem sme_clamp_system_access_and_exec :
    let ins := clpInstr .fclamp 32 2 (x 0) (x 2) (x 3)
    let notSm := clpSystemRun (clpSystemState false 0x03330000 0xC000000F ins)
    let cpacrOff := clpSystemRun (clpSystemState true 0 0xC000000F ins)
    let allow := clpSystemRun (clpSystemState true 0x03330000
      (smcrEzt0Bit ||| smcrFa64Bit ||| 1) ins)
    notSm.sys.currentEl = .el1 ∧ notSm.cpu.pc = 0x400000 ∧
    notSm.sys.elrEl1 = 0x2000 ∧
    notSm.sys.esrEl1 = esrForSmeAccessTrap .notStreaming ∧
    cpacrOff.sys.currentEl = .el1 ∧ cpacrOff.cpu.pc = 0x400000 ∧
    cpacrOff.sys.elrEl1 = 0x2000 ∧
    cpacrOff.sys.esrEl1 = esrForSmeAccessTrap .accessTrap ∧
    allow.sys.currentEl = .el1 ∧ allow.cpu.pc = 0x2004 ∧
    allow.cpu.sve.vl = 512 ∧
    (allow.cpu.sve.getZ (x 0)).getLane 32 7 = 0x40400000 ∧
    (allow.cpu.sve.getZ (x 1)).getLane 32 7 = 0x40800000 := by
  native_decide
