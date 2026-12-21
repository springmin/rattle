-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 floating-point/BFloat16 sparse TMOP instructions: FTMOPA
    non-widening .H/.S, BFTMOPA .H, FTMOPA widening 2-way FP16->FP32 and
    BFTMOPA widening BF16->FP32. -/

def tmInstr (kind : SmeTmopFpKind) (zn zm zk : Reg) (index da : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.tmop kind zn zm zk index da)))

def tmEncodingSamples : List (Instr × UInt32) :=
  [ (tmInstr .ftmopaH (x 0) (x 4) (x 20) 0 0, 0x81440008)
  , (tmInstr .ftmopaS (x 0) (x 4) (x 20) 0 0, 0x80440000)
  , (tmInstr .bftmopaH (x 0) (x 4) (x 20) 0 0, 0x81640008)
  , (tmInstr .ftmopaW (x 0) (x 4) (x 20) 0 0, 0x81640000)
  , (tmInstr .bftmopaW (x 0) (x 4) (x 20) 0 0, 0x81440000)
  , (tmInstr .ftmopaH (x 30) (x 31) (x 31) 3 1, 0x815F1FF9)
  , (tmInstr .ftmopaS (x 30) (x 31) (x 31) 3 3, 0x805F1FF3)
  , (tmInstr .bftmopaH (x 30) (x 31) (x 31) 3 1, 0x817F1FF9)
  , (tmInstr .ftmopaW (x 30) (x 31) (x 31) 3 3, 0x817F1FF3)
  , (tmInstr .bftmopaW (x 30) (x 31) (x 31) 3 3, 0x815F1FF3)
  ]

theorem sme_tmop_fp_encodings :
    tmEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (tmInstr .ftmopaH (x 14) (x 7) (x 23) 2 1)) =
      some (tmInstr .ftmopaH (x 14) (x 7) (x 23) 2 1) ∧
    decode? (encode (tmInstr .bftmopaW (x 12) (x 29) (x 28) 1 2)) =
      some (tmInstr .bftmopaW (x 12) (x 29) (x 28) 1 2) := by
  decide +kernel

def tmZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def tmSveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

def tmSetTiles (sme : SmeState) (esize : Nat)
    : List (Nat × Nat × Nat × UInt64) → SmeState
  | [] => sme
  | (tile, r, c, v) :: rest =>
      tmSetTiles (smeSetTileElemE sme esize tile r c v) esize rest

theorem sme_tmop_fp_nonwide_half_and_bf :
    let sve : SveState :=
      tmSveFrom 128 (fun r =>
        match r with
        | 0 => tmZVec 16 [0x4000, 0, 0, 0, 0, 0, 0, 0]
        | 1 => tmZVec 16 [0x4200, 0, 0, 0, 0, 0, 0, 0]
        | 4 => tmZVec 16 [0x4400, 0x4400, 0, 0, 0, 0, 0, 0]
        | 20 => tmZVec 16 [2, 3, 0, 0, 0, 0, 0, 0]
        | _ => ZReg.zero)
    let old := tmSetTiles { sm := true, zaActive := true } 16
      [(0, 0, 0, 0x4500), (0, 0, 1, 0x4500),
       (1, 0, 0, 0x4500), (1, 0, 1, 0x4500)]
    let h0 := smeTmopFpState .ftmopaH 128 0 4 20 0 0 sve old
    let h1 := smeTmopFpState .ftmopaH 128 0 4 20 1 0 sve old
    let hd := smeTmopFpState .ftmopaH 128 0 4 20 0 1 sve old
    -- bit1 selects r=1 (Z1 = 3.0): 5 + 3*4 = 17.0 (0x4C40)
    -- index1 bits are all 1 (lane1=3): both r selected, r=0 wins: 5+2*4=13.0
    smeGetTileElemE h0 16 0 0 0 = 0x4C40 ∧
    smeGetTileElemE h0 16 0 0 1 = 0x4500 ∧
    smeGetTileElemE h1 16 0 0 0 = 0x4A80 ∧
    smeGetTileElemE h0 16 1 0 0 = 0x4500 ∧
    smeGetTileElemE hd 16 1 0 0 = 0x4C40 ∧
    smeGetTileElemE h0 16 0 0 2 = 0 := by
  native_decide

theorem sme_tmop_fp_bftmopa_half :
    let sve : SveState :=
      tmSveFrom 128 (fun r =>
        match r with
        | 0 => tmZVec 16 [0x4000, 0, 0, 0, 0, 0, 0, 0]
        | 1 => tmZVec 16 [0x4040, 0, 0, 0, 0, 0, 0, 0]
        | 4 => tmZVec 16 [0x4080, 0x4080, 0, 0, 0, 0, 0, 0]
        | 20 => tmZVec 16 [2, 0, 0, 0, 0, 0, 0, 0]
        | _ => ZReg.zero)
    let old := tmSetTiles { sm := true, zaActive := true } 16
      [(0, 0, 0, 0x40A0), (0, 0, 1, 0x40A0)]
    let b := smeTmopFpState .bftmopaH 128 0 4 20 0 0 sve old
    smeGetTileElemE b 16 0 0 0 = 0x4188 ∧
    smeGetTileElemE b 16 0 0 1 = 0x40A0 := by
  native_decide

theorem sme_tmop_fp_nonwide_single :
    let sve : SveState :=
      tmSveFrom 128 (fun r =>
        match r with
        | 0 => tmZVec 32 [0x40000000, 0, 0, 0]
        | 1 => tmZVec 32 [0x40400000, 0, 0, 0]
        | 4 => tmZVec 32 [0x40800000, 0x40800000, 0, 0]
        | 20 => tmZVec 32 [2, 0, 0, 0]
        | _ => ZReg.zero)
    let sveBoth : SveState :=
      tmSveFrom 128 (fun r =>
        match r with
        | 0 => tmZVec 32 [0x40000000, 0, 0, 0]
        | 1 => tmZVec 32 [0x40400000, 0, 0, 0]
        | 4 => tmZVec 32 [0x40800000, 0x40800000, 0, 0]
        | 20 => tmZVec 32 [3, 0, 0, 0]
        | _ => ZReg.zero)
    let old := tmSetTiles { sm := true, zaActive := true } 32
      [(0, 0, 0, 0x40A00000), (0, 0, 1, 0x40A00000)]
    let a := smeTmopFpState .ftmopaS 128 0 4 20 0 0 sve old
    let b := smeTmopFpState .ftmopaS 128 0 4 20 0 0 sveBoth old
    -- bit1 only -> select r=1 (3.0): 5+3*4=17.0 (0x41880000)
    -- both bits -> r=0 wins (2.0): 5+2*4=13.0 (0x41500000)
    smeGetTileElemE a 32 0 0 0 = 0x41880000 ∧
    smeGetTileElemE a 32 0 0 1 = 0x40A00000 ∧
    smeGetTileElemE b 32 0 0 0 = 0x41500000 := by
  native_decide

theorem sme_tmop_fp_widening :
    let sveFp : SveState :=
      tmSveFrom 128 (fun r =>
        match r with
        | 0 => tmZVec 16 [0x3C00, 0x4200, 0, 0, 0, 0, 0, 0]
        | 1 => tmZVec 16 [0x4000, 0, 0, 0, 0, 0, 0, 0]
        | 4 => tmZVec 16 [0x4200, 0x4400, 0x4200, 0x4400, 0, 0, 0, 0]
        | 20 => tmZVec 16 [5, 2, 0, 0, 0, 0, 0, 0]
        | _ => ZReg.zero)
    let sveBf : SveState :=
      tmSveFrom 128 (fun r =>
        match r with
        | 0 => tmZVec 16 [0x3F80, 0x4040, 0, 0, 0, 0, 0, 0]
        | 1 => tmZVec 16 [0x4000, 0, 0, 0, 0, 0, 0, 0]
        | 4 => tmZVec 16 [0x4040, 0x4080, 0x4040, 0x4080, 0, 0, 0, 0]
        | 20 => tmZVec 16 [5, 2, 0, 0, 0, 0, 0, 0]
        | _ => ZReg.zero)
    let old := tmSetTiles { sm := true, zaActive := true } 32
      [(0, 0, 0, 0x40A00000), (0, 0, 1, 0x40A00000)]
    let f0 := smeTmopFpState .ftmopaW 128 0 4 20 0 0 sveFp old
    let f1 := smeTmopFpState .ftmopaW 128 0 4 20 1 0 sveFp old
    let b0 := smeTmopFpState .bftmopaW 128 0 4 20 0 0 sveBf old
    let b1 := smeTmopFpState .bftmopaW 128 0 4 20 1 0 sveBf old
    -- index0 selects r0e0 and r1e0: 1*3 + 2*4 = 11; +5 = 16.0
    -- index1 bit1 = r0e1 only: 3*3 = 9; +5 = 14.0
    smeGetTileElemE f0 32 0 0 0 = 0x41800000 ∧
    smeGetTileElemE f0 32 0 0 1 = 0x40A00000 ∧
    smeGetTileElemE f1 32 0 0 0 = 0x41600000 ∧
    smeGetTileElemE b0 32 0 0 0 = 0x41800000 ∧
    smeGetTileElemE b0 32 0 0 1 = 0x40A00000 ∧
    smeGetTileElemE b1 32 0 0 0 = 0x41600000 := by
  native_decide

def tmRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_tmop_fp_exec_semantics :
    let sve : SveState :=
      tmSveFrom 128 (fun r =>
        match r with
        | 0 => tmZVec 16 [0x4000, 0, 0, 0, 0, 0, 0, 0]
        | 1 => tmZVec 16 [0x4200, 0, 0, 0, 0, 0, 0, 0]
        | 4 => tmZVec 16 [0x4400, 0x4400, 0, 0, 0, 0, 0, 0]
        | 20 => tmZVec 16 [2, 0, 0, 0, 0, 0, 0, 0]
        | _ => ZReg.zero)
    let sme := tmSetTiles { sm := true, zaActive := true } 16
      [(0, 0, 0, 0x4500)]
    let s : State := { pc := 0x2000, sve := sve, sme := sme }
    let r := tmRun s (tmInstr .ftmopaH (x 0) (x 4) (x 20) 0 0)
    r.pc = 0x2004 ∧ r.sve.vl = 128 ∧
    smeGetTileElemE r.sme 16 0 0 0 = 0x4C40 := by
  native_decide

def tmSystemState (vl : Nat) (sve : SveState) (sme : SmeState)
    (sm za : Bool) (cpacr smcr : UInt64) (ins : Instr) : MachineState :=
  { cpu := { pc := 0x2000
             mem := Memory.zero.write32 0x2000 (encode ins)
             sve := { sve with vl := vl }
             sme := { sme with sm := sm, zaActive := za } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100, smcrEl1 := smcr,
             smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def tmSystemRun (m : MachineState) : MachineState :=
  match stepSystem m with
  | .running m' => m'
  | _ => {}

theorem sme_tmop_fp_system_access_and_exec :
    let ins := tmInstr .ftmopaH (x 0) (x 4) (x 20) 0 0
    let sve : SveState :=
      tmSveFrom 512 (fun r =>
        match r with
        | 0 => tmZVec 16 (List.replicate 32 0x3C00)
        | 1 => tmZVec 16 (List.replicate 32 0x4000)
        | 4 => tmZVec 16 (List.replicate 32 0x3C00)
        | 20 => tmZVec 16 (List.replicate 32 0xFFFF)
        | _ => ZReg.zero)
    let sme : SmeState := { sm := true, zaActive := true }
    let notSm := tmSystemRun (tmSystemState 512 sve sme
      false true 0x03330000 0xC000000F ins)
    let inactiveZa := tmSystemRun (tmSystemState 512 sve sme
      true false 0x03330000 0xC000000F ins)
    let cpacrOff := tmSystemRun (tmSystemState 512 sve sme
      true true 0 0xC000000F ins)
    let allow := tmSystemRun (tmSystemState 512 sve sme
      true true 0x03330000 (smcrEzt0Bit ||| smcrFa64Bit ||| 1) ins)
    notSm.sys.currentEl = .el1 ∧ notSm.cpu.pc = 0x400000 ∧
    notSm.sys.esrEl1 = esrForSmeAccessTrap .notStreaming ∧
    inactiveZa.sys.esrEl1 = esrForSmeAccessTrap .inactiveZA ∧
    cpacrOff.sys.esrEl1 = esrForSmeAccessTrap .accessTrap ∧
    allow.sys.currentEl = .el1 ∧ allow.cpu.pc = 0x2004 ∧
    allow.cpu.sve.vl = 512 ∧
    smeGetTileElemE allow.cpu.sme 16 0 0 0 = 0x3C00 ∧
    smeGetTileElemE allow.cpu.sme 16 0 15 15 = 0x3C00 ∧
    smeGetTileElemE allow.cpu.sme 16 0 16 0 = 0 := by
  native_decide
