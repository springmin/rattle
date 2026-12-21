-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 FP8 MOP4 quarter-tile outer products: FMOP4A widening 2-way
    FP8->FP16 and widening 4-way FP8->FP32 with FPMR format/scaling and
    CheckFPMREnabled system access checks. -/

def f8mInstr (bits nreg mreg : UInt32) (zn zm : Reg) (da : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.fp8Mop4 bits nreg mreg zn zm da)))

def f8mEncodingSamples : List (Instr × UInt32) :=
  [ (f8mInstr 16 1 1 (x 0) (x 16) 0, 0x80200008)
  , (f8mInstr 16 2 2 (x 6) (x 22) 1, 0x803602C9)
  , (f8mInstr 32 1 2 (x 2) (x 18) 3, 0x80320043)
  , (f8mInstr 32 2 1 (x 12) (x 28) 2, 0x802C0382)
  ]

theorem sme_fp8_mop4_encodings :
    f8mEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (f8mInstr 16 2 1 (x 14) (x 30) 1)) =
      some (f8mInstr 16 2 1 (x 14) (x 30) 1) ∧
    decode? (encode (f8mInstr 32 1 2 (x 8) (x 24) 2)) =
      some (f8mInstr 32 1 2 (x 8) (x 24) 2) := by
  decide +kernel

def f8mZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def f8mSveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

def f8mSetTiles (sme : SmeState) (esize : Nat)
    : List (Nat × Nat × Nat × UInt64) → SmeState
  | [] => sme
  | (tile, r, c, v) :: rest =>
      f8mSetTiles (smeSetTileElemE sme esize tile r c v) esize rest

theorem sme_fp8_mop4_semantics_16 :
    let sve : SveState :=
      f8mSveFrom 128 (fun r =>
        match r with
        | 0 => f8mZVec 16 [0x403C, 0x3C40, 0, 0,
                            0x403C, 0x3C40, 0, 0]
        | 1 => f8mZVec 16 [0x3C38, 0x3C3C, 0x4040, 0x403C,
                            0x403C, 0x3C40, 0, 0]
        | 16 => f8mZVec 16 [0x3C3C, 0x3C40, 0x403C, 0x4040,
                             0x3C3C, 0x3C40, 0x403C, 0x4040]
        | 17 => f8mZVec 16 (List.replicate 8 0x3C3C)
        | _ => ZReg.zero)
    let old := f8mSetTiles { sm := true, zaActive := true } 16
      [(0, 0, 0, 0x4200)]
    let a := smeFp8Mop4State 16 128 2 2 0 16 0 0 sve old
    let b := smeFp8Mop4State 16 128 2 2 0 16 0 1 sve old
    let a1 := smeFp8Mop4State 16 128 2 2 0 16 0 0 sve
      { sm := true, zaActive := true }
    smeGetTileElemE a 16 0 0 0 = 0x4600 ∧
    smeGetTileElemE a 16 0 0 1 = 0x4400 ∧
    smeGetTileElemE a 16 0 1 0 = 0x4200 ∧
    smeGetTileElemE a 16 0 1 1 = 0x4500 ∧
    smeGetTileElemE a 16 0 0 4 = 0x3E00 ∧
    smeGetTileElemE a 16 0 0 5 = 0x4000 ∧
    smeGetTileElemE a 16 0 1 7 = 0x4400 ∧
    smeGetTileElemE a 16 0 4 0 = 0x4200 ∧
    smeGetTileElemE a 16 0 5 1 = 0x4200 ∧
    smeGetTileElemE a 16 0 4 4 = 0x4200 ∧
    smeGetTileElemE a 16 1 0 0 = 0 ∧
    smeGetTileElemE a1 16 0 0 0 = 0x4200 ∧
    smeGetTileElemE a1 16 0 0 1 = 0x4400 := by
  native_decide

theorem sme_fp8_mop4_semantics_32 :
    let sve : SveState :=
      f8mSveFrom 128 (fun r =>
        match r with
        | 0 => f8mZVec 32 [0x3C38403C, 0x383C3C40, 0x3C3C3C3C, 0x40404040]
        | 1 => f8mZVec 32 [0x3C3C3C3C, 0x40404040, 0x3C3C3C3C, 0x40404040]
        | 16 => f8mZVec 32 [0x3C3C3C3C, 0x40404040, 0x3C403C38, 0x403C383C]
        | 17 => f8mZVec 32 [0x3C3C3C3C, 0x40404040, 0x3C3C3C3C, 0x40404040]
        | _ => ZReg.zero)
    let old := f8mSetTiles { sm := true, zaActive := true } 32
      [(0, 0, 0, 0x40400000)]
    let a := smeFp8Mop4State 32 128 2 2 0 16 0 0 sve old
    let d1 := smeFp8Mop4State 32 128 2 2 0 16 1 0 sve old
    smeGetTileElemE a 32 0 0 0 = 0x40F00000 ∧
    smeGetTileElemE a 32 0 0 1 = 0x41100000 ∧
    smeGetTileElemE a 32 0 1 0 = 0x40900000 ∧
    smeGetTileElemE a 32 0 1 1 = 0x41100000 ∧
    smeGetTileElemE a 32 0 0 2 = 0x40900000 ∧
    smeGetTileElemE a 32 0 1 3 = 0x41100000 ∧
    smeGetTileElemE a 32 0 2 0 = 0x40800000 ∧
    smeGetTileElemE a 32 0 3 1 = 0x41800000 ∧
    smeGetTileElemE a 32 0 2 2 = 0x40800000 ∧
    smeGetTileElemE a 32 0 3 3 = 0x41800000 ∧
    smeGetTileElemE d1 32 1 0 0 = 0x40900000 ∧
    smeGetTileElemE d1 32 0 0 0 = 0x40400000 := by
  native_decide

theorem sme_fp8_mop4_fpmr_format :
    let sve : SveState :=
      f8mSveFrom 128 (fun r =>
        match r with
        | 0 => f8mZVec 16 [0x403C, 0, 0, 0, 0, 0, 0, 0]
        | 16 => f8mZVec 16 [0x3C3C, 0, 0, 0, 0, 0, 0, 0]
        | _ => ZReg.zero)
    let zero : SmeState := { sm := true, zaActive := true }
    let old := f8mSetTiles zero 16 [(0, 0, 0, 0x4200)]
    let e5 := smeFp8Mop4State 16 128 1 1 0 16 0 0 sve old
    let e4 := smeFp8Mop4State 16 128 1 1 0 16 0 1 sve old
    -- fpmr=0 E5M2: 1*1 + 2*1 = 3; +3 = 6.0 (0x4600)
    -- fpmr=1 F8S1=E4M3: 1.5*1 + 2*1 = 3.5; +3 = 6.5 (0x4680)
    smeGetTileElemE e5 16 0 0 0 = 0x4600 ∧
    smeGetTileElemE e4 16 0 0 0 = 0x4680 := by
  native_decide

def f8mRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_fp8_mop4_exec_semantics :
    let sve : SveState :=
      f8mSveFrom 128 (fun r =>
        match r with
        | 0 => f8mZVec 16 (List.replicate 8 0x403C)
        | 16 => f8mZVec 16 (List.replicate 8 0x3C3C)
        | _ => ZReg.zero)
    let sme : SmeState := { sm := true, zaActive := true }
    let s : State := { pc := 0x2000, sve := sve, sme := sme }
    let r := f8mRun s (f8mInstr 16 1 1 (x 0) (x 16) 0)
    r.pc = 0x2004 ∧ r.sve.vl = 128 ∧
    smeGetTileElemE r.sme 16 0 0 0 = 0x4200 := by
  native_decide

def f8mSystemState (vl : Nat) (sve : SveState) (sme : SmeState)
    (fpmr : UInt64) (sm za : Bool) (cpacr smcr : UInt64)
    (scr hcrx : UInt64) (ins : Instr) : MachineState :=
  { cpu := { pc := 0x2000
             mem := Memory.zero.write32 0x2000 (encode ins)
             fpmr := fpmr
             sve := { sve with vl := vl }
             sme := { sme with sm := sm, zaActive := za } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100, smcrEl1 := smcr,
             smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             scrEl3 := scr, hcrxEl2 := hcrx,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def f8mSystemRun (m : MachineState) : MachineState :=
  match stepSystem m with
  | .running m' => m'
  | _ => {}

theorem sme_fp8_mop4_system_access_and_exec :
    let ins := f8mInstr 16 1 1 (x 0) (x 16) 0
    let sve : SveState :=
      f8mSveFrom 512 (fun r =>
        match r with
        | 0 => f8mZVec 8 (List.replicate 64 0x3C)
        | 16 => f8mZVec 8 (List.replicate 64 0x3C)
        | _ => ZReg.zero)
    let sme : SmeState := { sm := true, zaActive := true }
    let enabledScr : UInt64 := scrHxenBit ||| scrEnfpmBit
    let noFpmr := f8mSystemRun (f8mSystemState 512 sve sme 0
      true true 0x03330000 (smcrEzt0Bit ||| smcrFa64Bit ||| 1) 0 0 ins)
    let notSm := f8mSystemRun (f8mSystemState 512 sve sme 0
      false true 0x03330000 0xC000000F enabledScr hcrxEnfpmBit ins)
    let inactiveZa := f8mSystemRun (f8mSystemState 512 sve sme 0
      true false 0x03330000 0xC000000F enabledScr hcrxEnfpmBit ins)
    let cpacrOff := f8mSystemRun (f8mSystemState 512 sve sme 0
      true true 0 0xC000000F enabledScr hcrxEnfpmBit ins)
    let allow := f8mSystemRun (f8mSystemState 512 sve sme 0
      true true 0x03330000 (smcrEzt0Bit ||| smcrFa64Bit ||| 1)
      enabledScr hcrxEnfpmBit ins)
    noFpmr.sys.currentEl = .el1 ∧ noFpmr.cpu.pc = 0x400000 ∧
    noFpmr.sys.esrEl1 = esrForUndefinedInstruction ∧
    notSm.sys.currentEl = .el1 ∧ notSm.cpu.pc = 0x400000 ∧
    notSm.sys.esrEl1 = esrForSmeAccessTrap .notStreaming ∧
    inactiveZa.sys.esrEl1 = esrForSmeAccessTrap .inactiveZA ∧
    cpacrOff.sys.esrEl1 = esrForSmeAccessTrap .accessTrap ∧
    allow.sys.currentEl = .el1 ∧ allow.cpu.pc = 0x2004 ∧
    allow.cpu.sve.vl = 512 ∧
    smeGetTileElemE allow.cpu.sme 16 0 0 0 = 0x4000 ∧
    smeGetTileElemE allow.cpu.sme 16 0 15 15 = 0x4000 ∧
    smeGetTileElemE allow.cpu.sme 16 0 16 0 = 0 := by
  native_decide
