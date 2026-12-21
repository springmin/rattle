-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 FP8 sparse TMOP instructions FTMOPA widening 2-way FP8->FP16 and
    widening 4-way FP8->FP32 with FPMR formats/scaling and indexed sparse
    control selection. -/

def f8tInstr (bits : UInt32) (zn zm zk : Reg) (index da : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.fp8Tmop bits zn zm zk index da)))

def f8tEncodingSamples : List (Instr × UInt32) :=
  [ (f8tInstr 16 (x 0) (x 4) (x 20) 0 0, 0x80640008)
  , (f8tInstr 32 (x 0) (x 4) (x 20) 0 0, 0x80640000)
  , (f8tInstr 16 (x 30) (x 31) (x 31) 3 1, 0x807F1FF9)
  , (f8tInstr 32 (x 30) (x 31) (x 31) 3 3, 0x807F1FF3)
  , (f8tInstr 16 (x 6) (x 22) (x 28) 1 1, 0x807610D9)
  , (f8tInstr 32 (x 6) (x 22) (x 28) 1 2, 0x807610D2)
  ]

theorem sme_fp8_tmop_encodings :
    f8tEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (f8tInstr 16 (x 12) (x 7) (x 23) 2 1)) =
      some (f8tInstr 16 (x 12) (x 7) (x 23) 2 1) ∧
    decode? (encode (f8tInstr 32 (x 14) (x 29) (x 28) 1 2)) =
      some (f8tInstr 32 (x 14) (x 29) (x 28) 1 2) := by
  decide +kernel

def f8tZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def f8tSveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

def f8tSetTiles (sme : SmeState) (esize : Nat)
    : List (Nat × Nat × Nat × UInt64) → SmeState
  | [] => sme
  | (tile, r, c, v) :: rest =>
      f8tSetTiles (smeSetTileElemE sme esize tile r c v) esize rest

theorem sme_fp8_tmop_semantics_16 :
    let sve : SveState :=
      f8tSveFrom 128 (fun r =>
        match r with
        | 0 => f8tZVec 8 ([0x3C, 0x40] ++ List.replicate 14 0x3C)
        | 1 => f8tZVec 8 ([0x38, 0x40] ++ List.replicate 14 0x3C)
        | 16 => f8tZVec 8 ([0x3C, 0x3C, 0x40, 0x3C] ++
                            List.replicate 12 0x3C)
        | 20 => f8tZVec 8 [0x59, 0, 0, 0, 0x01, 0, 0, 0,
                            0, 0, 0, 0, 0, 0, 0, 0]
        | _ => ZReg.zero)
    let old := f8tSetTiles { sm := true, zaActive := true } 16
      [(0, 0, 0, 0x4200)]
    let a := smeFp8TmopState 16 128 0 16 20 0 0 0 sve old
    let a1 := smeFp8TmopState 16 128 0 16 20 1 0 0 sve old
    let f := smeFp8TmopState 16 128 0 16 20 0 0 1 sve old
    let d1 := smeFp8TmopState 16 128 0 16 20 0 1 0 sve old
    smeGetTileElemE a 16 0 0 0 = 0x4600 ∧
    smeGetTileElemE a 16 0 0 1 = 0x4100 ∧
    smeGetTileElemE a1 16 0 0 0 = 0x4400 ∧
    smeGetTileElemE f 16 0 0 0 = 0x4680 ∧
    smeGetTileElemE d1 16 1 0 0 = 0x4200 ∧
    smeGetTileElemE a 16 0 1 0 = 0x4000 := by
  native_decide

theorem sme_fp8_tmop_semantics_32 :
    let sve : SveState :=
      f8tSveFrom 128 (fun r =>
        match r with
        | 0 => f8tZVec 8
            ([0x3C, 0x40, 0x42, 0x44, 0x40, 0x3C, 0x44, 0x42] ++
             List.replicate 8 0x3C)
        | 1 => f8tZVec 8
            ([0x40, 0x42, 0x44, 0x3C, 0x3C, 0x3C, 0x3C, 0x3C] ++
             List.replicate 8 0x3C)
        | 16 => f8tZVec 8
            ([0x3C, 0x3C, 0x3C, 0x3C, 0x3C, 0x40, 0x38, 0x3C] ++
             List.replicate 8 0x3C)
        | 20 => f8tZVec 8 ([0xC3, 0x56] ++ List.replicate 14 0)
        | _ => ZReg.zero)
    let old := f8tSetTiles { sm := true, zaActive := true } 32
      [(0, 0, 0, 0x40400000)]
    let a := smeFp8TmopState 32 128 0 16 20 0 0 0 sve old
    let f := smeFp8TmopState 32 128 0 16 20 0 0 1 sve old
    let d1 := smeFp8TmopState 32 128 0 16 20 0 1 0 sve old
    smeGetTileElemE a 32 0 0 0 = 0x41300000 ∧
    smeGetTileElemE a 32 0 0 1 = 0x41500000 ∧
    smeGetTileElemE a 32 0 1 0 = 0x40A00000 ∧
    smeGetTileElemE f 32 0 0 1 = 0x41300000 ∧
    smeGetTileElemE d1 32 1 0 0 = 0x41000000 ∧
    smeGetTileElemE a 32 2 0 0 = 0 := by
  native_decide

def f8tRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_fp8_tmop_exec_semantics :
    let sve : SveState :=
      f8tSveFrom 128 (fun r =>
        match r with
        | 0 => f8tZVec 8 ([0x3C, 0x40] ++ List.replicate 14 0x3C)
        | 1 => f8tZVec 8 ([0x38, 0x40] ++ List.replicate 14 0x3C)
        | 16 => f8tZVec 8 ([0x3C, 0x3C, 0x40, 0x3C] ++
                             List.replicate 12 0x3C)
        | 20 => f8tZVec 8 [0x59, 0, 0, 0, 1, 0, 0, 0,
                             0, 0, 0, 0, 0, 0, 0, 0]
        | _ => ZReg.zero)
    let sme : SmeState := { sm := true, zaActive := true }
    let s : State := { pc := 0x2000, sve := sve, sme := sme }
    let r := f8tRun s (f8tInstr 16 (x 0) (x 16) (x 20) 0 0)
    r.pc = 0x2004 ∧ r.sve.vl = 128 ∧
    smeGetTileElemE r.sme 16 0 0 0 = 0x4200 ∧
    smeGetTileElemE r.sme 16 0 0 1 = 0x4100 := by
  native_decide

def f8tSystemState (vl : Nat) (sve : SveState) (sme : SmeState)
    (sm za : Bool) (cpacr smcr : UInt64) (scr hcrx : UInt64)
    (ins : Instr) : MachineState :=
  { cpu := { pc := 0x2000
             mem := Memory.zero.write32 0x2000 (encode ins)
             sve := { sve with vl := vl }
             sme := { sme with sm := sm, zaActive := za } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100, smcrEl1 := smcr,
             smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             scrEl3 := scr, hcrxEl2 := hcrx,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def f8tSystemRun (m : MachineState) : MachineState :=
  match stepSystem m with
  | .running m' => m'
  | _ => {}

theorem sme_fp8_tmop_system_access_and_exec :
    let ins := f8tInstr 16 (x 0) (x 16) (x 20) 0 0
    let sve : SveState :=
      f8tSveFrom 512 (fun r =>
        match r with
        | 0 => f8tZVec 8 (List.replicate 64 0x3C)
        | 1 => f8tZVec 8 (List.replicate 64 0x3C)
        | 16 => f8tZVec 8 (List.replicate 64 0x3C)
        | 20 => f8tZVec 8 (List.replicate 64 0xFF)
        | _ => ZReg.zero)
    let sme : SmeState := { sm := true, zaActive := true }
    let enabledScr : UInt64 := scrHxenBit ||| scrEnfpmBit
    let noFpmr := f8tSystemRun (f8tSystemState 512 sve sme
      true true 0x03330000 (smcrEzt0Bit ||| smcrFa64Bit ||| 1) 0 0 ins)
    let notSm := f8tSystemRun (f8tSystemState 512 sve sme
      false true 0x03330000 0xC000000F enabledScr hcrxEnfpmBit ins)
    let inactiveZa := f8tSystemRun (f8tSystemState 512 sve sme
      true false 0x03330000 0xC000000F enabledScr hcrxEnfpmBit ins)
    let cpacrOff := f8tSystemRun (f8tSystemState 512 sve sme
      true true 0 0xC000000F enabledScr hcrxEnfpmBit ins)
    let allow := f8tSystemRun (f8tSystemState 512 sve sme
      true true 0x03330000 (smcrEzt0Bit ||| smcrFa64Bit ||| 1)
      enabledScr hcrxEnfpmBit ins)
    noFpmr.sys.currentEl = .el1 ∧ noFpmr.cpu.pc = 0x400000 ∧
    noFpmr.sys.esrEl1 = esrForUndefinedInstruction ∧
    notSm.sys.esrEl1 = esrForSmeAccessTrap .notStreaming ∧
    inactiveZa.sys.esrEl1 = esrForSmeAccessTrap .inactiveZA ∧
    cpacrOff.sys.esrEl1 = esrForSmeAccessTrap .accessTrap ∧
    allow.sys.currentEl = .el1 ∧ allow.cpu.pc = 0x2004 ∧
    allow.cpu.sve.vl = 512 ∧
    smeGetTileElemE allow.cpu.sme 16 0 0 0 = 0x4000 ∧
    smeGetTileElemE allow.cpu.sme 16 0 15 15 = 0x4000 ∧
    smeGetTileElemE allow.cpu.sme 16 0 16 0 = 0 := by
  native_decide
