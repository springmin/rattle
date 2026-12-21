-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 FP8 outer products FMOPA widening 2-way FP8->FP16 and widening
    4-way FP8->FP32 with governing predicates and FPMR formats/scaling. -/

def f8pInstr (bits tile pg1 pg2 : UInt32) (zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.fp8Mopa bits tile pg1 pg2 zn zm)))

def f8pEncodingSamples : List (Instr × UInt32) :=
  [ (f8pInstr 16 0 0 0 (x 0) (x 4), 0x80A40008)
  , (f8pInstr 32 0 0 0 (x 0) (x 4), 0x80A40000)
  , (f8pInstr 16 1 7 7 (x 31) (x 31), 0x80BFFFE9)
  , (f8pInstr 32 3 7 7 (x 31) (x 31), 0x80BFFFE3)
  , (f8pInstr 16 1 5 3 (x 12) (x 7), 0x80A77589)
  , (f8pInstr 32 2 2 6 (x 14) (x 29), 0x80BDC9C2)
  ]

theorem sme_fp8_mopa_encodings :
    f8pEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (f8pInstr 16 0 3 4 (x 17) (x 21))) =
      some (f8pInstr 16 0 3 4 (x 17) (x 21)) ∧
    decode? (encode (f8pInstr 32 2 5 1 (x 9) (x 28))) =
      some (f8pInstr 32 2 5 1 (x 9) (x 28)) := by
  decide +kernel

def f8pZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def f8pSve (vl : Nat) (p0 p1 : PReg) (f : Nat → ZReg) : SveState :=
  { vl := vl
    z := fun i => f i.val
    p := fun i =>
      if i.val == 0 then p0 else if i.val == 1 then p1 else PReg.zero }

def f8pSetTiles (sme : SmeState) (esize : Nat)
    : List (Nat × Nat × Nat × UInt64) → SmeState
  | [] => sme
  | (tile, r, c, v) :: rest =>
      f8pSetTiles (smeSetTileElemE sme esize tile r c v) esize rest

theorem sme_fp8_mopa_semantics_16 :
    let zs : Nat → ZReg := fun r =>
      match r with
      | 0 => f8pZVec 8 ([0x3C, 0x40] ++ List.replicate 14 0)
      | 16 => f8pZVec 8 ([0x3C, 0x40] ++ List.replicate 14 0)
      | _ => ZReg.zero
    let sveFull := f8pSve 128 (PReg.zero.setBit 0 |>.setBit 1)
      (PReg.zero.setBit 0 |>.setBit 1) zs
    let svePartial := f8pSve 128 (PReg.zero.setBit 0)
      (PReg.zero.setBit 0 |>.setBit 1) zs
    let sveNone := f8pSve 128 (PReg.zero.setBit 0)
      (PReg.zero.setBit 1) zs
    let old := f8pSetTiles { sm := true, zaActive := true } 16
      [(0, 0, 0, 0x4200), (1, 0, 0, 0x4200)]
    let full := smeFp8MopaState 16 128 0 0 1 0 16 0 sveFull old
    let part := smeFp8MopaState 16 128 0 0 1 0 16 0 svePartial old
    let none := smeFp8MopaState 16 128 0 0 1 0 16 0 sveNone old
    let fmt := smeFp8MopaState 16 128 0 0 1 0 16 1 sveFull old
    let d1 := smeFp8MopaState 16 128 1 0 1 0 16 0 sveFull old
    smeGetTileElemE full 16 0 0 0 = 0x4800 ∧
    smeGetTileElemE part 16 0 0 0 = 0x4400 ∧
    smeGetTileElemE none 16 0 0 0 = 0x4200 ∧
    smeGetTileElemE fmt 16 0 0 0 = 0x4840 ∧
    smeGetTileElemE d1 16 1 0 0 = 0x4800 ∧
    smeGetTileElemE d1 16 0 0 0 = 0x4200 := by
  native_decide

theorem sme_fp8_mopa_semantics_32 :
    let zs : Nat → ZReg := fun r =>
      match r with
      | 0 => f8pZVec 8 ([0x3C, 0x40, 0x42, 0x44,
                          0x40, 0x40, 0x40, 0x40] ++ List.replicate 8 0)
      | 16 => f8pZVec 8 ([0x3C, 0x3C, 0x3C, 0x3C,
                           0x38, 0x38, 0x38, 0x38] ++ List.replicate 8 0)
      | _ => ZReg.zero
    let pAll0 := { (PReg.zero : PReg) with w0 := 0xF }
    let pAll1 := { (PReg.zero : PReg) with w0 := 0xF }
    let pPart0 := { (PReg.zero : PReg) with w0 := 0x3 }
    let pOne0 := { (PReg.zero : PReg) with w0 := 0x1 }
    let pTwo1 := { (PReg.zero : PReg) with w0 := 0x2 }
    let pRow1 := { (PReg.zero : PReg) with w0 := 0xF0 }
    let sveFull := f8pSve 128 pAll0 pAll1 zs
    let svePart := f8pSve 128 pPart0 pAll1 zs
    let sveNone := f8pSve 128 pOne0 pTwo1 zs
    let sveRow1 := f8pSve 128 pRow1 pRow1 zs
    let old := f8pSetTiles { sm := true, zaActive := true } 32
      [(0, 0, 0, 0x40400000)]
    let full := smeFp8MopaState 32 128 0 0 1 0 16 0 sveFull old
    let part := smeFp8MopaState 32 128 0 0 1 0 16 0 svePart old
    let none := smeFp8MopaState 32 128 0 0 1 0 16 0 sveNone old
    let fmt := smeFp8MopaState 32 128 0 0 1 0 16 1 sveFull old
    let r1 := smeFp8MopaState 32 128 0 0 1 0 16 0 sveRow1 old
    smeGetTileElemE full 32 0 0 0 = 0x41500000 ∧
    smeGetTileElemE part 32 0 0 0 = 0x40C00000 ∧
    smeGetTileElemE none 32 0 0 0 = 0x40400000 ∧
    smeGetTileElemE fmt 32 0 0 0 = 0x41400000 ∧
    smeGetTileElemE r1 32 0 1 1 = 0x40800000 ∧
    smeGetTileElemE r1 32 0 0 0 = 0x40400000 := by
  native_decide

def f8pRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_fp8_mopa_exec_semantics :
    let sve : SveState :=
      f8pSve 128 (PReg.zero.setBit 0 |>.setBit 1)
        (PReg.zero.setBit 0 |>.setBit 1)
        (fun r => match r with
          | 0 => f8pZVec 8 ([0x3C, 0x40] ++ List.replicate 14 0)
          | 16 => f8pZVec 8 ([0x3C, 0x40] ++ List.replicate 14 0)
          | _ => ZReg.zero)
    let sme := f8pSetTiles { sm := true, zaActive := true } 16
      [(0, 0, 0, 0x4200)]
    let s : State := { pc := 0x2000, sve := sve, sme := sme }
    let r := f8pRun s (f8pInstr 16 0 0 1 (x 0) (x 16))
    r.pc = 0x2004 ∧ r.sve.vl = 128 ∧
    smeGetTileElemE r.sme 16 0 0 0 = 0x4800 := by
  native_decide

def f8pSystemState (vl : Nat) (sve : SveState) (sme : SmeState)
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

def f8pSystemRun (m : MachineState) : MachineState :=
  match stepSystem m with
  | .running m' => m'
  | _ => {}

theorem sme_fp8_mopa_system_access_and_exec :
    let ins := f8pInstr 16 0 0 1 (x 0) (x 16)
    let sve : SveState :=
      f8pSve 512 { (PReg.zero : PReg) with w0 := 0xFFFFFFFF }
        { (PReg.zero : PReg) with w0 := 0xFFFFFFFF }
        (fun r => match r with
          | 0 => f8pZVec 8 (List.replicate 64 0x3C)
          | 16 => f8pZVec 8 (List.replicate 64 0x3C)
          | _ => ZReg.zero)
    let sme : SmeState := { sm := true, zaActive := true }
    let enabledScr : UInt64 := scrHxenBit ||| scrEnfpmBit
    let noFpmr := f8pSystemRun (f8pSystemState 512 sve sme
      true true 0x03330000 (smcrEzt0Bit ||| smcrFa64Bit ||| 1) 0 0 ins)
    let notSm := f8pSystemRun (f8pSystemState 512 sve sme
      false true 0x03330000 0xC000000F enabledScr hcrxEnfpmBit ins)
    let inactiveZa := f8pSystemRun (f8pSystemState 512 sve sme
      true false 0x03330000 0xC000000F enabledScr hcrxEnfpmBit ins)
    let cpacrOff := f8pSystemRun (f8pSystemState 512 sve sme
      true true 0 0xC000000F enabledScr hcrxEnfpmBit ins)
    let allow := f8pSystemRun (f8pSystemState 512 sve sme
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
