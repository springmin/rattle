-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 ZA single-vector arithmetic ADD/SUB (to array) in zzv, zzw and zw
    forms over two/four ZA single-vectors selected by W8-W11 and offset. -/

def zaInstr (kind : SmeZaArithKind) (form : SmeZaArithForm)
    (bits nreg : UInt32) (wv : Reg) (offset : UInt32)
    (zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.zaArith kind form bits nreg wv offset zn zm)))

def zaEncodingSamples : List (Instr × UInt32) :=
  [ (zaInstr .add .zzv 32 2 (x 8) 0 (x 0) (x 2), 0xC1221810)
  , (zaInstr .add .zzv 64 4 (x 9) 1 (x 4) (x 8), 0xC1783891)
  , (zaInstr .add .zzw 32 2 (x 10) 2 (x 0) (x 2), 0xC1A25812)
  , (zaInstr .add .zzw 64 4 (x 11) 3 (x 4) (x 8), 0xC1E97893)
  , (zaInstr .add .zw 32 2 (x 8) 0 (x 0) (x 2), 0xC1A01C50)
  , (zaInstr .add .zw 64 4 (x 9) 1 (x 0) (x 4), 0xC1E13C91)
  , (zaInstr .sub .zzv 32 2 (x 8) 0 (x 0) (x 2), 0xC1221818)
  , (zaInstr .sub .zzv 64 4 (x 9) 1 (x 4) (x 8), 0xC1783899)
  , (zaInstr .sub .zzw 32 2 (x 10) 2 (x 0) (x 2), 0xC1A2581A)
  , (zaInstr .sub .zzw 64 4 (x 11) 3 (x 4) (x 8), 0xC1E9789B)
  , (zaInstr .sub .zw 32 2 (x 8) 0 (x 0) (x 2), 0xC1A01C58)
  , (zaInstr .sub .zw 64 4 (x 9) 1 (x 0) (x 4), 0xC1E13C99)
  ]

theorem sme_za_arith_encodings :
    zaEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (zaInstr .add .zzv 64 2 (x 11) 7 (x 31) (x 15))) =
      some (zaInstr .add .zzv 64 2 (x 11) 7 (x 31) (x 15)) ∧
    decode? (encode (zaInstr .sub .zzw 32 4 (x 10) 5 (x 28) (x 24))) =
      some (zaInstr .sub .zzw 32 4 (x 10) 5 (x 28) (x 24)) ∧
    decode? (encode (zaInstr .add .zw 32 2 (x 9) 6 (x 0) (x 30))) =
      some (zaInstr .add .zw 32 2 (x 9) 6 (x 0) (x 30)) ∧
    decode? (encode (zaInstr .sub .zw 64 4 (x 8) 1 (x 0) (x 28))) =
      some (zaInstr .sub .zw 64 4 (x 8) 1 (x 0) (x 28)) := by
  decide +kernel

def zaZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def zaSveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

def zaSetRows (sme : SmeState) : List (Nat × ZReg) → SmeState
  | [] => sme
  | (r, v) :: rest => zaSetRows (smeSetRow sme r v) rest

def zaAddSve : SveState :=
  zaSveFrom 128 (fun r =>
    match r with
    | 31 => zaZVec 32 [1, 2]
    | 0 => zaZVec 32 [10, 20]
    | 4 => zaZVec 32 [100, 200]
    | _ => ZReg.zero)

def zaSubSve : SveState :=
  zaSveFrom 128 (fun r =>
    match r with
    | 31 => zaZVec 32 [300, 400]
    | 0 => zaZVec 32 [500, 600]
    | 4 => zaZVec 32 [100, 50]
    | _ => ZReg.zero)

def zaZzwSve : SveState :=
  zaSveFrom 128 (fun r =>
    match r with
    | 4 => zaZVec 64 [1, 2]
    | 5 => zaZVec 64 [10, 20]
    | 6 => zaZVec 64 [100, 200]
    | 7 => zaZVec 64 [1000, 2000]
    | 12 => zaZVec 64 [5, 6]
    | 13 => zaZVec 64 [7, 8]
    | 14 => zaZVec 64 [9, 10]
    | 15 => zaZVec 64 [11, 12]
    | _ => ZReg.zero)

def zaZwSve : SveState :=
  zaSveFrom 128 (fun r =>
    match r with
    | 4 => zaZVec 32 [100, 50]
    | 5 => zaZVec 32 [200, 300]
    | _ => ZReg.zero)

theorem sme_za_arith_semantics :
    let addZzvSme := zaSetRows
      { sm := true, zaActive := true, za := fun _ => ZReg.zero }
      [(8, zaZVec 32 [999, 888])]
    let addZzv := smeZaArithState false .zzv 32 2 128 5 2 31 4
      zaAddSve addZzvSme
    let subZzv := smeZaArithState true .zzv 32 2 128 5 2 31 4
      zaSubSve addZzvSme
    let addZzw := smeZaArithState false .zzw 64 4 128 1 2 4 12
      zaZzwSve addZzvSme
    let zwSme := zaSetRows
      { sm := true, zaActive := true, za := fun _ => ZReg.zero }
      [(3, zaZVec 32 [1000, 2000]), (11, zaZVec 32 [500, 600]),
       (4, zaZVec 32 [777, 666])]
    let subZw := smeZaArithState true .zw 32 2 128 2 1 0 4
      zaZwSve zwSme
    (smeGetRow addZzv 7).getLane 32 0 = 101 ∧
    (smeGetRow addZzv 7).getLane 32 1 = 202 ∧
    (smeGetRow addZzv 15).getLane 32 0 = 110 ∧
    (smeGetRow addZzv 15).getLane 32 1 = 220 ∧
    (smeGetRow addZzv 8).getLane 32 0 = 999 ∧
    (smeGetRow subZzv 7).getLane 32 0 = 200 ∧
    (smeGetRow subZzv 7).getLane 32 1 = 350 ∧
    (smeGetRow subZzv 15).getLane 32 0 = 400 ∧
    (smeGetRow subZzv 15).getLane 32 1 = 550 ∧
    (smeGetRow addZzw 3).getLane 64 0 = 6 ∧
    (smeGetRow addZzw 3).getLane 64 1 = 8 ∧
    (smeGetRow addZzw 7).getLane 64 0 = 17 ∧
    (smeGetRow addZzw 7).getLane 64 1 = 28 ∧
    (smeGetRow addZzw 11).getLane 64 0 = 109 ∧
    (smeGetRow addZzw 11).getLane 64 1 = 210 ∧
    (smeGetRow addZzw 15).getLane 64 0 = 1011 ∧
    (smeGetRow addZzw 15).getLane 64 1 = 2012 ∧
    (zaZzwSve.getZ (x 4)).getLane 64 0 = 1 ∧
    (smeGetRow subZw 3).getLane 32 0 = 900 ∧
    (smeGetRow subZw 3).getLane 32 1 = 1950 ∧
    (smeGetRow subZw 11).getLane 32 0 = 300 ∧
    (smeGetRow subZw 11).getLane 32 1 = 300 ∧
    (smeGetRow subZw 4).getLane 32 0 = 777 := by
  native_decide

def zaState (wvVal : UInt64) (smcr : UInt64) (sve : SveState)
    (sme : SmeState) : State :=
  { pc := 0x2000
    regs := RegFile.zero.set (x 8) wvVal
    sve := sve
    sme := sme
    smcrEl1 := smcr }

def zaRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_za_arith_exec_semantics :
    let baseSme := zaSetRows
      { sm := true, zaActive := true, za := fun _ => ZReg.zero }
      [(8, zaZVec 32 [999, 888])]
    let addRun := zaRun (zaState 0x0000000500000005
      (smcrEzt0Bit ||| smcrFa64Bit ||| 15)
      zaAddSve baseSme) (zaInstr .add .zzv 32 2 (x 8) 2 (x 31) (x 4))
    let zwSme := zaSetRows
      { sm := true, zaActive := true, za := fun _ => ZReg.zero }
      [(3, zaZVec 32 [1000, 2000]), (11, zaZVec 32 [500, 600])]
    let subRun := zaRun (zaState 2
      (smcrEzt0Bit ||| smcrFa64Bit ||| 15)
      zaZwSve zwSme) (zaInstr .sub .zw 32 2 (x 8) 1 (x 0) (x 4))
    addRun.pc = 0x2004 ∧ addRun.sve.vl = 128 ∧
    (smeGetRow addRun.sme 7).getLane 32 0 = 101 ∧
    (smeGetRow addRun.sme 15).getLane 32 1 = 220 ∧
    (smeGetRow addRun.sme 8).getLane 32 0 = 999 ∧
    subRun.pc = 0x2004 ∧ subRun.sve.vl = 128 ∧
    (smeGetRow subRun.sme 3).getLane 32 0 = 900 ∧
    (smeGetRow subRun.sme 11).getLane 32 1 = 300 := by
  native_decide

def zaSysSve : SveState :=
  zaSveFrom 512 (fun r =>
    match r with
    | 2 => ZReg.zero.setLane 32 7 10
    | 3 => ZReg.zero.setLane 32 7 20
    | 4 => ZReg.zero.setLane 32 7 5
    | _ => ZReg.zero)

def zaSystemState (sm za : Bool) (cpacr smcr : UInt64)
    (ins : Instr) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 8) 5
             mem := Memory.zero.write32 0x2000 (encode ins)
             sve := zaSysSve
             sme := { sm := sm, zaActive := za } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100, smcrEl1 := smcr,
             smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def zaSystemRun (m : MachineState) : MachineState :=
  match stepSystem m with
  | .running m' => m'
  | _ => {}

theorem sme_za_arith_system_access_and_exec :
    let ins := zaInstr .add .zzv 32 2 (x 8) 2 (x 2) (x 4)
    let notSm := zaSystemRun (zaSystemState false true 0x03330000 0xC000000F ins)
    let inactiveZa := zaSystemRun (zaSystemState true false 0x03330000 0xC000000F ins)
    let cpacrOff := zaSystemRun (zaSystemState true true 0 0xC000000F ins)
    let allow := zaSystemRun (zaSystemState true true 0x03330000
      (smcrEzt0Bit ||| smcrFa64Bit ||| 1) ins)
    notSm.sys.currentEl = .el1 ∧ notSm.cpu.pc = 0x400000 ∧
    notSm.sys.elrEl1 = 0x2000 ∧
    notSm.sys.esrEl1 = esrForSmeAccessTrap .notStreaming ∧
    inactiveZa.sys.currentEl = .el1 ∧ inactiveZa.cpu.pc = 0x400000 ∧
    inactiveZa.sys.elrEl1 = 0x2000 ∧
    inactiveZa.sys.esrEl1 = esrForSmeAccessTrap .inactiveZA ∧
    cpacrOff.sys.currentEl = .el1 ∧ cpacrOff.cpu.pc = 0x400000 ∧
    cpacrOff.sys.elrEl1 = 0x2000 ∧
    cpacrOff.sys.esrEl1 = esrForSmeAccessTrap .accessTrap ∧
    allow.sys.currentEl = .el1 ∧ allow.cpu.pc = 0x2004 ∧
    allow.cpu.sve.vl = 512 ∧
    (smeGetRow allow.cpu.sme 7).getLane 32 7 = 15 ∧
    (smeGetRow allow.cpu.sme 23).getLane 32 7 = 25 ∧
    (smeGetRow allow.cpu.sme 7).getLane 32 0 = 0 := by
  native_decide
