-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 ZA single-vector SDOT/UDOT/BFDOT multi-vector instructions over
    2/4 selected ZA rows in zzv and zzw forms. -/

def zdInstr (kind : SmeZaDotKind) (form : SmeZaDotForm)
    (bits nreg : UInt32) (wv : Reg) (offset : UInt32)
    (zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.zaDot kind form bits nreg wv offset zn zm)))

def zdEncodingSamples : List (Instr × UInt32) :=
  [ (zdInstr .sdot .zzv 32 2 (x 8) 0 (x 0) (x 2), 0xC1221400)
  , (zdInstr .sdot .zzv 64 4 (x 9) 1 (x 4) (x 8), 0xC1783481)
  , (zdInstr .sdot .zzw 32 2 (x 10) 2 (x 0) (x 2), 0xC1A25402)
  , (zdInstr .sdot .zzw 64 4 (x 11) 3 (x 4) (x 8), 0xC1E97483)
  , (zdInstr .udot .zzv 32 2 (x 8) 0 (x 0) (x 2), 0xC1221410)
  , (zdInstr .udot .zzv 64 4 (x 9) 1 (x 4) (x 8), 0xC1783491)
  , (zdInstr .udot .zzw 32 2 (x 10) 2 (x 0) (x 2), 0xC1A25412)
  , (zdInstr .udot .zzw 64 4 (x 11) 3 (x 4) (x 8), 0xC1E97493)
  , (zdInstr .bfdot .zzv 32 2 (x 8) 0 (x 0) (x 2), 0xC1221010)
  , (zdInstr .bfdot .zzw 32 2 (x 10) 2 (x 0) (x 2), 0xC1A25012)
  , (zdInstr .bfdot .zzv 32 4 (x 9) 1 (x 4) (x 8), 0xC1383091)
  , (zdInstr .bfdot .zzw 32 4 (x 11) 3 (x 4) (x 8), 0xC1A97093)
  ]

theorem sme_za_dot_encodings :
    zdEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (zdInstr .sdot .zzv 64 2 (x 11) 7 (x 31) (x 15))) =
      some (zdInstr .sdot .zzv 64 2 (x 11) 7 (x 31) (x 15)) ∧
    decode? (encode (zdInstr .udot .zzw 32 4 (x 10) 5 (x 28) (x 24))) =
      some (zdInstr .udot .zzw 32 4 (x 10) 5 (x 28) (x 24)) ∧
    decode? (encode (zdInstr .bfdot .zzv 32 2 (x 8) 3 (x 30) (x 13))) =
      some (zdInstr .bfdot .zzv 32 2 (x 8) 3 (x 30) (x 13)) ∧
    decode? (encode (zdInstr .bfdot .zzw 32 4 (x 9) 6 (x 20) (x 28))) =
      some (zdInstr .bfdot .zzw 32 4 (x 9) 6 (x 20) (x 28)) := by
  decide +kernel

def zdZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def zdSveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

def zdSetRows (sme : SmeState) : List (Nat × ZReg) → SmeState
  | [] => sme
  | (r, v) :: rest => zdSetRows (smeSetRow sme r v) rest

def zdDotSve : SveState :=
  zdSveFrom 128 (fun r =>
    match r with
    | 31 => zdZVec 8 [1, 2, 3, 4, 0xFF, 1, 2, 3,
                      0, 0, 0, 0, 0, 0, 0, 0]
    | 0 => zdZVec 8 [10, 20, 30, 40, 1, 1, 1, 1,
                     0, 0, 0, 0, 0, 0, 0, 0]
    | 4 => zdZVec 8 [5, 6, 7, 8, 1, 1, 1, 1,
                     0, 0, 0, 0, 0, 0, 0, 0]
    | _ => ZReg.zero)

def zdDotSme : SmeState :=
  zdSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(7, zdZVec 32 [30, 10, 0, 0]),
     (15, zdZVec 32 [5, 2, 0, 0]),
     (8, zdZVec 32 [999, 0, 0, 0])]

def zdDot64Sve : SveState :=
  zdSveFrom 128 (fun r =>
    match r with
    | 4 => zdZVec 16 [1, 2, 3, 4, 0, 0, 0, 0]
    | 5 => zdZVec 16 [10, 20, 30, 40, 0, 0, 0, 0]
    | 8 => zdZVec 16 [5, 6, 7, 8, 0, 0, 0, 0]
    | 9 => zdZVec 16 [1, 2, 3, 4, 0, 0, 0, 0]
    | _ => ZReg.zero)

def zdBfSve : SveState :=
  zdSveFrom 128 (fun r =>
    match r with
    | 31 => zdZVec 16 [0x3F80, 0x4000, 0x3F00, 0x3F80,
                      0, 0, 0, 0]
    | 0 => zdZVec 16 [0x4000, 0x4000, 0, 0, 0, 0, 0, 0]
    | 4 => zdZVec 16 [0x4000, 0x4040, 0x4000, 0x4080,
                     0, 0, 0, 0]
    | _ => ZReg.zero)

theorem sme_za_dot_semantics :
    let sdot := smeZaDotState .sdot .zzv 32 2 128 5 2 31 4
      zdDotSve zdDotSme
    let udot := smeZaDotState .udot .zzv 32 2 128 5 2 31 4
      zdDotSve zdDotSme
    let sdot64 := smeZaDotState .sdot .zzw 64 4 128 1 2 4 8
      zdDot64Sve { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    let bfdot := smeZaDotState .bfdot .zzv 32 2 128 5 2 31 4
      zdBfSve zdDotSme
    (smeGetRow sdot 7).getLane 32 0 = 100 ∧
    (smeGetRow sdot 7).getLane 32 1 = 15 ∧
    (smeGetRow sdot 15).getLane 32 0 = 705 ∧
    (smeGetRow sdot 15).getLane 32 1 = 6 ∧
    (smeGetRow sdot 8).getLane 32 0 = 999 ∧
    (smeGetRow udot 7).getLane 32 0 = 100 ∧
    (smeGetRow udot 7).getLane 32 1 = 271 ∧
    (smeGetRow udot 15).getLane 32 0 = 705 ∧
    (smeGetRow udot 15).getLane 32 1 = 6 ∧
    (smeGetRow sdot 7).getLane 32 2 = 0 ∧
    (smeGetRow sdot64 3).getLane 64 0 = 70 ∧
    (smeGetRow sdot64 7).getLane 64 0 = 300 ∧
    (smeGetRow sdot64 15).getLane 64 0 = 0 ∧
    (zdDotSve.getZ (x 31)).getLane 8 0 = 1 ∧
    (smeGetRow bfdot 7).getLane 32 0 = 0x41000000 ∧
    (smeGetRow bfdot 7).getLane 32 1 = 0x40A00000 ∧
    (smeGetRow bfdot 15).getLane 32 0 = 0x41200000 ∧
    (zdBfSve.getZ (x 31)).getLane 16 0 = 0x3F80 := by
  native_decide

def zdState (wvVal : UInt64) (smcr : UInt64)
    (sve : SveState) (sme : SmeState) : State :=
  { pc := 0x2000
    regs := RegFile.zero.set (x 8) wvVal
    sve := sve
    sme := sme
    smcrEl1 := smcr }

def zdRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_za_dot_exec_semantics :
    let sdotRun := zdRun (zdState 0x0000000500000005
      (smcrEzt0Bit ||| smcrFa64Bit ||| 15) zdDotSve zdDotSme)
      (zdInstr .sdot .zzv 32 2 (x 8) 2 (x 31) (x 4))
    let bfRun := zdRun (zdState 5
      (smcrEzt0Bit ||| smcrFa64Bit ||| 15) zdBfSve zdDotSme)
      (zdInstr .bfdot .zzv 32 2 (x 8) 2 (x 31) (x 4))
    sdotRun.pc = 0x2004 ∧ sdotRun.sve.vl = 128 ∧
    (smeGetRow sdotRun.sme 7).getLane 32 0 = 100 ∧
    (smeGetRow sdotRun.sme 7).getLane 32 1 = 15 ∧
    (smeGetRow sdotRun.sme 15).getLane 32 0 = 705 ∧
    (smeGetRow sdotRun.sme 8).getLane 32 0 = 999 ∧
    bfRun.pc = 0x2004 ∧ bfRun.sve.vl = 128 ∧
    (smeGetRow bfRun.sme 7).getLane 32 0 = 0x41000000 ∧
    (smeGetRow bfRun.sme 15).getLane 32 0 = 0x41200000 := by
  native_decide

def zdSysSve : SveState :=
  zdSveFrom 512 (fun r =>
    match r with
    | 2 => ZReg.zero.setLane 8 28 1 |>.setLane 8 29 2
          |>.setLane 8 30 3 |>.setLane 8 31 4
    | 3 => ZReg.zero.setLane 8 28 10 |>.setLane 8 29 20
          |>.setLane 8 30 30 |>.setLane 8 31 40
    | 4 => ZReg.zero.setLane 8 28 5 |>.setLane 8 29 6
          |>.setLane 8 30 7 |>.setLane 8 31 8
    | _ => ZReg.zero)

def zdSystemState (sm za : Bool) (cpacr smcr : UInt64)
    (ins : Instr) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 8) 5
             mem := Memory.zero.write32 0x2000 (encode ins)
             sve := zdSysSve
             sme := { sm := sm, zaActive := za } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100, smcrEl1 := smcr,
             smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def zdSystemRun (m : MachineState) : MachineState :=
  match stepSystem m with
  | .running m' => m'
  | _ => {}

theorem sme_za_dot_system_access_and_exec :
    let ins := zdInstr .sdot .zzv 32 2 (x 8) 2 (x 2) (x 4)
    let notSm := zdSystemRun (zdSystemState false true 0x03330000 0xC000000F ins)
    let inactiveZa := zdSystemRun (zdSystemState true false 0x03330000 0xC000000F ins)
    let cpacrOff := zdSystemRun (zdSystemState true true 0 0xC000000F ins)
    let allow := zdSystemRun (zdSystemState true true 0x03330000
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
    (smeGetRow allow.cpu.sme 7).getLane 32 7 = 70 ∧
    (smeGetRow allow.cpu.sme 23).getLane 32 7 = 700 ∧
    (smeGetRow allow.cpu.sme 7).getLane 32 0 = 0 := by
  native_decide
