-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 ZA single-vector FMLA/FMLS (F32/F64/F16) and BFMLA/BFMLS
    multi-vector instructions over 2/4 selected ZA rows in zzv/zzw forms. -/

def zfInstr (kind : SmeZaFmaKind) (form : SmeZaDotForm)
    (bits nreg : UInt32) (wv : Reg) (offset : UInt32)
    (zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.zaFma kind form bits nreg wv offset zn zm)))

def zfEncodingSamples : List (Instr × UInt32) :=
  [ (zfInstr .fmla .zzv 32 2 (x 8) 0 (x 0) (x 2), 0xC1221800)
  , (zfInstr .fmla .zzv 64 4 (x 9) 1 (x 4) (x 8), 0xC1783881)
  , (zfInstr .fmla .zzw 32 2 (x 10) 2 (x 0) (x 2), 0xC1A25802)
  , (zfInstr .fmla .zzw 64 4 (x 11) 3 (x 4) (x 8), 0xC1E97883)
  , (zfInstr .fmls .zzv 32 2 (x 8) 0 (x 0) (x 2), 0xC1221808)
  , (zfInstr .fmls .zzv 64 4 (x 9) 1 (x 4) (x 8), 0xC1783889)
  , (zfInstr .fmls .zzw 32 2 (x 10) 2 (x 0) (x 2), 0xC1A2580A)
  , (zfInstr .fmls .zzw 64 4 (x 11) 3 (x 4) (x 8), 0xC1E9788B)
  , (zfInstr .fmlaHalf .zzv 16 2 (x 8) 0 (x 0) (x 2), 0xC1221C00)
  , (zfInstr .fmlaHalf .zzw 16 2 (x 10) 2 (x 0) (x 2), 0xC1A2500A)
  , (zfInstr .fmlsHalf .zzv 16 4 (x 9) 1 (x 4) (x 8), 0xC1383C89)
  , (zfInstr .fmlsHalf .zzw 16 4 (x 11) 3 (x 4) (x 8), 0xC1A9709B)
  , (zfInstr .bfmla .zzv 16 2 (x 8) 0 (x 0) (x 2), 0xC1621C00)
  , (zfInstr .bfmla .zzw 16 2 (x 10) 2 (x 0) (x 2), 0xC1E2500A)
  , (zfInstr .bfmls .zzv 16 4 (x 9) 1 (x 4) (x 8), 0xC1783C89)
  , (zfInstr .bfmls .zzw 16 4 (x 11) 3 (x 4) (x 8), 0xC1E9709B)
  ]

theorem sme_za_fma_encodings :
    zfEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (zfInstr .fmla .zzv 64 2 (x 11) 7 (x 31) (x 15))) =
      some (zfInstr .fmla .zzv 64 2 (x 11) 7 (x 31) (x 15)) ∧
    decode? (encode (zfInstr .fmls .zzw 32 4 (x 10) 5 (x 28) (x 24))) =
      some (zfInstr .fmls .zzw 32 4 (x 10) 5 (x 28) (x 24)) ∧
    decode? (encode (zfInstr .bfmla .zzv 16 2 (x 8) 3 (x 30) (x 13))) =
      some (zfInstr .bfmla .zzv 16 2 (x 8) 3 (x 30) (x 13)) ∧
    decode? (encode (zfInstr .bfmls .zzw 16 4 (x 9) 6 (x 20) (x 28))) =
      some (zfInstr .bfmls .zzw 16 4 (x 9) 6 (x 20) (x 28)) := by
  decide +kernel

def zfZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def zfSveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

def zfSetRows (sme : SmeState) : List (Nat × ZReg) → SmeState
  | [] => sme
  | (r, v) :: rest => zfSetRows (smeSetRow sme r v) rest

def zfS32Sve : SveState :=
  zfSveFrom 128 (fun r =>
    match r with
    | 31 => zfZVec 32 [0x40400000, 0x40A00000, 0, 0]
    | 0 => zfZVec 32 [0x40E00000, 0x41300000, 0, 0]
    | 4 => zfZVec 32 [0x40800000, 0x40000000, 0, 0]
    | _ => ZReg.zero)

def zfS32Sme : SmeState :=
  zfSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(7, zfZVec 32 [0x40000000, 0x3F800000, 0, 0]),
     (15, zfZVec 32 [0x3F800000, 0x3F000000, 0, 0]),
     (8, zfZVec 32 [0x12345678, 0, 0, 0])]

def zfHalfSve : SveState :=
  zfSveFrom 128 (fun r =>
    match r with
    | 31 => zfZVec 16 [0x4200, 0x4500, 0, 0, 0, 0, 0, 0]
    | 0 => zfZVec 16 [0x4700, 0x4980, 0, 0, 0, 0, 0, 0]
    | 4 => zfZVec 16 [0x4400, 0x4000, 0, 0, 0, 0, 0, 0]
    | _ => ZReg.zero)

def zfHalfSme : SmeState :=
  zfSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(7, zfZVec 16 [0x4000, 0x3C00, 0, 0, 0, 0, 0, 0]),
     (15, zfZVec 16 [0x3C00, 0x3800, 0, 0, 0, 0, 0, 0]),
     (8, zfZVec 16 [0x1234, 0, 0, 0, 0, 0, 0, 0])]

def zfBfSve : SveState :=
  zfSveFrom 128 (fun r =>
    match r with
    | 31 => zfZVec 16 [0x4040, 0x40A0, 0, 0, 0, 0, 0, 0]
    | 0 => zfZVec 16 [0x40E0, 0x4130, 0, 0, 0, 0, 0, 0]
    | 4 => zfZVec 16 [0x4080, 0x4000, 0, 0, 0, 0, 0, 0]
    | _ => ZReg.zero)

def zfBfSme : SmeState :=
  zfSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(7, zfZVec 16 [0x4000, 0x3F80, 0, 0, 0, 0, 0, 0]),
     (15, zfZVec 16 [0x3F80, 0x3F00, 0, 0, 0, 0, 0, 0]),
     (8, zfZVec 16 [0x1234, 0, 0, 0, 0, 0, 0, 0])]

def zf64Sve : SveState :=
  zfSveFrom 128 (fun r =>
    let z := zfZVec 64
    match r with
    | 4 => z [0x4000000000000000, 0]
    | 5 => z [0x4008000000000000, 0]
    | 6 => z [0x4010000000000000, 0]
    | 7 => z [0x4014000000000000, 0]
    | 8 => z [0x4024000000000000, 0]
    | 9 => z [0x4034000000000000, 0]
    | 10 => z [0x403E000000000000, 0]
    | 11 => z [0x4044000000000000, 0]
    | _ => ZReg.zero)

def zf64Sme : SmeState :=
  zfSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(3, zfZVec 64 [0x3FF0000000000000, 0]),
     (7, zfZVec 64 [0x4000000000000000, 0]),
     (11, zfZVec 64 [0x4008000000000000, 0]),
     (15, zfZVec 64 [0x4010000000000000, 0])]

theorem sme_za_fma_semantics :
    let f32a := smeZaFmaState .fmla .zzv 32 2 128 5 2 31 4
      zfS32Sve zfS32Sme
    let f32s := smeZaFmaState .fmls .zzv 32 2 128 5 2 31 4
      zfS32Sve zfS32Sme
    let f16a := smeZaFmaState .fmlaHalf .zzv 16 2 128 5 2 31 4
      zfHalfSve zfHalfSme
    let f16s := smeZaFmaState .fmlsHalf .zzv 16 2 128 5 2 31 4
      zfHalfSve zfHalfSme
    let bfa := smeZaFmaState .bfmla .zzv 16 2 128 5 2 31 4
      zfBfSve zfBfSme
    let bfs := smeZaFmaState .bfmls .zzv 16 2 128 5 2 31 4
      zfBfSve zfBfSme
    let f64a := smeZaFmaState .fmla .zzw 64 4 128 1 2 4 8
      zf64Sve zf64Sme
    (smeGetRow f32a 7).getLane 32 0 = 0x41600000 ∧
    (smeGetRow f32a 7).getLane 32 1 = 0x41300000 ∧
    (smeGetRow f32a 15).getLane 32 0 = 0x41E80000 ∧
    (smeGetRow f32a 15).getLane 32 1 = 0x41B40000 ∧
    (smeGetRow f32a 8).getLane 32 0 = 0x12345678 ∧
    (smeGetRow f32s 7).getLane 32 0 = 0xC1200000 ∧
    (smeGetRow f32s 7).getLane 32 1 = 0xC1100000 ∧
    (smeGetRow f32s 15).getLane 32 0 = 0xC1D80000 ∧
    (smeGetRow f32s 15).getLane 32 1 = 0xC1AC0000 ∧
    (smeGetRow f16a 7).getLane 16 0 = 0x4B00 ∧
    (smeGetRow f16a 7).getLane 16 1 = 0x4980 ∧
    (smeGetRow f16a 15).getLane 16 0 = 0x4F40 ∧
    (smeGetRow f16a 15).getLane 16 1 = 0x4DA0 ∧
    (smeGetRow f16s 7).getLane 16 0 = 0xC900 ∧
    (smeGetRow f16s 7).getLane 16 1 = 0xC880 ∧
    (smeGetRow f16s 15).getLane 16 0 = 0xCEC0 ∧
    (smeGetRow f16s 15).getLane 16 1 = 0xCD60 ∧
    (smeGetRow bfa 7).getLane 16 0 = 0x4160 ∧
    (smeGetRow bfa 7).getLane 16 1 = 0x4130 ∧
    (smeGetRow bfa 15).getLane 16 0 = 0x41E8 ∧
    (smeGetRow bfa 15).getLane 16 1 = 0x41B4 ∧
    (smeGetRow bfs 7).getLane 16 0 = 0xC120 ∧
    (smeGetRow bfs 7).getLane 16 1 = 0xC110 ∧
    (smeGetRow bfs 15).getLane 16 0 = 0xC1D8 ∧
    (smeGetRow bfs 15).getLane 16 1 = 0xC1AC ∧
    (smeGetRow f64a 3).getLane 64 0 = 0x4035000000000000 ∧
    (smeGetRow f64a 7).getLane 64 0 = 0x404F000000000000 ∧
    (smeGetRow f64a 11).getLane 64 0 = 0x405EC00000000000 ∧
    (smeGetRow f64a 15).getLane 64 0 = 0x4069800000000000 := by
  native_decide

def zfState (wvVal : UInt64) (smcr : UInt64)
    (sve : SveState) (sme : SmeState) : State :=
  { pc := 0x2000
    regs := RegFile.zero.set (x 8) wvVal
    sve := sve
    sme := sme
    smcrEl1 := smcr }

def zfRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_za_fma_exec_semantics :
    let f32Run := zfRun (zfState 0x0000000500000005
      (smcrEzt0Bit ||| smcrFa64Bit ||| 15) zfS32Sve zfS32Sme)
      (zfInstr .fmla .zzv 32 2 (x 8) 2 (x 31) (x 4))
    let f32sRun := zfRun (zfState 5
      (smcrEzt0Bit ||| smcrFa64Bit ||| 15) zfS32Sve zfS32Sme)
      (zfInstr .fmls .zzv 32 2 (x 8) 2 (x 31) (x 4))
    let bfRun := zfRun (zfState 5
      (smcrEzt0Bit ||| smcrFa64Bit ||| 15) zfBfSve zfBfSme)
      (zfInstr .bfmla .zzv 16 2 (x 8) 2 (x 31) (x 4))
    let bfsRun := zfRun (zfState 5
      (smcrEzt0Bit ||| smcrFa64Bit ||| 15) zfBfSve zfBfSme)
      (zfInstr .bfmls .zzv 16 2 (x 8) 2 (x 31) (x 4))
    f32Run.pc = 0x2004 ∧ f32Run.sve.vl = 128 ∧
    (smeGetRow f32Run.sme 7).getLane 32 0 = 0x41600000 ∧
    (smeGetRow f32Run.sme 15).getLane 32 0 = 0x41E80000 ∧
    f32sRun.pc = 0x2004 ∧ f32sRun.sve.vl = 128 ∧
    (smeGetRow f32sRun.sme 7).getLane 32 0 = 0xC1200000 ∧
    (smeGetRow f32sRun.sme 15).getLane 32 0 = 0xC1D80000 ∧
    bfRun.pc = 0x2004 ∧ bfRun.sve.vl = 128 ∧
    (smeGetRow bfRun.sme 7).getLane 16 0 = 0x4160 ∧
    (smeGetRow bfRun.sme 15).getLane 16 0 = 0x41E8 ∧
    bfsRun.pc = 0x2004 ∧ bfsRun.sve.vl = 128 ∧
    (smeGetRow bfsRun.sme 7).getLane 16 0 = 0xC120 ∧
    (smeGetRow bfsRun.sme 15).getLane 16 0 = 0xC1D8 := by
  native_decide

def zfSysSve : SveState :=
  zfSveFrom 512 (fun r =>
    match r with
    | 2 => zfZVec 32 [0, 0, 0, 0, 0, 0, 0, 0x40400000,
                      0, 0, 0, 0, 0, 0, 0, 0]
    | 3 => zfZVec 32 [0, 0, 0, 0, 0, 0, 0, 0x40A00000,
                      0, 0, 0, 0, 0, 0, 0, 0]
    | 4 => zfZVec 32 [0, 0, 0, 0, 0, 0, 0, 0x40800000,
                      0, 0, 0, 0, 0, 0, 0, 0]
    | _ => ZReg.zero)

def zfSysSme : SmeState :=
  zfSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(7, zfZVec 32 [0, 0, 0, 0, 0, 0, 0, 0x40000000]),
     (23, zfZVec 32 [0, 0, 0, 0, 0, 0, 0, 0x3F800000])]

def zfSystemState (sm za : Bool) (cpacr smcr : UInt64)
    (ins : Instr) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 8) 5
             mem := Memory.zero.write32 0x2000 (encode ins)
             sve := zfSysSve
             sme := { zfSysSme with sm := sm, zaActive := za } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100, smcrEl1 := smcr,
             smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def zfSystemRun (m : MachineState) : MachineState :=
  match stepSystem m with
  | .running m' => m'
  | _ => {}

theorem sme_za_fma_system_access_and_exec :
    let ins := zfInstr .fmla .zzv 32 2 (x 8) 2 (x 2) (x 4)
    let notSm := zfSystemRun (zfSystemState false true 0x03330000 0xC000000F ins)
    let inactiveZa := zfSystemRun (zfSystemState true false 0x03330000 0xC000000F ins)
    let cpacrOff := zfSystemRun (zfSystemState true true 0 0xC000000F ins)
    let allow := zfSystemRun (zfSystemState true true 0x03330000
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
    (smeGetRow allow.cpu.sme 7).getLane 32 7 = 0x41600000 ∧
    (smeGetRow allow.cpu.sme 23).getLane 32 7 = 0x41A80000 ∧
    (smeGetRow allow.cpu.sme 7).getLane 32 0 = 0 := by
  native_decide
