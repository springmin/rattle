-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 ZA FP8 dot products: 2-way FP8 to FP16 and 4-way FP8 to FP32
    in zzv/zzw forms with FPMR format and scaling controls. -/

def zf8Instr (kind : SmeZaDotKind) (form : SmeZaDotForm)
    (bits nreg : UInt32) (wv : Reg) (offset : UInt32)
    (zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.zaDot kind form bits nreg wv offset zn zm)))

def zf8EncodingSamples : List (Instr × UInt32) :=
  [ (zf8Instr .fp8dot16 .zzv 16 2 (x 8) 0 (x 0) (x 2), 0xC1221008)
  , (zf8Instr .fp8dot16 .zzv 16 4 (x 10) 2 (x 4) (x 8), 0xC138508A)
  , (zf8Instr .fp8dot16 .zzw 16 2 (x 8) 0 (x 0) (x 2), 0xC1A21020)
  , (zf8Instr .fp8dot16 .zzw 16 4 (x 10) 2 (x 4) (x 8), 0xC1A950A2)
  , (zf8Instr .fp8dot32 .zzv 32 2 (x 8) 0 (x 0) (x 2), 0xC1221018)
  , (zf8Instr .fp8dot32 .zzv 32 4 (x 10) 2 (x 4) (x 8), 0xC138509A)
  , (zf8Instr .fp8dot32 .zzw 32 2 (x 8) 0 (x 0) (x 2), 0xC1A21030)
  , (zf8Instr .fp8dot32 .zzw 32 4 (x 10) 2 (x 4) (x 8), 0xC1A950B2)
  ]

theorem sme_za_fp8_dot_encodings :
    zf8EncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (zf8Instr .fp8dot16 .zzv 16 2 (x 11) 7 (x 31) (x 15))) =
      some (zf8Instr .fp8dot16 .zzv 16 2 (x 11) 7 (x 31) (x 15)) ∧
    decode? (encode (zf8Instr .fp8dot32 .zzv 32 4 (x 10) 5 (x 28) (x 14))) =
      some (zf8Instr .fp8dot32 .zzv 32 4 (x 10) 5 (x 28) (x 14)) ∧
    decode? (encode (zf8Instr .fp8dot16 .zzw 16 2 (x 9) 4 (x 30) (x 28))) =
      some (zf8Instr .fp8dot16 .zzw 16 2 (x 9) 4 (x 30) (x 28)) ∧
    decode? (encode (zf8Instr .fp8dot32 .zzw 32 4 (x 8) 3 (x 28) (x 28))) =
      some (zf8Instr .fp8dot32 .zzw 32 4 (x 8) 3 (x 28) (x 28)) := by
  decide +kernel

def zf8ZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def zf8SveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

def zf8SetRows (sme : SmeState) : List (Nat × ZReg) → SmeState
  | [] => sme
  | (r, v) :: rest => zf8SetRows (smeSetRow sme r v) rest

def zf8Bytes (b : UInt64) (n : Nat) : ZReg :=
  zf8ZVec 8 (List.replicate n b)

def zf8F16Sve : SveState :=
  zf8SveFrom 128 (fun r =>
    match r with
    | 0 => zf8Bytes 0x3C 16
    | 1 => zf8Bytes 0x40 16
    | 2 => zf8Bytes 0x42 16
    | _ => ZReg.zero)

def zf8F16Sme : SmeState :=
  zf8SetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(5, zf8ZVec 16 [0x3C00, 0x4000, 0, 0, 0, 0, 0, 0]),
     (13, zf8ZVec 16 [0x3800, 0, 0, 0, 0, 0, 0, 0])]

def zf8MixSve : SveState :=
  zf8SveFrom 128 (fun r =>
    match r with
    | 0 => zf8Bytes 0x38 16
    | 1 => zf8Bytes 0x40 16
    | 2 => zf8Bytes 0x40 16
    | _ => ZReg.zero)

def zf8MixSme : SmeState :=
  zf8SetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(5, zf8ZVec 16 [0x3C00, 0, 0, 0, 0, 0, 0, 0]),
     (13, zf8ZVec 16 [0, 0, 0, 0, 0, 0, 0, 0])]

def zf8F32Sve : SveState :=
  zf8SveFrom 128 (fun r =>
    match r with
    | 0 => zf8Bytes 0x3C 16
    | 1 => zf8Bytes 0x38 16
    | 2 => zf8Bytes 0x40 16
    | _ => ZReg.zero)

def zf8F32Sme : SmeState :=
  zf8SetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(5, zf8ZVec 32 [0x3F800000, 0x40000000, 0x40400000, 0x40800000]),
     (13, zf8ZVec 32 [0x41200000, 0x41A00000, 0x41F00000, 0x42200000])]

def zf8F16W2Sve : SveState :=
  zf8SveFrom 128 (fun r =>
    match r with
    | 4 => zf8Bytes 0x3C 16
    | 5 => zf8Bytes 0x40 16
    | 8 => zf8Bytes 0x40 16
    | 9 => zf8Bytes 0x44 16
    | _ => ZReg.zero)

def zf8F16W2Sme : SmeState :=
  zf8SetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(1, zf8ZVec 16 [0x3C00, 0, 0, 0, 0, 0, 0, 0]),
     (9, zf8ZVec 16 [0x3C00, 0, 0, 0, 0, 0, 0, 0])]

theorem sme_za_fp8_dot_semantics_f16 :
    let r := smeZaDotStateWithFpmr 0 .fp8dot16 .zzv 16 2 128 5 0 0 2
      zf8F16Sve zf8F16Sme
    let rs := smeZaDotStateWithFpmr 0 .fp8dot16 .zzv 16 2 128 5 0 0 2
      zf8MixSve zf8MixSme
    let rfmt := smeZaDotStateWithFpmr 1 .fp8dot16 .zzv 16 2 128 5 0 0 2
      zf8MixSve zf8MixSme
    let rm := smeZaDotStateWithFpmr 0x10001 .fp8dot16 .zzv 16 2 128 5 0 0 2
      zf8MixSve zf8MixSme
    (smeGetRow r 5).getLane 16 0 = 0x4700 ∧
    (smeGetRow r 5).getLane 16 1 = 0x4800 ∧
    (smeGetRow r 5).getLane 16 2 = 0x4600 ∧
    (smeGetRow r 5).getLane 16 7 = 0x4600 ∧
    (smeGetRow r 13).getLane 16 0 = 0x4A40 ∧
    (smeGetRow r 13).getLane 16 1 = 0x4A00 ∧
    (smeGetRow rs 5).getLane 16 0 = 0x4200 ∧
    (smeGetRow rfmt 5).getLane 16 0 = 0x4500 ∧
    (smeGetRow rfmt 13).getLane 16 0 = 0x4800 ∧
    (smeGetRow rm 5).getLane 16 0 = 0x4200 ∧
    (smeGetRow rm 5).getLane 16 7 = 0x4000 ∧
    (smeGetRow rm 13).getLane 16 0 = 0x4400 := by
  native_decide

theorem sme_za_fp8_dot_semantics_f32 :
    let r := smeZaDotStateWithFpmr 0 .fp8dot32 .zzv 32 2 128 5 0 0 2
      zf8F32Sve zf8F32Sme
    let rm := smeZaDotStateWithFpmr 0x10000 .fp8dot32 .zzv 32 2 128 5 0 0 2
      zf8F32Sve zf8F32Sme
    (smeGetRow r 5).getLane 32 0 = 0x41100000 ∧
    (smeGetRow r 5).getLane 32 1 = 0x41200000 ∧
    (smeGetRow r 5).getLane 32 2 = 0x41300000 ∧
    (smeGetRow r 5).getLane 32 3 = 0x41400000 ∧
    (smeGetRow r 13).getLane 32 0 = 0x41600000 ∧
    (smeGetRow r 13).getLane 32 1 = 0x41C00000 ∧
    (smeGetRow r 13).getLane 32 2 = 0x42080000 ∧
    (smeGetRow r 13).getLane 32 3 = 0x42300000 ∧
    (smeGetRow rm 5).getLane 32 0 = 0x40A00000 ∧
    (smeGetRow rm 5).getLane 32 3 = 0x41000000 ∧
    (smeGetRow rm 13).getLane 32 0 = 0x41400000 ∧
    (smeGetRow rm 13).getLane 32 3 = 0x42280000 := by
  native_decide

theorem sme_za_fp8_dot_semantics_zzw :
    let r := smeZaDotStateWithFpmr 0 .fp8dot16 .zzw 16 2 128 5 4 4 8
      zf8F16W2Sve zf8F16W2Sme
    (smeGetRow r 1).getLane 16 0 = 0x4500 ∧
    (smeGetRow r 9).getLane 16 0 = 0x4C40 := by
  native_decide

def zf8SpecialSve : SveState :=
  zf8SveFrom 128 (fun r =>
    match r with
    | 0 => zf8Bytes 0x7C 16
    | 1 => zf8Bytes 0x00 16
    | 2 => zf8Bytes 0x00 16
    | _ => ZReg.zero)

def zf8SpecialSme : SmeState :=
  { sm := true, zaActive := true, za := fun _ => ZReg.zero }

theorem sme_za_fp8_dot_semantics_special :
    let r := smeZaDotStateWithFpmr 0 .fp8dot16 .zzv 16 2 128 5 0 0 2
      zf8SpecialSve zf8SpecialSme
    (smeGetRow r 5).getLane 16 0 = 0x7E00 ∧
    (smeGetRow r 5).getLane 16 7 = 0x7E00 ∧
    (smeGetRow r 13).getLane 16 0 = 0 ∧
    (smeGetRow r 13).getLane 16 7 = 0 := by
  native_decide

def zf8State (wvVal fpmr smcr : UInt64)
    (sve : SveState) (sme : SmeState) : State :=
  { pc := 0x2000
    regs := RegFile.zero.set (x 8) wvVal
    fpmr := fpmr
    sve := sve
    sme := sme
    smcrEl1 := smcr }

def zf8Run (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_za_fp8_dot_exec_semantics :
    let f16Run := zf8Run (zf8State 5 0
      (smcrEzt0Bit ||| smcrFa64Bit ||| 15) zf8F16Sve zf8F16Sme)
      (zf8Instr .fp8dot16 .zzv 16 2 (x 8) 0 (x 0) (x 2))
    let f32Run := zf8Run (zf8State 5 0
      (smcrEzt0Bit ||| smcrFa64Bit ||| 15) zf8F32Sve zf8F32Sme)
      (zf8Instr .fp8dot32 .zzv 32 2 (x 8) 0 (x 0) (x 2))
    f16Run.pc = 0x2004 ∧ f16Run.sve.vl = 128 ∧
    (smeGetRow f16Run.sme 5).getLane 16 0 = 0x4700 ∧
    (smeGetRow f16Run.sme 13).getLane 16 0 = 0x4A40 ∧
    f32Run.pc = 0x2004 ∧ f32Run.sve.vl = 128 ∧
    (smeGetRow f32Run.sme 5).getLane 32 0 = 0x41100000 ∧
    (smeGetRow f32Run.sme 13).getLane 32 3 = 0x42300000 := by
  native_decide

def zf8SysSve : SveState :=
  zf8SveFrom 512 (fun r =>
    match r with
    | 0 => zf8ZVec 8 (List.replicate 30 0 ++ [0x3C, 0x3C])
    | 1 => zf8ZVec 8 (List.replicate 30 0 ++ [0x40, 0x40])
    | 2 => zf8ZVec 8 (List.replicate 30 0 ++ [0x42, 0x42])
    | _ => ZReg.zero)

def zf8SysSme : SmeState :=
  zf8SetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(5, zf8ZVec 16 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x3C00]),
     (21, zf8ZVec 16 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4000])]

def zf8SystemState (sm za : Bool) (cpacr smcr fpmr : UInt64)
    (ins : Instr) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 8) 5
             mem := Memory.zero.write32 0x2000 (encode ins)
             fpmr := fpmr
             sve := zf8SysSve
             sme := { zf8SysSme with sm := sm, zaActive := za } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100, smcrEl1 := smcr,
             smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             scrEl3 := scrHxenBit ||| scrEnfpmBit,
             hcrxEl2 := hcrxEnfpmBit,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def zf8SystemRun (m : MachineState) : MachineState :=
  match stepSystem m with
  | .running m' => m'
  | _ => {}

theorem sme_za_fp8_dot_system_access_and_exec :
    let ins := zf8Instr .fp8dot16 .zzv 16 2 (x 8) 0 (x 0) (x 2)
    let notSm := zf8SystemRun (zf8SystemState false true 0x03330000 0xC000000F 0 ins)
    let inactiveZa := zf8SystemRun (zf8SystemState true false 0x03330000 0xC000000F 0 ins)
    let cpacrOff := zf8SystemRun (zf8SystemState true true 0 0xC000000F 0 ins)
    let allow := zf8SystemRun (zf8SystemState true true 0x03330000
      (smcrEzt0Bit ||| smcrFa64Bit ||| 1) 0 ins)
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
    (smeGetRow allow.cpu.sme 5).getLane 16 15 = 0x4700 ∧
    (smeGetRow allow.cpu.sme 21).getLane 16 15 = 0x4B00 ∧
    (smeGetRow allow.cpu.sme 5).getLane 16 0 = 0 := by
  native_decide
