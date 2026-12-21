-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2/SME2.1 ZA single-vector indexed FMLA/FMLS (F16/F32/F64) and
    BFMLA/BFMLS over 2/4 selected ZA rows with one indexed Zm source. -/

def zfiInstr (kind : SmeZaFmaKind) (bits nreg : UInt32)
    (wv : Reg) (offset : UInt32) (zn zm : Reg) (index : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.zaFmaIdx kind bits nreg wv offset zn zm index)))

def zfiEncodingSamples : List (Instr × UInt32) :=
  [ (zfiInstr .fmlaHalf 16 2 (x 8) 0 (x 0) (x 2) 0, 0xC1121000)
  , (zfiInstr .fmla 32 4 (x 9) 1 (x 4) (x 8) 0, 0xC158A081)
  , (zfiInstr .fmla 64 2 (x 10) 2 (x 0) (x 2) 1, 0xC1D24402)
  , (zfiInstr .fmlaHalf 16 4 (x 11) 3 (x 4) (x 8) 7, 0xC118FC8B)
  , (zfiInstr .fmla 32 2 (x 8) 0 (x 0) (x 2) 3, 0xC1520C00)
  , (zfiInstr .fmlsHalf 16 2 (x 8) 0 (x 0) (x 2) 0, 0xC1121010)
  , (zfiInstr .fmls 32 4 (x 9) 1 (x 4) (x 8) 3, 0xC158AC91)
  , (zfiInstr .fmls 64 2 (x 10) 2 (x 0) (x 2) 1, 0xC1D24412)
  , (zfiInstr .bfmla 16 2 (x 8) 0 (x 0) (x 2) 0, 0xC1121020)
  , (zfiInstr .bfmla 16 4 (x 9) 1 (x 4) (x 8) 7, 0xC118BCA9)
  , (zfiInstr .bfmls 16 2 (x 8) 0 (x 0) (x 2) 0, 0xC1121030)
  , (zfiInstr .bfmls 16 4 (x 9) 1 (x 4) (x 8) 7, 0xC118BCB9)
  ]

theorem sme_za_fma_idx_encodings :
    zfiEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (zfiInstr .fmlaHalf 16 2 (x 11) 7 (x 30) (x 15) 7)) =
      some (zfiInstr .fmlaHalf 16 2 (x 11) 7 (x 30) (x 15) 7) ∧
    decode? (encode (zfiInstr .fmla 32 4 (x 10) 5 (x 28) (x 13) 3)) =
      some (zfiInstr .fmla 32 4 (x 10) 5 (x 28) (x 13) 3) ∧
    decode? (encode (zfiInstr .fmls 64 2 (x 9) 6 (x 30) (x 14) 1)) =
      some (zfiInstr .fmls 64 2 (x 9) 6 (x 30) (x 14) 1) ∧
    decode? (encode (zfiInstr .bfmls 16 4 (x 11) 4 (x 20) (x 12) 5)) =
      some (zfiInstr .bfmls 16 4 (x 11) 4 (x 20) (x 12) 5) := by
  decide +kernel

def zfiZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def zfiSveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

def zfiSetRows (sme : SmeState) : List (Nat × ZReg) → SmeState
  | [] => sme
  | (r, v) :: rest => zfiSetRows (smeSetRow sme r v) rest

def zfiHalfSve : SveState :=
  zfiSveFrom 128 (fun r =>
    match r with
    | 30 => zfiZVec 16 (List.replicate 8 0x4000)
    | 31 => zfiZVec 16 (List.replicate 8 0x4200)
    | 2 => zfiZVec 16 [0x3C00, 0x3C00, 0x3C00, 0x4500,
                       0x3C00, 0x3C00, 0x3C00, 0x3C00]
    | _ => ZReg.zero)

def zfiHalfSme : SmeState :=
  zfiSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(5, zfiZVec 16 (List.replicate 8 0x3C00)),
     (13, zfiZVec 16 (List.replicate 8 0x4000)),
     (6, zfiZVec 16 [0x1234, 0, 0, 0, 0, 0, 0, 0])]

def zfiS32Sve : SveState :=
  zfiSveFrom 256 (fun r =>
    match r with
    | 30 => zfiZVec 32 (List.replicate 8 0x40000000)
    | 31 => zfiZVec 32 (List.replicate 8 0x40400000)
    | 2 => zfiZVec 32 [0x3F800000, 0x3F800000, 0x41200000, 0x3F800000,
                       0x3F800000, 0x3F800000, 0x41A00000, 0x3F800000]
    | _ => ZReg.zero)

def zfiS32Sme : SmeState :=
  zfiSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(5, zfiZVec 32 (List.replicate 8 0x3F800000)),
     (21, zfiZVec 32 (List.replicate 8 0x3F800000))]

def zfi64Sve : SveState :=
  zfiSveFrom 128 (fun r =>
    match r with
    | 4 => zfiZVec 64 [0x4000000000000000, 0x4008000000000000]
    | 5 => zfiZVec 64 [0x4010000000000000, 0x4014000000000000]
    | 6 => zfiZVec 64 [0x4018000000000000, 0x401C000000000000]
    | 7 => zfiZVec 64 [0x4020000000000000, 0x4022000000000000]
    | 8 => zfiZVec 64 [0x3FF0000000000000, 0x4024000000000000]
    | _ => ZReg.zero)
-- values: Z4=2,3 Z5=4,5 Z6=6,7 Z7=8,9 Z8=1,10

def zfi64Sme : SmeState :=
  zfiSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(2, zfiZVec 64 [0, 0x3FF0000000000000]),
     (6, zfiZVec 64 [0, 0x4000000000000000]),
     (10, zfiZVec 64 [0, 0x4008000000000000]),
     (14, zfiZVec 64 [0, 0x4010000000000000])]

def zfiBfSve : SveState :=
  zfiSveFrom 128 (fun r =>
    match r with
    | 4 => zfiZVec 16 (List.replicate 8 0x4000)
    | 5 => zfiZVec 16 (List.replicate 8 0x4040)
    | 6 => zfiZVec 16 (List.replicate 8 0x4080)
    | 7 => zfiZVec 16 (List.replicate 8 0x40A0)
    | 8 => zfiZVec 16 [0x3F80, 0x3F80, 0x3F80, 0x3F80,
                       0x3F80, 0x4080, 0x3F80, 0x3F80]
    | _ => ZReg.zero)

def zfiBfSme : SmeState :=
  zfiSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(3, zfiZVec 16 (List.replicate 8 0x3F80)),
     (7, zfiZVec 16 (List.replicate 8 0x3F80)),
     (11, zfiZVec 16 (List.replicate 8 0x3F80)),
     (15, zfiZVec 16 (List.replicate 8 0x3F80))]

theorem sme_za_fma_idx_semantics_f16 :
    let a := smeZaFmaIdxState .fmlaHalf 16 2 128 5 0 30 2 3
      zfiHalfSve zfiHalfSme
    let s := smeZaFmaIdxState .fmlsHalf 16 2 128 5 0 30 2 3
      zfiHalfSve zfiHalfSme
    (smeGetRow a 5).getLane 16 0 = 0x4980 ∧
    (smeGetRow a 5).getLane 16 7 = 0x4980 ∧
    (smeGetRow a 13).getLane 16 0 = 0x4C40 ∧
    (smeGetRow a 6).getLane 16 0 = 0x1234 ∧
    (smeGetRow s 5).getLane 16 0 = 0xC880 ∧
    (smeGetRow s 13).getLane 16 0 = 0xCA80 := by
  native_decide

theorem sme_za_fma_idx_semantics_f32 :
    let r := smeZaFmaIdxState .fmla 32 2 256 5 0 30 2 2
      zfiS32Sve zfiS32Sme
    (smeGetRow r 5).getLane 32 0 = 0x41A80000 ∧
    (smeGetRow r 5).getLane 32 3 = 0x41A80000 ∧
    (smeGetRow r 5).getLane 32 4 = 0x42240000 ∧
    (smeGetRow r 5).getLane 32 7 = 0x42240000 ∧
    (smeGetRow r 21).getLane 32 0 = 0x41F80000 ∧
    (smeGetRow r 21).getLane 32 4 = 0x42740000 := by
  native_decide

theorem sme_za_fma_idx_semantics_f64 :
    let r := smeZaFmaIdxState .fmla 64 4 128 5 1 4 8 1
      zfi64Sve zfi64Sme
    (smeGetRow r 2).getLane 64 1 = 0x403F000000000000 ∧
    (smeGetRow r 6).getLane 64 1 = 0x404A000000000000 ∧
    (smeGetRow r 10).getLane 64 1 = 0x4052400000000000 ∧
    (smeGetRow r 14).getLane 64 1 = 0x4057800000000000 := by
  native_decide

theorem sme_za_fma_idx_semantics_bf16 :
    let a := smeZaFmaIdxState .bfmla 16 4 128 1 2 4 8 5
      zfiBfSve zfiBfSme
    let s := smeZaFmaIdxState .bfmls 16 4 128 1 2 4 8 5
      zfiBfSve zfiBfSme
    (smeGetRow a 3).getLane 16 0 = 0x4110 ∧
    (smeGetRow a 7).getLane 16 0 = 0x4150 ∧
    (smeGetRow a 11).getLane 16 0 = 0x4188 ∧
    (smeGetRow a 15).getLane 16 0 = 0x41A8 ∧
    (smeGetRow a 3).getLane 16 7 = 0x4110 ∧
    (smeGetRow s 3).getLane 16 0 = 0xC0E0 ∧
    (smeGetRow s 15).getLane 16 0 = 0xC198 := by
  native_decide

def zfiState (wvVal : UInt64) (smcr : UInt64)
    (sve : SveState) (sme : SmeState) : State :=
  { pc := 0x2000
    regs := RegFile.zero.set (x 8) wvVal
    sve := sve
    sme := sme
    smcrEl1 := smcr }

def zfiRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_za_fma_idx_exec_semantics :
    let hRun := zfiRun (zfiState 5
      (smcrEzt0Bit ||| smcrFa64Bit ||| 15) zfiHalfSve zfiHalfSme)
      (zfiInstr .fmlaHalf 16 2 (x 8) 0 (x 30) (x 2) 3)
    let bfRun := zfiRun (zfiState 5
      (smcrEzt0Bit ||| smcrFa64Bit ||| 15) zfiBfSve zfiBfSme)
      (zfiInstr .bfmls 16 4 (x 8) 2 (x 4) (x 8) 5)
    hRun.pc = 0x2004 ∧ hRun.sve.vl = 128 ∧
    (smeGetRow hRun.sme 5).getLane 16 0 = 0x4980 ∧
    (smeGetRow hRun.sme 13).getLane 16 0 = 0x4C40 ∧
    bfRun.pc = 0x2004 ∧ bfRun.sve.vl = 128 ∧
    (smeGetRow bfRun.sme 3).getLane 16 0 = 0xC0E0 ∧
    (smeGetRow bfRun.sme 15).getLane 16 0 = 0xC198 := by
  native_decide

def zfiSysSve : SveState :=
  zfiSveFrom 512 (fun r =>
    match r with
    | 30 => zfiZVec 16 (List.replicate 16 0x4000)
    | 31 => zfiZVec 16 (List.replicate 16 0x4200)
    | 2 => zfiZVec 16 [0x3C00, 0x3C00, 0x3C00, 0x4500,
                       0x3C00, 0x3C00, 0x3C00, 0x3C00,
                       0x3C00, 0x3C00, 0x3C00, 0x3C00,
                       0x3C00, 0x3C00, 0x3C00, 0x3C00]
    | _ => ZReg.zero)

def zfiSysSme : SmeState :=
  zfiSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(5, zfiZVec 16 [0x3C00, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (21, zfiZVec 16 [0x4000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

def zfiSystemState (sm za : Bool) (cpacr smcr : UInt64)
    (ins : Instr) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 8) 5
             mem := Memory.zero.write32 0x2000 (encode ins)
             sve := zfiSysSve
             sme := { zfiSysSme with sm := sm, zaActive := za } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100, smcrEl1 := smcr,
             smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def zfiSystemRun (m : MachineState) : MachineState :=
  match stepSystem m with
  | .running m' => m'
  | _ => {}

theorem sme_za_fma_idx_system_access_and_exec :
    let ins := zfiInstr .fmlaHalf 16 2 (x 8) 0 (x 30) (x 2) 3
    let notSm := zfiSystemRun (zfiSystemState false true 0x03330000 0xC000000F ins)
    let inactiveZa := zfiSystemRun (zfiSystemState true false 0x03330000 0xC000000F ins)
    let cpacrOff := zfiSystemRun (zfiSystemState true true 0 0xC000000F ins)
    let allow := zfiSystemRun (zfiSystemState true true 0x03330000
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
    (smeGetRow allow.cpu.sme 5).getLane 16 0 = 0x4980 ∧
    (smeGetRow allow.cpu.sme 21).getLane 16 0 = 0x4C40 ∧
    (smeGetRow allow.cpu.sme 5).getLane 16 1 = 0x4900 := by
  native_decide
