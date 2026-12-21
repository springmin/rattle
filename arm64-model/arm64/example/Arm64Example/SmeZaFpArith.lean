-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 ZA single-vector FADD/FSUB (F32/F64) and BFADD over 2/4 selected
    ZA rows in zw form with a matching source Z register group. -/

def zpaInstr (kind : SmeZaFpArithKind) (bits nreg : UInt32)
    (wv : Reg) (offset : UInt32) (zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.zaFpArith kind bits nreg wv offset zm)))

def zpaEncodingSamples : List (Instr × UInt32) :=
  [ (zpaInstr .fadd 32 2 (x 8) 0 (x 0), 0xC1A01C00)
  , (zpaInstr .fadd 64 4 (x 9) 1 (x 4), 0xC1E13C81)
  , (zpaInstr .fsub 32 2 (x 10) 2 (x 0), 0xC1A05C0A)
  , (zpaInstr .fsub 64 4 (x 11) 3 (x 4), 0xC1E17C8B)
  , (zpaInstr .bfadd 16 2 (x 8) 0 (x 0), 0xC1E41C00)
  , (zpaInstr .bfadd 16 2 (x 10) 2 (x 0), 0xC1E45C02)
  , (zpaInstr .bfadd 16 4 (x 9) 1 (x 4), 0xC1E53C81)
  , (zpaInstr .bfadd 16 4 (x 11) 3 (x 4), 0xC1E57C83)
  ]

theorem sme_za_fp_arith_encodings :
    zpaEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (zpaInstr .fadd 64 2 (x 11) 7 (x 30))) =
      some (zpaInstr .fadd 64 2 (x 11) 7 (x 30)) ∧
    decode? (encode (zpaInstr .fsub 32 4 (x 10) 5 (x 28))) =
      some (zpaInstr .fsub 32 4 (x 10) 5 (x 28)) ∧
    decode? (encode (zpaInstr .bfadd 16 2 (x 8) 3 (x 14))) =
      some (zpaInstr .bfadd 16 2 (x 8) 3 (x 14)) ∧
    decode? (encode (zpaInstr .bfadd 16 4 (x 9) 6 (x 28))) =
      some (zpaInstr .bfadd 16 4 (x 9) 6 (x 28)) := by
  decide +kernel

def zpaZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def zpaSveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

def zpaSetRows (sme : SmeState) : List (Nat × ZReg) → SmeState
  | [] => sme
  | (r, v) :: rest => zpaSetRows (smeSetRow sme r v) rest

def zpaS32Sve : SveState :=
  zpaSveFrom 128 (fun r =>
    match r with
    | 4 => zpaZVec 32 [0x40400000, 0x40800000, 0, 0]
    | 5 => zpaZVec 32 [0x41A00000, 0x3F000000, 0, 0]
    | _ => ZReg.zero)

def zpaS32Sme : SmeState :=
  zpaSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(7, zpaZVec 32 [0x3FC00000, 0xBF800000, 0, 0]),
     (15, zpaZVec 32 [0x42C80000, 0x41200000, 0, 0]),
     (8, zpaZVec 32 [0x12345678, 0, 0, 0])]

def zpa64Sve : SveState :=
  zpaSveFrom 128 (fun r =>
    match r with
    | 8 => zpaZVec 64 [0x4024000000000000, 0]
    | 9 => zpaZVec 64 [0x4034000000000000, 0]
    | 10 => zpaZVec 64 [0x403E000000000000, 0]
    | 11 => zpaZVec 64 [0x4044000000000000, 0]
    | _ => ZReg.zero)

def zpa64Sme : SmeState :=
  zpaSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(3, zpaZVec 64 [0x3FF0000000000000, 0]),
     (7, zpaZVec 64 [0x4000000000000000, 0]),
     (11, zpaZVec 64 [0x4008000000000000, 0]),
     (15, zpaZVec 64 [0x4010000000000000, 0])]

def zpaBfSve : SveState :=
  zpaSveFrom 128 (fun r =>
    match r with
    | 4 => zpaZVec 16 [0x4040, 0x4080, 0, 0, 0, 0, 0, 0]
    | 5 => zpaZVec 16 [0x3F00, 0x40E0, 0, 0, 0, 0, 0, 0]
    | _ => ZReg.zero)

def zpaBfSme : SmeState :=
  zpaSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(7, zpaZVec 16 [0x3F80, 0x4000, 0, 0, 0, 0, 0, 0]),
     (15, zpaZVec 16 [0x40A0, 0x40C0, 0, 0, 0, 0, 0, 0]),
     (8, zpaZVec 16 [0x1234, 0, 0, 0, 0, 0, 0, 0])]

def zpaBf4Sve : SveState :=
  zpaSveFrom 128 (fun r =>
    match r with
    | 8 => zpaZVec 16 [0x4120, 0, 0, 0, 0, 0, 0, 0]
    | 9 => zpaZVec 16 [0x4130, 0, 0, 0, 0, 0, 0, 0]
    | 10 => zpaZVec 16 [0x4140, 0, 0, 0, 0, 0, 0, 0]
    | 11 => zpaZVec 16 [0x4150, 0, 0, 0, 0, 0, 0, 0]
    | _ => ZReg.zero)

def zpaBf4Sme : SmeState :=
  zpaSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(3, zpaZVec 16 [0x3F80, 0, 0, 0, 0, 0, 0, 0]),
     (7, zpaZVec 16 [0x4000, 0, 0, 0, 0, 0, 0, 0]),
     (11, zpaZVec 16 [0x4040, 0, 0, 0, 0, 0, 0, 0]),
     (15, zpaZVec 16 [0x4080, 0, 0, 0, 0, 0, 0, 0])]

theorem sme_za_fp_arith_semantics :
    let f32a := smeZaFpArithState .fadd 32 2 128 5 2 4 zpaS32Sve zpaS32Sme
    let f32s := smeZaFpArithState .fsub 32 2 128 5 2 4 zpaS32Sve zpaS32Sme
    let f64a := smeZaFpArithState .fadd 64 4 128 1 2 8 zpa64Sve zpa64Sme
    let f64s := smeZaFpArithState .fsub 64 4 128 1 2 8 zpa64Sve zpa64Sme
    let bfa := smeZaFpArithState .bfadd 16 2 128 5 2 4 zpaBfSve zpaBfSme
    let bf4a := smeZaFpArithState .bfadd 16 4 128 1 2 8
      zpaBf4Sve zpaBf4Sme
    (smeGetRow f32a 7).getLane 32 0 = 0x40900000 ∧
    (smeGetRow f32a 7).getLane 32 1 = 0x40400000 ∧
    (smeGetRow f32a 15).getLane 32 0 = 0x42F00000 ∧
    (smeGetRow f32a 15).getLane 32 1 = 0x41280000 ∧
    (smeGetRow f32a 8).getLane 32 0 = 0x12345678 ∧
    (smeGetRow f32s 7).getLane 32 0 = 0xBFC00000 ∧
    (smeGetRow f32s 7).getLane 32 1 = 0xC0A00000 ∧
    (smeGetRow f32s 15).getLane 32 0 = 0x42A00000 ∧
    (smeGetRow f32s 15).getLane 32 1 = 0x41180000 ∧
    (smeGetRow f64a 3).getLane 64 0 = 0x4026000000000000 ∧
    (smeGetRow f64a 7).getLane 64 0 = 0x4036000000000000 ∧
    (smeGetRow f64a 11).getLane 64 0 = 0x4040800000000000 ∧
    (smeGetRow f64a 15).getLane 64 0 = 0x4046000000000000 ∧
    (smeGetRow f64s 3).getLane 64 0 = 0xC022000000000000 ∧
    (smeGetRow f64s 7).getLane 64 0 = 0xC032000000000000 ∧
    (smeGetRow f64s 11).getLane 64 0 = 0xC03B000000000000 ∧
    (smeGetRow f64s 15).getLane 64 0 = 0xC042000000000000 ∧
    (smeGetRow bfa 7).getLane 16 0 = 0x4080 ∧
    (smeGetRow bfa 7).getLane 16 1 = 0x40C0 ∧
    (smeGetRow bfa 15).getLane 16 0 = 0x40B0 ∧
    (smeGetRow bfa 15).getLane 16 1 = 0x4150 ∧
    (smeGetRow bfa 8).getLane 16 0 = 0x1234 ∧
    (smeGetRow bf4a 3).getLane 16 0 = 0x4130 ∧
    (smeGetRow bf4a 7).getLane 16 0 = 0x4150 ∧
    (smeGetRow bf4a 11).getLane 16 0 = 0x4170 ∧
    (smeGetRow bf4a 15).getLane 16 0 = 0x4188 := by
  native_decide

def zpaState (wvVal : UInt64) (smcr : UInt64)
    (sve : SveState) (sme : SmeState) : State :=
  { pc := 0x2000
    regs := RegFile.zero.set (x 8) wvVal
    sve := sve
    sme := sme
    smcrEl1 := smcr }

def zpaRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_za_fp_arith_exec_semantics :
    let f32aRun := zpaRun (zpaState 5
      (smcrEzt0Bit ||| smcrFa64Bit ||| 15) zpaS32Sve zpaS32Sme)
      (zpaInstr .fadd 32 2 (x 8) 2 (x 4))
    let f32sRun := zpaRun (zpaState 5
      (smcrEzt0Bit ||| smcrFa64Bit ||| 15) zpaS32Sve zpaS32Sme)
      (zpaInstr .fsub 32 2 (x 8) 2 (x 4))
    let bfRun := zpaRun (zpaState 5
      (smcrEzt0Bit ||| smcrFa64Bit ||| 15) zpaBfSve zpaBfSme)
      (zpaInstr .bfadd 16 2 (x 8) 2 (x 4))
    f32aRun.pc = 0x2004 ∧ f32aRun.sve.vl = 128 ∧
    (smeGetRow f32aRun.sme 7).getLane 32 0 = 0x40900000 ∧
    (smeGetRow f32aRun.sme 15).getLane 32 0 = 0x42F00000 ∧
    f32sRun.pc = 0x2004 ∧ f32sRun.sve.vl = 128 ∧
    (smeGetRow f32sRun.sme 7).getLane 32 0 = 0xBFC00000 ∧
    (smeGetRow f32sRun.sme 15).getLane 32 0 = 0x42A00000 ∧
    bfRun.pc = 0x2004 ∧ bfRun.sve.vl = 128 ∧
    (smeGetRow bfRun.sme 7).getLane 16 0 = 0x4080 ∧
    (smeGetRow bfRun.sme 15).getLane 16 0 = 0x40B0 := by
  native_decide

def zpaSysSve : SveState :=
  zpaSveFrom 512 (fun r =>
    match r with
    | 4 => zpaZVec 32 [0, 0, 0, 0, 0, 0, 0, 0x40400000,
                       0, 0, 0, 0, 0, 0, 0, 0]
    | 5 => zpaZVec 32 [0, 0, 0, 0, 0, 0, 0, 0x41A00000,
                       0, 0, 0, 0, 0, 0, 0, 0]
    | _ => ZReg.zero)

def zpaSysSme : SmeState :=
  zpaSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(7, zpaZVec 32 [0, 0, 0, 0, 0, 0, 0, 0x3FC00000]),
     (23, zpaZVec 32 [0, 0, 0, 0, 0, 0, 0, 0x42C80000])]

def zpaSystemState (sm za : Bool) (cpacr smcr : UInt64)
    (ins : Instr) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 8) 5
             mem := Memory.zero.write32 0x2000 (encode ins)
             sve := zpaSysSve
             sme := { zpaSysSme with sm := sm, zaActive := za } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100, smcrEl1 := smcr,
             smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def zpaSystemRun (m : MachineState) : MachineState :=
  match stepSystem m with
  | .running m' => m'
  | _ => {}

theorem sme_za_fp_arith_system_access_and_exec :
    let ins := zpaInstr .fadd 32 2 (x 8) 2 (x 4)
    let notSm := zpaSystemRun (zpaSystemState false true 0x03330000 0xC000000F ins)
    let inactiveZa := zpaSystemRun (zpaSystemState true false 0x03330000 0xC000000F ins)
    let cpacrOff := zpaSystemRun (zpaSystemState true true 0 0xC000000F ins)
    let allow := zpaSystemRun (zpaSystemState true true 0x03330000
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
    (smeGetRow allow.cpu.sme 7).getLane 32 7 = 0x40900000 ∧
    (smeGetRow allow.cpu.sme 23).getLane 32 7 = 0x42F00000 ∧
    (smeGetRow allow.cpu.sme 7).getLane 32 0 = 0 := by
  native_decide
