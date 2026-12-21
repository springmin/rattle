-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 ZA widening FP16-to-FP32 FMLAL/FMLSL over 1/2/4 double-vector
    groups and FP16 2-way dot-product FDOT over 2/4 single-vector rows. -/

def zfdFmlalInstr (kind : SmeZaFmlalKind) (form : SmeZaDotForm)
    (nreg : UInt32) (wv : Reg) (offset : UInt32)
    (zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.zaFmlal kind form nreg wv offset zn zm)))

def zfdFdotInstr (form : SmeZaDotForm) (nreg : UInt32)
    (wv : Reg) (offset : UInt32) (zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.zaDot .fdot form 32 nreg wv offset zn zm)))

def zfdEncodingSamples : List (Instr × UInt32) :=
  [ (zfdFmlalInstr .fmlal .zzv 1 (x 8) 0 (x 0) (x 2), 0xC1220C00)
  , (zfdFmlalInstr .fmlal .zzv 2 (x 10) 4 (x 0) (x 2), 0xC1224802)
  , (zfdFmlalInstr .fmlal .zzv 4 (x 9) 2 (x 4) (x 8), 0xC1382881)
  , (zfdFmlalInstr .fmlal .zzw 2 (x 10) 4 (x 0) (x 2), 0xC1A24802)
  , (zfdFmlalInstr .fmlal .zzw 4 (x 11) 6 (x 4) (x 8), 0xC1A96883)
  , (zfdFmlalInstr .fmlsl .zzv 1 (x 8) 0 (x 0) (x 2), 0xC1220C08)
  , (zfdFmlalInstr .fmlsl .zzv 2 (x 10) 4 (x 0) (x 2), 0xC122480A)
  , (zfdFmlalInstr .fmlsl .zzv 4 (x 9) 2 (x 4) (x 8), 0xC1382889)
  , (zfdFmlalInstr .fmlsl .zzw 2 (x 10) 4 (x 0) (x 2), 0xC1A2480A)
  , (zfdFmlalInstr .fmlsl .zzw 4 (x 11) 6 (x 4) (x 8), 0xC1A9688B)
  , (zfdFdotInstr .zzv 2 (x 8) 0 (x 0) (x 2), 0xC1221000)
  , (zfdFdotInstr .zzv 4 (x 10) 2 (x 4) (x 8), 0xC1385082)
  , (zfdFdotInstr .zzw 2 (x 10) 2 (x 0) (x 2), 0xC1A25002)
  , (zfdFdotInstr .zzw 4 (x 11) 3 (x 4) (x 8), 0xC1A97083)
  ]

theorem sme_za_fmlal_fdot_encodings :
    zfdEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (zfdFmlalInstr .fmlal .zzv 1 (x 11) 14 (x 31) (x 15))) =
      some (zfdFmlalInstr .fmlal .zzv 1 (x 11) 14 (x 31) (x 15)) ∧
    decode? (encode (zfdFmlalInstr .fmlal .zzv 2 (x 10) 6 (x 30) (x 14))) =
      some (zfdFmlalInstr .fmlal .zzv 2 (x 10) 6 (x 30) (x 14)) ∧
    decode? (encode (zfdFmlalInstr .fmlsl .zzv 4 (x 9) 4 (x 28) (x 12))) =
      some (zfdFmlalInstr .fmlsl .zzv 4 (x 9) 4 (x 28) (x 12)) ∧
    decode? (encode (zfdFmlalInstr .fmlsl .zzw 2 (x 8) 2 (x 30) (x 28))) =
      some (zfdFmlalInstr .fmlsl .zzw 2 (x 8) 2 (x 30) (x 28)) ∧
    decode? (encode (zfdFmlalInstr .fmlal .zzw 4 (x 11) 6 (x 28) (x 28))) =
      some (zfdFmlalInstr .fmlal .zzw 4 (x 11) 6 (x 28) (x 28)) ∧
    decode? (encode (zfdFdotInstr .zzv 2 (x 11) 7 (x 31) (x 15))) =
      some (zfdFdotInstr .zzv 2 (x 11) 7 (x 31) (x 15)) ∧
    decode? (encode (zfdFdotInstr .zzv 4 (x 10) 5 (x 28) (x 14))) =
      some (zfdFdotInstr .zzv 4 (x 10) 5 (x 28) (x 14)) ∧
    decode? (encode (zfdFdotInstr .zzw 2 (x 9) 4 (x 30) (x 28))) =
      some (zfdFdotInstr .zzw 2 (x 9) 4 (x 30) (x 28)) ∧
    decode? (encode (zfdFdotInstr .zzw 4 (x 8) 3 (x 28) (x 28))) =
      some (zfdFdotInstr .zzw 4 (x 8) 3 (x 28) (x 28)) := by
  decide +kernel

def zfdZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def zfdSveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

def zfdSetRows (sme : SmeState) : List (Nat × ZReg) → SmeState
  | [] => sme
  | (r, v) :: rest => zfdSetRows (smeSetRow sme r v) rest

def zfdS16Sve : SveState :=
  zfdSveFrom 128 (fun r =>
    match r with
    | 0 => zfdZVec 16 [0x3C00, 0x4000, 0x4200, 0x4400,
                       0x4500, 0x4600, 0x4700, 0x4800]
    | 2 => zfdZVec 16 (List.replicate 8 0x4000)
    | _ => ZReg.zero)

def zfdS16Sme : SmeState :=
  zfdSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(4, zfdZVec 32 [0x41200000, 0x41A00000, 0x41F00000, 0x42200000]),
     (5, zfdZVec 32 [0x42480000, 0x42700000, 0x428C0000, 0x42A00000]),
     (6, zfdZVec 32 [0x12345678, 0, 0, 0])]

def zfdZ2Sve : SveState :=
  zfdSveFrom 128 (fun r =>
    match r with
    | 0 => zfdZVec 16 [0x3C00, 0x4000, 0x4200, 0x4400,
                       0x4500, 0x4600, 0x4700, 0x4800]
    | 1 => zfdZVec 16 (List.replicate 8 0x3C00)
    | 2 => zfdZVec 16 (List.replicate 8 0x4000)
    | _ => ZReg.zero)

def zfdZ2Sme : SmeState :=
  { sm := true, zaActive := true, za := fun _ => ZReg.zero }

def zfdZ4Sve : SveState :=
  zfdSveFrom 128 (fun r =>
    match r with
    | 4 => zfdZVec 16 (List.replicate 8 0x3C00)
    | 5 => zfdZVec 16 (List.replicate 8 0x4000)
    | 6 => zfdZVec 16 (List.replicate 8 0x4200)
    | 7 => zfdZVec 16 (List.replicate 8 0x4400)
    | 8 => zfdZVec 16 (List.replicate 8 0x4000)
    | 9 => zfdZVec 16 (List.replicate 8 0x4400)
    | 10 => zfdZVec 16 (List.replicate 8 0x4600)
    | 11 => zfdZVec 16 (List.replicate 8 0x4800)
    | _ => ZReg.zero)

def zfdZ4Sme : SmeState :=
  zfdSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(2, zfdZVec 32 [0x42C80000, 0, 0, 0]),
     (3, zfdZVec 32 [0x42C80000, 0, 0, 0]),
     (6, zfdZVec 32 [0x43480000, 0, 0, 0]),
     (7, zfdZVec 32 [0x43480000, 0, 0, 0]),
     (10, zfdZVec 32 [0x43960000, 0, 0, 0]),
     (11, zfdZVec 32 [0x43960000, 0, 0, 0]),
     (14, zfdZVec 32 [0x43C80000, 0, 0, 0]),
     (15, zfdZVec 32 [0x43C80000, 0, 0, 0])]

def zfdDot2Sve : SveState :=
  zfdSveFrom 128 (fun r =>
    match r with
    | 0 => zfdZVec 16 [0x3C00, 0x4000, 0x4200, 0x4400,
                       0x4500, 0x4600, 0x4700, 0x4800]
    | 1 => zfdZVec 16 (List.replicate 8 0x4000)
    | 2 => zfdZVec 16 (List.replicate 8 0x3C00)
    | _ => ZReg.zero)

def zfdDot2Sme : SmeState :=
  zfdSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(5, zfdZVec 32 [0x41200000, 0x41A00000, 0x41F00000, 0x42200000]),
     (13, zfdZVec 32 [0x42480000, 0x42700000, 0x428C0000, 0x42A00000])]

def zfdDot4Sve : SveState :=
  zfdSveFrom 128 (fun r =>
    match r with
    | 4 => zfdZVec 16 (List.replicate 8 0x3C00)
    | 5 => zfdZVec 16 (List.replicate 8 0x4000)
    | 6 => zfdZVec 16 (List.replicate 8 0x4200)
    | 7 => zfdZVec 16 (List.replicate 8 0x4400)
    | 8 => zfdZVec 16 (List.replicate 8 0x4000)
    | 9 => zfdZVec 16 (List.replicate 8 0x4200)
    | 10 => zfdZVec 16 (List.replicate 8 0x4400)
    | 11 => zfdZVec 16 (List.replicate 8 0x4500)
    | _ => ZReg.zero)

def zfdDot4Sme : SmeState :=
  zfdSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(3, zfdZVec 32 [0x42C80000, 0, 0, 0]),
     (7, zfdZVec 32 [0x43480000, 0, 0, 0]),
     (11, zfdZVec 32 [0x43960000, 0, 0, 0]),
     (15, zfdZVec 32 [0x43C80000, 0, 0, 0])]

theorem sme_za_fmlal_semantics_one :
    let a := smeZaFmlalState .fmlal .zzv 1 128 5 0 0 2
      zfdS16Sve zfdS16Sme
    let s := smeZaFmlalState .fmlsl .zzv 1 128 5 0 0 2
      zfdS16Sve zfdS16Sme
    (smeGetRow a 4).getLane 32 0 = 0x41400000 ∧
    (smeGetRow a 4).getLane 32 1 = 0x41D00000 ∧
    (smeGetRow a 4).getLane 32 2 = 0x42200000 ∧
    (smeGetRow a 4).getLane 32 3 = 0x42580000 ∧
    (smeGetRow a 5).getLane 32 0 = 0x42580000 ∧
    (smeGetRow a 5).getLane 32 1 = 0x42880000 ∧
    (smeGetRow a 5).getLane 32 2 = 0x42A40000 ∧
    (smeGetRow a 5).getLane 32 3 = 0x42C00000 ∧
    (smeGetRow a 6).getLane 32 0 = 0x12345678 ∧
    (smeGetRow s 4).getLane 32 0 = 0x41000000 ∧
    (smeGetRow s 4).getLane 32 1 = 0x41600000 ∧
    (smeGetRow s 4).getLane 32 2 = 0x41A00000 ∧
    (smeGetRow s 4).getLane 32 3 = 0x41D00000 ∧
    (smeGetRow s 5).getLane 32 0 = 0x42380000 ∧
    (smeGetRow s 5).getLane 32 1 = 0x42500000 ∧
    (smeGetRow s 5).getLane 32 2 = 0x42680000 ∧
    (smeGetRow s 5).getLane 32 3 = 0x42800000 := by
  native_decide

theorem sme_za_fmlal_semantics_multi :
    let a2 := smeZaFmlalState .fmlal .zzv 2 128 5 4 0 2
      zfdZ2Sve zfdZ2Sme
    let s4 := smeZaFmlalState .fmlsl .zzw 4 128 5 2 4 8
      zfdZ4Sve zfdZ4Sme
    (smeGetRow a2 0).getLane 32 0 = 0x40000000 ∧
    (smeGetRow a2 0).getLane 32 1 = 0x40C00000 ∧
    (smeGetRow a2 0).getLane 32 2 = 0x41200000 ∧
    (smeGetRow a2 0).getLane 32 3 = 0x41600000 ∧
    (smeGetRow a2 1).getLane 32 0 = 0x40800000 ∧
    (smeGetRow a2 1).getLane 32 1 = 0x41000000 ∧
    (smeGetRow a2 1).getLane 32 2 = 0x41400000 ∧
    (smeGetRow a2 1).getLane 32 3 = 0x41800000 ∧
    (smeGetRow a2 8).getLane 32 0 = 0x40000000 ∧
    (smeGetRow a2 9).getLane 32 3 = 0x40000000 ∧
    (smeGetRow s4 2).getLane 32 0 = 0x42C40000 ∧
    (smeGetRow s4 3).getLane 32 0 = 0x42C40000 ∧
    (smeGetRow s4 6).getLane 32 0 = 0x43400000 ∧
    (smeGetRow s4 7).getLane 32 0 = 0x43400000 ∧
    (smeGetRow s4 10).getLane 32 0 = 0x438D0000 ∧
    (smeGetRow s4 11).getLane 32 0 = 0x438D0000 ∧
    (smeGetRow s4 14).getLane 32 0 = 0x43B80000 ∧
    (smeGetRow s4 15).getLane 32 0 = 0x43B80000 := by
  native_decide

theorem sme_za_fdot_semantics :
    let z2 := smeZaDotState .fdot .zzv 32 2 128 5 0 0 2
      zfdDot2Sve zfdDot2Sme
    let z4 := smeZaDotState .fdot .zzw 32 4 128 5 2 4 8
      zfdDot4Sve zfdDot4Sme
    (smeGetRow z2 5).getLane 32 0 = 0x41500000 ∧
    (smeGetRow z2 5).getLane 32 1 = 0x41D80000 ∧
    (smeGetRow z2 5).getLane 32 2 = 0x42240000 ∧
    (smeGetRow z2 5).getLane 32 3 = 0x425C0000 ∧
    (smeGetRow z2 13).getLane 32 0 = 0x42580000 ∧
    (smeGetRow z2 13).getLane 32 1 = 0x42800000 ∧
    (smeGetRow z2 13).getLane 32 2 = 0x42940000 ∧
    (smeGetRow z2 13).getLane 32 3 = 0x42A80000 ∧
    (smeGetRow z4 3).getLane 32 0 = 0x42D00000 ∧
    (smeGetRow z4 3).getLane 32 1 = 0x40800000 ∧
    (smeGetRow z4 7).getLane 32 0 = 0x43540000 ∧
    (smeGetRow z4 11).getLane 32 0 = 0x43A20000 ∧
    (smeGetRow z4 15).getLane 32 0 = 0x43DC0000 ∧
    (smeGetRow z4 15).getLane 32 1 = 0x42200000 := by
  native_decide

def zfdState (wvVal : UInt64) (smcr : UInt64)
    (sve : SveState) (sme : SmeState) : State :=
  { pc := 0x2000
    regs := RegFile.zero.set (x 8) wvVal
    sve := sve
    sme := sme
    smcrEl1 := smcr }

def zfdRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_za_fmlal_fdot_exec_semantics :
    let aRun := zfdRun (zfdState 5
      (smcrEzt0Bit ||| smcrFa64Bit ||| 15) zfdS16Sve zfdS16Sme)
      (zfdFmlalInstr .fmlal .zzv 1 (x 8) 0 (x 0) (x 2))
    let sRun := zfdRun (zfdState 5
      (smcrEzt0Bit ||| smcrFa64Bit ||| 15) zfdS16Sve zfdS16Sme)
      (zfdFmlalInstr .fmlsl .zzv 1 (x 8) 0 (x 0) (x 2))
    let dRun := zfdRun (zfdState 5
      (smcrEzt0Bit ||| smcrFa64Bit ||| 15) zfdDot2Sve zfdDot2Sme)
      (zfdFdotInstr .zzv 2 (x 8) 0 (x 0) (x 2))
    aRun.pc = 0x2004 ∧ aRun.sve.vl = 128 ∧
    (smeGetRow aRun.sme 4).getLane 32 0 = 0x41400000 ∧
    (smeGetRow aRun.sme 5).getLane 32 3 = 0x42C00000 ∧
    sRun.pc = 0x2004 ∧ sRun.sve.vl = 128 ∧
    (smeGetRow sRun.sme 4).getLane 32 0 = 0x41000000 ∧
    (smeGetRow sRun.sme 5).getLane 32 3 = 0x42800000 ∧
    dRun.pc = 0x2004 ∧ dRun.sve.vl = 128 ∧
    (smeGetRow dRun.sme 5).getLane 32 0 = 0x41500000 ∧
    (smeGetRow dRun.sme 13).getLane 32 3 = 0x42A80000 := by
  native_decide

def zfdSysSve : SveState :=
  zfdSveFrom 512 (fun r =>
    match r with
    | 0 => zfdZVec 16 [0, 0, 0, 0, 0, 0, 0, 0,
                       0, 0, 0, 0, 0, 0, 0x4200, 0x4400]
    | 2 => zfdZVec 16 [0, 0, 0, 0, 0, 0, 0, 0,
                       0, 0, 0, 0, 0, 0, 0x4500, 0x4600]
    | _ => ZReg.zero)

def zfdSysSme : SmeState :=
  zfdSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(4, zfdZVec 32 [0, 0, 0, 0, 0, 0, 0, 0x41200000]),
     (5, zfdZVec 32 [0, 0, 0, 0, 0, 0, 0, 0x41A00000])]

def zfdSystemState (sm za : Bool) (cpacr smcr : UInt64)
    (ins : Instr) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 8) 5
             mem := Memory.zero.write32 0x2000 (encode ins)
             sve := zfdSysSve
             sme := { zfdSysSme with sm := sm, zaActive := za } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100, smcrEl1 := smcr,
             smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def zfdSystemRun (m : MachineState) : MachineState :=
  match stepSystem m with
  | .running m' => m'
  | _ => {}

theorem sme_za_fmlal_system_access_and_exec :
    let ins := zfdFmlalInstr .fmlal .zzv 1 (x 8) 0 (x 0) (x 2)
    let notSm := zfdSystemRun (zfdSystemState false true 0x03330000 0xC000000F ins)
    let inactiveZa := zfdSystemRun (zfdSystemState true false 0x03330000 0xC000000F ins)
    let cpacrOff := zfdSystemRun (zfdSystemState true true 0 0xC000000F ins)
    let allow := zfdSystemRun (zfdSystemState true true 0x03330000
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
    (smeGetRow allow.cpu.sme 4).getLane 32 7 = 0x41C80000 ∧
    (smeGetRow allow.cpu.sme 5).getLane 32 7 = 0x42300000 ∧
    (smeGetRow allow.cpu.sme 4).getLane 32 0 = 0 := by
  native_decide
