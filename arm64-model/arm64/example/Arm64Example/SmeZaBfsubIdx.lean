-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 ZA single-vector BFSUB plus indexed FMLAL/FMLSL and indexed FDOT. -/

def zbaFpInstr (kind : SmeZaFpArithKind) (bits nreg : UInt32)
    (wv : Reg) (offset : UInt32) (zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.zaFpArith kind bits nreg wv offset zm)))

def zbaFmlalIdxInstr (kind : SmeZaFmlalKind) (nreg : UInt32)
    (wv : Reg) (offset : UInt32) (zn zm : Reg) (index : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.zaFmlalIdx kind nreg wv offset zn zm index)))

def zbaFdotIdxInstr (nreg : UInt32) (wv : Reg) (offset : UInt32)
    (zn zm : Reg) (index : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.zaFdotIdx nreg wv offset zn zm index)))

def zbaEncodingSamples : List (Instr × UInt32) :=
  [ (zbaFpInstr .bfsub 16 2 (x 8) 0 (x 0), 0xC1E41C08)
  , (zbaFpInstr .bfsub 16 4 (x 10) 3 (x 4), 0xC1E55C8B)
  , (zbaFmlalIdxInstr .fmlal 1 (x 8) 0 (x 0) (x 2) 0, 0xC1821000)
  , (zbaFmlalIdxInstr .fmlal 2 (x 10) 4 (x 0) (x 2) 3, 0xC1925406)
  , (zbaFmlalIdxInstr .fmlal 4 (x 9) 2 (x 4) (x 8) 7, 0xC198BC85)
  , (zbaFmlalIdxInstr .fmlsl 1 (x 8) 0 (x 0) (x 2) 0, 0xC1821008)
  , (zbaFmlalIdxInstr .fmlsl 2 (x 10) 4 (x 0) (x 2) 3, 0xC192540E)
  , (zbaFmlalIdxInstr .fmlsl 4 (x 9) 2 (x 4) (x 8) 7, 0xC198BC8D)
  , (zbaFdotIdxInstr 2 (x 8) 0 (x 0) (x 2) 0, 0xC1521008)
  , (zbaFdotIdxInstr 4 (x 9) 1 (x 4) (x 8) 3, 0xC158BC89)
  , (zbaFdotIdxInstr 2 (x 10) 2 (x 0) (x 2) 3, 0xC1525C0A)
  , (zbaFdotIdxInstr 4 (x 11) 3 (x 4) (x 8) 2, 0xC158F88B)
  ]

theorem sme_za_bfsub_idx_encodings :
    zbaEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (zbaFpInstr .bfsub 16 2 (x 11) 7 (x 30))) =
      some (zbaFpInstr .bfsub 16 2 (x 11) 7 (x 30)) ∧
    decode? (encode (zbaFpInstr .bfsub 16 4 (x 10) 5 (x 28))) =
      some (zbaFpInstr .bfsub 16 4 (x 10) 5 (x 28)) ∧
    decode? (encode (zbaFmlalIdxInstr .fmlal 1 (x 11) 14 (x 31) (x 15) 7)) =
      some (zbaFmlalIdxInstr .fmlal 1 (x 11) 14 (x 31) (x 15) 7) ∧
    decode? (encode (zbaFmlalIdxInstr .fmlal 2 (x 10) 6 (x 30) (x 14) 5)) =
      some (zbaFmlalIdxInstr .fmlal 2 (x 10) 6 (x 30) (x 14) 5) ∧
    decode? (encode (zbaFmlalIdxInstr .fmlsl 4 (x 9) 4 (x 28) (x 12) 6)) =
      some (zbaFmlalIdxInstr .fmlsl 4 (x 9) 4 (x 28) (x 12) 6) ∧
    decode? (encode (zbaFdotIdxInstr 2 (x 11) 7 (x 30) (x 15) 3)) =
      some (zbaFdotIdxInstr 2 (x 11) 7 (x 30) (x 15) 3) ∧
    decode? (encode (zbaFdotIdxInstr 4 (x 10) 5 (x 28) (x 14) 2)) =
      some (zbaFdotIdxInstr 4 (x 10) 5 (x 28) (x 14) 2) := by
  decide +kernel

def zbaZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def zbaSveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

def zbaSetRows (sme : SmeState) : List (Nat × ZReg) → SmeState
  | [] => sme
  | (r, v) :: rest => zbaSetRows (smeSetRow sme r v) rest

def zbaBf2Sve : SveState :=
  zbaSveFrom 128 (fun r =>
    match r with
    | 4 => zbaZVec 16 [0x4040, 0x4080, 0, 0, 0, 0, 0, 0]
    | 5 => zbaZVec 16 [0x41A0, 0x3F00, 0, 0, 0, 0, 0, 0]
    | _ => ZReg.zero)

def zbaBf2Sme : SmeState :=
  zbaSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(7, zbaZVec 16 [0x3FC0, 0xBF80, 0, 0, 0, 0, 0, 0]),
     (15, zbaZVec 16 [0x4120, 0x40A0, 0, 0, 0, 0, 0, 0]),
     (8, zbaZVec 16 [0x1234, 0, 0, 0, 0, 0, 0, 0])]

def zbaBf4Sve : SveState :=
  zbaSveFrom 128 (fun r =>
    match r with
    | 8 => zbaZVec 16 (List.replicate 8 0x3F80)
    | 9 => zbaZVec 16 (List.replicate 8 0x4000)
    | 10 => zbaZVec 16 (List.replicate 8 0x4040)
    | 11 => zbaZVec 16 (List.replicate 8 0x4080)
    | _ => ZReg.zero)

def zbaBf4Sme : SmeState :=
  zbaSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(3, zbaZVec 16 (List.replicate 8 0x4120)),
     (7, zbaZVec 16 (List.replicate 8 0x4120)),
     (11, zbaZVec 16 (List.replicate 8 0x4120)),
     (15, zbaZVec 16 (List.replicate 8 0x4120))]

def zbaFz1Sve : SveState :=
  zbaSveFrom 128 (fun r =>
    match r with
    | 0 => zbaZVec 16 [0x3C00, 0x4000, 0x4200, 0x4400,
                       0x4500, 0x4600, 0x4700, 0x4800]
    | 2 => zbaZVec 16 [0x3C00, 0x3C00, 0x3C00, 0x4500,
                       0x3C00, 0x3C00, 0x3C00, 0x3C00]
    | _ => ZReg.zero)

def zbaFz1Sme : SmeState :=
  zbaSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(4, zbaZVec 32 [0x41200000, 0x41A00000, 0x41F00000, 0x42200000]),
     (5, zbaZVec 32 [0x42480000, 0x42700000, 0x428C0000, 0x42A00000]),
     (6, zbaZVec 32 [0x12345678, 0, 0, 0])]

def zbaFz2Sve : SveState :=
  zbaSveFrom 256 (fun r =>
    match r with
    | 0 => zbaZVec 16 (List.replicate 16 0x3C00)
    | 1 => zbaZVec 16 (List.replicate 16 0x4000)
    | 2 => zbaZVec 16 [0x3C00, 0x3C00, 0x4900, 0x3C00,
                       0x3C00, 0x3C00, 0x3C00, 0x3C00,
                       0x3C00, 0x3C00, 0x4D00, 0x3C00,
                       0x3C00, 0x3C00, 0x3C00, 0x3C00]
    | _ => ZReg.zero)

def zbaFz2Sme : SmeState :=
  { sm := true, zaActive := true, za := fun _ => ZReg.zero }

def zbaFz4Sve : SveState :=
  zbaSveFrom 128 (fun r =>
    match r with
    | 28 => zbaZVec 16 (List.replicate 8 0x3C00)
    | 29 => zbaZVec 16 (List.replicate 8 0x4000)
    | 30 => zbaZVec 16 (List.replicate 8 0x4200)
    | 31 => zbaZVec 16 (List.replicate 8 0x4400)
    | 2 => zbaZVec 16 [0x3C00, 0x3C00, 0x3C00, 0x3C00,
                       0x3C00, 0x3C00, 0x3C00, 0x4000]
    | _ => ZReg.zero)

def zbaFz4Sme : SmeState :=
  zbaSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(0, zbaZVec 32 [777, 0, 0, 0])]

def zbaD2Sve : SveState :=
  zbaSveFrom 256 (fun r =>
    match r with
    | 30 => zbaZVec 16 (List.replicate 16 0x3C00)
    | 31 => zbaZVec 16 (List.replicate 16 0x4000)
    | 2 => zbaZVec 16 [0x3C00, 0x3C00, 0x3C00, 0x3C00,
                       0x4200, 0x4400, 0x3C00, 0x3C00,
                       0x3C00, 0x3C00, 0x3C00, 0x3C00,
                       0x4500, 0x4600, 0x3C00, 0x3C00]
    | _ => ZReg.zero)

def zbaD2Sme : SmeState :=
  zbaSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(5, zbaZVec 32 (List.replicate 8 0x3F800000)),
     (21, zbaZVec 32 (List.replicate 8 0x3F800000))]

def zbaD4Sve : SveState :=
  zbaSveFrom 128 (fun r =>
    match r with
    | 4 => zbaZVec 16 [0x3C00, 0x4000, 0x4200, 0x4400,
                       0x4500, 0x4600, 0x4700, 0x4800]
    | 5 => zbaZVec 16 (List.replicate 8 0x4000)
    | 6 => zbaZVec 16 (List.replicate 8 0x4200)
    | 7 => zbaZVec 16 (List.replicate 8 0x4400)
    | 8 => zbaZVec 16 [0x3C00, 0x3C00, 0x4000, 0x4200,
                       0x3C00, 0x3C00, 0x3C00, 0x3C00]
    | _ => ZReg.zero)

def zbaD4Sme : SmeState :=
  { sm := true, zaActive := true, za := fun _ => ZReg.zero }

theorem sme_za_bfsub_semantics :
    let b2 := smeZaFpArithState .bfsub 16 2 128 5 2 4
      zbaBf2Sve zbaBf2Sme
    let b4 := smeZaFpArithState .bfsub 16 4 128 1 2 8
      zbaBf4Sve zbaBf4Sme
    (smeGetRow b2 7).getLane 16 0 = 0xBFC0 ∧
    (smeGetRow b2 7).getLane 16 1 = 0xC0A0 ∧
    (smeGetRow b2 15).getLane 16 0 = 0xC120 ∧
    (smeGetRow b2 15).getLane 16 1 = 0x4090 ∧
    (smeGetRow b2 8).getLane 16 0 = 0x1234 ∧
    (smeGetRow b4 3).getLane 16 0 = 0x4110 ∧
    (smeGetRow b4 7).getLane 16 0 = 0x4100 ∧
    (smeGetRow b4 11).getLane 16 0 = 0x40E0 ∧
    (smeGetRow b4 15).getLane 16 0 = 0x40C0 := by
  native_decide

theorem sme_za_fmlal_idx_semantics_one :
    let a := smeZaFmlalIdxState .fmlal 1 128 5 0 0 2 3
      zbaFz1Sve zbaFz1Sme
    let s := smeZaFmlalIdxState .fmlsl 1 128 5 0 0 2 3
      zbaFz1Sve zbaFz1Sme
    (smeGetRow a 4).getLane 32 0 = 0x41700000 ∧
    (smeGetRow a 4).getLane 32 1 = 0x420C0000 ∧
    (smeGetRow a 4).getLane 32 2 = 0x425C0000 ∧
    (smeGetRow a 4).getLane 32 3 = 0x42960000 ∧
    (smeGetRow a 5).getLane 32 0 = 0x42700000 ∧
    (smeGetRow a 5).getLane 32 1 = 0x42A00000 ∧
    (smeGetRow a 5).getLane 32 2 = 0x42C80000 ∧
    (smeGetRow a 5).getLane 32 3 = 0x42F00000 ∧
    (smeGetRow a 6).getLane 32 0 = 0x12345678 ∧
    (smeGetRow s 4).getLane 32 0 = 0x40A00000 ∧
    (smeGetRow s 4).getLane 32 3 = 0x40A00000 ∧
    (smeGetRow s 5).getLane 32 0 = 0x42200000 ∧
    (smeGetRow s 5).getLane 32 3 = 0x42200000 := by
  native_decide

theorem sme_za_fmlal_idx_semantics_multi :
    let a2 := smeZaFmlalIdxState .fmlal 2 256 5 4 0 2 2
      zbaFz2Sve zbaFz2Sme
    let a4 := smeZaFmlalIdxState .fmlal 4 128 5 2 28 2 7
      zbaFz4Sve zbaFz4Sme
    (smeGetRow a2 8).getLane 32 0 = 0x41200000 ∧
    (smeGetRow a2 8).getLane 32 3 = 0x41200000 ∧
    (smeGetRow a2 8).getLane 32 4 = 0x41A00000 ∧
    (smeGetRow a2 8).getLane 32 7 = 0x41A00000 ∧
    (smeGetRow a2 9).getLane 32 0 = 0x41200000 ∧
    (smeGetRow a2 24).getLane 32 3 = 0x41A00000 ∧
    (smeGetRow a2 25).getLane 32 4 = 0x42200000 ∧
    (smeGetRow a4 2).getLane 32 0 = 0x40000000 ∧
    (smeGetRow a4 3).getLane 32 3 = 0x40000000 ∧
    (smeGetRow a4 6).getLane 32 0 = 0x40800000 ∧
    (smeGetRow a4 10).getLane 32 0 = 0x40C00000 ∧
    (smeGetRow a4 15).getLane 32 3 = 0x41000000 ∧
    (smeGetRow a4 0).getLane 32 0 = 777 := by
  native_decide

theorem sme_za_fdot_idx_semantics :
    let d2 := smeZaFdotIdxState 2 256 5 0 30 2 2
      zbaD2Sve zbaD2Sme
    let d4 := smeZaFdotIdxState 4 128 5 2 4 8 1
      zbaD4Sve zbaD4Sme
    (smeGetRow d2 5).getLane 32 0 = 0x41000000 ∧
    (smeGetRow d2 5).getLane 32 3 = 0x41000000 ∧
    (smeGetRow d2 5).getLane 32 4 = 0x41400000 ∧
    (smeGetRow d2 5).getLane 32 7 = 0x41400000 ∧
    (smeGetRow d2 21).getLane 32 0 = 0x41700000 ∧
    (smeGetRow d2 21).getLane 32 4 = 0x41B80000 ∧
    (smeGetRow d4 3).getLane 32 0 = 0x41000000 ∧
    (smeGetRow d4 3).getLane 32 1 = 0x41900000 ∧
    (smeGetRow d4 3).getLane 32 2 = 0x41E00000 ∧
    (smeGetRow d4 3).getLane 32 3 = 0x42180000 ∧
    (smeGetRow d4 7).getLane 32 3 = 0x41200000 ∧
    (smeGetRow d4 11).getLane 32 0 = 0x41700000 ∧
    (smeGetRow d4 15).getLane 32 0 = 0x41A00000 := by
  native_decide

def zbaState (wvVal : UInt64) (smcr : UInt64)
    (sve : SveState) (sme : SmeState) : State :=
  { pc := 0x2000
    regs := RegFile.zero.set (x 8) wvVal
    sve := sve
    sme := sme
    smcrEl1 := smcr }

def zbaRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_za_bfsub_idx_exec_semantics :
    let bRun := zbaRun (zbaState 5
      (smcrEzt0Bit ||| smcrFa64Bit ||| 15) zbaBf2Sve zbaBf2Sme)
      (zbaFpInstr .bfsub 16 2 (x 8) 2 (x 4))
    let fRun := zbaRun (zbaState 5
      (smcrEzt0Bit ||| smcrFa64Bit ||| 15) zbaFz1Sve zbaFz1Sme)
      (zbaFmlalIdxInstr .fmlal 1 (x 8) 0 (x 0) (x 2) 3)
    let dRun := zbaRun (zbaState 5
      (smcrEzt0Bit ||| smcrFa64Bit ||| 15) zbaD2Sve zbaD2Sme)
      (zbaFdotIdxInstr 2 (x 8) 0 (x 30) (x 2) 2)
    bRun.pc = 0x2004 ∧ bRun.sve.vl = 128 ∧
    (smeGetRow bRun.sme 7).getLane 16 0 = 0xBFC0 ∧
    (smeGetRow bRun.sme 15).getLane 16 1 = 0x4090 ∧
    fRun.pc = 0x2004 ∧ fRun.sve.vl = 128 ∧
    (smeGetRow fRun.sme 4).getLane 32 0 = 0x41700000 ∧
    (smeGetRow fRun.sme 5).getLane 32 3 = 0x42F00000 ∧
    dRun.pc = 0x2004 ∧ dRun.sve.vl = 256 ∧
    (smeGetRow dRun.sme 5).getLane 32 0 = 0x41000000 ∧
    (smeGetRow dRun.sme 21).getLane 32 4 = 0x41B80000 := by
  native_decide

def zbaSysFmlalSve : SveState :=
  zbaSveFrom 512 (fun r =>
    match r with
    | 0 => zbaZVec 16 [0, 0, 0, 0, 0, 0, 0, 0,
                       0, 0, 0, 0, 0, 0, 0x4000, 0x4200]
    | 2 => zbaZVec 16 [0, 0, 0, 0, 0, 0, 0, 0,
                       0, 0, 0, 0x4500, 0, 0, 0, 0]
    | _ => ZReg.zero)

def zbaSysFmlalSme : SmeState :=
  zbaSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(4, zbaZVec 32 [0, 0, 0, 0, 0, 0, 0, 0x41200000]),
     (5, zbaZVec 32 [0, 0, 0, 0, 0, 0, 0, 0x41A00000])]

def zbaSystemState (sve : SveState) (sme : SmeState)
    (sm za : Bool) (cpacr smcr : UInt64) (ins : Instr) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 8) 5
             mem := Memory.zero.write32 0x2000 (encode ins)
             sve := sve
             sme := { sme with sm := sm, zaActive := za } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100, smcrEl1 := smcr,
             smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def zbaSystemRun (m : MachineState) : MachineState :=
  match stepSystem m with
  | .running m' => m'
  | _ => {}

theorem sme_za_fmlal_idx_system_access_and_exec :
    let ins := zbaFmlalIdxInstr .fmlal 1 (x 8) 0 (x 0) (x 2) 3
    let notSm := zbaSystemRun (zbaSystemState zbaSysFmlalSve
      zbaSysFmlalSme false true 0x03330000 0xC000000F ins)
    let inactiveZa := zbaSystemRun (zbaSystemState zbaSysFmlalSve
      zbaSysFmlalSme true false 0x03330000 0xC000000F ins)
    let cpacrOff := zbaSystemRun (zbaSystemState zbaSysFmlalSve
      zbaSysFmlalSme true true 0 0xC000000F ins)
    let allow := zbaSystemRun (zbaSystemState zbaSysFmlalSve
      zbaSysFmlalSme true true 0x03330000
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
    (smeGetRow allow.cpu.sme 4).getLane 32 7 = 0x41A00000 ∧
    (smeGetRow allow.cpu.sme 5).getLane 32 7 = 0x420C0000 ∧
    (smeGetRow allow.cpu.sme 4).getLane 32 0 = 0 := by
  native_decide

def zbaSysFdotSve : SveState :=
  zbaSveFrom 512 (fun r =>
    match r with
    | 30 => zbaZVec 16 [0, 0, 0, 0, 0, 0, 0, 0,
                        0, 0, 0, 0, 0, 0, 0x3C00, 0x4000]
    | 31 => zbaZVec 16 [0, 0, 0, 0, 0, 0, 0, 0,
                        0, 0, 0, 0, 0, 0, 0x4200, 0x4400]
    | 2 => zbaZVec 16 [0, 0, 0, 0, 0, 0, 0, 0,
                       0, 0, 0, 0, 0x4500, 0x4600, 0, 0]
    | _ => ZReg.zero)

def zbaSysFdotSme : SmeState :=
  { sm := true, zaActive := true, za := fun _ => ZReg.zero }

theorem sme_za_fdot_idx_system_access_and_exec :
    let ins := zbaFdotIdxInstr 2 (x 8) 0 (x 30) (x 2) 2
    let notSm := zbaSystemRun (zbaSystemState zbaSysFdotSve
      zbaSysFdotSme false true 0x03330000 0xC000000F ins)
    let cpacrOff := zbaSystemRun (zbaSystemState zbaSysFdotSve
      zbaSysFdotSme true true 0 0xC000000F ins)
    let allow := zbaSystemRun (zbaSystemState zbaSysFdotSve
      zbaSysFdotSme true true 0x03330000
      (smcrEzt0Bit ||| smcrFa64Bit ||| 1) ins)
    notSm.sys.currentEl = .el1 ∧ notSm.cpu.pc = 0x400000 ∧
    notSm.sys.esrEl1 = esrForSmeAccessTrap .notStreaming ∧
    cpacrOff.sys.currentEl = .el1 ∧ cpacrOff.cpu.pc = 0x400000 ∧
    cpacrOff.sys.esrEl1 = esrForSmeAccessTrap .accessTrap ∧
    allow.sys.currentEl = .el1 ∧ allow.cpu.pc = 0x2004 ∧
    allow.cpu.sve.vl = 512 ∧
    (smeGetRow allow.cpu.sme 5).getLane 32 7 = 0x41880000 ∧
    (smeGetRow allow.cpu.sme 21).getLane 32 7 = 0x421C0000 ∧
    (smeGetRow allow.cpu.sme 5).getLane 32 0 = 0 := by
  native_decide
