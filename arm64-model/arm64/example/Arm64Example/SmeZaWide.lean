-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 ZA widening 16-to-32-bit multiply-add/subtract SMLAL/UMLAL/SMLSL/
    UMLSL over 1/2/4 ZA double-vector groups in zzv/zzw forms. -/

def zwInstr (kind : SmeZaWideKind) (form : SmeZaDotForm)
    (nreg : UInt32) (wv : Reg) (offset : UInt32)
    (zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.zaWide kind form nreg wv offset zn zm)))

def zwEncodingSamples : List (Instr × UInt32) :=
  [ (zwInstr .smlal .zzv 1 (x 8) 0 (x 0) (x 2), 0xC1620C00)
  , (zwInstr .smlal .zzv 2 (x 10) 4 (x 0) (x 2), 0xC1624802)
  , (zwInstr .smlal .zzv 4 (x 9) 2 (x 4) (x 8), 0xC1782881)
  , (zwInstr .smlal .zzw 2 (x 10) 4 (x 0) (x 2), 0xC1E24802)
  , (zwInstr .smlal .zzw 4 (x 11) 6 (x 4) (x 8), 0xC1E96883)
  , (zwInstr .umlal .zzv 1 (x 8) 0 (x 0) (x 2), 0xC1620C10)
  , (zwInstr .umlal .zzw 2 (x 10) 4 (x 0) (x 2), 0xC1E24812)
  , (zwInstr .umlsl .zzv 4 (x 9) 2 (x 4) (x 8), 0xC1782899)
  , (zwInstr .smlsl .zzw 4 (x 11) 6 (x 4) (x 8), 0xC1E9688B)
  , (zwInstr .umlsl .zzw 4 (x 11) 6 (x 4) (x 8), 0xC1E9689B)
  , (zwInstr .smlsl .zzv 1 (x 8) 0 (x 0) (x 2), 0xC1620C08)
  , (zwInstr .umlal .zzv 4 (x 9) 2 (x 4) (x 8), 0xC1782891)
  ]

theorem sme_za_wide_encodings :
    zwEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (zwInstr .smlal .zzv 1 (x 11) 14 (x 31) (x 15))) =
      some (zwInstr .smlal .zzv 1 (x 11) 14 (x 31) (x 15)) ∧
    decode? (encode (zwInstr .umlal .zzv 2 (x 10) 6 (x 30) (x 14))) =
      some (zwInstr .umlal .zzv 2 (x 10) 6 (x 30) (x 14)) ∧
    decode? (encode (zwInstr .smlsl .zzv 4 (x 9) 4 (x 28) (x 12))) =
      some (zwInstr .smlsl .zzv 4 (x 9) 4 (x 28) (x 12)) ∧
    decode? (encode (zwInstr .umlsl .zzw 2 (x 8) 2 (x 30) (x 28))) =
      some (zwInstr .umlsl .zzw 2 (x 8) 2 (x 30) (x 28)) ∧
    decode? (encode (zwInstr .smlal .zzw 4 (x 11) 6 (x 28) (x 28))) =
      some (zwInstr .smlal .zzw 4 (x 11) 6 (x 28) (x 28)) := by
  decide +kernel

def zwZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def zwSveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

def zwSetRows (sme : SmeState) : List (Nat × ZReg) → SmeState
  | [] => sme
  | (r, v) :: rest => zwSetRows (smeSetRow sme r v) rest

def zwS16Sve : SveState :=
  zwSveFrom 128 (fun r =>
    match r with
    | 0 => zwZVec 16 [0x1, 0xFFFF, 0x2, 0xFFFE,
                      0x3, 0x4, 0xFFFD, 0x5]
    | 2 => zwZVec 16 [0x2, 0x3, 0xFFFF, 0x4,
                      0xFFFE, 0x6, 0x7, 0xFFFF]
    | _ => ZReg.zero)

def zwS16Sme : SmeState :=
  zwSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(4, zwZVec 32 [10, 20, 30, 40]),
     (5, zwZVec 32 [100, 200, 300, 400])]

def zwZzv2Sve : SveState :=
  zwSveFrom 128 (fun r =>
    match r with
    | 0 => zwZVec 16 [1, 2, 3, 4, 5, 6, 7, 8]
    | 1 => zwZVec 16 [10, 20, 30, 40, 50, 60, 70, 80]
    | 2 => zwZVec 16 [1, 1, 1, 1, 1, 1, 1, 1]
    | _ => ZReg.zero)

def zwZzv2Sme : SmeState :=
  zwSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(0, zwZVec 32 [100, 0, 0, 0]),
     (1, zwZVec 32 [200, 0, 0, 0]),
     (8, zwZVec 32 [300, 0, 0, 0]),
     (9, zwZVec 32 [400, 0, 0, 0])]

def zwZzv4Sve : SveState :=
  zwSveFrom 128 (fun r =>
    match r with
    | 30 => zwZVec 16 [1, 2, 3, 4, 5, 6, 7, 8]
    | 31 => zwZVec 16 [10, 20, 30, 40, 50, 60, 70, 80]
    | 0 => zwZVec 16 [1, 1, 1, 1, 1, 1, 1, 1]
    | 1 => zwZVec 16 [2, 2, 2, 2, 2, 2, 2, 2]
    | 2 => zwZVec 16 [1, 1, 1, 1, 1, 1, 1, 1]
    | _ => ZReg.zero)

def zwZzv4Sme : SmeState :=
  zwSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(0, zwZVec 32 [777, 0, 0, 0])]

def zwZzw2Sve : SveState :=
  zwSveFrom 128 (fun r =>
    match r with
    | 0 => zwZVec 16 [1, 2, 3, 4, 5, 6, 7, 8]
    | 1 => zwZVec 16 [10, 20, 30, 40, 50, 60, 70, 80]
    | 2 => zwZVec 16 [1, 1, 1, 1, 1, 1, 1, 1]
    | 3 => zwZVec 16 [2, 2, 2, 2, 2, 2, 2, 2]
    | _ => ZReg.zero)

def zwZzw2Sme : SmeState :=
  { sm := true, zaActive := true, za := fun _ => ZReg.zero }

def zwZzw4Sve : SveState :=
  zwSveFrom 128 (fun r =>
    match r with
    | 4 => zwZVec 16 [1, 1, 1, 1, 1, 1, 1, 1]
    | 5 => zwZVec 16 [2, 2, 2, 2, 2, 2, 2, 2]
    | 6 => zwZVec 16 [3, 3, 3, 3, 3, 3, 3, 3]
    | 7 => zwZVec 16 [4, 4, 4, 4, 4, 4, 4, 4]
    | 8 => zwZVec 16 [10, 10, 10, 10, 10, 10, 10, 10]
    | 9 => zwZVec 16 [20, 20, 20, 20, 20, 20, 20, 20]
    | 10 => zwZVec 16 [30, 30, 30, 30, 30, 30, 30, 30]
    | 11 => zwZVec 16 [40, 40, 40, 40, 40, 40, 40, 40]
    | _ => ZReg.zero)

def zwZzw4Sme : SmeState :=
  zwSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(2, zwZVec 32 [1000, 0, 0, 0]),
     (3, zwZVec 32 [1000, 0, 0, 0]),
     (6, zwZVec 32 [1000, 0, 0, 0]),
     (7, zwZVec 32 [1000, 0, 0, 0]),
     (10, zwZVec 32 [1000, 0, 0, 0]),
     (11, zwZVec 32 [1000, 0, 0, 0]),
     (14, zwZVec 32 [1000, 0, 0, 0]),
     (15, zwZVec 32 [1000, 0, 0, 0])]

theorem sme_za_wide_semantics_add :
    let smlal := smeZaWideState .smlal .zzv 1 128 5 0 0 2
      zwS16Sve zwS16Sme
    let umlal := smeZaWideState .umlal .zzv 1 128 5 0 0 2
      zwS16Sve zwS16Sme
    (smeGetRow smlal 4).getLane 32 0 = 12 ∧
    (smeGetRow smlal 4).getLane 32 1 = 18 ∧
    (smeGetRow smlal 4).getLane 32 2 = 24 ∧
    (smeGetRow smlal 4).getLane 32 3 = 19 ∧
    (smeGetRow smlal 5).getLane 32 0 = 97 ∧
    (smeGetRow smlal 5).getLane 32 1 = 192 ∧
    (smeGetRow smlal 5).getLane 32 2 = 324 ∧
    (smeGetRow smlal 5).getLane 32 3 = 395 ∧
    (smeGetRow umlal 4).getLane 32 0 = 12 ∧
    (smeGetRow umlal 4).getLane 32 1 = 131090 ∧
    (smeGetRow umlal 4).getLane 32 2 = 196632 ∧
    (smeGetRow umlal 4).getLane 32 3 = 458771 ∧
    (smeGetRow umlal 5).getLane 32 0 = 196705 ∧
    (smeGetRow umlal 5).getLane 32 1 = 262336 ∧
    (smeGetRow umlal 5).getLane 32 2 = 324 ∧
    (smeGetRow umlal 5).getLane 32 3 = 328075 := by
  native_decide

theorem sme_za_wide_semantics_sub :
    let smlsl := smeZaWideState .smlsl .zzv 1 128 5 0 0 2
      zwS16Sve zwS16Sme
    let umlsl := smeZaWideState .umlsl .zzv 1 128 5 0 0 2
      zwS16Sve zwS16Sme
    (smeGetRow smlsl 4).getLane 32 0 = 8 ∧
    (smeGetRow smlsl 4).getLane 32 1 = 22 ∧
    (smeGetRow smlsl 4).getLane 32 2 = 36 ∧
    (smeGetRow smlsl 4).getLane 32 3 = 61 ∧
    (smeGetRow smlsl 5).getLane 32 0 = 103 ∧
    (smeGetRow smlsl 5).getLane 32 1 = 208 ∧
    (smeGetRow smlsl 5).getLane 32 2 = 276 ∧
    (smeGetRow smlsl 5).getLane 32 3 = 405 ∧
    (smeGetRow umlsl 4).getLane 32 0 = 8 ∧
    (smeGetRow umlsl 4).getLane 32 1 = 0xFFFE0016 ∧
    (smeGetRow umlsl 4).getLane 32 2 = 0xFFFD0024 ∧
    (smeGetRow umlsl 4).getLane 32 3 = 0xFFF9003D ∧
    (smeGetRow umlsl 5).getLane 32 0 = 0xFFFD0067 ∧
    (smeGetRow umlsl 5).getLane 32 1 = 0xFFFC00D0 ∧
    (smeGetRow umlsl 5).getLane 32 2 = 276 ∧
    (smeGetRow umlsl 5).getLane 32 3 = 0xFFFB0195 := by
  native_decide

theorem sme_za_wide_semantics_zzv2 :
    let zzv2 := smeZaWideState .smlal .zzv 2 128 5 4 0 2
      zwZzv2Sve zwZzv2Sme
    (smeGetRow zzv2 0).getLane 32 0 = 101 ∧
    (smeGetRow zzv2 0).getLane 32 1 = 3 ∧
    (smeGetRow zzv2 0).getLane 32 2 = 5 ∧
    (smeGetRow zzv2 0).getLane 32 3 = 7 ∧
    (smeGetRow zzv2 1).getLane 32 0 = 202 ∧
    (smeGetRow zzv2 1).getLane 32 1 = 4 ∧
    (smeGetRow zzv2 1).getLane 32 2 = 6 ∧
    (smeGetRow zzv2 1).getLane 32 3 = 8 ∧
    (smeGetRow zzv2 8).getLane 32 0 = 310 ∧
    (smeGetRow zzv2 8).getLane 32 1 = 30 ∧
    (smeGetRow zzv2 8).getLane 32 2 = 50 ∧
    (smeGetRow zzv2 8).getLane 32 3 = 70 ∧
    (smeGetRow zzv2 9).getLane 32 0 = 420 ∧
    (smeGetRow zzv2 9).getLane 32 1 = 40 ∧
    (smeGetRow zzv2 9).getLane 32 2 = 60 ∧
    (smeGetRow zzv2 9).getLane 32 3 = 80 := by
  native_decide

theorem sme_za_wide_semantics_zzv4 :
    let zzv4 := smeZaWideState .smlal .zzv 4 128 5 2 30 2
      zwZzv4Sve zwZzv4Sme
    (smeGetRow zzv4 2).getLane 32 0 = 1 ∧
    (smeGetRow zzv4 2).getLane 32 1 = 3 ∧
    (smeGetRow zzv4 2).getLane 32 2 = 5 ∧
    (smeGetRow zzv4 2).getLane 32 3 = 7 ∧
    (smeGetRow zzv4 3).getLane 32 0 = 2 ∧
    (smeGetRow zzv4 6).getLane 32 0 = 10 ∧
    (smeGetRow zzv4 7).getLane 32 3 = 80 ∧
    (smeGetRow zzv4 10).getLane 32 0 = 1 ∧
    (smeGetRow zzv4 11).getLane 32 3 = 1 ∧
    (smeGetRow zzv4 14).getLane 32 0 = 2 ∧
    (smeGetRow zzv4 15).getLane 32 3 = 2 ∧
    (smeGetRow zzv4 0).getLane 32 0 = 777 := by
  native_decide

theorem sme_za_wide_semantics_zzw2 :
    let zzw2 := smeZaWideState .smlal .zzw 2 128 5 4 0 2
      zwZzw2Sve zwZzw2Sme
    (smeGetRow zzw2 0).getLane 32 0 = 1 ∧
    (smeGetRow zzw2 0).getLane 32 3 = 7 ∧
    (smeGetRow zzw2 1).getLane 32 0 = 2 ∧
    (smeGetRow zzw2 1).getLane 32 3 = 8 ∧
    (smeGetRow zzw2 8).getLane 32 0 = 20 ∧
    (smeGetRow zzw2 8).getLane 32 3 = 140 ∧
    (smeGetRow zzw2 9).getLane 32 0 = 40 ∧
    (smeGetRow zzw2 9).getLane 32 3 = 160 := by
  native_decide

theorem sme_za_wide_semantics_zzw4 :
    let zzw4 := smeZaWideState .umlsl .zzw 4 128 5 2 4 8
      zwZzw4Sve zwZzw4Sme
    (smeGetRow zzw4 2).getLane 32 0 = 990 ∧
    (smeGetRow zzw4 2).getLane 32 1 = 0xFFFFFFF6 ∧
    (smeGetRow zzw4 3).getLane 32 0 = 990 ∧
    (smeGetRow zzw4 6).getLane 32 0 = 960 ∧
    (smeGetRow zzw4 10).getLane 32 0 = 910 ∧
    (smeGetRow zzw4 14).getLane 32 0 = 840 ∧
    (smeGetRow zzw4 15).getLane 32 0 = 840 := by
  native_decide

def zwState (wvVal : UInt64) (smcr : UInt64)
    (sve : SveState) (sme : SmeState) : State :=
  { pc := 0x2000
    regs := RegFile.zero.set (x 8) wvVal
    sve := sve
    sme := sme
    smcrEl1 := smcr }

def zwRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_za_wide_exec_semantics :
    let smlalRun := zwRun (zwState 5
      (smcrEzt0Bit ||| smcrFa64Bit ||| 15) zwS16Sve zwS16Sme)
      (zwInstr .smlal .zzv 1 (x 8) 0 (x 0) (x 2))
    let umlalRun := zwRun (zwState 5
      (smcrEzt0Bit ||| smcrFa64Bit ||| 15) zwZzw2Sve zwZzw2Sme)
      (zwInstr .umlal .zzw 2 (x 8) 4 (x 0) (x 2))
    smlalRun.pc = 0x2004 ∧ smlalRun.sve.vl = 128 ∧
    (smeGetRow smlalRun.sme 4).getLane 32 0 = 12 ∧
    (smeGetRow smlalRun.sme 4).getLane 32 3 = 19 ∧
    (smeGetRow smlalRun.sme 5).getLane 32 0 = 97 ∧
    (smeGetRow smlalRun.sme 5).getLane 32 3 = 395 ∧
    umlalRun.pc = 0x2004 ∧ umlalRun.sve.vl = 128 ∧
    (smeGetRow umlalRun.sme 0).getLane 32 0 = 1 ∧
    (smeGetRow umlalRun.sme 1).getLane 32 3 = 8 ∧
    (smeGetRow umlalRun.sme 8).getLane 32 0 = 20 ∧
    (smeGetRow umlalRun.sme 9).getLane 32 3 = 160 := by
  native_decide

def zwSysSve : SveState :=
  zwSveFrom 512 (fun r =>
    match r with
    | 0 => zwZVec 16 [0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 2, 3]
    | 2 => zwZVec 16 [0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 4, 5]
    | _ => ZReg.zero)

def zwSysSme : SmeState :=
  zwSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(4, zwZVec 32 [0, 0, 0, 0, 0, 0, 0, 10]),
     (5, zwZVec 32 [0, 0, 0, 0, 0, 0, 0, 20])]

def zwSystemState (sm za : Bool) (cpacr smcr : UInt64)
    (ins : Instr) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 8) 5
             mem := Memory.zero.write32 0x2000 (encode ins)
             sve := zwSysSve
             sme := { zwSysSme with sm := sm, zaActive := za } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100, smcrEl1 := smcr,
             smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def zwSystemRun (m : MachineState) : MachineState :=
  match stepSystem m with
  | .running m' => m'
  | _ => {}

theorem sme_za_wide_system_access_and_exec :
    let ins := zwInstr .smlal .zzv 1 (x 8) 0 (x 0) (x 2)
    let notSm := zwSystemRun (zwSystemState false true 0x03330000 0xC000000F ins)
    let inactiveZa := zwSystemRun (zwSystemState true false 0x03330000 0xC000000F ins)
    let cpacrOff := zwSystemRun (zwSystemState true true 0 0xC000000F ins)
    let allow := zwSystemRun (zwSystemState true true 0x03330000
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
    (smeGetRow allow.cpu.sme 4).getLane 32 7 = 18 ∧
    (smeGetRow allow.cpu.sme 5).getLane 32 7 = 35 ∧
    (smeGetRow allow.cpu.sme 4).getLane 32 0 = 0 := by
  native_decide
