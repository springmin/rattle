-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 ZA quad-vector-group widening 8/16-to-32/64-bit
    SMLALL/UMLALL/SMLSLL/UMLSLL over 1/2/4 groups (zzv) and 2/4 groups (zzw). -/

def zqInstr (kind : SmeZaWideKind) (form : SmeZaDotForm)
    (bits nreg : UInt32) (wv : Reg) (offset : UInt32)
    (zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.zaQuad kind form bits nreg wv offset zn zm)))

def zqEncodingSamples : List (Instr × UInt32) :=
  [ (zqInstr .smlal .zzv 32 1 (x 8) 0 (x 0) (x 2), 0xC1220400)
  , (zqInstr .smlal .zzv 32 2 (x 10) 4 (x 0) (x 2), 0xC1224001)
  , (zqInstr .smlal .zzv 32 4 (x 9) 0 (x 4) (x 8), 0xC1382080)
  , (zqInstr .smlal .zzw 32 2 (x 10) 4 (x 0) (x 2), 0xC1A24001)
  , (zqInstr .smlal .zzw 32 4 (x 11) 0 (x 4) (x 8), 0xC1A96080)
  , (zqInstr .umlal .zzv 32 1 (x 8) 0 (x 0) (x 2), 0xC1220410)
  , (zqInstr .smlsl .zzv 32 2 (x 10) 4 (x 0) (x 2), 0xC1224009)
  , (zqInstr .umlsl .zzw 32 4 (x 11) 0 (x 4) (x 8), 0xC1A96098)
  , (zqInstr .smlal .zzv 64 1 (x 8) 0 (x 0) (x 2), 0xC1620400)
  , (zqInstr .smlal .zzw 64 2 (x 10) 4 (x 0) (x 2), 0xC1E24001)
  , (zqInstr .smlal .zzw 64 4 (x 11) 0 (x 4) (x 8), 0xC1E96080)
  ]

theorem sme_za_quad_encodings :
    zqEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (zqInstr .umlal .zzv 32 1 (x 11) 12 (x 31) (x 15))) =
      some (zqInstr .umlal .zzv 32 1 (x 11) 12 (x 31) (x 15)) ∧
    decode? (encode (zqInstr .smlsl .zzv 64 2 (x 10) 4 (x 30) (x 14))) =
      some (zqInstr .smlsl .zzv 64 2 (x 10) 4 (x 30) (x 14)) ∧
    decode? (encode (zqInstr .umlsl .zzv 32 4 (x 9) 4 (x 31) (x 15))) =
      some (zqInstr .umlsl .zzv 32 4 (x 9) 4 (x 31) (x 15)) ∧
    decode? (encode (zqInstr .smlal .zzw 32 2 (x 8) 4 (x 30) (x 28))) =
      some (zqInstr .smlal .zzw 32 2 (x 8) 4 (x 30) (x 28)) ∧
    decode? (encode (zqInstr .umlal .zzw 64 2 (x 9) 0 (x 12) (x 28))) =
      some (zqInstr .umlal .zzw 64 2 (x 9) 0 (x 12) (x 28)) ∧
    decode? (encode (zqInstr .umlsl .zzw 64 4 (x 10) 4 (x 28) (x 28))) =
      some (zqInstr .umlsl .zzw 64 4 (x 10) 4 (x 28) (x 28)) := by
  decide +kernel

def zqZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def zqSveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

def zqSetRows (sme : SmeState) : List (Nat × ZReg) → SmeState
  | [] => sme
  | (r, v) :: rest => zqSetRows (smeSetRow sme r v) rest

def zqS8Sve : SveState :=
  zqSveFrom 128 (fun r =>
    match r with
    | 0 => zqZVec 8 [1, 0xFF, 2, 0xFE, 3, 4, 0xFD, 5,
                     6, 7, 8, 9, 10, 11, 12, 13]
    | 2 => zqZVec 8 [2, 3, 0xFF, 4, 0xFE, 6, 7, 0xFF,
                     1, 2, 3, 4, 5, 6, 7, 8]
    | _ => ZReg.zero)

def zqS8Sme : SmeState :=
  zqSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(4, zqZVec 32 [10, 20, 30, 40]),
     (5, zqZVec 32 [10, 20, 30, 40]),
     (6, zqZVec 32 [10, 20, 30, 40]),
     (7, zqZVec 32 [10, 20, 30, 40]),
     (8, zqZVec 32 [0x12345678, 0, 0, 0])]

def zq64Zzw2Sve : SveState :=
  zqSveFrom 128 (fun r =>
    match r with
    | 0 => zqZVec 16 [1, 0xFFFF, 2, 0xFFFE, 3, 4, 0xFFFD, 5]
    | 1 => zqZVec 16 (List.replicate 8 10)
    | 2 => zqZVec 16 [2, 3, 0xFFFF, 4, 0xFFFE, 6, 7, 0xFFFF]
    | 3 => zqZVec 16 (List.replicate 8 2)
    | _ => ZReg.zero)

def zq64Zzw2Sme : SmeState :=
  zqSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(0, zqZVec 64 [100, 0]),
     (1, zqZVec 64 [100, 0]),
     (2, zqZVec 64 [100, 0]),
     (3, zqZVec 64 [100, 0]),
     (8, zqZVec 64 [100, 0]),
     (9, zqZVec 64 [100, 0]),
     (10, zqZVec 64 [100, 0]),
     (11, zqZVec 64 [100, 0]),
     (12, zqZVec 64 [999, 0])]

def zqN4Sve : SveState :=
  zqSveFrom 128 (fun r =>
    match r with
    | 28 => zqZVec 8 (List.replicate 16 1)
    | 29 => zqZVec 8 (List.replicate 16 2)
    | 30 => zqZVec 8 (List.replicate 16 3)
    | 31 => zqZVec 8 (List.replicate 16 4)
    | 2 => zqZVec 8 (List.replicate 16 2)
    | _ => ZReg.zero)

def zqN4Sme : SmeState :=
  { sm := true, zaActive := true, za := fun _ => ZReg.zero }

theorem sme_za_quad_semantics_s32_add :
    let s := smeZaQuadState .smlal .zzv 32 1 128 5 0 0 2
      zqS8Sve zqS8Sme
    let u := smeZaQuadState .umlal .zzv 32 1 128 5 0 0 2
      zqS8Sve zqS8Sme
    (smeGetRow s 4).getLane 32 0 = 12 ∧
    (smeGetRow s 4).getLane 32 1 = 14 ∧
    (smeGetRow s 4).getLane 32 2 = 36 ∧
    (smeGetRow s 4).getLane 32 3 = 90 ∧
    (smeGetRow s 6).getLane 32 0 = 8 ∧
    (smeGetRow s 6).getLane 32 1 = 0xFFFFFFFF ∧
    (smeGetRow s 6).getLane 32 2 = 54 ∧
    (smeGetRow s 6).getLane 32 3 = 124 ∧
    (smeGetRow s 8).getLane 32 0 = 0x12345678 ∧
    (smeGetRow u 4).getLane 32 0 = 12 ∧
    (smeGetRow u 4).getLane 32 1 = 782 ∧
    (smeGetRow u 5).getLane 32 0 = 775 ∧
    (smeGetRow u 6).getLane 32 1 = 1791 ∧
    (smeGetRow u 7).getLane 32 0 = 1026 ∧
    (smeGetRow u 7).getLane 32 3 = 144 := by
  native_decide

theorem sme_za_quad_semantics_s32_sub :
    let s := smeZaQuadState .smlsl .zzv 32 1 128 5 0 0 2
      zqS8Sve zqS8Sme
    let u := smeZaQuadState .umlsl .zzv 32 1 128 5 0 0 2
      zqS8Sve zqS8Sme
    (smeGetRow s 4).getLane 32 0 = 8 ∧
    (smeGetRow s 4).getLane 32 1 = 26 ∧
    (smeGetRow s 4).getLane 32 2 = 24 ∧
    (smeGetRow s 4).getLane 32 3 = 0xFFFFFFF6 ∧
    (smeGetRow s 7).getLane 32 0 = 18 ∧
    (smeGetRow s 7).getLane 32 2 = 0xFFFFFFFA ∧
    (smeGetRow s 7).getLane 32 3 = 0xFFFFFFC0 ∧
    (smeGetRow u 4).getLane 32 0 = 8 ∧
    (smeGetRow u 4).getLane 32 1 = 0xFFFFFD1A ∧
    (smeGetRow u 4).getLane 32 3 = 0xFFFFFFF6 ∧
    (smeGetRow u 7).getLane 32 0 = 0xFFFFFC12 ∧
    (smeGetRow u 7).getLane 32 1 = 0xFFFFFB19 ∧
    (smeGetRow u 7).getLane 32 3 = 0xFFFFFFC0 := by
  native_decide

theorem sme_za_quad_semantics_s64 :
    let s := smeZaQuadState .smlal .zzw 64 2 128 5 4 0 2
      zq64Zzw2Sve zq64Zzw2Sme
    let u := smeZaQuadState .umlal .zzw 64 2 128 5 4 0 2
      zq64Zzw2Sve zq64Zzw2Sme
    let us := smeZaQuadState .umlsl .zzw 64 2 128 5 4 0 2
      zq64Zzw2Sve zq64Zzw2Sme
    (smeGetRow s 0).getLane 64 0 = 102 ∧
    (smeGetRow s 0).getLane 64 1 = 0xFFFFFFFFFFFFFFFA ∧
    (smeGetRow s 1).getLane 64 0 = 97 ∧
    (smeGetRow s 1).getLane 64 1 = 24 ∧
    (smeGetRow s 2).getLane 64 0 = 98 ∧
    (smeGetRow s 2).getLane 64 1 = 0xFFFFFFFFFFFFFFEB ∧
    (smeGetRow s 3).getLane 64 0 = 92 ∧
    (smeGetRow s 8).getLane 64 0 = 120 ∧
    (smeGetRow s 11).getLane 64 1 = 20 ∧
    (smeGetRow s 12).getLane 64 0 = 999 ∧
    (smeGetRow u 0).getLane 64 0 = 102 ∧
    (smeGetRow u 0).getLane 64 1 = 196602 ∧
    (smeGetRow u 1).getLane 64 0 = 196705 ∧
    (smeGetRow u 3).getLane 64 0 = 262236 ∧
    (smeGetRow us 0).getLane 64 0 = 98 ∧
    (smeGetRow us 0).getLane 64 1 = 0xFFFFFFFFFFFD0006 ∧
    (smeGetRow us 1).getLane 64 0 = 0xFFFFFFFFFFFD0067 ∧
    (smeGetRow us 8).getLane 64 0 = 80 ∧
    (smeGetRow us 8).getLane 64 1 = 0xFFFFFFFFFFFFFFEC := by
  native_decide

theorem sme_za_quad_semantics_s32_nreg4 :
    let r := smeZaQuadState .smlal .zzv 32 4 128 5 4 28 2
      zqN4Sve zqN4Sme
    (smeGetRow r 0).getLane 32 0 = 2 ∧
    (smeGetRow r 3).getLane 32 3 = 2 ∧
    (smeGetRow r 4).getLane 32 0 = 4 ∧
    (smeGetRow r 7).getLane 32 3 = 4 ∧
    (smeGetRow r 8).getLane 32 0 = 6 ∧
    (smeGetRow r 11).getLane 32 3 = 6 ∧
    (smeGetRow r 12).getLane 32 0 = 8 ∧
    (smeGetRow r 15).getLane 32 3 = 8 := by
  native_decide

def zqState (wvVal : UInt64) (smcr : UInt64)
    (sve : SveState) (sme : SmeState) : State :=
  { pc := 0x2000
    regs := RegFile.zero.set (x 8) wvVal
    sve := sve
    sme := sme
    smcrEl1 := smcr }

def zqRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_za_quad_exec_semantics :
    let aRun := zqRun (zqState 5
      (smcrEzt0Bit ||| smcrFa64Bit ||| 15) zqS8Sve zqS8Sme)
      (zqInstr .smlal .zzv 32 1 (x 8) 0 (x 0) (x 2))
    let sRun := zqRun (zqState 5
      (smcrEzt0Bit ||| smcrFa64Bit ||| 15) zqS8Sve zqS8Sme)
      (zqInstr .umlsl .zzv 32 1 (x 8) 0 (x 0) (x 2))
    aRun.pc = 0x2004 ∧ aRun.sve.vl = 128 ∧
    (smeGetRow aRun.sme 4).getLane 32 0 = 12 ∧
    (smeGetRow aRun.sme 7).getLane 32 3 = 144 ∧
    sRun.pc = 0x2004 ∧ sRun.sve.vl = 128 ∧
    (smeGetRow sRun.sme 4).getLane 32 1 = 0xFFFFFD1A ∧
    (smeGetRow sRun.sme 7).getLane 32 3 = 0xFFFFFFC0 := by
  native_decide

def zqSysSve : SveState :=
  zqSveFrom 512 (fun r =>
    match r with
    | 0 => zqZVec 8 (List.replicate 28 0 ++ [2, 3, 4, 5])
    | 2 => zqZVec 8 (List.replicate 28 0 ++ [10, 20, 30, 40])
    | _ => ZReg.zero)

def zqSysSme : SmeState :=
  zqSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(4, zqZVec 32 [0, 0, 0, 0, 0, 0, 0, 1,
                    0, 0, 0, 0, 0, 0, 0, 0]),
     (5, zqZVec 32 [0, 0, 0, 0, 0, 0, 0, 2,
                    0, 0, 0, 0, 0, 0, 0, 0]),
     (6, zqZVec 32 [0, 0, 0, 0, 0, 0, 0, 3,
                    0, 0, 0, 0, 0, 0, 0, 0]),
     (7, zqZVec 32 [0, 0, 0, 0, 0, 0, 0, 4,
                    0, 0, 0, 0, 0, 0, 0, 0])]

def zqSystemState (sm za : Bool) (cpacr smcr : UInt64)
    (ins : Instr) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 8) 5
             mem := Memory.zero.write32 0x2000 (encode ins)
             sve := zqSysSve
             sme := { zqSysSme with sm := sm, zaActive := za } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100, smcrEl1 := smcr,
             smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def zqSystemRun (m : MachineState) : MachineState :=
  match stepSystem m with
  | .running m' => m'
  | _ => {}

theorem sme_za_quad_system_access_and_exec :
    let ins := zqInstr .smlal .zzv 32 1 (x 8) 0 (x 0) (x 2)
    let notSm := zqSystemRun (zqSystemState false true 0x03330000 0xC000000F ins)
    let inactiveZa := zqSystemRun (zqSystemState true false 0x03330000 0xC000000F ins)
    let cpacrOff := zqSystemRun (zqSystemState true true 0 0xC000000F ins)
    let allow := zqSystemRun (zqSystemState true true 0x03330000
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
    (smeGetRow allow.cpu.sme 4).getLane 32 7 = 21 ∧
    (smeGetRow allow.cpu.sme 5).getLane 32 7 = 62 ∧
    (smeGetRow allow.cpu.sme 6).getLane 32 7 = 123 ∧
    (smeGetRow allow.cpu.sme 7).getLane 32 7 = 204 ∧
    (smeGetRow allow.cpu.sme 4).getLane 32 0 = 0 := by
  native_decide
