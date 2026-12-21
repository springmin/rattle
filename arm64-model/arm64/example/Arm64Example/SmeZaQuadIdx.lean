-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 ZA indexed quad-vector-group widening SMLALL/UMLALL/SMLSLL/UMLSLL
    over 1/2/4 groups with one indexed Zm source element per 128-bit segment. -/

def zqiInstr (kind : SmeZaWideKind) (bits nreg : UInt32)
    (wv : Reg) (offset : UInt32) (zn zm : Reg) (index : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.zaQuadIdx kind bits nreg wv offset zn zm index)))

def zqiEncodingSamples : List (Instr × UInt32) :=
  [ (zqiInstr .smlal 32 1 (x 8) 0 (x 0) (x 2) 0, 0xC1020000)
  , (zqiInstr .smlal 32 2 (x 10) 4 (x 0) (x 2) 3, 0xC1124007)
  , (zqiInstr .smlal 32 4 (x 9) 0 (x 4) (x 8) 15, 0xC118AC86)
  , (zqiInstr .umlal 32 2 (x 10) 4 (x 0) (x 2) 3, 0xC1124017)
  , (zqiInstr .smlsl 32 4 (x 9) 0 (x 4) (x 8) 15, 0xC118AC8E)
  , (zqiInstr .umlsl 32 1 (x 8) 0 (x 0) (x 2) 0, 0xC1020018)
  , (zqiInstr .smlal 64 1 (x 8) 0 (x 0) (x 2) 0, 0xC1820000)
  , (zqiInstr .smlal 64 2 (x 10) 4 (x 0) (x 2) 3, 0xC1924007)
  , (zqiInstr .smlal 64 4 (x 9) 0 (x 4) (x 8) 7, 0xC198A486)
  ]

theorem sme_za_quad_idx_encodings :
    zqiEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (zqiInstr .umlal 32 1 (x 11) 12 (x 31) (x 15) 15)) =
      some (zqiInstr .umlal 32 1 (x 11) 12 (x 31) (x 15) 15) ∧
    decode? (encode (zqiInstr .smlsl 64 1 (x 10) 8 (x 31) (x 14) 7)) =
      some (zqiInstr .smlsl 64 1 (x 10) 8 (x 31) (x 14) 7) ∧
    decode? (encode (zqiInstr .umlsl 32 2 (x 9) 4 (x 30) (x 12) 15)) =
      some (zqiInstr .umlsl 32 2 (x 9) 4 (x 30) (x 12) 15) ∧
    decode? (encode (zqiInstr .smlal 64 2 (x 8) 0 (x 30) (x 14) 5)) =
      some (zqiInstr .smlal 64 2 (x 8) 0 (x 30) (x 14) 5) ∧
    decode? (encode (zqiInstr .umlal 32 4 (x 11) 4 (x 28) (x 12) 12)) =
      some (zqiInstr .umlal 32 4 (x 11) 4 (x 28) (x 12) 12) ∧
    decode? (encode (zqiInstr .smlsl 64 4 (x 10) 0 (x 28) (x 14) 6)) =
      some (zqiInstr .smlsl 64 4 (x 10) 0 (x 28) (x 14) 6) := by
  decide +kernel

def zqiZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def zqiSveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

def zqiSetRows (sme : SmeState) : List (Nat × ZReg) → SmeState
  | [] => sme
  | (r, v) :: rest => zqiSetRows (smeSetRow sme r v) rest

def zqiZeros (bits n : Nat) : ZReg := zqiZVec bits (List.replicate n 0)

def zqiS32N1Sve : SveState :=
  zqiSveFrom 128 (fun r =>
    match r with
    | 0 => zqiZVec 8 [1, 0xFF, 2, 0xFE, 3, 4, 0xFD, 5,
                      6, 7, 8, 9, 10, 11, 12, 13]
    | 2 => zqiZVec 8 [1, 1, 1, 1, 1, 3, 1, 1,
                      1, 1, 1, 1, 1, 1, 1, 1]
    | _ => ZReg.zero)

def zqiS32N1Sme : SmeState :=
  zqiSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(4, zqiZVec 32 [10, 20, 30, 40]),
     (5, zqiZVec 32 [10, 20, 30, 40]),
     (6, zqiZVec 32 [10, 20, 30, 40]),
     (7, zqiZVec 32 [10, 20, 30, 40]),
     (8, zqiZVec 32 [0x12345678, 0, 0, 0])]

def zqiS32N2Sve : SveState :=
  zqiSveFrom 256 (fun r =>
    match r with
    | 0 => zqiZVec 8 (List.replicate 32 1)
    | 1 => zqiZVec 8 (List.replicate 32 2)
    | 2 => zqiZVec 8 [1, 1, 1, 1, 1, 3, 1, 1,
                      1, 1, 1, 1, 1, 1, 1, 1,
                      1, 1, 1, 1, 1, 7, 1, 1,
                      1, 1, 1, 1, 1, 1, 1, 1]
    | _ => ZReg.zero)

def zqiS32N2Sme : SmeState :=
  { sm := true, zaActive := true, za := fun _ => ZReg.zero }

def zqiD64N2Sve : SveState :=
  zqiSveFrom 256 (fun r =>
    match r with
    | 0 => zqiZVec 16 (List.replicate 16 2)
    | 1 => zqiZVec 16 (List.replicate 16 3)
    | 2 => zqiZVec 16 [1, 1, 1, 5, 1, 1, 1, 1,
                       1, 1, 1, 10, 1, 1, 1, 1]
    | _ => ZReg.zero)

def zqiD64N2Sme : SmeState :=
  { sm := true, zaActive := true, za := fun _ => ZReg.zero }

def zqiS32N4Sve : SveState :=
  zqiSveFrom 128 (fun r =>
    match r with
    | 28 => zqiZVec 8 (List.replicate 16 1)
    | 29 => zqiZVec 8 (List.replicate 16 2)
    | 30 => zqiZVec 8 (List.replicate 16 3)
    | 31 => zqiZVec 8 (List.replicate 16 4)
    | 2 => zqiZVec 8 (List.replicate 15 1 ++ [2])
    | _ => ZReg.zero)

def zqiS32N4Sme : SmeState :=
  { sm := true, zaActive := true, za := fun _ => ZReg.zero }

theorem sme_za_quad_idx_semantics_s32_n1 :
    let a := smeZaQuadIdxState .smlal 32 1 128 5 0 0 2 5
      zqiS32N1Sve zqiS32N1Sme
    let s := smeZaQuadIdxState .smlsl 32 1 128 5 0 0 2 5
      zqiS32N1Sve zqiS32N1Sme
    let u := smeZaQuadIdxState .umlal 32 1 128 5 0 0 2 5
      zqiS32N1Sve zqiS32N1Sme
    let us := smeZaQuadIdxState .umlsl 32 1 128 5 0 0 2 5
      zqiS32N1Sve zqiS32N1Sme
    (smeGetRow a 4).getLane 32 0 = 13 ∧
    (smeGetRow a 4).getLane 32 1 = 29 ∧
    (smeGetRow a 4).getLane 32 2 = 48 ∧
    (smeGetRow a 4).getLane 32 3 = 70 ∧
    (smeGetRow a 5).getLane 32 0 = 7 ∧
    (smeGetRow a 6).getLane 32 1 = 11 ∧
    (smeGetRow a 7).getLane 32 3 = 79 ∧
    (smeGetRow a 8).getLane 32 0 = 0x12345678 ∧
    (smeGetRow s 4).getLane 32 0 = 7 ∧
    (smeGetRow s 4).getLane 32 3 = 10 ∧
    (smeGetRow s 7).getLane 32 3 = 1 ∧
    (smeGetRow u 5).getLane 32 0 = 775 ∧
    (smeGetRow u 6).getLane 32 1 = 779 ∧
    (smeGetRow u 7).getLane 32 0 = 772 ∧
    (smeGetRow us 5).getLane 32 0 = 0xFFFFFD0D ∧
    (smeGetRow us 6).getLane 32 1 = 0xFFFFFD1D ∧
    (smeGetRow us 7).getLane 32 0 = 0xFFFFFD10 := by
  native_decide

theorem sme_za_quad_idx_semantics_multi :
    let a2 := smeZaQuadIdxState .smlal 32 2 256 5 4 0 2 5
      zqiS32N2Sve zqiS32N2Sme
    let d2 := smeZaQuadIdxState .smlal 64 2 256 5 4 0 2 3
      zqiD64N2Sve zqiD64N2Sme
    let a4 := smeZaQuadIdxState .smlal 32 4 128 5 4 28 2 15
      zqiS32N4Sve zqiS32N4Sme
    (smeGetRow a2 8).getLane 32 0 = 3 ∧
    (smeGetRow a2 8).getLane 32 3 = 3 ∧
    (smeGetRow a2 8).getLane 32 4 = 7 ∧
    (smeGetRow a2 8).getLane 32 7 = 7 ∧
    (smeGetRow a2 11).getLane 32 0 = 3 ∧
    (smeGetRow a2 24).getLane 32 0 = 6 ∧
    (smeGetRow a2 27).getLane 32 7 = 14 ∧
    (smeGetRow d2 8).getLane 64 0 = 10 ∧
    (smeGetRow d2 8).getLane 64 1 = 10 ∧
    (smeGetRow d2 8).getLane 64 2 = 20 ∧
    (smeGetRow d2 8).getLane 64 3 = 20 ∧
    (smeGetRow d2 11).getLane 64 0 = 10 ∧
    (smeGetRow d2 24).getLane 64 0 = 15 ∧
    (smeGetRow d2 27).getLane 64 3 = 30 ∧
    (smeGetRow a4 0).getLane 32 0 = 2 ∧
    (smeGetRow a4 3).getLane 32 3 = 2 ∧
    (smeGetRow a4 4).getLane 32 0 = 4 ∧
    (smeGetRow a4 7).getLane 32 3 = 4 ∧
    (smeGetRow a4 8).getLane 32 0 = 6 ∧
    (smeGetRow a4 11).getLane 32 3 = 6 ∧
    (smeGetRow a4 12).getLane 32 0 = 8 ∧
    (smeGetRow a4 15).getLane 32 3 = 8 := by
  native_decide

def zqiState (wvVal : UInt64) (smcr : UInt64)
    (sve : SveState) (sme : SmeState) : State :=
  { pc := 0x2000
    regs := RegFile.zero.set (x 8) wvVal
    sve := sve
    sme := sme
    smcrEl1 := smcr }

def zqiRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_za_quad_idx_exec_semantics :
    let aRun := zqiRun (zqiState 5
      (smcrEzt0Bit ||| smcrFa64Bit ||| 15) zqiS32N1Sve zqiS32N1Sme)
      (zqiInstr .smlal 32 1 (x 8) 0 (x 0) (x 2) 5)
    let sRun := zqiRun (zqiState 5
      (smcrEzt0Bit ||| smcrFa64Bit ||| 15) zqiS32N1Sve zqiS32N1Sme)
      (zqiInstr .umlsl 32 1 (x 8) 0 (x 0) (x 2) 5)
    aRun.pc = 0x2004 ∧ aRun.sve.vl = 128 ∧
    (smeGetRow aRun.sme 4).getLane 32 0 = 13 ∧
    (smeGetRow aRun.sme 7).getLane 32 3 = 79 ∧
    sRun.pc = 0x2004 ∧ sRun.sve.vl = 128 ∧
    (smeGetRow sRun.sme 5).getLane 32 0 = 0xFFFFFD0D ∧
    (smeGetRow sRun.sme 7).getLane 32 3 = 1 := by
  native_decide

def zqiSysSve : SveState :=
  zqiSveFrom 512 (fun r =>
    match r with
    | 0 => zqiZVec 8 (List.replicate 28 0 ++ [2, 3, 4, 5])
    | 2 => zqiZVec 8 (List.replicate 21 0 ++ [7] ++ List.replicate 10 0)
    | _ => ZReg.zero)

def zqiSysSme : SmeState :=
  zqiSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(4, zqiZVec 32 [0, 0, 0, 0, 0, 0, 0, 1,
                     0, 0, 0, 0, 0, 0, 0, 0]),
     (5, zqiZVec 32 [0, 0, 0, 0, 0, 0, 0, 2,
                     0, 0, 0, 0, 0, 0, 0, 0]),
     (6, zqiZVec 32 [0, 0, 0, 0, 0, 0, 0, 3,
                     0, 0, 0, 0, 0, 0, 0, 0]),
     (7, zqiZVec 32 [0, 0, 0, 0, 0, 0, 0, 4,
                     0, 0, 0, 0, 0, 0, 0, 0])]

def zqiSystemState (sm za : Bool) (cpacr smcr : UInt64)
    (ins : Instr) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 8) 5
             mem := Memory.zero.write32 0x2000 (encode ins)
             sve := zqiSysSve
             sme := { zqiSysSme with sm := sm, zaActive := za } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100, smcrEl1 := smcr,
             smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def zqiSystemRun (m : MachineState) : MachineState :=
  match stepSystem m with
  | .running m' => m'
  | _ => {}

theorem sme_za_quad_idx_system_access_and_exec :
    let ins := zqiInstr .smlal 32 1 (x 8) 0 (x 0) (x 2) 5
    let notSm := zqiSystemRun (zqiSystemState false true 0x03330000 0xC000000F ins)
    let inactiveZa := zqiSystemRun (zqiSystemState true false 0x03330000 0xC000000F ins)
    let cpacrOff := zqiSystemRun (zqiSystemState true true 0 0xC000000F ins)
    let allow := zqiSystemRun (zqiSystemState true true 0x03330000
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
    (smeGetRow allow.cpu.sme 4).getLane 32 7 = 15 ∧
    (smeGetRow allow.cpu.sme 5).getLane 32 7 = 23 ∧
    (smeGetRow allow.cpu.sme 6).getLane 32 7 = 31 ∧
    (smeGetRow allow.cpu.sme 7).getLane 32 7 = 39 ∧
    (smeGetRow allow.cpu.sme 4).getLane 32 0 = 0 := by
  native_decide
