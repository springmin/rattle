-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 ZA indexed FP8 FDOT and FMLALL FP8 (zzv/zzw and indexed). -/

def zfmIdxInstr (bits nreg : UInt32) (wv : Reg) (offset : UInt32)
    (zn zm : Reg) (index : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.zaFp8DotIdx bits nreg wv offset zn zm index)))

def zfmFmlallInstr (form : SmeZaDotForm) (nreg : UInt32) (wv : Reg)
    (offset : UInt32) (zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.zaFmlall form nreg wv offset zn zm)))

def zfmFmlallIdxInstr (nreg : UInt32) (wv : Reg) (offset : UInt32)
    (zn zm : Reg) (index : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.zaFmlallIdx nreg wv offset zn zm index)))

def zfmEncodingSamples : List (Instr × UInt32) :=
  [ (zfmIdxInstr 16 2 (x 8) 0 (x 0) (x 2) 0, 0xC1D20020)
  , (zfmIdxInstr 16 4 (x 10) 2 (x 4) (x 8) 3, 0xC118D4CA)
  , (zfmIdxInstr 32 2 (x 8) 0 (x 0) (x 2) 0, 0xC1520038)
  , (zfmIdxInstr 32 4 (x 10) 2 (x 4) (x 8) 3, 0xC158CC8A)
  , (zfmFmlallInstr .zzv 1 (x 8) 0 (x 0) (x 2), 0xC1320400)
  , (zfmFmlallInstr .zzv 2 (x 10) 4 (x 0) (x 2), 0xC1224003)
  , (zfmFmlallInstr .zzv 4 (x 9) 0 (x 4) (x 8), 0xC1382082)
  , (zfmFmlallInstr .zzw 2 (x 10) 4 (x 0) (x 2), 0xC1A24021)
  , (zfmFmlallInstr .zzw 4 (x 11) 0 (x 4) (x 8), 0xC1A960A0)
  , (zfmFmlallIdxInstr 1 (x 8) 0 (x 0) (x 2) 0, 0xC1420000)
  , (zfmFmlallIdxInstr 2 (x 10) 4 (x 0) (x 2) 3, 0xC1924027)
  , (zfmFmlallIdxInstr 4 (x 9) 0 (x 4) (x 8) 15, 0xC118ACC6)
  ]

theorem sme_za_fp8_more_encodings :
    zfmEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (zfmIdxInstr 16 2 (x 11) 7 (x 30) (x 15) 7)) =
      some (zfmIdxInstr 16 2 (x 11) 7 (x 30) (x 15) 7) ∧
    decode? (encode (zfmIdxInstr 32 4 (x 10) 5 (x 28) (x 14) 3)) =
      some (zfmIdxInstr 32 4 (x 10) 5 (x 28) (x 14) 3) ∧
    decode? (encode (zfmFmlallInstr .zzv 1 (x 11) 12 (x 31) (x 15))) =
      some (zfmFmlallInstr .zzv 1 (x 11) 12 (x 31) (x 15)) ∧
    decode? (encode (zfmFmlallInstr .zzv 2 (x 10) 4 (x 30) (x 15))) =
      some (zfmFmlallInstr .zzv 2 (x 10) 4 (x 30) (x 15)) ∧
    decode? (encode (zfmFmlallInstr .zzw 4 (x 11) 4 (x 28) (x 28))) =
      some (zfmFmlallInstr .zzw 4 (x 11) 4 (x 28) (x 28)) ∧
    decode? (encode (zfmFmlallIdxInstr 1 (x 11) 12 (x 31) (x 15) 15)) =
      some (zfmFmlallIdxInstr 1 (x 11) 12 (x 31) (x 15) 15) ∧
    decode? (encode (zfmFmlallIdxInstr 2 (x 10) 4 (x 30) (x 14) 12)) =
      some (zfmFmlallIdxInstr 2 (x 10) 4 (x 30) (x 14) 12) ∧
    decode? (encode (zfmFmlallIdxInstr 4 (x 9) 4 (x 28) (x 12) 15)) =
      some (zfmFmlallIdxInstr 4 (x 9) 4 (x 28) (x 12) 15) := by
  decide +kernel

def zfmZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def zfmSveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

def zfmSetRows (sme : SmeState) : List (Nat × ZReg) → SmeState
  | [] => sme
  | (r, v) :: rest => zfmSetRows (smeSetRow sme r v) rest

def zfmBytes (b : UInt64) (n : Nat) : ZReg :=
  zfmZVec 8 (List.replicate n b)

def zfmIdx16Sve : SveState :=
  zfmSveFrom 256 (fun r =>
    match r with
    | 30 => zfmBytes 0x3C 32
    | 31 => zfmBytes 0x40 32
    | 2 => zfmZVec 16 ([0, 0, 0, 0x4240] ++ List.replicate 7 0 ++
                       [0x4544] ++ List.replicate 4 0)
    | _ => ZReg.zero)

def zfmIdx16Sme : SmeState :=
  zfmSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(5, zfmZVec 16 ([0x3C00] ++ List.replicate 15 0)),
     (21, zfmZVec 16 (List.replicate 16 0))]

def zfmIdx32Sve : SveState :=
  zfmSveFrom 256 (fun r =>
    match r with
    | 30 => zfmBytes 0x3C 32
    | 31 => zfmBytes 0x40 32
    | 2 => zfmZVec 8 ([0, 0, 0, 0, 0, 0, 0, 0,
                       0x40, 0x42, 0x44, 0x45, 0, 0, 0, 0,
                       0, 0, 0, 0, 0, 0, 0, 0,
                       0x3C, 0x40, 0x42, 0x44, 0, 0, 0, 0])
    | _ => ZReg.zero)

def zfmIdx32Sme : SmeState :=
  { sm := true, zaActive := true, za := fun _ => ZReg.zero }

def zfmFmlallSve : SveState :=
  zfmSveFrom 128 (fun r =>
    match r with
    | 0 => zfmZVec 8 [0x3C, 0x40, 0x44, 0x48,
                      0x40, 0x3C, 0x48, 0x44,
                      0x44, 0x48, 0x3C, 0x40,
                      0x48, 0x44, 0x40, 0x3C]
    | 2 => zfmBytes 0x3C 16
    | _ => ZReg.zero)

def zfmFmlallSme : SmeState :=
  zfmSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(4, zfmZVec 32 [0x41200000, 0x41A00000, 0x41F00000, 0x42200000]),
     (5, zfmZVec 32 [0x41200000, 0x41A00000, 0x41F00000, 0x42200000]),
     (6, zfmZVec 32 [0x41200000, 0x41A00000, 0x41F00000, 0x42200000]),
     (7, zfmZVec 32 [0x41200000, 0x41A00000, 0x41F00000, 0x42200000]),
     (8, zfmZVec 32 [0x12345678, 0, 0, 0])]

def zfmFmlallW2Sve : SveState :=
  zfmSveFrom 128 (fun r =>
    match r with
    | 0 => zfmBytes 0x3C 16
    | 1 => zfmBytes 0x40 16
    | 2 => zfmBytes 0x40 16
    | 3 => zfmBytes 0x44 16
    | _ => ZReg.zero)

def zfmFmlallW2Sme : SmeState :=
  { sm := true, zaActive := true, za := fun _ => ZReg.zero }

def zfmFmlallIdxSve : SveState :=
  zfmSveFrom 256 (fun r =>
    match r with
    | 0 => zfmBytes 0x3C 32
    | 1 => zfmBytes 0x40 32
    | 2 => zfmZVec 8 (List.replicate 5 0 ++ [0x42] ++
                      List.replicate 15 0 ++ [0x44] ++
                      List.replicate 10 0)
    | _ => ZReg.zero)

def zfmFmlallIdxSme : SmeState :=
  { sm := true, zaActive := true, za := fun _ => ZReg.zero }

theorem sme_za_fp8_idx_dot_semantics :
    let r16 := smeZaFp8DotIdxState 16 2 256 5 0 30 2 3 0
      zfmIdx16Sve zfmIdx16Sme
    let r32 := smeZaFp8DotIdxState 32 2 256 5 0 30 2 2 0
      zfmIdx32Sve zfmIdx32Sme
    (smeGetRow r16 5).getLane 16 0 = 0x4600 ∧
    (smeGetRow r16 5).getLane 16 7 = 0x4500 ∧
    (smeGetRow r16 5).getLane 16 8 = 0x4880 ∧
    (smeGetRow r16 5).getLane 16 15 = 0x4880 ∧
    (smeGetRow r16 21).getLane 16 0 = 0x4900 ∧
    (smeGetRow r16 21).getLane 16 8 = 0x4C80 ∧
    (smeGetRow r32 5).getLane 32 0 = 0x41600000 ∧
    (smeGetRow r32 5).getLane 32 3 = 0x41600000 ∧
    (smeGetRow r32 5).getLane 32 4 = 0x41200000 ∧
    (smeGetRow r32 5).getLane 32 7 = 0x41200000 ∧
    (smeGetRow r32 21).getLane 32 0 = 0x41E00000 ∧
    (smeGetRow r32 21).getLane 32 4 = 0x41A00000 := by
  native_decide

theorem sme_za_fmlall_semantics :
    let z1 := smeZaFmlallState .zzv 1 128 5 0 0 2 0
      zfmFmlallSve zfmFmlallSme
    let w2 := smeZaFmlallState .zzw 2 128 5 4 0 2 0
      zfmFmlallW2Sve zfmFmlallW2Sme
    let i2 := smeZaFmlallIdxState 2 256 5 4 0 2 5 0
      zfmFmlallIdxSve zfmFmlallIdxSme
    (smeGetRow z1 4).getLane 32 0 = 0x41300000 ∧
    (smeGetRow z1 4).getLane 32 1 = 0x41B00000 ∧
    (smeGetRow z1 4).getLane 32 2 = 0x42080000 ∧
    (smeGetRow z1 4).getLane 32 3 = 0x42400000 ∧
    (smeGetRow z1 5).getLane 32 0 = 0x41400000 ∧
    (smeGetRow z1 5).getLane 32 3 = 0x42300000 ∧
    (smeGetRow z1 6).getLane 32 2 = 0x41F80000 ∧
    (smeGetRow z1 7).getLane 32 0 = 0x41900000 ∧
    (smeGetRow z1 8).getLane 32 0 = 0x12345678 ∧
    (smeGetRow w2 0).getLane 32 0 = 0x40000000 ∧
    (smeGetRow w2 3).getLane 32 3 = 0x40000000 ∧
    (smeGetRow w2 8).getLane 32 0 = 0x41000000 ∧
    (smeGetRow w2 11).getLane 32 3 = 0x41000000 ∧
    (smeGetRow i2 8).getLane 32 0 = 0x40400000 ∧
    (smeGetRow i2 8).getLane 32 3 = 0x40400000 ∧
    (smeGetRow i2 8).getLane 32 4 = 0x40800000 ∧
    (smeGetRow i2 8).getLane 32 7 = 0x40800000 ∧
    (smeGetRow i2 24).getLane 32 0 = 0x40C00000 ∧
    (smeGetRow i2 24).getLane 32 4 = 0x41000000 := by
  native_decide

def zfmState (wvVal fpmr smcr : UInt64) (vl : Nat)
    (sve : SveState) (sme : SmeState) : State :=
  { pc := 0x2000
    regs := RegFile.zero.set (x 8) wvVal
    fpmr := fpmr
    sve := { sve with vl := vl }
    sme := sme
    smcrEl1 := smcr }

def zfmRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_za_fp8_more_exec_semantics :
    let mRun := zfmRun (zfmState 5 0x10000
      (smcrEzt0Bit ||| smcrFa64Bit ||| 15) 128 zfmFmlallSve zfmFmlallSme)
      (zfmFmlallInstr .zzv 1 (x 8) 0 (x 0) (x 2))
    let miRun := zfmRun (zfmState 5 0
      (smcrEzt0Bit ||| smcrFa64Bit ||| 15) 256 zfmFmlallIdxSve zfmFmlallIdxSme)
      (zfmFmlallIdxInstr 2 (x 8) 4 (x 0) (x 2) 5)
    let dRun := zfmRun (zfmState 5 0
      (smcrEzt0Bit ||| smcrFa64Bit ||| 15) 256 zfmIdx16Sve zfmIdx16Sme)
      (zfmIdxInstr 16 2 (x 8) 0 (x 30) (x 2) 3)
    mRun.pc = 0x2004 ∧ mRun.sve.vl = 128 ∧
    (smeGetRow mRun.sme 4).getLane 32 0 = 0x41280000 ∧
    (smeGetRow mRun.sme 4).getLane 32 3 = 0x42300000 ∧
    miRun.pc = 0x2004 ∧ miRun.sve.vl = 256 ∧
    (smeGetRow miRun.sme 8).getLane 32 0 = 0x40400000 ∧
    (smeGetRow miRun.sme 8).getLane 32 4 = 0x40800000 ∧
    dRun.pc = 0x2004 ∧ dRun.sve.vl = 256 ∧
    (smeGetRow dRun.sme 5).getLane 16 0 = 0x4600 ∧
    (smeGetRow dRun.sme 21).getLane 16 8 = 0x4C80 := by
  native_decide

def zfmSystemState (vl : Nat) (sve : SveState) (sme : SmeState)
    (wvVal fpmr smcpacr smcr : UInt64) (sm za : Bool) (ins : Instr) :
    MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 8) wvVal
             mem := Memory.zero.write32 0x2000 (encode ins)
             fpmr := fpmr
             sve := { sve with vl := vl }
             sme := { sme with sm := sm, zaActive := za } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := smcpacr, cptrEl3 := 0x1100, smcrEl1 := smcr,
             smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             scrEl3 := scrHxenBit ||| scrEnfpmBit,
             hcrxEl2 := hcrxEnfpmBit,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def zfmSystemRun (m : MachineState) : MachineState :=
  match stepSystem m with
  | .running m' => m'
  | _ => {}

def zfmSysFmlallSve : SveState :=
  zfmSveFrom 512 (fun r =>
    match r with
    | 0 => zfmZVec 8 (List.replicate 28 0 ++ [0x3C, 0x40, 0x44, 0x48])
    | 2 => zfmZVec 8 (List.replicate 28 0 ++ [0x3C, 0x3C, 0x3C, 0x3C])
    | _ => ZReg.zero)

def zfmSysFmlallSme : SmeState :=
  zfmSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(4, zfmZVec 32 ([0, 0, 0, 0, 0, 0, 0, 0x3F800000] ++
                     List.replicate 8 0)),
     (5, zfmZVec 32 ([0, 0, 0, 0, 0, 0, 0, 0x40000000] ++
                     List.replicate 8 0)),
     (6, zfmZVec 32 ([0, 0, 0, 0, 0, 0, 0, 0x40400000] ++
                     List.replicate 8 0)),
     (7, zfmZVec 32 ([0, 0, 0, 0, 0, 0, 0, 0x40800000] ++
                     List.replicate 8 0))]

theorem sme_za_fmlall_system_access_and_exec :
    let ins := zfmFmlallInstr .zzv 1 (x 8) 0 (x 0) (x 2)
    let notSm := zfmSystemRun (zfmSystemState 512 zfmSysFmlallSve
      zfmSysFmlallSme 5 0 0x03330000 0xC000000F false true ins)
    let inactiveZa := zfmSystemRun (zfmSystemState 512 zfmSysFmlallSve
      zfmSysFmlallSme 5 0 0x03330000 0xC000000F true false ins)
    let cpacrOff := zfmSystemRun (zfmSystemState 512 zfmSysFmlallSve
      zfmSysFmlallSme 5 0 0 0xC000000F true true ins)
    let allow := zfmSystemRun (zfmSystemState 512 zfmSysFmlallSve
      zfmSysFmlallSme 5 0 0x03330000 (smcrEzt0Bit ||| smcrFa64Bit ||| 1)
      true true ins)
    notSm.sys.currentEl = .el1 ∧ notSm.cpu.pc = 0x400000 ∧
    notSm.sys.esrEl1 = esrForSmeAccessTrap .notStreaming ∧
    inactiveZa.sys.esrEl1 = esrForSmeAccessTrap .inactiveZA ∧
    cpacrOff.sys.esrEl1 = esrForSmeAccessTrap .accessTrap ∧
    allow.sys.currentEl = .el1 ∧ allow.cpu.pc = 0x2004 ∧
    allow.cpu.sve.vl = 512 ∧
    (smeGetRow allow.cpu.sme 4).getLane 32 7 = 0x40000000 ∧
    (smeGetRow allow.cpu.sme 5).getLane 32 7 = 0x40800000 ∧
    (smeGetRow allow.cpu.sme 6).getLane 32 7 = 0x40E00000 ∧
    (smeGetRow allow.cpu.sme 7).getLane 32 7 = 0x41400000 := by
  native_decide

def zfmSysIdxDotSve : SveState :=
  zfmSveFrom 512 (fun r =>
    match r with
    | 30 => zfmZVec 8 (List.replicate 30 0 ++ [0x3C, 0x3C])
    | 31 => zfmZVec 8 (List.replicate 30 0 ++ [0x40, 0x40])
    | 2 => zfmZVec 8 (List.replicate 22 0 ++ [0x40, 0x42] ++
                      List.replicate 8 0)
    | _ => ZReg.zero)

def zfmSysIdxDotSme : SmeState :=
  zfmSetRows { sm := true, zaActive := true, za := fun _ => ZReg.zero }
    [(5, zfmZVec 16 (List.replicate 15 0 ++ [0x3C00])),
     (21, zfmZVec 16 (List.replicate 15 0 ++ [0x4000]))]

theorem sme_za_fp8_idx_dot_system_access_and_exec :
    let ins := zfmIdxInstr 16 2 (x 8) 0 (x 30) (x 2) 3
    let notSm := zfmSystemRun (zfmSystemState 512 zfmSysIdxDotSve
      zfmSysIdxDotSme 5 0 0x03330000 0xC000000F false true ins)
    let allow := zfmSystemRun (zfmSystemState 512 zfmSysIdxDotSve
      zfmSysIdxDotSme 5 0 0x03330000 (smcrEzt0Bit ||| smcrFa64Bit ||| 1)
      true true ins)
    notSm.sys.currentEl = .el1 ∧ notSm.cpu.pc = 0x400000 ∧
    notSm.sys.esrEl1 = esrForSmeAccessTrap .notStreaming ∧
    allow.sys.currentEl = .el1 ∧ allow.cpu.pc = 0x2004 ∧
    allow.cpu.sve.vl = 512 ∧
    (smeGetRow allow.cpu.sme 5).getLane 16 15 = 0x4600 ∧
    (smeGetRow allow.cpu.sme 21).getLane 16 15 = 0x4A00 ∧
    (smeGetRow allow.cpu.sme 5).getLane 16 0 = 0 := by
  native_decide

def zfmSysFmlallIdxSve : SveState :=
  zfmSveFrom 512 (fun r =>
    match r with
    | 0 => zfmZVec 8 (List.replicate 28 0 ++ [0x3C, 0x40, 0x44, 0x48])
    | 2 => zfmZVec 8 (List.replicate 21 0 ++ [0x40] ++ List.replicate 10 0)
    | _ => ZReg.zero)

def zfmSysFmlallIdxSme : SmeState :=
  { sm := true, zaActive := true, za := fun _ => ZReg.zero }

theorem sme_za_fmlall_idx_system_access_and_exec :
    let ins := zfmFmlallIdxInstr 1 (x 8) 0 (x 0) (x 2) 5
    let notSm := zfmSystemRun (zfmSystemState 512 zfmSysFmlallIdxSve
      zfmSysFmlallIdxSme 5 0 0x03330000 0xC000000F false true ins)
    let allow := zfmSystemRun (zfmSystemState 512 zfmSysFmlallIdxSve
      zfmSysFmlallIdxSme 5 0 0x03330000 (smcrEzt0Bit ||| smcrFa64Bit ||| 1)
      true true ins)
    notSm.sys.currentEl = .el1 ∧ notSm.cpu.pc = 0x400000 ∧
    notSm.sys.esrEl1 = esrForSmeAccessTrap .notStreaming ∧
    allow.sys.currentEl = .el1 ∧ allow.cpu.pc = 0x2004 ∧
    allow.cpu.sve.vl = 512 ∧
    (smeGetRow allow.cpu.sme 4).getLane 32 7 = 0x40000000 ∧
    (smeGetRow allow.cpu.sme 5).getLane 32 7 = 0x40800000 ∧
    (smeGetRow allow.cpu.sme 6).getLane 32 7 = 0x41000000 ∧
    (smeGetRow allow.cpu.sme 7).getLane 32 7 = 0x41800000 := by
  native_decide
