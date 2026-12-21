-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 floating-point/BFloat16 MOP4 quarter-tile outer-product
    instructions FMOP4A/FMOP4S (.H/.S/.D non-widening, widening FP16->FP32),
    BFMOP4A/BFMOP4S (.H non-widening, widening BF16->FP32). -/

def fm4Instr (isBf isSub widening : Bool) (srcBits bits nreg mreg : UInt32)
    (zn zm : Reg) (da : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp
    (.fpMop4 isBf isSub widening srcBits bits nreg mreg zn zm da)))

def fm4EncodingSamples : List (Instr × UInt32) :=
  [ (fm4Instr false false false 16 16 1 1 (x 0) (x 16) 0, 0x81000008)
  , (fm4Instr false true false 16 16 2 2 (x 6) (x 22) 1, 0x811602D9)
  , (fm4Instr true false false 16 16 1 2 (x 14) (x 30) 1, 0x813E01C9)
  , (fm4Instr true true false 16 16 2 1 (x 10) (x 26) 0, 0x812A0358)
  , (fm4Instr false false false 32 32 1 2 (x 2) (x 18) 3, 0x80120043)
  , (fm4Instr false true false 32 32 2 1 (x 12) (x 28) 2, 0x800C0392)
  , (fm4Instr false false false 64 64 1 2 (x 4) (x 20) 5, 0x80D4008D)
  , (fm4Instr false true false 64 64 2 2 (x 8) (x 24) 7, 0x80D8031F)
  , (fm4Instr false false true 16 32 1 2 (x 0) (x 16) 0, 0x81300000)
  , (fm4Instr false true true 16 32 2 2 (x 6) (x 22) 3, 0x813602D3)
  , (fm4Instr true false true 16 32 1 2 (x 0) (x 16) 0, 0x81100000)
  , (fm4Instr true true true 16 32 2 2 (x 6) (x 22) 3, 0x811602D3)
  ]

theorem sme_fp_mop4_encodings :
    fm4EncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (fm4Instr false false false 16 16 2 1 (x 14) (x 18) 1)) =
      some (fm4Instr false false false 16 16 2 1 (x 14) (x 18) 1) ∧
    decode? (encode (fm4Instr true true true 16 32 2 1 (x 12) (x 30) 2)) =
      some (fm4Instr true true true 16 32 2 1 (x 12) (x 30) 2) := by
  decide +kernel

def fm4ZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def fm4SveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

def fm4SetTiles (sme : SmeState) (esize : Nat)
    : List (Nat × Nat × Nat × UInt64) → SmeState
  | [] => sme
  | (tile, r, c, v) :: rest =>
      fm4SetTiles (smeSetTileElemE sme esize tile r c v) esize rest

theorem sme_fp_mop4_single_nonwide :
    let sve : SveState :=
      fm4SveFrom 128 (fun r =>
        match r with
        | 0 => fm4ZVec 32 [0x3F800000, 0x40000000, 0x40400000, 0x40800000]
        | 1 => fm4ZVec 32 [0x40A00000, 0x40C00000, 0x40E00000, 0x41000000]
        | 16 => fm4ZVec 32 [0x41200000, 0x41A00000, 0x41F00000, 0x42200000]
        | 17 => fm4ZVec 32 [0x42480000, 0x42700000, 0x428C0000, 0x42A00000]
        | _ => ZReg.zero)
    let old := fm4SetTiles { sm := true, zaActive := true } 32
      [(0, 0, 0, 0x40A00000)]
    let a := smeFpMop4State false false false 32 32 2 2 128 0 16 0 sve old
    let s := smeFpMop4State false true false 32 32 2 2 128 0 16 0 sve old
    let d1 := smeFpMop4State false false false 32 32 2 2 128 0 16 1 sve old
    smeGetTileElemE a 32 0 0 0 = 0x41700000 ∧
    smeGetTileElemE a 32 0 0 1 = 0x41A00000 ∧
    smeGetTileElemE a 32 0 0 2 = 0x43160000 ∧
    smeGetTileElemE a 32 0 2 3 = 0x440C0000 ∧
    smeGetTileElemE a 32 0 3 0 = 0x43480000 ∧
    smeGetTileElemE s 32 0 0 0 = 0xC0A00000 ∧
    smeGetTileElemE s 32 0 0 2 = 0xC3160000 ∧
    smeGetTileElemE s 32 0 2 3 = 0xC40C0000 ∧
    smeGetTileElemE d1 32 1 0 0 = 0x41200000 ∧
    smeGetTileElemE d1 32 0 0 0 = 0x40A00000 ∧
    smeGetTileElemE a 32 2 0 0 = 0 := by
  native_decide

theorem sme_fp_mop4_half_nonwide :
    let sve : SveState :=
      fm4SveFrom 128 (fun r =>
        match r with
        | 0 => fm4ZVec 16 [0x3C00, 0x4000, 0x4200, 0x4400,
                            0x4500, 0x4600, 0x4700, 0x4800]
        | 16 => fm4ZVec 16 (List.replicate 8 0x3C00)
        | 17 => fm4ZVec 16 (List.replicate 8 0x4000)
        | _ => ZReg.zero)
    let old := fm4SetTiles { sm := true, zaActive := true } 16
      [(0, 0, 0, 0x4500)]
    let a := smeFpMop4State false false false 16 16 1 2 128 0 16 0 sve old
    let s := smeFpMop4State false true false 16 16 1 2 128 0 16 0 sve old
    smeGetTileElemE a 16 0 0 0 = 0x4600 ∧
    smeGetTileElemE a 16 0 0 4 = 0x3C00 ∧
    smeGetTileElemE a 16 0 4 0 = 0x4900 ∧
    smeGetTileElemE a 16 0 7 7 = 0x4C00 ∧
    smeGetTileElemE s 16 0 0 0 = 0x4400 ∧
    smeGetTileElemE s 16 0 4 0 = 0xC900 ∧
    smeGetTileElemE s 16 0 7 7 = 0xCC00 := by
  native_decide

theorem sme_fp_mop4_double_nonwide :
    let sve : SveState :=
      fm4SveFrom 128 (fun r =>
        match r with
        | 0 => fm4ZVec 64 [0x4000000000000000, 0x4008000000000000]
        | 1 => fm4ZVec 64 [0x4010000000000000, 0x4014000000000000]
        | 16 => fm4ZVec 64 [0x4024000000000000, 0x4034000000000000]
        | 17 => fm4ZVec 64 [0x403E000000000000, 0x4044000000000000]
        | _ => ZReg.zero)
    let zero : SmeState := { sm := true, zaActive := true }
    let a := smeFpMop4State false false false 64 64 2 2 128 0 16 2 sve zero
    let s := smeFpMop4State false true false 64 64 2 2 128 0 16 2 sve zero
    smeGetTileElemE a 64 2 0 0 = 0x4034000000000000 ∧
    smeGetTileElemE a 64 2 0 1 = 0x4054000000000000 ∧
    smeGetTileElemE a 64 2 1 0 = 0x4056800000000000 ∧
    smeGetTileElemE a 64 2 1 1 = 0x4069000000000000 ∧
    smeGetTileElemE a 64 0 0 0 = 0 ∧
    smeGetTileElemE s 64 2 0 0 = 0xC034000000000000 := by
  native_decide

theorem sme_fp_mop4_widening_fp16 :
    let sve : SveState :=
      fm4SveFrom 128 (fun r =>
        match r with
        | 0 => fm4ZVec 16 [0x3C00, 0x4000, 0x4200, 0x4400,
                            0x4500, 0x4600, 0x4700, 0x4800]
        | 1 => fm4ZVec 16 [0x4000, 0x3C00, 0x4400, 0x4200,
                            0x4600, 0x4500, 0x4800, 0x4700]
        | 16 => fm4ZVec 16 [0x3C00, 0x3C00, 0x3C00, 0x4000,
                             0x4000, 0x3C00, 0x4000, 0x4000]
        | 17 => fm4ZVec 16 [0x4900, 0x4900, 0x4900, 0x4D00,
                             0x4D00, 0x4900, 0x4D00, 0x4D00]
        | _ => ZReg.zero)
    let old := fm4SetTiles { sm := true, zaActive := true } 32
      [(0, 0, 0, 0x40A00000)]
    let a := smeFpMop4State false false true 16 32 2 2 128 0 16 0 sve old
    let s := smeFpMop4State false true true 16 32 2 2 128 0 16 0 sve old
    smeGetTileElemE a 32 0 0 0 = 0x41000000 ∧
    smeGetTileElemE a 32 0 0 1 = 0x40A00000 ∧
    smeGetTileElemE a 32 0 1 0 = 0x40E00000 ∧
    smeGetTileElemE a 32 0 1 1 = 0x41300000 ∧
    smeGetTileElemE a 32 0 0 2 = 0x40A00000 ∧
    smeGetTileElemE a 32 0 1 3 = 0x41600000 ∧
    smeGetTileElemE a 32 0 2 0 = 0x42DC0000 ∧
    smeGetTileElemE a 32 0 3 1 = 0x43660000 ∧
    smeGetTileElemE a 32 0 2 2 = 0x432A0000 ∧
    smeGetTileElemE a 32 0 3 3 = 0x43960000 ∧
    smeGetTileElemE s 32 0 0 0 = 0x40000000 ∧
    smeGetTileElemE s 32 0 3 3 = 0xC3960000 := by
  native_decide

theorem sme_fp_mop4_bf16 :
    let sveH : SveState :=
      fm4SveFrom 128 (fun r =>
        match r with
        | 0 => fm4ZVec 16 [0x3F80, 0x4000, 0x4040, 0x4080,
                            0x40A0, 0x40C0, 0x40E0, 0x4100]
        | 16 => fm4ZVec 16 [0x3F80, 0x4000, 0x4040, 0x4080,
                             0x40A0, 0x40C0, 0x40E0, 0x4100]
        | _ => ZReg.zero)
    let oldH := fm4SetTiles { sm := true, zaActive := true } 16
      [(0, 2, 3, 0x40A0)]
    let ha := smeFpMop4State true false false 16 16 1 1 128 0 16 0 sveH oldH
    let hs := smeFpMop4State true true false 16 16 1 1 128 0 16 0 sveH oldH
    let sveW : SveState :=
      fm4SveFrom 128 (fun r =>
        match r with
        | 0 => fm4ZVec 16 [0x3F80, 0x4000, 0x4040, 0x4080,
                            0x40A0, 0x40C0, 0x40E0, 0x4100]
        | 1 => fm4ZVec 16 [0x4000, 0x3F80, 0x4080, 0x4040,
                            0x40C0, 0x40A0, 0x4100, 0x40E0]
        | 16 => fm4ZVec 16 [0x3F80, 0x3F80, 0x3F80, 0x4000,
                             0x4000, 0x3F80, 0x4000, 0x4000]
        | 17 => fm4ZVec 16 [0x4120, 0x4120, 0x4120, 0x41A0,
                             0x41A0, 0x4120, 0x41A0, 0x41A0]
        | _ => ZReg.zero)
    let oldW := fm4SetTiles { sm := true, zaActive := true } 32
      [(0, 0, 0, 0x40A00000)]
    let wa := smeFpMop4State true false true 16 32 2 2 128 0 16 0 sveW oldW
    let ws := smeFpMop4State true true true 16 32 2 2 128 0 16 0 sveW oldW
    smeGetTileElemE ha 16 0 2 3 = 0x4188 ∧
    smeGetTileElemE hs 16 0 2 3 = 0xC0E0 ∧
    smeGetTileElemE wa 32 0 0 0 = 0x41000000 ∧
    smeGetTileElemE wa 32 0 1 3 = 0x41600000 ∧
    smeGetTileElemE wa 32 0 2 2 = 0x432A0000 ∧
    smeGetTileElemE ws 32 0 0 0 = 0x40000000 := by
  native_decide

def fm4Run (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_fp_mop4_exec_semantics :
    let sve : SveState :=
      fm4SveFrom 128 (fun r =>
        match r with
        | 0 => fm4ZVec 32 (List.replicate 4 0x3F800000)
        | 16 => fm4ZVec 32 (List.replicate 4 0x40000000)
        | _ => ZReg.zero)
    let sme : SmeState := { sm := true, zaActive := true }
    let s : State := { pc := 0x2000, sve := sve, sme := sme }
    let r := fm4Run s (fm4Instr false false false 32 32 1 1 (x 0) (x 16) 0)
    r.pc = 0x2004 ∧ r.sve.vl = 128 ∧
    smeGetTileElemE r.sme 32 0 0 0 = 0x40000000 ∧
    smeGetTileElemE r.sme 32 0 3 3 = 0x40000000 := by
  native_decide

def fm4SystemState (vl : Nat) (sve : SveState) (sme : SmeState)
    (sm za : Bool) (cpacr smcr : UInt64) (ins : Instr) : MachineState :=
  { cpu := { pc := 0x2000
             mem := Memory.zero.write32 0x2000 (encode ins)
             sve := { sve with vl := vl }
             sme := { sme with sm := sm, zaActive := za } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100, smcrEl1 := smcr,
             smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def fm4SystemRun (m : MachineState) : MachineState :=
  match stepSystem m with
  | .running m' => m'
  | _ => {}

theorem sme_fp_mop4_system_access_and_exec :
    let ins := fm4Instr false false false 32 32 1 1 (x 0) (x 16) 0
    let sve : SveState :=
      fm4SveFrom 512 (fun r =>
        match r with
        | 0 => fm4ZVec 32 (List.replicate 16 0x3F800000)
        | 16 => fm4ZVec 32 (List.replicate 16 0x3F800000)
        | _ => ZReg.zero)
    let sme : SmeState := { sm := true, zaActive := true }
    let notSm := fm4SystemRun (fm4SystemState 512 sve sme
      false true 0x03330000 0xC000000F ins)
    let inactiveZa := fm4SystemRun (fm4SystemState 512 sve sme
      true false 0x03330000 0xC000000F ins)
    let cpacrOff := fm4SystemRun (fm4SystemState 512 sve sme
      true true 0 0xC000000F ins)
    let allow := fm4SystemRun (fm4SystemState 512 sve sme
      true true 0x03330000 (smcrEzt0Bit ||| smcrFa64Bit ||| 1) ins)
    notSm.sys.currentEl = .el1 ∧ notSm.cpu.pc = 0x400000 ∧
    notSm.sys.esrEl1 = esrForSmeAccessTrap .notStreaming ∧
    inactiveZa.sys.esrEl1 = esrForSmeAccessTrap .inactiveZA ∧
    cpacrOff.sys.esrEl1 = esrForSmeAccessTrap .accessTrap ∧
    allow.sys.currentEl = .el1 ∧ allow.cpu.pc = 0x2004 ∧
    allow.cpu.sve.vl = 512 ∧
    smeGetTileElemE allow.cpu.sme 32 0 0 0 = 0x3F800000 ∧
    smeGetTileElemE allow.cpu.sme 32 0 7 7 = 0x3F800000 ∧
    smeGetTileElemE allow.cpu.sme 32 0 8 0 = 0 := by
  native_decide
