-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 mixed signed/unsigned ZA accumulation: SUDOT/USDOT 4-way byte dot
    products (zzv/zzw/indexed) and SUMLALL/USMLALL byte multiply-add over
    quad-vector groups (zzv/indexed). -/

def mdDotInstr (kind : SmeZaDotKind) (form : SmeZaDotForm) (bits nreg : UInt32)
    (wv : Reg) (offset : UInt32) (zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.zaDot kind form bits nreg wv offset zn zm)))

def mdDotIdxInstr (kind : SmeZaDotKind) (nreg : UInt32) (wv : Reg)
    (offset : UInt32) (zn zm : Reg) (index : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.zaDotIdx kind nreg wv offset zn zm index)))

def mdQuadInstr (kind : SmeZaWideKind) (form : SmeZaDotForm) (bits nreg : UInt32)
    (wv : Reg) (offset : UInt32) (zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.zaQuad kind form bits nreg wv offset zn zm)))

def mdQuadIdxInstr (kind : SmeZaWideKind) (bits nreg : UInt32) (wv : Reg)
    (offset : UInt32) (zn zm : Reg) (index : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.zaQuadIdx kind bits nreg wv offset zn zm index)))

def mdEncodingSamples : List (Instr × UInt32) :=
  [ (mdDotInstr .sudot .zzv 32 2 (x 9) 5 (x 6) (x 7), 0xC12734DD)
  , (mdDotInstr .usdot .zzv 32 4 (x 11) 0 (x 12) (x 15), 0xC13F7588)
  , (mdDotInstr .usdot .zzw 32 2 (x 8) 7 (x 10) (x 4), 0xC1A4154F)
  , (mdDotInstr .usdot .zzw 32 4 (x 10) 3 (x 20) (x 16), 0xC1B1568B)
  , (mdDotIdxInstr .sudot 2 (x 9) 6 (x 14) (x 5) 3, 0xC1553DFE)
  , (mdDotIdxInstr .sudot 4 (x 11) 1 (x 8) (x 15) 2, 0xC15FF939)
  , (mdDotIdxInstr .usdot 2 (x 8) 0 (x 30) (x 0) 1, 0xC15017E8)
  , (mdDotIdxInstr .usdot 4 (x 10) 7 (x 28) (x 12) 0, 0xC15CD3AF)
  , (mdQuadInstr .usmlal .zzv 32 1 (x 9) 8 (x 5) (x 6), 0xC12624A6)
  , (mdQuadInstr .usmlal .zzv 32 2 (x 10) 4 (x 8) (x 7), 0xC1274105)
  , (mdQuadInstr .usmlal .zzv 32 4 (x 8) 0 (x 28) (x 15), 0xC13F0384)
  , (mdQuadInstr .sumlal .zzv 32 2 (x 11) 0 (x 30) (x 1), 0xC12163D4)
  , (mdQuadInstr .sumlal .zzv 32 4 (x 10) 4 (x 12) (x 10), 0xC13A4195)
  , (mdQuadIdxInstr .usmlal 32 1 (x 8) 8 (x 7) (x 5) 13, 0xC10594E6)
  , (mdQuadIdxInstr .usmlal 32 2 (x 9) 4 (x 14) (x 6) 11, 0xC11629E7)
  , (mdQuadIdxInstr .usmlal 32 4 (x 10) 0 (x 12) (x 9) 14, 0xC119CDA4)
  , (mdQuadIdxInstr .sumlal 32 1 (x 11) 4 (x 31) (x 15) 15, 0xC10FFFF5)
  , (mdQuadIdxInstr .sumlal 32 2 (x 8) 0 (x 2) (x 3) 4, 0xC1130470)
  , (mdQuadIdxInstr .sumlal 32 4 (x 9) 4 (x 28) (x 12) 10, 0xC11CABB5)
  ]

theorem sme_mixed_dot_mlall_encodings :
    mdEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (mdDotIdxInstr .sudot 4 (x 10) 5 (x 20) (x 9) 3)) =
      some (mdDotIdxInstr .sudot 4 (x 10) 5 (x 20) (x 9) 3) ∧
    decode? (encode (mdQuadInstr .usmlal .zzv 32 2 (x 9) 4 (x 12) (x 15))) =
      some (mdQuadInstr .usmlal .zzv 32 2 (x 9) 4 (x 12) (x 15)) ∧
    -- SUDOT has no zzw form and mixed dot products are 32-bit only
    encode (mdDotInstr .sudot .zzw 32 2 (x 8) 0 (x 0) (x 0)) = 0 ∧
    encode (mdDotInstr .sudot .zzv 64 2 (x 8) 0 (x 0) (x 0)) = 0 ∧
    encode (mdDotInstr .usdot .zzv 64 2 (x 8) 0 (x 0) (x 0)) = 0 ∧
    -- mixed quad forms are 32-bit; SUMLALL zzv needs 2/4 groups
    encode (mdQuadInstr .sumlal .zzv 32 1 (x 8) 0 (x 0) (x 0)) = 0 ∧
    encode (mdQuadInstr .sumlal .zzw 32 2 (x 8) 0 (x 0) (x 0)) = 0 ∧
    encode (mdQuadInstr .usmlal .zzv 64 2 (x 8) 0 (x 0) (x 0)) = 0 ∧
    encode (mdQuadIdxInstr .usmlal 64 2 (x 8) 0 (x 0) (x 0) 0) = 0 ∧
    encode (mdDotIdxInstr .usdot 2 (x 8) 0 (x 0) (x 0) 4) = 0 ∧
    encode (mdDotIdxInstr .sdot 2 (x 8) 0 (x 0) (x 0) 0) = 0 := by
  decide +kernel

def mdZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def mdSve (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

def mdSetRow (sme : SmeState) (row : Nat) (v : ZReg) : SmeState :=
  smeSetRow sme row v

def mdZ4Bytes : ZReg :=
  mdZVec 8 [1, 2, 0x80, 0xFF, 1, 2, 0x80, 0xFF,
            1, 2, 0x80, 0xFF, 1, 2, 0x80, 0xFF]

def mdZ5Bytes : ZReg := mdZVec 8 (List.replicate 16 (1 : UInt64))

def mdZ6Bytes : ZReg :=
  mdZVec 8 [1, 2, 0xFF, 0xFE, 1, 2, 0xFF, 0xFE,
            1, 2, 0xFF, 0xFE, 1, 2, 0xFF, 0xFE]

theorem sme_mixed_dot_zzv_zzw_semantics :
    let sve := mdSve 128 (fun r =>
      match r with
      | 4 => mdZ4Bytes
      | 5 => mdZ5Bytes
      | 6 => mdZ6Bytes
      | 8 => mdZ4Bytes
      | 9 => mdZ5Bytes
      | 10 => mdZ6Bytes
      | 11 => mdZ6Bytes
      | _ => ZReg.zero)
    let old := mdSetRow { sm := true, zaActive := true } 3
      (mdZVec 32 [10, 0, 0, 0])
    let zero : SmeState := { sm := true, zaActive := true }
    let su := smeZaDotState .sudot .zzv 32 2 128 1 2 4 6 sve old
    let us := smeZaDotState .usdot .zzv 32 2 128 1 2 4 6 sve old
    let usw := smeZaDotState .usdot .zzw 32 2 128 0 0 8 10 sve zero
    (smeGetRow su 3).getLane 32 0 = 0xFFFF7F91 ∧
    (smeGetRow su 11).getLane 32 0 = 0x00000200 ∧
    (smeGetRow us 3).getLane 32 0 = 0xFFFFFD91 ∧
    (smeGetRow us 11).getLane 32 0 = 0x00000000 ∧
    (smeGetRow usw 0).getLane 32 0 = 0xFFFFFD87 ∧
    (smeGetRow usw 8).getLane 32 0 = 0x00000000 := by
  native_decide

def mdZ12Lanes : ZReg :=
  mdZVec 8 [1, 2, 3, 4, 5, 6, 7, 8,
            0x80, 1, 1, 1, 0xFF, 1, 1, 1]

def mdZ13Ones : ZReg := mdZVec 8 (List.replicate 16 (1 : UInt64))

def mdZ14Indexed : ZReg :=
  mdZVec 8 [0, 0, 0, 0, 1, 0xFF, 2, 0xFE,
            0, 0, 0, 0, 0, 0, 0, 0]

theorem sme_mixed_dot_indexed_semantics :
    let sve := mdSve 128 (fun r =>
      match r with
      | 12 => mdZ12Lanes
      | 13 => mdZ13Ones
      | 14 => mdZ14Indexed
      | _ => ZReg.zero)
    let zero : SmeState := { sm := true, zaActive := true }
    let su := smeZaDotIdxState .sudot 32 2 128 0 0 12 14 1 sve zero
    let us := smeZaDotIdxState .usdot 32 2 128 0 0 12 14 1 sve zero
    (smeGetRow su 0).getLane 32 0 = 0x000005FD ∧
    (smeGetRow su 0).getLane 32 1 = 0x00000DFD ∧
    (smeGetRow su 0).getLane 32 2 = 0x0000017F ∧
    (smeGetRow su 0).getLane 32 3 = 0x000001FE ∧
    (smeGetRow su 8).getLane 32 0 = 0x00000200 ∧
    (smeGetRow us 0).getLane 32 0 = 0xFFFFFFFD ∧
    (smeGetRow us 0).getLane 32 1 = 0xFFFFFFFD ∧
    (smeGetRow us 0).getLane 32 2 = 0x0000007F ∧
    (smeGetRow us 0).getLane 32 3 = 0x000000FE ∧
    (smeGetRow us 8).getLane 32 0 = 0x00000000 := by
  native_decide

def mdZ8Bytes : ZReg :=
  mdZVec 8 [1, 0xFF, 3, 0x80, 1, 0xFF, 3, 0x80,
            1, 0xFF, 3, 0x80, 1, 0xFF, 3, 0x80]

def mdZ9Ones : ZReg := mdZVec 8 (List.replicate 16 (1 : UInt64))

def mdZ10Bytes : ZReg :=
  mdZVec 8 [1, 2, 0xFF, 0xFE, 1, 2, 0xFF, 0xFE,
            1, 2, 0xFF, 0xFE, 1, 2, 0xFF, 0xFE]

theorem sme_mixed_mlall_semantics :
    let sve := mdSve 128 (fun r =>
      match r with
      | 8 => mdZ8Bytes
      | 9 => mdZ9Ones
      | 10 => mdZ10Bytes
      | _ => ZReg.zero)
    let old := mdSetRow { sm := true, zaActive := true } 4
      (mdZVec 32 [10, 0, 0, 0])
    let us := smeZaQuadState .usmlal .zzv 32 2 128 0 4 8 10 sve old
    let su := smeZaQuadState .sumlal .zzv 32 2 128 0 4 8 10 sve old
    (smeGetRow us 4).getLane 32 0 = 0x0000000B ∧
    (smeGetRow us 5).getLane 32 0 = 0x000001FE ∧
    (smeGetRow us 6).getLane 32 0 = 0xFFFFFFFD ∧
    (smeGetRow us 7).getLane 32 0 = 0xFFFFFF00 ∧
    (smeGetRow us 12).getLane 32 0 = 0x00000001 ∧
    (smeGetRow us 13).getLane 32 0 = 0x00000002 ∧
    (smeGetRow us 14).getLane 32 0 = 0xFFFFFFFF ∧
    (smeGetRow us 15).getLane 32 0 = 0xFFFFFFFE ∧
    (smeGetRow su 4).getLane 32 0 = 0x0000000B ∧
    (smeGetRow su 5).getLane 32 0 = 0xFFFFFFFE ∧
    (smeGetRow su 6).getLane 32 0 = 0x000002FD ∧
    (smeGetRow su 7).getLane 32 0 = 0xFFFF8100 ∧
    (smeGetRow su 12).getLane 32 0 = 0x00000001 ∧
    (smeGetRow su 13).getLane 32 0 = 0x00000002 ∧
    (smeGetRow su 14).getLane 32 0 = 0x000000FF ∧
    (smeGetRow su 15).getLane 32 0 = 0x000000FE := by
  native_decide

def mdZ10Indexed : ZReg :=
  mdZVec 8 [0x40, 0x40, 0x40, 0x40, 0x40, 0x02, 0x40, 0x40,
            0x40, 0x40, 0x40, 0x40, 0x40, 0x40, 0x40, 0x40]

theorem sme_mixed_mlall_indexed_semantics :
    let sve := mdSve 128 (fun r =>
      match r with
      | 8 => mdZ8Bytes
      | 9 => mdZ9Ones
      | 10 => mdZ10Indexed
      | _ => ZReg.zero)
    let old := mdSetRow { sm := true, zaActive := true } 4
      (mdZVec 32 [10, 0, 0, 0])
    let us := smeZaQuadIdxState .usmlal 32 2 128 0 4 8 10 5 sve old
    let su := smeZaQuadIdxState .sumlal 32 2 128 0 4 8 10 5 sve old
    (smeGetRow us 4).getLane 32 0 = 0x0000000C ∧
    (smeGetRow us 5).getLane 32 0 = 0x000001FE ∧
    (smeGetRow us 6).getLane 32 0 = 0x00000006 ∧
    (smeGetRow us 7).getLane 32 0 = 0x00000100 ∧
    (smeGetRow us 12).getLane 32 0 = 0x00000002 ∧
    (smeGetRow us 15).getLane 32 0 = 0x00000002 ∧
    (smeGetRow su 4).getLane 32 0 = 0x0000000C ∧
    (smeGetRow su 5).getLane 32 0 = 0xFFFFFFFE ∧
    (smeGetRow su 6).getLane 32 0 = 0x00000006 ∧
    (smeGetRow su 7).getLane 32 0 = 0xFFFFFF00 ∧
    (smeGetRow su 12).getLane 32 0 = 0x00000002 ∧
    (smeGetRow su 15).getLane 32 0 = 0x00000002 := by
  native_decide

def mdRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_mixed_dot_mlall_exec_semantics :
    let sve := mdSve 128 (fun r =>
      match r with
      | 12 => mdZ12Lanes
      | 13 => mdZ13Ones
      | 14 => mdZ14Indexed
      | _ => ZReg.zero)
    let zero : SmeState := { sm := true, zaActive := true }
    let r := mdRun { pc := 0x2000, sve := sve, sme := zero }
      (mdDotIdxInstr .sudot 2 (x 8) 0 (x 12) (x 14) 1)
    let sveM := mdSve 128 (fun r =>
      match r with
      | 8 => mdZ8Bytes
      | 9 => mdZ9Ones
      | 10 => mdZ10Indexed
      | _ => ZReg.zero)
    let old := mdSetRow zero 4 (mdZVec 32 [10, 0, 0, 0])
    let r2 := mdRun { pc := 0x3000, sve := sveM, sme := old }
      (mdQuadIdxInstr .usmlal 32 2 (x 8) 4 (x 8) (x 10) 5)
    r.pc = 0x2004 ∧
    (smeGetRow r.sme 0).getLane 32 0 = 0x000005FD ∧
    (smeGetRow r.sme 8).getLane 32 0 = 0x00000200 ∧
    r2.pc = 0x3004 ∧
    (smeGetRow r2.sme 4).getLane 32 0 = 0x0000000C ∧
    (smeGetRow r2.sme 5).getLane 32 0 = 0x000001FE := by
  native_decide

def mdSystemState (sm za : Bool) (cpacr : UInt64) : MachineState :=
  { cpu := { sme := { sm := sm, zaActive := za } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100,
             smcrEl1 := 1, smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem sme_mixed_dot_mlall_system_access :
    let opD := .smeZtOp (.zaDot .sudot .zzv 32 2 (x 8) 0 (x 0) (x 4))
    let opDI := .smeZtOp (.zaDotIdx .usdot 2 (x 8) 0 (x 0) (x 4) 0)
    let opQ := .smeZtOp (.zaQuad .sumlal .zzv 32 2 (x 8) 0 (x 0) (x 4))
    let opQI := .smeZtOp (.zaQuadIdx .usmlal 32 2 (x 8) 0 (x 0) (x 4) 0)
    accessTrapOfMisc? (mdSystemState false true 0x03330000) opD =
      some { kind := .sme .notStreaming, target := .el1 } ∧
    accessTrapOfMisc? (mdSystemState true false 0x03330000) opD =
      some { kind := .sme .inactiveZA, target := .el1 } ∧
    accessTrapOfMisc? (mdSystemState true true 0x03330000) opD = none ∧
    accessTrapOfMisc? (mdSystemState false true 0x03330000) opDI =
      some { kind := .sme .notStreaming, target := .el1 } ∧
    accessTrapOfMisc? (mdSystemState true false 0x03330000) opDI =
      some { kind := .sme .inactiveZA, target := .el1 } ∧
    accessTrapOfMisc? (mdSystemState true true 0x03330000) opDI = none ∧
    accessTrapOfMisc? (mdSystemState false true 0x03330000) opQ =
      some { kind := .sme .notStreaming, target := .el1 } ∧
    accessTrapOfMisc? (mdSystemState true false 0x03330000) opQ =
      some { kind := .sme .inactiveZA, target := .el1 } ∧
    accessTrapOfMisc? (mdSystemState true true 0x03330000) opQ = none ∧
    accessTrapOfMisc? (mdSystemState false true 0x03330000) opQI =
      some { kind := .sme .notStreaming, target := .el1 } ∧
    accessTrapOfMisc? (mdSystemState true false 0x03330000) opQI =
      some { kind := .sme .inactiveZA, target := .el1 } ∧
    accessTrapOfMisc? (mdSystemState true true 0x03330000) opQI = none := by
  native_decide
