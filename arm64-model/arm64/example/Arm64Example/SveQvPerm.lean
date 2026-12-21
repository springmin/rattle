-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE2.1/SME2.1 quadword-segment permutes and table lookup:
    DUPQ, EXTQ, ZIPQ1/ZIPQ2, UZPQ1/UZPQ2 and TBLQ/TBXQ. -/

def qvpDupq (bits index : UInt32) (zd zn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.sveDupq bits index zd zn)))

def qvpExtq (imm4 : UInt32) (zdn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.sveExtq imm4 zdn zm)))

def qvpPerm (kind : SveQvPermKind) (bits : UInt32)
    (zd zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.sveQvPerm kind bits zd zn zm)))

def qvpEncodingSamples : List (Instr × UInt32) :=
  [ (qvpDupq 8 15 (x 4) (x 2), 0x053F2444)
  , (qvpDupq 16 3 (x 6) (x 5), 0x052E24A6)
  , (qvpDupq 32 2 (x 8) (x 7), 0x053424E8)
  , (qvpDupq 64 1 (x 10) (x 9), 0x0538252A)
  , (qvpDupq 8 0 (x 0) (x 0), 0x05212400)
  , (qvpExtq 3 (x 4) (x 5), 0x056324A4)
  , (qvpExtq 15 (x 31) (x 30), 0x056F27DF)
  , (qvpPerm .zipq1 32 (x 4) (x 2) (x 7), 0x4487E044)
  , (qvpPerm .zipq2 32 (x 4) (x 2) (x 7), 0x4487E444)
  , (qvpPerm .uzpq1 32 (x 4) (x 2) (x 7), 0x4487E844)
  , (qvpPerm .uzpq2 32 (x 4) (x 2) (x 7), 0x4487EC44)
  , (qvpPerm .tblq 32 (x 4) (x 2) (x 7), 0x4487F844)
  , (qvpPerm .tbxq 32 (x 4) (x 2) (x 7), 0x05A73444)
  , (qvpPerm .zipq1 8 (x 5) (x 1) (x 3), 0x4403E025)
  , (qvpPerm .zipq2 64 (x 29) (x 31) (x 30), 0x44DEE7FD)
  , (qvpPerm .uzpq1 8 (x 5) (x 1) (x 3), 0x4403E825)
  , (qvpPerm .uzpq2 64 (x 29) (x 31) (x 30), 0x44DEEFFD)
  , (qvpPerm .tblq 8 (x 5) (x 1) (x 3), 0x4403F825)
  , (qvpPerm .tbxq 64 (x 29) (x 31) (x 30), 0x05FE37FD)
  ]

theorem sve_qv_perm_encodings :
    qvpEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? 0x05202400 = none ∧
    encode (qvpDupq 8 16 (x 0) (x 0)) = 0 ∧
    encode (qvpDupq 16 8 (x 0) (x 0)) = 0 ∧
    encode (qvpDupq 32 4 (x 0) (x 0)) = 0 ∧
    encode (qvpDupq 64 2 (x 0) (x 0)) = 0 ∧
    encode (qvpDupq 24 0 (x 0) (x 0)) = 0 ∧
    encode (qvpExtq 16 (x 0) (x 0)) = 0 ∧
    encode (qvpPerm .zipq1 24 (x 0) (x 0) (x 0)) = 0 := by
  decide +kernel

def qvpZ (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def qvpSve (vl : Nat) (zs : List (Nat × ZReg)) : SveState :=
  { vl := vl
    z := fun i =>
      match zs.find? (fun p => p.1 == i.val) with
      | some p => p.2
      | none => ZReg.zero }

def qvpRun (vl : Nat) (zs : List (Nat × ZReg)) (i : Instr) : State :=
  let s : State := { pc := 0x2000, sve := qvpSve vl zs }
  match exec s i with
  | .running s' => s'
  | _ => {}

def qvpLanes (bits : Nat) (z : ZReg) (n : Nat) : List UInt64 :=
  List.ofFn (fun i : Fin n => z.getLane bits i.val)

theorem sve_dupq_exec :
    let z16 := qvpZ 16 ((List.range 16).map (fun i => UInt64.ofNat (i + 1)))
    let r16 := qvpRun 256 [(2, z16)] (qvpDupq 16 3 (x 4) (x 2))
    let z8 := qvpZ 8 ((List.range 32).map (fun i => UInt64.ofNat (i + 1)))
    let r8 := qvpRun 256 [(2, z8)] (qvpDupq 8 15 (x 4) (x 2))
    let z64 := qvpZ 64 [0xAAAAAAAAAAAAAAAA, 0xBBBBBBBBBBBBBBBB,
                         0xCCCCCCCCCCCCCCCC, 0xDDDDDDDDDDDDDDDD]
    let r64 := qvpRun 256 [(2, z64)] (qvpDupq 64 1 (x 4) (x 2))
    r16.pc = 0x2004 ∧ r16.sve.vl = 256 ∧
    (r16.sve.getZ (x 4)).getLane 16 0 = 4 ∧
    (r16.sve.getZ (x 4)).getLane 16 7 = 4 ∧
    (r16.sve.getZ (x 4)).getLane 16 8 = 12 ∧
    (r16.sve.getZ (x 4)).getLane 16 15 = 12 ∧
    (r8.sve.getZ (x 4)).getLane 8 0 = 16 ∧
    (r8.sve.getZ (x 4)).getLane 8 15 = 16 ∧
    (r8.sve.getZ (x 4)).getLane 8 16 = 32 ∧
    (r8.sve.getZ (x 4)).getLane 8 31 = 32 ∧
    (r64.sve.getZ (x 4)).getLane 64 0 = 0xBBBBBBBBBBBBBBBB ∧
    (r64.sve.getZ (x 4)).getLane 64 1 = 0xBBBBBBBBBBBBBBBB ∧
    (r64.sve.getZ (x 4)).getLane 64 2 = 0xDDDDDDDDDDDDDDDD ∧
    (r64.sve.getZ (x 4)).getLane 64 3 = 0xDDDDDDDDDDDDDDDD := by
  native_decide

theorem sve_extq_exec :
    let dn := qvpZ 8 ((List.range 32).map (fun i => UInt64.ofNat (0x10 + i)))
    let zm := qvpZ 8 ((List.range 32).map (fun i => UInt64.ofNat (0x80 + i)))
    let r3 := qvpRun 256 [(4, dn), (5, zm)] (qvpExtq 3 (x 4) (x 5))
    let r0 := qvpRun 256 [(4, dn), (5, zm)] (qvpExtq 0 (x 4) (x 5))
    let r15 := qvpRun 256 [(4, dn), (5, zm)] (qvpExtq 15 (x 4) (x 5))
    r3.pc = 0x2004 ∧
    (r3.sve.getZ (x 4)).getLane 8 0 = 0x13 ∧
    (r3.sve.getZ (x 4)).getLane 8 12 = 0x1F ∧
    (r3.sve.getZ (x 4)).getLane 8 13 = 0x80 ∧
    (r3.sve.getZ (x 4)).getLane 8 15 = 0x82 ∧
    (r3.sve.getZ (x 4)).getLane 8 16 = 0x23 ∧
    (r3.sve.getZ (x 4)).getLane 8 28 = 0x2F ∧
    (r3.sve.getZ (x 4)).getLane 8 29 = 0x90 ∧
    (r3.sve.getZ (x 4)).getLane 8 31 = 0x92 ∧
    (r0.sve.getZ (x 4)).getLane 8 0 = 0x10 ∧
    (r0.sve.getZ (x 4)).getLane 8 15 = 0x1F ∧
    (r0.sve.getZ (x 4)).getLane 8 16 = 0x20 ∧
    (r0.sve.getZ (x 4)).getLane 8 31 = 0x2F ∧
    (r15.sve.getZ (x 4)).getLane 8 0 = 0x1F ∧
    (r15.sve.getZ (x 4)).getLane 8 1 = 0x80 ∧
    (r15.sve.getZ (x 4)).getLane 8 15 = 0x8E ∧
    (r15.sve.getZ (x 4)).getLane 8 16 = 0x2F ∧
    (r15.sve.getZ (x 4)).getLane 8 17 = 0x90 := by
  native_decide

theorem sve_zipq_uzpq_exec :
    let zn := qvpZ 32 [1, 2, 3, 4, 5, 6, 7, 8]
    let zm := qvpZ 32 [11, 12, 13, 14, 15, 16, 17, 18]
    let rZip1 := qvpRun 256 [(2, zn), (3, zm)]
      (qvpPerm .zipq1 32 (x 4) (x 2) (x 3))
    let rZip2 := qvpRun 256 [(2, zn), (3, zm)]
      (qvpPerm .zipq2 32 (x 4) (x 2) (x 3))
    let rUzp1 := qvpRun 256 [(2, zn), (3, zm)]
      (qvpPerm .uzpq1 32 (x 4) (x 2) (x 3))
    let rUzp2 := qvpRun 256 [(2, zn), (3, zm)]
      (qvpPerm .uzpq2 32 (x 4) (x 2) (x 3))
    qvpLanes 32 (rZip1.sve.getZ (x 4)) 8 = [1, 11, 2, 12, 5, 15, 6, 16] ∧
    qvpLanes 32 (rZip2.sve.getZ (x 4)) 8 = [3, 13, 4, 14, 7, 17, 8, 18] ∧
    qvpLanes 32 (rUzp1.sve.getZ (x 4)) 8 = [1, 3, 11, 13, 5, 7, 15, 17] ∧
    qvpLanes 32 (rUzp2.sve.getZ (x 4)) 8 = [2, 4, 12, 14, 6, 8, 16, 18] := by
  native_decide

theorem sve_tblq_tbxq_exec :
    let table := qvpZ 8 ((List.range 32).map (fun i => UInt64.ofNat (0x40 + i)))
    let indices := qvpZ 8
      [0, 1, 15, 16, 255, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
       0, 5, 16, 15, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
    let old := qvpZ 8 (List.replicate 32 0xAA)
    let rTbl := qvpRun 256 [(2, table), (3, indices), (4, old)]
      (qvpPerm .tblq 8 (x 4) (x 2) (x 3))
    let rTbx := qvpRun 256 [(2, table), (3, indices), (4, old)]
      (qvpPerm .tbxq 8 (x 4) (x 2) (x 3))
    (rTbl.sve.getZ (x 4)).getLane 8 0 = 0x40 ∧
    (rTbl.sve.getZ (x 4)).getLane 8 1 = 0x41 ∧
    (rTbl.sve.getZ (x 4)).getLane 8 2 = 0x4F ∧
    (rTbl.sve.getZ (x 4)).getLane 8 3 = 0x00 ∧
    (rTbl.sve.getZ (x 4)).getLane 8 4 = 0x00 ∧
    (rTbl.sve.getZ (x 4)).getLane 8 5 = 0x42 ∧
    (rTbl.sve.getZ (x 4)).getLane 8 16 = 0x50 ∧
    (rTbl.sve.getZ (x 4)).getLane 8 17 = 0x55 ∧
    (rTbl.sve.getZ (x 4)).getLane 8 18 = 0x00 ∧
    (rTbl.sve.getZ (x 4)).getLane 8 19 = 0x5F ∧
    (rTbx.sve.getZ (x 4)).getLane 8 0 = 0x40 ∧
    (rTbx.sve.getZ (x 4)).getLane 8 2 = 0x4F ∧
    (rTbx.sve.getZ (x 4)).getLane 8 3 = 0xAA ∧
    (rTbx.sve.getZ (x 4)).getLane 8 4 = 0xAA ∧
    (rTbx.sve.getZ (x 4)).getLane 8 16 = 0x50 ∧
    (rTbx.sve.getZ (x 4)).getLane 8 18 = 0xAA ∧
    (rTbx.sve.getZ (x 4)).getLane 8 19 = 0x5F := by
  native_decide

theorem sve_tblq_tbxq_exec_f64 :
    let table := qvpZ 64 [0x1111111111111111, 0x2222222222222222]
    let indices := qvpZ 64 [1, 0xFFFFFFFFFFFFFFFF]
    let old := qvpZ 64 [0xAAAAAAAAAAAAAAAA, 0xBBBBBBBBBBBBBBBB]
    let rTbl := qvpRun 128 [(2, table), (3, indices), (4, old)]
      (qvpPerm .tblq 64 (x 4) (x 2) (x 3))
    let rTbx := qvpRun 128 [(2, table), (3, indices), (4, old)]
      (qvpPerm .tbxq 64 (x 4) (x 2) (x 3))
    (rTbl.sve.getZ (x 4)).getLane 64 0 = 0x2222222222222222 ∧
    (rTbl.sve.getZ (x 4)).getLane 64 1 = 0x0000000000000000 ∧
    (rTbx.sve.getZ (x 4)).getLane 64 0 = 0x2222222222222222 ∧
    (rTbx.sve.getZ (x 4)).getLane 64 1 = 0xBBBBBBBBBBBBBBBB := by
  native_decide

def qvpSystemState (sm : Bool) (cpacr : UInt64) : MachineState :=
  { cpu := { sme := { sm := sm } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100 } }

theorem sve_qv_perm_access_checks :
    let dupq := .smeZtOp (.sveDupq 16 0 (x 0) (x 2))
    let extq := .smeZtOp (.sveExtq 0 (x 0) (x 2))
    let perm := .smeZtOp (.sveQvPerm .tblq 32 (x 0) (x 2) (x 3))
    sveMiscNonStreaming? dupq = some false ∧
    sveMiscNonStreaming? extq = some false ∧
    sveMiscNonStreaming? perm = some false ∧
    accessTrapOfMisc? (qvpSystemState false 0x03330000) dupq = none ∧
    accessTrapOfMisc? (qvpSystemState false 0x03330000) extq = none ∧
    accessTrapOfMisc? (qvpSystemState false 0x03330000) perm = none ∧
    accessTrapOfMisc? (qvpSystemState false 0) perm =
      some { kind := .sveAccess, target := .el1 } ∧
    accessTrapOfMisc? (qvpSystemState true 0) perm =
      some { kind := .sme .accessTrap, target := .el1 } := by
  native_decide
