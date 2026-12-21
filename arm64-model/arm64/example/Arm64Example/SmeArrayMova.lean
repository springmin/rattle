-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 MOVA array-to-vector / vector-to-array (two and four registers). -/

theorem sme_array_mova_encodes :
    encode (.vFp (.misc (.smeZtOp (.movaArray true 2 (x 8) 0 (x 2))))) =
      0xC0040840 ∧
    encode (.vFp (.misc (.smeZtOp (.movaArray true 4 (x 10) 3 (x 8))))) =
      0xC0044D03 ∧
    encode (.vFp (.misc (.smeZtOp (.movaArray false 2 (x 8) 0 (x 4))))) =
      0xC0060804 ∧
    encode (.vFp (.misc (.smeZtOp (.movaArray false 4 (x 8) 1 (x 12))))) =
      0xC0060C2C := by
  decide +kernel

theorem sme_array_mova_roundtrip :
    decode? (encode (.vFp (.misc (.smeZtOp
      (.movaArray true 2 (x 11) 5 (x 16)))))) =
        some (.vFp (.misc (.smeZtOp
          (.movaArray true 2 (x 11) 5 (x 16))))) ∧
    decode? (encode (.vFp (.misc (.smeZtOp
      (.movaArray true 4 (x 11) 5 (x 16)))))) =
        some (.vFp (.misc (.smeZtOp
          (.movaArray true 4 (x 11) 5 (x 16))))) ∧
    decode? (encode (.vFp (.misc (.smeZtOp
      (.movaArray false 4 (x 9) 7 (x 20)))))) =
        some (.vFp (.misc (.smeZtOp
          (.movaArray false 4 (x 9) 7 (x 20))))) ∧
    decode? (encode (.vFp (.misc (.smeZtOp
      (.movaArray false 2 (x 10) 6 (x 30)))))) =
        some (.vFp (.misc (.smeZtOp
          (.movaArray false 2 (x 10) 6 (x 30))))) := by
  decide +kernel

theorem sme_array_mova_decode_raw :
    decode? 0xC0040840 =
      some (.vFp (.misc (.smeZtOp
        (.movaArray true 2 (x 8) 0 (x 2))))) ∧
    decode? 0xC0060C2C =
      some (.vFp (.misc (.smeZtOp
        (.movaArray false 4 (x 8) 1 (x 12))))) := by
  decide +kernel

def arrZ : Nat → Nat → ZReg
  | _, 0 => ZReg.zero
  | base, n + 1 =>
      let z := arrZ base n
      z.setLane 8 n (UInt64.ofNat (base + n))

def arrSve128 : SveState :=
  { vl := 128
    z := fun j =>
      if j = (x 2) then arrZ 0x10 16
      else if j = (x 3) then arrZ 0x20 16
      else if j = (x 8) then arrZ 0x30 16
      else if j = (x 9) then arrZ 0x40 16
      else if j = (x 10) then arrZ 0x50 16
      else if j = (x 11) then arrZ 0x60 16
      else ZReg.zero }

theorem sme_array_mova_2reg_semantics :
    let sme0 : SmeState := {}
    let sme1 := smeArrayMovaWrite 128 2 0 0 2 arrSve128 sme0
    let sve2 := smeArrayMovaRead 128 2 0 0 4 arrSve128 sme1
    (smeGetRow sme1 0).getLane 8 0 = 0x10 ∧
    (smeGetRow sme1 0).getLane 8 15 = 0x1F ∧
    (smeGetRow sme1 8).getLane 8 0 = 0x20 ∧
    (smeGetRow sme1 8).getLane 8 15 = 0x2F ∧
    (sve2.getZ (x 4)).getLane 8 0 = 0x10 ∧
    (sve2.getZ (x 4)).getLane 8 15 = 0x1F ∧
    (sve2.getZ (x 5)).getLane 8 0 = 0x20 ∧
    (sve2.getZ (x 5)).getLane 8 15 = 0x2F ∧
    (sve2.getZ (x 2)).getLane 8 0 = 0x10 := by
  native_decide

theorem sme_array_mova_4reg_offset_semantics :
    let sme0 : SmeState := {}
    let sme1 := smeArrayMovaWrite 128 4 2 3 8 arrSve128 sme0
    let sve2 := smeArrayMovaRead 128 4 0 1 12 arrSve128 sme1
    -- vstride = 4, vec0 = (2 + 3) mod 4 = 1: rows 1,5,9,13 = z8..z11
    (smeGetRow sme1 1).getLane 8 0 = 0x30 ∧
    (smeGetRow sme1 5).getLane 8 0 = 0x40 ∧
    (smeGetRow sme1 9).getLane 8 0 = 0x50 ∧
    (smeGetRow sme1 13).getLane 8 0 = 0x60 ∧
    (smeGetRow sme1 0).getLane 8 0 = 0 ∧
    (sve2.getZ (x 12)).getLane 8 0 = 0x30 ∧
    (sve2.getZ (x 13)).getLane 8 15 = 0x4F ∧
    (sve2.getZ (x 14)).getLane 8 7 = 0x57 ∧
    (sve2.getZ (x 15)).getLane 8 15 = 0x6F := by
  native_decide

theorem sme_array_mova_vl256_semantics :
    let sve := { arrSve128 with vl := 256 }
    let sme0 : SmeState := {}
    -- vstride = 16, vec0 = (1 + 3) mod 16 = 4: rows 4 and 20
    let sme1 := smeArrayMovaWrite 256 2 1 3 2 sve sme0
    let sve2 := smeArrayMovaRead 256 2 0 4 4 sve sme1
    (smeGetRow sme1 4).getLane 8 0 = 0x10 ∧
    (smeGetRow sme1 20).getLane 8 0 = 0x20 ∧
    (smeGetRow sme1 0).getLane 8 0 = 0 ∧
    (smeGetRow sme1 16).getLane 8 0 = 0 ∧
    (sve2.getZ (x 4)).getLane 8 15 = 0x1F ∧
    (sve2.getZ (x 5)).getLane 8 15 = 0x2F := by
  native_decide

def arrayMovaExecState : State :=
  { pc := 0x2000
    regs := (RegFile.zero.set (x 8) 0).set (x 10) 2
    sve := arrSve128
    sme := { sm := true, zaActive := true } }

theorem sme_array_mova_exec :
    let s1 := match exec arrayMovaExecState
        (.vFp (.misc (.smeZtOp (.movaArray true 4 (x 10) 3 (x 8))))) with
      | .running s => s
      | _ => {}
    let s2 := match exec s1
        (.vFp (.misc (.smeZtOp (.movaArray false 4 (x 8) 1 (x 12))))) with
      | .running s => s
      | _ => {}
    s1.pc = 0x2004 ∧ s2.pc = 0x2008 ∧
    (smeGetRow s1.sme 1).getLane 8 0 = 0x30 ∧
    (smeGetRow s1.sme 13).getLane 8 0 = 0x60 ∧
    (s2.sve.getZ (x 12)).getLane 8 0 = 0x30 ∧
    (s2.sve.getZ (x 13)).getLane 8 0 = 0x40 ∧
    (s2.sve.getZ (x 14)).getLane 8 0 = 0x50 ∧
    (s2.sve.getZ (x 15)).getLane 8 0 = 0x60 := by
  native_decide

def arrayMovaSysState (za : Bool) : MachineState :=
  { cpu := { pc := 0x2000,
             mem := Memory.zero.write32 0x2000
               (encode (.vFp (.misc (.smeZtOp (.movaArray true 2 (x 8) 0 (x 2)))))),
             sme := { sm := true, zaActive := za },
             sve := arrSve128 }
    sys := { currentEl := .el1, pstate := { el := .el1 },
             cpacrEl1 := 0x03330000, cptrEl3 := 0x1100,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def arrayMovaRun (za : Bool) : MachineState :=
  match stepSystemWithSysRegs (arrayMovaSysState za) with
  | .running m => m
  | _ => {}

theorem sme_array_mova_system_access_and_exec :
    let deny := arrayMovaRun false
    let allow := arrayMovaRun true
    deny.sys.currentEl = .el1 ∧ deny.cpu.pc = 0x400000 ∧
    deny.sys.elrEl1 = 0x2000 ∧ deny.sys.esrEl1 = 0x76000003 ∧
    allow.sys.currentEl = .el1 ∧ allow.cpu.pc = 0x2004 ∧
    (smeGetRow allow.cpu.sme 0).getLane 8 0 = 0x10 ∧
    (smeGetRow allow.cpu.sme 8).getLane 8 0 = 0x20 := by
  native_decide
