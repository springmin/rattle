-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 multi-vector MOVA and SME2p1 ZERO vector-group instructions. -/

theorem sme_mova_multi_encodes :
    encode (.vFp (.misc (.smeZtOp (.movaMulti true 2 32 false 0 (x 12) 0 (x 2))))) =
      0xC0840040 ∧
    encode (.vFp (.misc (.smeZtOp (.movaMulti true 2 32 false 0 (x 12) 2 (x 2))))) =
      0xC0840041 ∧
    encode (.vFp (.misc (.smeZtOp (.movaMulti true 4 32 false 1 (x 12) 0 (x 8))))) =
      0xC0840501 ∧
    encode (.vFp (.misc (.smeZtOp (.movaMulti true 2 8 false 0 (x 12) 4 (x 2))))) =
      0xC0040042 ∧
    encode (.vFp (.misc (.smeZtOp (.movaMulti true 4 64 false 0 (x 12) 0 (x 12))))) =
      0xC0C40580 ∧
    encode (.vFp (.misc (.smeZtOp (.movaMulti false 2 32 false 0 (x 12) 2 (x 8))))) =
      0xC0860028 ∧
    encode (.vFp (.misc (.smeZtOp (.movaMulti false 4 32 false 1 (x 12) 0 (x 8))))) =
      0xC0860428 := by
  decide +kernel

theorem sme_mova_multi_roundtrip :
    decode? (encode (.vFp (.misc (.smeZtOp
      (.movaMulti true 2 16 true 1 (x 13) 2 (x 4)))))) =
        some (.vFp (.misc (.smeZtOp
          (.movaMulti true 2 16 true 1 (x 13) 2 (x 4))))) ∧
    decode? (encode (.vFp (.misc (.smeZtOp
      (.movaMulti false 4 8 false 0 (x 15) 12 (x 16)))))) =
        some (.vFp (.misc (.smeZtOp
          (.movaMulti false 4 8 false 0 (x 15) 12 (x 16))))) ∧
    decode? (encode (.vFp (.misc (.smeZtOp
      (.movaMulti true 4 64 true 7 (x 14) 0 (x 28)))))) =
        some (.vFp (.misc (.smeZtOp
          (.movaMulti true 4 64 true 7 (x 14) 0 (x 28))))) ∧
    decode? (encode (.vFp (.misc (.smeZtOp
      (.movaMulti false 2 64 false 5 (x 13) 0 (x 30)))))) =
        some (.vFp (.misc (.smeZtOp
          (.movaMulti false 2 64 false 5 (x 13) 0 (x 30))))) := by
  decide +kernel

theorem sme_mova_multi_decode_raw :
    decode? 0xC0840040 =
      some (.vFp (.misc (.smeZtOp
        (.movaMulti true 2 32 false 0 (x 12) 0 (x 2))))) ∧
    decode? 0xC0860428 =
      some (.vFp (.misc (.smeZtOp
        (.movaMulti false 4 32 false 1 (x 12) 0 (x 8))))) ∧
    decode? 0xC0840041 =
      some (.vFp (.misc (.smeZtOp
        (.movaMulti true 2 32 false 0 (x 12) 2 (x 2))))) := by
  decide +kernel

theorem sme_zero_za_group_encodes :
    encode (.vFp (.misc (.smeZtOp (.zeroZa 1 2 (x 8) 0)))) = 0xC00C0000 ∧
    encode (.vFp (.misc (.smeZtOp (.zeroZa 1 4 (x 8) 0)))) = 0xC00E0000 ∧
    encode (.vFp (.misc (.smeZtOp (.zeroZa 2 1 (x 8) 0)))) = 0xC00C8000 ∧
    encode (.vFp (.misc (.smeZtOp (.zeroZa 2 4 (x 8) 2)))) = 0xC00D8001 ∧
    encode (.vFp (.misc (.smeZtOp (.zeroZa 4 1 (x 8) 4)))) = 0xC00E8001 ∧
    encode (.vFp (.misc (.smeZtOp (.zeroZa 4 2 (x 8) 4)))) = 0xC00F0001 ∧
    encode (.vFp (.misc (.smeZtOp (.zeroZa 4 4 (x 8) 4)))) = 0xC00F8001 := by
  decide +kernel

theorem sme_zero_za_group_roundtrip :
    decode? (encode (.vFp (.misc (.smeZtOp (.zeroZa 1 2 (x 8) 3))))) =
      some (.vFp (.misc (.smeZtOp (.zeroZa 1 2 (x 8) 3)))) ∧
    decode? (encode (.vFp (.misc (.smeZtOp (.zeroZa 1 4 (x 11) 7))))) =
      some (.vFp (.misc (.smeZtOp (.zeroZa 1 4 (x 11) 7)))) ∧
    decode? (encode (.vFp (.misc (.smeZtOp (.zeroZa 2 1 (x 9) 6))))) =
      some (.vFp (.misc (.smeZtOp (.zeroZa 2 1 (x 9) 6)))) ∧
    decode? (encode (.vFp (.misc (.smeZtOp (.zeroZa 2 2 (x 10) 4))))) =
      some (.vFp (.misc (.smeZtOp (.zeroZa 2 2 (x 10) 4)))) ∧
    decode? (encode (.vFp (.misc (.smeZtOp (.zeroZa 2 4 (x 11) 6))))) =
      some (.vFp (.misc (.smeZtOp (.zeroZa 2 4 (x 11) 6)))) ∧
    decode? (encode (.vFp (.misc (.smeZtOp (.zeroZa 4 1 (x 8) 12))))) =
      some (.vFp (.misc (.smeZtOp (.zeroZa 4 1 (x 8) 12)))) ∧
    decode? (encode (.vFp (.misc (.smeZtOp (.zeroZa 4 2 (x 9) 4))))) =
      some (.vFp (.misc (.smeZtOp (.zeroZa 4 2 (x 9) 4)))) ∧
    decode? (encode (.vFp (.misc (.smeZtOp (.zeroZa 4 4 (x 11) 4))))) =
      some (.vFp (.misc (.smeZtOp (.zeroZa 4 4 (x 11) 4)))) := by
  decide +kernel

def smeS32Z (base : UInt64) : ZReg :=
  ZReg.zero.setLane 32 0 base
    |>.setLane 32 1 (base + 1)
    |>.setLane 32 2 (base + 2)
    |>.setLane 32 3 (base + 3)

def smeS32Vec : SveState :=
  { vl := 128
    z := fun j =>
      if j = (x 2) then smeS32Z 0x10
      else if j = (x 3) then smeS32Z 0x20
      else if j = (x 8) then smeS32Z 0x80
      else if j = (x 9) then smeS32Z 0x90
      else if j = (x 10) then smeS32Z 0xA0
      else if j = (x 11) then smeS32Z 0xB0
      else ZReg.zero }

theorem sme_mova_multi_2reg_rounding_and_roundtrip :
    let sme0 : SmeState := {}
    let sme1 := smeMovaMultiWrite false 32 128 2 0 3 2 2 smeS32Vec sme0
    let sve2 := smeMovaMultiRead false 32 128 2 0 3 2 4 smeS32Vec sme1
    -- wv=3 rounds down to 2; +offset 2 modulo 4 => slice 0: writes z2,z3.
    (sve2.getZ (x 4)).getLane 32 0 = 0x10 ∧
    (sve2.getZ (x 4)).getLane 32 3 = 0x13 ∧
    (sve2.getZ (x 5)).getLane 32 0 = 0x20 ∧
    (sve2.getZ (x 5)).getLane 32 3 = 0x23 ∧
    (smeMovaMultiWrite false 32 128 2 0 3 0 2 smeS32Vec sme0).getSliceElem
      false 32 128 0 2 1 = 0x11 := by
  native_decide

theorem sme_mova_multi_4reg_and_offset :
    let sme0 : SmeState := {}
    let sme1 := smeMovaMultiWrite false 32 128 4 1 2 0 8 smeS32Vec sme0
    let sve2 := smeMovaMultiRead false 32 128 4 1 2 0 12 smeS32Vec sme1
    (sve2.getZ (x 12)).getLane 32 1 = 0x81 ∧
    (sve2.getZ (x 13)).getLane 32 2 = 0x92 ∧
    (sve2.getZ (x 14)).getLane 32 3 = 0xA3 ∧
    (sve2.getZ (x 15)).getLane 32 0 = 0xB0 ∧
    -- Tile 1 is independent from tile 0.
    sme1.getSliceElem false 32 128 0 0 0 = 0 := by
  native_decide

def smeS8Z (base : UInt64) : ZReg :=
  let rec go : Nat → ZReg → ZReg
    | 0, acc => acc
    | n + 1, acc => go n (acc.setLane 8 n (base + UInt64.ofNat n))
  go 16 ZReg.zero

def smeS8Vec : SveState :=
  { vl := 128
    z := fun j =>
      if j = (x 0) then smeS8Z 0x10
      else if j = (x 1) then smeS8Z 0x20
      else if j = (x 2) then smeS8Z 0x30
      else if j = (x 3) then smeS8Z 0x40
      else ZReg.zero }

theorem sme_mova_multi_4reg_vertical_b :
    let sme0 : SmeState := {}
    let sme1 := smeMovaMultiWrite true 8 128 4 0 3 4 0 smeS8Vec sme0
    let sve2 := smeMovaMultiRead true 8 128 4 0 3 4 4 smeS8Vec sme1
    (sve2.getZ (x 4)).getLane 8 0 = 0x10 ∧
    (sve2.getZ (x 4)).getLane 8 15 = 0x1F ∧
    (sve2.getZ (x 5)).getLane 8 7 = 0x27 ∧
    (sve2.getZ (x 6)).getLane 8 15 = 0x3F ∧
    (sve2.getZ (x 7)).getLane 8 3 = 0x43 ∧
    -- Horizontal slice 0 must be untouched by vertical writes.
    sme1.getSliceElem false 8 128 0 0 0 = 0 := by
  native_decide

def smeS64Z (base : UInt64) : ZReg :=
  ZReg.zero.setLane 64 0 base |>.setLane 64 1 (base + 1)

def smeS64Vec : SveState :=
  { vl := 256
    z := fun j =>
      if j = (x 0) then smeS64Z 0x100
      else if j = (x 1) then smeS64Z 0x200
      else if j = (x 2) then smeS64Z 0x300
      else if j = (x 3) then smeS64Z 0x400
      else ZReg.zero }

theorem sme_mova_multi_4reg_d_vl256 :
    let sme0 : SmeState := {}
    let sme1 := smeMovaMultiWrite false 64 256 4 0 2 0 0 smeS64Vec sme0
    let sve2 := smeMovaMultiRead false 64 256 4 0 1 0 4 smeS64Vec sme1
    (sve2.getZ (x 4)).getLane 64 0 = 0x100 ∧
    (sve2.getZ (x 4)).getLane 64 1 = 0x101 ∧
    (sve2.getZ (x 5)).getLane 64 0 = 0x200 ∧
    (sve2.getZ (x 6)).getLane 64 1 = 0x301 ∧
    (sve2.getZ (x 7)).getLane 64 0 = 0x400 := by
  native_decide

theorem sme_mova_multi_4reg_d_vl128_undefined :
    let sme0 : SmeState := {}
    let sme1 := smeMovaMultiWrite false 64 128 4 0 0 0 0 smeS64Vec sme0
    let sve2 := smeMovaMultiRead false 64 128 4 0 0 0 4 smeS64Vec sme1
    sme1.getSliceElem false 64 128 0 0 0 = 0 ∧
    (sve2.getZ (x 4)).getLane 64 0 = 0 := by
  native_decide

def smeFillRowsState : SmeState :=
  { za := fun j =>
      if j.val < 16 then
        ZReg.zero.setLane 8 0 (0x40 + UInt64.ofNat j.val)
      else ZReg.zero }

def smeFillRowsState32 : SmeState :=
  { za := fun j =>
      if j.val < 32 then
        ZReg.zero.setLane 8 0 (0x40 + UInt64.ofNat j.val)
      else ZReg.zero }

theorem sme_zero_group_single :
    let s1 := smeZeroZaGroups 128 1 2 0 0 smeFillRowsState
    let s2 := smeZeroZaGroups 128 1 2 1 0 smeFillRowsState
    (smeGetRow s1 0).getLane 8 0 = 0 ∧
    (smeGetRow s1 8).getLane 8 0 = 0 ∧
    (smeGetRow s1 1).getLane 8 0 = 0x41 ∧
    (smeGetRow s1 9).getLane 8 0 = 0x49 ∧
    (smeGetRow s2 1).getLane 8 0 = 0 ∧
    (smeGetRow s2 9).getLane 8 0 = 0 ∧
    (smeGetRow s2 0).getLane 8 0 = 0x40 ∧
    (smeGetRow s2 8).getLane 8 0 = 0x48 := by
  native_decide

theorem sme_zero_group_double :
    let s1 := smeZeroZaGroups 128 2 1 1 2 smeFillRowsState
    let s2 := smeZeroZaGroups 128 2 4 1 2 smeFillRowsState
    (smeGetRow s1 2).getLane 8 0 = 0 ∧
    (smeGetRow s1 3).getLane 8 0 = 0 ∧
    (smeGetRow s1 1).getLane 8 0 = 0x41 ∧
    (smeGetRow s1 4).getLane 8 0 = 0x44 ∧
    (smeGetRow s2 2).getLane 8 0 = 0 ∧
    (smeGetRow s2 3).getLane 8 0 = 0 ∧
    (smeGetRow s2 6).getLane 8 0 = 0 ∧
    (smeGetRow s2 7).getLane 8 0 = 0 ∧
    (smeGetRow s2 10).getLane 8 0 = 0 ∧
    (smeGetRow s2 11).getLane 8 0 = 0 ∧
    (smeGetRow s2 14).getLane 8 0 = 0 ∧
    (smeGetRow s2 15).getLane 8 0 = 0 ∧
    (smeGetRow s2 0).getLane 8 0 = 0x40 ∧
    (smeGetRow s2 1).getLane 8 0 = 0x41 ∧
    (smeGetRow s2 4).getLane 8 0 = 0x44 ∧
    (smeGetRow s2 5).getLane 8 0 = 0x45 ∧
    (smeGetRow s2 8).getLane 8 0 = 0x48 ∧
    (smeGetRow s2 12).getLane 8 0 = 0x4C := by
  native_decide

theorem sme_zero_group_quad :
    let s1 := smeZeroZaGroups 128 4 2 1 4 smeFillRowsState
    let s2 := smeZeroZaGroups 128 4 1 3 4 smeFillRowsState
    (smeGetRow s1 4).getLane 8 0 = 0 ∧
    (smeGetRow s1 5).getLane 8 0 = 0 ∧
    (smeGetRow s1 6).getLane 8 0 = 0 ∧
    (smeGetRow s1 7).getLane 8 0 = 0 ∧
    (smeGetRow s1 12).getLane 8 0 = 0 ∧
    (smeGetRow s1 13).getLane 8 0 = 0 ∧
    (smeGetRow s1 14).getLane 8 0 = 0 ∧
    (smeGetRow s1 15).getLane 8 0 = 0 ∧
    (smeGetRow s1 3).getLane 8 0 = 0x43 ∧
    (smeGetRow s1 8).getLane 8 0 = 0x48 ∧
    (smeGetRow s1 11).getLane 8 0 = 0x4B ∧
    (smeGetRow s2 4).getLane 8 0 = 0 ∧
    (smeGetRow s2 7).getLane 8 0 = 0 ∧
    (smeGetRow s2 3).getLane 8 0 = 0x43 ∧
    (smeGetRow s2 8).getLane 8 0 = 0x48 := by
  native_decide

theorem sme_zero_group_vl256 :
    let s1 := smeZeroZaGroups 256 4 2 1 4 smeFillRowsState32
    (smeGetRow s1 4).getLane 8 0 = 0 ∧
    (smeGetRow s1 7).getLane 8 0 = 0 ∧
    (smeGetRow s1 20).getLane 8 0 = 0 ∧
    (smeGetRow s1 23).getLane 8 0 = 0 ∧
    (smeGetRow s1 3).getLane 8 0 = 0x43 ∧
    (smeGetRow s1 8).getLane 8 0 = 0x48 ∧
    (smeGetRow s1 19).getLane 8 0 = 0x53 ∧
    (smeGetRow s1 24).getLane 8 0 = 0x58 := by
  native_decide

def smeMultiExecState : State :=
  { pc := 0x2000
    regs := RegFile.zero.set (x 12) 3
    sve := smeS32Vec
    sme := { sm := true, zaActive := true } }

theorem sme_mova_multi_exec :
    let s1 := match exec smeMultiExecState
        (.vFp (.misc (.smeZtOp
          (.movaMulti true 2 32 false 0 (x 12) 2 (x 2))))) with
      | .running s => s
      | _ => {}
    let s2 := match exec s1
        (.vFp (.misc (.smeZtOp
          (.movaMulti false 2 32 false 0 (x 12) 2 (x 4))))) with
      | .running s => s
      | _ => {}
    s1.pc = 0x2004 ∧
    s1.getReg (x 12) = 3 ∧
    (s2.sve.getZ (x 4)).getLane 32 0 = 0x10 ∧
    (s2.sve.getZ (x 4)).getLane 32 3 = 0x13 ∧
    (s2.sve.getZ (x 5)).getLane 32 0 = 0x20 ∧
    (s2.pc = 0x2008) := by
  native_decide

theorem sme_zero_group_exec :
    let s1 := match exec
        { pc := 0x3000, sve := { vl := 128 }, sme := smeFillRowsState }
        (.vFp (.misc (.smeZtOp (.zeroZa 4 2 (x 8) 4)))) with
      | .running s => s
      | _ => {}
    s1.pc = 0x3004 ∧
    (smeGetRow s1.sme 4).getLane 8 0 = 0 ∧
    (smeGetRow s1.sme 15).getLane 8 0 = 0 ∧
    (smeGetRow s1.sme 3).getLane 8 0 = 0x43 ∧
    (smeGetRow s1.sme 8).getLane 8 0 = 0x48 := by
  native_decide
