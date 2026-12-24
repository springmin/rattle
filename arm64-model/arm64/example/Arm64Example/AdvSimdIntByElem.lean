-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD integer indexed-element MUL/MLA/MLS (4H/8H/2S/4S). -/

def advIntByElem (kind : VIntByElemKind) (bits : UInt32) (q : Bool)
    (index : UInt32) (vd vn vm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vIntByElem kind bits q index vd vn vm)))

def intByElemEncodingSamples : List (Instr × UInt32) :=
  [ (advIntByElem .mul 16 false 0 (x 0) (x 1) (x 2), 0x0F428020)
  , (advIntByElem .mul 16 false 3 (x 0) (x 1) (x 2), 0x0F728020)
  , (advIntByElem .mul 16 false 4 (x 0) (x 1) (x 2), 0x0F428820)
  , (advIntByElem .mul 16 false 7 (x 0) (x 1) (x 2), 0x0F728820)
  , (advIntByElem .mul 16 true 0 (x 0) (x 1) (x 2), 0x4F428020)
  , (advIntByElem .mul 16 true 3 (x 0) (x 1) (x 2), 0x4F728020)
  , (advIntByElem .mul 16 true 4 (x 0) (x 1) (x 2), 0x4F428820)
  , (advIntByElem .mul 16 true 7 (x 0) (x 1) (x 2), 0x4F728820)
  , (advIntByElem .mul 32 false 0 (x 0) (x 1) (x 2), 0x0F828020)
  , (advIntByElem .mul 32 false 1 (x 0) (x 1) (x 2), 0x0FA28020)
  , (advIntByElem .mul 32 false 2 (x 0) (x 1) (x 16), 0x0F908820)
  , (advIntByElem .mul 32 false 3 (x 0) (x 1) (x 2), 0x0FA28820)
  , (advIntByElem .mul 32 true 0 (x 0) (x 1) (x 2), 0x4F828020)
  , (advIntByElem .mul 32 true 1 (x 0) (x 1) (x 2), 0x4FA28020)
  , (advIntByElem .mul 32 true 2 (x 0) (x 1) (x 16), 0x4F908820)
  , (advIntByElem .mul 32 true 3 (x 0) (x 1) (x 2), 0x4FA28820)
  , (advIntByElem .mla 16 false 0 (x 0) (x 1) (x 2), 0x2F420020)
  , (advIntByElem .mla 16 false 3 (x 0) (x 1) (x 2), 0x2F720020)
  , (advIntByElem .mla 16 false 4 (x 0) (x 1) (x 2), 0x2F420820)
  , (advIntByElem .mla 16 false 7 (x 0) (x 1) (x 2), 0x2F720820)
  , (advIntByElem .mla 16 true 0 (x 0) (x 1) (x 2), 0x6F420020)
  , (advIntByElem .mla 16 true 3 (x 0) (x 1) (x 2), 0x6F720020)
  , (advIntByElem .mla 16 true 4 (x 0) (x 1) (x 2), 0x6F420820)
  , (advIntByElem .mla 16 true 7 (x 0) (x 1) (x 2), 0x6F720820)
  , (advIntByElem .mla 32 false 0 (x 0) (x 1) (x 2), 0x2F820020)
  , (advIntByElem .mla 32 false 1 (x 0) (x 1) (x 2), 0x2FA20020)
  , (advIntByElem .mla 32 false 2 (x 0) (x 1) (x 16), 0x2F900820)
  , (advIntByElem .mla 32 false 3 (x 0) (x 1) (x 2), 0x2FA20820)
  , (advIntByElem .mla 32 true 0 (x 0) (x 1) (x 2), 0x6F820020)
  , (advIntByElem .mla 32 true 1 (x 0) (x 1) (x 2), 0x6FA20020)
  , (advIntByElem .mla 32 true 2 (x 0) (x 1) (x 16), 0x6F900820)
  , (advIntByElem .mla 32 true 3 (x 0) (x 1) (x 2), 0x6FA20820)
  , (advIntByElem .mls 16 false 0 (x 0) (x 1) (x 2), 0x2F424020)
  , (advIntByElem .mls 16 false 3 (x 0) (x 1) (x 2), 0x2F724020)
  , (advIntByElem .mls 16 false 4 (x 0) (x 1) (x 2), 0x2F424820)
  , (advIntByElem .mls 16 false 7 (x 0) (x 1) (x 2), 0x2F724820)
  , (advIntByElem .mls 16 true 0 (x 0) (x 1) (x 2), 0x6F424020)
  , (advIntByElem .mls 16 true 3 (x 0) (x 1) (x 2), 0x6F724020)
  , (advIntByElem .mls 16 true 4 (x 0) (x 1) (x 2), 0x6F424820)
  , (advIntByElem .mls 16 true 7 (x 0) (x 1) (x 2), 0x6F724820)
  , (advIntByElem .mls 32 false 0 (x 0) (x 1) (x 2), 0x2F824020)
  , (advIntByElem .mls 32 false 1 (x 0) (x 1) (x 2), 0x2FA24020)
  , (advIntByElem .mls 32 false 2 (x 0) (x 1) (x 2), 0x2F824820)
  , (advIntByElem .mls 32 false 3 (x 0) (x 1) (x 2), 0x2FA24820)
  , (advIntByElem .mls 32 true 0 (x 0) (x 1) (x 2), 0x6F824020)
  , (advIntByElem .mls 32 true 1 (x 0) (x 1) (x 2), 0x6FA24020)
  , (advIntByElem .mls 32 true 2 (x 0) (x 1) (x 2), 0x6F824820)
  , (advIntByElem .mls 32 true 3 (x 0) (x 1) (x 2), 0x6FA24820)
  ]

theorem adv_int_by_elem_encodings :
    intByElemEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

theorem adv_int_by_elem_invalid_decoding :
    decode? 0x0F008000 = none := by
  native_decide

def intByElemFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def intByElemRun (fp : FpState) (instr : Instr) : FpState :=
  let s0 : State := { pc := 0x1000, fp := fp }
  match exec s0 instr with
  | .running s' => s'.fp
  | _ => {}

def intByElemState : FpState :=
  intByElemFp [
    (1, { lo := 0x807FFEFF04030201, hi := 0xF00FAA5544332211 }),
    (2, { lo := 0x1008040201FF807F, hi := 0xBC9A78563412CC33 }),
    (3, { lo := 0x8070605040302010, hi := 0x00F0E0D0C0B0A090 }),
    (14, { lo := 0xF0DEBC9A78563412, hi := 0x7161514131211101 }),
    (15, { lo := 0xF0DEBC9A78563412, hi := 0x7161514131211101 }),
    (16, { lo := 0xF0DEBC9A78563412, hi := 0x7161514131211101 })
  ]

theorem adv_int_by_elem_execution :
    let r1 := intByElemRun intByElemState (advIntByElem .mul 16 false 0 (x 3) (x 1) (x 2))
    let r2 := intByElemRun intByElemState (advIntByElem .mul 16 true 7 (x 3) (x 1) (x 2))
    let r3 := intByElemRun intByElemState (advIntByElem .mul 32 false 1 (x 3) (x 1) (x 2))
    let r4 := intByElemRun intByElemState (advIntByElem .mul 32 true 2 (x 3) (x 1) (x 16))
    let r5 := intByElemRun intByElemState (advIntByElem .mla 16 false 3 (x 3) (x 1) (x 2))
    let r6 := intByElemRun intByElemState (advIntByElem .mla 16 true 5 (x 3) (x 1) (x 2))
    let r7 := intByElemRun intByElemState (advIntByElem .mla 32 false 1 (x 3) (x 1) (x 2))
    let r8 := intByElemRun intByElemState (advIntByElem .mla 32 true 3 (x 3) (x 1) (x 16))
    let r9 := intByElemRun intByElemState (advIntByElem .mls 16 false 2 (x 3) (x 1) (x 2))
    let r10 := intByElemRun intByElemState (advIntByElem .mls 16 true 6 (x 3) (x 1) (x 2))
    let r11 := intByElemRun intByElemState (advIntByElem .mls 32 false 0 (x 3) (x 1) (x 2))
    let r12 := intByElemRun intByElemState (advIntByElem .mls 32 true 3 (x 3) (x 1) (x 16))
    let r13 := intByElemRun intByElemState (advIntByElem .mul 16 true 4 (x 3) (x 1) (x 15))
    let r14 := intByElemRun intByElemState (advIntByElem .mla 32 true 0 (x 3) (x 1) (x 16))
    let r15 := intByElemRun intByElemState (advIntByElem .mls 16 false 1 (x 3) (x 1) (x 14))
    let r16 := intByElemRun intByElemState (advIntByElem .mls 32 false 1 (x 3) (x 1) (x 16))
    r1.getV (x 3) = { lo := 0x3F0100817D7D7E7F, hi := 0x0000000000000000 } ∧
    r2.getV (x 3) = { lo := 0x9066A9669DCEF09A, hi := 0x6D06E3227AAEFA3A } ∧
    r3.getV (x 3) = { lo := 0xE8F3F9FE34160802, hi := 0x0000000000000000 } ∧
    r4.getV (x 3) = { lo := 0xAE4DEDFFAA461301, hi := 0x34544F554EA74311 } ∧
    r5.getV (x 3) = { lo := 0x7468484890484018, hi := 0x0000000000000000 } ∧
    r6.getV (x 3) = { lo := 0x555E1A3E24667822, hi := 0xEDFE1ECAE84679C2 } ∧
    r7.getV (x 3) = { lo := 0x69645A4E74462812, hi := 0x0000000000000000 } ∧
    r8.getV (x 3) = { lo := 0xCE3DCE0F6BF6F351, hi := 0xF9050565A8E4A7E1 } ∧
    r9.getV (x 3) = { lo := 0x837266522C2A180E, hi := 0x0000000000000000 } ∧
    r10.getV (x 3) = { lo := 0xCDC62EA67F2EFBBA, hi := 0x53E6D042EF8E36DA } ∧
    r11.getV (x 3) = { lo := 0xC2705FCFC1B2A191, hi := 0x0000000000000000 } ∧
    r12.getV (x 3) = { lo := 0x32A2F29114694CCF, hi := 0x08DCBC3BD87C993F } ∧
    r13.getV (x 3) = { lo := 0xEF7FEDFF37031301, hi := 0xEF0F4F55A7334311 } ∧
    r14.getV (x 3) = { lo := 0xBAE61A3E49247822, hi := 0x21321ECA58EA79C2 } ∧
    r15.getV (x 3) = { lo := 0xCDC62EA67F2EFBBA, hi := 0x0000000000000000 } ∧
    r16.getV (x 3) = { lo := 0x030BB6EAF40A2F76, hi := 0x0000000000000000 } := by
  native_decide
