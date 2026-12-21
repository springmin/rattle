-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME Q-element tile-slice loads and stores (LD1Q/ST1Q, scalar plus
    scalar): 128-bit elements, horizontal/vertical slices, predicate masking,
    slice offset, register offset addressing and encoding round-trips. -/

def zqInstr (isLoad : Bool) (vertical : Bool) (tile : UInt32)
    (wv : Reg) (imm : UInt32) (pg : UInt32) (rn rm : Reg) : Instr :=
  .vFp (.misc (.smeZaMem isLoad 128 vertical tile wv imm pg rn rm))

def zqEncodingSamples : List (Instr × UInt32) :=
  [ (zqInstr true false 0 (x 12) 0 0 (x 14) (x 31), 0xE1DF01C0)
  , (zqInstr true true 15 (x 15) 0 5 (x 7) (x 20), 0xE1D4F4EF)
  , (zqInstr false false 7 (x 13) 0 2 (x 12) (x 0), 0xE1E02987)
  , (zqInstr false true 11 (x 14) 0 7 (x 31) (x 16), 0xE1F0DFEB)
  -- 64-bit tile-slice encoding remains unchanged
  , (.vFp (.misc (.smeZaMem true 64 false 7 (x 15) 1 3 (x 20) (x 21))),
      0xE0D56E8F)
  ]

theorem sme_q_tileslice_encodings :
    zqEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (zqInstr true false 9 (x 15) 0 6 (x 13) (x 22))) =
      some (zqInstr true false 9 (x 15) 0 6 (x 13) (x 22)) ∧
    decode? (encode (zqInstr false true 15 (x 12) 0 0 (x 31) (x 31))) =
      some (zqInstr false true 15 (x 12) 0 0 (x 31) (x 31)) := by
  decide +kernel

def zqRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_q_tileslice_ldst_semantics :
    -- LD1Q horizontal, VL=128, tile 5, slice 0, moffs=1
    let mem1 := (Memory.zero.write64 0x1010 0x1122334455667788).write64
      0x1018 0x99AABBCCDDEEFF00
    let p0 := PReg.zero.setBit 0
    let s1 : State :=
      { pc := 0x2000
        regs := (RegFile.zero.set (x 12) 0).set (x 14) 0x1000 |>.set (x 15) 1
        mem := mem1
        sve := { vl := 128, p := fun j => if j.val = 0 then p0 else PReg.zero }
        sme := { sm := true, zaActive := true } }
    let r1 := zqRun s1 (zqInstr true false 5 (x 12) 0 0 (x 14) (x 15))
    -- LD1Q inactive lane clears the destination element to zero
    let garbage := (ZReg.zero.setWord 0 0xDEADBEEFCAFEBABE).setWord 1 0x0123456789ABCDEF
    let s1b : State :=
      { pc := 0x2000
        regs := (RegFile.zero.set (x 12) 0).set (x 14) 0x1000 |>.set (x 15) 1
        mem := mem1
        sve := { vl := 128,
                 p := fun j => if j.val = 0 then PReg.zero else PReg.zero }
        sme := { sm := true, zaActive := true,
                 za := fun i => if i.val = 5 then garbage else ZReg.zero } }
    let r1b := zqRun s1b (zqInstr true false 5 (x 12) 0 0 (x 14) (x 15))
    -- ST1Q horizontal, VL=128, tile 5 stores words 0/1 at base + moffs*16
    let row5 := (ZReg.zero.setWord 0 0x1122334455667788).setWord 1
      0x99AABBCCDDEEFF00 |>.setWord 2 0xFFFFFFFFFFFFFFFF
    let s2 : State :=
      { pc := 0x2000
        regs := (RegFile.zero.set (x 12) 0).set (x 14) 0x2000 |>.set (x 15) 2
        mem := Memory.zero
        sve := { vl := 128, p := fun j => if j.val = 0 then p0 else PReg.zero }
        sme := { sm := true, zaActive := true,
                 za := fun i => if i.val = 5 then row5 else ZReg.zero } }
    let r2 := zqRun s2 (zqInstr false false 5 (x 12) 0 0 (x 14) (x 15))
    -- ST1Q inactive lane leaves memory untouched
    let s2b : State :=
      { pc := 0x2000
        regs := (RegFile.zero.set (x 12) 0).set (x 14) 0x2000 |>.set (x 15) 2
        mem := mem1
        sve := { vl := 128,
                 p := fun j => if j.val = 0 then PReg.zero else PReg.zero }
        sme := { sm := true, zaActive := true,
                 za := fun i => if i.val = 5 then row5 else ZReg.zero } }
    let r2b := zqRun s2b (zqInstr false false 5 (x 12) 0 0 (x 14) (x 15))
    (smeGetRow r1.sme 5).getWord 0 = 0x1122334455667788 ∧
    (smeGetRow r1.sme 5).getWord 1 = 0x99AABBCCDDEEFF00 ∧
    (smeGetRow r1.sme 5).getWord 2 = 0 ∧
    (smeGetRow r1b.sme 5).getWord 0 = 0 ∧
    (smeGetRow r1b.sme 5).getWord 1 = 0 ∧
    r2.mem.read64 0x2020 = 0x1122334455667788 ∧
    r2.mem.read64 0x2028 = 0x99AABBCCDDEEFF00 ∧
    r2.mem.read64 0x2030 = 0 ∧
    r2b.mem.read64 0x2020 = 0 ∧
    r2b.mem.read64 0x1010 = 0x1122334455667788 := by
  native_decide

theorem sme_q_tileslice_vl256_horizontal :
    let p := (PReg.zero.setBit 0).setBit 16
    let mem := (((Memory.zero.write64 0x3010 0xA1A2A3A4A5A6A7A8).write64
      0x3018 0xB1B2B3B4B5B6B7B8).write64 0x3020 0xC1C2C3C4C5C6C7C8).write64
      0x3028 0xD1D2D3D4D5D6D7D8
    let s : State :=
      { pc := 0x2000
        regs := (RegFile.zero.set (x 12) 1).set (x 14) 0x3000 |>.set (x 15) 1
        mem := mem
        sve := { vl := 256, p := fun j => if j.val = 0 then p else PReg.zero }
        sme := { sm := true, zaActive := true } }
    let r := zqRun s (zqInstr true false 5 (x 12) 0 0 (x 14) (x 15))
    -- slice 1 of tile 5 lives in ZA row 5 + 1*16 = 21, two Q elements
    (smeGetRow r.sme 21).getWord 0 = 0xA1A2A3A4A5A6A7A8 ∧
    (smeGetRow r.sme 21).getWord 1 = 0xB1B2B3B4B5B6B7B8 ∧
    (smeGetRow r.sme 21).getWord 2 = 0xC1C2C3C4C5C6C7C8 ∧
    (smeGetRow r.sme 21).getWord 3 = 0xD1D2D3D4D5D6D7D8 ∧
    (smeGetRow r.sme 5).getWord 0 = 0 := by
  native_decide

theorem sme_q_tileslice_vl256_vertical :
    -- VL=256, vertical slice 1 of tile 3: lane 0 row 3, lane 1 row 19,
    -- each at word offset 2 (byte column 16), preserving words 0/1.
    let preserve := (ZReg.zero.setWord 0 0x1111111111111111).setWord 1
      0x2222222222222222
    let p := (PReg.zero.setBit 0).setBit 16
    let memL := (((Memory.zero.write64 0x4000 0xA1A2A3A4A5A6A7A8).write64
      0x4008 0xB1B2B3B4B5B6B7B8).write64 0x4010 0xC1C2C3C4C5C6C7C8).write64
      0x4018 0xD1D2D3D4D5D6D7D8
    let sL : State :=
      { pc := 0x2000
        regs := (RegFile.zero.set (x 12) 1).set (x 14) 0x4000 |>.set (x 15) 0
        mem := memL
        sve := { vl := 256, p := fun j => if j.val = 0 then p else PReg.zero }
        sme := { sm := true, zaActive := true,
                 za := fun i =>
                   if i.val = 3 || i.val = 19 then preserve else ZReg.zero } }
    let rL := zqRun sL (zqInstr true true 3 (x 12) 0 0 (x 14) (x 15))
    let row3 := (preserve.setWord 2 0xA1A2A3A4A5A6A7A8).setWord 3
      0xB1B2B3B4B5B6B7B8
    let row19 := (preserve.setWord 2 0xC1C2C3C4C5C6C7C8).setWord 3
      0xD1D2D3D4D5D6D7D8
    let sS : State :=
      { pc := 0x2000
        regs := (RegFile.zero.set (x 12) 1).set (x 14) 0x5000 |>.set (x 15) 2
        mem := Memory.zero
        sve := { vl := 256, p := fun j => if j.val = 0 then p else PReg.zero }
        sme := { sm := true, zaActive := true,
                 za := fun i =>
                   if i.val = 3 then row3
                   else if i.val = 19 then row19
                   else ZReg.zero } }
    let rS := zqRun sS (zqInstr false true 3 (x 12) 0 0 (x 14) (x 15))
    (smeGetRow rL.sme 3).getWord 0 = 0x1111111111111111 ∧
    (smeGetRow rL.sme 3).getWord 1 = 0x2222222222222222 ∧
    (smeGetRow rL.sme 3).getWord 2 = 0xA1A2A3A4A5A6A7A8 ∧
    (smeGetRow rL.sme 3).getWord 3 = 0xB1B2B3B4B5B6B7B8 ∧
    (smeGetRow rL.sme 19).getWord 0 = 0x1111111111111111 ∧
    (smeGetRow rL.sme 19).getWord 1 = 0x2222222222222222 ∧
    (smeGetRow rL.sme 19).getWord 2 = 0xC1C2C3C4C5C6C7C8 ∧
    (smeGetRow rL.sme 19).getWord 3 = 0xD1D2D3D4D5D6D7D8 ∧
    rS.mem.read64 0x5020 = 0xA1A2A3A4A5A6A7A8 ∧
    rS.mem.read64 0x5028 = 0xB1B2B3B4B5B6B7B8 ∧
    rS.mem.read64 0x5030 = 0xC1C2C3C4C5C6C7C8 ∧
    rS.mem.read64 0x5038 = 0xD1D2D3D4D5D6D7D8 ∧
    rS.mem.read64 0x5000 = 0 := by
  native_decide
