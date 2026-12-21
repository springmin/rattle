-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME tile-slice LD1B/H/W/D and ST1B/H/W/D (scalar plus scalar) and
    array-vector LDR/STR ZA operations. -/

def ztInstr (isLoad : Bool) (bits : UInt32) (vertical : Bool) (tile : UInt32)
    (wv : Reg) (imm : UInt32) (pg : UInt32) (rn rm : Reg) : Instr :=
  .vFp (.misc (.smeZaMem isLoad bits vertical tile wv imm pg rn rm))

def ztaInstr (isStore : Bool) (wv : Reg) (offset : UInt32) (rn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.arrayMem isStore wv offset rn)))

def ztaEncodingSamples : List (Instr × UInt32) :=
  [ (ztInstr true 8 false 0 (x 12) 0 0 (x 14) (x 15), 0xE00F01C0)
  , (ztInstr true 16 true 1 (x 13) 1 1 (x 16) (x 17), 0xE051A609)
  , (ztInstr true 32 false 2 (x 14) 2 2 (x 18) (x 19), 0xE0934A4A)
  , (ztInstr true 64 true 3 (x 15) 1 3 (x 20) (x 21), 0xE0D5EE87)
  , (ztInstr false 8 false 0 (x 12) 0 0 (x 14) (x 15), 0xE02F01C0)
  , (ztInstr false 16 true 1 (x 13) 1 1 (x 16) (x 17), 0xE071A609)
  , (ztInstr false 32 false 2 (x 14) 2 2 (x 18) (x 19), 0xE0B34A4A)
  , (ztInstr false 64 true 3 (x 15) 1 3 (x 20) (x 21), 0xE0F5EE87)
  , (ztaInstr false (x 12) 1 (x 13), 0xE10001A1)
  , (ztaInstr true (x 12) 1 (x 13), 0xE12001A1)
  , (ztaInstr false (x 13) 7 (x 14), 0xE10021C7)
  , (ztaInstr true (x 13) 7 (x 14), 0xE12021C7)
  , (ztaInstr false (x 12) 0 (x 13), 0xE10001A0)
  , (ztaInstr true (x 12) 0 (x 13), 0xE12001A0)
  ]

theorem sme_tile_slice_array_encodings :
    ztaEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (ztInstr true 64 false 0 (x 12) 0 0 (x 13) (x 31))) =
      some (ztInstr true 64 false 0 (x 12) 0 0 (x 13) (x 31)) ∧
    decode? (encode (ztInstr false 32 true 3 (x 15) 3 7 (x 16) (x 17))) =
      some (ztInstr false 32 true 3 (x 15) 3 7 (x 16) (x 17)) ∧
    decode? (encode (ztaInstr true (x 15) 15 (x 14))) =
      some (ztaInstr true (x 15) 15 (x 14)) := by
  decide +kernel

def ztaZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def ztaWriteBytes (m : Memory) (addr : UInt64) : List UInt64 → Memory
  | [] => m
  | v :: vs =>
      ztaWriteBytes (m.write8 addr (UInt8.ofNat (v &&& 0xFF).toNat))
        (addr + 1) vs

def ztaRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

def ztSliceGet (s : State) (vertical : Bool) (bits vl tile slice lane : Nat) : UInt64 :=
  s.sme.getSliceElem vertical bits vl tile slice lane

def ztaSetSlice (sme : SmeState) (vertical : Bool) (bits vl tile slice : Nat)
    (vals : List UInt64) : SmeState :=
  let rec go i st
    | [] => st
    | v :: vs => go (i + 1) (st.setSliceElem vertical bits vl tile slice i v) vs
  go 0 sme vals

theorem sme_tileslice_ldst_semantics :
    let mem1 := (((Memory.zero.write32 0x1008 0x11223344).write32
      0x100C 0x55667788).write32 0x1010 0x99AABBCC).write32 0x1014 0xDDEEFF00
    let p0 := (PReg.zero.setBit 0).setBit 8
    let s1 : State :=
      { pc := 0x2000
        regs := (RegFile.zero.set (x 12) 1).set (x 14) 0x1000 |>.set (x 15) 2
        mem := mem1
        sve := { vl := 128, p := fun j => if j.val = 0 then p0 else PReg.zero }
        sme := { sm := true, zaActive := true } }
    let r1 := ztaRun s1 (ztInstr true 32 false 0 (x 12) 1 0 (x 14) (x 15))
    let sme2 := ztaSetSlice { sm := true, zaActive := true } true 32 128 2 2
      [0xA1A2A3A4, 0xB1B2B3B4, 0xC1C2C3C4, 0xD1D2D3D4]
    let p1 := (PReg.zero.setBit 4).setBit 12
    let s2 : State :=
      { pc := 0x2000
        regs := (RegFile.zero.set (x 17) 0x3000).set (x 18) 1
        mem := Memory.zero
        sve := { vl := 128, p := fun j => if j.val = 1 then p1 else PReg.zero }
        sme := sme2 }
    let r2 := ztaRun s2 (ztInstr false 32 true 2 (x 13) 2 1 (x 17) (x 18))
    -- LD1B horizontal using SP base, all lanes active
    let pAll := { PReg.zero with w0 := 0xFFFF }
    let mem3 := ztaWriteBytes Memory.zero 0x5004 ((List.range 16).map (fun i => UInt64.ofNat (i + 10)))
    let s3 : State :=
      { pc := 0x2000
        regs := (RegFile.zero.set (x 12) 3).set (x 20) 4
        sp := 0x5000
        mem := mem3
        sve := { vl := 128, p := fun j => if j.val = 0 then pAll else PReg.zero }
        sme := { sm := true, zaActive := true } }
    let r3 := ztaRun s3 (ztInstr true 8 false 0 (x 12) 5 0 (x 31) (x 20))
    -- LD1H horizontal, all lanes active
    let pH := { PReg.zero with w0 := 0x5555 }
    let mem4 := ztaWriteBytes Memory.zero 0x6002 ((List.range 16).map (fun i => UInt64.ofNat (i + 1)))
    let s4 : State :=
      { pc := 0x2000
        regs := (RegFile.zero.set (x 21) 0x6000).set (x 22) 1
        mem := mem4
        sve := { vl := 128, p := fun j => if j.val = 1 then pH else PReg.zero }
        sme := { sm := true, zaActive := true } }
    let r4 := ztaRun s4 (ztInstr true 16 false 1 (x 12) 1 1 (x 21) (x 22))
    -- LD1D vertical, all lanes active
    let pD := (PReg.zero.setBit 0).setBit 8
    let mem5 := (Memory.zero.write64 0x7008 0x1122334455667788).write64
      0x7010 0x99AABBCCDDEEFF00
    let s5 : State :=
      { pc := 0x2000
        regs := (RegFile.zero.set (x 15) 1).set (x 23) 0x7000 |>.set (x 24) 1
        mem := mem5
        sve := { vl := 128, p := fun j => if j.val = 2 then pD else PReg.zero }
        sme := { sm := true, zaActive := true } }
    let r5 := ztaRun s5 (ztInstr true 64 true 3 (x 15) 1 2 (x 23) (x 24))
    ztSliceGet r1 false 32 128 0 2 0 = 0x11223344 ∧
    ztSliceGet r1 false 32 128 0 2 1 = 0 ∧
    ztSliceGet r1 false 32 128 0 2 2 = 0x99AABBCC ∧
    ztSliceGet r1 false 32 128 0 2 3 = 0 ∧
    ztSliceGet r1 false 32 128 0 1 0 = 0 ∧
    r2.mem.read32 0x3004 = 0 ∧
    r2.mem.read32 0x3008 = 0xB1B2B3B4 ∧
    r2.mem.read32 0x300C = 0 ∧
    r2.mem.read32 0x3010 = 0xD1D2D3D4 ∧
    ztSliceGet r3 false 8 128 0 8 0 = 10 ∧
    ztSliceGet r3 false 8 128 0 8 15 = 25 ∧
    ztSliceGet r4 false 16 128 1 1 0 = 0x0201 ∧
    ztSliceGet r4 false 16 128 1 1 7 = 0x100F ∧
    ztSliceGet r5 true 64 128 3 0 0 = 0x1122334455667788 ∧
    ztSliceGet r5 true 64 128 3 0 1 = 0x99AABBCCDDEEFF00 := by
  native_decide


theorem sme_tileslice_store_more_types :
    let smeB := ztaSetSlice { sm := true, zaActive := true } false 8 128 0 5
      ((List.range 16).map (fun i => UInt64.ofNat (i + 1)))
    let sB : State :=
      { pc := 0x2000
        regs := (RegFile.zero.set (x 12) 2).set (x 13) 0x8000 |>.set (x 14) 1
        mem := Memory.zero
        sve := { vl := 128, p := fun j =>
          if j.val = 0 then { PReg.zero with w0 := 0xFFFF } else PReg.zero }
        sme := smeB }
    let rB := ztaRun sB (ztInstr false 8 false 0 (x 12) 3 0 (x 13) (x 14))
    let smeH := ztaSetSlice { sm := true, zaActive := true } true 16 128 1 3
      [0x1001, 0x1002, 0x1003, 0x1004,
       0x1005, 0x1006, 0x1007, 0x1008]
    let sH : State :=
      { pc := 0x2000
        regs := (RegFile.zero.set (x 13) 1).set (x 15) 0x9000 |>.set (x 14) 0
        mem := Memory.zero
        sve := { vl := 128, p := fun j =>
          if j.val = 1 then { PReg.zero with w0 := 0x5555 } else PReg.zero }
        sme := smeH }
    let rH := ztaRun sH (ztInstr false 16 true 1 (x 13) 2 1 (x 15) (x 14))
    let smeD := ztaSetSlice { sm := true, zaActive := true } false 64 128 2 0
      [0x1122334455667788, 0x99AABBCCDDEEFF00]
    let sD : State :=
      { pc := 0x2000
        regs := (RegFile.zero.set (x 15) 1).set (x 16) 0xA000 |>.set (x 17) 1
        mem := Memory.zero
        sve := { vl := 128, p := fun j =>
          if j.val = 2 then (PReg.zero.setBit 0).setBit 8 else PReg.zero }
        sme := smeD }
    let rD := ztaRun sD (ztInstr false 64 false 2 (x 15) 1 2 (x 16) (x 17))
    (rB.mem 0x8000).toNat = 0 ∧
    (rB.mem 0x8001).toNat = 1 ∧
    (rB.mem 0x8010).toNat = 16 ∧
    (rB.mem 0x8011).toNat = 0 ∧
    readLeAux rH.mem 0x9000 2 0 = 0x1001 ∧
    readLeAux rH.mem 0x900E 2 0 = 0x1008 ∧
    readLeAux rH.mem 0x9010 2 0 = 0 ∧
    rD.mem.read64 0xA008 = 0x1122334455667788 ∧
    rD.mem.read64 0xA010 = 0x99AABBCCDDEEFF00 ∧
    rD.mem.read64 0xA000 = 0 := by
  native_decide

theorem sme_array_ldr_str_semantics :
    let memL : Memory := fun a =>
      UInt8.ofNat (if a >= 0x4060 && a < 0x4080 then
        (a - 0x4060).toNat + 1 else 0)
    let sL : State :=
      { pc := 0x2000
        regs := RegFile.zero.set (x 12) 31
        sp := 0x4000
        mem := memL
        sve := { vl := 256 }
        sme := { sm := false, zaActive := true }
        smcrEl1 := 1 }
    let rL := ztaRun sL (ztaInstr false (x 12) 3 (x 31))
    let row7 := ztaZVec 8 ((List.range 32).map (fun i => UInt64.ofNat (i + 0x80)))
    let smeS := smeSetRow { sm := false, zaActive := true } 7 row7
    let sS : State :=
      { pc := 0x2000
        regs := (RegFile.zero.set (x 12) 5).set (x 14) 0x5000
        mem := Memory.zero
        sve := { vl := 256 }
        sme := smeS
        smcrEl1 := 1 }
    let rS := ztaRun sS (ztaInstr true (x 12) 2 (x 14))
    rL.pc = 0x2004 ∧ rL.sve.vl = 256 ∧
    (smeGetRow rL.sme 2).getLane 8 0 = 1 ∧
    (smeGetRow rL.sme 2).getLane 8 15 = 16 ∧
    (smeGetRow rL.sme 2).getLane 8 31 = 32 ∧
    (smeGetRow rL.sme 3).getLane 8 0 = 0 ∧
    rS.pc = 0x2004 ∧ rS.sve.vl = 256 ∧
    (rS.mem 0x503F).toNat = 0 ∧
    (rS.mem 0x5040).toNat = 0x80 ∧
    (rS.mem 0x505F).toNat = 0x9F ∧
    (rS.mem 0x5060).toNat = 0 := by
  native_decide

def ztaSystemState (regs : RegFile) (mem : Memory) (vl : Nat)
    (sve : SveState) (sme : SmeState) (sm za : Bool)
    (cpacr smcr : UInt64) (pc : UInt64) (ins : Instr) : MachineState :=
  { cpu := { pc := pc
             regs := regs
             mem := mem.write32 pc (encode ins)
             sve := { sve with vl := vl }
             sme := { sme with sm := sm, zaActive := za } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100, smcrEl1 := smcr,
             smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def ztaSystemRun (m : MachineState) : MachineState :=
  match stepSystem m with
  | .running m' => m'
  | _ => {}

theorem sme_tileslice_system_access_and_exec :
    let ins := ztInstr true 32 false 0 (x 12) 1 0 (x 13) (x 14)
    let p0 := { PReg.zero with w0 := 0x11111111 }
    let sve : SveState :=
      { vl := 512, p := fun j => if j.val = 0 then p0 else PReg.zero }
    let mem : Memory := fun a =>
      UInt8.ofNat (if a >= 0x1004 && a < 0x1024 then
        (a - 0x1004).toNat + 1 else 0)
    let regs := (RegFile.zero.set (x 12) 1).set (x 13) 0x1000 |>.set (x 14) 1
    let sme : SmeState := { sm := true, zaActive := true }
    let notSm := ztaSystemRun (ztaSystemState regs mem 512 sve sme
      false true 0x03330000 0xC000000F 0x2000 ins)
    let inactiveZa := ztaSystemRun (ztaSystemState regs mem 512 sve sme
      true false 0x03330000 0xC000000F 0x2000 ins)
    let cpacrOff := ztaSystemRun (ztaSystemState regs mem 512 sve sme
      true true 0 0xC000000F 0x2000 ins)
    let allow := ztaSystemRun (ztaSystemState regs mem 512 sve sme
      true true 0x03330000 (smcrEzt0Bit ||| smcrFa64Bit ||| 1) 0x2000 ins)
    notSm.sys.currentEl = .el1 ∧ notSm.cpu.pc = 0x400000 ∧
    notSm.sys.esrEl1 = esrForSmeAccessTrap .notStreaming ∧
    inactiveZa.sys.esrEl1 = esrForSmeAccessTrap .inactiveZA ∧
    cpacrOff.sys.esrEl1 = esrForSmeAccessTrap .accessTrap ∧
    allow.sys.currentEl = .el1 ∧ allow.cpu.pc = 0x2004 ∧
    allow.cpu.sve.vl = 512 ∧
    (smeGetRow allow.cpu.sme 8).getLane 32 0 = 0x04030201 ∧
    (smeGetRow allow.cpu.sme 8).getLane 32 7 = 0x201F1E1D ∧
    (smeGetRow allow.cpu.sme 8).getLane 32 8 = 0 := by
  native_decide

theorem sme_array_system_access_and_exec :
    let ins := ztaInstr false (x 12) 1 (x 13)
    let mem : Memory := fun a =>
      UInt8.ofNat (if a >= 0x2020 && a < 0x2040 then
        (a - 0x2020).toNat + 1 else 0)
    let regs := (RegFile.zero.set (x 12) 3).set (x 13) 0x2000
    let sve : SveState := { vl := 512 }
    let sme : SmeState := { sm := false, zaActive := true }
    let cpacrOff := ztaSystemRun (ztaSystemState regs mem 512 sve sme
      false true 0 0xC000000F 0x2000 ins)
    let inactiveZa := ztaSystemRun (ztaSystemState regs mem 512 sve sme
      false false 0x03330000 0xC000000F 0x2000 ins)
    let allow := ztaSystemRun (ztaSystemState regs mem 512 sve sme
      false true 0x03330000 (smcrEzt0Bit ||| smcrFa64Bit ||| 1) 0x2000 ins)
    cpacrOff.sys.currentEl = .el1 ∧ cpacrOff.cpu.pc = 0x400000 ∧
    cpacrOff.sys.esrEl1 = esrForSmeAccessTrap .accessTrap ∧
    inactiveZa.sys.esrEl1 = esrForSmeAccessTrap .inactiveZA ∧
    allow.sys.currentEl = .el1 ∧ allow.cpu.pc = 0x2004 ∧
    allow.cpu.sve.vl = 512 ∧
    (smeGetRow allow.cpu.sme 4).getLane 8 0 = 1 ∧
    (smeGetRow allow.cpu.sme 4).getLane 8 15 = 16 ∧
    (smeGetRow allow.cpu.sme 4).getLane 8 31 = 32 := by
  native_decide
