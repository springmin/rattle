-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE2.1/SME2.1 quadword-element memory operations: LD1Q/ST1Q
    scalar-plus-vector addressing and LD2Q/LD3Q/LD4Q, ST2Q/ST3Q/ST4Q
    contiguous quadword structures with immediate or scalar-register
    offsets. -/

def qmemVec (isStore : Bool) (zt zn rm : Reg) (pg : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.sveQMemVec isStore zt zn rm pg)))

def qmemContig (isStore : Bool) (nreg : UInt32) (zt rn : Reg) (pg : UInt32)
    (isReg : Bool) (offset : Reg) (imm4 : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp
    (.sveQContigMulti isStore nreg zt rn pg isReg offset imm4)))

def qmemEncodingSamples : List (Instr × UInt32) :=
  [ (qmemVec false (x 4) (x 2) (x 5) 3, 0xC405AC44)
  , (qmemVec false (x 4) (x 2) (x 31) 0, 0xC41FA044)
  , (qmemVec true (x 4) (x 2) (x 5) 3, 0xE4252C44)
  , (qmemVec true (x 31) (x 30) (x 31) 7, 0xE43F3FDF)
  , (qmemContig false 2 (x 4) (x 5) 3 false (x 0) 2, 0xA492ECA4)
  , (qmemContig false 2 (x 4) (x 5) 3 true (x 2) 0, 0xA4A28CA4)
  , (qmemContig false 3 (x 4) (x 5) 3 false (x 0) 2, 0xA512ECA4)
  , (qmemContig false 3 (x 4) (x 5) 3 true (x 2) 0, 0xA5228CA4)
  , (qmemContig false 4 (x 4) (x 5) 3 false (x 0) 2, 0xA592ECA4)
  , (qmemContig false 4 (x 4) (x 5) 3 true (x 2) 0, 0xA5A28CA4)
  , (qmemContig true 2 (x 4) (x 5) 3 false (x 0) 2, 0xE4420CA4)
  , (qmemContig true 2 (x 4) (x 5) 3 true (x 2) 0, 0xE4620CA4)
  , (qmemContig true 3 (x 4) (x 5) 3 false (x 0) 2, 0xE4820CA4)
  , (qmemContig true 3 (x 4) (x 5) 3 true (x 2) 0, 0xE4A20CA4)
  , (qmemContig true 4 (x 4) (x 5) 3 false (x 0) 2, 0xE4C20CA4)
  , (qmemContig true 4 (x 4) (x 5) 3 true (x 2) 0, 0xE4E20CA4)
  , (qmemContig false 3 (x 31) (x 31) 7 false (x 0) 15, 0xA51FFFFF)
  , (qmemContig true 4 (x 31) (x 30) 6 true (x 30) 0, 0xE4FE1BDF)
  ]

theorem sve_qmem_encodings :
    qmemEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? 0xA4BF8000 = none ∧
    decode? 0xE47F0000 = none ∧
    encode (qmemVec false (x 0) (x 0) (x 0) 8) = 0 ∧
    encode (qmemContig false 1 (x 0) (x 0) 0 false (x 0) 0) = 0 ∧
    encode (qmemContig false 5 (x 0) (x 0) 0 false (x 0) 0) = 0 ∧
    encode (qmemContig false 2 (x 0) (x 0) 8 false (x 0) 0) = 0 ∧
    encode (qmemContig false 2 (x 0) (x 0) 0 true (x 31) 0) = 0 ∧
    encode (qmemContig false 2 (x 0) (x 0) 0 false (x 0) 16) = 0 := by
  decide +kernel

def qmemZ (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def qmemWordsZ (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setWord i v)
  go 0 vals ZReg.zero

def qmemWords (z : ZReg) (n : Nat) : List UInt64 :=
  List.ofFn (fun i : Fin n => z.getWord i.val)

def qmemPred (is : List Nat) : PReg :=
  let rec go : List Nat → PReg → PReg
    | [], acc => acc
    | i :: rest, acc => go rest (acc.setBit i)
  go is PReg.zero

def qmemSve (vl : Nat) (zs : List (Nat × ZReg))
    (pg : Nat) (p : PReg) : SveState :=
  { vl := vl
    z := fun i =>
      match zs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => ZReg.zero
    p := fun i => if i.val == pg then p else PReg.zero }

def qmemWriteWords (m : Memory) (base : UInt64) (vals : List UInt64) : Memory :=
  let rec go : Nat → List UInt64 → Memory → Memory
    | _, [], acc => acc
    | i, v :: vs, acc =>
        go (i + 1) vs (acc.write64 (base + UInt64.ofNat (i * 8)) v)
  go 0 vals m

def qmemReadWords (m : Memory) (base : UInt64) (n : Nat) : List UInt64 :=
  List.ofFn (fun i : Fin n =>
    m.read64 (base + UInt64.ofNat (i.val * 8)))

def qmemRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sve_ld1q_st1q_exec :
    let baseZ := qmemWordsZ [0x1000, 0, 0x2000, 0]
    let mem := qmemWriteWords
      (qmemWriteWords Memory.zero 0x1040
        [0x1111111111111111, 0x2222222222222222])
      0x2040 [0x3333333333333333, 0x4444444444444444]
    let sLoad : State :=
      { pc := 0x2000, mem := mem
        sve := qmemSve 256 [(2, baseZ)] 0 (qmemPred [0, 16]) }
    let sLoad := sLoad.setReg (x 5) 0x40
    let rLoad := qmemRun sLoad (qmemVec false (x 4) (x 2) (x 5) 0)
    let sSel : State :=
      { pc := 0x2000, mem := mem
        sve := qmemSve 256 [(2, baseZ)] 0 (qmemPred [16]) }
    let sSel := sSel.setReg (x 5) 0x40
    let rSel := qmemRun sSel (qmemVec false (x 4) (x 2) (x 5) 0)
    let src := qmemWordsZ [0xAAAA0000AAAA0000, 0xBBBB0000BBBB0000,
                           0xCCCC0000CCCC0000, 0xDDDD0000DDDD0000]
    let sStore : State :=
      { pc := 0x2000, mem := Memory.zero
        sve := qmemSve 256 [(2, baseZ), (4, src)] 0 (qmemPred [16]) }
    let sStore := sStore.setReg (x 5) 0x40
    let rStore := qmemRun sStore (qmemVec true (x 4) (x 2) (x 5) 0)
    rLoad.pc = 0x2004 ∧
    qmemWords (rLoad.sve.getZ (x 4)) 4 =
      [0x1111111111111111, 0x2222222222222222,
       0x3333333333333333, 0x4444444444444444] ∧
    qmemWords (rSel.sve.getZ (x 4)) 4 =
      [0, 0, 0x3333333333333333, 0x4444444444444444] ∧
    rStore.mem.read64 0x2040 = 0xCCCC0000CCCC0000 ∧
    rStore.mem.read64 0x2048 = 0xDDDD0000DDDD0000 ∧
    rStore.mem.read64 0x1040 = 0 ∧
    rStore.mem.read64 0x1048 = 0 := by
  native_decide

theorem sve_ld2q_imm_exec :
    let vals : List UInt64 :=
      [0xA0, 0xA1, 0xB0, 0xB1, 0xC0, 0xC1, 0xD0, 0xD1]
    let memPos := qmemWriteWords Memory.zero 0x3040 vals
    let sPos : State :=
      { pc := 0x2000, mem := memPos, sp := 0x3000
        sve := qmemSve 256 [] 0 (qmemPred [0, 16]) }
    let rPos := qmemRun sPos (qmemContig false 2 (x 4) (x 31) 0 false (x 0) 1)
    let sSel : State :=
      { pc := 0x2000, mem := memPos, sp := 0x3000
        sve := qmemSve 256 [] 0 (qmemPred [16]) }
    let rSel := qmemRun sSel (qmemContig false 2 (x 4) (x 31) 0 false (x 0) 1)
    let memNeg := qmemWriteWords Memory.zero 0x2FC0 vals
    let sNeg : State :=
      { pc := 0x2000, mem := memNeg, sp := 0x3000
        sve := qmemSve 256 [] 0 (qmemPred [0, 16]) }
    let rNeg := qmemRun sNeg (qmemContig false 2 (x 4) (x 31) 0 false (x 0) 15)
    rPos.pc = 0x2004 ∧
    qmemWords (rPos.sve.getZ (x 4)) 4 = [0xA0, 0xA1, 0xC0, 0xC1] ∧
    qmemWords (rPos.sve.getZ (x 5)) 4 = [0xB0, 0xB1, 0xD0, 0xD1] ∧
    qmemWords (rSel.sve.getZ (x 4)) 4 = [0, 0, 0xC0, 0xC1] ∧
    qmemWords (rSel.sve.getZ (x 5)) 4 = [0, 0, 0xD0, 0xD1] ∧
    qmemWords (rNeg.sve.getZ (x 4)) 4 = [0xA0, 0xA1, 0xC0, 0xC1] ∧
    qmemWords (rNeg.sve.getZ (x 5)) 4 = [0xB0, 0xB1, 0xD0, 0xD1] := by
  native_decide

theorem sve_ld3q_reg_exec :
    let vals : List UInt64 :=
      [0x10, 0x11, 0x20, 0x21, 0x30, 0x31,
       0x40, 0x41, 0x50, 0x51, 0x60, 0x61]
    let mem := qmemWriteWords Memory.zero 0x4020 vals
    let s0 : State :=
      { pc := 0x2000, mem := mem
        sve := qmemSve 256 [] 0 (qmemPred [0, 16]) }
    let s0 := (s0.setReg (x 1) 0x4000).setReg (x 6) 2
    let r := qmemRun s0 (qmemContig false 3 (x 4) (x 1) 0 true (x 6) 0)
    r.pc = 0x2004 ∧
    qmemWords (r.sve.getZ (x 4)) 4 = [0x10, 0x11, 0x40, 0x41] ∧
    qmemWords (r.sve.getZ (x 5)) 4 = [0x20, 0x21, 0x50, 0x51] ∧
    qmemWords (r.sve.getZ (x 6)) 4 = [0x30, 0x31, 0x60, 0x61] := by
  native_decide

theorem sve_ld4q_imm_exec :
    let vals : List UInt64 :=
      [0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08,
       0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18]
    let mem := qmemWriteWords Memory.zero 0x7000 vals
    let s0 : State :=
      { pc := 0x2000, mem := mem
        sve := qmemSve 256 [] 0 (qmemPred [0, 16]) }
    let s0 := s0.setReg (x 1) 0x7000
    let r := qmemRun s0 (qmemContig false 4 (x 4) (x 1) 0 false (x 0) 0)
    qmemWords (r.sve.getZ (x 4)) 4 = [0x01, 0x02, 0x11, 0x12] ∧
    qmemWords (r.sve.getZ (x 5)) 4 = [0x03, 0x04, 0x13, 0x14] ∧
    qmemWords (r.sve.getZ (x 6)) 4 = [0x05, 0x06, 0x15, 0x16] ∧
    qmemWords (r.sve.getZ (x 7)) 4 = [0x07, 0x08, 0x17, 0x18] := by
  native_decide

theorem sve_st2q_imm_exec :
    let z4 := qmemWordsZ [0x10, 0x11, 0x12, 0x13]
    let z5 := qmemWordsZ [0x20, 0x21, 0x22, 0x23]
    let sAll : State :=
      { pc := 0x2000, sp := 0x5000
        sve := qmemSve 256 [(4, z4), (5, z5)] 0 (qmemPred [0, 16]) }
    let rAll := qmemRun sAll
      (qmemContig true 2 (x 4) (x 31) 0 false (x 0) 0)
    let sSel : State :=
      { pc := 0x2000, sp := 0x5000
        sve := qmemSve 256 [(4, z4), (5, z5)] 0 (qmemPred [16]) }
    let rSel := qmemRun sSel
      (qmemContig true 2 (x 4) (x 31) 0 false (x 0) 0)
    rAll.pc = 0x2004 ∧
    qmemReadWords rAll.mem 0x5000 8 =
      [0x10, 0x11, 0x20, 0x21, 0x12, 0x13, 0x22, 0x23] ∧
    qmemReadWords rSel.mem 0x5000 4 = [0, 0, 0, 0] ∧
    qmemReadWords rSel.mem 0x5020 4 = [0x12, 0x13, 0x22, 0x23] := by
  native_decide

theorem sve_st4q_reg_exec :
    let z4 := qmemWordsZ [0xA0, 0xA1]
    let z5 := qmemWordsZ [0xB0, 0xB1]
    let z6 := qmemWordsZ [0xC0, 0xC1]
    let z7 := qmemWordsZ [0xD0, 0xD1]
    let s0 : State :=
      { pc := 0x2000
        sve := qmemSve 128 [(4, z4), (5, z5), (6, z6), (7, z7)] 0
          (qmemPred [0]) }
    let s0 := (s0.setReg (x 1) 0x6000).setReg (x 6) 2
    let r := qmemRun s0
      (qmemContig true 4 (x 4) (x 1) 0 true (x 6) 0)
    r.pc = 0x2004 ∧
    qmemReadWords r.mem 0x6020 8 =
      [0xA0, 0xA1, 0xB0, 0xB1, 0xC0, 0xC1, 0xD0, 0xD1] := by
  native_decide

def qmemSystemState (sm : Bool) (cpacr : UInt64) : MachineState :=
  { cpu := { sme := { sm := sm } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100 } }

theorem sve_qmem_access_checks :
    let ld1q := .smeZtOp (.sveQMemVec false (x 0) (x 2) (x 5) 0)
    let ld2q := .smeZtOp (.sveQContigMulti false 2 (x 0) (x 1) 0 false (x 0) 0)
    sveMiscNonStreaming? ld1q = some true ∧
    sveMiscNonStreaming? ld2q = some false ∧
    accessTrapOfMisc? (qmemSystemState false 0x03330000) ld1q = none ∧
    accessTrapOfMisc? (qmemSystemState false 0x03330000) ld2q = none ∧
    accessTrapOfMisc? (qmemSystemState false 0) ld1q =
      some { kind := .sveAccess, target := .el1 } ∧
    accessTrapOfMisc? (qmemSystemState false 0) ld2q =
      some { kind := .sveAccess, target := .el1 } ∧
    accessTrapOfMisc? (qmemSystemState true 0) ld2q =
      some { kind := .sme .accessTrap, target := .el1 } ∧
    accessTrapOfMisc? (qmemSystemState true 0x03330000) ld1q =
      some { kind := .sme .streaming, target := .el1 } := by
  native_decide
