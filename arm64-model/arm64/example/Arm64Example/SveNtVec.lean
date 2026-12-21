-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE2 non-temporal vector-addressed loads and stores:
    LDNT1B/H/W/D and LDNT1SB/SH/SW scalar-vector-base forms, plus
    STNT1B/H/W/D vector-base stores. -/

def ntVec (isStore signed : Bool) (esize msize : UInt32)
    (zt zn rm : Reg) (pg : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp
    (.sveContigNtVec isStore signed esize msize zt zn rm pg)))

def ntEncodingSamples : List (Instr × UInt32) :=
  [ (ntVec false false 32 8 (x 4) (x 2) (x 5) 3, 0x8405AC44)
  , (ntVec false false 32 16 (x 4) (x 2) (x 5) 3, 0x8485AC44)
  , (ntVec false false 32 32 (x 4) (x 2) (x 5) 3, 0x8505AC44)
  , (ntVec false false 64 64 (x 4) (x 2) (x 5) 3, 0xC585CC44)
  , (ntVec false true 32 8 (x 4) (x 2) (x 5) 3, 0x84058C44)
  , (ntVec false true 32 16 (x 4) (x 2) (x 5) 3, 0x84858C44)
  , (ntVec false true 64 32 (x 4) (x 2) (x 5) 3, 0xC5058C44)
  , (ntVec true false 32 8 (x 4) (x 2) (x 5) 3, 0xE4452C44)
  , (ntVec true false 32 16 (x 4) (x 2) (x 5) 3, 0xE4C52C44)
  , (ntVec true false 32 32 (x 4) (x 2) (x 5) 3, 0xE5452C44)
  , (ntVec true false 64 64 (x 4) (x 2) (x 5) 3, 0xE5852C44)
  , (ntVec false false 32 8 (x 31) (x 31) (x 31) 7, 0x841FBFFF)
  , (ntVec true false 64 64 (x 3) (x 30) (x 31) 0, 0xE59F23C3)
  ]

theorem sve_nt_vec_encodings :
    ntEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    encode (ntVec true true 32 8 (x 0) (x 0) (x 0) 0) = 0 ∧
    encode (ntVec false false 32 64 (x 0) (x 0) (x 0) 0) = 0 ∧
    encode (ntVec true false 64 32 (x 0) (x 0) (x 0) 0) = 0 ∧
    encode (ntVec false false 32 8 (x 0) (x 0) (x 0) 8) = 0 := by
  decide +kernel

def ntZ (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def ntLanes (bits : Nat) (z : ZReg) (n : Nat) : List UInt64 :=
  List.ofFn (fun i : Fin n => z.getLane bits i.val)

def ntPred (is : List Nat) : PReg :=
  let rec go : List Nat → PReg → PReg
    | [], acc => acc
    | i :: rest, acc => go rest (acc.setBit i)
  go is PReg.zero

def ntSve (vl : Nat) (zs : List (Nat × ZReg))
    (pg : Nat) (p : PReg) : SveState :=
  { vl := vl
    z := fun i =>
      match zs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => ZReg.zero
    p := fun i => if i.val == pg then p else PReg.zero }

def ntRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

def ntWriteWords (base : UInt64) (bytes : Nat) (vals : List UInt64) : Memory :=
  let rec go : Nat → List UInt64 → Memory → Memory
    | _, [], m => m
    | i, v :: vs, m =>
        go (i + 1) vs (writeLeAux m (base + UInt64.ofNat (i * bytes)) v bytes 0)
  go 0 vals Memory.zero

def ntReadBytes (m : Memory) (base : UInt64) (n : Nat) : List UInt64 :=
  List.ofFn (fun i : Fin n => (m (base + UInt64.ofNat i.val)).toUInt64)

def ntRead32s (m : Memory) (base : UInt64) (n : Nat) : List UInt64 :=
  List.ofFn (fun i : Fin n =>
    (m.read32 (base + UInt64.ofNat (i.val * 4))).toUInt64)

def ntRead64s (m : Memory) (base : UInt64) (n : Nat) : List UInt64 :=
  List.ofFn (fun i : Fin n =>
    m.read64 (base + UInt64.ofNat (i.val * 8)))

theorem sve_ldnt1b_sb_exec :
    let bytes : List UInt64 := [0x80, 0x7F, 0xFF, 0x01, 0x00, 0x80, 0xFE, 0x34]
    let mem := ntWriteWords 0x1010 1 bytes
    let baseZ := ntZ 32 [0x1000, 0x1001, 0x1002, 0x1003,
                          0x1004, 0x1005, 0x1006, 0x1007]
    let pAll := ntPred [0, 4, 8, 12, 16, 20, 24, 28]
    let s0 : State :=
      { pc := 0x2000, mem := mem
        sve := ntSve 256 [(2, baseZ)] 0 pAll }
    let s0 := s0.setReg (x 5) 0x10
    let rU := ntRun s0 (ntVec false false 32 8 (x 4) (x 2) (x 5) 0)
    let rS := ntRun s0 (ntVec false true 32 8 (x 4) (x 2) (x 5) 0)
    let sSel : State :=
      { pc := 0x2000, mem := mem
        sve := ntSve 256 [(2, baseZ)] 0 (ntPred [0, 4]) }
    let sSel := sSel.setReg (x 5) 0x10
    let rSel := ntRun sSel (ntVec false true 32 8 (x 4) (x 2) (x 5) 0)
    rU.pc = 0x2004 ∧
    ntLanes 32 (rU.sve.getZ (x 4)) 8 =
      [0x80, 0x7F, 0xFF, 0x01, 0x00, 0x80, 0xFE, 0x34] ∧
    ntLanes 32 (rS.sve.getZ (x 4)) 8 =
      [0xFFFFFF80, 0x7F, 0xFFFFFFFF, 0x01, 0x00,
       0xFFFFFF80, 0xFFFFFFFE, 0x34] ∧
    ntLanes 32 (rSel.sve.getZ (x 4)) 8 =
      [0xFFFFFF80, 0x7F, 0, 0, 0, 0, 0, 0] := by
  native_decide

theorem sve_ldnt1h_sh_exec :
    let vals : List UInt64 :=
      [0x1234, 0x007F, 0xFFFF, 0x8001, 0x8000, 0x1234, 0x0000, 0xFFFE]
    let mem := ntWriteWords 0x1120 2 vals
    let baseZ := ntZ 32 [0x1100, 0x1102, 0x1104, 0x1106,
                          0x1108, 0x110A, 0x110C, 0x110E]
    let s0 : State :=
      { pc := 0x2000, mem := mem
        sve := ntSve 256 [(2, baseZ)] 0
          (ntPred [0, 4, 8, 12, 16, 20, 24, 28]) }
    let s0 := s0.setReg (x 5) 0x20
    let rU := ntRun s0 (ntVec false false 32 16 (x 4) (x 2) (x 5) 0)
    let rS := ntRun s0 (ntVec false true 32 16 (x 4) (x 2) (x 5) 0)
    ntLanes 32 (rU.sve.getZ (x 4)) 8 =
      [0x00001234, 0x0000007F, 0x0000FFFF, 0x00008001,
       0x00008000, 0x00001234, 0x00000000, 0x0000FFFE] ∧
    ntLanes 32 (rS.sve.getZ (x 4)) 8 =
      [0x00001234, 0x0000007F, 0xFFFFFFFF, 0xFFFF8001,
       0xFFFF8000, 0x00001234, 0x00000000, 0xFFFFFFFE] := by
  native_decide

theorem sve_ldnt1w_exec :
    let vals : List UInt64 :=
      [0x80000001, 0x7FFFFFFF, 0xFFFFFFFF, 0x00000000,
       0x00000001, 0x12345678, 0xDEADBEEF, 0x01020304]
    let mem := ntWriteWords 0x1240 4 vals
    let baseZ := ntZ 32 [0x1200, 0x1204, 0x1208, 0x120C,
                          0x1210, 0x1214, 0x1218, 0x121C]
    let s0 : State :=
      { pc := 0x2000, mem := mem
        sve := ntSve 256 [(2, baseZ)] 0
          (ntPred [0, 4, 8, 12, 16, 20, 24, 28]) }
    let s0 := s0.setReg (x 5) 0x40
    let r := ntRun s0 (ntVec false false 32 32 (x 4) (x 2) (x 5) 0)
    r.pc = 0x2004 ∧ ntLanes 32 (r.sve.getZ (x 4)) 8 = vals := by
  native_decide

theorem sve_ldnt1d_exec :
    let vals : List UInt64 :=
      [0x0123456789ABCDEF, 0x8000000000000000,
       0xFFFFFFFFFFFFFFFF, 0x0000000000000001]
    let mem := ntWriteWords 0x1380 8 vals
    let baseZ := ntZ 64 [0x1300, 0x1308, 0x1310, 0x1318]
    let s0 : State :=
      { pc := 0x2000, mem := mem
        sve := ntSve 256 [(2, baseZ)] 0 (ntPred [0, 8, 16, 24]) }
    let s0 := s0.setReg (x 5) 0x80
    let r := ntRun s0 (ntVec false false 64 64 (x 4) (x 2) (x 5) 0)
    ntLanes 64 (r.sve.getZ (x 4)) 4 = vals := by
  native_decide

theorem sve_stnt1b_h_w_d_exec :
    let src32 := ntZ 32
      [0x11223344, 0x55667788, 0xAABBCCDD, 0x01020304,
       0x800000FF, 0x1234567F, 0xABCDEF00, 0xFFFFFFFF]
    let baseB := ntZ 32 [0x2000, 0x2001, 0x2002, 0x2003,
                          0x2004, 0x2005, 0x2006, 0x2007]
    let baseH := ntZ 32 [0x2100, 0x2102, 0x2104, 0x2106,
                          0x2108, 0x210A, 0x210C, 0x210E]
    let baseW := ntZ 32 [0x2200, 0x2204, 0x2208, 0x220C,
                          0x2210, 0x2214, 0x2218, 0x221C]
    let pAll32 := ntPred [0, 4, 8, 12, 16, 20, 24, 28]
    let sB : State :=
      { pc := 0x2000, sve := ntSve 256 [(2, baseB), (4, src32)] 0 pAll32 }
    let sB := sB.setReg (x 5) 0x10
    let rB := ntRun sB (ntVec true false 32 8 (x 4) (x 2) (x 5) 0)
    let sBSel : State :=
      { pc := 0x2000, sve := ntSve 256 [(2, baseB), (4, src32)] 0
          (ntPred [4, 12]) }
    let sBSel := sBSel.setReg (x 5) 0x10
    let rBSel := ntRun sBSel (ntVec true false 32 8 (x 4) (x 2) (x 5) 0)
    let sH : State :=
      { pc := 0x2000, sve := ntSve 256 [(2, baseH), (4, src32)] 0 pAll32 }
    let sH := sH.setReg (x 5) 0x20
    let rH := ntRun sH (ntVec true false 32 16 (x 4) (x 2) (x 5) 0)
    let sW : State :=
      { pc := 0x2000, sve := ntSve 256 [(2, baseW), (4, src32)] 0 pAll32 }
    let sW := sW.setReg (x 5) 0x40
    let rW := ntRun sW (ntVec true false 32 32 (x 4) (x 2) (x 5) 0)
    let src64 := ntZ 64
      [0x1111222233334444, 0x5555666677778888,
       0x9999AAAABBBBCCCC, 0xDDDDEEEEFFFF0000]
    let baseD := ntZ 64 [0x2300, 0x2308, 0x2310, 0x2318]
    let sD : State :=
      { pc := 0x2000, sve := ntSve 256 [(2, baseD), (4, src64)] 0
          (ntPred [0, 8, 16, 24]) }
    let sD := sD.setReg (x 5) 0x80
    let rD := ntRun sD (ntVec true false 64 64 (x 4) (x 2) (x 5) 0)
    rB.pc = 0x2004 ∧
    ntReadBytes rB.mem 0x2010 8 =
      [0x44, 0x88, 0xDD, 0x04, 0xFF, 0x7F, 0x00, 0xFF] ∧
    ntReadBytes rBSel.mem 0x2010 8 =
      [0x00, 0x88, 0x00, 0x04, 0x00, 0x00, 0x00, 0x00] ∧
    ntReadBytes rH.mem 0x2120 16 =
      [0x44, 0x33, 0x88, 0x77, 0xDD, 0xCC, 0x04, 0x03,
       0xFF, 0x00, 0x7F, 0x56, 0x00, 0xEF, 0xFF, 0xFF] ∧
    ntRead32s rW.mem 0x2240 8 =
      [0x11223344, 0x55667788, 0xAABBCCDD, 0x01020304,
       0x800000FF, 0x1234567F, 0xABCDEF00, 0xFFFFFFFF] ∧
    ntRead64s rD.mem 0x2380 4 =
      [0x1111222233334444, 0x5555666677778888,
       0x9999AAAABBBBCCCC, 0xDDDDEEEEFFFF0000] := by
  native_decide

def ntSystemState (sm : Bool) (cpacr : UInt64) : MachineState :=
  { cpu := { sme := { sm := sm } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100 } }

theorem sve_nt_vec_access_checks :
    let ld := .smeZtOp (.sveContigNtVec false true 32 8 (x 0) (x 2) (x 5) 0)
    let st := .smeZtOp (.sveContigNtVec true false 32 8 (x 0) (x 2) (x 5) 0)
    sveMiscNonStreaming? ld = some true ∧
    sveMiscNonStreaming? st = some true ∧
    accessTrapOfMisc? (ntSystemState false 0x03330000) ld = none ∧
    accessTrapOfMisc? (ntSystemState false 0x03330000) st = none ∧
    accessTrapOfMisc? (ntSystemState false 0) ld =
      some { kind := .sveAccess, target := .el1 } ∧
    accessTrapOfMisc? (ntSystemState false 0) st =
      some { kind := .sveAccess, target := .el1 } ∧
    accessTrapOfMisc? (ntSystemState true 0) ld =
      some { kind := .sme .accessTrap, target := .el1 } ∧
    accessTrapOfMisc? (ntSystemState true 0x03330000) st =
      some { kind := .sme .streaming, target := .el1 } := by
  native_decide
