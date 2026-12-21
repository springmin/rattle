-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME/SME2 integer outer-product accumulate/subtract: SMOPA/UMOPA/SUMOPA/
    USMOPA and SMOPS/UMOPS/SUMOPS/USMOPS for 32-bit and 64-bit ZA tiles,
    plus bitwise XNOR-popcount BMOPA/BMOPS. -/

def moMopaInstr (signed1 signed2 isSub : Bool) (srcBits bits tile : UInt32)
    (pg1 pg2 : UInt32) (zn zm : Reg) : Instr :=
  .vFp (.misc (.smeMopa signed1 signed2 isSub srcBits bits tile
    pg1 pg2 zn zm))

def moBmopInstr (isSub : Bool) (tile : UInt32) (pg1 pg2 : UInt32)
    (zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.bmop isSub tile pg1 pg2 zn zm)))

def moEncodingSamples : List (Instr × UInt32) :=
  [ (moMopaInstr true true false 8 32 1 2 3 (x 4) (x 5), 0xA0856881)
  , (moMopaInstr true true true 8 32 2 4 5 (x 6) (x 7), 0xA087B0D2)
  , (moMopaInstr true false true 8 32 0 1 2 (x 8) (x 9), 0xA0A94510)
  , (moMopaInstr false true true 8 32 3 6 7 (x 10) (x 11), 0xA18BF953)
  , (moMopaInstr false false false 16 32 1 0 1 (x 12) (x 13), 0xA1AD2189)
  , (moMopaInstr true true true 16 32 2 3 4 (x 14) (x 15), 0xA08F8DDA)
  , (moMopaInstr true true false 16 64 5 2 6 (x 16) (x 20), 0xA0D4CA05)
  , (moMopaInstr true true true 16 64 7 1 3 (x 24) (x 28), 0xA0DC6717)
  , (moMopaInstr false true true 16 64 3 5 2 (x 0) (x 31), 0xA1DF5413)
  , (moBmopInstr false 2 3 4 (x 5) (x 6), 0x80868CAA)
  , (moBmopInstr true 1 5 2 (x 31) (x 17), 0x809157F9)
  ]

theorem sme_mopa_bmop_encodings :
    moEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (moMopaInstr false false true 16 64 6 4 2 (x 8) (x 12))) =
      some (moMopaInstr false false true 16 64 6 4 2 (x 8) (x 12)) ∧
    decode? (encode (moBmopInstr true 3 7 6 (x 20) (x 21))) =
      some (moBmopInstr true 3 7 6 (x 20) (x 21)) ∧
    -- invalid size/source combinations
    encode (moMopaInstr true true false 8 64 0 0 0 (x 0) (x 0)) = 0 ∧
    encode (moMopaInstr true true false 16 16 0 0 0 (x 0) (x 0)) = 0 ∧
    encode (moMopaInstr true true false 32 32 0 0 0 (x 0) (x 0)) = 0 := by
  decide +kernel

def moZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def moPred (bits : List Nat) : PReg :=
  bits.foldl (fun p i => p.setBit i) PReg.zero

def moPredAll : PReg := { w0 := 0xFFFFFFFFFFFFFFFF, w1 := 0xFFFFFFFFFFFFFFFF }

def moSetCells (sme : SmeState) (bits tile : Nat)
    (cells : List (Nat × Nat × UInt64)) : SmeState :=
  cells.foldl (fun acc rc =>
    match rc with
    | (r, c, v) => smeSetTileElemE acc bits tile r c v) sme

def moZ4Bytes : ZReg :=
  moZVec 8 [1, 1, 1, 1, 0xFF, 0xFF, 0xFF, 0xFF,
            3, 3, 3, 3, 0x80, 0x80, 0x80, 0x80]

def moZ5Bytes : ZReg :=
  moZVec 8 [1, 1, 1, 1, 0xFF, 0xFF, 0xFF, 0xFF,
            3, 3, 3, 3, 0x80, 0x80, 0x80, 0x80]

theorem sme_mopa_4way_8bit_semantics :
    let old := moSetCells { sm := true, zaActive := true } 32 1
      [(0, 0, 10), (1, 2, 0x20)]
    let zero : SmeState := { sm := true, zaActive := true }
    let all := moPredAll
    let ssAdd := smeMopa true true false 8 32 128 1 all all moZ4Bytes moZ5Bytes old
    let ssSub := smeMopa true true true 8 32 128 1 all all moZ4Bytes moZ5Bytes old
    let su := smeMopa true false false 8 32 128 1 all all moZ4Bytes moZ5Bytes zero
    let us := smeMopa false true false 8 32 128 1 all all moZ4Bytes moZ5Bytes zero
    let uu := smeMopa false false false 8 32 128 1 all all moZ4Bytes moZ5Bytes zero
    smeGetTileElemE ssAdd 32 1 0 0 = 0x0000000E ∧
    smeGetTileElemE ssAdd 32 1 1 2 = 0x00000014 ∧
    smeGetTileElemE ssAdd 32 1 3 3 = 0x00010000 ∧
    smeGetTileElemE ssSub 32 1 0 0 = 0x00000006 ∧
    smeGetTileElemE ssSub 32 1 1 2 = 0x0000002C ∧
    smeGetTileElemE ssSub 32 1 3 3 = 0xFFFF0000 ∧
    smeGetTileElemE su 32 1 1 1 = 0xFFFFFC04 ∧
    smeGetTileElemE su 32 1 3 3 = 0xFFFF0000 ∧
    smeGetTileElemE us 32 1 1 1 = 0xFFFFFC04 ∧
    smeGetTileElemE us 32 1 1 2 = 0x00000BF4 ∧
    smeGetTileElemE us 32 1 3 3 = 0xFFFF0000 ∧
    smeGetTileElemE uu 32 1 1 1 = 0x0003F804 ∧
    smeGetTileElemE uu 32 1 3 3 = 0x00010000 := by
  native_decide

theorem sme_mopa_predicate_semantics :
    let zero : SmeState := { sm := true, zaActive := true }
    let pRow0K0 := moPred [0]
    let pCol0AllK := moPred [0, 1, 2, 3]
    let r := smeMopa true true false 8 32 128 1
      pRow0K0 pCol0AllK moZ4Bytes moZ5Bytes zero
    smeGetTileElemE r 32 1 0 0 = 1 ∧
    smeGetTileElemE r 32 1 0 1 = 0 ∧
    smeGetTileElemE r 32 1 1 0 = 0 ∧
    smeGetTileElemE r 32 1 2 2 = 0 := by
  native_decide

def moZ2HalfA : ZReg :=
  moZVec 16 [0x0001, 0x0001, 0xFFFF, 0xFFFF,
             0x7FFF, 0x7FFF, 0x8000, 0x8000]

def moZ2HalfB : ZReg :=
  moZVec 16 [0x0002, 0x0002, 0xFFFF, 0xFFFF,
             0x8000, 0x8000, 0x7FFF, 0x7FFF]

theorem sme_mopa_2way_16bit_semantics :
    let old := moSetCells { sm := true, zaActive := true } 32 2
      [(0, 0, 10)]
    let zero : SmeState := { sm := true, zaActive := true }
    let all := moPredAll
    let ssAdd := smeMopa true true false 16 32 128 2 all all moZ2HalfA moZ2HalfB old
    let ssSub := smeMopa true true true 16 32 128 2 all all moZ2HalfA moZ2HalfB old
    let uu := smeMopa false false false 16 32 128 2 all all moZ2HalfA moZ2HalfB zero
    let su := smeMopa true false false 16 32 128 2 all all moZ2HalfA moZ2HalfB zero
    let us := smeMopa false true false 16 32 128 2 all all moZ2HalfA moZ2HalfB zero
    smeGetTileElemE ssAdd 32 2 0 0 = 0x0000000E ∧
    smeGetTileElemE ssAdd 32 2 1 1 = 0x00000002 ∧
    smeGetTileElemE ssAdd 32 2 2 2 = 0x80010000 ∧
    smeGetTileElemE ssAdd 32 2 1 2 = 0x00010000 ∧
    smeGetTileElemE ssSub 32 2 0 0 = 0x00000006 ∧
    smeGetTileElemE ssSub 32 2 2 2 = 0x7FFF0000 ∧
    smeGetTileElemE uu 32 2 1 1 = 0xFFFC0002 ∧
    smeGetTileElemE uu 32 2 2 2 = 0x7FFF0000 ∧
    smeGetTileElemE uu 32 2 1 2 = 0xFFFF0000 ∧
    smeGetTileElemE su 32 2 1 1 = 0xFFFE0002 ∧
    smeGetTileElemE su 32 2 2 2 = 0x7FFF0000 ∧
    smeGetTileElemE su 32 2 1 2 = 0xFFFF0000 ∧
    smeGetTileElemE us 32 2 1 1 = 0xFFFE0002 ∧
    smeGetTileElemE us 32 2 2 2 = 0x80010000 ∧
    smeGetTileElemE us 32 2 1 2 = 0x00010000 := by
  native_decide

def moZ4HalfA : ZReg :=
  moZVec 16 [0x0001, 0x0001, 0x0001, 0x0001,
             0xFFFF, 0xFFFF, 0xFFFF, 0xFFFF]

def moZ4HalfB : ZReg :=
  moZVec 16 [0x0002, 0x0002, 0x0002, 0x0002,
             0x8000, 0x8000, 0x8000, 0x8000]

theorem sme_mopa_64bit_semantics :
    let old := moSetCells { sm := true, zaActive := true } 64 3
      [(0, 0, 0x10)]
    let zero : SmeState := { sm := true, zaActive := true }
    let all := moPredAll
    let ssAdd := smeMopa true true false 16 64 128 3 all all moZ4HalfA moZ4HalfB old
    let ssSub := smeMopa true true true 16 64 128 3 all all moZ4HalfA moZ4HalfB old
    let su := smeMopa true false false 16 64 128 3 all all moZ4HalfA moZ4HalfB zero
    let us := smeMopa false true false 16 64 128 3 all all moZ4HalfA moZ4HalfB zero
    let uu := smeMopa false false false 16 64 128 3 all all moZ4HalfA moZ4HalfB zero
    smeGetTileElemE ssAdd 64 3 0 0 = 0x0000000000000018 ∧
    smeGetTileElemE ssAdd 64 3 0 1 = 0xFFFFFFFFFFFE0000 ∧
    smeGetTileElemE ssAdd 64 3 1 0 = 0xFFFFFFFFFFFFFFF8 ∧
    smeGetTileElemE ssAdd 64 3 1 1 = 0x0000000000020000 ∧
    smeGetTileElemE ssSub 64 3 0 0 = 0x0000000000000008 ∧
    smeGetTileElemE ssSub 64 3 0 1 = 0x0000000000020000 ∧
    smeGetTileElemE ssSub 64 3 1 0 = 0x0000000000000008 ∧
    smeGetTileElemE ssSub 64 3 1 1 = 0xFFFFFFFFFFFE0000 ∧
    smeGetTileElemE su 64 3 1 1 = 0xFFFFFFFFFFFE0000 ∧
    smeGetTileElemE us 64 3 1 0 = 0x000000000007FFF8 ∧
    smeGetTileElemE us 64 3 1 1 = 0xFFFFFFFE00020000 ∧
    smeGetTileElemE uu 64 3 1 1 = 0x00000001FFFE0000 := by
  native_decide

def moZ4Lanes : ZReg :=
  moZVec 32 [0x00000000, 0xFFFFFFFF, 0xFFFFFFFE, 0xAAAAAAAA]

def moZ5Lanes : ZReg :=
  moZVec 32 [0x00000000, 0xFFFFFFFF, 0xFFFFFFFF, 0x55555555]

theorem sme_bmopa_semantics :
    let old := moSetCells { sm := true, zaActive := true } 32 2
      [(0, 0, 10), (2, 2, 100)]
    let zero : SmeState := { sm := true, zaActive := true }
    let all := moPredAll
    let add := smeBmopa false 128 2 all all moZ4Lanes moZ5Lanes old
    let sub := smeBmopa true 128 2 all all moZ4Lanes moZ5Lanes old
    let pRow0 := moPred [0]
    let pAllCols := moPred [0, 4, 8, 12]
    let pred := smeBmopa false 128 2 pRow0 pAllCols moZ4Lanes moZ5Lanes zero
    smeGetTileElemE add 32 2 0 0 = 42 ∧
    smeGetTileElemE add 32 2 0 1 = 0 ∧
    smeGetTileElemE add 32 2 0 3 = 16 ∧
    smeGetTileElemE add 32 2 1 1 = 32 ∧
    smeGetTileElemE add 32 2 1 2 = 32 ∧
    smeGetTileElemE add 32 2 2 2 = 131 ∧
    smeGetTileElemE add 32 2 3 3 = 0 ∧
    smeGetTileElemE sub 32 2 0 0 = 0xFFFFFFEA ∧
    smeGetTileElemE sub 32 2 0 3 = 0xFFFFFFF0 ∧
    smeGetTileElemE sub 32 2 1 2 = 0xFFFFFFE0 ∧
    smeGetTileElemE sub 32 2 2 2 = 69 ∧
    smeGetTileElemE sub 32 2 3 3 = 0 ∧
    smeGetTileElemE pred 32 2 0 0 = 32 ∧
    smeGetTileElemE pred 32 2 0 3 = 16 ∧
    smeGetTileElemE pred 32 2 1 1 = 0 ∧
    smeGetTileElemE pred 32 2 2 2 = 0 := by
  native_decide

def moSve (vl : Nat) (p1 p2 : PReg) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val
    p := fun i => if i.val = 0 then p1
                  else if i.val = 1 then p2 else PReg.zero }

def moRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_mopa_bmop_exec_semantics :
    let sve := moSve 128 moPredAll moPredAll (fun r =>
      match r with
      | 4 => moZ4Bytes
      | 5 => moZ5Bytes
      | _ => ZReg.zero)
    let sme0 : SmeState := { sm := true, zaActive := true }
    let s0 : State := { pc := 0x2000, sve := sve, sme := sme0 }
    let rm := moRun s0 (moMopaInstr true true false 8 32 1 0 1 (x 4) (x 5))
    let sveB := moSve 128 moPredAll moPredAll (fun r =>
      match r with
      | 4 => moZ4Lanes
      | 5 => moZ5Lanes
      | _ => ZReg.zero)
    let rb := moRun { pc := 0x3000, sve := sveB, sme := sme0 }
      (moBmopInstr false 2 0 1 (x 4) (x 5))
    rm.pc = 0x2004 ∧
    smeGetTileElemE rm.sme 32 1 0 0 = 0x00000004 ∧
    smeGetTileElemE rm.sme 32 1 1 2 = 0xFFFFFFF4 ∧
    smeGetTileElemE rm.sme 32 1 3 3 = 0x00010000 ∧
    rb.pc = 0x3004 ∧
    smeGetTileElemE rb.sme 32 2 0 0 = 32 ∧
    smeGetTileElemE rb.sme 32 2 0 3 = 16 ∧
    smeGetTileElemE rb.sme 32 2 1 1 = 32 := by
  native_decide

def moSystemState (sm za : Bool) (cpacr : UInt64) : MachineState :=
  { cpu := { sme := { sm := sm, zaActive := za } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100,
             smcrEl1 := 1, smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem sme_mopa_bmop_system_access :
    let opM := .smeMopa true true true 16 64 3 4 5 (x 8) (x 12)
    let opB := .smeZtOp (.bmop true 2 3 4 (x 5) (x 6))
    accessTrapOfMisc? (moSystemState false true 0x03330000) opM =
      some { kind := .sme .notStreaming, target := .el1 } ∧
    accessTrapOfMisc? (moSystemState true false 0x03330000) opM =
      some { kind := .sme .inactiveZA, target := .el1 } ∧
    accessTrapOfMisc? (moSystemState true true 0) opM =
      some { kind := .sme .accessTrap, target := .el1 } ∧
    accessTrapOfMisc? (moSystemState true true 0x03330000) opM = none ∧
    accessTrapOfMisc? (moSystemState false true 0x03330000) opB =
      some { kind := .sme .notStreaming, target := .el1 } ∧
    accessTrapOfMisc? (moSystemState true false 0x03330000) opB =
      some { kind := .sme .inactiveZA, target := .el1 } ∧
    accessTrapOfMisc? (moSystemState true true 0) opB =
      some { kind := .sme .accessTrap, target := .el1 } ∧
    accessTrapOfMisc? (moSystemState true true 0x03330000) opB = none := by
  native_decide
