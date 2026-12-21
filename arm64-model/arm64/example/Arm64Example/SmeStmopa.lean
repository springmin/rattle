-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 integer sparse TMOPA instructions STMOPA/UTMOPA/SUTMOPA/USTMOPA
    with 8-bit 4-way and 16-bit 2-way source elements. -/

def smInstr (kind : SmeStmopaKind) (srcBits : UInt32) (zn zm zk : Reg)
    (index da : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.stmopa kind srcBits zn zm zk index da)))

def smEncodingSamples : List (Instr × UInt32) :=
  [ (smInstr .stmopa 8 (x 0) (x 4) (x 20) 0 0, 0x80448000)
  , (smInstr .stmopa 16 (x 0) (x 4) (x 20) 0 0, 0x80448008)
  , (smInstr .utmopa 8 (x 0) (x 4) (x 20) 0 0, 0x81648000)
  , (smInstr .utmopa 16 (x 0) (x 4) (x 20) 0 0, 0x81448008)
  , (smInstr .sutmopa 8 (x 0) (x 4) (x 20) 0 0, 0x80648000)
  , (smInstr .ustmopa 8 (x 0) (x 4) (x 20) 0 0, 0x81448000)
  , (smInstr .stmopa 8 (x 30) (x 31) (x 31) 3 3, 0x805F9FF3)
  , (smInstr .utmopa 16 (x 30) (x 31) (x 31) 3 3, 0x815F9FFB)
  , (smInstr .sutmopa 8 (x 2) (x 15) (x 28) 1 2, 0x806F9052)
  , (smInstr .ustmopa 8 (x 28) (x 21) (x 29) 2 1, 0x815597A1)
  ]

theorem sme_stmopa_encodings :
    smEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (smInstr .stmopa 16 (x 14) (x 7) (x 23) 2 1)) =
      some (smInstr .stmopa 16 (x 14) (x 7) (x 23) 2 1) := by
  decide +kernel

def smZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def smSveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

def smSetTiles (sme : SmeState) (esize : Nat)
    : List (Nat × Nat × Nat × UInt64) → SmeState
  | [] => sme
  | (tile, r, c, v) :: rest =>
      smSetTiles (smeSetTileElemE sme esize tile r c v) esize rest

theorem sme_stmopa_semantics_8bit :
    let sve : SveState :=
      smSveFrom 128 (fun r =>
        match r with
        | 0 => smZVec 8 [1, 2, 3, 4, 5, 6, 7, 8]
        | 1 => smZVec 8 [10, 20, 30, 40, 50, 60, 70, 80]
        | 4 => smZVec 8 (List.replicate 16 1)
        | 20 => smZVec 8 [0x51, 0xF0, 0, 0, 0, 0, 0, 0]
        | 21 => smZVec 8 [0x11, 0, 0, 0, 0, 0, 0, 0]
        | _ => ZReg.zero)
    let old := smSetTiles { sm := true, zaActive := true } 32
      [(0, 0, 0, 100), (1, 0, 0, 5)]
    -- byte0 = 0x95: low nibble 0101 selects r=0 e=0,e=2 (lanes 1,3)
    -- high nibble 1001 selects r=1 e=0,e=3 (lanes 10,40)
    let sve2 : SveState :=
      smSveFrom 128 (fun r =>
        match r with
        | 0 => smZVec 8 [1, 2, 3, 4, 5, 6, 7, 8]
        | 1 => smZVec 8 [10, 20, 30, 40, 50, 60, 70, 80]
        | 4 => smZVec 8 (List.replicate 16 1)
        | 20 => smZVec 8 [0x95, 0, 0, 0, 0, 0, 0, 0]
        | _ => ZReg.zero)
    let c := smeStmopaState .stmopa 8 128 0 4 20 0 0 sve2 old
    -- erow=[1,3,10,40] dot [1,1,1,1] = 54, old 100 -> 154; tile1 5->59
    -- control selects at most two per half, zero control leaves tile unchanged
    let sve3 : SveState :=
      smSveFrom 128 (fun r =>
        match r with
        | _ => ZReg.zero)
    let z := smeStmopaState .stmopa 8 128 0 4 20 0 0 sve3 old
    smeGetTileElemE c 32 0 0 0 = 154 ∧
    smeGetTileElemE c 32 1 0 0 = 5 ∧
    smeGetTileElemE c 32 0 0 1 = 0 ∧
    smeGetTileElemE z 32 0 0 0 = 100 := by
  native_decide

theorem sme_stmopa_semantics_signed_unsigned :
    let mkSve (a0 b0 c0 : UInt64) : SveState :=
      smSveFrom 128 (fun r =>
        match r with
        | 0 => smZVec 8 [a0, 0, 0, 0, 0, 0, 0, 0]
        | 1 => smZVec 8 [b0, 0, 0, 0, 0, 0, 0, 0]
        | 4 => smZVec 8 [c0, 0, 0, 0, 0, 0, 0, 0]
        | 20 => smZVec 8 [0x01, 0, 0, 0, 0, 0, 0, 0]
        | _ => ZReg.zero)
    let zero : SmeState := { sm := true, zaActive := true }
    let s1 := mkSve 0xFF 0 0xFF
    let ss := smeStmopaState .stmopa 8 128 0 4 20 0 0 s1 zero
    let uu := smeStmopaState .utmopa 8 128 0 4 20 0 0 s1 zero
    let su := smeStmopaState .sutmopa 8 128 0 4 20 0 0 s1 zero
    let us := smeStmopaState .ustmopa 8 128 0 4 20 0 0 s1 zero
    let s2 := mkSve 2 0 0xFF
    let su2 := smeStmopaState .sutmopa 8 128 0 4 20 0 0 s2 zero
    let us2 := smeStmopaState .ustmopa 8 128 0 4 20 0 0 s2 zero
    -- (-1)*(-1)=1 ; 255*255=65025 ; (-1)*255=-255 ; 255*(-1)=-255
    -- 2*255=510 ; 2*(-1)=-2
    smeGetTileElemE ss 32 0 0 0 = 1 ∧
    smeGetTileElemE uu 32 0 0 0 = 65025 ∧
    smeGetTileElemE su 32 0 0 0 = 0xFFFFFF01 ∧
    smeGetTileElemE us 32 0 0 0 = 0xFFFFFF01 ∧
    smeGetTileElemE su2 32 0 0 0 = 510 ∧
    smeGetTileElemE us2 32 0 0 0 = 0xFFFFFFFE := by
  native_decide

theorem sme_stmopa_semantics_16bit_and_index :
    let sve : SveState :=
      smSveFrom 128 (fun r =>
        match r with
        | 0 => smZVec 16 [2, 3, 7, 9, 11, 13, 17, 19]
        | 1 => smZVec 16 [5, 7, 21, 23, 27, 29, 31, 33]
        | 4 => smZVec 16 [10, 0, 5, 1, 10, 0, 5, 1]
        | 20 => smZVec 16 [0x0003, 0x0050, 0x0003, 0x0050,
                           0x0003, 0x0050, 0x0003, 0x0050]
        | _ => ZReg.zero)
    let old := smSetTiles { sm := true, zaActive := true } 32
      [(2, 0, 0, 100)]
    let r0 := smeStmopaState .stmopa 16 128 0 4 20 0 2 sve old
    let r1 := smeStmopaState .stmopa 16 128 0 4 20 1 2 sve old
    -- index 2: ctrl segment bits 32..47 -> word2 = 0x0003 (bits 0,1 set)
    -- row0 col0: erow=[2,3], ecol=[10,0] -> 20, + old 100 = 120
    -- row0 col1: ctrl bits 4..7 from word2 high byte 0 -> no selection -> 100
    -- For r1 (index 1): segment bits 16..31 -> word1 = 0x0050 = bits 4 and 6 set
    -- bits for col1 r0 e0/e1 are offsets 4,5; bits 4 set, 5 clear -> erow0=2
    -- r1 offsets 6,7: bit6 set -> erow1 from Z1 word 2*row+0 = 5
    -- row0 col1: erow=[2,5], ecol=[5,1] -> 10+5=15 -> +100 = 115
    -- col0 of r1: bits 0..3 from word1 low byte 0 -> unchanged 100
    smeGetTileElemE r0 32 2 0 0 = 120 ∧
    smeGetTileElemE r0 32 2 0 1 = 0 ∧
    smeGetTileElemE r1 32 2 0 0 = 100 ∧
    smeGetTileElemE r1 32 2 0 1 = 15 := by
  native_decide

def smRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_stmopa_exec_semantics :
    let sve : SveState :=
      smSveFrom 128 (fun r =>
        match r with
        | 0 => smZVec 8 [3, 0, 0, 0, 0, 0, 0, 0]
        | 1 => smZVec 8 [0, 0, 0, 0, 0, 0, 0, 0]
        | 4 => smZVec 8 [7, 0, 0, 0, 0, 0, 0, 0]
        | 20 => smZVec 8 [0x01, 0, 0, 0, 0, 0, 0, 0]
        | _ => ZReg.zero)
    let sme := smSetTiles { sm := true, zaActive := true } 32
      [(0, 1, 2, 10)]
    let s : State := { pc := 0x2000, sve := sve, sme := sme }
    let r := smRun s (smInstr .stmopa 8 (x 0) (x 4) (x 20) 0 0)
    r.pc = 0x2004 ∧ r.sve.vl = 128 ∧
    smeGetTileElemE r.sme 32 0 0 0 = 21 ∧
    smeGetTileElemE r.sme 32 0 1 2 = 10 := by
  native_decide

def smSystemState (vl : Nat) (sve : SveState) (sme : SmeState)
    (sm za : Bool) (cpacr smcr : UInt64) (ins : Instr) : MachineState :=
  { cpu := { pc := 0x2000
             mem := Memory.zero.write32 0x2000 (encode ins)
             sve := { sve with vl := vl }
             sme := { sme with sm := sm, zaActive := za } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100, smcrEl1 := smcr,
             smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def smSystemRun (m : MachineState) : MachineState :=
  match stepSystem m with
  | .running m' => m'
  | _ => {}

theorem sme_stmopa_system_access_and_exec :
    let ins := smInstr .stmopa 8 (x 0) (x 4) (x 20) 0 0
    let sve : SveState :=
      smSveFrom 512 (fun r =>
        match r with
        | 0 => smZVec 8 (List.replicate 64 1)
        | 1 => smZVec 8 (List.replicate 64 1)
        | 4 => smZVec 8 (List.replicate 64 1)
        | 20 => smZVec 8 (List.replicate 64 0xFF)
        | _ => ZReg.zero)
    let sme : SmeState := { sm := true, zaActive := true }
    let notSm := smSystemRun (smSystemState 512 sve sme
      false true 0x03330000 0xC000000F ins)
    let inactiveZa := smSystemRun (smSystemState 512 sve sme
      true false 0x03330000 0xC000000F ins)
    let cpacrOff := smSystemRun (smSystemState 512 sve sme
      true true 0 0xC000000F ins)
    let allow := smSystemRun (smSystemState 512 sve sme
      true true 0x03330000 (smcrEzt0Bit ||| smcrFa64Bit ||| 1) ins)
    notSm.sys.currentEl = .el1 ∧ notSm.cpu.pc = 0x400000 ∧
    notSm.sys.esrEl1 = esrForSmeAccessTrap .notStreaming ∧
    inactiveZa.sys.esrEl1 = esrForSmeAccessTrap .inactiveZA ∧
    cpacrOff.sys.esrEl1 = esrForSmeAccessTrap .accessTrap ∧
    allow.sys.currentEl = .el1 ∧ allow.cpu.pc = 0x2004 ∧
    allow.cpu.sve.vl = 512 ∧
    smeGetTileElemE allow.cpu.sme 32 0 0 0 = 4 ∧
    smeGetTileElemE allow.cpu.sme 32 0 7 7 = 4 ∧
    smeGetTileElemE allow.cpu.sme 32 0 8 0 = 0 := by
  native_decide
