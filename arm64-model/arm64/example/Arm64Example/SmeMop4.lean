-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 MOP4 integer outer-product instructions SMOP4A/SMOP4S/UMOP4A/
    UMOP4S for 32-bit non-widening/widening and 64-bit non-widening. -/

def zmInstr (kind : SmeMop4Kind) (bits srcBits nreg mreg : UInt32)
    (zn zm : Reg) (da : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.mop4 kind bits srcBits nreg mreg zn zm da)))

def zmEncodingSamples : List (Instr × UInt32) :=
  [ (zmInstr .smop4a 32 8 1 1 (x 0) (x 16) 0, 0x80008000)
  , (zmInstr .smop4s 32 8 1 1 (x 0) (x 16) 0, 0x80008010)
  , (zmInstr .umop4a 32 8 1 1 (x 0) (x 16) 0, 0x81208000)
  , (zmInstr .umop4s 32 8 1 1 (x 0) (x 16) 0, 0x81208010)
  , (zmInstr .smop4a 32 8 2 2 (x 6) (x 22) 3, 0x801682C3)
  , (zmInstr .smop4s 32 8 2 2 (x 6) (x 22) 3, 0x801682D3)
  , (zmInstr .umop4a 32 8 2 2 (x 6) (x 22) 3, 0x813682C3)
  , (zmInstr .umop4s 32 8 2 2 (x 6) (x 22) 3, 0x813682D3)
  , (zmInstr .smop4a 32 16 2 2 (x 6) (x 22) 2, 0x801682CA)
  , (zmInstr .smop4s 32 16 2 2 (x 6) (x 22) 2, 0x801682DA)
  , (zmInstr .umop4a 32 16 2 2 (x 6) (x 22) 2, 0x811682CA)
  , (zmInstr .umop4s 32 16 2 2 (x 6) (x 22) 2, 0x811682DA)
  , (zmInstr .smop4a 64 16 2 2 (x 6) (x 22) 5, 0xA0D602CD)
  , (zmInstr .umop4s 64 16 2 2 (x 6) (x 22) 5, 0xA1F602DD)
  ]

theorem sme_mop4_encodings :
    zmEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (zmInstr .smop4a 64 16 2 2 (x 14) (x 30) 7)) =
      some (zmInstr .smop4a 64 16 2 2 (x 14) (x 30) 7) ∧
    decode? (encode (zmInstr .umop4s 32 8 1 2 (x 12) (x 16) 3)) =
      some (zmInstr .umop4s 32 8 1 2 (x 12) (x 16) 3) ∧
    decode? (encode (zmInstr .smop4s 32 16 2 1 (x 10) (x 26) 1)) =
      some (zmInstr .smop4s 32 16 2 1 (x 10) (x 26) 1) := by
  decide +kernel

def zmZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def zmSveFrom (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

def zmSetTiles (sme : SmeState) (esize : Nat)
    : List (Nat × Nat × Nat × UInt64) → SmeState
  | [] => sme
  | (tile, r, c, v) :: rest =>
      zmSetTiles (smeSetTileElemE sme esize tile r c v) esize rest

theorem sme_mop4_semantics_32 :
    let sveSrc : SveState :=
      zmSveFrom 128 (fun r =>
        match r with
        | 0 => zmZVec 8 [1,1,1,1, 2,2,2,2, 3,3,3,3, 4,4,4,4]
        | 16 => zmZVec 8 [1,1,1,1, 2,2,2,2, 3,3,3,3, 4,4,4,4]
        | 20 => zmZVec 8 (List.replicate 16 0xFF)
        | 21 => zmZVec 8 (List.replicate 16 2)
        | _ => ZReg.zero)
    let oldSme :=
      zmSetTiles { sm := true, zaActive := true } 32
        [(0, 0, 0, 100), (0, 3, 3, 100)]
    let a := smeMop4State .smop4a 32 8 1 1 128 0 16 0 sveSrc oldSme
    let s := smeMop4State .smop4s 32 8 1 1 128 0 16 0 sveSrc oldSme
    let u := smeMop4State .umop4a 32 8 1 1 128 20 21 0 sveSrc
      { sm := true, zaActive := true }
    let sg := smeMop4State .smop4a 32 8 1 1 128 20 21 1 sveSrc
      { sm := true, zaActive := true }
    smeGetTileElemE a 32 0 0 0 = 104 ∧
    smeGetTileElemE a 32 0 0 1 = 8 ∧
    smeGetTileElemE a 32 0 2 1 = 24 ∧
    smeGetTileElemE a 32 0 3 3 = 164 ∧
    smeGetTileElemE s 32 0 0 0 = 96 ∧
    smeGetTileElemE s 32 0 3 3 = 36 ∧
    smeGetTileElemE u 32 0 0 0 = 2040 ∧
    smeGetTileElemE u 32 0 3 3 = 2040 ∧
    smeGetTileElemE sg 32 1 0 0 = 0xFFFFFFF8 ∧
    smeGetTileElemE sg 32 0 0 0 = 0 := by
  native_decide

theorem sme_mop4_semantics_widening_and_64 :
    let sveW : SveState :=
      zmSveFrom 128 (fun r =>
        match r with
        | 0 => zmZVec 16 (List.replicate 8 1)
        | 1 => zmZVec 16 (List.replicate 8 2)
        | 16 => zmZVec 16 (List.replicate 8 3)
        | 17 => zmZVec 16 (List.replicate 8 4)
        | _ => ZReg.zero)
    let w := smeMop4State .smop4a 32 16 2 2 128 0 16 2 sveW
      { sm := true, zaActive := true }
    let sveD : SveState :=
      zmSveFrom 128 (fun r =>
        match r with
        | 0 => zmZVec 16 (List.replicate 8 1)
        | 16 => zmZVec 16 (List.replicate 8 2)
        | _ => ZReg.zero)
    let d := smeMop4State .smop4a 64 16 1 1 128 0 16 5 sveD
      { sm := true, zaActive := true }
    smeGetTileElemE w 32 2 0 0 = 6 ∧
    smeGetTileElemE w 32 2 0 2 = 12 ∧
    smeGetTileElemE w 32 2 2 0 = 8 ∧
    smeGetTileElemE w 32 2 3 3 = 16 ∧
    smeGetTileElemE d 64 5 0 0 = 8 ∧
    smeGetTileElemE d 64 5 1 1 = 8 ∧
    smeGetTileElemE d 64 4 0 0 = 0 := by
  native_decide

def zmRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_mop4_exec_semantics :
    let sve : SveState :=
      zmSveFrom 128 (fun r =>
        match r with
        | 0 => zmZVec 8 [1,1,1,1, 2,2,2,2, 3,3,3,3, 4,4,4,4]
        | 16 => zmZVec 8 [1,1,1,1, 2,2,2,2, 3,3,3,3, 4,4,4,4]
        | _ => ZReg.zero)
    let sme := zmSetTiles { sm := true, zaActive := true } 32
      [(0, 0, 0, 100)]
    let s : State :=
      { pc := 0x2000, sve := sve, sme := sme }
    let r := zmRun s (zmInstr .smop4a 32 8 1 1 (x 0) (x 16) 0)
    r.pc = 0x2004 ∧ r.sve.vl = 128 ∧
    smeGetTileElemE r.sme 32 0 0 0 = 104 ∧
    smeGetTileElemE r.sme 32 0 2 3 = 48 := by
  native_decide

def zmSystemState (vl : Nat) (sve : SveState) (sme : SmeState)
    (sm za : Bool) (cpacr smcr : UInt64) (ins : Instr) : MachineState :=
  { cpu := { pc := 0x2000
             mem := Memory.zero.write32 0x2000 (encode ins)
             sve := { sve with vl := vl }
             sme := { sme with sm := sm, zaActive := za } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100, smcrEl1 := smcr,
             smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def zmSystemRun (m : MachineState) : MachineState :=
  match stepSystem m with
  | .running m' => m'
  | _ => {}

theorem sme_mop4_system_access_and_exec :
    let ins := zmInstr .smop4a 32 8 1 1 (x 0) (x 16) 0
    let sve : SveState :=
      zmSveFrom 512 (fun r =>
        match r with
        | 0 => zmZVec 8 (List.replicate 32 1)
        | 16 => zmZVec 8 (List.replicate 32 2)
        | _ => ZReg.zero)
    let sme : SmeState := { sm := true, zaActive := true }
    let notSm := zmSystemRun (zmSystemState 512 sve sme
      false true 0x03330000 0xC000000F ins)
    let inactiveZa := zmSystemRun (zmSystemState 512 sve sme
      true false 0x03330000 0xC000000F ins)
    let cpacrOff := zmSystemRun (zmSystemState 512 sve sme
      true true 0 0xC000000F ins)
    let allow := zmSystemRun (zmSystemState 512 sve sme
      true true 0x03330000 (smcrEzt0Bit ||| smcrFa64Bit ||| 1) ins)
    notSm.sys.currentEl = .el1 ∧ notSm.cpu.pc = 0x400000 ∧
    notSm.sys.esrEl1 = esrForSmeAccessTrap .notStreaming ∧
    inactiveZa.sys.esrEl1 = esrForSmeAccessTrap .inactiveZA ∧
    cpacrOff.sys.esrEl1 = esrForSmeAccessTrap .accessTrap ∧
    allow.sys.currentEl = .el1 ∧ allow.cpu.pc = 0x2004 ∧
    allow.cpu.sve.vl = 512 ∧
    smeGetTileElemE allow.cpu.sme 32 0 0 0 = 8 ∧
    smeGetTileElemE allow.cpu.sme 32 0 7 7 = 8 := by
  native_decide
