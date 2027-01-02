-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE2.1/SME2.1 FCLAMP/SCLAMP/UCLAMP and SVE FAMAX/FAMIN absolute
    maximum/minimum. -/

def cfClamp (kind : SmeClampKind) (bits : UInt32)
    (zd zn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.sveClamp3 kind bits zd zn zm)))

def cfFamaxMin (isMax : Bool) (bits pg : UInt32)
    (zdn zm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.sveFamaxMin isMax bits pg zdn zm)))

def cfEncodingSamples : List (Instr × UInt32) :=
  [ (cfClamp .bfclamp 16 (x 4) (x 2) (x 3), 0x64232444)
  , (cfClamp .fclamp 16 (x 4) (x 2) (x 3), 0x64632444)
  , (cfClamp .fclamp 32 (x 5) (x 3) (x 4), 0x64A42465)
  , (cfClamp .fclamp 64 (x 6) (x 4) (x 5), 0x64E52486)
  , (cfClamp .sclamp 8 (x 4) (x 2) (x 3), 0x4403C044)
  , (cfClamp .sclamp 16 (x 5) (x 3) (x 4), 0x4444C065)
  , (cfClamp .sclamp 32 (x 6) (x 4) (x 5), 0x4485C086)
  , (cfClamp .sclamp 64 (x 7) (x 5) (x 6), 0x44C6C0A7)
  , (cfClamp .uclamp 8 (x 4) (x 2) (x 3), 0x4403C444)
  , (cfClamp .uclamp 16 (x 5) (x 3) (x 4), 0x4444C465)
  , (cfClamp .uclamp 32 (x 6) (x 4) (x 5), 0x4485C486)
  , (cfClamp .uclamp 64 (x 7) (x 5) (x 6), 0x44C6C4A7)
  , (cfFamaxMin true 16 3 (x 4) (x 2), 0x654E8C44)
  , (cfFamaxMin true 32 5 (x 6) (x 4), 0x658E9486)
  , (cfFamaxMin true 64 7 (x 8) (x 6), 0x65CE9CC8)
  , (cfFamaxMin false 16 3 (x 4) (x 2), 0x654F8C44)
  , (cfFamaxMin false 32 5 (x 6) (x 4), 0x658F9486)
  , (cfFamaxMin false 64 7 (x 8) (x 6), 0x65CF9CC8)
  ]

theorem sve_clamp_famax_encodings :
    cfEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? 0x64202400 = some (cfClamp .bfclamp 16 (x 0) (x 0) (x 0)) ∧
    decode? 0x650E8000 = none ∧
    decode? 0x650F8000 = none ∧
    encode (cfClamp .fclamp 8 (x 0) (x 0) (x 0)) = 0 ∧
    encode (cfClamp .bfclamp 32 (x 0) (x 0) (x 0)) = 0 ∧
    encode (cfClamp .sclamp 24 (x 0) (x 0) (x 0)) = 0 ∧
    encode (cfFamaxMin true 8 0 (x 0) (x 0)) = 0 ∧
    encode (cfFamaxMin false 32 8 (x 0) (x 0)) = 0 := by
  decide +kernel

def cfZ (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def cfPred (is : List Nat) : PReg :=
  let rec go : List Nat → PReg → PReg
    | [], acc => acc
    | i :: rest, acc => go rest (acc.setBit i)
  go is PReg.zero

def cfSve (vl : Nat) (zs : List (Nat × ZReg))
    (ps : List (Nat × PReg)) : SveState :=
  { vl := vl
    z := fun i =>
      match zs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => ZReg.zero
    p := fun i =>
      match ps.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => PReg.zero }

def cfRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sve_clamp_exec :
    let z32min := cfZ 32 [0x00000000, 0xFFFFFFF6, 0x00000064, 0x80000000]
    let z32max := cfZ 32 [0x0000000A, 0x00000005, 0x00000032, 0x7FFFFFFF]
    let z32dst := cfZ 32 [0xFFFFFFFB, 0x00000014, 0x00000019, 0xFFFFFFF6]
    let sS : State :=
      { pc := 0x2000
        sve := cfSve 128 [(2, z32min), (3, z32max), (4, z32dst)] [] }
    let rS := cfRun sS (cfClamp .sclamp 32 (x 4) (x 2) (x 3))
    let z16min := cfZ 16 [10, 0x8000, 0xFFFF, 5, 6, 7, 8, 9]
    let z16max := cfZ 16 [100, 0xFFFF, 0x7FFF, 10, 10, 10, 10, 10]
    let z16dst := cfZ 16 [50, 0x1000, 0x9000, 7, 8, 9, 10, 11]
    let sU : State :=
      { pc := 0x2000
        sve := cfSve 128 [(2, z16min), (3, z16max), (4, z16dst)] [] }
    let rU := cfRun sU (cfClamp .uclamp 16 (x 4) (x 2) (x 3))
    let zFmin := cfZ 32 [0x3F800000, 0xC0000000, 0x7FC00000,
                          0x40A00000, 0, 0, 0, 0]
    let zFmax := cfZ 32 [0x40400000, 0x40800000, 0x41200000,
                          0x7FC00000, 0, 0, 0, 0]
    let zFdst := cfZ 32 [0x40000000, 0xC0A00000, 0x40E00000,
                          0x41000000, 0, 0, 0, 0]
    let sF : State :=
      { pc := 0x2000
        sve := cfSve 256 [(2, zFmin), (3, zFmax), (4, zFdst)] [] }
    let rF := cfRun sF (cfClamp .fclamp 32 (x 4) (x 2) (x 3))
    rS.pc = 0x2004 ∧
    (rS.sve.getZ (x 4)).getLane 32 0 = 0x00000000 ∧
    (rS.sve.getZ (x 4)).getLane 32 1 = 0x00000005 ∧
    (rS.sve.getZ (x 4)).getLane 32 2 = 0x00000032 ∧
    (rS.sve.getZ (x 4)).getLane 32 3 = 0xFFFFFFF6 ∧
    (rU.sve.getZ (x 4)).getLane 16 0 = 50 ∧
    (rU.sve.getZ (x 4)).getLane 16 1 = 0x8000 ∧
    (rU.sve.getZ (x 4)).getLane 16 2 = 0x7FFF ∧
    (rU.sve.getZ (x 4)).getLane 16 3 = 7 ∧
    (rF.sve.getZ (x 4)).getLane 32 0 = 0x40000000 ∧
    (rF.sve.getZ (x 4)).getLane 32 1 = 0xC0000000 ∧
    (rF.sve.getZ (x 4)).getLane 32 2 = 0x40E00000 ∧
    (rF.sve.getZ (x 4)).getLane 32 3 = 0x41000000 := by
  native_decide

theorem sve_famax_famin_exec :
    let zdn := cfZ 32 [0xC0000000, 0x3F800000, 0x7FC00000,
                        0x40A00000, 0x40C00000, 0x40E00000,
                        0x41000000, 0x41100000]
    let zm := cfZ 32 [0x3FC00000, 0xC0400000, 0x40000000,
                       0x41100000, 0x41200000, 0x41300000,
                       0x41400000, 0x41500000]
    let p := cfPred [0, 4, 8]
    let s1 : State :=
      { pc := 0x2000
        sve := cfSve 256 [(3, zm), (4, zdn)] [(0, p)] }
    let rMax1 := cfRun s1 (cfFamaxMin true 32 0 (x 4) (x 3))
    let rMin1 := cfRun s1 (cfFamaxMin false 32 0 (x 4) (x 3))
    let oMax := rMax1.sve.getZ (x 4)
    let oMin := rMin1.sve.getZ (x 4)
    rMax1.pc = 0x2004 ∧
    oMax.getLane 32 0 = 0x40000000 ∧
    oMax.getLane 32 1 = 0x40400000 ∧
    oMax.getLane 32 2 = 0x7FC00000 ∧
    oMax.getLane 32 3 = 0x40A00000 ∧
    oMax.getLane 32 4 = 0x40C00000 ∧
    oMin.getLane 32 0 = 0x3FC00000 ∧
    oMin.getLane 32 1 = 0x3F800000 ∧
    oMin.getLane 32 2 = 0x7FC00000 ∧
    oMin.getLane 32 3 = 0x40A00000 ∧
    oMin.getLane 32 4 = 0x40C00000 := by
  native_decide

def cfSystemState (sm : Bool) (cpacr : UInt64) : MachineState :=
  { cpu := { sme := { sm := sm } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100 } }

theorem sve_clamp_famax_access_checks :
    let clamp := .smeZtOp (.sveClamp3 .fclamp 32 (x 4) (x 2) (x 3))
    let famax := .smeZtOp (.sveFamaxMin true 32 0 (x 4) (x 3))
    sveMiscNonStreaming? clamp = some false ∧
    sveMiscNonStreaming? famax = some false ∧
    accessTrapOfMisc? (cfSystemState false 0x03330000) clamp = none ∧
    accessTrapOfMisc? (cfSystemState false 0x03330000) famax = none ∧
    accessTrapOfMisc? (cfSystemState false 0) clamp =
      some { kind := .sveAccess, target := .el1 } ∧
    accessTrapOfMisc? (cfSystemState false 0) famax =
      some { kind := .sveAccess, target := .el1 } ∧
    accessTrapOfMisc? (cfSystemState true 0) famax =
      some { kind := .sme .accessTrap, target := .el1 } := by
  native_decide
