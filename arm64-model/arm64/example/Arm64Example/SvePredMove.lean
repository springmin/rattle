-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE2p1/SME2 predicate/vector bitmap moves (PMOV), indexed predicate
    select (PSEL), and predicated quadword doubleword reversal (REVD). -/

def pmPmovPred (esize imm pd : UInt32) (zn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.svePmovPred esize imm pd zn)))

def pmPmovVec (esize imm : UInt32) (zd : Reg) (pn : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.svePmovVec esize imm zd pn)))

def pmPsel (bits imm pd pn pm : UInt32) (wv : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.svePsel bits imm pd pn pm wv)))

def pmRevd (zeroing : Bool) (pg : UInt32) (zd zn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.sveRevd zeroing pg zd zn)))

def pmEncodingSamples : List (Instr × UInt32) :=
  [ (pmPmovPred 8 0 3 (x 2), 0x052A3843)
  , (pmPmovPred 16 1 5 (x 4), 0x052E3885)
  , (pmPmovPred 32 2 7 (x 6), 0x056C38C7)
  , (pmPmovPred 64 5 9 (x 8), 0x05EA3909)
  , (pmPmovVec 8 0 (x 3) 2, 0x052B3843)
  , (pmPmovVec 16 1 (x 5) 4, 0x052F3885)
  , (pmPmovVec 32 2 (x 7) 6, 0x056D38C7)
  , (pmPmovVec 64 5 (x 9) 8, 0x05EB3909)
  , (pmPsel 8 15 3 10 5 (x 12), 0x25FC68A3)
  , (pmPsel 16 7 4 11 6 (x 13), 0x25F96CC4)
  , (pmPsel 32 3 5 12 7 (x 14), 0x25F270E5)
  , (pmPsel 64 1 6 13 8 (x 15), 0x25E37506)
  , (pmPsel 32 0 0 0 0 (x 12), 0x25304000)
  , (pmRevd false 3 (x 4) (x 2), 0x052E8C44)
  , (pmRevd true 3 (x 4) (x 2), 0x052EAC44)
  ]

theorem sve_pm_encodings :
    pmEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? 0x25204000 = none ∧
    encode (pmPmovPred 8 1 0 (x 0)) = 0 ∧
    encode (pmPmovPred 16 2 0 (x 0)) = 0 ∧
    encode (pmPmovPred 32 4 0 (x 0)) = 0 ∧
    encode (pmPmovPred 64 8 0 (x 0)) = 0 ∧
    encode (pmPmovPred 8 0 16 (x 0)) = 0 ∧
    encode (pmPmovVec 8 0 (x 0) 16) = 0 ∧
    encode (pmPsel 32 8 0 0 0 (x 12)) = 0 ∧
    encode (pmPsel 32 0 0 0 0 (x 11)) = 0 ∧
    encode (pmPsel 32 0 0 0 0 (x 16)) = 0 ∧
    encode (pmPsel 24 0 0 0 0 (x 12)) = 0 ∧
    encode (pmRevd false 8 (x 0) (x 0)) = 0 := by
  decide +kernel

def pmZ (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def pmWordsZ (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setWord i v)
  go 0 vals ZReg.zero

def pmPred (is : List Nat) : PReg :=
  let rec go : List Nat → PReg → PReg
    | [], acc => acc
    | i :: rest, acc => go rest (acc.setBit i)
  go is PReg.zero

def pmSve (vl : Nat) (zs : List (Nat × ZReg))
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

def pmRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sve_pmov_to_pred_exec :
    let z2 := pmZ 8
      [0xB2, 0xF0, 0x05, 0x80, 0x5A, 0x00, 0x00, 0x00,
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       0, 0, 0, 0, 0, 0, 0, 0]
    let s0 : State :=
      { pc := 0x2000, sve := pmSve 256 [(2, z2)] [] }
    let rB := pmRun s0 (pmPmovPred 8 0 3 (x 2))
    let rH := pmRun s0 (pmPmovPred 16 1 3 (x 2))
    let rS := pmRun s0 (pmPmovPred 32 2 3 (x 2))
    let rD := pmRun s0 (pmPmovPred 64 0 3 (x 2))
    let pB := rB.sve.getP 3
    let pH := rH.sve.getP 3
    let pS := rS.sve.getP 3
    let pD := rD.sve.getP 3
    rB.pc = 0x2004 ∧
    pB.getBit 0 = false ∧ pB.getBit 1 = true ∧ pB.getBit 2 = false ∧
    pB.getBit 4 = true ∧ pB.getBit 5 = true ∧ pB.getBit 7 = true ∧
    pH.getBit 0 = true ∧ pH.getBit 1 = false ∧ pH.getBit 2 = false ∧
    pH.getBit 4 = true ∧ pH.getBit 30 = true ∧ pH.getBit 31 = false ∧
    pS.getBit 0 = true ∧ pS.getBit 4 = false ∧ pS.getBit 8 = true ∧
    pS.getBit 12 = false ∧ pS.getBit 16 = false ∧ pS.getBit 20 = false ∧
    pS.getBit 24 = false ∧ pS.getBit 28 = false ∧ pS.getBit 5 = false ∧
    pD.getBit 0 = false ∧ pD.getBit 1 = false ∧ pD.getBit 8 = true ∧
    pD.getBit 9 = false ∧ pD.getBit 16 = false ∧ pD.getBit 17 = false ∧
    pD.getBit 24 = false := by
  native_decide

theorem sve_pmov_to_vec_exec :
    let p0 := pmPred [0, 2, 5, 31]
    let s0 : State :=
      { pc := 0x2000, sve := pmSve 256 [] [(2, p0)] }
    let rB := pmRun s0 (pmPmovVec 8 0 (x 3) 2)
    let pH := pmRun s0 (pmPmovVec 16 1 (x 3) 2)
    let pDsrc := pmPred [8, 24]
    let s1 : State :=
      { pc := 0x2000, sve := pmSve 256 [] [(2, pDsrc)] }
    let rD := pmRun s1 (pmPmovVec 64 0 (x 3) 2)
    let oldZ := pmWordsZ [0xCAFEBABE1234AAAA, 0, 0, 0]
    let pBlock := pmPred [0, 2, 6, 30]
    let s2 : State :=
      { pc := 0x2000, sve := pmSve 256 [(3, oldZ)] [(2, pBlock)] }
    let rH := pmRun s2 (pmPmovVec 16 1 (x 3) 2)
    rB.pc = 0x2004 ∧
    (rB.sve.getZ (x 3)).getLane 8 0 = 0x25 ∧
    (rB.sve.getZ (x 3)).getLane 8 1 = 0x00 ∧
    (rB.sve.getZ (x 3)).getLane 8 3 = 0x80 ∧
    (rD.sve.getZ (x 3)).getLane 64 0 = 0x0A ∧
    (rD.sve.getZ (x 3)).getLane 64 1 = 0 ∧
    (rH.sve.getZ (x 3)).getWord 0 = 0xCAFEBABE800BAAAA := by
  native_decide

theorem sve_psel_exec :
    let pn := pmPred [0, 4, 8, 12, 16, 20, 24, 28]
    let pm := pmPred [8, 20]
    let s0 : State :=
      { pc := 0x2000, sve := pmSve 256 [] [(10, pn), (5, pm)] }
    let s0 := (s0.setReg (x 12) 0).setReg (x 13) 1 |>.setReg (x 14) 7
    let rTrue := pmRun s0 (pmPsel 32 1 3 10 5 (x 13))
    let rFalse := pmRun s0 (pmPsel 32 0 3 10 5 (x 12))
    let rWrap := pmRun s0 (pmPsel 32 3 3 10 5 (x 14))
    let pTrue := rTrue.sve.getP 3
    let pFalse := rFalse.sve.getP 3
    let pWrap := rWrap.sve.getP 3
    pTrue.getBit 0 = true ∧ pTrue.getBit 1 = false ∧
    pTrue.getBit 4 = true ∧ pTrue.getBit 8 = true ∧
    pTrue.getBit 20 = true ∧ pTrue.getBit 28 = true ∧
    PReg.isZero pFalse = true ∧
    pWrap.getBit 0 = true ∧ pWrap.getBit 4 = true ∧
    pWrap.getBit 8 = true ∧ pWrap.getBit 12 = true ∧
    pWrap.getBit 16 = true ∧ pWrap.getBit 20 = true ∧
    pWrap.getBit 24 = true ∧ pWrap.getBit 28 = true := by
  native_decide

theorem sve_revd_exec :
    let z2 := pmWordsZ [0x1111111111111111, 0x2222222222222222,
                         0x3333333333333333, 0x4444444444444444]
    let z4 := pmWordsZ [0xA0, 0xA1, 0xA2, 0xA3]
    let pM := pmPred [0]
    let pZ := pmPred [0, 16]
    let sM : State :=
      { pc := 0x2000, sve := pmSve 256 [(2, z2), (4, z4)] [(0, pM)] }
    let sZ : State :=
      { pc := 0x2000, sve := pmSve 256 [(2, z2), (4, z4)] [(0, pZ)] }
    let rM := pmRun sM (pmRevd false 0 (x 4) (x 2))
    let rZ := pmRun sZ (pmRevd true 0 (x 4) (x 2))
    rM.pc = 0x2004 ∧
    (rM.sve.getZ (x 4)).getWord 0 = 0x2222222222222222 ∧
    (rM.sve.getZ (x 4)).getWord 1 = 0x1111111111111111 ∧
    (rM.sve.getZ (x 4)).getWord 2 = 0xA2 ∧
    (rM.sve.getZ (x 4)).getWord 3 = 0xA3 ∧
    (rZ.sve.getZ (x 4)).getWord 0 = 0x2222222222222222 ∧
    (rZ.sve.getZ (x 4)).getWord 1 = 0x1111111111111111 ∧
    (rZ.sve.getZ (x 4)).getWord 2 = 0x4444444444444444 ∧
    (rZ.sve.getZ (x 4)).getWord 3 = 0x3333333333333333 := by
  native_decide

def pmSystemState (sm : Bool) (cpacr : UInt64) : MachineState :=
  { cpu := { sme := { sm := sm } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100 } }

theorem sve_pm_access_checks :
    let pmovP := .smeZtOp (.svePmovPred 8 0 0 (x 2))
    let pmovV := .smeZtOp (.svePmovVec 8 0 (x 3) 0)
    let psel := .smeZtOp (.svePsel 32 0 3 10 5 (x 12))
    let revd := .smeZtOp (.sveRevd false 0 (x 3) (x 2))
    sveMiscNonStreaming? pmovP = some false ∧
    sveMiscNonStreaming? pmovV = some false ∧
    sveMiscNonStreaming? psel = some false ∧
    sveMiscNonStreaming? revd = some false ∧
    accessTrapOfMisc? (pmSystemState false 0x03330000) pmovP = none ∧
    accessTrapOfMisc? (pmSystemState false 0x03330000) psel = none ∧
    accessTrapOfMisc? (pmSystemState false 0) pmovV =
      some { kind := .sveAccess, target := .el1 } ∧
    accessTrapOfMisc? (pmSystemState false 0) revd =
      some { kind := .sveAccess, target := .el1 } ∧
    accessTrapOfMisc? (pmSystemState true 0) psel =
      some { kind := .sme .accessTrap, target := .el1 } := by
  native_decide
