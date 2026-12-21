-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 non-temporal strided multi-vector LDNT1B/H/W/D and STNT1B/H/W/D
    (immediate and scalar-register offsets, two/four strided Z registers). -/

def snImm (n : UInt32) : SmeStrideOffset := .imm n
def snReg (r : Reg) : SmeStrideOffset := .reg r

def snInstr (isStore : Bool) (bits nreg : UInt32) (pg : UInt32)
    (rn rt : Reg) (off : SmeStrideOffset) : Instr :=
  .vFp (.misc (.smeZtOp (.stridedNt isStore bits nreg pg rn rt off)))

theorem sme_strided_nt_encodings :
    encode (snInstr false 8 2 8 (x 1) (x 0) (snImm 1)) = 0xA1410028 ∧
    encode (snInstr false 8 4 8 (x 1) (x 0) (snImm 1)) = 0xA1418028 ∧
    encode (snInstr false 16 2 9 (x 2) (x 16) (snImm 15)) = 0xA14F2458 ∧
    encode (snInstr false 32 4 10 (x 3) (x 16) (snImm 15)) = 0xA14FC878 ∧
    encode (snInstr false 64 2 11 (x 31) (x 1) (snImm 3)) = 0xA1436FE9 ∧
    encode (snInstr false 32 2 12 (x 4) (x 2) (snReg (x 5))) = 0xA105508A ∧
    encode (snInstr false 64 4 13 (x 6) (x 3) (snReg (x 7))) = 0xA107F4CB ∧
    encode (snInstr true 8 2 8 (x 1) (x 0) (snImm 1)) = 0xA1610028 ∧
    encode (snInstr true 8 4 8 (x 1) (x 0) (snImm 1)) = 0xA1618028 ∧
    encode (snInstr true 16 2 9 (x 2) (x 16) (snImm 15)) = 0xA16F2458 ∧
    encode (snInstr true 32 4 10 (x 3) (x 16) (snImm 15)) = 0xA16FC878 ∧
    encode (snInstr true 64 2 11 (x 31) (x 1) (snImm 3)) = 0xA1636FE9 ∧
    encode (snInstr true 32 2 12 (x 4) (x 2) (snReg (x 5))) = 0xA125508A ∧
    encode (snInstr true 64 4 13 (x 6) (x 3) (snReg (x 7))) = 0xA127F4CB ∧
    decode? 0xA1410028 =
      some (snInstr false 8 2 8 (x 1) (x 0) (snImm 1)) ∧
    decode? 0xA14FC878 =
      some (snInstr false 32 4 10 (x 3) (x 16) (snImm 15)) ∧
    decode? 0xA105508A =
      some (snInstr false 32 2 12 (x 4) (x 2) (snReg (x 5))) ∧
    decode? 0xA127F4CB =
      some (snInstr true 64 4 13 (x 6) (x 3) (snReg (x 7))) ∧
    decode? (encode (snInstr false 8 2 15 (x 31) (x 23) (snImm 14))) =
      some (snInstr false 8 2 15 (x 31) (x 23) (snImm 14)) ∧
    decode? (encode (snInstr true 64 4 9 (x 30) (x 19) (snReg (x 29)))) =
      some (snInstr true 64 4 9 (x 30) (x 19) (snReg (x 29))) ∧
    -- regular LD1/ST1 encodings are unchanged and remain distinct
    decode? 0xA1410020 =
      some (.vFp (.misc (.smeZtOp
        (.strided false 8 2 8 (x 1) (x 0) (snImm 1))))) ∧
    -- four-register form with the reserved low-group bit set is rejected
    decode? 0xA141802C = none ∧
    encode (snInstr false 8 3 8 (x 1) (x 0) (snImm 1)) = 0 := by
  decide +kernel

def snRaw (raw : UInt64) : PReg := PReg.zero.setWord 0 raw

def snSve (vl : Nat) (pg : Nat) (raw : UInt64) : SveState :=
  ({ vl := vl } : SveState).setP pg (snRaw raw)

def snMemWords (n : Nat) : Memory :=
  let rec go : Nat → Memory → Memory
    | 0, m => m
    | k + 1, m =>
        let lo := (0xA0000000 : UInt64) + UInt64.ofNat k
        let hi := (0xB0000000 : UInt64) + UInt64.ofNat k
        go k (m.write64 (0x1000 + UInt64.ofNat (8 * k)) ((hi <<< 32) ||| lo))
  go n Memory.zero

def snState (vl : Nat) (pg : Nat) (raw : UInt64) : State :=
  { pc := 0x2000
    regs := ((RegFile.zero.set (x 0) 0x1000).set (x 1) 8).set (x 2) 0x3000
    sp := 0x1040
    mem := snMemWords 32
    sve := snSve vl pg raw
    smcrEl1 := smcrEzt0Bit ||| smcrFa64Bit ||| 15
    sme := { sm := true } }

def snRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_strided_nt_load_semantics :
    let sAll := snRun (snState 128 8 0x8001)
      (snInstr false 32 2 8 (x 0) (x 0) (snImm 1))
    let z0 := sAll.sve.getZ (x 0)
    let z8 := sAll.sve.getZ (x 8)
    let sByte := snRun (snState 128 8 0x8001)
      (snInstr false 8 4 8 (x 0) (x 0) (snImm 1))
    let sDbl := snRun (snState 128 11 0x8001)
      (snInstr false 64 2 11 (x 31) (x 1) (snImm 15))
    let sDbl4 := snRun (snState 128 13 0x8001)
      (snInstr false 64 4 13 (x 0) (x 16) (snReg (x 1)))
    sAll.pc = 0x2004 ∧ sAll.sve.vl = 128 ∧
    z0.getLane 32 0 = 0xA0000004 ∧
    z0.getLane 32 1 = 0xB0000004 ∧
    z0.getLane 32 3 = 0xB0000005 ∧
    z8.getLane 32 0 = 0xA0000006 ∧
    z8.getLane 32 3 = 0xB0000007 ∧
    (sByte.sve.getZ (x 0)).getLane 8 0 = 0x08 ∧
    (sByte.sve.getZ (x 0)).getLane 8 7 = 0xB0 ∧
    (sByte.sve.getZ (x 12)).getLane 8 15 = 0xB0 ∧
    sDbl.sp = 0x1040 ∧ sDbl.getReg (x 31) = 0 ∧
    (sDbl.sve.getZ (x 1)).getLane 64 0 = 0xB0000004A0000004 ∧
    (sDbl.sve.getZ (x 9)).getLane 64 1 = 0xB0000007A0000007 ∧
    (sDbl4.sve.getZ (x 16)).getLane 64 0 = 0xB0000008A0000008 ∧
    (sDbl4.sve.getZ (x 28)).getLane 64 1 = 0xB000000FA000000F := by
  native_decide

theorem sme_strided_nt_store_semantics :
    let z2 := (((ZReg.zero.setLane 32 0 0xAAAABBBB).setLane 32 1 0xCCCCDDDD).setLane 32 2 0xEEEEFFFF).setLane 32 3 0x12345678
    let z10 := (((ZReg.zero.setLane 32 0 0xDEADBEEF).setLane 32 1 0xCAFEBABE).setLane 32 2 0x0BADF00D).setLane 32 3 0xFEEDFACE
    let base := snState 128 8 0x8001
    let sv := ((snSve 128 8 0x8001).setZ (x 2) z2).setZ (x 10) z10
    let s := { base with mem := Memory.zero, sve := sv }
    let all := snRun s (snInstr true 32 2 8 (x 0) (x 2) (snImm 0))
    let sentinel : Memory := fun a => if a >= 0x1000 && a < 0x1040 then 0x55 else 0
    let basePart := snState 128 8 0x25
    let svPart := ((snSve 128 8 0x25).setZ (x 2) z2).setZ (x 10) z10
    let part := snRun { basePart with mem := sentinel, sve := svPart }
      (snInstr true 32 2 8 (x 0) (x 2) (snImm 0))
    all.pc = 0x2004 ∧
    all.mem.read32 0x1000 = 0xAAAABBBB ∧
    all.mem.read32 0x1004 = 0xCCCCDDDD ∧
    all.mem.read32 0x100C = 0x12345678 ∧
    all.mem.read32 0x1010 = 0xDEADBEEF ∧
    all.mem.read32 0x101C = 0xFEEDFACE ∧
    part.pc = 0x2004 ∧ part.mem.read32 0x1000 = 0xAAAABBBB ∧
    part.mem.read32 0x1014 = 0x55555555 ∧
    part.mem.read32 0x101C = 0x55555555 := by
  native_decide

theorem sme_strided_nt_streaming_vl :
    let s := snRun
      ({ snState 512 8 0x8001 with smcrEl1 := smcrEzt0Bit ||| smcrFa64Bit ||| 1 })
      (snInstr false 32 2 8 (x 0) (x 0) (snImm 0))
    s.pc = 0x2004 ∧ s.sve.vl = 512 ∧
    (s.sve.getZ (x 0)).getLane 32 0 = 0xA0000000 ∧
    (s.sve.getZ (x 0)).getLane 32 7 = 0xB0000003 ∧
    (s.sve.getZ (x 8)).getLane 32 0 = 0xA0000004 ∧
    (s.sve.getZ (x 8)).getLane 32 7 = 0xB0000007 := by
  native_decide

def snSystemState (sm : Bool) (cpacr : UInt64) : MachineState :=
  { cpu := { sme := { sm := sm } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100,
             smcrEl1 := smcrEzt0Bit ||| smcrFa64Bit ||| 1,
             smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem sme_strided_nt_system_access :
    let opL := .smeZtOp (.stridedNt false 32 2 8 (x 0) (x 2) (snImm 0))
    let opS := .smeZtOp (.stridedNt true 32 2 8 (x 0) (x 2) (snReg (x 1)))
    accessTrapOfMisc? (snSystemState false 0x03330000) opL =
      some { kind := .sme .notStreaming, target := .el1 } ∧
    accessTrapOfMisc? (snSystemState true 0) opL =
      some { kind := .sme .accessTrap, target := .el1 } ∧
    accessTrapOfMisc? (snSystemState true 0x03330000) opL = none ∧
    accessTrapOfMisc? (snSystemState false 0x03330000) opS =
      some { kind := .sme .notStreaming, target := .el1 } ∧
    accessTrapOfMisc? (snSystemState true 0) opS =
      some { kind := .sme .accessTrap, target := .el1 } ∧
    accessTrapOfMisc? (snSystemState true 0x03330000) opS = none := by
  native_decide
