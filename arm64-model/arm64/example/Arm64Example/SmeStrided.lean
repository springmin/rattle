-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME2 strided multi-vector LD1B/H/W/D and ST1B/H/W/D instructions
    (immediate and scalar-register offsets, two/four strided Z registers). -/

def ssImm (n : UInt32) : SmeStrideOffset := .imm n
def ssReg (r : Reg) : SmeStrideOffset := .reg r

def ssInstr (isStore : Bool) (bits nreg : UInt32) (pg : UInt32)
    (rn rt : Reg) (off : SmeStrideOffset) : Instr :=
  .vFp (.misc (.smeZtOp (.strided isStore bits nreg pg rn rt off)))

theorem sme_strided_instruction_encodings :
    encode (ssInstr false 8 2 8 (x 1) (x 0) (ssImm 1)) = 0xA1410020 ∧
    encode (ssInstr false 8 4 8 (x 1) (x 0) (ssImm 1)) = 0xA1418020 ∧
    encode (ssInstr false 16 2 9 (x 2) (x 16) (ssImm 15)) = 0xA14F2450 ∧
    encode (ssInstr false 32 4 10 (x 3) (x 16) (ssImm 15)) = 0xA14FC870 ∧
    encode (ssInstr false 64 2 11 (x 31) (x 1) (ssImm 3)) = 0xA1436FE1 ∧
    encode (ssInstr false 32 2 12 (x 4) (x 2) (ssReg (x 5))) = 0xA1055082 ∧
    encode (ssInstr false 64 4 13 (x 6) (x 3) (ssReg (x 7))) = 0xA107F4C3 ∧
    encode (ssInstr true 8 2 8 (x 1) (x 0) (ssImm 1)) = 0xA1610020 ∧
    encode (ssInstr true 8 4 8 (x 1) (x 0) (ssImm 1)) = 0xA1618020 ∧
    encode (ssInstr true 16 2 9 (x 2) (x 16) (ssImm 15)) = 0xA16F2450 ∧
    encode (ssInstr true 32 4 10 (x 3) (x 16) (ssImm 15)) = 0xA16FC870 ∧
    encode (ssInstr true 64 2 11 (x 31) (x 1) (ssImm 3)) = 0xA1636FE1 ∧
    encode (ssInstr true 32 2 12 (x 4) (x 2) (ssReg (x 5))) = 0xA1255082 ∧
    encode (ssInstr true 64 4 13 (x 6) (x 3) (ssReg (x 7))) = 0xA127F4C3 ∧
    decode? 0xA1410020 =
      some (ssInstr false 8 2 8 (x 1) (x 0) (ssImm 1)) ∧
    decode? 0xA14FC870 =
      some (ssInstr false 32 4 10 (x 3) (x 16) (ssImm 15)) ∧
    decode? 0xA1055082 =
      some (ssInstr false 32 2 12 (x 4) (x 2) (ssReg (x 5))) ∧
    decode? 0xA127F4C3 =
      some (ssInstr true 64 4 13 (x 6) (x 3) (ssReg (x 7))) ∧
    decode? (encode (ssInstr false 8 2 15 (x 31) (x 23) (ssImm 14))) =
      some (ssInstr false 8 2 15 (x 31) (x 23) (ssImm 14)) ∧
    decode? (encode (ssInstr true 64 4 9 (x 30) (x 19) (ssReg (x 29)))) =
      some (ssInstr true 64 4 9 (x 30) (x 19) (ssReg (x 29))) ∧
    decode? 0xA1418024 = none := by
  decide +kernel

def ssRaw (raw : UInt64) : PReg := PReg.zero.setWord 0 raw

def ssSve (vl : Nat) (pg : Nat) (raw : UInt64) : SveState :=
  ({ vl := vl } : SveState).setP pg (ssRaw raw)

/-- Each 64-bit memory word at 0x1000+8k holds low 0xA0000000+k and high
    0xB0000000+k, so consecutive 32-bit/16-bit/8-bit loads expose a
    recognizable pattern. -/
def ssMemWords (n : Nat) : Memory :=
  let rec go : Nat → Memory → Memory
    | 0, m => m
    | k + 1, m =>
        let lo := (0xA0000000 : UInt64) + UInt64.ofNat k
        let hi := (0xB0000000 : UInt64) + UInt64.ofNat k
        go k (m.write64 (0x1000 + UInt64.ofNat (8 * k)) ((hi <<< 32) ||| lo))
  go n Memory.zero

def ssState (vl : Nat) (pg : Nat) (raw : UInt64) : State :=
  { pc := 0x2000
    regs := ((RegFile.zero.set (x 0) 0x1000).set (x 1) 8).set (x 2) 0x3000
    sp := 0x1040
    mem := ssMemWords 32
    sve := ssSve vl pg raw
    smcrEl1 := smcrEzt0Bit ||| smcrFa64Bit ||| 15
    sme := { sm := true } }

def ssRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_strided_load_semantics :
    let sAll := ssRun (ssState 128 8 0x8001)
      (ssInstr false 32 2 8 (x 0) (x 0) (ssImm 1))
    let z0 := sAll.sve.getZ (x 0)
    let z8 := sAll.sve.getZ (x 8)
    let sCross := ssRun (ssState 128 8 0x25)
      (ssInstr false 32 2 8 (x 0) (x 0) (ssImm 0))
    let c0 := sCross.sve.getZ (x 0)
    let c8 := sCross.sve.getZ (x 8)
    let sByte := ssRun (ssState 128 8 0x8001)
      (ssInstr false 8 4 8 (x 0) (x 0) (ssImm 1))
    let sDbl := ssRun (ssState 128 11 0x8001)
      (ssInstr false 64 2 11 (x 31) (x 1) (ssImm 15))
    let sDbl4 := ssRun (ssState 128 13 0x8001)
      (ssInstr false 64 4 13 (x 0) (x 16) (ssReg (x 1)))
    sAll.pc = 0x2004 ∧ sAll.sve.vl = 128 ∧
    z0.getLane 32 0 = 0xA0000004 ∧
    z0.getLane 32 1 = 0xB0000004 ∧
    z0.getLane 32 2 = 0xA0000005 ∧
    z0.getLane 32 3 = 0xB0000005 ∧
    z8.getLane 32 0 = 0xA0000006 ∧
    z8.getLane 32 3 = 0xB0000007 ∧
    z0.getLane 8 16 = 0 ∧
    (c0.getLane 32 0 = 0xA0000000 ∧ c0.getLane 32 1 = 0xB0000000 ∧
      c0.getLane 32 2 = 0xA0000001 ∧ c0.getLane 32 3 = 0xB0000001) ∧
    (c8.getLane 32 0 = 0xA0000002 ∧ c8.getLane 32 1 = 0 ∧
      c8.getLane 32 2 = 0 ∧ c8.getLane 32 3 = 0) ∧
    (sByte.sve.getZ (x 0)).getLane 8 0 = 0x08 ∧
    (sByte.sve.getZ (x 0)).getLane 8 7 = 0xB0 ∧
    (sByte.sve.getZ (x 0)).getLane 8 8 = 0x09 ∧
    (sByte.sve.getZ (x 4)).getLane 8 0 = 0x0A ∧
    (sByte.sve.getZ (x 12)).getLane 8 0 = 0x0E ∧
    (sByte.sve.getZ (x 12)).getLane 8 15 = 0xB0 ∧
    sDbl.sp = 0x1040 ∧ sDbl.getReg (x 31) = 0 ∧
    (sDbl.sve.getZ (x 1)).getLane 64 0 = 0xB0000004A0000004 ∧
    (sDbl.sve.getZ (x 1)).getLane 64 1 = 0xB0000005A0000005 ∧
    (sDbl.sve.getZ (x 9)).getLane 64 0 = 0xB0000006A0000006 ∧
    (sDbl.sve.getZ (x 9)).getLane 64 1 = 0xB0000007A0000007 ∧
    sDbl4.getReg (x 1) = 8 ∧
    (sDbl4.sve.getZ (x 16)).getLane 64 0 = 0xB0000008A0000008 ∧
    (sDbl4.sve.getZ (x 16)).getLane 64 1 = 0xB0000009A0000009 ∧
    (sDbl4.sve.getZ (x 20)).getLane 64 0 = 0xB000000AA000000A ∧
    (sDbl4.sve.getZ (x 24)).getLane 64 1 = 0xB000000DA000000D ∧
    (sDbl4.sve.getZ (x 28)).getLane 64 0 = 0xB000000EA000000E ∧
    (sDbl4.sve.getZ (x 28)).getLane 64 1 = 0xB000000FA000000F := by
  native_decide

def ssStoreRegs (s : State) : State :=
  let z2 := (((ZReg.zero.setLane 32 0 0xAAAABBBB).setLane 32 1 0xCCCCDDDD).setLane 32 2 0xEEEEFFFF).setLane 32 3 0x12345678
  let z10 := (((ZReg.zero.setLane 32 0 0xDEADBEEF).setLane 32 1 0xCAFEBABE).setLane 32 2 0x0BADF00D).setLane 32 3 0xFEEDFACE
  { s with sve := (s.sve.setZ (x 2) z2).setZ (x 10) z10 }

theorem sme_strided_store_semantics :
    let all := ssRun (ssStoreRegs { ssState 128 8 0x8001 with mem := Memory.zero })
      (ssInstr true 32 2 8 (x 0) (x 2) (ssImm 0))
    let sentinel : Memory := fun a =>
      if a >= 0x1000 && a < 0x1040 then 0x55 else 0
    let part := ssRun (ssStoreRegs
        { ssState 128 8 0x25 with mem := sentinel })
      (ssInstr true 32 2 8 (x 0) (x 2) (ssImm 0))
    let spStore := ssRun (ssStoreRegs
        { ssState 128 8 0x8001 with mem := Memory.zero, sp := 0x1020 })
      (ssInstr true 32 2 8 (x 31) (x 2) (ssImm 15))
    all.pc = 0x2004 ∧
    all.mem.read32 0x1000 = 0xAAAABBBB ∧
    all.mem.read32 0x1004 = 0xCCCCDDDD ∧
    all.mem.read32 0x100C = 0x12345678 ∧
    all.mem.read32 0x1010 = 0xDEADBEEF ∧
    all.mem.read32 0x101C = 0xFEEDFACE ∧
    part.pc = 0x2004 ∧
    part.mem.read32 0x1000 = 0xAAAABBBB ∧
    part.mem.read32 0x100C = 0x12345678 ∧
    part.mem.read32 0x1010 = 0xDEADBEEF ∧
    part.mem.read32 0x1014 = 0x55555555 ∧
    part.mem.read32 0x101C = 0x55555555 ∧
    spStore.sp = 0x1020 ∧
    spStore.mem.read32 0x1000 = 0xAAAABBBB ∧
    spStore.mem.read32 0x100C = 0x12345678 ∧
    spStore.mem.read32 0x1010 = 0xDEADBEEF ∧
    spStore.mem.read32 0x101C = 0xFEEDFACE := by
  native_decide

theorem sme_strided_streaming_vl :
    let s := ssRun
      ({ ssState 512 8 0x8001 with smcrEl1 := smcrEzt0Bit ||| smcrFa64Bit ||| 1 })
      (ssInstr false 32 2 8 (x 0) (x 0) (ssImm 0))
    s.pc = 0x2004 ∧ s.sve.vl = 512 ∧
    (s.sve.getZ (x 0)).getLane 32 0 = 0xA0000000 ∧
    (s.sve.getZ (x 0)).getLane 32 7 = 0xB0000003 ∧
    (s.sve.getZ (x 8)).getLane 32 0 = 0xA0000004 ∧
    (s.sve.getZ (x 8)).getLane 32 7 = 0xB0000007 ∧
    (s.sve.getZ (x 0)).getLane 8 32 = 0 := by
  native_decide

def ssSystemState (sm : Bool) (cpacr : UInt64) (smcr : UInt64)
    (ins : Instr) : MachineState :=
  { cpu := { pc := 0x2000
             regs := ((RegFile.zero.set (x 0) 0x1000).set (x 1) 8)
             sp := 0x1040
             mem := (ssMemWords 16).write32 0x2000 (encode ins)
             sve := ssSve 512 8 0x8001
             sme := { sm := sm, zaActive := false } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100, smcrEl1 := smcr,
             smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def ssSystemRun (m : MachineState) : MachineState :=
  match stepSystem m with
  | .running m' => m'
  | _ => {}

def ssSysStoreState (ins : Instr) : MachineState :=
  let z2 := (((ZReg.zero.setLane 32 0 0xAAAABBBB).setLane 32 1 0xCCCCDDDD).setLane 32 2 0xEEEEFFFF).setLane 32 3 0x12345678
  let z10 := (((ZReg.zero.setLane 32 0 0xDEADBEEF).setLane 32 1 0xCAFEBABE).setLane 32 2 0x0BADF00D).setLane 32 3 0xFEEDFACE
  { cpu := { pc := 0x2000
             regs := (RegFile.zero.set (x 0) 0x1000)
             mem := (Memory.zero.write32 0x2000 (encode ins))
             sve := (((ssSve 512 8 0x8001).setZ (x 2) z2).setZ (x 10) z10)
             sme := { sm := true, zaActive := false } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := 0x03330000, cptrEl3 := 0x1100,
             smcrEl1 := 0xC000000F,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem sme_strided_system_access_and_exec :
    let ld := ssInstr false 32 2 8 (x 0) (x 2) (ssImm 0)
    let st := ssInstr true 32 2 8 (x 0) (x 2) (ssImm 0)
    let notSm := ssSystemRun (ssSystemState false 0x03330000 0xC000000F ld)
    let cpacrOff := ssSystemRun (ssSystemState true 0 0xC000000F ld)
    let allow := ssSystemRun (ssSystemState true 0x03330000
      (smcrEzt0Bit ||| smcrFa64Bit ||| 1) ld)
    let store := ssSystemRun (ssSysStoreState st)
    notSm.sys.currentEl = .el1 ∧ notSm.cpu.pc = 0x400000 ∧
    notSm.sys.elrEl1 = 0x2000 ∧
    notSm.sys.esrEl1 = esrForSmeAccessTrap .notStreaming ∧
    cpacrOff.sys.currentEl = .el1 ∧ cpacrOff.cpu.pc = 0x400000 ∧
    cpacrOff.sys.elrEl1 = 0x2000 ∧
    cpacrOff.sys.esrEl1 = esrForSmeAccessTrap .accessTrap ∧
    allow.sys.currentEl = .el1 ∧ allow.cpu.pc = 0x2004 ∧
    allow.cpu.sve.vl = 512 ∧
    (allow.cpu.sve.getZ (x 2)).getLane 32 0 = 0xA0000000 ∧
    (allow.cpu.sve.getZ (x 2)).getLane 32 7 = 0xB0000003 ∧
    (allow.cpu.sve.getZ (x 10)).getLane 32 0 = 0xA0000004 ∧
    (allow.cpu.sve.getZ (x 10)).getLane 32 7 = 0xB0000007 ∧
    store.sys.currentEl = .el1 ∧ store.cpu.pc = 0x2004 ∧
    store.cpu.mem.read32 0x1000 = 0xAAAABBBB ∧
    store.cpu.mem.read32 0x100C = 0x12345678 ∧
    store.cpu.mem.read32 0x1010 = 0xDEADBEEF ∧
    store.cpu.mem.read32 0x101C = 0xFEEDFACE := by
  native_decide
