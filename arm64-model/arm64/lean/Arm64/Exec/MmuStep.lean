-- SPDX-License-Identifier: Apache-2.0
import Arm64.Exec.SysRegStep
import Arm64.Exec.MemoryAccess

namespace Arm64

def MachineState.setReg (m : MachineState) (r : Reg) (v : UInt64) (useSp : Bool := false) : MachineState :=
  { m with cpu := m.cpu.setReg r v useSp }

def MachineState.setV (m : MachineState) (r : Reg) (v : VReg) : MachineState :=
  { m with cpu := { m.cpu with fp := m.cpu.fp.setV r v } }

def MachineState.setD (m : MachineState) (r : Reg) (v : UInt64) : MachineState :=
  { m with cpu := { m.cpu with fp := m.cpu.fp.setD r v } }

def MachineState.setS (m : MachineState) (r : Reg) (v : UInt32) : MachineState :=
  { m with cpu := { m.cpu with fp := m.cpu.fp.setS r v } }

private def signedOfSize (v : UInt64) (size : Nat) : UInt64 :=
  match size with
  | 1 => signExtend8 v
  | 2 => signExtend16 v
  | 4 => signExtend32 v
  | _ => v

private def mmuNextOk (m : MachineState) (pc : UInt64) : SystemOutcome :=
  .running (tickAndService { m with cpu := { m.cpu with pc := pc + 4 } } 1)

/-- Execute one instruction with EL1 stage-1 MMU translation for scalar LDR/STR forms. -/
def stepSystemMmu (m : MachineState) (takeSvc : Bool := true) : SystemOutcome :=
  if !mmuEnabled m.sys.sctlrEl1 then
    stepSystemWithSysRegs m takeSvc
  else
    let pc := m.cpu.pc
    let w := m.cpu.mem.read32 pc
    match decode? w with
    | some (.ldpQ rt rt2 rn imm7) =>
        let va := pairAddressQ (m.cpu.getReg rn true) imm7
        match mmuLoad128Cached m va with
        | .ok lo1 hi1 m1 =>
            match mmuLoad128Cached m1 (va + 16) with
            | .ok lo2 hi2 m2 =>
                mmuNextOk ((m2.setV rt { lo := lo1, hi := hi1 }).setV rt2 { lo := lo2, hi := hi2 }) pc
            | .fault m2 _ => .running m2
        | .fault m1 _ => .running m1
    | some (.stpQ rt rt2 rn imm7) =>
        let va := pairAddressQ (m.cpu.getReg rn true) imm7
        let v1 := m.cpu.fp.getV rt
        let v2 := m.cpu.fp.getV rt2
        match mmuStore128Cached m va v1.lo v1.hi with
        | .ok _ m1 =>
            match mmuStore128Cached m1 (va + 16) v2.lo v2.hi with
            | .ok _ m2 => mmuNextOk m2 pc
            | .fault m2 _ => .running m2
        | .fault m1 _ => .running m1
    | some (.ldrQ rt rn imm12) =>
        let va := m.cpu.getReg rn true + lsl64 ((imm12 &&& 0xFFF).toUInt64) 4
        match mmuLoad128Cached m va with
        | .ok lo hi m' => mmuNextOk (m'.setV rt { lo := lo, hi := hi }) pc
        | .fault m' _ => .running m'
    | some (.strQ rt rn imm12) =>
        let va := m.cpu.getReg rn true + lsl64 ((imm12 &&& 0xFFF).toUInt64) 4
        let v := m.cpu.fp.getV rt
        match mmuStore128Cached m va v.lo v.hi with
        | .ok _ m' => mmuNextOk m' pc
        | .fault m' _ => .running m'
    | some (.ldrD rt rn imm12) =>
        let va := m.cpu.getReg rn true + lsl64 ((imm12 &&& 0xFFF).toUInt64) 3
        match mmuLoad64Cached m va with
        | .ok v m' => mmuNextOk (m'.setD rt v) pc
        | .fault m' _ => .running m'
    | some (.strD rt rn imm12) =>
        let va := m.cpu.getReg rn true + lsl64 ((imm12 &&& 0xFFF).toUInt64) 3
        match mmuStore64Cached m va (m.cpu.fp.getD rt) with
        | .ok _ m' => mmuNextOk m' pc
        | .fault m' _ => .running m'
    | some (.ldrS rt rn imm12) =>
        let va := m.cpu.getReg rn true + lsl64 ((imm12 &&& 0xFFF).toUInt64) 2
        match mmuLoad32Cached m va with
        | .ok v m' => mmuNextOk (m'.setS rt v.toUInt32) pc
        | .fault m' _ => .running m'
    | some (.strS rt rn imm12) =>
        let va := m.cpu.getReg rn true + lsl64 ((imm12 &&& 0xFFF).toUInt64) 2
        match mmuStore32Cached m va (m.cpu.fp.getS rt).toUInt64 with
        | .ok _ m' => mmuNextOk m' pc
        | .fault m' _ => .running m'
    | some (.ldp64 rt rt2 rn imm7) =>
        let va := pairAddress (m.cpu.getReg rn true) imm7
        match mmuLoad64Cached m va with
        | .ok v1 m1 =>
            match mmuLoad64Cached m1 (va + 8) with
            | .ok v2 m2 => mmuNextOk ((m2.setReg rt v1).setReg rt2 v2) pc
            | .fault m2 _ => .running m2
        | .fault m1 _ => .running m1
    | some (.stp64 rt rt2 rn imm7) =>
        let va := pairAddress (m.cpu.getReg rn true) imm7
        match mmuStore64Cached m va (m.cpu.getReg rt) with
        | .ok _ m1 =>
            match mmuStore64Cached m1 (va + 8) (m.cpu.getReg rt2) with
            | .ok _ m2 => mmuNextOk m2 pc
            | .fault m2 _ => .running m2
        | .fault m1 _ => .running m1
    | some (.ldr64 rt rn imm12) =>
        let va := m.cpu.getReg rn true + lsl64 ((imm12 &&& 0xFFF).toUInt64) 3
        match mmuLoad64Cached m va with
        | .ok v m' => mmuNextOk (m'.setReg rt v) pc
        | .fault m' _ => .running m'
    | some (.str64 rt rn imm12) =>
        let va := m.cpu.getReg rn true + lsl64 ((imm12 &&& 0xFFF).toUInt64) 3
        match mmuStore64Cached m va (m.cpu.getReg rt) with
        | .ok _ m' => mmuNextOk m' pc
        | .fault m' _ => .running m'
    | some (.ldr32 rt rn imm12) =>
        let va := m.cpu.getReg rn true + lsl64 ((imm12 &&& 0xFFF).toUInt64) 2
        match mmuLoad32Cached m va with
        | .ok v m' => mmuNextOk (m'.setReg rt v) pc
        | .fault m' _ => .running m'
    | some (.str32 rt rn imm12) =>
        let va := m.cpu.getReg rn true + lsl64 ((imm12 &&& 0xFFF).toUInt64) 2
        match mmuStore32Cached m va (m.cpu.getReg rt) with
        | .ok _ m' => mmuNextOk m' pc
        | .fault m' _ => .running m'
    | some (.ldrb rt rn imm12) =>
        let va := m.cpu.getReg rn true + UInt64.ofNat ((imm12 &&& 0xFFF).toNat)
        match mmuLoadSized m va 1 with
        | .ok v m' => mmuNextOk (m'.setReg rt v) pc
        | .fault m' _ => .running m'
    | some (.strb rt rn imm12) =>
        let va := m.cpu.getReg rn true + UInt64.ofNat ((imm12 &&& 0xFFF).toNat)
        match mmuStoreSized m va (m.cpu.getReg rt) 1 with
        | .ok _ m' => mmuNextOk m' pc
        | .fault m' _ => .running m'
    | some (.ldrh rt rn imm12) =>
        let va := m.cpu.getReg rn true + UInt64.ofNat ((imm12 &&& 0xFFF).toNat * 2)
        match mmuLoadSized m va 2 with
        | .ok v m' => mmuNextOk (m'.setReg rt v) pc
        | .fault m' _ => .running m'
    | some (.strh rt rn imm12) =>
        let va := m.cpu.getReg rn true + UInt64.ofNat ((imm12 &&& 0xFFF).toNat * 2)
        match mmuStoreSized m va (m.cpu.getReg rt) 2 with
        | .ok _ m' => mmuNextOk m' pc
        | .fault m' _ => .running m'
    | some (.ldrsb64 rt rn imm12) =>
        let va := m.cpu.getReg rn true + UInt64.ofNat ((imm12 &&& 0xFFF).toNat)
        match mmuLoadSized m va 1 with
        | .ok v m' => mmuNextOk (m'.setReg rt (signedOfSize v 1)) pc
        | .fault m' _ => .running m'
    | some (.ldrsh64 rt rn imm12) =>
        let va := m.cpu.getReg rn true + UInt64.ofNat ((imm12 &&& 0xFFF).toNat * 2)
        match mmuLoadSized m va 2 with
        | .ok v m' => mmuNextOk (m'.setReg rt (signedOfSize v 2)) pc
        | .fault m' _ => .running m'
    | some (.ldrsw rt rn imm12) =>
        let va := m.cpu.getReg rn true + UInt64.ofNat ((imm12 &&& 0xFFF).toNat * 4)
        match mmuLoadSized m va 4 with
        | .ok v m' => mmuNextOk (m'.setReg rt (signedOfSize v 4)) pc
        | .fault m' _ => .running m'
    | some (.ldr64Post rt rn imm9) =>
        let base := m.cpu.getReg rn true
        match mmuLoad64Cached m base with
        | .ok v m' =>
            let m1 := (m'.setReg rt v).setReg rn (base + UInt64.ofInt (sextBits imm9 9)) true
            mmuNextOk m1 pc
        | .fault m' _ => .running m'
    | some (.str64Post rt rn imm9) =>
        let base := m.cpu.getReg rn true
        match mmuStore64Cached m base (m.cpu.getReg rt) with
        | .ok _ m' =>
            let m1 := m'.setReg rn (base + UInt64.ofInt (sextBits imm9 9)) true
            mmuNextOk m1 pc
        | .fault m' _ => .running m'
    | some (.ldr64Pre rt rn imm9) =>
        let addr := m.cpu.getReg rn true + UInt64.ofInt (sextBits imm9 9)
        match mmuLoad64Cached m addr with
        | .ok v m' => mmuNextOk ((m'.setReg rt v).setReg rn addr true) pc
        | .fault m' _ => .running m'
    | some (.str64Pre rt rn imm9) =>
        let addr := m.cpu.getReg rn true + UInt64.ofInt (sextBits imm9 9)
        match mmuStore64Cached m addr (m.cpu.getReg rt) with
        | .ok _ m' => mmuNextOk (m'.setReg rn addr true) pc
        | .fault m' _ => .running m'
    | some (.ldr64Reg rt rn rm) =>
        let va := m.cpu.getReg rn true + m.cpu.getReg rm
        match mmuLoad64Cached m va with
        | .ok v m' => mmuNextOk (m'.setReg rt v) pc
        | .fault m' _ => .running m'
    | some (.str64Reg rt rn rm) =>
        let va := m.cpu.getReg rn true + m.cpu.getReg rm
        match mmuStore64Cached m va (m.cpu.getReg rt) with
        | .ok _ m' => mmuNextOk m' pc
        | .fault m' _ => .running m'
    | some (.ldr32Reg rt rn rm) =>
        let va := m.cpu.getReg rn true + m.cpu.getReg rm
        match mmuLoad32Cached m va with
        | .ok v m' => mmuNextOk (m'.setReg rt v) pc
        | .fault m' _ => .running m'
    | some (.str32Reg rt rn rm) =>
        let va := m.cpu.getReg rn true + m.cpu.getReg rm
        match mmuStore32Cached m va (m.cpu.getReg rt) with
        | .ok _ m' => mmuNextOk m' pc
        | .fault m' _ => .running m'
    | _ => stepSystemWithSysRegs m takeSvc

end Arm64
