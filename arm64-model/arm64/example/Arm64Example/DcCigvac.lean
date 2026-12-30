-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! DC CIGVAC and DC CIGDVAC (FEAT_MTE cache clean/invalidate by VA to PoC):
    encoding/decoding, access and EL2 trap rules (UCI, TPCP, HFGITR_EL2.DCCIVAC),
    and cacheless no-op execution preserving data and allocation tags. -/

def dcCigInstr (op : UInt32) (rt : Reg) : Instr :=
  .vFp (.misc (.dcSetWay op rt))

theorem dc_cigvac_cigdvac_encodings :
    encode (dcCigInstr 16 (x 0)) = 0xD50B7E60 ∧
    encode (dcCigInstr 16 (x 5)) = 0xD50B7E65 ∧
    encode (dcCigInstr 16 (x 31)) = 0xD50B7E7F ∧
    encode (dcCigInstr 17 (x 0)) = 0xD50B7EA0 ∧
    encode (dcCigInstr 17 (x 5)) = 0xD50B7EA5 ∧
    encode (dcCigInstr 17 (x 31)) = 0xD50B7EBF ∧
    decode? 0xD50B7E60 = some (dcCigInstr 16 (x 0)) ∧
    decode? 0xD50B7E65 = some (dcCigInstr 16 (x 5)) ∧
    decode? 0xD50B7E7F = some (dcCigInstr 16 (x 31)) ∧
    decode? 0xD50B7EA0 = some (dcCigInstr 17 (x 0)) ∧
    decode? 0xD50B7EA5 = some (dcCigInstr 17 (x 5)) ∧
    decode? 0xD50B7EBF = some (dcCigInstr 17 (x 31)) ∧
    dcCacheTrapFields 16 = (3, 14, 3) ∧
    dcCacheTrapFields 17 = (3, 14, 5) ∧
    dcCacheFgtBit 16 = 10 ∧
    dcCacheFgtBit 17 = 10 ∧
    dcCacheIsPoc 16 = true ∧
    dcCacheIsPoc 17 = true ∧
    dcCacheIsPou 16 = false ∧
    dcCacheIsPou 17 = false ∧
    dcCacheEl0Privileged 16 = false ∧
    dcCacheEl0Privileged 17 = false ∧
    esrForDcCacheTrap 16 (x 0) = 0x6317F980 ∧
    esrForDcCacheTrap 16 (x 5) = 0x6317F985 ∧
    esrForDcCacheTrap 17 (x 5) = 0x6317FA85 ∧
    esrForDcCacheTrap 17 (x 31) = 0x6317FA9F := by
  decide +kernel

def dcCigProgram (op : UInt32) : Memory :=
  (Memory.zero.write32 0x2000 (encode (dcCigInstr op (x 1)))).write32
    0x2004 (encode .nop)

def dcCigMachine (el : ExceptionLevel) (op : UInt32)
    (hcr : UInt64 := 0) (sctlr : UInt64 := 0)
    (scr : UInt64 := 0) (hfgitr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000, mem := dcCigProgram op,
             regs := RegFile.zero.set (x 1) 0x3000 }
    sys := { currentEl := el, pstate := { el := el, i := true },
             hcrEl2 := hcr, sctlrEl1 := sctlr, scrEl3 := scr,
             hfgitrEl2 := hfgitr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def dcCigRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def dcCigFgtBit : UInt64 := (1 : UInt64) <<< 10

def dcCigNoopState (op : UInt32) : MachineState :=
  let base := dcCigMachine .el1 op
  let cpu0 := (base.cpu.setMteTag 0x3000 7).setMteTag 0x3010 12
  let cpu := { cpu0 with
      mem := (cpu0.mem.write64 0x3000 0x1122334455667788).write64
        0x3010 0xAABBCCDDEEFF0011 }
  { base with cpu := cpu }

theorem dc_cigvac_cigdvac_noop :
    let a := dcCigRun (dcCigNoopState 16)
    let b := dcCigRun (dcCigNoopState 17)
    a.sys.currentEl = .el1 ∧ a.cpu.pc = 0x2004 ∧
    a.cpu.mem.read64 0x3000 = 0x1122334455667788 ∧
    a.cpu.mem.read64 0x3010 = 0xAABBCCDDEEFF0011 ∧
    a.cpu.getMteTag 0x3000 = 7 ∧ a.cpu.getMteTag 0x3010 = 12 ∧
    b.sys.currentEl = .el1 ∧ b.cpu.pc = 0x2004 ∧
    b.cpu.mem.read64 0x3000 = 0x1122334455667788 ∧
    b.cpu.mem.read64 0x3010 = 0xAABBCCDDEEFF0011 ∧
    b.cpu.getMteTag 0x3000 = 7 ∧ b.cpu.getMteTag 0x3010 = 12 := by
  native_decide

theorem dc_cigvac_cigdvac_access_matrix :
    let el1A := dcCigRun (dcCigMachine .el1 16)
    let el1B := dcCigRun (dcCigMachine .el1 17)
    let el1PocA := dcCigRun (dcCigMachine .el1 16 (hcr := hcrTpcpBit))
    let el1PocB := dcCigRun (dcCigMachine .el1 17 (hcr := hcrTpcpBit))
    let el1FgtA := dcCigRun (dcCigMachine .el1 16
      (scr := scrFgtenBit) (hfgitr := dcCigFgtBit))
    let el1FgtB := dcCigRun (dcCigMachine .el1 17
      (scr := scrFgtenBit) (hfgitr := dcCigFgtBit))
    let el0NoUciA := dcCigRun (dcCigMachine .el0 16)
    let el0NoUciB := dcCigRun (dcCigMachine .el0 17)
    let el0UciA := dcCigRun (dcCigMachine .el0 16 (sctlr := sctlrUciBit))
    let el0UciB := dcCigRun (dcCigMachine .el0 17 (sctlr := sctlrUciBit))
    let el0PocA := dcCigRun (dcCigMachine .el0 16
      (hcr := hcrTpcpBit) (sctlr := sctlrUciBit))
    let el0PocB := dcCigRun (dcCigMachine .el0 17
      (hcr := hcrTpcpBit) (sctlr := sctlrUciBit))
    let el0FgtA := dcCigRun (dcCigMachine .el0 16
      (scr := scrFgtenBit) (hfgitr := dcCigFgtBit) (sctlr := sctlrUciBit))
    let el0FgtB := dcCigRun (dcCigMachine .el0 17
      (scr := scrFgtenBit) (hfgitr := dcCigFgtBit) (sctlr := sctlrUciBit))
    let el1NoBit := dcCigRun (dcCigMachine .el1 16
      (scr := scrFgtenBit) (hfgitr := (1 : UInt64) <<< 0))
    let el2Ignore := dcCigRun (dcCigMachine .el2 16
      (hcr := hcrTpcpBit) (scr := scrFgtenBit) (hfgitr := dcCigFgtBit))
    el1A.sys.currentEl = .el1 ∧ el1A.cpu.pc = 0x2004 ∧
    el1B.sys.currentEl = .el1 ∧ el1B.cpu.pc = 0x2004 ∧
    el1PocA.sys.currentEl = .el2 ∧ el1PocA.cpu.pc = 0x800400 ∧
    el1PocA.sys.elrEl2 = 0x2004 ∧
    el1PocA.sys.esrEl2 = esrForDcCacheTrap 16 (x 1) ∧
    el1PocB.sys.currentEl = .el2 ∧
    el1PocB.sys.esrEl2 = esrForDcCacheTrap 17 (x 1) ∧
    el1FgtA.sys.currentEl = .el2 ∧
    el1FgtA.sys.esrEl2 = esrForDcCacheTrap 16 (x 1) ∧
    el1FgtB.sys.currentEl = .el2 ∧
    el1FgtB.sys.esrEl2 = esrForDcCacheTrap 17 (x 1) ∧
    el0NoUciA.sys.currentEl = .el1 ∧ el0NoUciA.cpu.pc = 0x400400 ∧
    el0NoUciA.sys.esrEl1 = esrForUndefinedInstruction ∧
    el0NoUciB.sys.currentEl = .el1 ∧ el0NoUciB.cpu.pc = 0x400400 ∧
    el0NoUciB.sys.esrEl1 = esrForUndefinedInstruction ∧
    el0UciA.sys.currentEl = .el0 ∧ el0UciA.cpu.pc = 0x2004 ∧
    el0UciB.sys.currentEl = .el0 ∧ el0UciB.cpu.pc = 0x2004 ∧
    el0PocA.sys.currentEl = .el2 ∧
    el0PocA.sys.esrEl2 = esrForDcCacheTrap 16 (x 1) ∧
    el0PocA.sys.spsrEl2.el = .el0 ∧
    el0PocB.sys.currentEl = .el2 ∧
    el0PocB.sys.esrEl2 = esrForDcCacheTrap 17 (x 1) ∧
    el0FgtA.sys.currentEl = .el2 ∧
    el0FgtA.sys.esrEl2 = esrForDcCacheTrap 16 (x 1) ∧
    el0FgtB.sys.currentEl = .el2 ∧
    el0FgtB.sys.esrEl2 = esrForDcCacheTrap 17 (x 1) ∧
    el1NoBit.sys.currentEl = .el1 ∧ el1NoBit.cpu.pc = 0x2004 ∧
    el2Ignore.sys.currentEl = .el2 ∧ el2Ignore.cpu.pc = 0x2004 := by
  native_decide
