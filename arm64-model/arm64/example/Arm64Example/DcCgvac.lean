-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! DC CGVAC/CGDVAC/CGVAP/CGDVAP/CGVADP/CGDVADP (FEAT_MTE address-tagged
    cache clean/invalidate variants): encoding/decoding, access and EL2 trap
    rules (UCI, TPCP, HFGITR_EL2.DCCVAC/DCCVAP/DCCVADP), and cacheless no-op
    execution preserving data and allocation tags. -/

def dcCgInstr (op : UInt32) (rt : Reg) : Instr :=
  .vFp (.misc (.dcSetWay op rt))

theorem dc_cgvac_encodings :
    encode (dcCgInstr 18 (x 0)) = 0xD50B7A60 ∧
    encode (dcCgInstr 18 (x 31)) = 0xD50B7A7F ∧
    encode (dcCgInstr 19 (x 5)) = 0xD50B7AA5 ∧
    encode (dcCgInstr 20 (x 5)) = 0xD50B7C65 ∧
    encode (dcCgInstr 21 (x 31)) = 0xD50B7CBF ∧
    encode (dcCgInstr 22 (x 5)) = 0xD50B7D65 ∧
    encode (dcCgInstr 23 (x 31)) = 0xD50B7DBF ∧
    decode? 0xD50B7A60 = some (dcCgInstr 18 (x 0)) ∧
    decode? 0xD50B7AA5 = some (dcCgInstr 19 (x 5)) ∧
    decode? 0xD50B7C65 = some (dcCgInstr 20 (x 5)) ∧
    decode? 0xD50B7CBF = some (dcCgInstr 21 (x 31)) ∧
    decode? 0xD50B7D65 = some (dcCgInstr 22 (x 5)) ∧
    decode? 0xD50B7DBF = some (dcCgInstr 23 (x 31)) ∧
    dcCacheTrapFields 18 = (3, 10, 3) ∧
    dcCacheTrapFields 19 = (3, 10, 5) ∧
    dcCacheTrapFields 20 = (3, 12, 3) ∧
    dcCacheTrapFields 21 = (3, 12, 5) ∧
    dcCacheTrapFields 22 = (3, 13, 3) ∧
    dcCacheTrapFields 23 = (3, 13, 5) ∧
    dcCacheFgtBit 18 = 54 ∧ dcCacheFgtBit 19 = 54 ∧
    dcCacheFgtBit 20 = 8 ∧ dcCacheFgtBit 21 = 8 ∧
    dcCacheFgtBit 22 = 9 ∧ dcCacheFgtBit 23 = 9 ∧
    dcCacheIsPoc 18 = true ∧ dcCacheIsPoc 19 = true ∧
    dcCacheIsPoc 20 = true ∧ dcCacheIsPoc 21 = true ∧
    dcCacheIsPoc 22 = true ∧ dcCacheIsPoc 23 = true ∧
    dcCacheIsPou 18 = false ∧ dcCacheIsPou 19 = false ∧
    dcCacheIsPou 20 = false ∧ dcCacheIsPou 21 = false ∧
    dcCacheIsPou 22 = false ∧ dcCacheIsPou 23 = false ∧
    dcCacheEl0Privileged 18 = false ∧ dcCacheEl0Privileged 23 = false ∧
    esrForDcCacheTrap 18 (x 5) = 0x6317E985 ∧
    esrForDcCacheTrap 19 (x 5) = 0x6317EA85 ∧
    esrForDcCacheTrap 20 (x 5) = 0x6317F185 ∧
    esrForDcCacheTrap 21 (x 5) = 0x6317F285 ∧
    esrForDcCacheTrap 22 (x 5) = 0x6317F585 ∧
    esrForDcCacheTrap 23 (x 5) = 0x6317F685 := by
  decide +kernel

def dcCgProgram (op : UInt32) : Memory :=
  (Memory.zero.write32 0x2000 (encode (dcCgInstr op (x 5)))).write32
    0x2004 (encode .nop)

def dcCgMachine (el : ExceptionLevel) (op : UInt32)
    (hcr : UInt64 := 0) (sctlr : UInt64 := 0)
    (scr : UInt64 := 0) (hfgitr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000, mem := dcCgProgram op,
             regs := RegFile.zero.set (x 5) 0x3000 }
    sys := { currentEl := el, pstate := { el := el, i := true },
             hcrEl2 := hcr, sctlrEl1 := sctlr, scrEl3 := scr,
             hfgitrEl2 := hfgitr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def dcCgRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def dcCgChecks : Bool :=
  let items : List (UInt32 × UInt64 × UInt32) :=
    [ (18, (1 : UInt64) <<< 54, 0x6317E985),
      (19, (1 : UInt64) <<< 54, 0x6317EA85),
      (20, (1 : UInt64) <<< 8, 0x6317F185),
      (21, (1 : UInt64) <<< 8, 0x6317F285),
      (22, (1 : UInt64) <<< 9, 0x6317F585),
      (23, (1 : UInt64) <<< 9, 0x6317F685) ]
  items.all fun (op, fgt, esr) =>
    let el1 := dcCgRun (dcCgMachine .el1 op)
    let el1Poc := dcCgRun (dcCgMachine .el1 op (hcr := hcrTpcpBit))
    let el1Fgt := dcCgRun (dcCgMachine .el1 op
      (scr := scrFgtenBit) (hfgitr := fgt))
    let el1NoBit := dcCgRun (dcCgMachine .el1 op
      (scr := scrFgtenBit) (hfgitr := (1 : UInt64) <<< 0))
    let el0NoUci := dcCgRun (dcCgMachine .el0 op)
    let el0Uci := dcCgRun (dcCgMachine .el0 op (sctlr := sctlrUciBit))
    let el0Poc := dcCgRun (dcCgMachine .el0 op
      (hcr := hcrTpcpBit) (sctlr := sctlrUciBit))
    let el0Fgt := dcCgRun (dcCgMachine .el0 op
      (scr := scrFgtenBit) (hfgitr := fgt) (sctlr := sctlrUciBit))
    let el2 := dcCgRun (dcCgMachine .el2 op
      (hcr := hcrTpcpBit) (scr := scrFgtenBit) (hfgitr := fgt))
    el1.sys.currentEl == .el1 && el1.cpu.pc == 0x2004 &&
    el1Poc.sys.currentEl == .el2 && el1Poc.cpu.pc == 0x800400 &&
    el1Poc.sys.elrEl2 == 0x2004 && el1Poc.sys.esrEl2 == esr &&
    el1Fgt.sys.currentEl == .el2 && el1Fgt.sys.esrEl2 == esr &&
    el1NoBit.sys.currentEl == .el1 && el1NoBit.cpu.pc == 0x2004 &&
    el0NoUci.sys.currentEl == .el1 && el0NoUci.cpu.pc == 0x400400 &&
    el0NoUci.sys.esrEl1 == esrForUndefinedInstruction &&
    el0Uci.sys.currentEl == .el0 && el0Uci.cpu.pc == 0x2004 &&
    el0Poc.sys.currentEl == .el2 && el0Poc.sys.esrEl2 == esr &&
    el0Poc.sys.spsrEl2.el == .el0 &&
    el0Fgt.sys.currentEl == .el2 && el0Fgt.sys.esrEl2 == esr &&
    el2.sys.currentEl == .el2 && el2.cpu.pc == 0x2004

theorem dc_cgvac_access_matrix : dcCgChecks = true := by
  native_decide

def dcCgNoopState (op : UInt32) : MachineState :=
  let base := dcCgMachine .el1 op
  let cpu0 := (base.cpu.setMteTag 0x3000 7).setMteTag 0x3010 12
  let cpu := { cpu0 with
      mem := (cpu0.mem.write64 0x3000 0x1122334455667788).write64
        0x3010 0xAABBCCDDEEFF0011 }
  { base with cpu := cpu }

def dcCgNoopChecks : Bool :=
  [18, 19, 20, 21, 22, 23].all fun op =>
    let a := dcCgRun (dcCgNoopState op)
    a.sys.currentEl == .el1 && a.cpu.pc == 0x2004 &&
    a.cpu.mem.read64 0x3000 == 0x1122334455667788 &&
    a.cpu.mem.read64 0x3010 == 0xAABBCCDDEEFF0011 &&
    a.cpu.getMteTag 0x3000 == 7 && a.cpu.getMteTag 0x3010 == 12

theorem dc_cgvac_noop_preserves : dcCgNoopChecks = true := by
  native_decide
