-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Tagged DC cache-maintenance variants: privileged DC IGVAC/IGDVAC and
    set/way DC IGSW/IGDSW/CGSW/CGDSW/CIGSW/CIGDSW encoding/decoding, EL0
    privilege traps, HCR_EL2.TSW/TPCP and HFGITR_EL2 fine-grained traps. -/

def dcMteInstr (op : UInt32) (rt : Reg) : Instr :=
  .vFp (.misc (.dcSetWay op rt))

theorem dc_mte_priv_encodings :
    encode (dcMteInstr 24 (x 5)) = 0xD5087665 ∧
    encode (dcMteInstr 25 (x 5)) = 0xD50876A5 ∧
    encode (dcMteInstr 26 (x 5)) = 0xD5087685 ∧
    encode (dcMteInstr 27 (x 5)) = 0xD50876C5 ∧
    encode (dcMteInstr 28 (x 5)) = 0xD5087A85 ∧
    encode (dcMteInstr 29 (x 5)) = 0xD5087AC5 ∧
    encode (dcMteInstr 30 (x 5)) = 0xD5087E85 ∧
    encode (dcMteInstr 31 (x 5)) = 0xD5087EC5 ∧
    decode? 0xD5087665 = some (dcMteInstr 24 (x 5)) ∧
    decode? 0xD50876A5 = some (dcMteInstr 25 (x 5)) ∧
    decode? 0xD5087685 = some (dcMteInstr 26 (x 5)) ∧
    decode? 0xD50876C5 = some (dcMteInstr 27 (x 5)) ∧
    decode? 0xD5087A85 = some (dcMteInstr 28 (x 5)) ∧
    decode? 0xD5087AC5 = some (dcMteInstr 29 (x 5)) ∧
    decode? 0xD5087E85 = some (dcMteInstr 30 (x 5)) ∧
    decode? 0xD5087EC5 = some (dcMteInstr 31 (x 5)) := by
  decide +kernel

theorem dc_mte_priv_fields_and_esr :
    dcCacheTrapFields 24 = (0, 6, 3) ∧
    dcCacheTrapFields 25 = (0, 6, 5) ∧
    dcCacheTrapFields 26 = (0, 6, 4) ∧
    dcCacheTrapFields 27 = (0, 6, 6) ∧
    dcCacheTrapFields 28 = (0, 10, 4) ∧
    dcCacheTrapFields 29 = (0, 10, 6) ∧
    dcCacheTrapFields 30 = (0, 14, 4) ∧
    dcCacheTrapFields 31 = (0, 14, 6) ∧
    dcCacheFgtBit 24 = 10 ∧ dcCacheFgtBit 25 = 10 ∧
    dcCacheFgtBit 26 = 4 ∧ dcCacheFgtBit 27 = 4 ∧
    dcCacheFgtBit 28 = 5 ∧ dcCacheFgtBit 29 = 5 ∧
    dcCacheFgtBit 30 = 6 ∧ dcCacheFgtBit 31 = 6 ∧
    dcIsSetWayOp 24 = false ∧ dcIsSetWayOp 25 = false ∧
    dcIsSetWayOp 26 = true ∧ dcIsSetWayOp 31 = true ∧
    dcCacheIsPoc 24 = true ∧ dcCacheIsPoc 25 = true ∧
    dcCacheIsPoc 26 = false ∧ dcCacheIsPoc 31 = false ∧
    dcCacheEl0Privileged 24 = true ∧ dcCacheEl0Privileged 25 = true ∧
    esrForDcCacheTrap 24 (x 5) = 0x6311D985 ∧
    esrForDcCacheTrap 25 (x 5) = 0x6311DA85 ∧
    esrForDcSetWayTrap 26 (x 5) = 0x6311DA05 ∧
    esrForDcSetWayTrap 27 (x 5) = 0x6311DB05 ∧
    esrForDcSetWayTrap 28 (x 5) = 0x6311EA05 ∧
    esrForDcSetWayTrap 29 (x 5) = 0x6311EB05 ∧
    esrForDcSetWayTrap 30 (x 5) = 0x6311FA05 ∧
    esrForDcSetWayTrap 31 (x 5) = 0x6311FB05 := by
  decide +kernel

def dcMteProgram (op : UInt32) : Memory :=
  (Memory.zero.write32 0x2000 (encode (dcMteInstr op (x 5)))).write32
    0x2004 (encode .nop)

def dcMteMachine (el : ExceptionLevel) (op : UInt32)
    (hcr : UInt64 := 0) (sctlr : UInt64 := 0)
    (scr : UInt64 := 0) (hfgitr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000, mem := dcMteProgram op,
             regs := RegFile.zero.set (x 5) 0x8000000000003000 }
    sys := { currentEl := el, pstate := { el := el, i := true },
             hcrEl2 := hcr, sctlrEl1 := sctlr, scrEl3 := scr,
             hfgitrEl2 := hfgitr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def dcMteRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def dcMtePocChecks : Bool :=
  [((24 : UInt32), ((1 : UInt64) <<< 10), (0x6311D985 : UInt32)),
   ((25 : UInt32), ((1 : UInt64) <<< 10), (0x6311DA85 : UInt32))].all
    fun (op, fgt, esr) =>
    let el1 := dcMteRun (dcMteMachine .el1 op)
    let el1Poc := dcMteRun (dcMteMachine .el1 op (hcr := hcrTpcpBit))
    let el1Fgt := dcMteRun (dcMteMachine .el1 op
      (scr := scrFgtenBit) (hfgitr := fgt))
    let el0 := dcMteRun (dcMteMachine .el0 op (sctlr := sctlrUciBit))
    let el2 := dcMteRun (dcMteMachine .el2 op
      (hcr := hcrTpcpBit) (scr := scrFgtenBit) (hfgitr := fgt))
    el1.sys.currentEl == .el1 && el1.cpu.pc == 0x2004 &&
    el1Poc.sys.currentEl == .el2 && el1Poc.cpu.pc == 0x800400 &&
    el1Poc.sys.elrEl2 == 0x2004 && el1Poc.sys.esrEl2 == esr &&
    el1Fgt.sys.currentEl == .el2 && el1Fgt.sys.esrEl2 == esr &&
    el0.sys.currentEl == .el1 && el0.cpu.pc == 0x400400 &&
    el0.sys.esrEl1 == esrForUndefinedInstruction &&
    el2.sys.currentEl == .el2 && el2.cpu.pc == 0x2004

def dcMteSetWayChecks : Bool :=
  [((26 : UInt32), ((1 : UInt64) <<< 4), (0x6311DA05 : UInt32)),
   ((27 : UInt32), ((1 : UInt64) <<< 4), (0x6311DB05 : UInt32)),
   ((28 : UInt32), ((1 : UInt64) <<< 5), (0x6311EA05 : UInt32)),
   ((29 : UInt32), ((1 : UInt64) <<< 5), (0x6311EB05 : UInt32)),
   ((30 : UInt32), ((1 : UInt64) <<< 6), (0x6311FA05 : UInt32)),
   ((31 : UInt32), ((1 : UInt64) <<< 6), (0x6311FB05 : UInt32))].all
    fun (op, fgt, esr) =>
    let el1 := dcMteRun (dcMteMachine .el1 op)
    let el1Tsw := dcMteRun (dcMteMachine .el1 op (hcr := hcrTswBit))
    let el1Fgt := dcMteRun (dcMteMachine .el1 op
      (scr := scrFgtenBit) (hfgitr := fgt))
    let el0 := dcMteRun (dcMteMachine .el0 op (hcr := hcrTswBit))
    let el2 := dcMteRun (dcMteMachine .el2 op
      (hcr := hcrTswBit) (scr := scrFgtenBit) (hfgitr := fgt))
    el1.sys.currentEl == .el1 && el1.cpu.pc == 0x2004 &&
    el1Tsw.sys.currentEl == .el2 && el1Tsw.cpu.pc == 0x800400 &&
    el1Tsw.sys.elrEl2 == 0x2004 && el1Tsw.sys.esrEl2 == esr &&
    el1Fgt.sys.currentEl == .el2 && el1Fgt.sys.esrEl2 == esr &&
    el0.sys.currentEl == .el1 && el0.cpu.pc == 0x400400 &&
    el0.sys.esrEl1 == esr &&
    el2.sys.currentEl == .el2 && el2.cpu.pc == 0x2004

theorem dc_mte_priv_access_matrix :
    dcMtePocChecks = true ∧ dcMteSetWayChecks = true := by
  native_decide
