-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_SPECRES / FEAT_SPECRES2 prediction-restriction SYS instructions:
    CFPRCTX, DVPRCTX, CPPRCTX and COSPRCTX encodings, no-op execution,
    SCTLR_EL1/EL2.EnRCTX EL0 gating, HFGITR_EL2 bits 48-50/60 traps and
    HCR_EL2.NV EL1 trapping. -/

abbrev cfpInstr (rt : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.predRctx .cfp rt)))
abbrev dvpInstr (rt : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.predRctx .dvp rt)))
abbrev cppInstr (rt : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.predRctx .cpp rt)))
abbrev cospInstr (rt : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.predRctx .cosp rt)))

theorem specres_encodings :
    encode (cfpInstr (x 0)) = 0xD50B7380 ∧
    encode (dvpInstr (x 1)) = 0xD50B73A1 ∧
    encode (cppInstr (x 2)) = 0xD50B73E2 ∧
    encode (cospInstr (x 3)) = 0xD50B73C3 ∧
    decode? 0xD50B7380 = some (cfpInstr (x 0)) ∧
    decode? 0xD50B73A1 = some (dvpInstr (x 1)) ∧
    decode? 0xD50B73E2 = some (cppInstr (x 2)) ∧
    decode? 0xD50B73C3 = some (cospInstr (x 3)) ∧
    decode? (encode (cfpInstr (x 30))) = some (cfpInstr (x 30)) := by
  decide +kernel

def srState (el : ExceptionLevel) (w : UInt32) (x0 : UInt64 := 0)
    (sctlr1 sctlr2 scr hcr hfgitr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 0) x0
             mem := Memory.zero.write32 0x2000 w }
    sys := { currentEl := el, pstate := { el := el, i := true },
             sctlrEl1 := sctlr1, sctlrEl2 := sctlr2,
             scrEl3 := scr, hcrEl2 := hcr, hfgitrEl2 := hfgitr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def srRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem specres_el0_enrctx_and_noop :
    let cfp := encode (cfpInstr (x 0))
    let dvp := encode (dvpInstr (x 1))
    let cpp := encode (cppInstr (x 2))
    let cosp := encode (cospInstr (x 3))
    let denied := srRun (srState .el0 cfp 0x1234)
    let tgeDenied := srRun (srState .el0 cfp 0x1234 0 0 0 hcrTgeBit 0)
    let allowed := srRun (srState .el0 cfp 0x1234
      (sctlrEnRctxBit) 0 0 0 0)
    let allowedDvp := srRun (srState .el0 (dvp ||| 1) 0x2233
      (sctlrEnRctxBit) 0 0 0 0)
    let allowedCpp := srRun (srState .el0 (cpp ||| 2) 0x3344
      (sctlrEnRctxBit) 0 0 0 0)
    let allowedCosp := srRun (srState .el0 (cosp ||| 3) 0x4455
      (sctlrEnRctxBit) 0 0 0 0)
    let hostDenied := srRun (srState .el0 cfp 0x1234 0 0 0
      (hcrE2hBit ||| hcrTgeBit) 0)
    let hostAllowed := srRun (srState .el0 cfp 0x1234 0
      (sctlrEnRctxBit) 0 (hcrE2hBit ||| hcrTgeBit) 0)
    denied.sys.currentEl = .el1 ∧
    denied.cpu.pc = 0x400400 ∧
    denied.sys.elrEl1 = 0x2000 ∧
    denied.sys.esrEl1 = esrForSysInstrTrapWord cfp ∧
    tgeDenied.sys.currentEl = .el2 ∧
    tgeDenied.cpu.pc = 0x800400 ∧
    tgeDenied.sys.esrEl2 = esrForSysInstrTrapWord cfp ∧
    allowed.sys.currentEl = .el0 ∧
    allowed.cpu.pc = 0x2004 ∧
    allowed.cpu.getReg (x 0) = 0x1234 ∧
    allowedDvp.sys.currentEl = .el0 ∧
    allowedDvp.cpu.pc = 0x2004 ∧
    allowedDvp.cpu.getReg (x 0) = 0x2233 ∧
    allowedCpp.sys.currentEl = .el0 ∧
    allowedCpp.cpu.pc = 0x2004 ∧
    allowedCpp.cpu.getReg (x 0) = 0x3344 ∧
    allowedCosp.sys.currentEl = .el0 ∧
    allowedCosp.cpu.pc = 0x2004 ∧
    allowedCosp.cpu.getReg (x 0) = 0x4455 ∧
    hostDenied.sys.currentEl = .el2 ∧
    hostDenied.cpu.pc = 0x800400 ∧
    hostDenied.sys.esrEl2 = esrForSysInstrTrapWord cfp ∧
    hostAllowed.sys.currentEl = .el0 ∧
    hostAllowed.cpu.pc = 0x2004 ∧
    hostAllowed.cpu.getReg (x 0) = 0x1234 := by
  native_decide

theorem specres_el1_fgt_and_nv_traps :
    let cfp := encode (cfpInstr (x 0))
    let dvp := encode (dvpInstr (x 1))
    let cpp := encode (cppInstr (x 2))
    let cosp := encode (cospInstr (x 3))
    let fgtCfp := srRun (srState .el1 cfp 0x1234 0 0 scrFgtenBit 0
      ((1 : UInt64) <<< 48))
    let fgtDvp := srRun (srState .el1 (dvp ||| 1) 0x1234 0 0 scrFgtenBit 0
      ((1 : UInt64) <<< 49))
    let fgtCpp := srRun (srState .el1 (cpp ||| 2) 0x1234 0 0 scrFgtenBit 0
      ((1 : UInt64) <<< 50))
    let fgtCosp := srRun (srState .el1 (cosp ||| 3) 0x1234 0 0 scrFgtenBit 0
      ((1 : UInt64) <<< 60))
    let noFgt := srRun (srState .el1 cfp 0x1234 0 0 scrFgtenBit 0 0)
    let nvTrap := srRun (srState .el1 cfp 0x1234 0 0 0 hcrNvBit 0)
    fgtCfp.sys.currentEl = .el2 ∧
    fgtCfp.cpu.pc = 0x800400 ∧
    fgtCfp.sys.esrEl2 = esrForSysInstrTrapWord cfp ∧
    fgtDvp.sys.currentEl = .el2 ∧
    fgtDvp.sys.esrEl2 = esrForSysInstrTrapWord (dvp ||| 1) ∧
    fgtCpp.sys.currentEl = .el2 ∧
    fgtCpp.sys.esrEl2 = esrForSysInstrTrapWord (cpp ||| 2) ∧
    fgtCosp.sys.currentEl = .el2 ∧
    fgtCosp.sys.esrEl2 = esrForSysInstrTrapWord (cosp ||| 3) ∧
    noFgt.sys.currentEl = .el1 ∧
    noFgt.cpu.pc = 0x2004 ∧
    noFgt.cpu.getReg (x 0) = 0x1234 ∧
    nvTrap.sys.currentEl = .el2 ∧
    nvTrap.cpu.pc = 0x800400 ∧
    nvTrap.sys.esrEl2 = esrForSysInstrTrapWord cfp := by
  native_decide
