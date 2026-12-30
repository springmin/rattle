-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_WFxT timed wait instructions WFET/WFIT: encodings, register operand,
    WFx trap ESR, timeout completion, and EL0/EL1/EL2/EL3 trap routing. -/

abbrev wfxtInstr (isWfe : Bool) (rt : Reg) : Instr :=
  .vFp (.misc (.barrierOp (if isWfe then .wfet else .wfit) rt.val.toUInt32))

theorem wfxt_encodings :
    encode (wfxtInstr true (x 5)) = 0xD5031005 ∧
    encode (wfxtInstr false (x 5)) = 0xD5031025 ∧
    encode (wfxtInstr true (x 31)) = 0xD503101F ∧
    encode (wfxtInstr false (x 31)) = 0xD503103F ∧
    decode? 0xD5031005 = some (wfxtInstr true (x 5)) ∧
    decode? 0xD5031025 = some (wfxtInstr false (x 5)) ∧
    decode? 0xD503101F = some (wfxtInstr true (x 31)) ∧
    decode? 0xD503103F = some (wfxtInstr false (x 31)) ∧
    esrForWfxtTrap true (x 1) = 0x07E00027 ∧
    esrForWfxtTrap false (x 1) = 0x07E00026 ∧
    esrForWfxtTrap true (x 31) = 0x07E003E7 ∧
    esrForWfxtTrap false (x 31) = 0x07E003E6 := by
  decide +kernel

def wfxtState (el : ExceptionLevel) (isWfe : Bool) (rt : Reg) (timeout : UInt64)
    (hcr : UInt64 := 0) (sctlr : UInt64 := 0) (scr : UInt64 := 0)
    (cnt : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000,
             mem := (Memory.zero.write32 0x2000 (encode (wfxtInstr isWfe rt))).write32
               0x2004 (encode .nop),
             regs := RegFile.zero.set rt timeout }
    sys := { currentEl := el, pstate := { el := el },
             hcrEl2 := hcr, sctlrEl1 := sctlr, scrEl3 := scr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 }
    vtimer := { cntpct := cnt } }

def wfxtRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem wfxt_trap_esr_and_routing :
    let el1Wfet := wfxtRun (wfxtState .el1 true (x 1) 100 (hcr := hcrTweBit))
    let el1Wfit := wfxtRun (wfxtState .el1 false (x 1) 100 (hcr := hcrTwiBit))
    let el1NoWfet := wfxtRun (wfxtState .el1 true (x 1) 100 (hcr := hcrTwiBit))
    let el1NoWfit := wfxtRun (wfxtState .el1 false (x 1) 100 (hcr := hcrTweBit))
    let el1ExpiredWfet := wfxtRun
      (wfxtState .el1 true (x 1) 100 (hcr := hcrTweBit) (cnt := 100))
    let el1ExpiredWfit := wfxtRun
      (wfxtState .el1 false (x 1) 100 (hcr := hcrTwiBit) (cnt := 200))
    let el0WfetEl1 := wfxtRun
      (wfxtState .el0 true (x 1) 100 (hcr := hcrTweBit))
    let el0WfitEl1 := wfxtRun
      (wfxtState .el0 false (x 1) 100 (hcr := hcrTwiBit))
    let el0WfetEl2 := wfxtRun
      (wfxtState .el0 true (x 1) 100 (hcr := hcrTweBit)
        (sctlr := sctlrNtweBit))
    let el0WfitEl2 := wfxtRun
      (wfxtState .el0 false (x 1) 100 (hcr := hcrTwiBit)
        (sctlr := sctlrNtwiBit))
    let el0WfetEl3 := wfxtRun
      (wfxtState .el0 true (x 1) 100 (scr := scrTweBit)
        (sctlr := sctlrNtweBit))
    let el0WfitEl3 := wfxtRun
      (wfxtState .el0 false (x 1) 100 (scr := scrTwiBit)
        (sctlr := sctlrNtwiBit))
    let el2Wfet := wfxtRun
      (wfxtState .el2 true (x 1) 100 (hcr := hcrTweBit))
    let el3Wfit := wfxtRun
      (wfxtState .el3 false (x 1) 100 (hcr := hcrTwiBit))
    let expiredEl0 := wfxtRun
      (wfxtState .el0 true (x 1) 50 (hcr := hcrTweBit) (cnt := 50))
    let xzrNoTrap := wfxtRun
      (wfxtState .el1 true (x 31) 0 (hcr := hcrTweBit) (cnt := 0))
    el1Wfet.sys.currentEl = .el2 ∧ el1Wfet.cpu.pc = 0x800400 ∧
    el1Wfet.sys.elrEl2 = 0x2004 ∧
    el1Wfet.sys.esrEl2 = esrForWfxtTrap true (x 1) ∧
    el1Wfet.sys.spsrEl2.el = .el1 ∧
    el1Wfit.sys.currentEl = .el2 ∧
    el1Wfit.sys.esrEl2 = esrForWfxtTrap false (x 1) ∧
    el1NoWfet.sys.currentEl = .el1 ∧ el1NoWfet.cpu.pc = 0x2004 ∧
    el1NoWfit.sys.currentEl = .el1 ∧ el1NoWfit.cpu.pc = 0x2004 ∧
    el1ExpiredWfet.sys.currentEl = .el1 ∧
    el1ExpiredWfet.cpu.pc = 0x2004 ∧
    el1ExpiredWfit.sys.currentEl = .el1 ∧
    el1ExpiredWfit.cpu.pc = 0x2004 ∧
    el0WfetEl1.sys.currentEl = .el1 ∧ el0WfetEl1.cpu.pc = 0x400400 ∧
    el0WfetEl1.sys.esrEl1 = esrForWfxtTrap true (x 1) ∧
    el0WfitEl1.sys.currentEl = .el1 ∧ el0WfitEl1.cpu.pc = 0x400400 ∧
    el0WfitEl1.sys.esrEl1 = esrForWfxtTrap false (x 1) ∧
    el0WfetEl2.sys.currentEl = .el2 ∧
    el0WfetEl2.sys.esrEl2 = esrForWfxtTrap true (x 1) ∧
    el0WfetEl2.sys.spsrEl2.el = .el0 ∧
    el0WfitEl2.sys.currentEl = .el2 ∧
    el0WfitEl2.sys.esrEl2 = esrForWfxtTrap false (x 1) ∧
    el0WfetEl3.sys.currentEl = .el3 ∧ el0WfetEl3.cpu.pc = 0x600400 ∧
    el0WfetEl3.sys.esrEl3 = esrForWfxtTrap true (x 1) ∧
    el0WfitEl3.sys.currentEl = .el3 ∧
    el0WfitEl3.sys.esrEl3 = esrForWfxtTrap false (x 1) ∧
    el2Wfet.sys.currentEl = .el2 ∧ el2Wfet.cpu.pc = 0x2004 ∧
    el3Wfit.sys.currentEl = .el3 ∧ el3Wfit.cpu.pc = 0x2004 ∧
    expiredEl0.sys.currentEl = .el0 ∧ expiredEl0.cpu.pc = 0x2004 ∧
    xzrNoTrap.sys.currentEl = .el1 ∧ xzrNoTrap.cpu.pc = 0x2004 := by
  native_decide
