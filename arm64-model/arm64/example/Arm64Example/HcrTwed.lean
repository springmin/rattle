-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_TWED WFE* trap delay controls: HCR_EL2/SCTLR_EL1/EL2/SCR_EL3
    TWEDEn/TWEDEL fields, 2^(TWEDEL+8) minimum trap delay selection by trap
    target, host-EL0 SCTLR_EL2 selection, and recorded wait-trap delay for
    WFE/WFET versus WFI/WFIT. -/

def twedState (el : ExceptionLevel) (w : UInt32) (hcr : UInt64 := 0)
    (scr : UInt64 := 0) (sctlr1 : UInt64 := 0) (sctlr2 : UInt64 := 0)
    (cnt : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) 100
             mem := (Memory.zero.write32 0x2000 w).write32 0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true },
             hcrEl2 := hcr, scrEl3 := scr,
             sctlrEl1 := sctlr1, sctlrEl2 := sctlr2,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 }
    vtimer := { cntpct := cnt } }

def twedRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def twedWfeProgram : UInt32 := encode (.vFp (.misc (.hint 2)))
def twedWfiProgram : UInt32 := encode (.vFp (.misc (.hint 3)))
def twedWfetProgram : UInt32 := encode
  (.vFp (.misc (.barrierOp .wfet (x 1).val.toUInt32)))
def twedWfitProgram : UInt32 := encode
  (.vFp (.misc (.barrierOp .wfit (x 1).val.toUInt32)))

theorem hcr_twed_constants_and_mask :
    hcrTwedEnBit = 0x800000000000000 ∧
    hcrTwedelShift = 60 ∧
    hcrTwedelMask = 0xF000000000000000 ∧
    sctlrTwedEnBit = 0x200000000000 ∧
    sctlrTwedelShift = 46 ∧
    sctlrTwedelMask = 0x3C00000000000 ∧
    scrTwedEnBit = 0x20000000 ∧
    scrTwedelShift = 30 ∧
    scrTwedelMask = 0x3C0000000 ∧
    hcrEl2ValidMask = 0xFFFEFF3F9FFFFFFB ∧
    readSysReg (writeSysReg ({} : MachineState) .hcrEl2
      0xFFFFFFFFFFFFFFFF) .hcrEl2 = 0xFFFEFF3F9FFFFFFB := by
  decide +kernel

theorem twed_trap_delay_cycles :
    let mk (el : ExceptionLevel) (hcr scr s1 s2 : UInt64) : MachineState :=
      twedState el 0 hcr scr s1 s2
    let el1ToEl2 := mk .el1 (hcrTweBit ||| hcrTwedEnBit |||
      ((1 : UInt64) <<< 60)) 0 0 0
    let el1ToEl3 := mk .el1 0 (scrTweBit ||| scrTwedEnBit |||
      ((3 : UInt64) <<< 30)) 0 0
    let el0ToEl1 := mk .el0 0 0 (sctlrTwedEnBit |||
      ((5 : UInt64) <<< 46)) 0
    let el0HostToEl1 := mk .el0 (hcrE2hBit ||| hcrTgeBit) 0
      (sctlrTwedEnBit ||| ((2 : UInt64) <<< 46))
      (sctlrTwedEnBit ||| ((7 : UInt64) <<< 46))
    let noEnable := mk .el1 (hcrTweBit ||| ((4 : UInt64) <<< 60)) 0 0 0
    let noTrap := mk .el1 (hcrTwedEnBit ||| ((1 : UInt64) <<< 60)) 0 0 0
    wfeTrapDelayFor el1ToEl2 (waitTrapTarget el1ToEl2 true) = 512 ∧
    wfeTrapDelayFor el1ToEl3 (waitTrapTarget el1ToEl3 true) = 2048 ∧
    wfeTrapDelayFor el0ToEl1 (waitTrapTarget el0ToEl1 true) = 8192 ∧
    waitTrapTarget el0HostToEl1 true = .toEl1 ∧
    wfeTrapDelayFor el0HostToEl1 (waitTrapTarget el0HostToEl1 true) = 32768 ∧
    wfeTrapDelayFor noEnable (waitTrapTarget noEnable true) = 0 ∧
    waitTrapTarget noTrap true = .none ∧
    wfeTrapDelayFor noTrap (waitTrapTarget noTrap true) = 0 ∧
    wfeTrapDelayFor el1ToEl2 .none = 0 ∧
    hcrTwedelMask = 0xF000000000000000 ∧
    sctlrTwedelMask = 0x3C00000000000 ∧
    scrTwedelMask = 0x3C0000000 := by
  decide +kernel

theorem hcr_twed_wfe_trap_records_delay :
    let rWfe := twedRun (twedState .el1 twedWfeProgram
      (hcrTweBit ||| hcrTwedEnBit ||| ((2 : UInt64) <<< 60)))
    let rWfi := twedRun (twedState .el1 twedWfiProgram
      (hcrTwiBit ||| hcrTwedEnBit ||| ((2 : UInt64) <<< 60)))
    let rWfet := twedRun (twedState .el1 twedWfetProgram
      (hcrTweBit ||| hcrTwedEnBit ||| ((1 : UInt64) <<< 60)))
    let rWfetExpired := twedRun (twedState .el1 twedWfetProgram
      (hcrTweBit ||| hcrTwedEnBit ||| ((1 : UInt64) <<< 60)) 0 0 0 100)
    let rWfeNoTrap := twedRun (twedState .el1 twedWfeProgram
      (hcrTwedEnBit ||| ((2 : UInt64) <<< 60)))
    let rScr := twedRun (twedState .el1 twedWfeProgram 0
      (scrTweBit ||| scrTwedEnBit ||| ((3 : UInt64) <<< 30)))
    let rEl1 := twedRun (twedState .el0 twedWfeProgram 0 0
      (sctlrTwedEnBit ||| ((5 : UInt64) <<< 46)) 0)
    rWfe.sys.currentEl = .el2 ∧
    rWfe.sys.esrEl2 = esrForWaitTrap ∧
    rWfe.sys.elrEl2 = 0x2004 ∧
    rWfe.lastWaitTrapDelay = 1024 ∧
    rWfi.sys.currentEl = .el2 ∧
    rWfi.sys.esrEl2 = esrForWaitTrap ∧
    rWfi.lastWaitTrapDelay = 0 ∧
    rWfet.sys.currentEl = .el2 ∧
    rWfet.sys.esrEl2 = esrForWfxtTrap true (x 1) ∧
    rWfet.lastWaitTrapDelay = 512 ∧
    rWfetExpired.sys.currentEl = .el1 ∧
    rWfetExpired.cpu.pc = 0x2004 ∧
    rWfetExpired.lastWaitTrapDelay = 0 ∧
    rWfeNoTrap.sys.currentEl = .el1 ∧
    rWfeNoTrap.cpu.pc = 0x2004 ∧
    rWfeNoTrap.lastWaitTrapDelay = 0 ∧
    rScr.sys.currentEl = .el3 ∧
    rScr.cpu.pc = 0x600400 ∧
    rScr.sys.esrEl3 = esrForWaitTrap ∧
    rScr.lastWaitTrapDelay = 2048 ∧
    rEl1.sys.currentEl = .el1 ∧
    rEl1.sys.esrEl1 = esrForWaitTrap ∧
    rEl1.lastWaitTrapDelay = 8192 := by
  native_decide
