-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! HCR_EL2.BSU/FB controls: barrier shareability upgrade for EL0/EL1
    DMB/DSB instructions, E2H+TGE effective BSU suppression, force-broadcast
    upgrade of EL1 Non-shareable TLBI instructions to ForcedISH, and recorded
    effective barrier shareability / TLBI broadcast domains. -/

def hbtState (el : ExceptionLevel) (w : UInt32) (hcr : UInt64 := 0)
    (tlb : TlbState := {}) (lastTlbi : TlbiBroadcast := .nonShareable) :
    MachineState :=
  { cpu := { pc := 0x2000
             mem := (Memory.zero.write32 0x2000 w).write32 0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 }
    tlb := tlb, lastTlbiBroadcast := lastTlbi }

def hbtRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def hbtDmb (opt : UInt32) : Instr := .vFp (.misc (.barrierOp .dmb opt))
def hbtDsb (opt : UInt32) : Instr := .vFp (.misc (.barrierOp .dsb opt))
def hbtIsb : Instr := .vFp (.misc (.barrierOp .isb 0xF))
def hbtSb : Instr := .vFp (.misc (.barrierOp .sb 0))
def hbtTlbi (isVa isInner : Bool) (rt : Reg) : Instr :=
  .vFp (.misc (.tlbi isVa isInner rt))
def hbtTlbOp (op2 : UInt32) (isInner : Bool) (rt : Reg) : Instr :=
  .vFp (.misc (.tlbiOp op2 isInner rt))

def hbtTlb : TlbState :=
  { entries :=
      [ { vaPage := 0x1000, paPage := 0xA000 }
      , { vaPage := 0x2000, paPage := 0xB000 } ] }

theorem hcr_fb_bsu_constants_and_mask :
    hcrFbBit = 0x200 ∧
    hcrBsuShift = 10 ∧
    hcrBsuMask = 0xC00 ∧
    hcrEl2ValidMask = 0xFFFEFF3F9FFFFFFF ∧
    readSysReg (writeSysReg ({} : MachineState) .hcrEl2
      0xFFFFFFFFFFFFFFFF) .hcrEl2 = 0xFFFEFF3F9FFFFFFF := by
  decide +kernel

theorem barrier_shareability_option_mapping :
    barrierOptionShareability 0x3 = 2 ∧
    barrierOptionShareability 0x2 = 2 ∧
    barrierOptionShareability 0x7 = 0 ∧
    barrierOptionShareability 0x6 = 0 ∧
    barrierOptionShareability 0xB = 1 ∧
    barrierOptionShareability 0xA = 1 ∧
    barrierOptionShareability 0xF = 3 ∧
    barrierOptionShareability 0xE = 3 ∧
    barrierBaseShareability .dmb 0xB = 1 ∧
    barrierBaseShareability .dsb 0x7 = 0 ∧
    barrierBaseShareability .dmb 0x3 = 2 ∧
    barrierBaseShareability .dsb 0xF = 3 ∧
    barrierBaseShareability .isb 0 = 3 ∧
    barrierBaseShareability .sb 0 = 3 ∧
    barrierBaseShareability .wfet 0 = 0 ∧
    decode? (encode (hbtDmb 0xB)) = some (hbtDmb 0xB) ∧
    encode (hbtDmb 0xB) = 0xD5033BBF ∧
    encode (hbtDsb 0x7) = 0xD503379F := by
  decide +kernel

theorem barrier_bsu_effective_combine :
    let mk (el : ExceptionLevel) (hcr : UInt64) : MachineState :=
      hbtState el 0 hcr
    let bsuOff := mk .el1 0
    let bsuIn := mk .el1 0x400
    let bsuOut := mk .el1 0x800
    let bsuFull := mk .el1 0xC00
    hcrBsuEffective bsuIn = 1 ∧
    hcrBsuEffective bsuOut = 2 ∧
    hcrBsuEffective bsuFull = 3 ∧
    hcrBsuEffective (mk .el1 (0xC00 ||| hcrE2hBit ||| hcrTgeBit)) = 0 ∧
    hcrBsuEffective (mk .el1 (0xC00 ||| hcrE2hBit)) = 3 ∧
    hcrBsuEffective (mk .el1 (0xC00 ||| hcrTgeBit)) = 3 ∧
    barrierEffectiveShareability bsuOff .dmb 0xB = 1 ∧
    barrierEffectiveShareability bsuIn .dmb 0x7 = 1 ∧
    barrierEffectiveShareability bsuOut .dmb 0xB = 2 ∧
    barrierEffectiveShareability bsuFull .dmb 0x3 = 3 ∧
    barrierEffectiveShareability bsuIn .dmb 0x3 = 2 ∧
    barrierEffectiveShareability bsuOut .dsb 0x7 = 2 ∧
    barrierEffectiveShareability bsuFull .dsb 0x7 = 3 ∧
    barrierEffectiveShareability
      (mk .el1 (0xC00 ||| hcrE2hBit ||| hcrTgeBit)) .dmb 0x7 = 0 ∧
    barrierEffectiveShareability (mk .el0 0xC00) .dmb 0x7 = 3 ∧
    barrierEffectiveShareability (mk .el2 0xC00) .dmb 0x7 = 0 ∧
    barrierEffectiveShareability (mk .el3 0xC00) .dmb 0x7 = 0 := by
  decide +kernel

theorem hcr_bsu_barrier_execution_tracking :
    let rDmb := hbtRun (hbtState .el1 (encode (hbtDmb 0xB)) 0xC00)
    let rDsb := hbtRun (hbtState .el1 (encode (hbtDsb 0x7)) 0x800)
    let rEl0 := hbtRun (hbtState .el0 (encode (hbtDmb 0x7)) 0x800)
    let rEl2 := hbtRun (hbtState .el2 (encode (hbtDmb 0x7)) 0xC00)
    let rHost := hbtRun (hbtState .el1 (encode (hbtDmb 0x7))
      (0xC00 ||| hcrE2hBit ||| hcrTgeBit))
    let rIsb := hbtRun (hbtState .el1 (encode hbtIsb)
      (0x400 ||| hcrE2hBit ||| hcrTgeBit))
    let rSb := hbtRun (hbtState .el2 (encode hbtSb) 0)
    let nopState := { (hbtState .el1 (encode .nop) 0xC00) with
      lastBarrierKind := some .dsb, lastBarrierShareability := 2 }
    let rNop := hbtRun nopState
    rDmb.lastBarrierKind = some .dmb ∧
    rDmb.lastBarrierShareability = 3 ∧
    rDmb.cpu.pc = 0x2004 ∧
    rDsb.lastBarrierKind = some .dsb ∧
    rDsb.lastBarrierShareability = 2 ∧
    rEl0.lastBarrierKind = some .dmb ∧
    rEl0.lastBarrierShareability = 2 ∧
    rEl2.lastBarrierKind = some .dmb ∧
    rEl2.lastBarrierShareability = 0 ∧
    rHost.lastBarrierKind = some .dmb ∧
    rHost.lastBarrierShareability = 0 ∧
    rIsb.lastBarrierKind = some .isb ∧
    rIsb.lastBarrierShareability = 3 ∧
    rSb.lastBarrierKind = some .sb ∧
    rSb.lastBarrierShareability = 3 ∧
    rNop.lastBarrierKind = some .dsb ∧
    rNop.lastBarrierShareability = 2 ∧
    rNop.cpu.pc = 0x2004 := by
  native_decide

theorem tlbi_instr_broadcast_classification :
    tlbiOpInstrBroadcast 0x400 false = .outerShareable ∧
    tlbiOpInstrBroadcast 0x401 false = .outerShareable ∧
    tlbiOpInstrBroadcast 0x500 false = .nonShareable ∧
    tlbiOpInstrBroadcast 0x501 false = .innerShareable ∧
    tlbiOpInstrBroadcast 0x502 false = .outerShareable ∧
    tlbiOpInstrBroadcast 0x101 true = .innerShareable ∧
    tlbiOpInstrBroadcast 0x111 false = .outerShareable ∧
    tlbiOpInstrBroadcast 0x121 false = .nonShareable ∧
    tlbiOpInstrBroadcast 0x201 true = .innerShareable ∧
    tlbiOpInstrBroadcast 0x211 false = .outerShareable ∧
    tlbiOpInstrBroadcast 0x221 true = .nonShareable ∧
    tlbiOpInstrBroadcast 3 true = .innerShareable ∧
    tlbiOpInstrBroadcast 2 false = .nonShareable ∧
    tlbiOpInstrBroadcast 5 true = .innerShareable ∧
    tlbiOpInstrBroadcast 7 false = .nonShareable := by
  decide +kernel

theorem hcr_fb_tlbi_effective_broadcast :
    let mk (el : ExceptionLevel) (hcr : UInt64) : MachineState :=
      hbtState el 0 hcr
    tlbiEffectiveBroadcast (mk .el1 0) .nonShareable = .nonShareable ∧
    tlbiEffectiveBroadcast (mk .el1 hcrFbBit) .nonShareable =
      .forcedInnerShareable ∧
    tlbiEffectiveBroadcast (mk .el1 (hcrFbBit ||| hcrTgeBit)) .nonShareable =
      .nonShareable ∧
    tlbiEffectiveBroadcast (mk .el1 hcrFbBit) .innerShareable =
      .innerShareable ∧
    tlbiEffectiveBroadcast (mk .el1 hcrFbBit) .outerShareable =
      .outerShareable ∧
    tlbiEffectiveBroadcast (mk .el1 hcrFbBit) .fullSystem = .fullSystem ∧
    tlbiEffectiveBroadcast (mk .el2 hcrFbBit) .nonShareable =
      .nonShareable ∧
    tlbiEffectiveBroadcast (mk .el3 hcrFbBit) .nonShareable =
      .nonShareable ∧
    tlbiEffectiveBroadcast (mk .el0 hcrFbBit) .nonShareable =
      .nonShareable := by
  decide +kernel

theorem hcr_fb_tlbi_execution_tracking :
    let nsNoFb := hbtRun (hbtState .el1
      (encode (hbtTlbi false false (x 31))) 0 hbtTlb)
    let nsFb := hbtRun (hbtState .el1
      (encode (hbtTlbi false false (x 31))) hcrFbBit hbtTlb)
    let isFb := hbtRun (hbtState .el1
      (encode (hbtTlbi false true (x 31))) hcrFbBit hbtTlb)
    let osFb := hbtRun (hbtState .el1
      (encode (hbtTlbOp 0x400 false (x 31))) hcrFbBit hbtTlb)
    let asideNsFb := hbtRun (hbtState .el1
      (encode (hbtTlbOp 2 false (x 0))) hcrFbBit hbtTlb)
    let asideIsFb := hbtRun (hbtState .el1
      (encode (hbtTlbOp 2 true (x 0))) hcrFbBit hbtTlb)
    let rangeNsFb := hbtRun (hbtState .el1
      (encode (hbtTlbOp 0x121 false (x 0))) hcrFbBit hbtTlb)
    let rangeIsFb := hbtRun (hbtState .el1
      (encode (hbtTlbOp 0x101 true (x 0))) hcrFbBit hbtTlb)
    let rangeOsFb := hbtRun (hbtState .el1
      (encode (hbtTlbOp 0x111 false (x 0))) hcrFbBit hbtTlb)
    let el2NsFb := hbtRun (hbtState .el2
      (encode (hbtTlbi false false (x 31))) hcrFbBit hbtTlb)
    let el3NsFb := hbtRun (hbtState .el3
      (encode (hbtTlbi false false (x 31))) hcrFbBit hbtTlb)
    let el1TgeFb := hbtRun (hbtState .el1
      (encode (hbtTlbi false false (x 31))) (hcrFbBit ||| hcrTgeBit) hbtTlb)
    let trapPreserve := hbtRun (hbtState .el1
      (encode (hbtTlbi false false (x 31))) (hcrFbBit ||| hcrTtlbBit)
      hbtTlb .outerShareable)
    let vmalls2Is := hbtRun (hbtState .el2
      (encode (hbtTlbOp 0x501 false (x 31))) 0 hbtTlb)
    nsNoFb.lastTlbiBroadcast = .nonShareable ∧
    nsNoFb.tlb.entries.length = 0 ∧
    nsNoFb.cpu.pc = 0x2004 ∧
    nsFb.lastTlbiBroadcast = .forcedInnerShareable ∧
    nsFb.tlb.entries.length = 0 ∧
    isFb.lastTlbiBroadcast = .innerShareable ∧
    osFb.lastTlbiBroadcast = .outerShareable ∧
    asideNsFb.lastTlbiBroadcast = .forcedInnerShareable ∧
    asideIsFb.lastTlbiBroadcast = .innerShareable ∧
    rangeNsFb.lastTlbiBroadcast = .forcedInnerShareable ∧
    rangeIsFb.lastTlbiBroadcast = .innerShareable ∧
    rangeOsFb.lastTlbiBroadcast = .outerShareable ∧
    el2NsFb.lastTlbiBroadcast = .nonShareable ∧
    el3NsFb.lastTlbiBroadcast = .nonShareable ∧
    el1TgeFb.lastTlbiBroadcast = .nonShareable ∧
    trapPreserve.sys.currentEl = .el2 ∧
    trapPreserve.cpu.pc = 0x800400 ∧
    trapPreserve.lastTlbiBroadcast = .outerShareable ∧
    trapPreserve.tlb.entries.length = 2 ∧
    vmalls2Is.lastTlbiBroadcast = .innerShareable ∧
    vmalls2Is.cpu.pc = 0x2004 := by
  native_decide
