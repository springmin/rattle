-- SPDX-License-Identifier: Apache-2.0
import Arm64.Exec.Step
import Arm64.Exec.SysReg
import Arm64.State.System

namespace Arm64

inductive SystemOutcome where
  | running (m : MachineState)
  | halted (code : Int)
  | fault (reason : String)
  | svc (m : MachineState) (imm : UInt32)

/-- Raise an IRQ in the GIC and deliver it through the EL1 IRQ vector when unmasked. -/
def deliverPendingIrq (m : MachineState) : MachineState :=
  let target := physicalInterruptTarget m .irq
  let nmiPending := (m.gic.pendingNmi?).isSome
  if interruptBlockedAt m .irq target nmiPending then m
  else
    match (if nmiPending then m.gic.pendingNmi? else m.gic.pendingIrq?) with
    | none => m
    | some _ =>
        let (_, gic') :=
          if nmiPending then m.gic.acknowledgeNmi else m.gic.acknowledge
        let src := svcSource m.sys.pstate
        let m' := { m with gic := gic' }
        takeException m' .irq src

/-- Deliver a pending Group0 GIC interrupt as a physical FIQ through the
    FIQ vector (routed to EL3 when SCR_EL3.FIQ=1 etc.) when unmasked. -/
def deliverPendingFiq (m : MachineState) : MachineState :=
  let target := physicalInterruptTarget m .fiq
  if interruptBlockedAt m .fiq target false then m
  else
    match m.gic.pendingFiq? with
    | none => m
    | some _ =>
        let (_, gic') := m.gic.acknowledgeFiq
        let src := svcSource m.sys.pstate
        let m' := { m with gic := gic' }
        takeException m' .fiq src

/-- Deliver the highest-priority pending physical interrupt: NMI
    Superpriority first, then Group0 FIQ, otherwise Group1 IRQ. -/
def deliverPendingPhysical (m : MachineState) : MachineState :=
  let m := deliverPendingPhysicalSerror m
  let targetI := physicalInterruptTarget m .irq
  if m.gic.pendingNmi?.isSome &&
      !interruptBlockedAt m .irq targetI true then
    deliverPendingIrq m
  else
    let targetF := physicalInterruptTarget m .fiq
    if m.gic.pendingFiq?.isSome &&
        !interruptBlockedAt m .fiq targetF false then
      deliverPendingFiq m
    else deliverPendingIrq m

def injectIrq (m : MachineState) (irq : Nat) : MachineState :=
  deliverPendingIrq { m with gic := m.gic.raiseIrq irq }

/-- Deliver pending virtual interrupts to EL1/EL0. Virtual IRQ/FIQ/SError
    always enter EL1 and are gated by HCR_EL2.IMO/FMO/AMO plus VI/VF/VSE,
    TGE=0 and the corresponding DAIF mask. SError takes highest priority,
    followed by FIQ then IRQ. -/
def deliverPendingVirtualInterrupt (m : MachineState) : MachineState :=
  let src := svcSource m.sys.pstate
  if !m.sys.pstate.a && virtualSerrorPending m then
    let esr := (m.sys.fgt2.vsesrEl2 &&& vsesrSyndromeMask).toUInt32
    takeExceptionToEl1 (clearVirtualSerrorPending m) .serror src esr
  else if virtualFiqPending m &&
      !interruptBlockedAt m .fiq .el1 (virtualFiqSuperpriority m) then
    takeExceptionToEl1 m .fiq src
  else if virtualIrqPending m &&
      !interruptBlockedAt m .irq .el1 (virtualIrqSuperpriority m) then
    takeExceptionToEl1 m .irq src
  else m

/-- Advance the physical and virtual generic timers by one tick and route
    their interrupts. Physical timer expiry raises PPI 30 in the physical GIC.
    Virtual timer expiry is injected as a virtual IRQ to EL1 when IMO=1 and
    TGE=0; otherwise it is presented as physical PPI 27 through the GIC.
    HCR_EL2.VI/VF/VSE forced virtual interrupts are delivered after physical
    interrupts are serviced. -/
def tickAndService (m : MachineState) (delta : UInt64 := 1) : MachineState :=
  let mPmu := speServicePending (speAdvanceTick
    (amuAdvanceTick (pmuServicePending
      (brbFreezeOnPmuOverflow (pmuAdvanceTick m delta))) delta) delta)
  let timer' := mPmu.timer.advance delta
  let vtimer' := mPmu.vtimer.advance delta
  let m0 := syncPhysicalTimerStatus
    { mPmu with timer := timer', vtimer := vtimer' }
  let gic1 := if physicalTimerPending m0 then m0.gic.raiseIrq 30 else m0.gic
  let gic1s :=
    if securePhysicalTimerPending m0 then gic1.raiseIrq 29 else gic1
  let gic1h :=
    if hypervisorPhysicalTimerPending m0 then gic1s.raiseIrq 26 else gic1s
  let m1 := { m0 with gic := gic1h }
  let higherSerrPending := m1.serrorPending || virtualSerrorPending m1
  let mDone :=
    if mPmu.virtGuestMode then
      deliverPendingPhysical m1
    else
      let gic2 :=
        if virtualTimerPending m1 && !virtualIrqRoutingEnabled m1 then
          m1.gic.raiseIrq 27
        else m1.gic
      let gic2h :=
        if hypervisorVirtualTimerPending m1 then gic2.raiseIrq 28 else gic2
      let m2 := { m1 with gic := gic2h }
      deliverPendingVirtualInterrupt (deliverPendingPhysical m2)
  if higherSerrPending then mDone else deliverPendingDelegatedSerror mDone

/-- ESR_EL2 value for a TLBI instruction trapped by HCR_EL2.TTLB (EC=0x18). -/
def esrForTlbiTrap (isVa isInner : Bool) (rt : Reg) : UInt32 :=
  let op2 : UInt32 := if isVa then 1 else 0
  let crm : UInt32 := if isInner then 3 else 7
  let rtField : UInt32 := if isVa then rt.val.toUInt32 else 31
  let iss : UInt32 :=
    (1 : UInt32) <<< 24 ||| (1 : UInt32) <<< 20 |||
    ((8 : UInt32) <<< 14) ||| (crm <<< 10) ||| (op2 <<< 7) ||| rtField
  (0x62000000 : UInt32) ||| iss

/-- HCR_EL2.TTLBIS traps EL1 Inner Shareable TLBI operations to EL2. -/
def ttlbisTrapsToEl2 (m : MachineState) (isInner : Bool) : Bool :=
  m.sys.currentEl == .el1 && isInner &&
    (m.sys.hcrEl2 &&& hcrTtlbisBit) != 0

/-- HCR_EL2.TTLBOS traps EL1 Outer Shareable TLBI operations to EL2. -/
def ttlbosTrapsToEl2 (m : MachineState) (isOs : Bool) : Bool :=
  m.sys.currentEl == .el1 && isOs &&
    (m.sys.hcrEl2 &&& hcrTtlbbosBit) != 0

/-- HFGITR_EL2 bit for TLBI VMALLE1/VAE1 inline and IS variants. -/
def tlbiFgtBit (isVa isInner : Bool) : Nat :=
  if !isVa then (if isInner then 28 else 42)
  else (if isInner then 29 else 43)

/-- Execute a TLBI instruction, trapping to EL2 when HCR_EL2.TTLB or the
    HFGITR_EL2 fine-grained trap bit applies. -/
def executeTlbi (m : MachineState) (s : State) (isVa isInner : Bool)
    (rt : Reg) : MachineState :=
  let m' := { m with cpu := s }
  if m.sys.currentEl == .el0 then
    takeException m' .synchronous .lowerA64 (esrForTlbiTrap isVa isInner rt)
  else if ttlbTrapsToEl2 m' || ttlbisTrapsToEl2 m' isInner ||
      hfgitrTrapsToEl2 m' (tlbiFgtBit isVa isInner) then
    takeExceptionToEl2 m' .synchronous .lowerA64 (esrForTlbiTrap isVa isInner rt)
  else
    let broadcast := tlbiEffectiveBroadcast m'
      (if isInner then .innerShareable else .nonShareable)
    let mOut :=
      if isVa then tlbiVae1 m' (s.getReg rt) else tlbiVmalle1 m'
    { mOut with lastTlbiBroadcast := broadcast }

/-- ESR_EL2 value for a trapped WFI/WFE instruction (EC=0x01). -/
def esrForWaitTrap : UInt32 := 0x06000000

/-- ESR_ELx for a trapped WFET/WFIT: EC=0x01, IL=1, CV=1, COND=0xE,
    RV=1, RN=Xt and TI=3 (WFET) or 2 (WFIT). -/
def esrForWfxtTrap (isWfe : Bool) (rt : Reg) : UInt32 :=
  (0x07E00000 : UInt32) ||| (if isWfe then (3 : UInt32) else 2) |||
    ((1 : UInt32) <<< 2) ||| ((rt.val.toUInt32 &&& 31) <<< 5)

/-- Execute a WFI/WFE or timed WFET/WFIT instruction, applying the
    EL1/EL2/EL3 trap matrix. WFxT instructions that have already reached
    their timeout value complete without trapping. -/
def executeWait (m : MachineState) (s : State) (kind : WaitKind)
    (timeout : UInt64) : MachineState :=
  let m' := { m with cpu := s }
  let isWfe := kind.isWfe
  let timed := kind.rn?.isSome
  if timed && m'.vtimer.cntpct >= timeout then
    { m' with lastWaitTrapDelay := 0 }
  else
    let esr : UInt32 :=
      match kind.rn? with
      | some rt => esrForWfxtTrap isWfe rt
      | none => esrForWaitTrap
    let target := waitTrapTarget m' isWfe
    let delay := if isWfe then wfeTrapDelayFor m' target else 0
    let mDelay := { m' with lastWaitTrapDelay := delay }
    match target with
    | .none => mDelay
    | .toEl1 => takeException mDelay .synchronous .lowerA64 esr
    | .toEl2 => takeExceptionToEl2 mDelay .synchronous .lowerA64 esr
    | .toEl3 => takeExceptionToEl3 mDelay .synchronous .lowerA64 esr

/-- ESR_EL2 value for an extended TLBI operation trapped by HCR_EL2.TTLB. -/
def esrForTlbiOpTrap (op2 : UInt32) (isInner : Bool) (rt : Reg) : UInt32 :=
  let isOs := op2 >= 0x400
  let isRange := op2 >= 0x100 && !isOs
  let idx := if isOs then op2 - 0x400
    else if isRange then op2 - 0x100 else op2
  let share := if isRange then idx / 16 else 0
  let variant := if isOs then idx
    else if isRange then idx % 16 else op2
  let crm : UInt32 :=
    if isOs then 1
    else if isRange then (if share == 0 then 2 else if share == 1 then 5 else 6)
    else if isInner then 3 else 7
  let iss : UInt32 :=
    (1 : UInt32) <<< 24 ||| (1 : UInt32) <<< 20 |||
    ((8 : UInt32) <<< 14) ||| (crm <<< 10) ||| ((variant &&& 7) <<< 7) |||
    rt.val.toUInt32
  (0x62000000 : UInt32) ||| iss

/-- HFGITR_EL2 bit for TLBI ASIDE1/VAAE1/VALE1/VAALE1 inline and IS variants. -/
def tlbiOpFgtBit (op2 : UInt32) (isInner : Bool) : Nat :=
  if op2 >= 0x400 then
    let variant := (op2 - 0x400) &&& 7
    if variant == 0 then 18 else if variant == 1 then 19
    else if variant == 2 then 20 else if variant == 3 then 21
    else if variant == 5 then 22 else 23
  else if op2 >= 0x100 then
    let idx := op2 - 0x100
    let share := idx / 16
    let variant := idx % 16
    let rank : Nat := ((variant + 1) / 2).toNat
    if share == 0 then 33 + rank
    else if share == 1 then 23 + rank
    else 37 + rank
  else
    let base := if op2 == 2 then 44 else if op2 == 3 then 45
      else if op2 == 5 then 46 else 47
    if isInner then base - 14 else base

/-- Apply the invalidation portion of an extended TLBI operation after
    privilege and trap checks have succeeded. -/
def applyTlbiOpInvalidate (m : MachineState) (s : State) (op2 : UInt32)
    (isInner : Bool) (rt : Reg) : MachineState :=
  let broadcast := tlbiEffectiveBroadcast m
    (tlbiOpInstrBroadcast op2 isInner)
  let mOut :=
    if op2 >= 0x400 then
      let variant := (op2 - 0x400) &&& 7
      if variant == 0 then tlbiVmalle1 m
      else if variant == 2 then
        let asid := (s.getReg rt >>> 48) &&& 0xFFFF
        tlbiAside1 m asid
      else tlbiVae1 m (s.getReg rt)
    else if op2 >= 0x100 then
      let value := s.getReg rt
      let tg := (value >>> 46) &&& 3
      if tg != 1 then m
      else
        let num := (value >>> 39) &&& 0x1F
        let scale := (value >>> 44) &&& 3
        let base := (value &&& 0x1FFFFFFFFF) <<< 12
        let shift : UInt64 := UInt64.ofNat (5 * scale.toNat + 13)
        let length : UInt64 := (num + 1) <<< shift
        { m with tlb := m.tlb.invalidateRange base length }
    else if op2 == 2 then
      let asid := (s.getReg rt >>> 48) &&& 0xFFFF
      tlbiAside1 m asid
    else tlbiVae1 m (s.getReg rt)
  { mOut with lastTlbiBroadcast := broadcast }

/-- Execute an extended TLBI operation (ASIDE1/VAAE1/VALE1/VAALE1 variants). -/
def executeTlbiOp (m : MachineState) (s : State) (op2 : UInt32)
    (isInner : Bool) (rt : Reg) : MachineState :=
  let m' := { m with cpu := s }
  if op2 >= 0x500 && op2 <= 0x502 then
    if m.sys.currentEl != .el2 && m.sys.currentEl != .el3 then
      raiseUndefinedInstruction m'
    else
      let broadcast := tlbiEffectiveBroadcast m'
        (tlbiOpInstrBroadcast op2 isInner)
      { m' with tlb := m'.tlb.clearStage2Dirty,
                 lastTlbiBroadcast := broadcast }
  else if op2 >= 0x200 && op2 < 0x400 && m.sys.currentEl != .el2 && m.sys.currentEl != .el3 then
    raiseUndefinedInstruction m'
  else if m.sys.currentEl == .el0 then
    takeException m' .synchronous .lowerA64 (esrForTlbiOpTrap op2 isInner rt)
  else if ttlbTrapsToEl2 m' || ttlbisTrapsToEl2 m' isInner ||
      ttlbosTrapsToEl2 m' ((op2 >= 0x400 && op2 <= 0x407) ||
        (op2 >= 0x110 && op2 <= 0x117)) ||
      hfgitrTrapsToEl2 m' (tlbiOpFgtBit op2 isInner) then
    takeExceptionToEl2 m' .synchronous .lowerA64 (esrForTlbiOpTrap op2 isInner rt)
  else
    applyTlbiOpInvalidate m' s op2 isInner rt

/-- Execute FEAT_SYSINSTR128 TLBIP basic VMALLE1/VAE1 pair operations. -/
def executeTlbip (m : MachineState) (s : State) (isVa isInner : Bool)
    (rt rt2 : Reg) : MachineState :=
  let m' := { m with cpu := s }
  if m.sys.currentEl == .el0 then
    takeException m' .synchronous .lowerA64 (esrForTlbiTrap isVa isInner rt)
  else if ttlbTrapsToEl2 m' || ttlbisTrapsToEl2 m' isInner ||
      hfgitrTrapsToEl2 m' (tlbiFgtBit isVa isInner) then
    takeExceptionToEl2 m' .synchronous .lowerA64 (esrForTlbiTrap isVa isInner rt)
  else
    let broadcast := tlbiEffectiveBroadcast m'
      (if isInner then .innerShareable else .nonShareable)
    let mOut :=
      if isVa then
        let m1 := tlbiVae1 m' (s.getReg rt)
        tlbiVae1 m1 (s.getReg rt2)
      else tlbiVmalle1 m'
    { mOut with lastTlbiBroadcast := broadcast }

/-- Execute FEAT_SYSINSTR128 TLBIP extended pair operations. -/
def executeTlbipOp (m : MachineState) (s : State) (op2 : UInt32)
    (isInner : Bool) (rt rt2 : Reg) : MachineState :=
  let m' := { m with cpu := s }
  if op2 >= 0x500 && op2 <= 0x502 then
    if m.sys.currentEl != .el2 && m.sys.currentEl != .el3 then
      raiseUndefinedInstruction m'
    else
      let broadcast := tlbiEffectiveBroadcast m'
        (tlbiOpInstrBroadcast op2 isInner)
      { m' with tlb := m'.tlb.clearStage2Dirty,
                 lastTlbiBroadcast := broadcast }
  else if op2 >= 0x200 && op2 < 0x400 && m.sys.currentEl != .el2 && m.sys.currentEl != .el3 then
    raiseUndefinedInstruction m'
  else if m.sys.currentEl == .el0 then
    takeException m' .synchronous .lowerA64 (esrForTlbiOpTrap op2 isInner rt)
  else if ttlbTrapsToEl2 m' || ttlbisTrapsToEl2 m' isInner ||
      ttlbosTrapsToEl2 m' ((op2 >= 0x400 && op2 <= 0x407) ||
        (op2 >= 0x110 && op2 <= 0x117)) ||
      hfgitrTrapsToEl2 m' (tlbiOpFgtBit op2 isInner) then
    takeExceptionToEl2 m' .synchronous .lowerA64 (esrForTlbiOpTrap op2 isInner rt)
  else
    let m1 := applyTlbiOpInvalidate m' s op2 isInner rt
    applyTlbiOpInvalidate m1 s op2 isInner rt2

/-- ESR_EL2 value for a DC ZVA instruction trapped by HCR_EL2.TDZ (EC=0x18).
    The SYS instruction has Op0=1, Op1=3, CRn=7, CRm=4, Op2=1 and Rt. -/
def esrForDcZvaTrap (rt : Reg) : UInt32 :=
  let iss : UInt32 :=
    (1 : UInt32) <<< 24 ||| (1 : UInt32) <<< 20 |||
    ((3 : UInt32) <<< 17) ||| ((7 : UInt32) <<< 14) |||
    ((4 : UInt32) <<< 10) ||| ((1 : UInt32) <<< 7) ||| rt.val.toUInt32
  (0x62000000 : UInt32) ||| iss

/-- Whether HCR_EL2.TDZ traps DC ZVA from the current exception level. -/
def dcZvaTrapsToEl2 (m : MachineState) : Bool :=
  (m.sys.currentEl == .el0 || m.sys.currentEl == .el1) &&
    (m.sys.hcrEl2 &&& hcrTdzBit) != 0

/-- Clear the DC ZVA block through the stage-1 MMU so permissions and
    translation faults produce data aborts. -/
def dcZvaMmuZero (m : MachineState) (addr : UInt64) : Nat → MachineState
  | 0 => m
  | chunks + 1 =>
      match mmuStore32Cached m addr 0 with
      | .ok _ m1 => dcZvaMmuZero m1 (addr + 4) chunks
      | .fault m1 _ => m1

/-- Execute DC ZVA. At EL0, SCTLR_EL1.DZE=0 makes the instruction UNDEFINED.
    Otherwise HCR_EL2.TDZ traps EL0/EL1 to EL2; untrapped execution clears the
    block sized by DCZID_EL0.BS through the MMU-aware store path. -/
def executeDcZva (m : MachineState) (s : State) (rt : Reg) : MachineState :=
  let m' := { m with cpu := s }
  if m'.sys.currentEl == .el0 && (m'.sys.sctlrEl1 &&& sctlrDzeBit) == 0 then
    takeException m' .synchronous .lowerA64 esrForUndefinedInstruction
  else if dcZvaTrapsToEl2 m' || hfgitrTrapsToEl2 m' 11 then
    takeExceptionToEl2 m' .synchronous .lowerA64 (esrForDcZvaTrap rt)
  else
    let blockBytes := dcZvaBlockBytesOf m'.sys.dczidEl0
    let alignMask : UInt64 := ~~~(UInt64.ofNat (blockBytes - 1))
    let addr := s.getReg rt &&& alignMask
    dcZvaMmuZero m' addr (blockBytes / 4)

/-- Whether an operation number denotes an EL1-only set/way cache op. -/
def dcIsSetWayOp (op : UInt32) : Bool :=
  op <= 2 || (op >= 26 && op <= 31)

/-- ESR CRm/op2 fields for a set/way DC operation. -/
def dcSetWayTrapFields (op : UInt32) : UInt32 × UInt32 :=
  match op with
  | 0 => (6, 2)
  | 1 => (10, 2)
  | 2 => (14, 2)
  | 26 => (6, 4)
  | 27 => (6, 6)
  | 28 => (10, 4)
  | 29 => (10, 6)
  | 30 => (14, 4)
  | 31 => (14, 6)
  | _ => (0, 0)

/-- ESR_EL2 value for a trapped DC ISW/CSW/CISW or tagged set/way system
    instruction (EC=0x18). Op0=1, Op1=0, CRn=7. -/
def esrForDcSetWayTrap (op : UInt32) (rt : Reg) : UInt32 :=
  let (crm, op2) := dcSetWayTrapFields op
  let iss : UInt32 :=
    (1 : UInt32) <<< 24 ||| (1 : UInt32) <<< 20 |||
    ((7 : UInt32) <<< 14) ||| (crm <<< 10) ||| (op2 <<< 7) |||
    rt.val.toUInt32
  (0x62000000 : UInt32) ||| iss

/-- Whether HCR_EL2.TSW traps set/way cache maintenance from EL1. -/
def dcSetWayTrapsToEl2 (m : MachineState) : Bool :=
  m.sys.currentEl == .el1 && (m.sys.hcrEl2 &&& hcrTswBit) != 0

/-- Cache maintenance operations classified by architectural trap bit. -/
def dcCacheIsPoc (op : UInt32) : Bool :=
  op == 3 || op == 4 || op == 6 || op == 7 || op == 8 ||
    (op >= 16 && op <= 25)

def dcCacheIsPou (op : UInt32) : Bool :=
  op == 5 || op == 9 || op == 10 || op == 11

def dcCacheEl0Privileged (op : UInt32) : Bool :=
  op == 3 || op == 10 || op == 11 || op == 24 || op == 25

/-- HCR_EL2.TOCU traps EL0/EL1 DC CVAU, IC IVAU and IC IALLU to EL2,
    excluding host EL0 when Effective HCR_EL2.{E2H,TGE} == {1,1}. -/
def dcCacheTocuTrapsToEl2 (m : MachineState) (el : ExceptionLevel)
    (op : UInt32) : Bool :=
  (op == 5 || op == 9 || op == 10) &&
    (m.sys.hcrEl2 &&& hcrTocuBit) != 0 &&
    !(el == .el0 && elIsInHost m .el0)

/-- ESR_ELx value for an Other instruction trap (EC=0x0A, IL=1, ISS). -/
def esrForOtherInstrTrap (iss : UInt32) : UInt32 :=
  (0x2A000000 : UInt32) ||| (iss &&& 0x1FFFFFF)

def dcCacheTrapFields (op : UInt32) : UInt32 × UInt32 × UInt32 :=
  match op with
  | 0 => (0, 6, 2)
  | 1 => (0, 10, 2)
  | 2 => (0, 14, 2)
  | 3 => (0, 6, 1)
  | 4 => (3, 10, 1)
  | 5 => (3, 11, 1)
  | 6 => (3, 14, 1)
  | 7 => (3, 12, 1)
  | 8 => (3, 13, 1)
  | 9 => (3, 5, 1)
  | 10 => (0, 5, 0)
  | 11 => (0, 1, 0)
  | 13 => (0, 15, 1)
  | 14 => (3, 4, 3)
  | 15 => (3, 4, 4)
  | 16 => (3, 14, 3)
  | 17 => (3, 14, 5)
  | 18 => (3, 10, 3)
  | 19 => (3, 10, 5)
  | 20 => (3, 12, 3)
  | 21 => (3, 12, 5)
  | 22 => (3, 13, 3)
  | 23 => (3, 13, 5)
  | 24 => (0, 6, 3)
  | 25 => (0, 6, 5)
  | 26 => (0, 6, 4)
  | 27 => (0, 6, 6)
  | 28 => (0, 10, 4)
  | 29 => (0, 10, 6)
  | 30 => (0, 14, 4)
  | 31 => (0, 14, 6)
  | _ => (0, 0, 0)

/-- ESR_EL2 value for a cache-maintenance SYS instruction trapped to EL2. -/
def esrForDcCacheTrap (op : UInt32) (rt : Reg) : UInt32 :=
  let (op1, crm, op2) := dcCacheTrapFields op
  let iss : UInt32 :=
    (1 : UInt32) <<< 24 ||| (1 : UInt32) <<< 20 |||
    (op1 <<< 17) ||| ((7 : UInt32) <<< 14) ||| (crm <<< 10) |||
    (op2 <<< 7) ||| rt.val.toUInt32
  (0x62000000 : UInt32) ||| iss

/-- HFGITR_EL2 bit for modeled DC/IC cache maintenance operation numbers. -/
def dcCacheFgtBit (op : UInt32) : Nat :=
  match op with
  | 0 => 4
  | 1 => 5
  | 2 => 6
  | 3 => 3
  | 4 => 54
  | 5 => 7
  | 6 => 10
  | 7 => 8
  | 8 => 9
  | 9 => 2
  | 10 => 1
  | 14 => 11
  | 15 => 11
  | 16 => 10
  | 17 => 10
  | 18 => 54
  | 19 => 54
  | 20 => 8
  | 21 => 8
  | 22 => 9
  | 23 => 9
  | 24 => 10
  | 25 => 10
  | 26 => 4
  | 27 => 4
  | 28 => 5
  | 29 => 5
  | 30 => 6
  | 31 => 6
  | _ => 0

/-- Execute DC/IC cache maintenance. Set/way ops trap EL0 to EL1 and use
    HCR_EL2.TSW at EL1. Point-of-Coherency ops use HCR_EL2.TPCP and
    Point-of-Unification ops use HCR_EL2.TPU; EL0 access requires
    SCTLR_EL1.UCI except for privileged-only IVAC/IALLU/IALLUIS. The
    HFGITR_EL2 fine-grained trap bits trap EL1 (and permitted EL0) to EL2.
    Untrapped cache operations are no-ops in this cacheless model. -/
def executeDcSetWay (m : MachineState) (s : State) (op : UInt32)
    (rt : Reg) : MachineState :=
  let m' := { m with cpu := s }
  if op == 14 || op == 15 then
    if m'.sys.currentEl == .el0 && (m'.sys.sctlrEl1 &&& sctlrDzeBit) == 0 then
      takeException m' .synchronous .lowerA64 esrForUndefinedInstruction
    else if dcZvaTrapsToEl2 m' || hfgitrTrapsToEl2 m' 11 then
      takeExceptionToEl2 m' .synchronous .lowerA64 (esrForDcCacheTrap op rt)
    else
      let raw := s.getReg rt
      let clean := raw &&& 0x00FFFFFFFFFFFFFF
      let blockBytes := dcZvaBlockBytesOf m'.sys.dczidEl0
      let alignMask : UInt64 := ~~~(UInt64.ofNat (blockBytes - 1))
      let addr := clean &&& alignMask
      let tag := mteTagOfAddress raw
      let granules := blockBytes / 16
      if op == 14 then
        match mmuStore32Cached m' clean (m'.cpu.mem.read32 clean).toUInt64 with
        | .ok _ m1 =>
            { m1 with cpu := m1.cpu.setMteBlockTags addr tag granules }
        | .fault m1 _ => m1
      else
        let mz := dcZvaMmuZero m' addr (blockBytes / 4)
        { mz with cpu := mz.cpu.setMteBlockTags addr tag granules }
  else if op == 12 then
    -- TSB CSYNC (represented in the cache/SYS op number space as op 12):
    -- HFGITR2_EL2.TSBCSYNC is active-high and traps as Other instruction.
    if hfgitr2TrapsToEl2 m' hfgitr2TsbcsyncBit then
      takeExceptionToEl2 m' .synchronous .lowerA64
        (esrForOtherInstrTrap 4)
    else m'
  else if op == 13 then
    -- DC CIVAPS (HFGITR2_EL2.nDCCIVAPS is active-low).
    let el := m'.sys.currentEl
    if el == .el0 && (m'.sys.sctlrEl1 &&& sctlrUciBit) == 0 then
      takeException m' .synchronous .lowerA64 esrForUndefinedInstruction
    else if fgt2Active m' && !(hfgitr2Bit m' hfgitr2NdccivapsBit) then
      takeExceptionToEl2 m' .synchronous .lowerA64 (esrForDcCacheTrap op rt)
    else m'
  else if dcIsSetWayOp op then
    if m'.sys.currentEl == .el0 then
      takeException m' .synchronous .lowerA64 (esrForDcSetWayTrap op rt)
    else if dcSetWayTrapsToEl2 m' || hfgitrTrapsToEl2 m' (dcCacheFgtBit op) then
      takeExceptionToEl2 m' .synchronous .lowerA64 (esrForDcSetWayTrap op rt)
    else m'
  else
    let el := m'.sys.currentEl
    if el == .el0 && dcCacheEl0Privileged op then
      takeException m' .synchronous .lowerA64 esrForUndefinedInstruction
    else if el == .el0 && (m'.sys.sctlrEl1 &&& sctlrUciBit) == 0 then
      takeException m' .synchronous .lowerA64 esrForUndefinedInstruction
    else if el == .el1 && op == 11 &&
        (m'.sys.hcrEl2 &&& hcrTicabBit) != 0 then
      takeExceptionToEl2 m' .synchronous .lowerA64 (esrForDcCacheTrap op rt)
    else if (el == .el0 || el == .el1) &&
        ((dcCacheIsPoc op && (m'.sys.hcrEl2 &&& hcrTpcpBit) != 0) ||
         (dcCacheIsPou op && (m'.sys.hcrEl2 &&& hcrTpuBit) != 0) ||
         dcCacheTocuTrapsToEl2 m' el op) then
      takeExceptionToEl2 m' .synchronous .lowerA64 (esrForDcCacheTrap op rt)
    else if hfgitrTrapsToEl2 m' (dcCacheFgtBit op) then
      takeExceptionToEl2 m' .synchronous .lowerA64 (esrForDcCacheTrap op rt)
    else m'

/-! ## Address translation (AT) and PAR_EL1 -/

def parEl1LpaeBit : UInt64 := (1 : UInt64) <<< 11
def parEl1NsBit : UInt64 := (1 : UInt64) <<< 9
def parEl1S2FaultBit : UInt64 := (1 : UInt64) <<< 9
def parEl1PtwBit : UInt64 := (1 : UInt64) <<< 8

/-- Translate a TranslationFault to its long-descriptor FSC value for PAR_EL1. -/
def parEl1Fsc (f : TranslationFault) : UInt32 :=
  let leveled (base neg2 neg1 : UInt32) (level : Int) : UInt32 :=
    if level == -2 then neg2
    else if level == -1 then neg1
    else if level < 0 then base
    else base ||| UInt32.ofNat (level.toNat % 4)
  match f with
  | .invalidDescriptor => 0x04
  | .accessFlag => 0x08
  | .permission => 0x0F
  | .addressSize => 0x00
  | .externalAbort => 0x10
  | .tagCheck => 0x11
  | .alignment => 0x21
  | .translationAt level => leveled 0x04 0x2A 0x2B level
  | .addressSizeAt level => leveled 0x00 0x2C 0x29 level
  | .accessFlagAt level => leveled 0x08 0x08 0x08 level
  | .permissionAt level => leveled 0x0C 0x0C 0x0C level

/-- PAR_EL1 low-word success fields shared by 64-bit and D128 formats. -/
def parEl1SuccessLow (m : MachineState) (mair attrs : UInt64) : UInt64 :=
  let effMair := if attrs == 0 then 0 else mair
  let attr := mairByte effMair (decodeMemAttributes attrs).attrIndx.toNat
  let sh : UInt64 :=
    if (attr &&& (0xF0 : UInt8)) == (0 : UInt8) ||
        attr == (0x44 : UInt8) || attr == (0x40 : UInt8) then 2
    else (attrs >>> 8) &&& 3
  let ns : UInt64 := if m.sys.security != .secure then parEl1NsBit else 0
  parEl1LpaeBit ||| ns ||| (attr.toUInt64 <<< 56) ||| (sh <<< 7)

/-- PAR_EL1 64-bit-format success value with PA in bits [51:12]. -/
def parEl1SuccessValue (m : MachineState) (mair pa attrs : UInt64) : UInt64 :=
  parEl1SuccessLow m mair attrs ||| (pa &&& (0x0000FFFFFFFFF000 : UInt64))

/-- PAR_EL1 128-bit-format success high word: D128 bit and PA[55:12]. -/
def parEl1D128SuccessHi (pa : UInt64) : UInt64 :=
  parEl1D128Bit ||| (pa &&& (0x00FFFFFFFFFFF000 : UInt64))

/-- PAR_EL1 value for a faulting AT translation (including stage-2 S bit). -/
def parEl1FaultValue (f : TranslationFault) (isStage2 : Bool) : UInt64 :=
  let fs := (parEl1Fsc f &&& (0x3F : UInt32)).toUInt64
  parEl1LpaeBit ||| (1 : UInt64) ||| (fs <<< 1) |||
    (if isStage2 then parEl1S2FaultBit else 0)

/-- FEAT_THE RCWCheck protection-enabled control: D128 enables Protection
    unconditionally; otherwise TCR2_EL1/EL2.PnCH or TCR_EL3.PnCH selects it. -/
def rcwProtectionEnabled (m : MachineState) : Bool :=
  let el := m.sys.currentEl
  if isD128EnabledAt m el then true
  else
    let regime : ExceptionLevel :=
      if el == .el0 then
        if elIsInHost m .el0 then .el2 else .el1
      else el
    match regime with
    | .el1 => isTcr2El1Enabled m && (effectiveTcr2El1 m &&& tcr2PnchBit) != 0
    | .el2 => isTcr2El2Enabled m && (effectiveTcr2El2 m &&& tcr2PnchBit) != 0
    | .el3 => (effectiveTcrEl3 m &&& tcr3PnchBit) != 0
    | .el0 => false

def rcwEffectiveMask64 (raw : UInt64) : UInt64 :=
  let rep : UInt64 :=
    if (raw &&& ((1 : UInt64) <<< 17)) != 0 then
      (0x0003FFFFFFFC0000 : UInt64)
    else 0
  ((raw &&& ~~~(0x0003FFFFFFFC0000 : UInt64)) ||| rep) &&&
    ~~~(1 : UInt64)

def rcwEffectiveSoftMask64 (m : MachineState) (raw : UInt64) : UInt64 :=
  let v := rcwEffectiveMask64 raw
  if rcwProtectionEnabled m then v &&& ~~~((1 : UInt64) <<< 52) else v

def rcwEffectiveMask128 (lo hi : UInt64) : UInt64 × UInt64 :=
  let rep : UInt64 :=
    if (lo &&& ((1 : UInt64) <<< 16)) != 0 then
      (0x00FFFFFFFFFE0000 : UInt64)
    else 0
  let lo1 := (lo &&& ~~~(0x00FFFFFFFFFE0000 : UInt64)) ||| rep
  (lo1 &&& ~~~(0xFF00000000000003 : UInt64),
    hi &&& ~~~(0x61800FE007FFFFFF : UInt64))

def rcwEffectiveSoftMask128 (m : MachineState) (lo hi : UInt64) :
    UInt64 × UInt64 :=
  let (l, h) := rcwEffectiveMask128 lo hi
  (l, h &&& ~~~((1 : UInt64) <<< 50))

def rcwCheck64 (m : MachineState) (old new : UInt64) (soft : Bool) :
    Bool × Bool :=
  let p := rcwProtectionEnabled m
  let mask := rcwEffectiveMask64 (m.sys.mte.rcwMaskEl1 &&& rcwMaskWritableMask)
  let softMask := rcwEffectiveSoftMask64 m
    (m.sys.fgt2.rcwSmaskEl1 &&& rcwSmaskWritableMask)
  let oldProt := ((old >>> 52) &&& 1) != 0
  let newProt := ((new >>> 52) &&& 1) != 0
  let old0 := (old &&& 1) != 0
  let new0 := (new &&& 1) != 0
  let rcwStateFail :=
    p && (if oldProt then (!newProt || old0 != new0) else newProt)
  let rcwMaskFail :=
    p && oldProt && old0 && (((new ^^^ old) &&& ~~~mask) != 0)
  let rcwsStateFail :=
    soft && (if old0 then !new0 else if !p || !oldProt then new0 else false)
  let rcwsMaskFail :=
    soft && old0 && (((new ^^^ old) &&& ~~~softMask) != 0)
  (rcwStateFail || rcwMaskFail, rcwsStateFail || rcwsMaskFail)

def rcwBit128 (lo hi : UInt64) (n : Nat) : Bool :=
  if n < 64 then ((lo >>> UInt64.ofNat n) &&& 1) != 0
  else ((hi >>> UInt64.ofNat (n - 64)) &&& 1) != 0

def rcwDiffMasked128 (oldLo oldHi newLo newHi maskLo maskHi : UInt64) :
    Bool :=
  (((oldLo ^^^ newLo) &&& ~~~maskLo) != 0) ||
    (((oldHi ^^^ newHi) &&& ~~~maskHi) != 0)

def rcwCheck128 (m : MachineState) (oldLo oldHi newLo newHi : UInt64)
    (soft : Bool) : Bool × Bool :=
  let p := rcwProtectionEnabled m
  let (maskLo, maskHi) := rcwEffectiveMask128
    (m.sys.mte.rcwMaskEl1 &&& rcwMaskWritableMask)
    (m.sys128.rcwMaskEl1Hi &&& rcwMaskHiWritableMask)
  let (softLo, softHi) := rcwEffectiveSoftMask128 m
    (m.sys.fgt2.rcwSmaskEl1 &&& rcwSmaskWritableMask)
    (m.sys128.rcwSmaskEl1Hi &&& rcwSmaskHiWritableMask)
  let oldProt := rcwBit128 oldLo oldHi 114
  let newProt := rcwBit128 newLo newHi 114
  let old0 := rcwBit128 oldLo oldHi 0
  let new0 := rcwBit128 newLo newHi 0
  let rcwStateFail :=
    p && (if oldProt then (!newProt || old0 != new0) else newProt)
  let rcwMaskFail :=
    p && oldProt && old0 &&
      rcwDiffMasked128 oldLo oldHi newLo newHi maskLo maskHi
  let rcwsStateFail :=
    soft && (if old0 then !new0 else if !p || !oldProt then new0 else false)
  let rcwsMaskFail :=
    soft && old0 &&
      rcwDiffMasked128 oldLo oldHi newLo newHi softLo softHi
  (rcwStateFail || rcwMaskFail, rcwsStateFail || rcwsMaskFail)

/-- Execute FEAT_THE RCW/RCWS instruction family. -/
def executeRcw (m : MachineState) (s : State) (op : RcwOp)
    (is128 soft acquire release : Bool) (rs rt rt2 rn : Reg) : MachineState :=
  let m' := { m with cpu := s }
  let excBase : MachineState :=
    { m' with cpu := { s with pc := m.cpu.pc } }
  if is128 then
    if !d128Enabled m' then raiseUndefinedInstruction excBase
    else
      let addr := s.getReg rn true
      let oldLo := readLeAux s.mem addr 8 0
      let oldHi := readLeAux s.mem (addr + 8) 8 0
      let (newLo, newHi, cmpFail) :=
        match op with
        | .set =>
            let vLo := s.getReg rt
            let vHi := s.getReg rt2
            (oldLo ||| vLo, oldHi ||| vHi, false)
        | .clr =>
            let vLo := s.getReg rt
            let vHi := s.getReg rt2
            (oldLo &&& ~~~vLo, oldHi &&& ~~~vHi, false)
        | .swp =>
            (s.getReg rt, s.getReg rt2, false)
        | .cas =>
            let cLo := s.getReg rs
            let cHi := s.getReg (x (rs.val + 1))
            let nLo := s.getReg rt
            let nHi := s.getReg (x (rt.val + 1))
            if oldLo == cLo && oldHi == cHi then (nLo, nHi, false)
            else (oldLo, oldHi, true)
      let (rcwFail, rcwsFail) :=
        if cmpFail then (false, false)
        else rcwCheck128 m' oldLo oldHi newLo newHi soft
      let flags : Flags :=
        if cmpFail then flagsOfNzcv 10
        else flagsOfNzcv ((if rcwFail then 4 else 0) |||
          (if rcwsFail then 0 else 2))
      let writeNeeded := !cmpFail && !rcwFail && !rcwsFail
      let mem' :=
        if writeNeeded then
          let m1 := writeLeAux s.mem addr newLo 8 0
          writeLeAux m1 (addr + 8) newHi 8 0
        else s.mem
      let next0 := { s with mem := mem', flags := flags }
      let next :=
        match op with
        | .cas =>
            (next0.setReg rs oldLo).setReg (x (rs.val + 1)) oldHi
        | _ =>
            (next0.setReg rt oldLo).setReg rt2 oldHi
      { m' with cpu := next }
  else
    if d128Enabled m' then raiseUndefinedInstruction excBase
    else
      let addr := s.getReg rn true
      let old := readLeAux s.mem addr 8 0
      let rsVal := s.getReg rs
      let rtVal := s.getReg rt
      let (newVal, cmpFail) :=
        match op with
        | .set => (old ||| rsVal, false)
        | .clr => (old &&& ~~~rsVal, false)
        | .swp => (rsVal, false)
        | .cas => if old == rsVal then (rtVal, false) else (old, true)
      let (rcwFail, rcwsFail) :=
        if cmpFail then (false, false)
        else rcwCheck64 m' old newVal soft
      let flags : Flags :=
        if cmpFail then flagsOfNzcv 10
        else flagsOfNzcv ((if rcwFail then 4 else 0) |||
          (if rcwsFail then 0 else 2))
      let writeNeeded := !cmpFail && !rcwFail && !rcwsFail
      let mem' :=
        if writeNeeded then writeLeAux s.mem addr newVal 8 0 else s.mem
      let next0 := { s with mem := mem', flags := flags }
      let dest := if op == .cas then rs else rt
      { m' with cpu := next0.setReg dest old }

/-- Stage-1 translation for AT at an explicit target EL, with optional PAN. -/
def translateAtStage1Update (m : MachineState) (targetEl : ExceptionLevel)
    (va : UInt64) (access : AccessType) (priv : AccessPrivilege)
    (panVariant : Bool) : TranslationResult × Memory :=
  let mS1 : MachineState := { m with sys := { m.sys with currentEl := targetEl } }
  let sctlr := if targetEl == .el3 then m.sys.sctlrEl3
               else if targetEl == .el2 then m.sys.sctlrEl2
               else m.sys.sctlrEl1
  if !mmuEnabled sctlr || (targetEl == .el1 && hcrDcActive m.sys.hcrEl2) then
    (.ok va 0, m.cpu.mem)
  else
    let (ha, hd, haft) := stage1HafControls mS1
    let pan := panVariant && m.sys.pstate.pan && targetEl == .el1
    let epan := pan && (sctlr &&& sctlrEpanBit) != 0
    let nv1 := nv1Stage1Enabled m
    let cfg := s1PermConfig mS1
    if d128Enabled mS1 then
      match stage1D128Setup mS1 with
      | some (g, ttbr, w) =>
          translateAccessD128WithHwUpdate g ttbr m.cpu.mem va access priv
            nv1 pan epan cfg w ha hd haft
      | none => (.fault (.translationAt 0), m.cpu.mem)
    else
      let tcr := if targetEl == .el3 then m.sys.tcrEl3
                 else if targetEl == .el2 then m.sys.tcrEl2
                 else m.sys.tcrEl1
      let ttbr := if targetEl == .el3 then m.sys.ttbr0El3
                  else if targetEl == .el2 then m.sys.ttbr0El2
                  else m.sys.ttbr0El1
      let g := (decodeTcrGranule tcr).getD .g4k
      translateAccessWithConfigHwUpdate g ttbr m.cpu.mem va access priv
        nv1 pan epan cfg ha hd haft

/-- Stage-1+stage-2 AT stage-2 translation using VTTBR_EL2/VTCR_EL2. -/
def translateAtStage2Update (m : MachineState) (gpa : UInt64)
    (access : AccessType) (priv : AccessPrivilege) : TranslationResult × Memory :=
  if !((m.sys.hcrEl2 &&& hcrVmBit) != 0 && m.sys.vttbrEl2 != 0) then
    (.ok gpa 0, m.cpu.mem)
  else
    let vtcr := m.sys.vtcrEl2
    let cfg := s2PermConfig m
    match decodeTcrGranule vtcr with
    | none => (.fault (.translationAt 0), m.cpu.mem)
    | some g =>
        if (vtcr &&& vtcrEl2D128Bit) != 0 then
          let iaBits := 64 - (vtcr &&& 0x3F).toNat
          let skl := ttbrPrimarySkl m.sys.vttbrEl2
          let startLevel := d128StartLevel g iaBits skl
          let paBits := paBitsFromPs ((vtcr >>> 16) &&& 7).toNat
          let w : D128WalkConfig :=
            { startLevel := startLevel, disch := false
              iaBits := iaBits, paBits := paBits }
          translateStage2AccessD128WithHwUpdate g m.sys.vttbrEl2 m.cpu.mem
            vtcr gpa access priv cfg w
        else
          translateStage2AccessWithHwUpdate g m.sys.vttbrEl2 m.cpu.mem
            vtcr gpa access priv cfg

def AtOp.isWrite : AtOp → Bool
  | .s1e1r | .s1e1rp | .s1e0r | .s1e2r | .s1e3r | .s12e1r | .s12e0r => false
  | _ => true

def AtOp.requiredEl : AtOp → ExceptionLevel
  | .s1e3r | .s1e3w => .el3
  | .s1e2r | .s1e2w | .s12e1r | .s12e1w | .s12e0r | .s12e0w => .el2
  | _ => .el1

def AtOp.targetEl : AtOp → ExceptionLevel
  | .s1e2r | .s1e2w => .el2
  | .s1e3r | .s1e3w => .el3
  | _ => .el1

def AtOp.priv : AtOp → AccessPrivilege
  | .s1e0r | .s1e0w | .s12e0r | .s12e0w => .user
  | _ => .kernel

def AtOp.usesPan : AtOp → Bool
  | .s1e1rp | .s1e1wp => true
  | _ => false

def AtOp.usesStage2 : AtOp → Bool
  | .s12e1r | .s12e1w | .s12e0r | .s12e0w => true
  | _ => false

/-- AT S1E0/S1E1 instructions trapped from EL1 to EL2 by HCR_EL2.AT. -/
def AtOp.isHcrAtTrapped : AtOp → Bool
  | .s1e0r | .s1e0w | .s1e1r | .s1e1w | .s1e1rp | .s1e1wp => true
  | _ => false

def elRank : ExceptionLevel → Nat
  | .el0 => 0 | .el1 => 1 | .el2 => 2 | .el3 => 3

/-- Execute AT <op>, writing the translation result or fault status to PAR_EL1. -/
def executeAtOp (m : MachineState) (s : State) (op : AtOp) (rt : Reg) : MachineState :=
  let m' := { m with cpu := s }
  let req := op.requiredEl
  if elRank m.sys.currentEl < elRank req then
    let w := op.toEncoding ||| (rt.val.toUInt32 &&& 31)
    match req with
    | .el1 => raiseUndefinedInstruction m'
    | .el2 =>
        takeExceptionToEl2 m' .synchronous .lowerA64 (esrForSysInstrTrapWord w)
    | .el3 =>
        takeExceptionToEl3 m' .synchronous .lowerA64 (esrForSysInstrTrapWord w)
    | .el0 => raiseUndefinedInstruction m'
  else if m.sys.currentEl == .el1 && op.isHcrAtTrapped &&
      (m.sys.hcrEl2 &&& hcrAtBit) != 0 then
    let w := op.toEncoding ||| (rt.val.toUInt32 &&& 31)
    takeExceptionToEl2 m' .synchronous .lowerA64 (esrForSysInstrTrapWord w)
  else
    let va := s.getReg rt
    let access : AccessType := if op.isWrite then .write else .read
    let priv := op.priv
    let targetEl := op.targetEl
    let mS1 : MachineState := { m' with sys := { m'.sys with currentEl := targetEl } }
    let s1D128 := d128Enabled mS1
    let stage2Active := ((m.sys.hcrEl2 &&& hcrVmBit) != 0) && m.sys.vttbrEl2 != 0
    let s2D128 := (m.sys.vtcrEl2 &&& vtcrEl2D128Bit) != 0
    let par128 :=
      if op.usesStage2 then
        if stage2Active then s2D128 else s1D128
      else s1D128
    let (tr1, mem1) := translateAtStage1Update m' targetEl va access priv op.usesPan
    let m1 := { m' with cpu := { s with mem := mem1 } }
    match tr1 with
    | .fault f =>
        let par := parEl1FaultValue f false
        let hi := if par128 then parEl1D128Bit else 0
        { m1 with
            sys := { m1.sys with
              fgt2 := { m1.sys.fgt2 with parEl1 := par } },
            sys128 := { m1.sys128 with parEl1Hi := hi } }
    | .ok gpa attrs1 =>
        let mair := if targetEl == .el3 then m1.sys.mairEl3
                    else if targetEl == .el2 then m1.sys.mairEl2
                    else m1.sys.mairEl1
        if !op.usesStage2 then
          let par :=
            if par128 then parEl1SuccessLow m1 mair attrs1
            else parEl1SuccessValue m1 mair gpa attrs1
          let hi := if par128 then parEl1D128SuccessHi gpa else 0
          { m1 with
              sys := { m1.sys with
                fgt2 := { m1.sys.fgt2 with parEl1 := par } },
              sys128 := { m1.sys128 with parEl1Hi := hi } }
        else
          let (tr2, mem2) := translateAtStage2Update m1 gpa access priv
          let m2 := { m1 with cpu := { m1.cpu with mem := mem2 } }
          match tr2 with
          | .fault f2 =>
              let par := parEl1FaultValue f2 true
              let hi := if par128 then parEl1D128Bit else 0
              { m2 with
                  sys := { m2.sys with
                    fgt2 := { m2.sys.fgt2 with parEl1 := par } },
                  sys128 := { m2.sys128 with parEl1Hi := hi } }
          | .ok pa _ =>
              let par :=
                if par128 then parEl1SuccessLow m2 mair attrs1
                else parEl1SuccessValue m2 mair pa attrs1
              let hi := if par128 then parEl1D128SuccessHi pa else 0
              { m2 with
                  sys := { m2.sys with
                    fgt2 := { m2.sys.fgt2 with parEl1 := par } },
                  sys128 := { m2.sys128 with parEl1Hi := hi } }

/-- Per-instruction non-streaming SVE classification: some true when an SVE
    `MiscOp` requires CheckNonStreamingSVEEnabled (FA64 in streaming mode),
    some false for CheckSVEEnabled-only instructions, none for non-SVE ops. -/
def sveMiscNonStreaming? : MiscOp → Option Bool
  | .svePtrue _ _ _ _ => some false
  | .svePfalse _ => some false
  | .sveLoadReplicate _ _ _ _ _ => some false
  | .sveLoadReplicateExt _ _ _ _ _ _ _ => some false
  | .sveLoadReplicateQuad _ _ _ _ _ _ _ => some false
  | .sveLoadReplicateOcta _ _ _ _ _ _ _ => some true
  | .sveMovGpr _ _ _ => some false
  | .sveArith _ _ _ _ _ => some false
  | .sveLogic _ _ _ _ => some false
  | .sveContig isStore bits zt rn pg => some (bits >= 32)
  | .sveContigMulti _ _ _ _ _ _ _ _ _ => some false
  | .sveContigOff isStore bits zt rn pg imm4 => some (bits >= 32)
  | .sveLoadExtend _ _ _ _ _ _ _ _ _ => some false
  | .sveFaultLoad _ _ _ _ _ _ _ _ _ _ => some true
  | .sveStoreExtend srcBits bits zt rn pg isReg offset imm4 => some (srcBits >= 32)
  | .sveContigNt _ _ _ _ _ => some false
  | .sveContigNtOff _ _ _ _ _ _ => some false
  | .sveContigNtScalar _ _ _ _ _ _ => some false
  | .svePtest _ _ => some false
  | .sveWhile _ _ _ _ _ _ => some false
  | .sveIndex _ _ _ _ => some false
  | .svePredBin _ _ _ _ _ => some false
  | .sveImmArith _ _ _ _ _ => some false
  | .sveImmMinMax _ _ _ _ _ => some false
  | .sveMovImm _ _ _ _ => some false
  | .sveDupM _ _ _ _ => some false
  | .sveUnaryInt _ _ _ _ _ => some false
  | .sveExtend _ _ _ _ _ _ => some false
  | .sveFpUnary _ _ _ _ _ => some false
  | .sveFrecpx _ _ _ _ _ => some false
  | .sveFscale _ _ _ _ => some false
  | .sveBfscale _ _ _ => some true
  | .sveTrig _ _ => some true
  | .sveFlogb _ _ _ _ => some false
  | .svePrefetch _ _ _ _ _ _ _ => some false
  | .sveFpRint _ _ _ _ _ => some false
  | .sveFpCvt _ _ _ _ _ => some false
  | .sveFpCross _ _ _ _ _ => some false
  | .sveFpReduce _ _ _ _ _ => some false
  | .sveFpAddAcc _ _ _ _ => some true
  | .sveIntReduce _ _ _ _ _ _ => some false
  | .sveBitReduce _ _ _ _ _ => some false
  | .sveLast _ _ _ _ _ => some false
  | .sveSetffr => some true
  | .sveWrffr _ => some true
  | .sveRdffr _ _ _ => some true
  | .sveGather _ _ _ _ _ _ _ _ => some true
  | .sveMovPredImm _ _ _ _ _ => some false
  | .sveMovPredGpr _ _ _ _ => some false
  | .svePredLogic _ _ _ _ _ => some false
  | .svePredPerm _ _ _ _ _ => some false
  | .svePredRev _ _ _ => some false
  | .sveBrk _ _ _ _ => some false
  | .sveReduceAdd _ _ _ _ _ => some false
  | .sveShift _ _ _ _ _ => some false
  | .sveVarShift _ _ _ _ _ => some false
  | .svePredShift _ _ _ _ _ => some false
  | .sveRoundShift _ _ _ _ _ => some false
  | .sveShiftAcc _ _ _ _ _ => some false
  | .sveShiftInsert _ _ _ _ _ => some false
  | .sveRshl _ _ _ _ _ => some false
  | .sveQshl _ _ _ _ _ => some false
  | .sveQrshl _ _ _ _ _ => some false
  | .sveAbd _ _ _ _ _ => some false
  | .svePmul _ _ _ => some false
  | .sveTbl _ _ _ _ => some false
  | .sveTbx _ _ _ _ => some false
  | .sveMul _ _ _ _ => some false
  | .sveFpBin _ _ _ _ _ => some false
  | .sveFpPredBin _ _ _ _ _ => some false
  | .sveFpPair _ _ _ _ _ => some false
  | .sveCmp _ _ _ _ _ _ => some false
  | .sveCmpImm _ _ _ _ _ _ _ => some false
  | .sveCmpWide _ _ _ _ _ _ => some false
  | .sveDiv _ _ _ _ _ => some false
  | .sveDupLane _ _ _ _ => some false
  | .sveInsr _ _ _ => some false
  | .sveFabd _ _ _ _ => some false
  | .sveFmulx _ _ _ _ => some false
  | .sveFdivr _ _ _ _ => some false
  | .sveMla _ _ _ _ _ _ => some false
  | .sveMad _ _ _ _ _ _ => some false
  | .sveDot _ _ _ _ => some false
  | .sveMatch _ _ _ _ _ => some true
  | .sveNarrowShift _ _ _ _ _ _ => some false
  | .sveSatNarrowShift _ _ _ _ _ _ _ => some false
  | .sveSqshrun _ _ _ _ _ _ => some false
  | .sveSqxtn _ _ _ _ _ => some false
  | .sveAddhn _ _ _ _ _ _ => some false
  | .sveSubhn _ _ _ _ _ _ => some false
  | .sveSatAcc _ _ _ _ _ => some false
  | .sveSqUnary _ _ _ _ _ => some false
  | .sveHadd _ _ _ _ _ _ => some false
  | .sveHsub _ _ _ _ _ _ => some false
  | .svePair _ _ _ _ _ => some false
  | .sveAddLongPair _ _ _ _ _ => some false
  | .svePmull _ _ _ _ _ => some true
  | .sveAba _ _ _ _ _ => some false
  | .sveAbal _ _ _ _ _ _ => some false
  | .sveAbdl _ _ _ _ _ _ => some false
  | .sveAddSubLong _ _ _ _ _ _ _ => some false
  | .sveAddSubLongBT _ _ _ _ _ => some false
  | .sveSqdmulh _ _ _ _ _ => some false
  | .sveSqrdml _ _ _ _ _ => some false
  | .sveMlal _ _ _ _ _ _ _ => some false
  | .sveMull _ _ _ _ _ _ => some false
  | .sveSqdmlal _ _ _ _ _ _ => some false
  | .sveSqdmull _ _ _ _ _ => some false
  | .sveMulh _ _ _ _ _ => some false
  | .sveExt _ _ _ => some false
  | .sveEor3 _ _ _ => some false
  | .sveBitwise _ _ _ _ => some false
  | .sveEorBT _ _ _ _ _ => some false
  | .sveXar _ _ _ _ => some false
  | .sveHistcnt _ _ _ _ _ => some true
  | .sveHistseg _ _ _ => some true
  | .sveCompact _ _ _ _ => some true
  | .sveSplice _ _ _ _ => some false
  | .sveClast _ _ _ _ _ => some false
  | .sveIncDecP _ _ _ _ => some false
  | .sveIncDecPSat _ _ _ _ _ => some false
  | .sveIncDecPVecSat _ _ _ _ _ => some false
  | .sveFexpa _ _ _ => some true
  | .sveAesRound _ _ _ => some true
  | .sveAesMix _ _ => some true
  | .sveSm4e _ _ => some true
  | .sveSm4ekey _ _ _ => some true
  | .sveRax1 _ _ _ => some true
  | .sveMmla _ _ _ _ => some true
  | .sveFmmla _ _ _ _ => some true
  | .sveBitperm _ _ _ _ _ => some true
  | .sveComplexAdd _ _ _ _ _ => some false
  | .sveAdcl _ _ _ _ _ _ => some false
  | .sveFpDupImm _ _ _ _ _ => some false
  | .sveFcadd _ _ _ _ _ => some false
  | .sveFpWideningFma _ _ _ _ _ => some false
  | .sveFpWideningFms _ _ _ _ _ => some false
  | .sveBfDot _ _ _ _ => some false
  | .sveBfMmla _ _ _ => some true
  | .sveBfCvt _ _ _ _ => some false
  | .sveFpCvtNt _ _ _ _ => some false
  | .sveFpCvtLt _ _ _ _ => some false
  | .sveFpCvtX _ _ _ => some false
  | .sveComplexMla _ _ _ _ _ _ => some false
  | .sveFcmla _ _ _ _ _ _ => some false
  | .sveMovprfx _ _ _ _ _ => some false
  | .sveMovprfxUnpred _ _ => some false
  | .svePerm _ _ _ _ _ => some true
  | .sveRev _ _ _ => some false
  | .sveSel _ => some false
  | .svePredCount _ => some false
  | .sveRdvl _ _ => some false
  | .sveAddvl _ _ _ => some false
  | .sveSatArith _ _ _ _ _ => some false
  | .sveUnpk _ _ _ _ _ => some false
  | .sveContigScalar isStore bits zt rn rm pg => some (bits >= 32)
  | .sveFpFma _ _ _ _ _ _ => some false
  | .sveFpCmp _ _ _ _ _ _ => some false
  | .sveFpCmpZero _ _ _ _ _ => some false
  | .sveCount _ _ _ _ _ _ => some false
  | .smeZtOp (.sveQv _ _ _ _ _) => some false
  | .smeZtOp (.sveDupq _ _ _ _) => some false
  | .smeZtOp (.sveExtq _ _ _) => some false
  | .smeZtOp (.sveQvPerm _ _ _ _ _) => some false
  | .smeZtOp (.sveQMemVec _ _ _ _ _) => some true
  | .smeZtOp (.sveQContigMulti _ _ _ _ _ _ _ _) => some false
  | .smeZtOp (.sveContigNtVec _ _ _ _ _ _ _ _) => some true
  | .smeZtOp (.svePmovPred _ _ _ _) => some false
  | .smeZtOp (.svePmovVec _ _ _ _) => some false
  | .smeZtOp (.svePsel _ _ _ _ _ _) => some false
  | .smeZtOp (.sveRevd _ _ _ _) => some false
  | .smeZtOp (.svePfirst _ _) => some false
  | .smeZtOp (.svePnext _ _ _) => some false
  | .smeZtOp (.sveCtermeq _ _ _) => some false
  | .smeZtOp (.sveWhileMem _ _ _ _ _) => some false
  | .smeZtOp (.sveClamp3 _ _ _ _ _) => some false
  | .smeZtOp (.sveFamaxMin _ _ _ _ _) => some false
  | .smeZtOp (.sveCpaAdd _ _ _ _ _ _) => some true
  | .smeZtOp (.sveCpaMul _ _ _ _) => some true
  | _ => none

/-- Access-check classification for decoded SVE/SME instructions. -/
def accessTrapOfMisc? (m : MachineState) (op : MiscOp) : Option AccessTrap :=
  match op with
  | .smeControl _ _ _ => checkSmeEnabledTarget m
  | .smeZeroZa => checkSmeAndZaEnabledTarget m
  | .smeZeroZt0 =>
      firstAccessTrap (checkSmeEnabledTarget m) (checkSmeZt0EnabledTarget m)
  | .smeMova _ _ _ _ _ _ _ _ => checkStreamingSveAndZaEnabledTarget m
  | .smeZaMem _ _ _ _ _ _ _ _ _ => checkStreamingSveAndZaEnabledTarget m
  | .smeMovaz _ _ _ _ _ _ => checkStreamingSveAndZaEnabledTarget m
  | .smeZtOp op =>
      match op with
      | .loadMem _ =>
          firstAccessTrap (checkSmeEnabledTarget m) (checkSmeZt0EnabledTarget m)
      | .storeMem _ =>
          firstAccessTrap (checkSmeEnabledTarget m) (checkSmeZt0EnabledTarget m)
      | .arrayMem _ _ _ _ => checkSmeAndZaEnabledTarget m
      | .mop4 _ _ _ _ _ _ _ _ =>
          checkStreamingSveAndZaEnabledTarget m
      | .stmopa _ _ _ _ _ _ _ =>
          checkStreamingSveAndZaEnabledTarget m
      | .tmop _ _ _ _ _ _ =>
          checkStreamingSveAndZaEnabledTarget m
      | .fpMop4 _ _ _ _ _ _ _ _ _ _ =>
          checkStreamingSveAndZaEnabledTarget m
      | .fp8Mop4 _ _ _ _ _ _ =>
          firstAccessTrap (checkFpmrEnabledTarget m)
            (checkStreamingSveAndZaEnabledTarget m)
      | .fp8Tmop _ _ _ _ _ _ =>
          firstAccessTrap (checkFpmrEnabledTarget m)
            (checkStreamingSveAndZaEnabledTarget m)
      | .bmop _ _ _ _ _ _ =>
          checkStreamingSveAndZaEnabledTarget m
      | .aes2 _ _ _ _ _ =>
          checkNonStreamingSveEnabledTarget m
      | .brk _ => none
      | .prefetchImm _ _ _ => none
      | .prefetchUnscaled _ _ _ => none
      | .prefetchReg _ _ _ _ _ => none
      | .prefetchLiteral _ _ => none
      | .ldrLiteralFp _ _ _ => none
      | .ldrLiteralSw _ _ => none
      | .msrTcoImm _ => none
      | .condFlag _ => none
      | .atOp _ _ => none
      | .msrPstateImm field imm =>
          if field == .daifset || field == .daifclr then
            let sctlr :=
              if elIsInHost m .el0 then m.sys.sctlrEl2 else m.sys.sctlrEl1
            if m.sys.currentEl == .el0 && (sctlr &&& sctlrUmaBit) == 0 then
              let target : ExceptionLevel :=
                if effectiveTge m then .el2 else .el1
              some { kind := .systemRegisterTrap
                       (esrForDaifImmTrap (field == .daifclr) imm),
                     target := target }
            else none
          else if field == .spsel && m.sys.currentEl == .el0 then
            let target : ExceptionLevel :=
              if effectiveTge m then .el2 else .el1
            some { kind := .undefinedInstruction, target := target }
          else if m.sys.currentEl == .el0 &&
              (field == .pan || field == .uao || field == .allint) then
            let target : ExceptionLevel :=
              if effectiveTge m then .el2 else .el1
            some { kind := .undefinedInstruction, target := target }
          else if field == .allint && m.sys.currentEl == .el1 &&
              hcrxTallintEnabled m && (imm &&& 1) != 0 then
            let esr := esrForSysInstrTrapWord
              ((0xD501401F : UInt32) ||| ((imm &&& 1) <<< 8))
            some { kind := .systemRegisterTrap esr, target := .el2 }
          else none
      | .unprivMem _ _ _ _ true authKeyB _ _ _ _ =>
          let op : PauthOp := if authKeyB then .autdb else .autda
          match pauthTrapTarget? m op with
          | some target => some { kind := .pacTrap, target := target }
          | none => none
      | .unprivMem _ _ _ _ false _ _ _ _ _ => none
      | .mops kind _ _ rd rs rn =>
          let valid :=
            match kind with
            | .cpy | .cpyf => mopsCpyRegsValid rd rs rn
            | .set | .setg => mopsSetRegsValid rd rs rn
          if !mopsEnabledAt m || !valid then
            let el := m.sys.currentEl
            let target :=
              if el == .el3 then .el3
              else if el == .el2 then .el2
              else if el == .el0 && effectiveTge m then .el2
              else .el1
            some { kind := .undefinedInstruction, target := target }
          else none
      | .casp _ _ _ _ _ _ => none
      | .ldxp _ _ _ _ _ => none
      | .stxp _ _ _ _ _ _ => none
      | .lse128Op _ _ _ _ _ _ => none
      | .rcw _ _ _ _ _ _ _ _ _ => none
      | .rmif _ _ _ => none
      | .setf _ _ => none
      | .ldiapp _ _ _ _ _ => none
      | .stilp _ _ _ _ _ => none
      | .unprivAtomicOp _ _ _ _ _ _ _ => none
      | .unprivCas _ _ _ _ _ _ => none
      | .unprivExclLoad _ _ _ => none
      | .unprivExclLoadPlain _ _ _ => none
      | .unprivExclStore _ _ _ _ _ => none
      | .unprivPair _ _ _ _ _ _ => none
      | .cmpBrImm _ _ _ _ _ => none
      | .cmpBrReg _ _ _ _ _ => none
      | .cmpBrSmall _ _ _ _ _ => none
      | .tlbip _ _ _ _ => none
      | .tlbipOp _ _ _ _ => none
      | .trcit _ => none
      | .bfm _ _ _ _ => none
      | .bfmW _ _ _ _ => none
      | .fnmul _ _ _ _ => checkFpEnabledTarget m
      | .vFp8Fmlall _ _ _ _ _ _ =>
          firstAccessTrap (checkFpmrEnabledTarget m)
            (checkFpEnabledTarget m)
      | .vUnsignedEstimate _ _ _ _ => checkFpEnabledTarget m
      | .svePredBreak _ _ _ _ _ => checkSveEnabledTarget m
      | .svePredLogicSetFlags _ _ _ _ _ => checkSveEnabledTarget m
      | .addPl _ _ _ => checkSveEnabledTarget m
      | .svePtrues _ _ _ => checkSveEnabledTarget m
      | .sveCnot _ _ _ _ _ => checkSveEnabledTarget m
      | .svePredUnpk _ _ _ => checkSveEnabledTarget m
      | .sveRdffrs _ _ => checkNonStreamingSveEnabledTarget m
      | .sveLastp _ _ _ _ => checkSveEnabledTarget m
      | .sveFpPredImm _ _ _ _ _ => checkSveEnabledTarget m
      | .sveFpSubr _ _ _ _ => checkSveEnabledTarget m
      | .sveVarShiftRev _ _ _ _ _ => checkSveEnabledTarget m
      | .sveDivRev _ _ _ _ _ => checkSveEnabledTarget m
      | .sveAsrd _ _ _ _ => checkSveEnabledTarget m
      | .sveCmlaIdx _ _ _ _ _ _ => checkSveEnabledTarget m
      | .sveSqrdcmlaIdx _ _ _ _ _ _ => checkSveEnabledTarget m
      | .sveRshlRev _ _ _ _ _ => checkSveEnabledTarget m
      | .sveQshlRev _ _ _ _ _ => checkSveEnabledTarget m
      | .sveQrshlRev _ _ _ _ _ => checkSveEnabledTarget m
      | .sveRevWithin _ _ _ _ _ _ => checkSveEnabledTarget m
      | .sveShiftLong _ _ _ _ _ _ => checkSveEnabledTarget m
      | .sveFpCvtXnt _ _ _ _ => checkSveEnabledTarget m
      | .sveSqdmLongBT _ _ _ _ _ => checkSveEnabledTarget m
      | .sveSatIncDecScalar _ _ _ _ _ _ _ => checkSveEnabledTarget m
      | .sveSatIncDecVec _ _ _ _ _ _ => checkSveEnabledTarget m
      | .svePredSubr _ _ _ _ => checkSveEnabledTarget m
      | .sveImmSubr _ _ _ _ => checkSveEnabledTarget m
      | .sveSatSubr _ _ _ _ _ => checkSveEnabledTarget m
      | .sveFirstp _ _ _ _ => checkSveEnabledTarget m
      | .smeExt (.zaBfmlal _ _ _ _ _ _ _) =>
          checkStreamingSveAndZaEnabledTarget m
      | .smeExt (.zaBfmlalIdx _ _ _ _ _ _ _) =>
          checkStreamingSveAndZaEnabledTarget m
      | .smeExt (.vFp8CvtW _ _ _ _ _) =>
          firstAccessTrap (checkFpmrEnabledTarget m)
            (checkFpEnabledTarget m)
      | .smeExt (.vFp8Narrow16 _ _ _ _) =>
          firstAccessTrap (checkFpmrEnabledTarget m)
            (checkFpEnabledTarget m)
      | .smeExt (.vFp8Narrow32 _ _ _ _) =>
          firstAccessTrap (checkFpmrEnabledTarget m)
            (checkFpEnabledTarget m)
      | .smeExt (.vFp8Fmmla _ _ _ _) =>
          firstAccessTrap (checkFpmrEnabledTarget m)
            (checkFpEnabledTarget m)
      | .smeExt (.vFp8Dot _ _ _ _ _ _ _) =>
          firstAccessTrap (checkFpmrEnabledTarget m)
            (checkFpEnabledTarget m)
      | .smeExt (.sveExpand _ _ _ _) => checkNonStreamingSveEnabledTarget m
      | .smeExt (.sveFp8Fmlal _ _ _ _ _ _) =>
          firstAccessTrap (checkFpmrEnabledTarget m) (checkSveEnabledTarget m)
      | .smeExt (.sveFdot .f16 _ _ _ _ _) =>
          checkSveEnabledTarget m
      | .smeExt (.sveFdot _ _ _ _ _ _) =>
          firstAccessTrap (checkFpmrEnabledTarget m) (checkSveEnabledTarget m)
      | .smeExt (.sveFp8Fmlall _ _ _ _) =>
          firstAccessTrap (checkFpmrEnabledTarget m) (checkSveEnabledTarget m)
      | .smeExt (.sveFp8FmlallIdx _ _ _ _ _) =>
          firstAccessTrap (checkFpmrEnabledTarget m) (checkSveEnabledTarget m)
      | .smeExt (.atomicFp _ _ _ _ _ _ _ _) => checkFpEnabledTarget m
      | .smeExt (.vLdapStl1 _ _ _ _) => checkFpEnabledTarget m
      | .smeExt (.vCmpZero _ _ _ _) => checkFpEnabledTarget m
      | .smeExt (.pmlal _ _ _) => checkNonStreamingSveEnabledTarget m
      | .smeExt (.udf _) =>
          some { kind := .undefinedInstruction,
                 target := undefinedInstructionTrapTarget m }
      | .smeExt (.dcps _ _) =>
          some { kind := .undefinedInstruction,
                 target := undefinedInstructionTrapTarget m }
      | .smeExt (.drps) =>
          some { kind := .undefinedInstruction,
                 target := undefinedInstructionTrapTarget m }
      | .smeExt (.apas _) => none
      | .smeExt _ => checkSveEnabledTarget m
      | .sveCdot _ _ _ _ _ => checkSveEnabledTarget m
      | .sveCdotIdx _ _ _ _ _ _ => checkSveEnabledTarget m
      | .ldapr _ _ _ => none
      | .ldapur _ _ _ _ _ _ => none
      | .stlur _ _ _ _ => none
      | .bti _ => none
      | .gcs _ => none
      | .rprfm _ _ _ => none
      | .predRctx kind _ =>
          match predRctxTrapTarget m kind with
          | some target =>
              some { kind := .systemRegisterTrap
                       (esrForSysInstrTrapWord m.instructionWord),
                     target := target }
          | none => none
      | .ld64b _ _ => ls64AccessTrap? m 0
      | .st64b _ _ => ls64AccessTrap? m 0
      | .st64bv _ _ _ => ls64AccessTrap? m 1
      | .st64bv0 _ _ _ => ls64AccessTrap? m 2
      | .cpaAdd _ _ _ _ => none
      | .cpaMul _ _ _ _ _ => none
      | .sveQv _ _ _ _ _ => checkSveEnabledTarget m
      | .sveDupq _ _ _ _ => checkSveEnabledTarget m
      | .sveExtq _ _ _ => checkSveEnabledTarget m
      | .sveQvPerm _ _ _ _ _ => checkSveEnabledTarget m
      | .sveQMemVec _ _ _ _ _ => checkNonStreamingSveEnabledTarget m
      | .sveQContigMulti _ _ _ _ _ _ _ _ => checkSveEnabledTarget m
      | .sveContigNtVec _ _ _ _ _ _ _ _ =>
          checkNonStreamingSveEnabledTarget m
      | .svePmovPred _ _ _ _ => checkSveEnabledTarget m
      | .svePmovVec _ _ _ _ => checkSveEnabledTarget m
      | .svePsel _ _ _ _ _ _ => checkSveEnabledTarget m
      | .sveRevd _ _ _ _ => checkSveEnabledTarget m
      | .svePfirst _ _ => checkSveEnabledTarget m
      | .svePnext _ _ _ => checkSveEnabledTarget m
      | .sveCtermeq _ _ _ => checkSveEnabledTarget m
      | .sveWhileMem _ _ _ _ _ => checkSveEnabledTarget m
      | .sveClamp3 _ _ _ _ _ => checkSveEnabledTarget m
      | .sveFamaxMin _ _ _ _ _ => checkSveEnabledTarget m
      | .sveCpaAdd _ _ _ _ _ _ => checkNonStreamingSveEnabledTarget m
      | .sveCpaMul _ _ _ _ => checkNonStreamingSveEnabledTarget m
      | .vAesRound _ _ _ => checkFpEnabledTarget m
      | .vAesMix _ _ _ => checkFpEnabledTarget m
      | .vSm4e _ _ => checkFpEnabledTarget m
      | .vSm4ekey _ _ _ => checkFpEnabledTarget m
      | .vPmull _ _ _ _ _ => checkFpEnabledTarget m
      | .vSha1Round _ _ _ _ => checkFpEnabledTarget m
      | .vSha1H _ _ => checkFpEnabledTarget m
      | .vSha1Su0 _ _ _ => checkFpEnabledTarget m
      | .vSha1Su1 _ _ => checkFpEnabledTarget m
      | .vSha256Hash _ _ _ _ => checkFpEnabledTarget m
      | .vSha256Su0 _ _ => checkFpEnabledTarget m
      | .vSha256Su1 _ _ _ => checkFpEnabledTarget m
      | .vSm3Ss1 _ _ _ _ => checkFpEnabledTarget m
      | .vSm3Tt _ _ _ _ _ => checkFpEnabledTarget m
      | .vSm3PartW _ _ _ _ => checkFpEnabledTarget m
      | .vSha512H _ _ _ _ => checkFpEnabledTarget m
      | .vSha512Su0 _ _ => checkFpEnabledTarget m
      | .vSha512Su1 _ _ _ => checkFpEnabledTarget m
      | .vEor3 _ _ _ _ => checkFpEnabledTarget m
      | .vBcax _ _ _ _ => checkFpEnabledTarget m
      | .vRax1 _ _ _ => checkFpEnabledTarget m
      | .vXar _ _ _ _ => checkFpEnabledTarget m
      | .vTbl _ _ _ _ _ _ => checkFpEnabledTarget m
      | .vDotProd _ _ _ _ _ _ _ => checkFpEnabledTarget m
      | .vUsdot _ _ _ _ _ _ => checkFpEnabledTarget m
      | .vSqdmulh _ _ _ _ _ _ => checkFpEnabledTarget m
      | .vSqdmull _ _ _ _ _ _ => checkFpEnabledTarget m
      | .vFmlal _ _ _ _ _ _ => checkFpEnabledTarget m
      | .vMmla _ _ _ _ => checkFpEnabledTarget m
      | .vFcadd _ _ _ _ _ _ => checkFpEnabledTarget m
      | .vFcmla _ _ _ _ _ _ => checkFpEnabledTarget m
      | .vBfDot _ _ _ _ _ _ => checkFpEnabledTarget m
      | .vBfMmla _ _ _ => checkFpEnabledTarget m
      | .vBfCvtScalar _ _ => checkFpEnabledTarget m
      | .vBfCvtN _ _ _ => checkFpEnabledTarget m
      | .vFcmlaIdx _ _ _ _ _ _ _ => checkFpEnabledTarget m
      | .vFpByElem _ _ _ _ _ _ _ => checkFpEnabledTarget m
      | .vFpByElemScalar _ _ _ _ _ _ => checkFpEnabledTarget m
      | .vFpScalarH _ _ _ _ _ => checkFpEnabledTarget m
      | .vFpScalarHCompare _ _ _ _ => checkFpEnabledTarget m
      | .vFpScalarHRint _ _ _ => checkFpEnabledTarget m
      | .vFpScalarHMove _ _ => checkFpEnabledTarget m
      | .vFpScalarHCvt _ _ _ => checkFpEnabledTarget m
      | .vFpScalarHIntCvt _ _ _ => checkFpEnabledTarget m
      | .vFpScalarHRoundCvt _ _ _ _ => checkFpEnabledTarget m
      | .vFjcvtzs _ _ => checkFpEnabledTarget m
      | .vFpScalarHIntRound _ _ _ => checkFpEnabledTarget m
      | .vFpScalarHFmovImm _ _ => checkFpEnabledTarget m
      | .vFpScalarHFcsel _ _ _ _ => checkFpEnabledTarget m
      | .vFpRecpH _ _ _ _ _ => checkFpEnabledTarget m
      | .vFpRecpSD _ _ _ _ _ _ => checkFpEnabledTarget m
      | .vFpPair _ _ _ _ _ => checkFpEnabledTarget m
      | .vFpHWiden _ _ _ => checkFpEnabledTarget m
      | .vFpHNarrow _ _ _ => checkFpEnabledTarget m
      | .vSatNarrow _ _ _ _ _ => checkFpEnabledTarget m
      | .vSatUnary _ _ _ _ => checkFpEnabledTarget m
      | .vAddhn _ _ _ _ _ _ _ => checkFpEnabledTarget m
      | .vAddWide _ _ _ _ _ _ _ => checkFpEnabledTarget m
      | .vMulLong _ _ _ _ _ _ _ => checkFpEnabledTarget m
      | .vAddLong _ _ _ _ _ _ _ => checkFpEnabledTarget m
      | .vAbsDiffLong _ _ _ _ _ _ _ => checkFpEnabledTarget m
      | .vShiftVecRound _ _ _ _ _ => checkFpEnabledTarget m
      | .vIntByElem _ _ _ _ _ _ _ => checkFpEnabledTarget m
      | .vSqdmulhIdx _ _ _ _ _ _ _ => checkFpEnabledTarget m
      | .vAba _ _ _ _ _ => checkFpEnabledTarget m
      | .vShiftSat _ _ _ _ _ _ => checkFpEnabledTarget m
      | .vFpScalarHIntLane _ _ _ _ => checkFpEnabledTarget m
      | .vFpScalarHRecpx _ _ => checkFpEnabledTarget m
      | .vScalarSqdmulh _ _ _ _ _ => checkFpEnabledTarget m
      | .vNarrowShift _ _ _ _ _ _ => checkFpEnabledTarget m
      | .vFpRecpStep _ _ _ _ _ _ => checkFpEnabledTarget m
      | .vFpRecpScalar _ _ _ _ _ => checkFpEnabledTarget m
      | .vFabd _ _ _ _ _ => checkFpEnabledTarget m
      | .vFabdScalar _ _ _ _ => checkFpEnabledTarget m
      | .mteAddSubG _ _ _ _ _ => none
      | .mteIrg _ _ _ => none
      | .mteGmi _ _ _ => none
      | .mteSubp _ _ _ _ => none
      | .mteMem _ _ _ _ _ _ => none
      | .mteStgp _ _ _ _ _ _ => none
      | .pauth op _ _ _ =>
          match pauthTrapTarget? m op with
          | some target => some { kind := .pacTrap, target := target }
          | none => none
      | .pauthBranch op _ _ =>
          match pauthBranchTrapTarget? m op.isKeyB with
          | some target => some { kind := .pacTrap, target := target }
          | none => none
      | .pauthRet isEret isKeyB =>
          if isEret then none
          else
            match pauthBranchTrapTarget? m isKeyB with
            | some target => some { kind := .pacTrap, target := target }
            | none => none
      | .pauthSppcImm _ isKeyB _ =>
          match pauthBranchTrapTarget? m isKeyB with
          | some target => some { kind := .pacTrap, target := target }
          | none => none
      | .pauthRetSppcReg isKeyB _ =>
          match pauthBranchTrapTarget? m isKeyB with
          | some target => some { kind := .pacTrap, target := target }
          | none => none
      | .pauthPacm => none
      | .fp8Mopa _ _ _ _ _ _ =>
          firstAccessTrap (checkFpmrEnabledTarget m)
            (checkStreamingSveAndZaEnabledTarget m)
      | .fvdot _ _ _ _ _ _ =>
          firstAccessTrap (checkFpmrEnabledTarget m)
            (checkStreamingSveAndZaEnabledTarget m)
      | .vdot _ _ _ _ _ _ =>
          checkStreamingSveAndZaEnabledTarget m
      | .fp8Cvt _ _ _ =>
          firstAccessTrap (checkFpmrEnabledTarget m)
            (checkStreamingSveEnabledTarget m)
      | .fp8Widen _ _ _ =>
          firstAccessTrap (checkFpmrEnabledTarget m)
            (checkStreamingSveEnabledTarget m)
      | .sveFp8Cvt _ _ _ =>
          firstAccessTrap (checkFpmrEnabledTarget m)
            (checkSveEnabledTarget m)
      | .fpCvtWiden _ _ _ =>
          checkStreamingSveEnabledTarget m
      | .fpCvtNarrow _ _ _ =>
          checkStreamingSveEnabledTarget m
      | .satNarrow _ _ _ _ _ =>
          checkStreamingSveEnabledTarget m
      | .satShiftNarrow _ _ _ _ _ _ =>
          checkStreamingSveEnabledTarget m
      | .strided _ _ _ _ _ _ _ =>
          checkStreamingSveEnabledTarget m
      | .stridedNt _ _ _ _ _ _ _ =>
          checkStreamingSveEnabledTarget m
      | .multiVec _ _ _ _ _ _ =>
          checkStreamingSveEnabledTarget m
      | .multiVec3 _ _ _ _ _ _ _ =>
          checkStreamingSveEnabledTarget m
      | .clamp _ _ _ _ _ _ =>
          checkStreamingSveEnabledTarget m
      | .cvt _ _ _ _ =>
          checkStreamingSveEnabledTarget m
      | .unpk _ _ _ _ _ =>
          checkStreamingSveEnabledTarget m
      | .zipUzp _ _ _ _ _ _ =>
          checkStreamingSveEnabledTarget m
      | .zaArith _ _ _ _ _ _ _ _ =>
          checkStreamingSveAndZaEnabledTarget m
      | .zaDot kind _ _ _ _ _ _ _ =>
          match kind with
          | .fp8dot16 | .fp8dot32 =>
              firstAccessTrap (checkFpmrEnabledTarget m)
                (checkStreamingSveAndZaEnabledTarget m)
          | _ => checkStreamingSveAndZaEnabledTarget m
      | .zaFma _ _ _ _ _ _ _ _ =>
          checkStreamingSveAndZaEnabledTarget m
      | .zaFpArith _ _ _ _ _ _ =>
          checkStreamingSveAndZaEnabledTarget m
      | .zaWide _ _ _ _ _ _ _ =>
          checkStreamingSveAndZaEnabledTarget m
      | .zaFmaIdx _ _ _ _ _ _ _ _ =>
          checkStreamingSveAndZaEnabledTarget m
      | .zaFmlal _ _ _ _ _ _ _ =>
          checkStreamingSveAndZaEnabledTarget m
      | .zaFmlalF8 _ _ _ _ _ _ =>
          firstAccessTrap (checkFpmrEnabledTarget m)
            (checkStreamingSveAndZaEnabledTarget m)
      | .zaFmlalF8Idx _ _ _ _ _ _ =>
          firstAccessTrap (checkFpmrEnabledTarget m)
            (checkStreamingSveAndZaEnabledTarget m)
      | .zaFmlalIdx _ _ _ _ _ _ _ =>
          checkStreamingSveAndZaEnabledTarget m
      | .zaDotIdx _ _ _ _ _ _ _ =>
          checkStreamingSveAndZaEnabledTarget m
      | .zaFdotIdx _ _ _ _ _ _ =>
          checkStreamingSveAndZaEnabledTarget m
      | .zaQuad _ _ _ _ _ _ _ _ =>
          checkStreamingSveAndZaEnabledTarget m
      | .zaQuadIdx _ _ _ _ _ _ _ _ =>
          checkStreamingSveAndZaEnabledTarget m
      | .zaFp8DotIdx _ _ _ _ _ _ _ =>
          firstAccessTrap (checkFpmrEnabledTarget m)
            (checkStreamingSveAndZaEnabledTarget m)
      | .zaFmlall _ _ _ _ _ _ =>
          firstAccessTrap (checkFpmrEnabledTarget m)
            (checkStreamingSveAndZaEnabledTarget m)
      | .zaFmlallIdx _ _ _ _ _ _ =>
          firstAccessTrap (checkFpmrEnabledTarget m)
            (checkStreamingSveAndZaEnabledTarget m)
      | .movVector _ _ =>
          firstAccessTrap (checkStreamingSveEnabledTarget m)
            (checkSmeZt0EnabledTarget m)
      | .movToTable _ _ =>
          firstAccessTrap (checkSmeEnabledTarget m) (checkSmeZt0EnabledTarget m)
      | .movFromTable _ _ =>
          firstAccessTrap (checkSmeEnabledTarget m) (checkSmeZt0EnabledTarget m)
      | .movaMulti _ _ _ _ _ _ _ _ =>
          checkStreamingSveAndZaEnabledTarget m
      | .movaArray _ _ _ _ _ =>
          checkStreamingSveAndZaEnabledTarget m
      | .movazArray _ _ _ _ =>
          checkStreamingSveAndZaEnabledTarget m
      | .rdSvl _ _ => checkSmeEnabledTarget m
      | .addSvl _ _ _ => checkSmeEnabledTarget m
      | .addSpl _ _ _ => checkSmeEnabledTarget m
      | .zeroZa _ _ _ _ => checkStreamingSveAndZaEnabledTarget m
  | .barrierOp .brb option =>
      if m.sys.currentEl == .el0 then
        let target : ExceptionLevel :=
          if effectiveTge m then .el2 else .el1
        some { kind := .undefinedInstruction, target := target }
      else
        match brbInstructionTrapTarget m (option == 5) with
        | some target =>
            some { kind := .systemRegisterTrap
                     (esrForSysInstrTrapWord m.instructionWord),
                   target := target }
        | none => none
  | .barrierOp _ _ => none
  | .smeAddZa _ _ _ _ _ => checkStreamingSveAndZaEnabledTarget m
  | .smeMopa _ _ _ _ _ _ _ _ _ _ => checkStreamingSveAndZaEnabledTarget m
  | .smeFpMopa _ _ _ _ _ _ => checkStreamingSveAndZaEnabledTarget m
  | .smeBfMopa _ _ _ _ _ _ => checkStreamingSveAndZaEnabledTarget m
  | .sveFmmla .fp8ToFp16 _ _ _ =>
      firstAccessTrap (checkFpmrEnabledTarget m)
        (checkNonStreamingSveEnabledTarget m)
  | .sveFmmla .fp8ToFp32 _ _ _ =>
      firstAccessTrap (checkFpmrEnabledTarget m)
        (checkNonStreamingSveEnabledTarget m)
  | .smeLuti _ _ _ _ _ _ =>
      firstAccessTrap (checkStreamingSveEnabledTarget m)
        (checkSmeZt0EnabledTarget m)
  | op =>
      match sveMiscNonStreaming? op with
      | some true => checkNonStreamingSveEnabledTarget m
      | some false => checkSveEnabledTarget m
      | none => none

/-- ESR source: SPSR_ELx packed for the current exception level. -/
def gcsSpsrForCurrentEl (m : MachineState) : UInt64 :=
  if m.sys.currentEl == .el3 then packPState m.sys.spsrEl3
  else if m.sys.currentEl == .el2 then packPState m.sys.spsrEl2
  else packPState m.sys.spsrEl1

/-- CheckGCSSTREnabled target for an executed GCSSTR/GCSSTTR. -/
def gcsStrTrapTarget? (m : MachineState) : Option ExceptionLevel :=
  let el := m.sys.currentEl
  match el with
  | .el0 =>
      if (m.sys.fgt2.gcs.gcscre0El1 &&& gcscrStrenBit) == 0 then
        some (if effectiveTge m then .el2 else .el1)
      else none
  | .el1 =>
      if (m.sys.fgt2.gcs.gcscrEl1 &&& gcscrStrenBit) == 0 then some .el1
      else if fgtActive m && !hfgitrBit m hfgitrNgcsstrBit then some .el2
      else none
  | .el2 =>
      if (m.sys.fgt2.gcs.gcscrEl2 &&& gcscrStrenBit) == 0 then some .el2
      else none
  | .el3 =>
      if (m.sys.fgt2.gcs.gcscrEl3 &&& gcscrStrenBit) == 0 then some .el3
      else none

/-- Write a planned list of 64-bit values to translated physical addresses. -/
private def applyPlannedGcsWrites (m : MachineState) (pas vals : List UInt64) : MachineState :=
  let writes := pas.zip vals
  { m with cpu := { m.cpu with
      mem := writes.foldl (fun mem (pa, v) => mem.write64 pa v) m.cpu.mem } }

/-- Execute one FEAT_GCS instruction. GCS record/stack memory accesses are
    translated through the stage-1 MMU when enabled (and always enforce the
    GCS 8-byte alignment requirement); when the MMU is disabled they use flat
    memory as before. -/
def executeGcs (m : MachineState) (s : State) (op : GcsOp) : MachineState :=
  let base : MachineState := { m with cpu := s }
  let accessBase : MachineState :=
    { base with cpu := { base.cpu with pc := m.cpu.pc } }
  let finishOk (m' : MachineState) : MachineState :=
    { m' with cpu := { m'.cpu with pc := s.pc } }
  match op with
  | .barrier => base
  | .chkfeat =>
      let featEn : UInt64 := if gcsCurrentEnabled base then 1 else 0
      let v := base.cpu.getReg (x 16) &&& ~~~featEn
      { base with cpu := base.cpu.setReg (x 16) v }
  | .str isUnpriv rt rn =>
      let checkEnabled := !isUnpriv || aarch64IsUnprivAccessPriv base ||
        m.sys.currentEl == .el0
      match (if checkEnabled then gcsStrTrapTarget? base else none) with
      | some target => takeGcsStrTrap base target rn rt
      | none =>
          let addr := s.getReg rn true
          let val := s.getReg rt
          let priv := if isUnpriv then unprivAccessPrivilege base
            else dataAccessPrivilege base
          match mmuPlanGcsAccesses accessBase [addr] true priv with
          | .fault m' _ => m'
          | .ok [pa] m' =>
              finishOk { m' with cpu := { m'.cpu with mem := m'.cpu.mem.write64 pa val } }
          | .ok _ m' => m'
  | .pushm rt =>
      if m.sys.currentEl == .el1 && fgtActive base &&
          !hfgitrBit base hfgitrNgcspushmBit then
        takeExceptionToEl2 base .synchronous .lowerA64
          (esrForGcsPushmTrap rt)
      else if !gcsCurrentEnabled base then base
      else if (currentGcscr base &&& gcscrPushmenBit) == 0 then
        let target : ExceptionLevel :=
          if m.sys.currentEl == .el0 then
            (if effectiveTge base then .el2 else .el1)
          else m.sys.currentEl
        takeExplicitSynchronous base target (esrForGcsPushmTrap rt)
      else
        let ptr := getCurrentGcsPointer base
        let addr := ptr - 8
        match mmuPlanGcsAccesses accessBase [addr] true (dataAccessPrivilege base) with
        | .fault m' _ => m'
        | .ok [pa] m' =>
            let m1 := { m' with cpu := { m'.cpu with
                mem := m'.cpu.mem.write64 pa (s.getReg rt) } }
            finishOk (setCurrentGcsPointer m1 addr)
        | .ok _ m' => m'
  | .pushx =>
      if m.sys.currentEl == .el1 && fgtActive base &&
          !hfgitrBit base hfgitrNgcseppBit then
        takeExceptionToEl2 base .synchronous .lowerA64 esrForGcsPushxTrap
      else if !gcsCurrentEnabled base then base
      else
        let ptr := getCurrentGcsPointer base
        let elr := currentElElr base
        let spsr := gcsSpsrForCurrentEl base
        let lr := s.getReg (x 30)
        let addrs := [ptr - 32, ptr - 24, ptr - 16, ptr - 8]
        let vals := [9, elr, spsr, lr]
        match mmuPlanGcsAccesses accessBase addrs true (dataAccessPrivilege base) with
        | .fault m' _ => m'
        | .ok pas m' =>
            let mMem := applyPlannedGcsWrites m' pas vals
            let m1 := { mMem with
                sys := { mMem.sys with
                  pstate := { mMem.sys.pstate with exlock := false } } }
            finishOk (setCurrentGcsPointer m1 (ptr - 32))
  | .popm rt =>
      if !gcsCurrentEnabled base then base
      else
        let ptr := getCurrentGcsPointer base
        match mmuPlanGcsAccesses accessBase [ptr] false (dataAccessPrivilege base) with
        | .fault m' _ => m'
        | .ok [pa] m' =>
            let entry := m'.cpu.mem.read64 pa
            if (entry &&& 3) != 0 then
              takeGcsDataCheck base gcsItPopm rt
            else
              let m1 := setCurrentGcsPointer m' (ptr + 8)
              finishOk { m1 with cpu := m1.cpu.setReg rt entry }
        | .ok _ m' => m'
  | .popx =>
      if !gcsCurrentEnabled base then base
      else
        let ptr := getCurrentGcsPointer base
        let addrs := [ptr, ptr + 8, ptr + 16, ptr + 24]
        match mmuPlanGcsAccesses accessBase addrs false (dataAccessPrivilege base) with
        | .fault m' _ => m'
        | .ok [p0, _, _, _] m' =>
            let token := m'.cpu.mem.read64 p0
            if token != 9 then
              takeGcsDataCheck base gcsItPopx (x 31)
            else
              finishOk (setCurrentGcsPointer m' (ptr + 32))
        | .ok _ m' => m'
  | .popcx =>
      if m.sys.currentEl == .el1 && fgtActive base &&
          !hfgitrBit base hfgitrNgcseppBit then
        takeExceptionToEl2 base .synchronous .lowerA64 esrForGcsPopcxTrap
      else if !gcsCurrentEnabled base then base
      else
        let ptr := getCurrentGcsPointer base
        let elr := currentElElr base
        let spsr := gcsSpsrForCurrentEl base
        let lr := s.getReg (x 30)
        let addrs := [ptr, ptr + 8, ptr + 16, ptr + 24]
        match mmuPlanGcsAccesses accessBase addrs false (dataAccessPrivilege base) with
        | .fault m' _ => m'
        | .ok [p0, p1, p2, p3] m' =>
            let token := m'.cpu.mem.read64 p0
            if token != 9 || m'.cpu.mem.read64 p1 != elr ||
                m'.cpu.mem.read64 p2 != spsr ||
                m'.cpu.mem.read64 p3 != lr then
              takeGcsDataCheck base gcsItPopcx (x 31)
            else
              let m1 := setCurrentGcsPointer m' (ptr + 32)
              finishOk { m1 with sys := { m1.sys with
                  pstate := { m1.sys.pstate with
                    exlock := gcsExlockEnabled base } } }
        | .ok _ m' => m'
  | .ss1 rt =>
      if !gcsCurrentEnabled base then base
      else
        let incoming := s.getReg rt
        let outgoing := getCurrentGcsPointer base
        let cmp := (incoming &&& 0xFFFFFFFFFFFFF000) ||| 1
        let operand := (outgoing &&& gcsprPtrMask) ||| 5
        match mmuPlanGcsAccesses accessBase [incoming] true (dataAccessPrivilege base) with
        | .fault m' _ => m'
        | .ok [pa] m' =>
            if m'.cpu.mem.read64 pa == cmp then
              let m1 := { m' with cpu := { m'.cpu with
                  mem := m'.cpu.mem.write64 pa operand } }
              finishOk (setCurrentGcsPointer m1 (incoming &&& gcsprPtrMask))
            else
              takeGcsDataCheck base gcsItSs1 rt
        | .ok _ m' => m'
  | .ss2 rt =>
      if !gcsCurrentEnabled base then base
      else
        let incomingPtr := getCurrentGcsPointer base
        match mmuPlanGcsAccesses accessBase [incomingPtr] false (dataAccessPrivilege base) with
        | .fault m' _ => m'
        | .ok [pa] m' =>
            let outgoingValue := m'.cpu.mem.read64 pa
            if (outgoingValue &&& 7) != 5 then
              takeGcsDataCheck base gcsItSs2 rt
            else
              let outPtr := (outgoingValue &&& gcsprPtrMask) - 8
              let cap := (outPtr &&& 0xFFFFFFFFFFFFF000) ||| 1
              match mmuPlanGcsAccesses m' [outPtr] true (dataAccessPrivilege base) with
              | .fault m'' _ => m''
              | .ok [pa2] m'' =>
                  let cpu1 := m''.cpu.setReg rt outPtr
                  let cpu2 := { cpu1 with mem := m''.cpu.mem.write64 pa2 cap }
                  let m1 := { m'' with cpu := cpu2 }
                  finishOk (setCurrentGcsPointer m1 (incomingPtr + 8))
              | .ok _ m'' => m
        | .ok _ m' => m'

/-- Execute a CPU step using effective Streaming VL for SVE/SME instructions,
    then restore the configured base VL. -/
def stepWithSystemVl (m : MachineState) : Outcome :=
  if m.cpu.halted then step m.cpu
  else
    let baseVl := m.cpu.sve.vl
    let w := m.instructionWord
    match decode? w with
    | some i =>
        if m.cpu.sme.sm then
          if instrUsesStreamingVl i then
            let mExec := { m with
              cpu := { m.cpu with
                sve := { m.cpu.sve with vl := effectiveStreamingVl m } } }
            restoreOutcomeVl baseVl (step mExec.cpu)
          else step m.cpu
        else if instrUsesStreamingSvl i then
          let mExec := { m with
            cpu := { m.cpu with
              sve := { m.cpu.sve with vl := effectiveStreamingVl m } } }
          restoreOutcomeVl baseVl (step mExec.cpu)
        else
          let effVl := effectiveNonStreamingVl m
          if effVl == baseVl then step m.cpu
          else restoreOutcomeVl baseVl
            (step { m.cpu with sve := { m.cpu.sve with vl := effVl } })
    | none => step m.cpu

def accessTrapOfInstr? (m : MachineState) (i : Instr) : Option AccessTrap :=
  match i with
  | .vFp (.misc op) =>
      match accessTrapOfMisc? m op with
      | some t => some t
      | none =>
          if miscNeedsFa64 op then checkFa64StreamingTarget m else none
  | .vFp op =>
      let needsFa64 : Bool :=
        match op with
        | .bin _ _ _ _ _ => true
        | .famaxMin _ _ _ _ _ => true
        | .unary _ _ _ _ => true
        | .mla _ _ _ _ _ => true
        | .cvt _ _ _ _ => true
        | .rint _ _ _ _ => true
        | .cvtInt _ _ _ _ => true
        | .cmp _ _ _ _ _ => true
        | .cmpZero _ _ _ _ => true
        | .vFrintWide _ _ _ _ _ _ => true
        | .vFcvtXN _ _ _ _ => true
        | .vModImm _ _ _ _ _ => true
        | .vAddLongReduce _ _ _ _ => true
        | .vMinMaxP _ _ _ _ _ => true
        | .vHAddSub _ _ _ _ _ => true
        | .dp2W _ _ _ _ => false
        | .scalarMinMaxReg _ _ _ _ _ => false
        | .scalarMinMaxImm _ _ _ _ _ => false
        | .fcmpE _ _ _ _ => false
        | .fccmp _ _ _ _ _ _ => false
        | .crc32 _ _ _ _ => false
        | .misc op => miscNeedsFa64 op
      if needsFa64 then checkFa64StreamingTarget m else none
  | .mrs _ id _ => if id == .svcr then checkSmeEnabledTarget m else none
  | .msr id _ _ => if id == .svcr then checkSmeEnabledTarget m else none
  | _ => if instrNeedsFa64 i then checkFa64StreamingTarget m else none

/-- Decode the current instruction and, if it is trapped before execution,
    return the state after taking the access trap. -/
def trappedInstructionState? (m : MachineState) : Option MachineState :=
  if m.cpu.halted then none
  else
    let w := m.instructionWord
    match decode? w with
    | none => none
    | some i =>
        match accessTrapOfInstr? m i with
        | none => none
        | some trap => some (takeAccessTrap m trap)

/-- Extract the effective scalar/FP memory access of an instruction for
    hardware watchpoint checking. Returns (address, size in bytes, isWrite). -/
def instrWatchAccess? (s : State) (i : Instr) : Option (UInt64 × Nat × Bool) :=
  let imm12Addr (rn : Reg) (imm12 : UInt32) (scale : Nat) : UInt64 :=
    s.getReg rn true + lsl64 ((imm12 &&& 0xFFF).toUInt64) scale
  match i with
  | .ldrLiteral64 _ imm19 => some (loadLiteralTarget s.pc imm19, 8, false)
  | .ldrLiteral32 _ imm19 => some (loadLiteralTarget s.pc imm19, 4, false)
  | .ldrQ _ rn imm12 => some (imm12Addr rn imm12 4, 16, false)
  | .strQ _ rn imm12 => some (imm12Addr rn imm12 4, 16, true)
  | .ldrD _ rn imm12 => some (imm12Addr rn imm12 3, 8, false)
  | .strD _ rn imm12 => some (imm12Addr rn imm12 3, 8, true)
  | .ldrS _ rn imm12 => some (imm12Addr rn imm12 2, 4, false)
  | .strS _ rn imm12 => some (imm12Addr rn imm12 2, 4, true)
  | .ldr64 _ rn imm12 => some (imm12Addr rn imm12 3, 8, false)
  | .str64 _ rn imm12 => some (imm12Addr rn imm12 3, 8, true)
  | .ldr32 _ rn imm12 => some (imm12Addr rn imm12 2, 4, false)
  | .str32 _ rn imm12 => some (imm12Addr rn imm12 2, 4, true)
  | .ldrb _ rn imm12 => some (imm12Addr rn imm12 0, 1, false)
  | .strb _ rn imm12 => some (imm12Addr rn imm12 0, 1, true)
  | .ldrh _ rn imm12 => some (imm12Addr rn imm12 1, 2, false)
  | .strh _ rn imm12 => some (imm12Addr rn imm12 1, 2, true)
  | .ldrsb64 _ rn imm12 => some (imm12Addr rn imm12 0, 1, false)
  | .ldrsh64 _ rn imm12 => some (imm12Addr rn imm12 1, 2, false)
  | .ldrsw _ rn imm12 => some (imm12Addr rn imm12 2, 4, false)
  | .ldrswPost _ rn _ => some (s.getReg rn true, 4, false)
  | .ldrswPre _ rn imm9 => some (se9Address (s.getReg rn true) imm9, 4, false)
  | .ldr64Reg _ rn rm => some (s.getReg rn true + s.getReg rm, 8, false)
  | .str64Reg _ rn rm => some (s.getReg rn true + s.getReg rm, 8, true)
  | .ldr32Reg _ rn rm => some (s.getReg rn true + s.getReg rm, 4, false)
  | .str32Reg _ rn rm => some (s.getReg rn true + s.getReg rm, 4, true)
  | .ldrbReg _ rn rm => some (s.getReg rn true + s.getReg rm, 1, false)
  | .strbReg _ rn rm => some (s.getReg rn true + s.getReg rm, 1, true)
  | .ldrhReg _ rn rm => some (s.getReg rn true + s.getReg rm, 2, false)
  | .strhReg _ rn rm => some (s.getReg rn true + s.getReg rm, 2, true)
  | .ldr64Post _ rn _ => some (s.getReg rn true, 8, false)
  | .str64Post _ rn _ => some (s.getReg rn true, 8, true)
  | .ldr64Pre _ rn imm9 => some (se9Address (s.getReg rn true) imm9, 8, false)
  | .str64Pre _ rn imm9 => some (se9Address (s.getReg rn true) imm9, 8, true)
  | .ldr32Post _ rn _ => some (s.getReg rn true, 4, false)
  | .str32Post _ rn _ => some (s.getReg rn true, 4, true)
  | .ldr32Pre _ rn imm9 => some (se9Address (s.getReg rn true) imm9, 4, false)
  | .str32Pre _ rn imm9 => some (se9Address (s.getReg rn true) imm9, 4, true)
  | .ldar64 _ rn => some (s.getReg rn true, 8, false)
  | .stlr64 _ rn => some (s.getReg rn true, 8, true)
  | .ldxr64 _ rn => some (s.getReg rn true, 8, false)
  | .stxr64 _ _ rn => some (s.getReg rn true, 8, true)
  | .ldar32 _ rn => some (s.getReg rn true, 4, false)
  | .stlr32 _ rn => some (s.getReg rn true, 4, true)
  | .ldxr32 _ rn => some (s.getReg rn true, 4, false)
  | .stxr32 _ _ rn => some (s.getReg rn true, 4, true)
  | .ldur64 _ rn imm9 => some (se9Address (s.getReg rn true) imm9, 8, false)
  | .stur64 _ rn imm9 => some (se9Address (s.getReg rn true) imm9, 8, true)
  | .ldur32 _ rn imm9 => some (se9Address (s.getReg rn true) imm9, 4, false)
  | .stur32 _ rn imm9 => some (se9Address (s.getReg rn true) imm9, 4, true)
  | .ldpQ _ _ rn imm7 => some (pairAddressQ (s.getReg rn true) imm7, 32, false)
  | .stpQ _ _ rn imm7 => some (pairAddressQ (s.getReg rn true) imm7, 32, true)
  | .ldp64 mode _ _ rn imm7 =>
      let base := s.getReg rn true
      some ((if mode == .post then base else pairAddress base imm7), 16, false)
  | .stp64 mode _ _ rn imm7 =>
      let base := s.getReg rn true
      some ((if mode == .post then base else pairAddress base imm7), 16, true)
  | .ldp64Pre _ _ rn imm7 => some (pairAddress (s.getReg rn true) imm7, 16, false)
  | .stp64Pre _ _ rn imm7 => some (pairAddress (s.getReg rn true) imm7, 16, true)
  | .ldp64Post _ _ rn _ => some (s.getReg rn true, 16, false)
  | .stp64Post _ _ rn _ => some (s.getReg rn true, 16, true)
  | .vFp (.misc (.ldp32 mode _ _ rn imm7)) =>
      let base := s.getReg rn true
      let addr := pairAddress32 base imm7
      some ((if mode == .post then base else addr), 8, false)
  | .vFp (.misc (.stp32 mode _ _ rn imm7)) =>
      let base := s.getReg rn true
      let addr := pairAddress32 base imm7
      some ((if mode == .post then base else addr), 8, true)
  | .vFp (.misc (.ldpsw mode _ _ rn imm7)) =>
      let base := s.getReg rn true
      let addr := pairAddress32 base imm7
      some ((if mode == .post then base else addr), 8, false)
  | .vFp (.misc (.ldurSigned bits _ rn imm9)) =>
      some (se9Address (s.getReg rn true) imm9, bits.toNat / 8, false)
  | .vFp (.misc (.sturSized bits _ rn imm9)) =>
      some (se9Address (s.getReg rn true) imm9, bits.toNat / 8, true)
  | .vFp (.misc (.smeZtOp (.unprivMem isLoad bits _ _ pauth authKeyB _ _ rn imm9))) =>
      if pauth then
        let base := s.getReg rn true
        let op : PauthOp := if authKeyB then .autdb else .autda
        let authBase :=
          match s.pauth.execPauthResult op base 0 0 with
          | .ok v => v
          | .pacFail _ => base
        let addr := authBase + UInt64.ofInt (sextBits (imm9 &&& 0x3FF) 10 * 8)
        some (addr, 8, false)
      else
        some (se9Address (s.getReg rn true) imm9, bits.toNat / 8, !isLoad)
  | .vFp (.misc (.fpLoad isDouble mode _ rn imm9)) =>
      let base := s.getReg rn true
      let offset := UInt64.ofInt (sextBits imm9 9)
      let addr := if mode == .post then base else base + offset
      some (addr, if isDouble then 8 else 4, false)
  | .vFp (.misc (.fpStore isDouble mode _ rn imm9)) =>
      let base := s.getReg rn true
      let offset := UInt64.ofInt (sextBits imm9 9)
      let addr := if mode == .post then base else base + offset
      some (addr, if isDouble then 8 else 4, true)
  | .vFp (.misc (.fpRegOffset bits isLoad _ rn rm option scaled)) =>
      let raw := s.getReg rm
      let ext :=
        match option with
        | 2 => raw &&& 0xFFFFFFFF
        | 6 => signExtend32 (raw &&& 0xFFFFFFFF)
        | _ => raw
      let amount :=
        if !scaled then 0
        else if bits == 32 then 2
        else if bits == 64 then 3
        else 4
      let addr := s.getReg rn true + lsl64 ext amount
      some (addr, if bits == 128 then 16 else bits.toNat / 8, !isLoad)
  | .vFp (.misc (.structSingle isLoad _ true _ size _ _ _ rn)) =>
      some (s.getReg rn true, vecSizeBits size / 8, !isLoad)
  | .vFp (.misc (.pairQLoad bits mode _ _ rn imm7)) =>
      let base := s.getReg rn true
      let addr := pairAddressBits base bits imm7
      some ((if mode == .post then base else addr), bits.toNat / 4, false)
  | .vFp (.misc (.pairQStore bits mode _ _ rn imm7)) =>
      let base := s.getReg rn true
      let addr := pairAddressBits base bits imm7
      some ((if mode == .post then base else addr), bits.toNat / 4, true)
  | _ => none

/-- Check debug events that occur before an instruction executes: hardware
    breakpoint at PC, BRK software breakpoint, or a data watchpoint hit. -/
def debugExceptionBeforeExecution? (m : MachineState) : Option MachineState :=
  if m.cpu.halted then none
  else
    let w := m.instructionWord
    match decode? w with
    | none => none
    | some i =>
        if dbgBreakpointHitAt m m.cpu.pc then
          some (takeDebugException m (esrForHwBreakpoint (dbgSameEl m)))
        else
          match i with
          | .vFp (.misc (.smeZtOp (.brk imm16))) =>
              if (imm16 &&& 0x10000) != 0 then
                some (raiseUndefinedInstruction m)
              else
                some (takeDebugException m (esrForBrk (imm16 &&& 0xFFFF)))
          | _ =>
              match instrWatchAccess? m.cpu i with
              | some (addr, size, isWrite) =>
                  if dbgWatchpointHit m addr size isWrite then
                    some (takeDebugException m
                      (esrForWatchpoint (dbgSameEl m) isWrite) addr)
                  else none
              | none => none

inductive MtePreOutcome where
  | normal (m : MachineState)
  | trapped (m : MachineState)

/-- Pre-execution MTE tag check for ordinary scalar/FP load/store
    instructions, applying SCTLR_ELx.TCF/TCF0 modes and PSTATE.TCO:
    mode 0 ignores faults, mode 1 raises synchronous TagCheck Data Aborts,
    mode 2 accumulates asynchronously into TFSR/TFSRE0, and mode 3 is
    synchronous on reads but asynchronous on writes. -/
def mtePreExecution (m : MachineState) : MtePreOutcome :=
  if m.cpu.halted then .normal m
  else
    let w := m.instructionWord
    match decode? w with
    | none => .normal m
    | some i =>
        match instrWatchAccess? m.cpu i with
        | none => .normal m
        | some (addr, size, isWrite) =>
            if !isWrite && mteStoreOnlyEnabledAt m then .normal m
            else match mteTagMismatchAddr? m addr size with
            | none => .normal m
            | some _ =>
                let tcf := mteEffectiveTcfField m
                let syncMode :=
                  if tcf == 1 then true
                  else if tcf == 3 then !isWrite
                  else false
                let asyncMode :=
                  if tcf == 2 then true
                  else if tcf == 3 then isWrite
                  else false
                if syncMode then
                  .trapped (takeException m .synchronous (svcSource m.sys.pstate)
                    (esrForTagCheckFault isWrite) addr)
                else if asyncMode then
                  .normal (mteReportTagCheckFault m addr)
                else .normal m

/-- Compatibility wrapper returning only the synchronous pre-execution MTE
    trap state (async accumulation is visible through `mtePreExecution`). -/
def mteTagFaultBeforeExecution? (m : MachineState) : Option MachineState :=
  match mtePreExecution m with
  | .trapped m' => some m'
  | .normal _ => none

/-- FEAT_MOPS Option A mismatched-parameter syndrome (EC=0x27 ISS).
    The wrong-option check uses formatoption=11 (bit17 wrong option,
    bit16 option A). -/
def mopsMismatchIss (kind : MopsKind) (stage : MopsStage) (options : UInt32)
    (wrongOption : Bool) (rd rs rn : Reg) (optionA : Bool := true) : UInt32 :=
  let isSet := match kind with | .set | .setg => true | _ => false
  let isSetG := match kind with | .setg => true | _ => false
  let common : UInt32 :=
    ((if stage == .epilogue then (1 : UInt32) <<< 18 else 0) |||
      (if wrongOption then (1 : UInt32) <<< 17 else 0) |||
      (if optionA then (1 : UInt32) <<< 16 else 0) |||
      (rd.val.toUInt32 <<< 10) ||| (rs.val.toUInt32 <<< 5) |||
      rn.val.toUInt32)
  if isSet then
    (1 : UInt32) <<< 24 |||
      (if isSetG then (1 : UInt32) <<< 23 else 0) |||
      ((options &&& 0x3) <<< 19) ||| common
  else
    ((options &&& 0xF) <<< 19) ||| common

def mopsMismatchException (m : MachineState) (syndrome : UInt32) : MachineState :=
  let esr := esrForMopsMismatchBase ||| (syndrome &&& 0x01FFFFFF)
  let target := mopsMismatchTargetEl m
  let source :=
    if m.sys.currentEl == target then svcSource m.sys.pstate else .lowerA64
  match target with
  | .el3 => takeExceptionToEl3 m .synchronous source esr
  | .el2 => takeExceptionToEl2 m .synchronous source esr
  | .el1 => takeExceptionToEl1 m .synchronous source esr
  | .el0 => m

inductive MopsPreOutcome where
  | normal (m : MachineState)
  | trapped (m : MachineState)

private def mopsMteAccessStep (acc : MopsPreOutcome) (m : MachineState)
    (va : UInt64) (size : Nat) (isWrite : Bool) : MopsPreOutcome :=
  match acc with
  | .trapped _ => acc
  | .normal m0 =>
      if !isWrite && mteStoreOnlyEnabledAt m0 then .normal m0
      else match mteTagMismatchAddr? m0 va size with
      | none => .normal m0
      | some _ =>
          let tcf := mteEffectiveTcfField m0
          let syncMode :=
            if tcf == 1 then true
            else if tcf == 3 then !isWrite
            else false
          let asyncMode :=
            if tcf == 2 then true
            else if tcf == 3 then isWrite
            else false
          if syncMode then
            .trapped (takeException m0 .synchronous (svcSource m0.sys.pstate)
              (esrForTagCheckFault isWrite) va)
          else if asyncMode then
            .normal (mteReportTagCheckFault m0 va)
          else .normal m0

/-- Pre-execution FEAT_MOPS checks: enabled/constrained checks and debug/BRK
    are handled by the surrounding step pipeline, while this phase performs
    CheckMemCpyParams/CheckMemSetParams (EC=0x27 mismatched parameters),
    SETG alignment aborts, data watchpoints, and MTE tag checking for the
    planned address ranges. Async MTE faults accumulate into TFSR and allow
    execution to continue. -/
def mopsPreExecution (m : MachineState) : MopsPreOutcome :=
  if m.cpu.halted then .normal m
  else
    let w := m.instructionWord
    match decode? w with
    | some (.vFp (.misc (.smeZtOp (.mops kind stage options rd rs rn)))) =>
        let rdv := m.cpu.getReg rd
        let rsv := m.cpu.getReg rs
        let rnv := m.cpu.getReg rn
        match mopsBuildPlan kind stage options rd rs rn rdv rsv rnv
            m.cpu.flags m.cpu.mopsOptionA with
        | .mismatch wrongOption =>
            .trapped (mopsMismatchException m
              (mopsMismatchIss kind stage options wrongOption rd rs rn
                m.cpu.mopsOptionA))
        | .alignment far =>
            .trapped (takeException m .synchronous (svcSource m.sys.pstate)
              dataAbortEsrAlignmentWrite far)
        | .ok plan =>
            if plan.stageBytes == 0 then .normal m
            else if dbgWatchpointHit m plan.memDst plan.stageBytes true then
              .trapped (takeDebugException m
                (esrForWatchpoint (dbgSameEl m) true) plan.memDst)
            else
              let isCopy :=
                match kind with
                | .cpy | .cpyf => true
                | _ => false
              if isCopy && dbgWatchpointHit m plan.memSrc plan.stageBytes false then
                .trapped (takeDebugException m
                  (esrForWatchpoint (dbgSameEl m) false) plan.memSrc)
              else
                let acc : MopsPreOutcome :=
                  if isCopy then
                    mopsMteAccessStep (.normal m) m plan.memSrc plan.stageBytes false
                  else .normal m
                match kind with
                | .setg => acc
                | _ =>
                    match acc with
                    | .normal m0 =>
                        mopsMteAccessStep (.normal m0) m0 plan.memDst
                          plan.stageBytes true
                    | .trapped _ => acc
    | _ => .normal m

inductive BtiPreOutcome where
  | normal (m : MachineState)
  | trapped (m : MachineState)

/-- FEAT_BTI pre-execution check: when PSTATE.BTYPE is non-zero and the
    target is on a guarded page, require a compatible BTI/PAC/BRK/HLT
    instruction; otherwise consume BTYPE and clear it for the next cycle. -/
def btiPreExecution (m : MachineState) : BtiPreOutcome :=
  if m.cpu.halted then .normal m
  else
    let btype := m.sys.pstate.btype &&& (3 : UInt32)
    if btype == 0 then .normal m
    else if guardedPageAt m m.cpu.pc &&
        !btiTargetCompatible m (m.instructionWord) then
      .trapped (takeBranchTargetException m)
    else
      .normal { m with sys := { m.sys with
        pstate := { m.sys.pstate with btype := 0 } } }

/-- Record the effective shareability of an executed barrier instruction,
    applying HCR_EL2.BSU for EL0/EL1 barriers. -/
def applyBarrierTracking (mBefore mAfter : MachineState) : MachineState :=
  match decode? mBefore.instructionWord with
  | some (.vFp (.misc (.barrierOp kind option))) =>
      match kind with
      | .dmb | .dsb | .isb | .sb =>
          { mAfter with
              lastBarrierKind := some kind
              lastBarrierShareability :=
                barrierEffectiveShareability mBefore kind option }
      | _ => mAfter
  | _ => mAfter

/-- Finish a normally executed instruction, taking a software-step debug
    exception when MDSCR_EL1.SS is active. -/
def finishNormalStep (mBefore mAfter : MachineState) : SystemOutcome :=
  let mAfterTracked := applyBarrierTracking mBefore mAfter
  let mAfterEsb :=
    if mBefore.instructionWord == esbEncoding then esbOperation mAfterTracked
    else mAfterTracked
  let mDone :=
    if dbgSoftwareStepActive mBefore then
      takeDebugException mAfterEsb (esrForSoftwareStep (dbgSameEl mBefore))
    else mAfterEsb
  .running (tickAndService mDone 1)

/-- Implicit FEAT_GCS linkage action for BL/BLR, PAuth link branches, RET and
    RETAA/RETAB. ERETAA/ERETAB do not perform GCS linkage. -/
inductive GcsBranchAction where
  | pushReturn
  | retCheck (it : UInt32) (rn : Reg)
deriving DecidableEq, Repr, Inhabited

def gcsBranchActionOf : Instr → Option GcsBranchAction
  | .bl _ => some .pushReturn
  | .blr _ => some .pushReturn
  | .vFp (.misc (.smeZtOp (.pauthBranch op _ _))) =>
      if op.isLink then some .pushReturn else none
  | .ret rn => some (.retCheck gcsItPret rn)
  | .vFp (.misc (.smeZtOp (.pauthRet false isKeyB))) =>
      some (.retCheck (if isKeyB then gcsItPretab else gcsItPretaa) (x 30))
  | .vFp (.misc (.smeZtOp (.pauthSppcImm true isKeyB _))) =>
      some (.retCheck (if isKeyB then gcsItPretab else gcsItPretaa) (x 30))
  | .vFp (.misc (.smeZtOp (.pauthRetSppcReg isKeyB _))) =>
      some (.retCheck (if isKeyB then gcsItPretab else gcsItPretaa) (x 30))
  | _ => none

def gcsImplicitBranchAction? (m : MachineState) : Option GcsBranchAction :=
  if m.cpu.halted then none
  else
    match decode? (m.instructionWord) with
    | some i => gcsBranchActionOf i
    | none => none

inductive GcsBranchResult where
  | normal (m : MachineState)
  | fault (m : MachineState)

/-- Apply implicit GCS linkage after a branch instruction executed normally.
    BL/BLR/PAuth-link push PC+4; RET/RETAA/RETAB load the top record, enforce
    return-value checking when GCSCR_ELx.RVCHKEN=1, branch to the recorded
    address and increment the pointer by 8. The GCS memory access goes through
    the stage-1 MMU when enabled; faults take Data Abort or GCS Data Check
    exceptions instead of completing the branch's GCS side effects. -/
def applyGcsBranchAction (mBefore mAfter : MachineState) : GcsBranchResult :=
  match gcsImplicitBranchAction? mBefore with
  | none => .normal mAfter
  | some .pushReturn =>
      if !gcsCurrentEnabled mBefore then .normal mAfter
      else
        let ptr := getCurrentGcsPointer mBefore
        let addr := ptr - 8
        match mmuPlanGcsAccesses mBefore [addr] true
            (dataAccessPrivilege mBefore) with
        | .fault mFault _ => .fault mFault
        | .ok [pa] mPlan =>
            let mem' := mPlan.cpu.mem.write64 pa (mBefore.cpu.pc + 4)
            let m1 := { mAfter with tlb := mPlan.tlb, cpu := { mAfter.cpu with mem := mem' } }
            .normal (setCurrentGcsPointer m1 addr)
        | .ok _ _ => .fault mBefore
  | some (.retCheck it rn) =>
      if !gcsCurrentEnabled mBefore then .normal mAfter
      else
        let ptr := getCurrentGcsPointer mBefore
        match mmuPlanGcsAccesses mBefore [ptr] false
            (dataAccessPrivilege mBefore) with
        | .fault mFault _ => .fault mFault
        | .ok [pa] mPlan =>
            let recorded := mPlan.cpu.mem.read64 pa
            if gcsReturnValueCheckEnabled mBefore && recorded != mAfter.cpu.pc then
              .fault (takeGcsDataCheck mBefore it rn)
            else
              let m1 := { mAfter with tlb := mPlan.tlb, cpu := { mAfter.cpu with pc := recorded } }
              .normal (setCurrentGcsPointer m1 (ptr + 8))
        | .ok _ _ => .fault mBefore

/-- BRBE branch type code for the instruction executed in `mBefore`, or none
    when it is not a recorded branch (conditional branches only when taken). -/
def brbeBranchType? (mBefore mAfter : MachineState) : Option UInt64 :=
  let taken := mAfter.cpu.pc != mBefore.cpu.pc + 4
  match decode? mBefore.instructionWord with
  | some (.b _) => some 0
  | some (.bl _) => some 2
  | some (.br _) => some 1
  | some (.blr _) => some 3
  | some (.ret _) => some 5
  | some (.bCond _ _ _) => if taken then some 8 else none
  | some (.cbz _ _) => if taken then some 8 else none
  | some (.cbnz _ _) => if taken then some 8 else none
  | some (.cbz32 _ _) => if taken then some 8 else none
  | some (.cbnz32 _ _) => if taken then some 8 else none
  | some (.vFp (.misc (.tbz _ _ _ _))) =>
      if taken then some 8 else none
  | some (.vFp (.misc (.smeZtOp (.cmpBrImm _ _ _ _ _)))) =>
      if taken then some 8 else none
  | some (.vFp (.misc (.smeZtOp (.cmpBrReg _ _ _ _ _)))) =>
      if taken then some 8 else none
  | some (.vFp (.misc (.smeZtOp (.cmpBrSmall _ _ _ _ _)))) =>
      if taken then some 8 else none
  | _ => none

/-- Apply BRBE side effects after a normally executed instruction: execute
    BRB INJ / BRB IALL and record taken branches when BRBE is enabled. -/
def applyBrbeStep (mBefore mAfter : MachineState) : MachineState :=
  match decode? mBefore.instructionWord with
  | some (.vFp (.misc (.barrierOp .brb option))) =>
      if option == 5 then { mAfter with sys := brbInjectOperate mAfter.sys }
      else if option == 4 then
        { mAfter with sys := brbInvalidateAllOperate mAfter.sys }
      else mAfter
  | _ =>
      match brbeBranchType? mBefore mAfter with
      | some t =>
          brbRecordBranchState mBefore mAfter t
            mBefore.cpu.pc mAfter.cpu.pc
      | none => mAfter

/-- Record MPAM instruction/data access labels generated by the instruction. -/
def applyMpamLabels (mBefore mAfter : MachineState) : MachineState :=
  let m1 := { mAfter with mpamLastInstr := mpamInstructionLabel mBefore }
  match decode? mBefore.instructionWord with
  | some i =>
      match instrWatchAccess? mBefore.cpu i with
      | some _ => { m1 with mpamLastData := mpamDataLabel mBefore }
      | none => m1
  | none => m1

/-- Finish a normally executed instruction including implicit GCS linkage,
    BRBE and MPAM side effects. GCS data-check faults are taken instead of
    normal completion. -/
def finishNormalStepGcs (mBefore mAfter : MachineState) : SystemOutcome :=
  match applyGcsBranchAction mBefore mAfter with
  | .normal m' =>
      finishNormalStep mBefore
        (applyMpamLabels mBefore (applyBrbeStep mBefore m'))
  | .fault m' => .running (tickAndService m' 1)

/-- Execute one instruction in the machine+system-register state. SVC enters EL1,
    ERET returns, and timer/GIC interrupts are serviced after the instruction. -/
def stepSystem (m : MachineState) (takeSvc : Bool := true) : SystemOutcome :=
  let advance := fun m' => tickAndService m' 1
  match trappedInstructionState? m with
  | some trapped => .running (advance trapped)
  | none =>
  match debugExceptionBeforeExecution? m with
  | some mDebug => .running (advance mDebug)
  | none =>
  match btiPreExecution m with
  | .trapped mBti => .running (advance mBti)
  | .normal mBti =>
  match mtePreExecution mBti with
  | .trapped mTag => .running (advance mTag)
  | .normal mPre =>
  match mopsPreExecution mPre with
  | .trapped mMops => .running (advance mMops)
  | .normal m =>
  match stepWithSystemVl
      (syncPstateToCpu (syncBtiToCpu (syncLs64ToCpu (syncCpaToCpu (syncPauthToCpu (syncMteToCpu m)))))) with
  | .running s => finishNormalStepGcs m (syncPstateFromCpu (syncBtiFromCpu (syncMteFromCpu { m with cpu := s })))
  | .halted c => .halted c
  | .fault r => .fault r
  | .eret s =>
      let m' := { m with cpu := { s with pc := s.pc - 4 } }
      .running (advance (eretSystem m'))
  | .eretPac s keyB =>
      let m' := { m with cpu := { s with pc := s.pc - 4 } }
      .running (advance (eretPacSystem m' keyB))
  | .pacFail s syndrome =>
      let m' := { m with cpu := { s with pc := s.pc - 4 } }
      .running (advance (pacFailException m' syndrome))
  | .sysRead _ _ _ => .fault "MRS requires the extended system step"
  | .sysWrite _ _ _ => .fault "MSR requires the extended system step"
  | .sysRead128 _ _ _ => .fault "MRRS requires the extended system step"
  | .sysWrite128 _ _ _ => .fault "MSRR requires the extended system step"
  | .tlbi s isVa isInner rt =>
      .running (advance (executeTlbi m s isVa isInner rt))
  | .tlbiOp s op2 isInner rt =>
      .running (advance (executeTlbiOp m s op2 isInner rt))
  | .tlbip s isVa isInner rt rt2 =>
      .running (advance (executeTlbip m s isVa isInner rt rt2))
  | .tlbipOp s op2 isInner rt rt2 =>
      .running (advance (executeTlbipOp m s op2 isInner rt rt2))
  | .dcZva s rt =>
      .running (advance (executeDcZva m s rt))
  | .dcSetWay s op rt =>
      .running (advance (executeDcSetWay m s op rt))
  | .atOp s op rt =>
      .running (advance (executeAtOp m s op rt))
  | .wait s kind timeout =>
      .running (advance (executeWait m s kind timeout))
  | .gcs s op =>
      .running (advance (executeGcs m s op))
  | .rcw s op is128 soft acquire release rs rt rt2 rn =>
      .running (advance (executeRcw m s op is128 soft acquire release
        rs rt rt2 rn))
  | .svc s imm =>
      let m' := { m with cpu := s }
      if takeSvc then
        .running (advance (svcException m' imm))
      else
        .svc m' imm
  | .hvc s imm =>
      let m' := { m with cpu := s }
      .running (advance (hvcException m' imm))
  | .smc s imm =>
      let m' := { m with cpu := s }
      .running (advance (smcException m' imm))

/-- Run the system-level interpreter for a bounded number of steps. -/
def runSystem? (m : MachineState) (fuel : Nat := 100000) : SystemOutcome :=
  match fuel with
  | 0 => .fault "out of fuel"
  | n + 1 =>
      match stepSystem m with
      | .running m' => runSystem? m' n
      | other => other

end Arm64
