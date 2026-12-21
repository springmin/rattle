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
  if m.sys.pstate.i then m
  else
    match m.gic.pendingIrq? with
    | none => m
    | some _ =>
        let (_, gic') := m.gic.acknowledge
        let src := svcSource m.sys.pstate
        let m' := { m with gic := gic' }
        takeException m' .irq src

def injectIrq (m : MachineState) (irq : Nat) : MachineState :=
  deliverPendingIrq { m with gic := m.gic.raiseIrq irq }

/-- Advance the generic timer by one tick and deliver its PPI (IRQ 30) if due. -/
def tickAndService (m : MachineState) (delta : UInt64 := 1) : MachineState :=
  let timer' := m.timer.advance delta
  let gic' := if timer'.pendingIrq then m.gic.raiseIrq 30 else m.gic
  deliverPendingIrq { m with timer := timer', gic := gic' }

/-- ESR_EL2 value for a TLBI instruction trapped by HCR_EL2.TTLB (EC=0x18). -/
def esrForTlbiTrap (isVa isInner : Bool) (rt : Reg) : UInt32 :=
  let op2 : UInt32 := if isVa then 1 else 0
  let crm : UInt32 := if isInner then 3 else 7
  let rtField : UInt32 := if isVa then rt.val.toUInt32 else 31
  let iss : UInt32 :=
    (1 : UInt32) <<< 24 ||| (1 : UInt32) <<< 20 |||
    ((8 : UInt32) <<< 14) ||| (crm <<< 10) ||| (op2 <<< 7) ||| rtField
  (0x62000000 : UInt32) ||| iss

/-- Execute a TLBI instruction, trapping to EL2 when HCR_EL2.TTLB applies. -/
def executeTlbi (m : MachineState) (s : State) (isVa isInner : Bool)
    (rt : Reg) : MachineState :=
  let m' := { m with cpu := s }
  if m.sys.currentEl == .el0 then
    takeException m' .synchronous .lowerA64 (esrForTlbiTrap isVa isInner rt)
  else if ttlbTrapsToEl2 m' then
    takeExceptionToEl2 m' .synchronous .lowerA64 (esrForTlbiTrap isVa isInner rt)
  else if isVa then tlbiVae1 m' (s.getReg rt)
  else tlbiVmalle1 m'

/-- ESR_EL2 value for a trapped WFI/WFE instruction (EC=0x01). -/
def esrForWaitTrap : UInt32 := 0x06000000

/-- Execute a WFI/WFE instruction, applying the EL1/EL2/EL3 trap matrix. -/
def executeWait (m : MachineState) (s : State) (isWfe : Bool) : MachineState :=
  let m' := { m with cpu := s }
  match waitTrapTarget m' isWfe with
  | .none => m'
  | .toEl1 => takeException m' .synchronous .lowerA64 esrForWaitTrap
  | .toEl2 => takeExceptionToEl2 m' .synchronous .lowerA64 esrForWaitTrap
  | .toEl3 => takeExceptionToEl3 m' .synchronous .lowerA64 esrForWaitTrap

/-- ESR_EL2 value for an extended TLBI operation trapped by HCR_EL2.TTLB. -/
def esrForTlbiOpTrap (op2 : UInt32) (isInner : Bool) (rt : Reg) : UInt32 :=
  let crm : UInt32 := if isInner then 3 else 7
  let iss : UInt32 :=
    (1 : UInt32) <<< 24 ||| (1 : UInt32) <<< 20 |||
    ((8 : UInt32) <<< 14) ||| (crm <<< 10) ||| ((op2 &&& 7) <<< 7) |||
    rt.val.toUInt32
  (0x62000000 : UInt32) ||| iss

/-- Execute an extended TLBI operation (ASIDE1/VAAE1/VALE1/VAALE1 variants). -/
def executeTlbiOp (m : MachineState) (s : State) (op2 : UInt32)
    (isInner : Bool) (rt : Reg) : MachineState :=
  let m' := { m with cpu := s }
  if m.sys.currentEl == .el0 then
    takeException m' .synchronous .lowerA64 (esrForTlbiOpTrap op2 isInner rt)
  else if ttlbTrapsToEl2 m' then
    takeExceptionToEl2 m' .synchronous .lowerA64 (esrForTlbiOpTrap op2 isInner rt)
  else if op2 == 2 then
    let asid := (s.getReg rt >>> 48) &&& 0xFFFF
    tlbiAside1 m' asid
  else tlbiVae1 m' (s.getReg rt)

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
  else if dcZvaTrapsToEl2 m' then
    takeExceptionToEl2 m' .synchronous .lowerA64 (esrForDcZvaTrap rt)
  else
    let blockBytes := dcZvaBlockBytesOf m'.sys.dczidEl0
    let alignMask : UInt64 := ~~~(UInt64.ofNat (blockBytes - 1))
    let addr := s.getReg rt &&& alignMask
    dcZvaMmuZero m' addr (blockBytes / 4)

/-- ESR_EL2 value for a trapped DC ISW/CSW/CISW system instruction (EC=0x18).
    Op0=1, Op1=0, CRn=7, CRm=6/10/14, Op2=2. -/
def esrForDcSetWayTrap (op : UInt32) (rt : Reg) : UInt32 :=
  let crm : UInt32 := if op == 0 then 6 else if op == 1 then 10 else 14
  let iss : UInt32 :=
    (1 : UInt32) <<< 24 ||| (1 : UInt32) <<< 20 |||
    ((7 : UInt32) <<< 14) ||| (crm <<< 10) ||| ((2 : UInt32) <<< 7) |||
    rt.val.toUInt32
  (0x62000000 : UInt32) ||| iss

/-- Whether HCR_EL2.TSW traps set/way cache maintenance from EL1. -/
def dcSetWayTrapsToEl2 (m : MachineState) : Bool :=
  m.sys.currentEl == .el1 && (m.sys.hcrEl2 &&& hcrTswBit) != 0

/-- Cache maintenance operations classified by architectural trap bit. -/
def dcCacheIsPoc (op : UInt32) : Bool :=
  op == 3 || op == 4 || op == 6 || op == 7 || op == 8

def dcCacheIsPou (op : UInt32) : Bool :=
  op == 5 || op == 9 || op == 10 || op == 11

def dcCacheEl0Privileged (op : UInt32) : Bool :=
  op == 3 || op == 10 || op == 11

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
  | _ => (0, 0, 0)

/-- ESR_EL2 value for a cache-maintenance SYS instruction trapped to EL2. -/
def esrForDcCacheTrap (op : UInt32) (rt : Reg) : UInt32 :=
  let (op1, crm, op2) := dcCacheTrapFields op
  let iss : UInt32 :=
    (1 : UInt32) <<< 24 ||| (1 : UInt32) <<< 20 |||
    (op1 <<< 17) ||| ((7 : UInt32) <<< 14) ||| (crm <<< 10) |||
    (op2 <<< 7) ||| rt.val.toUInt32
  (0x62000000 : UInt32) ||| iss

/-- Execute DC/IC cache maintenance. Set/way ops trap EL0 to EL1 and use
    HCR_EL2.TSW at EL1. Point-of-Coherency ops use HCR_EL2.TPCP and
    Point-of-Unification ops use HCR_EL2.TPU; EL0 access requires
    SCTLR_EL1.UCI except for privileged-only IVAC/IALLU/IALLUIS. All
    untrapped cache operations are no-ops in this cacheless model. -/
def executeDcSetWay (m : MachineState) (s : State) (op : UInt32)
    (rt : Reg) : MachineState :=
  let m' := { m with cpu := s }
  if op <= 2 then
    if m'.sys.currentEl == .el0 then
      takeException m' .synchronous .lowerA64 (esrForDcSetWayTrap op rt)
    else if dcSetWayTrapsToEl2 m' then
      takeExceptionToEl2 m' .synchronous .lowerA64 (esrForDcSetWayTrap op rt)
    else m'
  else
    let el := m'.sys.currentEl
    if el == .el0 && dcCacheEl0Privileged op then
      takeException m' .synchronous .lowerA64 esrForUndefinedInstruction
    else if el == .el0 && (m'.sys.sctlrEl1 &&& sctlrUciBit) == 0 then
      takeException m' .synchronous .lowerA64 esrForUndefinedInstruction
    else if (el == .el0 || el == .el1) &&
        ((dcCacheIsPoc op && (m'.sys.hcrEl2 &&& hcrTpcpBit) != 0) ||
         (dcCacheIsPou op && (m'.sys.hcrEl2 &&& hcrTpuBit) != 0)) then
      takeExceptionToEl2 m' .synchronous .lowerA64 (esrForDcCacheTrap op rt)
    else m'

/-- Execute one instruction in the machine+system-register state. SVC enters EL1,
    ERET returns, and timer/GIC interrupts are serviced after the instruction. -/
def stepSystem (m : MachineState) (takeSvc : Bool := true) : SystemOutcome :=
  let advance := fun m' => tickAndService m' 1
  match step m.cpu with
  | .running s => .running (advance { m with cpu := s })
  | .halted c => .halted c
  | .fault r => .fault r
  | .eret s => .running (advance (eret { m with cpu := s }))
  | .sysRead _ _ _ => .fault "MRS requires the extended system step"
  | .sysWrite _ _ _ => .fault "MSR requires the extended system step"
  | .tlbi s isVa isInner rt =>
      .running (advance (executeTlbi m s isVa isInner rt))
  | .tlbiOp s op2 isInner rt =>
      .running (advance (executeTlbiOp m s op2 isInner rt))
  | .dcZva s rt =>
      .running (advance (executeDcZva m s rt))
  | .dcSetWay s op rt =>
      .running (advance (executeDcSetWay m s op rt))
  | .wait s isWfe =>
      .running (advance (executeWait m s isWfe))
  | .svc s imm =>
      let m' := { m with cpu := s }
      if takeSvc then
        .running (advance (takeException m' .synchronous (svcSource m'.sys.pstate) (esrForSvc imm)))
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
