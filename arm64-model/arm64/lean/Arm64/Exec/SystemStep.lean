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

/-- Deliver pending virtual interrupts to EL1/EL0. Virtual IRQ/FIQ/SError
    always enter EL1 and are gated by HCR_EL2.IMO/FMO/AMO plus VI/VF/VSE,
    TGE=0 and the corresponding DAIF mask. SError takes highest priority,
    followed by FIQ then IRQ. -/
def deliverPendingVirtualInterrupt (m : MachineState) : MachineState :=
  let src := svcSource m.sys.pstate
  if !m.sys.pstate.a && virtualSerrorPending m then
    takeExceptionToEl1 m .serror src
  else if !m.sys.pstate.f && virtualFiqPending m then
    takeExceptionToEl1 m .fiq src
  else if !m.sys.pstate.i && virtualIrqPending m then
    takeExceptionToEl1 m .irq src
  else m

/-- Advance the physical and virtual generic timers by one tick and route
    their interrupts. Physical timer expiry raises PPI 30 in the physical GIC.
    Virtual timer expiry is injected as a virtual IRQ to EL1 when IMO=1 and
    TGE=0; otherwise it is presented as physical PPI 27 through the GIC.
    HCR_EL2.VI/VF/VSE forced virtual interrupts are delivered after physical
    interrupts are serviced. -/
def tickAndService (m : MachineState) (delta : UInt64 := 1) : MachineState :=
  let timer' := m.timer.advance delta
  let vtimer' := m.vtimer.advance delta
  let m0 := syncPhysicalTimerStatus { m with timer := timer', vtimer := vtimer' }
  let gic1 := if physicalTimerPending m0 then m0.gic.raiseIrq 30 else m0.gic
  let m1 := { m0 with gic := gic1 }
  if m.virtGuestMode then
    deliverPendingIrq m1
  else
    let gic2 :=
      if virtualTimerPending m1 && !virtualIrqRoutingEnabled m1 then
        m1.gic.raiseIrq 27
      else m1.gic
    let m2 := { m1 with gic := gic2 }
    deliverPendingVirtualInterrupt (deliverPendingIrq m2)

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

/-- Access-check classification for decoded SVE/SME instructions. -/
def accessTrapOfMisc? (m : MachineState) (op : MiscOp) : Option AccessTrap :=
  match op with
  | .smeControl _ _ _ => checkSmeEnabledTarget m
  | .smeZeroZa => checkSmeAndZaEnabledTarget m
  | .smeZeroZt0 =>
      firstAccessTrap (checkSmeEnabledTarget m) (checkSmeZt0EnabledTarget m)
  | .smeMova _ _ _ _ _ _ _ _ => checkStreamingSveAndZaEnabledTarget m
  | .smeZaMem _ _ _ _ _ _ _ _ => checkStreamingSveAndZaEnabledTarget m
  | .smeMovaz _ _ _ _ _ _ => checkStreamingSveAndZaEnabledTarget m
  | .smeZtOp op =>
      match op with
      | .loadMem _ =>
          firstAccessTrap (checkSmeEnabledTarget m) (checkSmeZt0EnabledTarget m)
      | .storeMem _ =>
          firstAccessTrap (checkSmeEnabledTarget m) (checkSmeZt0EnabledTarget m)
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
      | .zeroZa _ _ _ _ => checkStreamingSveAndZaEnabledTarget m
  | .smeAddZa _ _ _ _ _ => checkStreamingSveAndZaEnabledTarget m
  | .smeMopa _ _ _ _ _ _ _ _ => checkStreamingSveAndZaEnabledTarget m
  | .smeFpMopa _ _ _ _ _ _ => checkStreamingSveAndZaEnabledTarget m
  | .smeBfMopa _ _ _ _ _ _ => checkStreamingSveAndZaEnabledTarget m
  | .smeLuti _ _ _ _ _ _ =>
      firstAccessTrap (checkStreamingSveEnabledTarget m)
        (checkSmeZt0EnabledTarget m)
  | .svePtrue _ _ _ _ => checkSveEnabledTarget m
  | .svePfalse _ => checkSveEnabledTarget m
  | .sveLoadReplicate _ _ _ _ _ => checkSveEnabledTarget m
  | .sveLoadReplicateExt _ _ _ _ _ _ _ => checkSveEnabledTarget m
  | .sveLoadReplicateQuad _ _ _ _ _ _ _ => checkNonStreamingSveEnabledTarget m
  | .sveLoadReplicateOcta _ _ _ _ _ _ _ => checkNonStreamingSveEnabledTarget m
  | .sveMovGpr _ _ _ => checkSveEnabledTarget m
  | .sveArith _ _ _ _ _ => checkSveEnabledTarget m
  | .sveLogic _ _ _ _ => checkSveEnabledTarget m
  | .sveContig _ _ _ _ _ => checkNonStreamingSveEnabledTarget m
  | .sveContigMulti _ _ _ _ _ _ _ _ _ => checkNonStreamingSveEnabledTarget m
  | .sveContigOff _ _ _ _ _ _ => checkNonStreamingSveEnabledTarget m
  | .sveLoadExtend _ _ _ _ _ _ _ _ _ => checkNonStreamingSveEnabledTarget m
  | .sveFaultLoad _ _ _ _ _ _ _ _ _ _ => checkNonStreamingSveEnabledTarget m
  | .sveStoreExtend _ _ _ _ _ _ _ _ => checkNonStreamingSveEnabledTarget m
  | .sveContigNt _ _ _ _ _ => checkNonStreamingSveEnabledTarget m
  | .sveContigNtOff _ _ _ _ _ _ => checkNonStreamingSveEnabledTarget m
  | .sveContigNtScalar _ _ _ _ _ _ => checkNonStreamingSveEnabledTarget m
  | .svePtest _ _ => checkSveEnabledTarget m
  | .sveWhile _ _ _ _ _ _ => checkSveEnabledTarget m
  | .sveIndex _ _ _ _ => checkSveEnabledTarget m
  | .svePredBin _ _ _ _ _ => checkSveEnabledTarget m
  | .sveImmArith _ _ _ _ _ => checkSveEnabledTarget m
  | .sveImmMinMax _ _ _ _ _ => checkSveEnabledTarget m
  | .sveMovImm _ _ _ _ => checkSveEnabledTarget m
  | .sveDupM _ _ _ _ => checkSveEnabledTarget m
  | .sveUnaryInt _ _ _ _ _ => checkSveEnabledTarget m
  | .sveExtend _ _ _ _ _ _ => checkSveEnabledTarget m
  | .sveFpUnary _ _ _ _ _ => checkSveEnabledTarget m
  | .sveFrecpx _ _ _ _ => checkSveEnabledTarget m
  | .sveFscale _ _ _ _ => checkSveEnabledTarget m
  | .sveBfscale _ _ _ => checkSveEnabledTarget m
  | .sveTrig _ _ => checkSveEnabledTarget m
  | .sveFlogb _ _ _ _ => checkSveEnabledTarget m
  | .svePrefetch _ _ _ _ _ _ _ => checkNonStreamingSveEnabledTarget m
  | .sveFpRint _ _ _ _ _ => checkSveEnabledTarget m
  | .sveFpCvt _ _ _ _ _ => checkSveEnabledTarget m
  | .sveFpCross _ _ _ _ _ => checkSveEnabledTarget m
  | .sveFpReduce _ _ _ _ _ => checkSveEnabledTarget m
  | .sveFpAddAcc _ _ _ _ => checkNonStreamingSveEnabledTarget m
  | .sveIntReduce _ _ _ _ _ _ => checkSveEnabledTarget m
  | .sveBitReduce _ _ _ _ _ => checkSveEnabledTarget m
  | .sveLast _ _ _ _ _ => checkSveEnabledTarget m
  | .sveSetffr => checkSveEnabledTarget m
  | .sveWrffr _ => checkNonStreamingSveEnabledTarget m
  | .sveRdffr _ _ _ => checkNonStreamingSveEnabledTarget m
  | .sveGather _ _ _ _ _ _ _ _ => checkNonStreamingSveEnabledTarget m
  | .sveMovPredImm _ _ _ _ _ => checkSveEnabledTarget m
  | .sveMovPredGpr _ _ _ _ => checkSveEnabledTarget m
  | .svePredLogic _ _ _ _ _ => checkSveEnabledTarget m
  | .svePredPerm _ _ _ _ _ => checkSveEnabledTarget m
  | .svePredRev _ _ _ => checkSveEnabledTarget m
  | .sveBrk _ _ _ _ => checkSveEnabledTarget m
  | .sveReduceAdd _ _ _ _ _ => checkSveEnabledTarget m
  | .sveShift _ _ _ _ _ => checkSveEnabledTarget m
  | .sveVarShift _ _ _ _ _ => checkSveEnabledTarget m
  | .svePredShift _ _ _ _ _ => checkSveEnabledTarget m
  | .sveRoundShift _ _ _ _ _ => checkSveEnabledTarget m
  | .sveShiftAcc _ _ _ _ _ => checkSveEnabledTarget m
  | .sveShiftInsert _ _ _ _ _ => checkSveEnabledTarget m
  | .sveRshl _ _ _ _ _ => checkSveEnabledTarget m
  | .sveQshl _ _ _ _ _ => checkSveEnabledTarget m
  | .sveQrshl _ _ _ _ _ => checkSveEnabledTarget m
  | .sveAbd _ _ _ _ _ => checkSveEnabledTarget m
  | .svePmul _ _ _ => checkSveEnabledTarget m
  | .sveTbl _ _ _ _ => checkSveEnabledTarget m
  | .sveTbx _ _ _ _ => checkSveEnabledTarget m
  | .sveMul _ _ _ _ => checkSveEnabledTarget m
  | .sveFpBin _ _ _ _ _ => checkSveEnabledTarget m
  | .sveFpPredBin _ _ _ _ _ => checkSveEnabledTarget m
  | .sveFpPair _ _ _ _ _ => checkSveEnabledTarget m
  | .sveCmp _ _ _ _ _ _ => checkSveEnabledTarget m
  | .sveCmpImm _ _ _ _ _ _ _ => checkSveEnabledTarget m
  | .sveCmpWide _ _ _ _ _ _ => checkSveEnabledTarget m
  | .sveDiv _ _ _ _ _ => checkSveEnabledTarget m
  | .sveDupLane _ _ _ _ => checkSveEnabledTarget m
  | .sveInsr _ _ _ => checkSveEnabledTarget m
  | .sveFabd _ _ _ _ => checkSveEnabledTarget m
  | .sveFmulx _ _ _ _ => checkSveEnabledTarget m
  | .sveFdivr _ _ _ _ => checkSveEnabledTarget m
  | .sveMla _ _ _ _ _ _ => checkSveEnabledTarget m
  | .sveMad _ _ _ _ _ _ => checkSveEnabledTarget m
  | .sveDot _ _ _ _ => checkSveEnabledTarget m
  | .sveMatch _ _ _ _ _ => checkSveEnabledTarget m
  | .sveNarrowShift _ _ _ _ _ _ => checkSveEnabledTarget m
  | .sveSatNarrowShift _ _ _ _ _ _ _ => checkSveEnabledTarget m
  | .sveSqshrun _ _ _ _ _ _ => checkSveEnabledTarget m
  | .sveSqxtn _ _ _ _ _ => checkSveEnabledTarget m
  | .sveAddhn _ _ _ _ _ _ => checkSveEnabledTarget m
  | .sveSubhn _ _ _ _ _ _ => checkSveEnabledTarget m
  | .sveSatAcc _ _ _ _ _ => checkSveEnabledTarget m
  | .sveSqUnary _ _ _ _ _ => checkSveEnabledTarget m
  | .sveHadd _ _ _ _ _ _ => checkSveEnabledTarget m
  | .sveHsub _ _ _ _ _ _ => checkSveEnabledTarget m
  | .svePair _ _ _ _ _ => checkSveEnabledTarget m
  | .sveAddLongPair _ _ _ _ _ => checkSveEnabledTarget m
  | .svePmull _ _ _ _ _ => checkSveEnabledTarget m
  | .sveAba _ _ _ _ _ => checkSveEnabledTarget m
  | .sveAbal _ _ _ _ _ _ => checkSveEnabledTarget m
  | .sveAbdl _ _ _ _ _ _ => checkSveEnabledTarget m
  | .sveAddSubLong _ _ _ _ _ _ _ => checkSveEnabledTarget m
  | .sveAddSubLongBT _ _ _ _ _ => checkSveEnabledTarget m
  | .sveSqdmulh _ _ _ _ _ => checkSveEnabledTarget m
  | .sveSqrdml _ _ _ _ _ => checkSveEnabledTarget m
  | .sveMlal _ _ _ _ _ _ _ => checkSveEnabledTarget m
  | .sveMull _ _ _ _ _ _ => checkSveEnabledTarget m
  | .sveSqdmlal _ _ _ _ _ _ => checkSveEnabledTarget m
  | .sveSqdmull _ _ _ _ _ => checkSveEnabledTarget m
  | .sveMulh _ _ _ _ _ => checkSveEnabledTarget m
  | .sveExt _ _ _ => checkSveEnabledTarget m
  | .sveEor3 _ _ _ => checkSveEnabledTarget m
  | .sveBitwise _ _ _ _ => checkSveEnabledTarget m
  | .sveEorBT _ _ _ _ _ => checkSveEnabledTarget m
  | .sveXar _ _ _ _ => checkSveEnabledTarget m
  | .sveHistcnt _ _ _ _ _ => checkSveEnabledTarget m
  | .sveHistseg _ _ _ => checkSveEnabledTarget m
  | .sveCompact _ _ _ _ => checkNonStreamingSveEnabledTarget m
  | .sveSplice _ _ _ _ => checkSveEnabledTarget m
  | .sveClast _ _ _ _ _ => checkSveEnabledTarget m
  | .sveIncDecP _ _ _ _ => checkSveEnabledTarget m
  | .sveIncDecPSat _ _ _ _ _ => checkSveEnabledTarget m
  | .sveIncDecPVecSat _ _ _ _ _ => checkSveEnabledTarget m
  | .sveFexpa _ _ _ => checkNonStreamingSveEnabledTarget m
  | .sveAesRound _ _ _ => checkSveEnabledTarget m
  | .sveAesMix _ _ => checkSveEnabledTarget m
  | .sveSm4e _ _ => checkSveEnabledTarget m
  | .sveSm4ekey _ _ _ => checkSveEnabledTarget m
  | .sveRax1 _ _ _ => checkSveEnabledTarget m
  | .sveMmla _ _ _ _ => checkSveEnabledTarget m
  | .sveFmmla _ _ _ _ => checkSveEnabledTarget m
  | .sveBitperm _ _ _ _ _ => checkSveEnabledTarget m
  | .sveComplexAdd _ _ _ _ _ => checkSveEnabledTarget m
  | .sveAdcl _ _ _ _ _ _ => checkSveEnabledTarget m
  | .sveFpDupImm _ _ _ _ _ => checkSveEnabledTarget m
  | .sveFcadd _ _ _ _ _ => checkSveEnabledTarget m
  | .sveFpWideningFma _ _ _ _ _ => checkSveEnabledTarget m
  | .sveFpWideningFms _ _ _ _ _ => checkSveEnabledTarget m
  | .sveBfDot _ _ _ _ => checkSveEnabledTarget m
  | .sveBfMmla _ _ _ => checkSveEnabledTarget m
  | .sveBfCvt _ _ _ _ => checkSveEnabledTarget m
  | .sveFpCvtNt _ _ _ _ => checkSveEnabledTarget m
  | .sveFpCvtLt _ _ _ _ => checkSveEnabledTarget m
  | .sveFpCvtX _ _ _ => checkSveEnabledTarget m
  | .sveComplexMla _ _ _ _ _ _ => checkSveEnabledTarget m
  | .sveFcmla _ _ _ _ _ _ => checkSveEnabledTarget m
  | .sveMovprfx _ _ _ _ _ => checkSveEnabledTarget m
  | .sveMovprfxUnpred _ _ => checkSveEnabledTarget m
  | .svePerm _ _ _ _ _ => checkSveEnabledTarget m
  | .sveRev _ _ _ => checkSveEnabledTarget m
  | .sveSel _ => checkSveEnabledTarget m
  | .svePredCount _ => checkSveEnabledTarget m
  | .sveRdvl _ _ => checkSveEnabledTarget m
  | .sveAddvl _ _ _ => checkSveEnabledTarget m
  | .sveSatArith _ _ _ _ _ => checkSveEnabledTarget m
  | .sveUnpk _ _ _ _ _ => checkSveEnabledTarget m
  | .sveContigScalar _ _ _ _ _ _ => checkNonStreamingSveEnabledTarget m
  | .sveFpFma _ _ _ _ _ _ => checkSveEnabledTarget m
  | .sveFpCmp _ _ _ _ _ _ => checkSveEnabledTarget m
  | .sveFpCmpZero _ _ _ _ _ => checkSveEnabledTarget m
  | .sveCount _ _ _ _ _ _ => checkSveEnabledTarget m
  | _ => none

/-- NEON/AdvSIMD MiscOps that require FA64 in Streaming SVE mode. -/
def miscNeedsFa64 : MiscOp → Bool
  | .bitSelect _ _ _ _ => true
  | .dupLane _ _ _ _ => true
  | .fmovVecImm _ _ _ => true
  | .reduce _ _ _ _ => true
  | .addp _ _ _ _ => true
  | .faddp _ _ _ _ => true
  | .ext _ _ _ _ _ => true
  | .readLane _ _ _ _ _ _ => true
  | .insLaneGpr _ _ _ _ => true
  | .insLaneVec _ _ _ _ _ => true
  | .perm _ _ _ _ _ => true
  | .fcvtl _ _ _ => true
  | .fcvtn _ _ _ => true
  | .widenShift _ _ _ _ _ _ => true
  | .vdupGpr _ _ _ => true
  | .vShiftVec _ _ _ _ _ => true
  | .vxtn _ _ _ _ => true
  | .vshll _ _ _ _ => true
  | .vBitwiseQ0 _ _ _ _ => true
  | .satBin _ _ _ _ _ => true
  | .pairwiseLong _ _ _ _ _ _ => true
  | .cnt _ _ _ => true
  | .revBlock _ _ _ _ => true
  | .structSingle _ _ _ _ _ _ _ => true
  | .structPair _ _ _ _ _ _ => true
  | .structGroup _ _ _ _ _ _ _ => true
  | .structReplicate _ _ _ _ _ _ => true
  | _ => false

/-- Full-A64/NEON instructions requiring FA64 when PSTATE.SM=1. -/
def instrNeedsFa64 : Instr → Bool
  | .vadd16b _ _ _ => true
  | .vsub16b _ _ _ => true
  | .vadd8b _ _ _ => true
  | .vsub8b _ _ _ => true
  | .vadd4s _ _ _ => true
  | .vsub4s _ _ _ => true
  | .vmul4s _ _ _ => true
  | .vadd2d _ _ _ => true
  | .vsub2d _ _ _ => true
  | .addpD _ _ => true
  | .saddw2d _ _ _ => true
  | .saddw2dHigh _ _ _ => true
  | .vdup16b _ _ => true
  | .vdup4s _ _ => true
  | .vzero16b _ => true
  | .vzero2d _ => true
  | .vand16b _ _ _ => true
  | .vbic16b _ _ _ => true
  | .veor _ _ _ => true
  | .vorr _ _ _ => true
  | .vAddSize _ _ _ _ => true
  | .vSubSize _ _ _ _ => true
  | .vMulSize _ _ _ _ => true
  | .vMinMax _ _ _ _ _ => true
  | .vCmp _ _ _ _ _ => true
  | .vMla _ _ _ _ _ => true
  | .vUnary _ _ _ _ => true
  | .vMovi _ _ _ _ => true
  | .vShiftImm _ _ _ _ _ => true
  | _ => false

/-- SVE/SME MiscOps whose execution depends on CurrentVL. -/
def miscUsesStreamingVl : MiscOp → Bool
  | .svePtrue _ _ _ _ => true
  | .svePfalse _ => true
  | .sveLoadReplicate _ _ _ _ _ => true
  | .sveLoadReplicateExt _ _ _ _ _ _ _ => true
  | .sveLoadReplicateQuad _ _ _ _ _ _ _ => true
  | .sveLoadReplicateOcta _ _ _ _ _ _ _ => true
  | .sveMovGpr _ _ _ => true
  | .sveArith _ _ _ _ _ => true
  | .sveLogic _ _ _ _ => true
  | .sveContig _ _ _ _ _ => true
  | .sveContigMulti _ _ _ _ _ _ _ _ _ => true
  | .sveContigOff _ _ _ _ _ _ => true
  | .sveLoadExtend _ _ _ _ _ _ _ _ _ => true
  | .sveFaultLoad _ _ _ _ _ _ _ _ _ _ => true
  | .sveStoreExtend _ _ _ _ _ _ _ _ => true
  | .sveContigNt _ _ _ _ _ => true
  | .sveContigNtOff _ _ _ _ _ _ => true
  | .sveContigNtScalar _ _ _ _ _ _ => true
  | .svePtest _ _ => true
  | .sveWhile _ _ _ _ _ _ => true
  | .sveIndex _ _ _ _ => true
  | .svePredBin _ _ _ _ _ => true
  | .sveImmArith _ _ _ _ _ => true
  | .sveImmMinMax _ _ _ _ _ => true
  | .sveMovImm _ _ _ _ => true
  | .sveDupM _ _ _ _ => true
  | .sveUnaryInt _ _ _ _ _ => true
  | .sveExtend _ _ _ _ _ _ => true
  | .sveFpUnary _ _ _ _ _ => true
  | .sveFrecpx _ _ _ _ => true
  | .sveFscale _ _ _ _ => true
  | .sveBfscale _ _ _ => true
  | .sveTrig _ _ => true
  | .sveFlogb _ _ _ _ => true
  | .svePrefetch _ _ _ _ _ _ _ => true
  | .sveFpRint _ _ _ _ _ => true
  | .sveFpCvt _ _ _ _ _ => true
  | .sveFpCross _ _ _ _ _ => true
  | .sveFpReduce _ _ _ _ _ => true
  | .sveFpAddAcc _ _ _ _ => true
  | .sveIntReduce _ _ _ _ _ _ => true
  | .sveBitReduce _ _ _ _ _ => true
  | .sveLast _ _ _ _ _ => true
  | .sveSetffr => true
  | .sveWrffr _ => true
  | .sveRdffr _ _ _ => true
  | .sveGather _ _ _ _ _ _ _ _ => true
  | .sveMovPredImm _ _ _ _ _ => true
  | .sveMovPredGpr _ _ _ _ => true
  | .svePredLogic _ _ _ _ _ => true
  | .svePredPerm _ _ _ _ _ => true
  | .svePredRev _ _ _ => true
  | .sveBrk _ _ _ _ => true
  | .sveReduceAdd _ _ _ _ _ => true
  | .sveShift _ _ _ _ _ => true
  | .sveVarShift _ _ _ _ _ => true
  | .svePredShift _ _ _ _ _ => true
  | .sveRoundShift _ _ _ _ _ => true
  | .sveShiftAcc _ _ _ _ _ => true
  | .sveShiftInsert _ _ _ _ _ => true
  | .sveRshl _ _ _ _ _ => true
  | .sveQshl _ _ _ _ _ => true
  | .sveQrshl _ _ _ _ _ => true
  | .sveAbd _ _ _ _ _ => true
  | .svePmul _ _ _ => true
  | .sveTbl _ _ _ _ => true
  | .sveTbx _ _ _ _ => true
  | .sveMul _ _ _ _ => true
  | .sveFpBin _ _ _ _ _ => true
  | .sveFpPredBin _ _ _ _ _ => true
  | .sveFpPair _ _ _ _ _ => true
  | .sveCmp _ _ _ _ _ _ => true
  | .sveCmpImm _ _ _ _ _ _ _ => true
  | .sveCmpWide _ _ _ _ _ _ => true
  | .sveDiv _ _ _ _ _ => true
  | .sveDupLane _ _ _ _ => true
  | .sveInsr _ _ _ => true
  | .sveFabd _ _ _ _ => true
  | .sveFmulx _ _ _ _ => true
  | .sveFdivr _ _ _ _ => true
  | .sveMla _ _ _ _ _ _ => true
  | .sveMad _ _ _ _ _ _ => true
  | .sveDot _ _ _ _ => true
  | .sveMatch _ _ _ _ _ => true
  | .sveNarrowShift _ _ _ _ _ _ => true
  | .sveSatNarrowShift _ _ _ _ _ _ _ => true
  | .sveSqshrun _ _ _ _ _ _ => true
  | .sveSqxtn _ _ _ _ _ => true
  | .sveAddhn _ _ _ _ _ _ => true
  | .sveSubhn _ _ _ _ _ _ => true
  | .sveSatAcc _ _ _ _ _ => true
  | .sveSqUnary _ _ _ _ _ => true
  | .sveHadd _ _ _ _ _ _ => true
  | .sveHsub _ _ _ _ _ _ => true
  | .svePair _ _ _ _ _ => true
  | .sveAddLongPair _ _ _ _ _ => true
  | .svePmull _ _ _ _ _ => true
  | .sveAba _ _ _ _ _ => true
  | .sveAbal _ _ _ _ _ _ => true
  | .sveAbdl _ _ _ _ _ _ => true
  | .sveAddSubLong _ _ _ _ _ _ _ => true
  | .sveAddSubLongBT _ _ _ _ _ => true
  | .sveSqdmulh _ _ _ _ _ => true
  | .sveSqrdml _ _ _ _ _ => true
  | .sveMlal _ _ _ _ _ _ _ => true
  | .sveMull _ _ _ _ _ _ => true
  | .sveSqdmlal _ _ _ _ _ _ => true
  | .sveSqdmull _ _ _ _ _ => true
  | .sveMulh _ _ _ _ _ => true
  | .sveExt _ _ _ => true
  | .sveEor3 _ _ _ => true
  | .sveBitwise _ _ _ _ => true
  | .sveEorBT _ _ _ _ _ => true
  | .sveXar _ _ _ _ => true
  | .sveHistcnt _ _ _ _ _ => true
  | .sveHistseg _ _ _ => true
  | .sveCompact _ _ _ _ => true
  | .sveSplice _ _ _ _ => true
  | .sveClast _ _ _ _ _ => true
  | .sveIncDecP _ _ _ _ => true
  | .sveIncDecPSat _ _ _ _ _ => true
  | .sveIncDecPVecSat _ _ _ _ _ => true
  | .sveFexpa _ _ _ => true
  | .sveAesRound _ _ _ => true
  | .sveAesMix _ _ => true
  | .sveSm4e _ _ => true
  | .sveSm4ekey _ _ _ => true
  | .sveRax1 _ _ _ => true
  | .sveMmla _ _ _ _ => true
  | .sveFmmla _ _ _ _ => true
  | .sveBitperm _ _ _ _ _ => true
  | .sveComplexAdd _ _ _ _ _ => true
  | .sveAdcl _ _ _ _ _ _ => true
  | .sveFpDupImm _ _ _ _ _ => true
  | .sveFcadd _ _ _ _ _ => true
  | .sveFpWideningFma _ _ _ _ _ => true
  | .sveFpWideningFms _ _ _ _ _ => true
  | .sveBfDot _ _ _ _ => true
  | .sveBfMmla _ _ _ => true
  | .sveBfCvt _ _ _ _ => true
  | .sveFpCvtNt _ _ _ _ => true
  | .sveFpCvtLt _ _ _ _ => true
  | .sveFpCvtX _ _ _ => true
  | .sveComplexMla _ _ _ _ _ _ => true
  | .sveFcmla _ _ _ _ _ _ => true
  | .sveMovprfx _ _ _ _ _ => true
  | .sveMovprfxUnpred _ _ => true
  | .svePerm _ _ _ _ _ => true
  | .sveRev _ _ _ => true
  | .sveSel _ => true
  | .svePredCount _ => true
  | .sveRdvl _ _ => true
  | .sveAddvl _ _ _ => true
  | .sveSatArith _ _ _ _ _ => true
  | .sveUnpk _ _ _ _ _ => true
  | .sveContigScalar _ _ _ _ _ _ => true
  | .sveFpFma _ _ _ _ _ _ => true
  | .sveFpCmp _ _ _ _ _ _ => true
  | .sveFpCmpZero _ _ _ _ _ => true
  | .sveCount _ _ _ _ _ _ => true
  | .smeMova _ _ _ _ _ _ _ _ => true
  | .smeZaMem _ _ _ _ _ _ _ _ => true
  | .smeMovaz _ _ _ _ _ _ => true
  | .smeZtOp _ => true
  | .smeAddZa _ _ _ _ _ => true
  | .smeMopa _ _ _ _ _ _ _ _ => true
  | .smeFpMopa _ _ _ _ _ _ => true
  | .smeBfMopa _ _ _ _ _ _ => true
  | .smeLuti _ _ _ _ _ _ => true
  | _ => false

def instrUsesStreamingVl : Instr → Bool
  | .vFp (.misc op) => miscUsesStreamingVl op
  | _ => false

def restoreOutcomeVl (vl : Nat) : Outcome → Outcome
  | .running s => .running { s with sve := { s.sve with vl := vl } }
  | .halted c => .halted c
  | .fault r => .fault r
  | .svc s imm => .svc { s with sve := { s.sve with vl := vl } } imm
  | .hvc s imm => .hvc { s with sve := { s.sve with vl := vl } } imm
  | .smc s imm => .smc { s with sve := { s.sve with vl := vl } } imm
  | .eret s => .eret { s with sve := { s.sve with vl := vl } }
  | .sysRead s rd id => .sysRead { s with sve := { s.sve with vl := vl } } rd id
  | .sysWrite s id rn => .sysWrite { s with sve := { s.sve with vl := vl } } id rn
  | .tlbi s isVa isInner rt =>
      .tlbi { s with sve := { s.sve with vl := vl } } isVa isInner rt
  | .tlbiOp s op2 isInner rt =>
      .tlbiOp { s with sve := { s.sve with vl := vl } } op2 isInner rt
  | .dcZva s rt => .dcZva { s with sve := { s.sve with vl := vl } } rt
  | .dcSetWay s op rt => .dcSetWay { s with sve := { s.sve with vl := vl } } op rt
  | .wait s isWfe => .wait { s with sve := { s.sve with vl := vl } } isWfe

/-- Execute a CPU step using effective Streaming VL for SVE/SME instructions,
    then restore the configured base VL. -/
def stepWithSystemVl (m : MachineState) : Outcome :=
  if m.cpu.halted then step m.cpu
  else if !m.cpu.sme.sm then
    let baseVl := m.cpu.sve.vl
    let effVl := effectiveNonStreamingVl m
    if effVl == baseVl then step m.cpu
    else restoreOutcomeVl baseVl
      (step { m.cpu with sve := { m.cpu.sve with vl := effVl } })
  else
    let baseVl := m.cpu.sve.vl
    let w := m.cpu.mem.read32 m.cpu.pc
    match decode? w with
    | some i =>
        if instrUsesStreamingVl i then
          let mExec := { m with
            cpu := { m.cpu with
              sve := { m.cpu.sve with vl := effectiveStreamingVl m } } }
          restoreOutcomeVl baseVl (step mExec.cpu)
        else step m.cpu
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
        | .unary _ _ _ _ => true
        | .mla _ _ _ _ _ => true
        | .cvt _ _ _ _ => true
        | .rint _ _ _ _ => true
        | .cvtInt _ _ _ _ => true
        | .cmp _ _ _ _ _ => true
        | .misc op => miscNeedsFa64 op
      if needsFa64 then checkFa64StreamingTarget m else none
  | .mrs _ id => if id == .svcr then checkSmeEnabledTarget m else none
  | .msr id _ => if id == .svcr then checkSmeEnabledTarget m else none
  | _ => if instrNeedsFa64 i then checkFa64StreamingTarget m else none

/-- Decode the current instruction and, if it is trapped before execution,
    return the state after taking the access trap. -/
def trappedInstructionState? (m : MachineState) : Option MachineState :=
  if m.cpu.halted then none
  else
    let w := m.cpu.mem.read32 m.cpu.pc
    match decode? w with
    | none => none
    | some i =>
        match accessTrapOfInstr? m i with
        | none => none
        | some trap => some (takeAccessTrap m trap)

/-- Execute one instruction in the machine+system-register state. SVC enters EL1,
    ERET returns, and timer/GIC interrupts are serviced after the instruction. -/
def stepSystem (m : MachineState) (takeSvc : Bool := true) : SystemOutcome :=
  let advance := fun m' => tickAndService m' 1
  match trappedInstructionState? m with
  | some trapped => .running (advance trapped)
  | none =>
  match stepWithSystemVl m with
  | .running s => .running (advance { m with cpu := s })
  | .halted c => .halted c
  | .fault r => .fault r
  | .eret s =>
      let m' := { m with cpu := { s with pc := s.pc - 4 } }
      .running (advance (eretSystem m'))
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
