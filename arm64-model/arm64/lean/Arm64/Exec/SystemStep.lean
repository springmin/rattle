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
      | .strided _ _ _ _ _ _ _ =>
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
      | .zaFmlalIdx _ _ _ _ _ _ _ =>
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

/-- Execute a CPU step using effective Streaming VL for SVE/SME instructions,
    then restore the configured base VL. -/
def stepWithSystemVl (m : MachineState) : Outcome :=
  if m.cpu.halted then step m.cpu
  else
    let baseVl := m.cpu.sve.vl
    let w := m.cpu.mem.read32 m.cpu.pc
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
