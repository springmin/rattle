-- SPDX-License-Identifier: Apache-2.0
import Arm64.Exec.SystemStep
import Arm64.Exec.MmuStep
import Arm64.State.El2

namespace Arm64

/-- EL2 host plus virtual GIC and virtual timer state. -/
structure VirtMachineState where
  host : MachineState := {}
  el2 : El2State := {}
  vgic : GicState := {}
  vtimer : GenericTimer := {}
  vtimerLpi : Option Nat := none
  vstlb : TlbState := {}
  /-- Model switch enabling guest instruction fetch through stage-1 and
      stage-2 translation. Defaults to false so existing guest tests that place
      code at physical addresses without code mappings keep legacy behavior. -/
  guestFetchTranslate : Bool := false
deriving Inhabited

inductive VirtOutcome where
  | running (v : VirtMachineState)
  | halted (code : Int)
  | fault (reason : String)
  | svc (v : VirtMachineState) (imm : UInt32)

def VirtMachineState.enterGuestVirt (v : VirtMachineState) (guestPc : UInt64)
    (guestPstate : PState) : VirtMachineState :=
  let (m', e') := enterGuest v.host v.el2 guestPc guestPstate
  { v with host := m', el2 := e' }

/-- Acknowledge one pending virtual GIC interrupt (NMI first) and enter EL1's
    IRQ vector. -/
def VirtMachineState.takeVirtualGicIrq? (v : VirtMachineState) :
    Option VirtMachineState :=
  let enter (gic' : GicState) : Option VirtMachineState :=
    let host' := takeExceptionToEl1 v.host .irq (svcSource v.host.sys.pstate)
    some { v with host := host', vgic := gic' }
  match v.vgic.pendingNmiListIrq? with
  | some (idx, _) =>
      let (_, gic') := v.vgic.ackListReg idx
      enter gic'
  | none =>
      match v.vgic.pendingNmi? with
      | some _ =>
          let (_, gic') := v.vgic.acknowledgeNmi
          enter gic'
      | none =>
      match v.vgic.pendingNmiVlpi? with
      | some (vpeId, vlpi) =>
          let (_, gic') := v.vgic.acknowledgeVlpi vpeId vlpi
          enter gic'
      | none =>
          match v.vgic.pendingListIrq? with
          | some (idx, _) =>
              let (_, gic') := v.vgic.ackListReg idx
              enter gic'
          | none =>
              match v.vgic.pendingLpi? with
              | some lpi =>
                  let (_, gic') := v.vgic.acknowledgeLpi lpi
                  enter gic'
              | none =>
                  match v.vgic.pendingVlpi? with
                  | some (vpeId, vlpi) =>
                      let (_, gic') := v.vgic.acknowledgeVlpi vpeId vlpi
                      enter gic'
                  | none =>
                      match (if v.vgic.vpeActive then
                               v.vgic.pendingVsgi? v.vgic.runningVpe else none) with
                      | some sgi =>
                          let (_, gic') := v.vgic.acknowledgeVsgi v.vgic.runningVpe sgi
                          enter gic'
                      | none =>
                          match v.vgic.pendingIrq? with
                          | some _ =>
                              let (_, gic') := v.vgic.acknowledge
                              enter gic'
                          | none => none

/-- Deliver a virtual IRQ to EL1 when HCR_EL2.IMO=1 and unmasked. A virtual
    GIC NMI or forced virtual IRQ with HCRX_EL2.VINMI=1 and VI=1 has
    Superpriority and bypasses PSTATE.I when SCTLR_EL1.NMI=1. -/
def VirtMachineState.takeVirtIrq? (v : VirtMachineState) :
    Option VirtMachineState :=
  if !v.el2.inGuest then none
  else
    let host := { v.host with
      sys := { v.host.sys with hcrEl2 := v.el2.hcrEl2 } }
    let superpriority :=
      (v.vgic.pendingNmiListIrq?.isSome || v.vgic.pendingNmi?.isSome ||
          v.vgic.pendingNmiVlpi?.isSome) ||
        (v.el2.hasForcedVirtualIrq && hcrxVinmiEnabled host)
    if (v.el2.hcrEl2 &&& hcrImoBit) == 0 ||
        interruptBlockedAt host .irq .el1 superpriority then none
    else
      match v.takeVirtualGicIrq? with
      | some v' => some v'
      | none =>
          if v.el2.hasForcedVirtualIrq then
            some { v with host :=
              takeExceptionToEl1 v.host .irq (svcSource v.host.sys.pstate) }
          else none

/-- Deliver a virtual FIQ to EL1 when HCR_EL2.FMO=1 and unmasked. Forced
    virtual FIQ with HCRX_EL2.VFNMI=1 and VF=1 has Superpriority. -/
def VirtMachineState.takeVirtFiq? (v : VirtMachineState) :
    Option VirtMachineState :=
  if !v.el2.inGuest then none
  else
    let host := { v.host with
      sys := { v.host.sys with hcrEl2 := v.el2.hcrEl2 } }
    let superpriority :=
      v.el2.hasForcedVirtualFiq && hcrxVfnmiEnabled host
    if (v.el2.hcrEl2 &&& hcrFmoBit) == 0 ||
        interruptBlockedAt host .fiq .el1 superpriority then none
    else if v.el2.hasForcedVirtualFiq then
      some { v with host :=
        takeExceptionToEl1 v.host .fiq (svcSource v.host.sys.pstate) }
    else none

/-- Deliver a virtual SError to EL1 when HCR_EL2.AMO=1 and PSTATE.A=0. -/
def VirtMachineState.takeVirtSerror? (v : VirtMachineState) :
    Option VirtMachineState :=
  if !v.el2.inGuest then none
  else if (v.el2.hcrEl2 &&& hcrAmoBit) == 0 || v.host.sys.pstate.a then none
  else if v.el2.hasForcedVirtualSerror then
    let esr :=
      (v.host.sys.fgt2.vsesrEl2 &&& vsesrSyndromeMask).toUInt32
    let host := takeExceptionToEl1 v.host .serror
      (svcSource v.host.sys.pstate) esr
    let host := { host with sys := { host.sys with
      hcrEl2 := host.sys.hcrEl2 &&& ~~~hcrVseBit } }
    let el2 := { v.el2 with hcrEl2 := v.el2.hcrEl2 &&& ~~~hcrVseBit }
    some { v with host := host, el2 := el2 }
  else none

/-- Raise an IRQ in the virtual GIC and deliver to the guest when unmasked.
    Virtual IRQ/FIQ/SError always target EL1 and are gated by HCR_EL2
    IMO/FMO/AMO respectively and the forced VI/VF/VSE bits. -/
def VirtMachineState.deliverPendingIrq (v : VirtMachineState) : VirtMachineState :=
  match v.takeVirtIrq? with
  | some v' => v'
  | none =>
      match v.takeVirtFiq? with
      | some v' => v'
      | none =>
          match v.takeVirtSerror? with
          | some v' => v'
          | none => v

def VirtMachineState.injectVirtIrq (v : VirtMachineState) (irq : Nat) : VirtMachineState :=
  let v' := { v with vgic := v.vgic.raiseIrq irq }
  v'.deliverPendingIrq

def VirtMachineState.injectVirtualIrqLr (v : VirtMachineState) (idx vintid : Nat) :
    VirtMachineState :=
  { v with vgic := v.vgic.injectListIrq idx vintid }

def VirtMachineState.eoiVirtualIrqLr (v : VirtMachineState) (vintid : Nat) : VirtMachineState :=
  { v with vgic := v.vgic.eoiListReg vintid }

/-- Advance (optionally) and service the virtual timer; on expiry raise the
    configured LPI, or PPI 27 by default, deliver to the guest, and synchronize
    the LPI pending table. CNTHCTL_EL2.CNTVMASK suppresses the interrupt in
    Root/Realm security state. -/
def VirtMachineState.serviceVirtTimer (v : VirtMachineState) (advance : Bool)
    (delta : UInt64 := 1) : VirtMachineState :=
  let vt' := if advance then v.vtimer.advance delta else v.vtimer
  let timerMasked :=
    (v.host.sys.security == .root || v.host.sys.security == .secure) &&
      (v.host.sys.cnthctlEl2 &&& cnthctlCntvMaskBit) != 0
  let gic' :=
    if vt'.pendingIrq && !timerMasked then
      match v.vtimerLpi with
      | some intid => v.vgic.raiseLpi intid
      | none => v.vgic.raiseIrq 27
    else v.vgic
  let v' := { v with vtimer := vt', vgic := gic' }
  let delivered := v'.deliverPendingIrq
  match v.vtimerLpi with
  | some _ =>
      let mem' := delivered.vgic.writeLpiPendingTable delivered.host.cpu.mem
      { delivered with
          host := { delivered.host with
            cpu := { delivered.host.cpu with mem := mem' } } }
  | none => delivered

def VirtMachineState.tickVirt (v : VirtMachineState) (delta : UInt64 := 1) :
    VirtMachineState :=
  v.serviceVirtTimer true delta

/-- Synchronize the virtual GIC LPI config and pending tables into guest memory. -/
def VirtMachineState.syncGuestLpiTables (v : VirtMachineState) : VirtMachineState :=
  let mem1 := v.vgic.writeLpiConfigTable v.host.cpu.mem
  let mem2 := v.vgic.writeLpiPendingTable mem1
  { v with host := { v.host with cpu := { v.host.cpu with mem := mem2 } } }

/-- Submit an ITS command into the memory-backed guest command queue and process it. -/
def VirtMachineState.guestItsSubmit (v : VirtMachineState) (cmd : ItsCommand) :
    VirtMachineState :=
  let p := v.vgic.itsMemoryEnqueue v.host.cpu.mem cmd
  let q := p.2.itsProcessQueueMemoryTables p.1
  { v with host := { v.host with cpu := { v.host.cpu with mem := q.1 } }, vgic := q.2 }

/-- Guest ITS doorbell: process queued commands, load LPI config/pending from guest
    memory, translate DeviceID/EventID, raise/deliver the LPI and write back the
    pending table. -/
def VirtMachineState.guestItsDoorbell (v : VirtMachineState)
    (deviceId eventId : Nat) : VirtMachineState :=
  let q := v.vgic.itsProcessQueueMemoryTables v.host.cpu.mem
  let g0 := q.2
  let mem0 := q.1
  let vlookup := g0.itsMemoryLookupVirtual mem0 deviceId eventId
  let p : Option Nat × GicState :=
    match vlookup with
    | some (vintid, vpeId, _) =>
        let gCfg : GicState :=
          if g0.gicrVpropbaser != 0 then
            GicState.loadVlpiConfig g0 mem0 vpeId vintid
          else g0
        let gPend : GicState :=
          if g0.gicrVpendbaser != 0 then
            GicState.loadVlpiPending gCfg mem0 vpeId vintid
          else gCfg
        (none, GicState.raiseVlpi gPend vpeId vintid)
    | none =>
        match g0.itsMemoryLookup mem0 deviceId eventId with
        | some intid => (some intid, GicState.raiseLpi g0 intid)
        | none => GicState.itsTranslate g0 deviceId eventId
  let g2 : GicState :=
    match p.1 with
    | some intid =>
        let gCfg : GicState := GicState.loadLpiConfig p.2 mem0 intid
        let gPend : GicState := GicState.loadLpiPending gCfg mem0 intid
        GicState.raiseLpi gPend intid
    | none => p.2
  let v0 := { v with
    host := { v.host with cpu := { v.host.cpu with mem := mem0 } }
    vgic := g2 }
  let v2 := v0.deliverPendingIrq
  let memA := v2.vgic.writeLpiPendingTable v2.host.cpu.mem
  let mem' :=
    if v2.vgic.gicrVpendbaser != 0 then v2.vgic.writeVlpiPendingTable memA else memA
  let vgic' :=
    if v2.vgic.gicrVpendbaser != 0 then v2.vgic.finishVptWriteback else v2.vgic
  { v2 with host := { v2.host with cpu := { v2.host.cpu with mem := mem' } },
            vgic := vgic' }

def VirtMachineState.trapIrqToEl2Virt (v : VirtMachineState) : VirtMachineState :=
  let (m', e') := trapIrqToEl2 v.host v.el2
  { v with host := m', el2 := e' }

def VirtMachineState.forceVirtualIrq (v : VirtMachineState) : VirtMachineState :=
  { v with el2 := v.el2.forceVirtualIrq }

def VirtMachineState.forceVirtualFiq (v : VirtMachineState) : VirtMachineState :=
  { v with el2 := v.el2.forceVirtualFiq }

def VirtMachineState.forceVirtualSerror (v : VirtMachineState) : VirtMachineState :=
  { v with el2 := v.el2.forceVirtualSerror }

def VirtMachineState.stage2Active (v : VirtMachineState) : Bool :=
  v.el2.inGuest && el2VmEnabled v.el2.hcrEl2 && v.el2.vttbrEl2 != 0

/-- Stage-2 permission configuration for a guest's VTCR_EL2/S2PIR/S2POR. -/
def VirtMachineState.s2PermConfig (v : VirtMachineState) : S2PermConfig :=
  S2PermConfig.make ((v.host.sys.scrEl3 &&& scrPienBit) != 0)
    v.el2.vtcrEl2 v.host.sys.fgt2.s1pie.s2pirEl2 v.host.sys.fgt2.s1pie.s2porEl1

/-- Whether stage-2 hardware descriptor AF/dirty updates are enabled
    (VTCR_EL2.HA=1). -/
def VirtMachineState.stage2HwUpdateActive (v : VirtMachineState) : Bool :=
  (v.el2.vtcrEl2 &&& vtcrEl2HaBit) != 0

/-- Translate a guest physical address through the active stage-2 table
    format and return the possibly updated descriptor memory. With
    VTCR_EL2.HA=1, FEAT_HAF/HAFDBS/HAFT hardware AF and dirty updates are
    applied to both 64-bit and VMSAv9-128 stage-2 table walks. -/
def VirtMachineState.translateStage2Update (v : VirtMachineState) (gpa : UInt64)
    (access : AccessType) (priv : AccessPrivilege) : TranslationResult × Memory :=
  let vtcr := v.el2.vtcrEl2
  if (vtcr &&& vtcrEl2D128Bit) != 0 then
    match decodeTcrGranule vtcr with
    | some g =>
        let iaBits := 64 - (vtcr &&& 0x3F).toNat
        let skl := ttbrPrimarySkl v.el2.vttbrEl2
        let startLevel := d128StartLevel g iaBits skl
        let paBits := paBitsFromPs ((vtcr >>> 16) &&& 7).toNat
        let w : D128WalkConfig :=
          { startLevel := startLevel, disch := false
            iaBits := iaBits, paBits := paBits }
        translateStage2AccessD128WithHwUpdate g v.el2.vttbrEl2 v.host.cpu.mem
          vtcr gpa access priv v.s2PermConfig w
    | none => (.fault (.translationAt 0), v.host.cpu.mem)
  else
    match decodeTcrGranule vtcr with
    | some g =>
        translateStage2AccessWithHwUpdate g v.el2.vttbrEl2 v.host.cpu.mem
          vtcr gpa access priv v.s2PermConfig
    | none => (.fault (.translationAt 0), v.host.cpu.mem)

/-- Translate a guest physical address through the active stage-2 table
    format, selecting VMSAv9-128 when VTCR_EL2.D128 is set. -/
def VirtMachineState.translateStage2For (v : VirtMachineState) (gpa : UInt64)
    (access : AccessType) (priv : AccessPrivilege) : TranslationResult :=
  (v.translateStage2Update gpa access priv).1

inductive VirtFetchOutcome where
  | ok (v : VirtMachineState) (word : UInt32)
  | fault (v : VirtMachineState)

/-- Fetch the guest instruction at PC. When `guestFetchTranslate` is enabled
    the fetch walks stage-1 (execute permission) and then the active stage-2
    table (execute permission), writing back stage-2 AF/dirty descriptor
    updates. Stage-1 faults (or non-active stage-2 faults) route as Instruction
    Aborts to the normal synchronous target EL; active stage-2 faults trap to
    EL2 with an Instruction Abort ESR and ELR_EL2/FAR_EL2 set to the guest PC.
    A successful fetch stores the translated instruction word in
    `cpu.fetchedInstr` for this step. -/
def VirtMachineState.fetchGuestInstruction (v : VirtMachineState) :
    VirtFetchOutcome :=
  let pc := v.host.cpu.pc
  let priv : AccessPrivilege :=
    if v.host.sys.pstate.el == .el0 then .user else .kernel
  let (s1, s1mem) :=
    if !mmuEnabled v.host.sys.sctlrEl1 then (.ok pc 0, v.host.cpu.mem)
    else translateStage1ForUpdate v.host pc .execute priv
  let vS1 := { v with host := { v.host with
    cpu := { v.host.cpu with mem := s1mem } } }
  match s1 with
  | .fault f =>
      let host' := instructionAbortFaultState vS1.host f pc
      .fault { vS1 with host := host' }
  | .ok gpa _ =>
      if !vS1.stage2Active then
        let w := vS1.host.cpu.mem.read32 gpa
        .ok { vS1 with host := { vS1.host with
          cpu := { vS1.host.cpu with fetchedInstr := some w } } } w
      else
        let (s2res, mem2) := vS1.translateStage2Update gpa .execute priv
        let vMem := { vS1 with host := { vS1.host with
          cpu := { vS1.host.cpu with mem := mem2 } } }
        match s2res with
        | .fault f =>
            let esr := instructionAbortEsr f
            let (host', el2') :=
              trapToEl2With vMem.host vMem.el2 .synchronous .lowerA64 esr pc
            .fault { vMem with host := host', el2 := el2' }
        | .ok pa _ =>
            let w := vMem.host.cpu.mem.read32 pa
            .ok { vMem with host := { vMem.host with
              cpu := { vMem.host.cpu with fetchedInstr := some w } } } w

def VirtMachineState.clearFetchedInstr (v : VirtMachineState) : VirtMachineState :=
  { v with host := { v.host with
      cpu := { v.host.cpu with fetchedInstr := none } } }

inductive VirtTransOutcome where
  | ok (pa : UInt64) (v : VirtMachineState)
  | fault1 (v : VirtMachineState) (f : TranslationFault)
  | fault2 (v : VirtMachineState) (f : TranslationFault)

/-- Translate a guest VA through stage-1 and stage-2 page tables with a guest TLB
    and an explicit access privilege. `wnr` adds WnR=1 to Data Abort ESRs for
    stores (MOPS write accesses). -/
def VirtMachineState.guestTranslatePriv (v : VirtMachineState) (va : UInt64)
    (access : AccessType) (priv : AccessPrivilege) (wnr : Bool := false) :
    VirtTransOutcome :=
  let s2cfg := v.s2PermConfig
  let tlbBypass := v.stage2HwUpdateActive || stage1HwUpdateActive v.host
  match (if tlbBypass then none else v.vstlb.lookup va) with
  | some e =>
      if checkStage2Permission e.attrs access priv s2cfg then
        .ok (e.paPage ||| (va &&& 0xFFF)) v
      else
        let esr := dataAbortEsrForAccess .permission wnr
        let (host', el2') :=
          trapToEl2With v.host v.el2 .synchronous .lowerA64 esr va
        .fault2 { v with host := host', el2 := el2' } .permission
  | none =>
      let (s1, s1mem) :=
        if !mmuEnabled v.host.sys.sctlrEl1 then (.ok va 0, v.host.cpu.mem)
        else translateStage1ForUpdate v.host va access priv
      let vS1 := { v with host := { v.host with
        cpu := { v.host.cpu with mem := s1mem } } }
      match s1 with
      | .fault f =>
          let host' := translationFaultStateForAccess vS1.host f va wnr
          .fault1 { vS1 with host := host' } f
      | .ok gpa _ =>
          let (s2res, mem2) := vS1.translateStage2Update gpa access priv
          let vMem := { vS1 with host := { vS1.host with
            cpu := { vS1.host.cpu with mem := mem2 } } }
          match s2res with
          | .ok pa attrs2 =>
              let pie := vMem.s2PermConfig.s2pie || vMem.s2PermConfig.d128
              let hd := (vMem.el2.vtcrEl2 &&& vtcrEl2HaBit) != 0 &&
                (vMem.el2.vtcrEl2 &&& vtcrEl2HdBit) != 0
              let dbm := hd && ((attrs2 &&& ((1 : UInt64) <<< 51)) != 0)
              let tlb' := vMem.vstlb.insertStage2 va pa attrs2 pie dbm
              .ok pa { vMem with vstlb := tlb' }
          | .fault f =>
              let esr := dataAbortEsrForAccess f wnr
              let (host', el2') :=
                trapToEl2With vMem.host vMem.el2 .synchronous .lowerA64 esr va
              .fault2 { vMem with host := host', el2 := el2' } f

/-- Translate a guest VA through stage-1 and stage-2 page tables with a guest TLB. -/
def VirtMachineState.guestTranslate (v : VirtMachineState) (va : UInt64)
    (access : AccessType) : VirtTransOutcome :=
  v.guestTranslatePriv va access (dataAccessPrivilege v.host) false

def VirtMachineState.virtMemNextOk (v : VirtMachineState) (cpu : State) : VirtOutcome :=
  let host := tickAndService { v.host with cpu := cpu } 1
  .running { v with host := host }

def VirtMachineState.virtFaultFinish (v : VirtMachineState) : VirtOutcome :=
  .running v

/-- Translate a FEAT_GCS guest access through stage-1 and stage-2 with GCS
    alignment enforcement, the model GCS stage-1 permission, and the modeled
    FEAT_THE AssuredOnly/VTCR_EL2.GCSH stage-2 permission checks. -/
def VirtMachineState.guestTranslateGcs (v : VirtMachineState) (va : UInt64)
    (isWrite : Bool) (priv : AccessPrivilege) : VirtTransOutcome :=
  if (va &&& 7) != 0 then
    let host' := translationFaultStateForAccess v.host .alignment va isWrite
    .fault1 { v with host := host' } .alignment
  else
    let mem := v.host.cpu.mem
    let s2cfg := v.s2PermConfig
    let s2Access : AccessType := if isWrite then .write else .read
    let needsAssuredCheck :=
      (v.el2.vtcrEl2 &&& (vtcrEl2AssuredOnlyBit ||| vtcrEl2GcshBit)) != 0
    let fresh : VirtTransOutcome :=
      let (s1, s1mem) :=
        if !mmuEnabled v.host.sys.sctlrEl1 then (.ok va 0, v.host.cpu.mem)
        else translateStage1ForUpdate v.host va
          (if isWrite then .gcsWrite else .gcsRead) priv
      let vS1 := { v with host := { v.host with
        cpu := { v.host.cpu with mem := s1mem } } }
      match s1 with
      | .fault f =>
          let host' := translationFaultStateForAccess vS1.host f va isWrite
          .fault1 { vS1 with host := host' } f
      | .ok gpa attrs1 =>
          let (s2res, mem2) := vS1.translateStage2Update gpa s2Access priv
          let vMem := { vS1 with host := { vS1.host with
            cpu := { vS1.host.cpu with mem := mem2 } } }
          match s2res with
          | .fault f =>
              let (host', el2') :=
                trapToEl2With vMem.host vMem.el2 .synchronous .lowerA64
                  (dataAbortEsrForAccess f isWrite) va
              .fault2 { vMem with host := host', el2 := el2' } f
          | .ok pa attrs2 =>
              if stage2GcsAssuredCheck v.el2.vtcrEl2 attrs1 attrs2
                  (priv == .kernel) then
                let pie := vMem.s2PermConfig.s2pie || vMem.s2PermConfig.d128
                let hd := (vMem.el2.vtcrEl2 &&& vtcrEl2HaBit) != 0 &&
                  (vMem.el2.vtcrEl2 &&& vtcrEl2HdBit) != 0
                let dbm := hd && ((attrs2 &&& ((1 : UInt64) <<< 51)) != 0)
                let tlb' := vMem.vstlb.insertStage2 va pa attrs2 pie dbm
                .ok pa { vMem with vstlb := tlb' }
              else
                let (host', el2') :=
                  trapToEl2With vMem.host vMem.el2 .synchronous .lowerA64
                    (dataAbortEsrForAccess .permission isWrite) va
                .fault2 { vMem with host := host', el2 := el2' } .permission
    let tlbBypass := v.stage2HwUpdateActive || stage1HwUpdateActive v.host
    if needsAssuredCheck then fresh
    else
      match (if tlbBypass then none else v.vstlb.lookup va) with
      | some e =>
          if checkStage2Permission e.attrs s2Access priv s2cfg then
            .ok (e.paPage ||| (va &&& 0xFFF)) v
          else
            let (host', el2') :=
              trapToEl2With v.host v.el2 .synchronous .lowerA64
                (dataAbortEsrForAccess .permission isWrite) va
            .fault2 { v with host := host', el2 := el2' } .permission
      | none => fresh

inductive VirtGcsPlanOutcome where
  | ok (pas : List UInt64) (v : VirtMachineState)
  | fault (v : VirtMachineState)

/-- Pre-translate a list of guest GCS accesses, returning physical addresses
    and updated TLB state, or the first fault state. -/
def VirtMachineState.planGcsAccesses (v : VirtMachineState) (vas : List UInt64)
    (isWrite : Bool) (priv : AccessPrivilege) : VirtGcsPlanOutcome :=
  let rec go (vAcc : VirtMachineState) (pas : List UInt64) :
      List UInt64 → VirtGcsPlanOutcome
    | [] => .ok pas.reverse vAcc
    | va :: rest =>
        match vAcc.guestTranslateGcs va isWrite priv with
        | .ok pa v' => go v' (pa :: pas) rest
        | .fault1 v' _ => .fault v'
        | .fault2 v' _ => .fault v'
  go v [] vas

private def applyGcsPlannedWrites (mem : Memory) (pas vals : List UInt64) : Memory :=
  (pas.zip vals).foldl (fun m (pa, val) => m.write64 pa val) mem

private def gcsStage2Finish (v : VirtMachineState) (m : MachineState) : VirtOutcome :=
  let v0 := { v with host := m }
  v0.virtMemNextOk m.cpu

/-- Execute a memory-accessing FEAT_GCS instruction in a stage-2-active guest. -/
private def vstepGcsStage2 (v : VirtMachineState) (op : GcsOp) : VirtOutcome :=
  let pc := v.host.cpu.pc
  let base : MachineState := { v.host with cpu := { v.host.cpu with pc := pc + 4 } }
  let accessHost : MachineState := { v.host with cpu := { v.host.cpu with pc := pc } }
  let vBase : VirtMachineState := { v with host := accessHost }
  let finishOk (v' : VirtMachineState) (m : MachineState) : VirtOutcome :=
    gcsStage2Finish v' { m with cpu := { m.cpu with pc := pc + 4 } }
  match op with
  | .barrier => gcsStage2Finish v base
  | .chkfeat =>
      let featEn : UInt64 := if gcsCurrentEnabled base then 1 else 0
      let val := base.cpu.getReg (x 16) &&& ~~~featEn
      gcsStage2Finish v { base with cpu := base.cpu.setReg (x 16) val }
  | .str isUnpriv rt rn =>
      let checkEnabled := !isUnpriv || aarch64IsUnprivAccessPriv base ||
        v.host.sys.currentEl == .el0
      match (if checkEnabled then gcsStrTrapTarget? base else none) with
      | some target =>
          gcsStage2Finish v (takeGcsStrTrap base target rn rt)
      | none =>
          let addr := base.cpu.getReg rn true
          let val := base.cpu.getReg rt
          let priv := if isUnpriv then unprivAccessPrivilege base
            else dataAccessPrivilege base
          match vBase.planGcsAccesses [addr] true priv with
          | .fault v' => .running v'
          | .ok pas v' =>
              match pas with
              | [pa] =>
                  let mem' := v'.host.cpu.mem.write64 pa val
                  let m := { v'.host with cpu := { v'.host.cpu with mem := mem' } }
                  finishOk v' m
              | _ => .running v'
  | .pushm rt =>
      if v.host.sys.currentEl == .el1 && fgtActive base &&
          !hfgitrBit base hfgitrNgcspushmBit then
        gcsStage2Finish v (takeExceptionToEl2 base .synchronous .lowerA64
          (esrForGcsPushmTrap rt))
      else if !gcsCurrentEnabled base then gcsStage2Finish v base
      else if (currentGcscr base &&& gcscrPushmenBit) == 0 then
        let target : ExceptionLevel :=
          if v.host.sys.currentEl == .el0 then
            (if effectiveTge base then .el2 else .el1)
          else v.host.sys.currentEl
        gcsStage2Finish v (takeExplicitSynchronous base target (esrForGcsPushmTrap rt))
      else
        let ptr := getCurrentGcsPointer base
        let addr := ptr - 8
        match vBase.planGcsAccesses [addr] true (dataAccessPrivilege base) with
        | .fault v' => .running v'
        | .ok [pa] v' =>
            let mem' := v'.host.cpu.mem.write64 pa (base.cpu.getReg rt)
            let m := setCurrentGcsPointer
              { v'.host with cpu := { v'.host.cpu with mem := mem' } } addr
            finishOk v' m
        | .ok _ v' => .running v'
  | .pushx =>
      if v.host.sys.currentEl == .el1 && fgtActive base &&
          !hfgitrBit base hfgitrNgcseppBit then
        gcsStage2Finish v (takeExceptionToEl2 base .synchronous .lowerA64
          esrForGcsPushxTrap)
      else if !gcsCurrentEnabled base then gcsStage2Finish v base
      else
        let ptr := getCurrentGcsPointer base
        let elr := currentElElr base
        let spsr := gcsSpsrForCurrentEl base
        let lr := base.cpu.getReg (x 30)
        let addrs := [ptr - 32, ptr - 24, ptr - 16, ptr - 8]
        let vals := [9, elr, spsr, lr]
        match vBase.planGcsAccesses addrs true (dataAccessPrivilege base) with
        | .fault v' => .running v'
        | .ok pas v' =>
            let mem' := applyGcsPlannedWrites v'.host.cpu.mem pas vals
            let m := { v'.host with cpu := { v'.host.cpu with mem := mem' }, sys := { v'.host.sys with pstate := { v'.host.sys.pstate with exlock := false } } }
            finishOk v' (setCurrentGcsPointer m (ptr - 32))
  | .popm rt =>
      if !gcsCurrentEnabled base then gcsStage2Finish v base
      else
        let ptr := getCurrentGcsPointer base
        match vBase.planGcsAccesses [ptr] false (dataAccessPrivilege base) with
        | .fault v' => .running v'
        | .ok [pa] v' =>
            let entry := v'.host.cpu.mem.read64 pa
            if (entry &&& 3) != 0 then
              gcsStage2Finish v' (takeGcsDataCheck base gcsItPopm rt)
            else
              let m := { v'.host with cpu := { v'.host.cpu with mem := v'.host.cpu.mem } }
              let m1 := setCurrentGcsPointer m (ptr + 8)
              finishOk v' { m1 with cpu := m1.cpu.setReg rt entry }
        | .ok _ v' => .running v'
  | .popx =>
      if !gcsCurrentEnabled base then gcsStage2Finish v base
      else
        let ptr := getCurrentGcsPointer base
        let addrs := [ptr, ptr + 8, ptr + 16, ptr + 24]
        match vBase.planGcsAccesses addrs false (dataAccessPrivilege base) with
        | .fault v' => .running v'
        | .ok [p0, _, _, _] v' =>
            let token := v'.host.cpu.mem.read64 p0
            if token != 9 then
              gcsStage2Finish v' (takeGcsDataCheck base gcsItPopx (x 31))
            else
              finishOk v' (setCurrentGcsPointer v'.host (ptr + 32))
        | .ok _ v' => .running v'
  | .popcx =>
      if v.host.sys.currentEl == .el1 && fgtActive base &&
          !hfgitrBit base hfgitrNgcseppBit then
        gcsStage2Finish v (takeExceptionToEl2 base .synchronous .lowerA64
          esrForGcsPopcxTrap)
      else if !gcsCurrentEnabled base then gcsStage2Finish v base
      else
        let ptr := getCurrentGcsPointer base
        let elr := currentElElr base
        let spsr := gcsSpsrForCurrentEl base
        let lr := base.cpu.getReg (x 30)
        let addrs := [ptr, ptr + 8, ptr + 16, ptr + 24]
        match vBase.planGcsAccesses addrs false (dataAccessPrivilege base) with
        | .fault v' => .running v'
        | .ok [p0, p1, p2, p3] v' =>
            let mem := v'.host.cpu.mem
            if mem.read64 p0 != 9 || mem.read64 p1 != elr ||
                mem.read64 p2 != spsr || mem.read64 p3 != lr then
              gcsStage2Finish v' (takeGcsDataCheck base gcsItPopcx (x 31))
            else
              let m1 := setCurrentGcsPointer v'.host (ptr + 32)
              let m2 := { m1 with sys := { m1.sys with
                  pstate := { m1.sys.pstate with exlock := gcsExlockEnabled base } } }
              finishOk v' m2
        | .ok _ v' => .running v'
  | .ss1 rt =>
      if !gcsCurrentEnabled base then gcsStage2Finish v base
      else
        let incoming := base.cpu.getReg rt
        let outgoing := getCurrentGcsPointer base
        let cmp := (incoming &&& 0xFFFFFFFFFFFFF000) ||| 1
        let operand := (outgoing &&& gcsprPtrMask) ||| 5
        match vBase.planGcsAccesses [incoming] true (dataAccessPrivilege base) with
        | .fault v' => .running v'
        | .ok [pa] v' =>
            if v'.host.cpu.mem.read64 pa == cmp then
              let mem' := v'.host.cpu.mem.write64 pa operand
              let m := setCurrentGcsPointer
                { v'.host with cpu := { v'.host.cpu with mem := mem' } }
                (incoming &&& gcsprPtrMask)
              finishOk v' m
            else
              gcsStage2Finish v' (takeGcsDataCheck base gcsItSs1 rt)
        | .ok _ v' => .running v'
  | .ss2 rt =>
      if !gcsCurrentEnabled base then gcsStage2Finish v base
      else
        let incomingPtr := getCurrentGcsPointer base
        match vBase.planGcsAccesses [incomingPtr] false (dataAccessPrivilege base) with
        | .fault v' => .running v'
        | .ok [pa] v' =>
            let outgoingValue := v'.host.cpu.mem.read64 pa
            if (outgoingValue &&& 7) != 5 then
              gcsStage2Finish v' (takeGcsDataCheck base gcsItSs2 rt)
            else
              let outPtr := (outgoingValue &&& gcsprPtrMask) - 8
              let cap := (outPtr &&& 0xFFFFFFFFFFFFF000) ||| 1
              match v'.planGcsAccesses [outPtr] true (dataAccessPrivilege base) with
              | .fault v'' => .running v''
              | .ok [pa2] v'' =>
                  let cpu1 := v''.host.cpu.setReg rt outPtr
                  let cpu2 := { cpu1 with mem := v''.host.cpu.mem.write64 pa2 cap }
                  let m := setCurrentGcsPointer { v''.host with cpu := cpu2 } (incomingPtr + 8)
                  finishOk v'' m
              | .ok _ v'' => .running v''
        | .ok _ v' => .running v'

/-- Execute an implicit GCS linkage action (BL/BLR/link push or RET check/pop)
    in a stage-2-active guest. The branch instruction itself is executed with
    GCS side effects disabled, then the GCS memory access goes through the
    guest stage-1+stage-2 translation path. -/
private def vstepImplicitGcsStage2 (v : VirtMachineState)
    (action : GcsBranchAction) : VirtOutcome :=
  let mBefore := v.host
  let mNoGcs : MachineState :=
    { mBefore with sys := { mBefore.sys with
        fgt2 := { mBefore.sys.fgt2 with gcs := {} } } }
  match stepSystemMmu mNoGcs with
  | .halted c => .halted c
  | .fault r => .fault r
  | .svc m' imm => .svc { v with host := m' } imm
  | .running mAfterRaw =>
      let mAfter : MachineState :=
        { mAfterRaw with sys := { mAfterRaw.sys with
            fgt2 := { mAfterRaw.sys.fgt2 with
              gcs := mBefore.sys.fgt2.gcs } } }
      match action with
      | .pushReturn =>
          if !gcsCurrentEnabled mBefore then
            .running { v with host := mAfter }
          else
            let ptr := getCurrentGcsPointer mBefore
            let addr := ptr - 8
            match v.planGcsAccesses [addr] true (dataAccessPrivilege mBefore) with
            | .fault v' => .running v'
            | .ok [pa] v' =>
                let mem' := v'.host.cpu.mem.write64 pa (mBefore.cpu.pc + 4)
                let m := { mAfter with tlb := v'.host.tlb, cpu := { mAfter.cpu with mem := mem' } }
                .running { v' with host := setCurrentGcsPointer m addr }
            | .ok _ v' => .running v'
      | .retCheck it rn =>
          if !gcsCurrentEnabled mBefore then
            .running { v with host := mAfter }
          else
            let ptr := getCurrentGcsPointer mBefore
            match v.planGcsAccesses [ptr] false (dataAccessPrivilege mBefore) with
            | .fault v' => .running v'
            | .ok [pa] v' =>
                let recorded := v'.host.cpu.mem.read64 pa
                if gcsReturnValueCheckEnabled mBefore && recorded != mAfter.cpu.pc then
                  .running { v' with host := takeGcsDataCheck mBefore it rn }
                else
                  let m := { mAfter with tlb := v'.host.tlb, cpu := { mAfter.cpu with pc := recorded } }
                  .running { v' with host := setCurrentGcsPointer m (ptr + 8) }
            | .ok _ v' => .running v'

private inductive VMopsOutcome where
  | ok (v : VirtMachineState)
  | fault (v : VirtMachineState)

private def vMopsCpyFault (v : VirtMachineState) (plan : MopsPlan)
    (rdv rsv rnv : UInt64) (copied : Nat) : VirtMachineState :=
  let cpu' := mopsCommitCpyFault v.host.cpu plan rdv rsv rnv copied
  { v with host := { v.host with cpu := cpu' } }

private def vMopsSetFault (v : VirtMachineState) (plan : MopsPlan)
    (rdv rnv : UInt64) (copied : Nat) : VirtMachineState :=
  let cpu' := mopsCommitSetFault v.host.cpu plan rdv rnv copied
  { v with host := { v.host with cpu := cpu' } }

private def vMopsReadByte (v : VirtMachineState) (va : UInt64)
    (priv : AccessPrivilege) : VirtTransOutcome :=
  match v.guestTranslatePriv va .read priv false with
  | .ok pa v' => .ok (v'.host.cpu.mem.read8 pa).toUInt64 v'
  | .fault1 v' f => .fault1 v' f
  | .fault2 v' f => .fault2 v' f

private def vMopsWriteByte (v : VirtMachineState) (va : UInt64)
    (value : UInt8) (priv : AccessPrivilege) : VirtTransOutcome :=
  match v.guestTranslatePriv va .write priv true with
  | .ok pa v' =>
      let mem' := v'.host.cpu.mem.write8 pa value
      .ok 0 { v' with host := { v'.host with
        cpu := { v'.host.cpu with mem := mem' } } }
  | .fault1 v' f => .fault1 v' f
  | .fault2 v' f => .fault2 v' f

private def vMopsExecCopy (plan : MopsPlan) (rpriv wpriv : AccessPrivilege)
    (rdv rsv rnv : UInt64) (v0 : VirtMachineState) : VMopsOutcome :=
  let total := plan.stageBytes
  let rec go : Nat → Nat → VirtMachineState → VMopsOutcome
    | 0, copied, v =>
        let cache' := plan.updateCache v.host.cpu.mopsCache
        let cpu' := mopsCommitCpySuccess
          { v.host.cpu with mopsCache := cache' } plan rdv rsv rnv
        .ok { v with host := { v.host with cpu := cpu' } }
    | fuel + 1, copied, v =>
        let offNat := if plan.forward then copied else total - 1 - copied
        let vaDst := plan.memDst + UInt64.ofNat offNat
        let vaSrc := plan.memSrc + UInt64.ofNat offNat
        match vMopsReadByte v vaSrc rpriv with
        | .ok value v1 =>
            let byte := UInt8.ofNat (value &&& 0xFF).toNat
            match vMopsWriteByte v1 vaDst byte wpriv with
            | .ok _ v2 => go fuel (copied + 1) v2
            | .fault1 v2 _ => .fault (vMopsCpyFault v2 plan rdv rsv rnv copied)
            | .fault2 v2 _ => .fault (vMopsCpyFault v2 plan rdv rsv rnv copied)
        | .fault1 v1 _ => .fault (vMopsCpyFault v1 plan rdv rsv rnv copied)
        | .fault2 v1 _ => .fault (vMopsCpyFault v1 plan rdv rsv rnv copied)
  go total 0 v0

private def vMopsExecSet (plan : MopsPlan) (priv : AccessPrivilege)
    (rdv rnv : UInt64) (v0 : VirtMachineState) : VMopsOutcome :=
  let dataByte := UInt8.ofNat ((v0.host.cpu.getReg plan.rs &&& 0xFF).toNat)
  let total := plan.stageBytes
  let rec go : Nat → Nat → VirtMachineState → VMopsOutcome
    | 0, copied, v =>
        let cache' := plan.updateCache v.host.cpu.mopsCache
        let cpu' := mopsCommitSetSuccess
          { v.host.cpu with mopsCache := cache' } plan rdv rnv
        .ok { v with host := { v.host with cpu := cpu' } }
    | fuel + 1, copied, v =>
        let va := plan.memDst + UInt64.ofNat copied
        match vMopsWriteByte v va dataByte priv with
        | .ok _ v1 =>
            let v2 :=
              if plan.kind == .setg then
                { v1 with host := { v1.host with
                  cpu := v1.host.cpu.setMteTag va (mteTagOfAddress va) } }
              else v1
            go fuel (copied + 1) v2
        | .fault1 v1 _ => .fault (vMopsSetFault v1 plan rdv rnv copied)
        | .fault2 v1 _ => .fault (vMopsSetFault v1 plan rdv rnv copied)
  go total 0 v0

/-- Execute a FEAT_MOPS stage in a stage-2-active guest: run the same
    pre-execution enable/debug/BTI/MTE/parameter checks as the non-guest path,
    then translate each byte through guest stage-1 + stage-2 with option
    privilege bits. Stage-1 faults trap to EL1, stage-2 faults to EL2, and
    UpdateCpyRegisters/UpdateSetRegisters partial progress is committed on
    the faulting exception state. -/
private def vstepMopsStage2 (v : VirtMachineState) (kind : MopsKind)
    (stage : MopsStage) (options : UInt32) (rd rs rn : Reg) : VirtOutcome :=
  match trappedInstructionState? v.host with
  | some trapped => .running { v with host := tickAndService trapped 1 }
  | none =>
  match debugExceptionBeforeExecution? v.host with
  | some mDebug => .running { v with host := tickAndService mDebug 1 }
  | none =>
  match btiPreExecution v.host with
  | .trapped mBti => .running { v with host := tickAndService mBti 1 }
  | .normal mBti =>
  match mtePreExecution mBti with
  | .trapped mTag => .running { v with host := tickAndService mTag 1 }
  | .normal mPre =>
  let vPre := { v with host := mPre }
  match mopsPreExecution mPre with
  | .trapped mMops => .running { vPre with host := tickAndService mMops 1 }
  | .normal mNext =>
  let vNext := { vPre with host := mNext }
  let pc0 := vNext.host.cpu.pc
  let rdv := vNext.host.cpu.getReg rd
  let rsv := vNext.host.cpu.getReg rs
  let rnv := vNext.host.cpu.getReg rn
  match mopsBuildPlan kind stage options rd rs rn rdv rsv rnv
      vNext.host.cpu.flags vNext.host.cpu.mopsOptionA with
  | .ok plan =>
      if plan.stageBytes == 0 then
        let cpu0 := { vNext.host.cpu with pc := pc0 + 4 }
        let cpu1 :=
          match kind with
          | .cpy | .cpyf => mopsCommitCpySuccess cpu0 plan rdv rsv rnv
          | .set | .setg => mopsCommitSetSuccess cpu0 plan rdv rnv
        vNext.virtMemNextOk cpu1
      else
        let res : VMopsOutcome :=
          match kind with
          | .cpy | .cpyf =>
              let rpriv :=
                if (options &&& mopsCpyReadUnprivBit) != 0 then unprivAccessPrivilege vNext.host
                else dataAccessPrivilege vNext.host
              let wpriv :=
                if (options &&& mopsCpyWriteUnprivBit) != 0 then unprivAccessPrivilege vNext.host
                else dataAccessPrivilege vNext.host
              vMopsExecCopy plan rpriv wpriv rdv rsv rnv vNext
          | .set | .setg =>
              let priv :=
                if (options &&& mopsCpyWriteUnprivBit) != 0 then unprivAccessPrivilege vNext.host
                else dataAccessPrivilege vNext.host
              vMopsExecSet plan priv rdv rnv vNext
        match res with
        | .ok vDone =>
            let cpu := { vDone.host.cpu with pc := pc0 + 4 }
            vDone.virtMemNextOk cpu
        | .fault vFault => .running vFault
  | _ => .fault "unreachable MOPS plan failure"

private def isTlbiwWord (w : UInt32) : Bool :=
  match decode? w with
  | some (.vFp (.misc (.tlbiOp op2 _ _))) => op2 >= 0x500 && op2 <= 0x502
  | some (.vFp (.misc (.smeZtOp (.tlbipOp op2 _ _ _)))) =>
      op2 >= 0x500 && op2 <= 0x502
  | _ => false

/-- Execute LDR/STR 64/32 or FEAT_GCS accesses through stage-1 + stage-2
    translation; stage-2 faults trap to EL2. -/
def vstepStage2 (v : VirtMachineState) : VirtOutcome :=
  let pc := v.host.cpu.pc
  let w := v.host.instructionWord
  let fallback : VirtOutcome :=
    match stepSystemMmu v.host with
    | .running m' =>
        let v' := { v with host := m' }
        if isTlbiwWord w && m'.cpu.pc == pc + 4 then
          .running { v' with vstlb := v'.vstlb.clearStage2Dirty }
        else .running v'
    | .halted c => .halted c
    | .fault r => .fault r
    | .svc m' imm => .svc { v with host := m' } imm
  match decode? w with
  | some (.ldr64 rt rn imm12) =>
      let va := v.host.cpu.getReg rn true + lsl64 ((imm12 &&& 0xFFF).toUInt64) 3
      match v.guestTranslate va .read with
      | .ok pa v' =>
          let val := v'.host.cpu.mem.read64 pa
          let cpu := ({ v'.host.cpu with pc := pc + 4 }).setReg rt val
          v'.virtMemNextOk cpu
      | .fault1 v' _ => v'.virtFaultFinish
      | .fault2 v' _ => v'.virtFaultFinish
  | some (.str64 rt rn imm12) =>
      let va := v.host.cpu.getReg rn true + lsl64 ((imm12 &&& 0xFFF).toUInt64) 3
      match v.guestTranslate va .write with
      | .ok pa v' =>
          let mem' := v'.host.cpu.mem.write64 pa (v'.host.cpu.getReg rt)
          let cpu := { v'.host.cpu with pc := pc + 4, mem := mem' }
          v'.virtMemNextOk cpu
      | .fault1 v' _ => v'.virtFaultFinish
      | .fault2 v' _ => v'.virtFaultFinish
  | some (.ldr32 rt rn imm12) =>
      let va := v.host.cpu.getReg rn true + lsl64 ((imm12 &&& 0xFFF).toUInt64) 2
      match v.guestTranslate va .read with
      | .ok pa v' =>
          let val := (v'.host.cpu.mem.read32 pa).toUInt64
          let cpu := ({ v'.host.cpu with pc := pc + 4 }).setReg rt val
          v'.virtMemNextOk cpu
      | .fault1 v' _ => v'.virtFaultFinish
      | .fault2 v' _ => v'.virtFaultFinish
  | some (.str32 rt rn imm12) =>
      let va := v.host.cpu.getReg rn true + lsl64 ((imm12 &&& 0xFFF).toUInt64) 2
      match v.guestTranslate va .write with
      | .ok pa v' =>
          let mem' := v'.host.cpu.mem.write32 pa (v'.host.cpu.getReg rt).toUInt32
          let cpu := { v'.host.cpu with pc := pc + 4, mem := mem' }
          v'.virtMemNextOk cpu
      | .fault1 v' _ => v'.virtFaultFinish
      | .fault2 v' _ => v'.virtFaultFinish
  | some (.vFp (.misc (.smeZtOp (.gcs op)))) =>
      match op with
      | .barrier => vstepGcsStage2 v op
      | .chkfeat => vstepGcsStage2 v op
      | _ => vstepGcsStage2 v op
  | some (.vFp (.misc (.smeZtOp (.mops kind stage options rd rs rn)))) =>
      vstepMopsStage2 v kind stage options rd rs rn
  | some i =>
      match gcsBranchActionOf i with
      | some action =>
          if gcsCurrentEnabled v.host then vstepImplicitGcsStage2 v action
          else fallback
      | none => fallback
  | none => fallback

def VirtMachineState.prepareVirt (v : VirtMachineState) : VirtMachineState :=
  { v with host := { v.host with
      cpu := { v.host.cpu with fetchedInstr := none },
      sys := el2ToSysRegs v.el2 v.host.sys,
      vtimer := v.vtimer,
      virtGuestMode := true } }

def VirtMachineState.finishVirt (v : VirtMachineState) (before : VirtMachineState) :
    VirtMachineState :=
  let el2Raw := sysRegsToEl2 v.host.sys v.el2
  let el2' :=
    if v.host.sys.currentEl == .el2 then { el2Raw with inGuest := false } else el2Raw
  let tlb' :=
    if el2'.vttbrEl2 != before.el2.vttbrEl2 || el2'.vtcrEl2 != before.el2.vtcrEl2 then
      ({} : TlbState)
    else v.vstlb
  { v with host := { v.host with virtGuestMode := false },
           el2 := el2', vtimer := v.host.vtimer, vstlb := tlb' }

def VirtMachineState.timerAccessTrap? (v : VirtMachineState) :
    Option (SysRegId × Bool × Reg) :=
  if !v.el2.inGuest then none
  else
    let w := v.host.instructionWord
    let hctl := v.host.sys.cnthctlEl2
    let pctEnBit : UInt64 := 1
    let pcEnBit : UInt64 := 2
    let tvtBit : UInt64 := (1 : UInt64) <<< 13
    let tvctBit : UInt64 := (1 : UInt64) <<< 14
    match decode? w with
    | some (.mrs rt id _) =>
        match id with
        | .cntpctEl0 =>
            if (hctl &&& pctEnBit) == 0 then some (id, false, rt) else none
        | .cntpCvalEl0 | .cntpTvalEl0 =>
            if (hctl &&& pcEnBit) == 0 then some (id, false, rt) else none
        | .cntpCtlEl0 => if (hctl &&& pcEnBit) == 0 then some (id, false, rt) else none
        | .cntvctEl0 => if (hctl &&& tvctBit) != 0 then some (id, false, rt) else none
        | .cntvCvalEl0 | .cntvTvalEl0 =>
            if (hctl &&& tvtBit) != 0 then some (id, false, rt) else none
        | .cntvCtlEl0 => if (hctl &&& tvtBit) != 0 then some (id, false, rt) else none
        | _ => none
    | some (.msr id rt _) =>
        match id with
        | .cntpCvalEl0 | .cntpTvalEl0 =>
            if (hctl &&& pcEnBit) == 0 then some (id, true, rt) else none
        | .cntpCtlEl0 => if (hctl &&& pcEnBit) == 0 then some (id, true, rt) else none
        | .cntvCvalEl0 | .cntvTvalEl0 =>
            if (hctl &&& tvtBit) != 0 then some (id, true, rt) else none
        | .cntvCtlEl0 => if (hctl &&& tvtBit) != 0 then some (id, true, rt) else none
        | _ => none
    | _ => none

def VirtMachineState.guestGicSysReg? (v : VirtMachineState) : Option VirtMachineState :=
  if !v.el2.inGuest then none
  else
    let w := v.host.instructionWord
    match decode? w with
    | some (.mrs rt .iccIar1El1 _) =>
        if v.vgic.pendingNmiListIrq?.isSome || v.vgic.pendingNmi?.isSome ||
            v.vgic.pendingNmiVlpi?.isSome then
          let cpu := ({ v.host.cpu with pc := v.host.cpu.pc + 4 }).setReg rt
            intidNmi.toUInt64
          some { v with host := { v.host with cpu := cpu } }
        else
          let (irq?, gic') := v.vgic.guestAcknowledge
          let val : UInt64 :=
            match irq? with | some irq => UInt64.ofNat irq | none => intidSpurious.toUInt64
          let cpu := ({ v.host.cpu with pc := v.host.cpu.pc + 4 }).setReg rt val
          some { v with host := { v.host with cpu := cpu }, vgic := gic' }
    | some (.mrs rt .iccNmiar1El1 _) =>
        if v.host.sys.currentEl == .el0 ||
            (v.host.sys.sctlrEl1 &&& sctlrNmiBit) == 0 then none
        else
          let (irq?, gic') := v.vgic.guestAcknowledgeNmi
          let val : UInt64 :=
            match irq? with | some irq => UInt64.ofNat irq | none => intidSpurious.toUInt64
          let cpu := ({ v.host.cpu with pc := v.host.cpu.pc + 4 }).setReg rt val
          some { v with host := { v.host with cpu := cpu }, vgic := gic' }
    | some (.mrs rt .isrEl1 _) =>
        let m := { v.host with gic := v.vgic, sys := { v.host.sys with hcrEl2 := v.el2.hcrEl2 } }
        let cpu := ({ v.host.cpu with pc := v.host.cpu.pc + 4 }).setReg rt
          (isrEl1Value m)
        some { v with host := { v.host with cpu := cpu } }
    | some (.msr .iccEoir1El1 rt _) =>
        let irq := (v.host.cpu.getReg rt).toNat
        let cpu := { v.host.cpu with pc := v.host.cpu.pc + 4 }
        let ichHcr := v.host.sys.ichHcrEl2
        some { v with host := { v.host with cpu := cpu },
                      vgic := v.vgic.afterGuestEoi ichHcr irq }
    | some (.mrs rt .iccRprEl1 _) =>
        let val : UInt64 := v.vgic.guestRunningPriority.toUInt64 |||
          (if v.vgic.activeNmi then iccRprNmiBit else 0)
        let cpu := ({ v.host.cpu with pc := v.host.cpu.pc + 4 }).setReg rt val
        some { v with host := { v.host with cpu := cpu } }
    | some (.mrs rt .iccHppir1El1 _) =>
        let val : UInt64 :=
          match v.vgic.guestHppir1? with
          | some irq => UInt64.ofNat irq
          | none => 1023
        let cpu := ({ v.host.cpu with pc := v.host.cpu.pc + 4 }).setReg rt val
        some { v with host := { v.host with cpu := cpu } }
    | some (.msr .iccDirEl1 rt _) =>
        let irq := (v.host.cpu.getReg rt).toNat
        let cpu := { v.host.cpu with pc := v.host.cpu.pc + 4 }
        let gic' := (v.vgic.deactivate irq).eoiListReg irq
        some { v with host := { v.host with cpu := cpu }, vgic := gic' }
    | _ => none

private def vstepInnerExec (v : VirtMachineState) : VirtOutcome :=
  match v.guestGicSysReg? with
  | some v' => .running v'
  | none =>
  match v.timerAccessTrap? with
  | some (id, isWrite, rt) =>
      let esr := esrForSysRegTrap id isWrite rt
      let (host', el2') :=
        trapToEl2With v.host v.el2 .synchronous .lowerA64 esr 0
      .running { v with host := host', el2 := el2' }
  | none =>
      if v.stage2Active then vstepStage2 v
      else
        let w := v.host.instructionWord
        let pc := v.host.cpu.pc
        match stepSystemMmu v.host with
        | .running m' =>
            let v' := { v with host := m' }
            if isTlbiwWord w && m'.cpu.pc == pc + 4 then
              .running { v' with vstlb := v'.vstlb.clearStage2Dirty }
            else .running v'
        | .halted c => .halted c
        | .fault r => .fault r
        | .svc m' imm => .svc { v with host := m' } imm

def vstepInner (v : VirtMachineState) : VirtOutcome :=
  if v.guestFetchTranslate && v.el2.inGuest then
    match v.fetchGuestInstruction with
    | .fault v' => .running v'
    | .ok v' _ => vstepInnerExec v'
  else vstepInnerExec v

def VirtMachineState.deliverMaintenance (v : VirtMachineState) : VirtMachineState :=
  if v.vgic.maintenancePending && v.el2.inGuest then
    let (host', el2') := trapIrqToEl2 v.host v.el2
    { v with host := host', el2 := el2', vgic := v.vgic.clearMaintenance }
  else if v.vgic.maintenancePending then
    { v with vgic := v.vgic.clearMaintenance }
  else v

/-- Step the virtual machine: MMU-aware guest/host instruction then virtual timer/IRQ service. -/
def vstep (v : VirtMachineState) : VirtOutcome :=
  let v0 := v.prepareVirt
  match vstepInner v0 with
  | .running v' =>
      let vClean := v'.clearFetchedInstr
      let vf := (vClean.finishVirt v0).deliverMaintenance
      let vtAdvanced := vf.vtimer != v0.vtimer
      .running (if vtAdvanced then vf.serviceVirtTimer false
                else vf.serviceVirtTimer true)
  | .halted c => .halted c
  | .fault r => .fault r
  | .svc v' imm => .svc (v'.clearFetchedInstr.finishVirt v0) imm

/-- Translate a guest physical address through stage-2 when stage-2 is active. -/
def VirtMachineState.gpaTranslate (v : VirtMachineState) (gpa : UInt64)
    (access : AccessType) : Option UInt64 :=
  if v.el2.vttbrEl2 == 0 then some gpa
  else
    match v.translateStage2For gpa access (dataAccessPrivilege v.host) with
    | .ok pa _ => some pa
    | .fault _ => none

/-- A guest-physical memory view whose reads are translated through stage-2. -/
def VirtMachineState.gpaReadMemory (v : VirtMachineState) : Memory :=
  fun gpa =>
    match v.gpaTranslate gpa .read with
    | some pa => v.host.cpu.mem.read8 pa
    | none => 0

/-- Commit bytes from a guest-physical overlay back through stage-2 writes. -/
def VirtMachineState.commitGpaRangeInto (v : VirtMachineState) (gmem : Memory)
    (gpa : UInt64) (len : Nat) (m0 : Memory) : Memory :=
  let rec go (m : Memory) (i : Nat) : Memory :=
    if i >= len then m
    else
      let a := gpa + UInt64.ofNat i
      let newB := gmem.read8 a
      match v.gpaTranslate a .write with
      | some pa =>
          if m.read8 pa = newB then go m (i + 1)
          else go (m.write8 pa newB) (i + 1)
      | none => go m (i + 1)
  go m0 0

def VirtMachineState.commitGpaRange (v : VirtMachineState) (gmem : Memory)
    (gpa : UInt64) (len : Nat) : Memory :=
  v.commitGpaRangeInto gmem gpa len v.host.cpu.mem

/-- Submit an ITS command through a stage-2 guest-physical memory view. -/
def VirtMachineState.guestItsSubmitMmu (v : VirtMachineState)
    (ranges : List (UInt64 × Nat)) (cmd : ItsCommand) : VirtMachineState :=
  let gmem : Memory := v.gpaReadMemory
  let p : Memory × GicState := v.vgic.itsMemoryEnqueue gmem cmd
  let q : Memory × GicState := p.2.itsProcessQueueMemoryTables p.1
  let mem' := ranges.foldl (fun m r => v.commitGpaRangeInto q.1 r.1 r.2 m) v.host.cpu.mem
  { v with host := { v.host with cpu := { v.host.cpu with mem := mem' } },
           vgic := q.2 }

/-- Guest ITS doorbell through a stage-2 translated guest-physical view. -/
def VirtMachineState.guestItsDoorbellMmu (v : VirtMachineState)
    (ranges : List (UInt64 × Nat)) (deviceId eventId : Nat) : VirtMachineState :=
  let gmem : Memory := v.gpaReadMemory
  let q : Memory × GicState := v.vgic.itsProcessQueueMemoryTables gmem
  let g0 : GicState := q.2
  let mem0 : Memory := q.1
  let vlookup := g0.itsMemoryLookupVirtual mem0 deviceId eventId
  let p : Option Nat × GicState :=
    match vlookup with
    | some (vintid, vpeId, _) =>
        let gCfg : GicState :=
          if g0.gicrVpropbaser != 0 then
            GicState.loadVlpiConfig g0 mem0 vpeId vintid
          else g0
        let gPend : GicState :=
          if g0.gicrVpendbaser != 0 then
            GicState.loadVlpiPending gCfg mem0 vpeId vintid
          else gCfg
        (none, GicState.raiseVlpi gPend vpeId vintid)
    | none =>
        match g0.itsMemoryLookup mem0 deviceId eventId with
        | some intid => (some intid, GicState.raiseLpi g0 intid)
        | none => GicState.itsTranslate g0 deviceId eventId
  let g2 : GicState :=
    match p.1 with
    | some intid =>
        let gCfg : GicState := GicState.loadLpiConfig p.2 mem0 intid
        let gPend : GicState := GicState.loadLpiPending gCfg mem0 intid
        GicState.raiseLpi gPend intid
    | none => p.2
  let v0 : VirtMachineState := { v with vgic := g2 }
  let delivered : VirtMachineState := VirtMachineState.deliverPendingIrq v0
  let memA : Memory := GicState.writeLpiPendingTable delivered.vgic mem0
  let memPend : Memory :=
    if delivered.vgic.gicrVpendbaser != 0 then
      GicState.writeVlpiPendingTable delivered.vgic memA
    else memA
  let mem' := ranges.foldl (fun m r => v.commitGpaRangeInto memPend r.1 r.2 m) v.host.cpu.mem
  let vgic' :=
    if delivered.vgic.gicrVpendbaser != 0 then
      delivered.vgic.finishVptWriteback
    else delivered.vgic
  { delivered with
      host := { delivered.host with cpu := { delivered.host.cpu with mem := mem' } },
      vgic := vgic' }

end Arm64
