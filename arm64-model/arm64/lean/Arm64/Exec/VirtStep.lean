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
      (v.vgic.pendingNmiListIrq?.isSome || v.vgic.pendingNmi?.isSome) ||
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
    some { v with host :=
      takeExceptionToEl1 v.host .serror (svcSource v.host.sys.pstate) }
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

inductive VirtTransOutcome where
  | ok (pa : UInt64) (v : VirtMachineState)
  | fault1 (v : VirtMachineState) (f : TranslationFault)
  | fault2 (v : VirtMachineState) (f : TranslationFault)

/-- Translate a guest VA through stage-1 and stage-2 page tables with a guest TLB. -/
def VirtMachineState.guestTranslate (v : VirtMachineState) (va : UInt64)
    (access : AccessType) : VirtTransOutcome :=
  match v.vstlb.lookup va with
  | some e => .ok (e.paPage ||| (va &&& 0xFFF)) v
  | none =>
      let mem := v.host.cpu.mem
      let priv := dataAccessPrivilege v.host
      let s1 : TranslationResult :=
        if !mmuEnabled v.host.sys.sctlrEl1 then .ok va 0
        else translateStage1For v.host va access priv
      match s1 with
      | .fault f =>
          let host' := translationFaultState v.host f va
          .fault1 { v with host := host' } f
      | .ok gpa _ =>
          match translateAccess .g4k v.el2.vttbrEl2 mem gpa access .kernel with
          | .ok pa attrs2 =>
              let tlb' := v.vstlb.insert va pa attrs2
              .ok pa { v with vstlb := tlb' }
          | .fault f =>
              let (host', el2') :=
                trapToEl2With v.host v.el2 .synchronous .lowerA64 (dataAbortEsr f) va
              .fault2 { v with host := host', el2 := el2' } f

def VirtMachineState.virtMemNextOk (v : VirtMachineState) (cpu : State) : VirtOutcome :=
  let host := tickAndService { v.host with cpu := cpu } 1
  .running { v with host := host }

def VirtMachineState.virtFaultFinish (v : VirtMachineState) : VirtOutcome :=
  .running v

/-- Execute LDR/STR 64/32 through stage-1 + stage-2 translation; stage-2 faults trap to EL2. -/
def vstepStage2 (v : VirtMachineState) : VirtOutcome :=
  let pc := v.host.cpu.pc
  let w := v.host.cpu.mem.read32 pc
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
  | _ =>
      match stepSystemMmu v.host with
      | .running m' => .running { v with host := m' }
      | .halted c => .halted c
      | .fault r => .fault r
      | .svc m' imm => .svc { v with host := m' } imm

def VirtMachineState.prepareVirt (v : VirtMachineState) : VirtMachineState :=
  { v with host := { v.host with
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
    let w := v.host.cpu.mem.read32 v.host.cpu.pc
    let hctl := v.host.sys.cnthctlEl2
    let pctEnBit : UInt64 := 1
    let pcEnBit : UInt64 := 2
    let tvtBit : UInt64 := (1 : UInt64) <<< 13
    let tvctBit : UInt64 := (1 : UInt64) <<< 14
    match decode? w with
    | some (.mrs rt id) =>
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
    | some (.msr id rt) =>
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
    let w := v.host.cpu.mem.read32 v.host.cpu.pc
    match decode? w with
    | some (.mrs rt .iccIar1El1) =>
        if v.vgic.pendingNmiListIrq?.isSome || v.vgic.pendingNmi?.isSome then
          let cpu := ({ v.host.cpu with pc := v.host.cpu.pc + 4 }).setReg rt
            intidNmi.toUInt64
          some { v with host := { v.host with cpu := cpu } }
        else
          let (irq?, gic') := v.vgic.guestAcknowledge
          let val : UInt64 :=
            match irq? with | some irq => UInt64.ofNat irq | none => intidSpurious.toUInt64
          let cpu := ({ v.host.cpu with pc := v.host.cpu.pc + 4 }).setReg rt val
          some { v with host := { v.host with cpu := cpu }, vgic := gic' }
    | some (.mrs rt .iccNmiar1El1) =>
        if v.host.sys.currentEl == .el0 ||
            (v.host.sys.sctlrEl1 &&& sctlrNmiBit) == 0 then none
        else
          let (irq?, gic') := v.vgic.guestAcknowledgeNmi
          let val : UInt64 :=
            match irq? with | some irq => UInt64.ofNat irq | none => intidSpurious.toUInt64
          let cpu := ({ v.host.cpu with pc := v.host.cpu.pc + 4 }).setReg rt val
          some { v with host := { v.host with cpu := cpu }, vgic := gic' }
    | some (.mrs rt .isrEl1) =>
        let m := { v.host with gic := v.vgic, sys := { v.host.sys with hcrEl2 := v.el2.hcrEl2 } }
        let cpu := ({ v.host.cpu with pc := v.host.cpu.pc + 4 }).setReg rt
          (isrEl1Value m)
        some { v with host := { v.host with cpu := cpu } }
    | some (.msr .iccEoir1El1 rt) =>
        let irq := (v.host.cpu.getReg rt).toNat
        let cpu := { v.host.cpu with pc := v.host.cpu.pc + 4 }
        let ichHcr := v.host.sys.ichHcrEl2
        some { v with host := { v.host with cpu := cpu },
                      vgic := v.vgic.afterGuestEoi ichHcr irq }
    | some (.mrs rt .iccRprEl1) =>
        let val : UInt64 := v.vgic.guestRunningPriority.toUInt64
        let cpu := ({ v.host.cpu with pc := v.host.cpu.pc + 4 }).setReg rt val
        some { v with host := { v.host with cpu := cpu } }
    | some (.mrs rt .iccHppir1El1) =>
        let val : UInt64 :=
          match v.vgic.guestHppir1? with
          | some irq => UInt64.ofNat irq
          | none => 1023
        let cpu := ({ v.host.cpu with pc := v.host.cpu.pc + 4 }).setReg rt val
        some { v with host := { v.host with cpu := cpu } }
    | some (.msr .iccDirEl1 rt) =>
        let irq := (v.host.cpu.getReg rt).toNat
        let cpu := { v.host.cpu with pc := v.host.cpu.pc + 4 }
        let gic' := (v.vgic.deactivate irq).eoiListReg irq
        some { v with host := { v.host with cpu := cpu }, vgic := gic' }
    | _ => none

def vstepInner (v : VirtMachineState) : VirtOutcome :=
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
        match stepSystemMmu v.host with
        | .running m' => .running { v with host := m' }
        | .halted c => .halted c
        | .fault r => .fault r
        | .svc m' imm => .svc { v with host := m' } imm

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
      let vf := (v'.finishVirt v0).deliverMaintenance
      let vtAdvanced := vf.vtimer != v0.vtimer
      .running (if vtAdvanced then vf.serviceVirtTimer false
                else vf.serviceVirtTimer true)
  | .halted c => .halted c
  | .fault r => .fault r
  | .svc v' imm => .svc (v'.finishVirt v0) imm

/-- Translate a guest physical address through stage-2 when stage-2 is active. -/
def VirtMachineState.gpaTranslate (v : VirtMachineState) (gpa : UInt64)
    (access : AccessType) : Option UInt64 :=
  if v.el2.vttbrEl2 == 0 then some gpa
  else
    match translateAccess .g4k v.el2.vttbrEl2 v.host.cpu.mem gpa access .kernel with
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
