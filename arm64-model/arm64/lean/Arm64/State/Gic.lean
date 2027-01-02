-- SPDX-License-Identifier: Apache-2.0
import Arm64.State.State

namespace Arm64

/-- Virtual GIC list register entry mirroring ICH_LR<x>. -/
structure VgicListReg where
  vintid : Nat := 0
  pintid : Nat := 0
  state : UInt64 := 0
  priority : UInt8 := 0
  group : Bool := false
  hw : Bool := false
  nmi : Bool := false
  /-- ICH_LR_EL2.EOI bit [41]. -/
  eoi : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- Virtual CPU interface active-priority registers ICH_AP0R0-3_EL2 /
    ICH_AP1R0-3_EL2 (Group 0 and Group 1 banks). -/
structure IchApRegs where
  ap0r0 : UInt64 := 0
  ap0r1 : UInt64 := 0
  ap0r2 : UInt64 := 0
  ap0r3 : UInt64 := 0
  ap1r0 : UInt64 := 0
  ap1r1 : UInt64 := 0
  ap1r2 : UInt64 := 0
  ap1r3 : UInt64 := 0
deriving DecidableEq, Repr, Inhabited

/-- Physical CPU interface active-priority registers ICC_AP0R0-3_EL1 /
    ICC_AP1R0-3_EL1 (Group 0 and Group 1 banks). -/
structure IccApRegs where
  ap0r0 : UInt64 := 0
  ap0r1 : UInt64 := 0
  ap0r2 : UInt64 := 0
  ap0r3 : UInt64 := 0
  ap1r0 : UInt64 := 0
  ap1r1 : UInt64 := 0
  ap1r2 : UInt64 := 0
  ap1r3 : UInt64 := 0
deriving DecidableEq, Repr, Inhabited

def lrStatePendingBit : UInt64 := 1
def lrStateActiveBit : UInt64 := 2

/-- FEAT_GICv3_NMI special INTIDs and register bit positions. -/
def intidNmi : Nat := 1022
def intidSpurious : Nat := 1023
def gicdTyperNmiBit : UInt64 := (1 : UInt64) <<< 9
def gicdInmirOffset : Nat := 0xF80
def gicrInmir0Offset : Nat := 0x10F80
def ichLrNmiBit : UInt64 := (1 : UInt64) <<< 59
def iccRprNmiBit : UInt64 := (1 : UInt64) <<< 63
def isrABit : UInt64 := (1 : UInt64) <<< 8
def isrFsBit : UInt64 := (1 : UInt64) <<< 9
def isrIsBit : UInt64 := (1 : UInt64) <<< 10
def isrIBit : UInt64 := (1 : UInt64) <<< 7
def isrFBit : UInt64 := (1 : UInt64) <<< 6

def ichHcrEnBit : UInt64 := 1
def ichHcrUieBit : UInt64 := 2
def ichHcrLrEnpieBit : UInt64 := 4
def ichHcrNpieBit : UInt64 := 8

/-- ICH_VTR_EL2 fields and composed model value: 16 list registers,
    5 priority bits, 5 preemption bits, and a 24-bit INTID space. -/
def ichVtrListRegs : UInt64 := 15
def ichVtrPriBits : UInt64 := 4
def ichVtrPreBits : UInt64 := 4
def ichVtrIdBits : UInt64 := 1
def ichVtrValue : UInt64 :=
  ichVtrListRegs ||| (ichVtrPriBits <<< 19) ||| (ichVtrPreBits <<< 23) |||
    (ichVtrIdBits <<< 29)

/-- ICH_MISR_EL2 maintenance interrupt status bits. -/
def ichMisrEoiBit : UInt64 := 1
def ichMisrUnderflowBit : UInt64 := 2
def ichMisrLrEnpBit : UInt64 := 4
def ichMisrNpBit : UInt64 := 8

def defaultListRegs : List VgicListReg := List.replicate 16 ({} : VgicListReg)
def defaultGicPriorities : List UInt8 := List.replicate 64 0x80
/-- Number of per-interrupt priority banks (Secure and Non-secure). -/
def gicNumPriorityBanks : Nat := 2
def defaultSpiTargets : List Nat := List.replicate 32 0

private def setNatListAtAux : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: setNatListAtAux xs n v

private def setListAtAux : List UInt8 → Nat → UInt8 → List UInt8
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: setListAtAux xs n v

/-- A single GICv3 Locality-specific Peripheral Interrupt (LPI) entry. -/
structure LpiEntry where
  intid : Nat
  enabled : Bool := false
  pending : Bool := false
  active : Bool := false
  priority : UInt8 := 0x80
  /-- FEAT_GICv3_NMI: LPI configuration byte bit[1] Non-maskable property. -/
  nmi : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- ITS command queue entries using the ARM GICv3 4x64-bit command word layout.
    Legacy convenience constructors are retained alongside the full official
    forms that carry ICID and MAPD Valid. -/
inductive ItsCommand where
  | mapd (deviceId : Nat)
  | mapdAt (deviceId ittAddr eventBits : Nat)
  | mapdInvalid (deviceId ittAddr eventBits : Nat)
  | mapc (icid : Nat) (rdbase : UInt64)
  | mapcInvalid (icid : Nat)
  | mapti (deviceId eventId intid : Nat)
  | maptiIcid (deviceId eventId intid icid : Nat)
  | movi (deviceId eventId newIcid : Nat)
  | inv (deviceId eventId : Nat)
  | discard (deviceId eventId : Nat)
  | clearLpi (intid : Nat)
  | clearLpiAt (deviceId eventId : Nat)
  | vmapp (vpeId vptAddr sizeBits rdbase : Nat) (valid alloc ptz : Bool)
      (vconfAddr defaultDoorbell : Nat)
  | vmapti (deviceId eventId vpeId vintid doorbell : Nat)
  | vmovi (deviceId eventId vpeId : Nat) (dbValid : Bool) (doorbell : Nat)
  | vmovp (vpeId rdbase seqNum itsList : Nat) (db : Bool) (defaultDoorbell : Nat)
  | vinvall (vpeId : Nat)
  | vsgi (vpeId sgi priorityNibble : Nat) (group clear enable : Bool)
  | int (deviceId eventId : Nat)
  | sync (rdbase : Nat)
  | invall (icid : Nat)
  | movall (rdbase1 rdbase2 : Nat)
  | vmapi (deviceId eventId vpeId doorbell : Nat)
deriving DecidableEq, Repr, Inhabited

/-- A single decoded 32-byte ITS command queue entry (DW0..DW3). -/
structure ItsCmdWords where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
deriving DecidableEq, Repr, Inhabited

/-- A Collection Table entry: ICID -> target Redistributor frame base. -/
structure ItsCollection where
  icid : Nat
  rdbase : UInt64
deriving DecidableEq, Repr, Inhabited

/-- A GICv4 vPE Table entry: vPEID -> virtual pending table base and size. -/
structure ItsVpe where
  vpeId : Nat
  vptAddr : UInt64
  sizeBits : Nat
  rdbase : Nat := 0
deriving DecidableEq, Repr, Inhabited

/-- A minimal ITS DeviceID/EventID -> LPI INTID translation entry. -/
structure ItsMapping where
  deviceId : Nat
  eventId : Nat
  intid : Nat
  icid : Nat := 0
  virtual : Bool := false
  vpeId : Nat := 0
  doorbell : Nat := 1023
deriving DecidableEq, Repr, Inhabited

/-- Decoded 12-byte ITE plus its 32-bit doorbell word. -/
structure ItsIteInfo where
  intid : Nat
  icid : Nat
  vpeId : Nat
  virtual : Bool
  doorbell : Nat
deriving DecidableEq, Repr, Inhabited

/-- Pending/active virtual LPI state for a vPE. -/
structure VlpiEntry where
  vpeId : Nat
  intid : Nat
  pending : Bool := false
  active : Bool := false
  enabled : Bool := true
  priority : UInt8 := 0x80
  /-- FEAT_GICv3_NMI: virtual LPI configuration byte bit[1]. -/
  nmi : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- Virtual SGI state for a vPE (GICv4.1 VSGI command). -/
structure VsgiEntry where
  vpeId : Nat
  sgi : Nat
  priority : UInt8 := 0xF0
  group : Bool := false
  pending : Bool := false
  active : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- Simplified GICv3 distributor/redistributor state for SGIs/PPIs/SPIs 0..63,
    with a basic LPI configuration/pending model and ITS translation table. -/
structure GicState where
  enabled : UInt64 := 0xFFFFFFFFFFFFFFFF
  pending : UInt64 := 0
  active : UInt64 := 0
  /-- GICR_INMIR0/GICD_INMIR Non-maskable property bits for INTIDs 0..63. -/
  nmiMask : UInt64 := 0
  /-- Non-secure CPU interface priority mask (ICC_PMR_EL1 NS view). -/
  priorityMask : UInt8 := 0xFF
  /-- Secure CPU interface priority mask (Secure/EL3 bank). -/
  priorityMaskSecure : UInt8 := 0xFF
  lastAck : Nat := 0
  listRegs : List VgicListReg := defaultListRegs
  ichAp : IchApRegs := {}
  iccSreEl1 : UInt64 := 7
  iccIgrpen1El1 : UInt64 := 1
  iccBpr1El1 : UInt64 := 0
  iccCtlrEl1 : UInt64 := 0
  iccSreEl2 : UInt64 := 0xF
  iccSreEl3 : UInt64 := 0xF
  iccCtlrEl3 : UInt64 := 0
  iccIgrpen1El3 : UInt64 := 0
  iccIgrpen0El1 : UInt64 := 1
  iccBpr0El1 : UInt64 := 0
  iccAp : IccApRegs := {}
  group1 : UInt64 := 0xFFFFFFFFFFFFFFFF
  /-- GICD_IGRPMODR: when DS=0, Group1 interrupts with this bit set are
      Secure Group1; the remaining Group1 interrupts are Non-secure Group1. -/
  group1Secure : UInt64 := 0
  group0Enabled : Bool := false
  /-- GICD_CTLR.EnableGrp1S: Secure Group1 distributor enable. -/
  secureGroup1Enabled : Bool := false
  /-- GICD_CTLR.DS: disable Security states (single security state, all
      interrupts treated as Group1 Non-secure). -/
  ds : Bool := false
  distributorEnabled : Bool := true
  redistributorEnabled : Bool := true
  currentCpu : Nat := 0
  spiTargets : List Nat := defaultSpiTargets
  cpuMask : UInt64 := 1
  runningPriority : UInt8 := 0xFF
  /-- Secure CPU interface running priority bank. -/
  runningPrioritySecure : UInt8 := 0xFF
  /-- Non-secure per-interrupt priority bank (GICD/GICR NS view). -/
  priorities : List UInt8 := defaultGicPriorities
  /-- Secure per-interrupt priority bank (Secure/EL3 register view). -/
  prioritiesSecure : List UInt8 := defaultGicPriorities
  priorityDropped : UInt64 := 0
  maintenancePending : Bool := false
  /-- Latched ICH_MISR_EL2 status bits when a maintenance interrupt fires. -/
  maintenanceMisr : UInt64 := 0
  lpiEntries : List LpiEntry := []
  gicrPropbaser : UInt64 := 0
  gicrPendbaser : UInt64 := 0
  gicrVpropbaser : UInt64 := 0
  gicrVpendbaser : UInt64 := 0
  runningVpe : Nat := 0
  vpeActive : Bool := false
  itsCtlr : UInt64 := 0
  itsCbaser : UInt64 := 0
  itsCwriter : UInt64 := 0
  itsCreadr : UInt64 := 0
  itsMappings : List ItsMapping := []
  itsDevices : List Nat := []
  itsCommands : List ItsCommand := []
  itsInvalCount : Nat := 0
  itsDeviceBaser : UInt64 := 0
  itsCollectionBaser : UInt64 := 0
  itsVpeBaser : UInt64 := 0
  itsCollections : List ItsCollection := []
  itsVpes : List ItsVpe := []
  itsVInvCount : Nat := 0
  itsInvAllCount : Nat := 0
  itsSyncCount : Nat := 0
  itsErrorCount : Nat := 0
  itsStalled : Bool := false
  vlpiEntries : List VlpiEntry := []
  vsgiEntries : List VsgiEntry := []
deriving DecidableEq, Repr, Inhabited

/-- GICv3 EL2/EL3 CPU-interface register field masks. -/
def iccSreWritableMask : UInt64 := 0xF
def iccCtlrEl3WritableMask : UInt64 := 0x0002C07F
def iccIgrpen1El3WritableMask : UInt64 := 0x3
def iccSreEnableBit : UInt64 := (1 : UInt64) <<< 3
def iccIgrpen1El3EnableG1nsBit : UInt64 := 1
def iccIgrpen1El3EnableG1sBit : UInt64 := 2


def gicBit (irq : Nat) : UInt64 :=
  if irq >= 64 then 0 else (1 : UInt64) <<< UInt64.ofNat irq

def GicState.raiseIrq (g : GicState) (irq : Nat) : GicState :=
  if irq >= 64 then g else { g with pending := g.pending ||| gicBit irq }

/-- Set or clear the Non-maskable property for an INTID. -/
def GicState.setNmi (g : GicState) (irq : Nat) (isNmi : Bool) : GicState :=
  if irq >= 64 then g
  else
    { g with nmiMask :=
        if isNmi then g.nmiMask ||| gicBit irq
        else g.nmiMask &&& ~~~(gicBit irq) }

/-- Whether an INTID has the Non-maskable (Superpriority) property. -/
def GicState.isNmi (g : GicState) (irq : Nat) : Bool :=
  if irq >= 64 then false else (g.nmiMask &&& gicBit irq) != 0

/-- Configure an INTID as NMI and make it pending. -/
def GicState.raiseNmiIrq (g : GicState) (irq : Nat) : GicState :=
  (g.setNmi irq true).raiseIrq irq

def GicState.enableIrq (g : GicState) (irq : Nat) : GicState :=
  if irq >= 64 then g else { g with enabled := g.enabled ||| gicBit irq }

def GicState.disableIrq (g : GicState) (irq : Nat) : GicState :=
  if irq >= 64 then g else { g with enabled := g.enabled &&& ~~~(gicBit irq) }

private def lowestSet (fuel : Nat) (x : UInt64) : Option Nat :=
  match fuel with
  | 0 => none
  | n + 1 =>
      if (x &&& gicBit (64 - n)) != 0 then some (64 - n)
      else lowestSet n x

/-- Per-interrupt priority for a security bank; `secure = true` selects the
    Secure priority view and `false` the Non-secure view. -/
def GicState.irqPriorityFor (g : GicState) (secure : Bool) (irq : Nat) : UInt8 :=
  if secure then g.prioritiesSecure.getD irq 0xFF
  else g.priorities.getD irq 0xFF

/-- Non-secure view priority accessor (legacy default). -/
def GicState.irqPriority (g : GicState) (irq : Nat) : UInt8 :=
  g.irqPriorityFor false irq

/-- Secure view priority accessor. -/
def GicState.irqPrioritySecure (g : GicState) (irq : Nat) : UInt8 :=
  g.irqPriorityFor true irq

def GicState.setPriorityFor (g : GicState) (secure : Bool) (irq : Nat)
    (p : UInt8) : GicState :=
  if irq >= 64 then g else
    if secure then
      { g with prioritiesSecure := setListAtAux g.prioritiesSecure irq p }
    else
      { g with priorities := setListAtAux g.priorities irq p }

/-- Legacy convenience setter updating both security priority banks. -/
def GicState.setPriority (g : GicState) (irq : Nat) (p : UInt8) : GicState :=
  (g.setPriorityFor false irq p).setPriorityFor true irq p

def GicState.setNonSecurePriority (g : GicState) (irq : Nat) (p : UInt8) : GicState :=
  g.setPriorityFor false irq p

def GicState.setSecurePriority (g : GicState) (irq : Nat) (p : UInt8) : GicState :=
  g.setPriorityFor true irq p

def GicState.prioritiesDefaultFor (g : GicState) (secure : Bool) : Bool :=
  if secure then g.prioritiesSecure == defaultGicPriorities
  else g.priorities == defaultGicPriorities

private def priorityAllowedMaskAuxFor (g : GicState) (secure : Bool) (pmr : UInt8) :
    Nat → Nat → UInt64 → UInt64
  | 0, _, acc => acc
  | n + 1, i, acc =>
      let allowed := g.irqPriorityFor secure i < pmr
      priorityAllowedMaskAuxFor g secure pmr n (i + 1)
        (if allowed then acc ||| gicBit i else acc)

def GicState.priorityAllowedMaskForSecurity (g : GicState) (secure : Bool)
    (pmr : UInt8) : UInt64 :=
  priorityAllowedMaskAuxFor g secure pmr 64 0 0

def GicState.priorityAllowedMaskFor (g : GicState) (pmr : UInt8) : UInt64 :=
  g.priorityAllowedMaskForSecurity false pmr

def GicState.priorityAllowedMask (g : GicState) : UInt64 :=
  g.priorityAllowedMaskFor g.priorityMask

def GicState.priorityAllowedMaskSecure (g : GicState) : UInt64 :=
  g.priorityAllowedMaskForSecurity true g.priorityMaskSecure

def GicState.setGroup (g : GicState) (irq : Nat) (isGroup1 : Bool) : GicState :=
  if irq >= 64 then g else
    let bit := gicBit irq
    { g with group1 := if isGroup1 then g.group1 ||| bit else g.group1 &&& ~~~bit }

def GicState.setGroupSecure (g : GicState) (irq : Nat) (isSecure : Bool) : GicState :=
  if irq >= 64 then g else
    let bit := gicBit irq
    { g with group1Secure :=
        if isSecure then g.group1Secure ||| bit
        else g.group1Secure &&& ~~~bit }

def GicState.setIgrpen1 (g : GicState) (enabled : Bool) : GicState :=
  { g with iccIgrpen1El1 := if enabled then (1 : UInt64) else 0 }

def GicState.setGroup0Enabled (g : GicState) (enabled : Bool) : GicState :=
  { g with group0Enabled := enabled }

def GicState.setSecureGroup1Enabled (g : GicState) (enabled : Bool) : GicState :=
  { g with secureGroup1Enabled := enabled }

def GicState.setDs (g : GicState) (enabled : Bool) : GicState :=
  { g with ds := enabled }

def GicState.priorityMaskFor (g : GicState) (secure : Bool) : UInt8 :=
  if secure then g.priorityMaskSecure else g.priorityMask

def GicState.setPriorityMaskFor (g : GicState) (secure : Bool) (pmr : UInt8) :
    GicState :=
  if secure then { g with priorityMaskSecure := pmr }
  else { g with priorityMask := pmr }

def GicState.setSpiTarget (g : GicState) (irq cpu : Nat) : GicState :=
  if irq >= 32 && irq < 64 then
    { g with spiTargets := setNatListAtAux g.spiTargets (irq - 32) cpu }
  else g

def GicState.spiTargetCpu (g : GicState) (irq : Nat) : Nat :=
  if irq >= 32 && irq < 64 then g.spiTargets.getD (irq - 32) 0 else 0

def GicState.setCurrentCpu (g : GicState) (cpu : Nat) : GicState :=
  { g with currentCpu := cpu }

def GicState.setDistributorEnabled (g : GicState) (enabled : Bool) : GicState :=
  { g with distributorEnabled := enabled }

def GicState.setRedistributorEnabled (g : GicState) (enabled : Bool) : GicState :=
  { g with redistributorEnabled := enabled }

private def routingAllowedMaskAux (g : GicState) : Nat → Nat → UInt64 → UInt64
  | 0, _, acc => acc
  | n + 1, i, acc =>
      let allowed :=
        if i < 32 then g.redistributorEnabled
        else g.distributorEnabled && g.spiTargetCpu i == g.currentCpu
      routingAllowedMaskAux g n (i + 1) (if allowed then acc ||| gicBit i else acc)

def GicState.routingAllowedMask (g : GicState) : UInt64 :=
  routingAllowedMaskAux g 64 0 0

def GicState.routingDefault (g : GicState) : Bool :=
  g.distributorEnabled && g.redistributorEnabled && g.currentCpu == 0 &&
    g.spiTargets == defaultSpiTargets

/-- Group classification with GICD_CTLR.DS and IGRPMODR: when security
    states are disabled, every interrupt is Group1 Non-secure; otherwise
    IGROUPR bit 1 selects Group1, IGRPMODR bit 1 selects Secure Group1, and
    IGROUPR bit 0 selects Group0 (signaled as FIQ). -/
def GicState.group1Mask (g : GicState) : UInt64 :=
  if g.ds then 0xFFFFFFFFFFFFFFFF else g.group1

def GicState.group1NSMask (g : GicState) : UInt64 :=
  if g.ds then 0xFFFFFFFFFFFFFFFF else g.group1 &&& ~~~g.group1Secure

def GicState.group1SMask (g : GicState) : UInt64 :=
  if g.ds then 0 else g.group1 &&& g.group1Secure

def GicState.group0Mask (g : GicState) : UInt64 :=
  if g.ds then 0 else ~~~g.group1

def GicState.group1NSAllowedMask (g : GicState) : UInt64 :=
  if (g.iccIgrpen1El1 &&& 1) != 0 then g.group1NSMask else 0

def GicState.group1SAllowedMask (g : GicState) : UInt64 :=
  if g.secureGroup1Enabled then g.group1SMask else 0

def GicState.group1AllowedMask (g : GicState) : UInt64 :=
  if g.ds then (if (g.iccIgrpen1El1 &&& 1) != 0 then g.group1NSMask else 0)
  else g.group1NSAllowedMask ||| g.group1SAllowedMask

def GicState.group0AllowedMask (g : GicState) : UInt64 :=
  if g.group0Enabled && (g.iccIgrpen0El1 &&& 1) != 0 then g.group0Mask else 0

def GicState.groupAllowedMask (g : GicState) : UInt64 :=
  g.group1AllowedMask ||| g.group0AllowedMask

private def runningPriorityAux (g : GicState) : Nat → Nat → UInt8 → UInt8
  | 0, i, best =>
      if (g.active &&& gicBit i) != 0 then
        let p := g.irqPriority i
        if p < best then p else best
      else best
  | n + 1, i, best =>
      let p := g.irqPriority i
      let best' := if (g.active &&& gicBit i) != 0 && p < best then p else best
      runningPriorityAux g n (i + 1) best'

def GicState.eoiMode (g : GicState) : Bool :=
  (g.iccCtlrEl1 &&& 2) != 0

def GicState.runningPriorityFor (g : GicState) (secure : Bool) : UInt8 :=
  if secure then g.runningPrioritySecure else g.runningPriority

private def recomputeRunningPriorityWithMask (g : GicState) (secure : Bool)
    (effActive : UInt64) : UInt8 :=
  if g.prioritiesDefaultFor secure then
    if effActive != 0 then 0x80 else 0xFF
  else
    let rec go (fuel i : Nat) (best : UInt8) : UInt8 :=
      match fuel with
      | 0 => best
      | f + 1 =>
          let p := g.irqPriorityFor secure i
          let best' := if (effActive &&& gicBit i) != 0 && p < best then p else best
          go f (i + 1) best'
    go 64 0 0xFF

/-- Non-secure/legacy running priority over the active set. -/
def GicState.recomputeRunningPriority (g : GicState) : UInt8 :=
  let effActive := g.active &&& ~~~g.priorityDropped
  recomputeRunningPriorityWithMask g false effActive

/-- Secure running priority over active Secure (Group0/Group1S) interrupts. -/
def GicState.recomputeRunningPrioritySecure (g : GicState) : UInt8 :=
  let effActive := g.active &&& ~~~g.priorityDropped
  let secureGroups := g.group0Mask ||| g.group1SMask
  recomputeRunningPriorityWithMask g true (effActive &&& secureGroups)

private def pickPendingNmiLpiAux (best : Option (UInt8 × Nat)) :
    List LpiEntry → Option (UInt8 × Nat)
  | [] => best
  | e :: es =>
      if e.enabled && e.pending && !e.active && e.nmi then
        match best with
        | none => pickPendingNmiLpiAux (some (e.priority, e.intid)) es
        | some (bp, bi) =>
            if e.priority < bp || (e.priority == bp && e.intid < bi) then
              pickPendingNmiLpiAux (some (e.priority, e.intid)) es
            else pickPendingNmiLpiAux best es
      else pickPendingNmiLpiAux best es

/-- Pending Non-maskable LPI (LPI configuration byte bit[1]). -/
def GicState.pendingNmiLpi? (g : GicState) : Option Nat :=
  match pickPendingNmiLpiAux none g.lpiEntries with
  | some (_, intid) => some intid
  | none => none

/-- Pending Non-maskable virtual LPI for a vPE, ordered by priority then
    INTID (and vPE ID as a final tie-break). -/
private def pickPendingNmiVlpiAux :
    Option (UInt8 × Nat × Nat) → List VlpiEntry → Option (UInt8 × Nat × Nat)
  | best, [] => best
  | best, e :: es =>
      if e.enabled && e.pending && !e.active && e.nmi then
        match best with
        | none =>
            pickPendingNmiVlpiAux (some (e.priority, e.intid, e.vpeId)) es
        | some (bp, bi, bv) =>
            if e.priority < bp ||
                (e.priority == bp &&
                  (e.intid < bi || (e.intid == bi && e.vpeId < bv))) then
              pickPendingNmiVlpiAux (some (e.priority, e.intid, e.vpeId)) es
            else pickPendingNmiVlpiAux best es
      else pickPendingNmiVlpiAux best es

private def findPendingNmiVlpiAux : List VlpiEntry → Option (Nat × Nat) :=
  fun es =>
    match pickPendingNmiVlpiAux none es with
    | some (_, intid, vpeId) => some (vpeId, intid)
    | none => none

def GicState.pendingNmiVlpi? (g : GicState) : Option (Nat × Nat) :=
  findPendingNmiVlpiAux g.vlpiEntries

/-- Whether any Non-maskable interrupt (INTID 0..63 bitmap, LPI or vLPI) is
    currently active, controlling ICC_RPR_EL1 bit[63]. -/
def GicState.activeNmi (g : GicState) : Bool :=
  ((g.active &&& g.nmiMask) != 0) ||
    g.lpiEntries.any (fun e => e.active && e.nmi) ||
    g.vlpiEntries.any (fun e => e.active && e.nmi)

/-- Pending interrupt with Non-maskable property. Superpriority overrides the
    priority mask and running priority; INTIDs 0..63 are selected in INTID
    order, then Non-maskable LPIs (INTIDs >= 8192) via the LPI NMI attribute. -/
def GicState.pendingNmi? (g : GicState) : Option Nat :=
  let pre := g.pending &&& g.enabled &&& ~~~g.active &&& g.groupAllowedMask &&& g.nmiMask
  let base := if g.routingDefault then pre else pre &&& g.routingAllowedMask
  if base != 0 then lowestSet 64 base else g.pendingNmiLpi?

/-- Select the highest-priority pending interrupt from an allowed mask,
    applying the supplied priority mask view. -/
private def pickPendingAllowed (g : GicState) (allowed : UInt64) (pmr : UInt8)
    (secure : Bool) : Option Nat :=
  let pre := g.pending &&& g.enabled &&& ~~~g.active &&& allowed &&& ~~~g.nmiMask
  let base := if g.routingDefault then pre else pre &&& g.routingAllowedMask
  if base == 0 then none
  else if pmr == 0xFF && g.prioritiesDefaultFor secure then
    lowestSet 64 base
  else
    let due := base &&& g.priorityAllowedMaskForSecurity secure pmr
    let rec pick (fuel : Nat) (i : Nat) (best : Option (UInt8 × Nat)) :
        Option (UInt8 × Nat) :=
      match fuel with
      | 0 => best
      | f + 1 =>
          if (due &&& gicBit i) != 0 then
            let p := g.irqPriorityFor secure i
            match best with
            | none => pick f (i + 1) (some (p, i))
            | some (bp, _) =>
                if p < bp then pick f (i + 1) (some (p, i)) else pick f (i + 1) best
          else pick f (i + 1) best
    match pick 64 0 none with
    | some (_, i) => some i
    | none => none

/-- Pick the highest-priority pending Non-secure Group1 IRQ (respecting the
    Non-secure PMR and the current routing target). -/
def GicState.pendingIrq? (g : GicState) : Option Nat :=
  pickPendingAllowed g g.group1NSAllowedMask g.priorityMask false

/-- Pick the highest-priority pending Group0 FIQ (respecting the legacy/NS
    PMR and routing). When DS=1 Group0 is disabled so this returns none. -/
def GicState.pendingFiq? (g : GicState) : Option Nat :=
  pickPendingAllowed g g.group0AllowedMask g.priorityMask false

/-- Secure view: highest-priority pending Secure Group1 IRQ using the
    Secure priority mask bank. -/
def GicState.pendingSecureIrq? (g : GicState) : Option Nat :=
  pickPendingAllowed g g.group1SAllowedMask g.priorityMaskSecure true

/-- Secure view: highest-priority pending Group0 FIQ using the Secure
    priority mask bank. -/
def GicState.pendingSecureFiq? (g : GicState) : Option Nat :=
  pickPendingAllowed g g.group0AllowedMask g.priorityMaskSecure true

def GicState.pendingIrqForSecurity? (g : GicState) (secure : Bool) :
    Option Nat :=
  if secure then g.pendingSecureIrq? else g.pendingIrq?

def GicState.pendingFiqForSecurity? (g : GicState) (secure : Bool) :
    Option Nat :=
  if secure then g.pendingSecureFiq? else g.pendingFiq?

private def GicState.pendingGroupIrqForMask? (g : GicState)
    (allowed : UInt64) : Option Nat :=
  let pre := g.pending &&& g.enabled &&& ~~~g.active &&& allowed &&& ~~~g.nmiMask
  let base := if g.routingDefault then pre else pre &&& g.routingAllowedMask
  if base == 0 then none
  else if g.prioritiesDefaultFor false then
    lowestSet 64 base
  else
    let rec pick (fuel : Nat) (i : Nat) (best : Option (UInt8 × Nat)) :
        Option (UInt8 × Nat) :=
      match fuel with
      | 0 => best
      | f + 1 =>
          if (base &&& gicBit i) != 0 then
            let p := g.irqPriorityFor false i
            match best with
            | none => pick f (i + 1) (some (p, i))
            | some (bp, _) =>
                if p < bp then pick f (i + 1) (some (p, i))
                else pick f (i + 1) best
          else pick f (i + 1) best
    match pick 64 0 none with
    | some (_, i) => some i
    | none => none

def GicState.pendingGroup1Irq? (g : GicState) : Option Nat :=
  g.pendingGroupIrqForMask? g.group1NSAllowedMask

def GicState.pendingGroup0Irq? (g : GicState) : Option Nat :=
  g.pendingGroupIrqForMask? g.group0AllowedMask

def GicState.deactivate (g : GicState) (irq : Nat) : GicState :=
  if irq >= 8192 then
    let rec clear : List LpiEntry → List LpiEntry
      | [] => []
      | e :: es =>
          if e.intid == irq then { e with active := false } :: es
          else e :: clear es
    { g with lpiEntries := clear g.lpiEntries }
  else
    let bit := gicBit irq
    let g1 := { g with
      active := g.active &&& ~~~bit
      priorityDropped := g.priorityDropped &&& ~~~bit }
    { g1 with
        runningPriority := g1.recomputeRunningPriority
        runningPrioritySecure := g1.recomputeRunningPrioritySecure }

def GicState.preemptibleIrq? (g : GicState) : Option Nat :=
  match g.pendingIrq? with
  | none => none
  | some irq =>
      if g.irqPriorityFor false irq < g.runningPriorityFor false then some irq else none

def GicState.acknowledge (g : GicState) : Option Nat × GicState :=
  match g.preemptibleIrq? with
  | none => (none, g)
  | some irq =>
      let bit := gicBit irq
      let g1 := { g with pending := g.pending &&& ~~~bit,
                          active := g.active ||| bit,
                          priorityDropped := g.priorityDropped &&& ~~~bit,
                          lastAck := irq }
      (some irq, { g1 with runningPriority := g1.recomputeRunningPriority })

def GicState.preemptibleFiq? (g : GicState) : Option Nat :=
  match g.pendingFiq? with
  | none => none
  | some irq =>
      if g.irqPriorityFor false irq < g.runningPriorityFor false then some irq else none

/-- Acknowledge the highest-priority pending Group0 FIQ, activating it. -/
def GicState.acknowledgeFiq (g : GicState) : Option Nat × GicState :=
  match g.preemptibleFiq? with
  | none => (none, g)
  | some irq =>
      let bit := gicBit irq
      let g1 := { g with pending := g.pending &&& ~~~bit,
                          active := g.active ||| bit,
                          priorityDropped := g.priorityDropped &&& ~~~bit,
                          lastAck := irq }
      (some irq, { g1 with runningPriority := g1.recomputeRunningPriority })

def GicState.preemptibleSecureIrq? (g : GicState) : Option Nat :=
  match g.pendingSecureIrq? with
  | none => none
  | some irq =>
      if g.irqPriorityFor true irq < g.runningPriorityFor true then some irq else none

def GicState.acknowledgeSecureIrq (g : GicState) : Option Nat × GicState :=
  match g.preemptibleSecureIrq? with
  | none => (none, g)
  | some irq =>
      let bit := gicBit irq
      let g1 := { g with pending := g.pending &&& ~~~bit,
                          active := g.active ||| bit,
                          priorityDropped := g.priorityDropped &&& ~~~bit,
                          lastAck := irq }
      (some irq, { g1 with
        runningPrioritySecure := g1.recomputeRunningPrioritySecure })

def GicState.preemptibleSecureFiq? (g : GicState) : Option Nat :=
  match g.pendingSecureFiq? with
  | none => none
  | some irq =>
      if g.irqPriorityFor true irq < g.runningPriorityFor true then some irq else none

def GicState.acknowledgeSecureFiq (g : GicState) : Option Nat × GicState :=
  match g.preemptibleSecureFiq? with
  | none => (none, g)
  | some irq =>
      let bit := gicBit irq
      let g1 := { g with pending := g.pending &&& ~~~bit,
                          active := g.active ||| bit,
                          priorityDropped := g.priorityDropped &&& ~~~bit,
                          lastAck := irq }
      (some irq, { g1 with
        runningPrioritySecure := g1.recomputeRunningPrioritySecure })

/-- Acknowledge the highest-priority pending NMI, activating it. Handles both
    INTIDs 0..63 bitmap NMIs and Non-maskable LPIs. -/
def GicState.acknowledgeNmi (g : GicState) : Option Nat × GicState :=
  match g.pendingNmi? with
  | none => (none, g)
  | some irq =>
      if irq >= 64 then
        let rec mark : List LpiEntry → List LpiEntry
          | [] => []
          | e :: es =>
              if e.intid == irq then
                { e with pending := false, active := true } :: es
              else e :: mark es
        let g1 := { g with lpiEntries := mark g.lpiEntries, lastAck := irq }
        (some irq, g1)
      else
        let bit := gicBit irq
        let g1 := { g with pending := g.pending &&& ~~~bit,
                            active := g.active ||| bit,
                            priorityDropped := g.priorityDropped &&& ~~~bit,
                            lastAck := irq }
        (some irq, { g1 with
          runningPriority := g1.recomputeRunningPriority
          runningPrioritySecure := g1.recomputeRunningPrioritySecure })

def GicState.eoi (g : GicState) (irq : Nat) : GicState :=
  if irq >= 8192 then
    let rec clear : List LpiEntry → List LpiEntry
      | [] => []
      | e :: es =>
          if e.intid == irq then { e with active := false } :: es
          else e :: clear es
    { g with lpiEntries := clear g.lpiEntries }
  else
    let bit := gicBit irq
    if g.eoiMode then
      let g1 :=
        if (g.active &&& bit) != 0 then
          { g with priorityDropped := g.priorityDropped ||| bit }
        else g
      { g1 with
        runningPriority := g1.recomputeRunningPriority
        runningPrioritySecure := g1.recomputeRunningPrioritySecure }
    else
      let g1 := { g with
        active := g.active &&& ~~~bit
        priorityDropped := g.priorityDropped &&& ~~~bit }
      { g1 with
        runningPriority := g1.recomputeRunningPriority
        runningPrioritySecure := g1.recomputeRunningPrioritySecure }

def GicState.setCpuMask (g : GicState) (mask : UInt64) : GicState :=
  { g with cpuMask := mask }

/-- SGI target list / broadcast routing for INTIDs 0..15. -/
def GicState.sendSgi (g : GicState) (irq targetCpu : Nat) (broadcast : Bool) : GicState :=
  if irq >= 16 then g
  else
    let bit := gicBit irq
    let targetBit := if targetCpu < 64 then (1 : UInt64) <<< UInt64.ofNat targetCpu else 0
    let currentBit := if g.currentCpu < 64 then (1 : UInt64) <<< UInt64.ofNat g.currentCpu else 0
    let hit := (if broadcast then (g.cpuMask &&& currentBit) != 0
                else (targetBit &&& currentBit) != 0)
    if hit then { g with pending := g.pending ||| bit } else g

/-- Generate an SGI from an ICC_SGI0R/ICC_SGI1R/ICC_ASGI1R_EL1 register value.
    TargetList [15:0], Aff1 [23:16], SGI ID [27:24], Aff2 [39:32],
    IRM [40], RS [47:44], Aff3 [63:56]. The single modeled CPU has all-zero
    affinity and index currentCpu. IRM broadcasts through cpuMask; Group0
    SGIs update Group0 classification, Group1 SGIs update Group1. -/
def GicState.sendSgiRegister (g : GicState) (v : UInt64) (group0 : Bool) :
    GicState :=
  let irq := ((v >>> 24) &&& (0xF : UInt64)).toNat
  let irm := ((v >>> 40) &&& (1 : UInt64)) != 0
  let targetList := (v &&& (0xFFFF : UInt64)).toNat
  let aff1 := (v >>> 16) &&& (0xFF : UInt64)
  let aff2 := (v >>> 32) &&& (0xFF : UInt64)
  let aff3 := (v >>> 56) &&& (0xFF : UInt64)
  let currentBit : UInt64 :=
    if g.currentCpu < 64 then (1 : UInt64) <<< UInt64.ofNat g.currentCpu else 0
  let targetHit :=
    g.currentCpu < 16 && ((targetList >>> g.currentCpu) &&& 1) == 1
  let targeted :=
    if irm then (g.cpuMask &&& currentBit) != 0
    else aff1 == 0 && aff2 == 0 && aff3 == 0 && targetHit
  if irq >= 16 || !targeted then g
  else
    let bit := gicBit irq
    { g with
        pending := g.pending ||| bit
        group1 := if group0 then g.group1 &&& ~~~bit else g.group1 ||| bit }

private def updateListRegAux (idx : Nat) (f : VgicListReg → VgicListReg) :
    List VgicListReg → List VgicListReg
  | [] => []
  | x :: xs =>
      if idx == 0 then f x :: xs else x :: updateListRegAux (idx - 1) f xs

private def listRegGet? : List VgicListReg → Nat → Option VgicListReg
  | [], _ => none
  | x :: _xs, 0 => some x
  | _x :: xs, n + 1 => listRegGet? xs n

def GicState.listReg? (g : GicState) (idx : Nat) : Option VgicListReg :=
  listRegGet? g.listRegs idx

def GicState.updateListReg (g : GicState) (idx : Nat) (f : VgicListReg → VgicListReg) :
    GicState :=
  { g with listRegs := updateListRegAux idx f g.listRegs }

def GicState.writeListReg (g : GicState) (idx : Nat) (lr : VgicListReg) : GicState :=
  g.updateListReg idx (fun _ => lr)

def GicState.injectListIrq (g : GicState) (idx vintid : Nat) : GicState :=
  g.updateListReg idx (fun lr =>
    { lr with vintid := vintid, state := lr.state ||| lrStatePendingBit })

private def findPendingLrAux (idx : Nat) : List VgicListReg → Option (Nat × VgicListReg)
  | [] => none
  | lr :: rest =>
      if (lr.state &&& lrStatePendingBit) != 0 && !lr.nmi then some (idx, lr)
      else findPendingLrAux (idx + 1) rest

def GicState.pendingListIrq? (g : GicState) : Option (Nat × VgicListReg) :=
  findPendingLrAux 0 g.listRegs

private def findPendingNmiLrAux (idx : Nat) : List VgicListReg → Option (Nat × VgicListReg)
  | [] => none
  | lr :: rest =>
      if (lr.state &&& lrStatePendingBit) != 0 && lr.nmi then some (idx, lr)
      else findPendingNmiLrAux (idx + 1) rest

/-- Pending virtual GIC list-register interrupt with NMI property. -/
def GicState.pendingNmiListIrq? (g : GicState) : Option (Nat × VgicListReg) :=
  findPendingNmiLrAux 0 g.listRegs

def GicState.ackListReg (g : GicState) (idx : Nat) : Option Nat × GicState :=
  match g.listReg? idx with
  | none => (none, g)
  | some lr =>
      if (lr.state &&& lrStatePendingBit) != 0 then
        let lr' := { lr with
          state := (lr.state &&& ~~~lrStatePendingBit) ||| lrStateActiveBit }
        (some lr.vintid, { g.updateListReg idx (fun _ => lr') with lastAck := lr.vintid })
      else (none, g)

def GicState.eoiListReg (g : GicState) (vintid : Nat) : GicState :=
  { g with listRegs := g.listRegs.map (fun lr =>
      if lr.vintid == vintid then
        { lr with state := lr.state &&& ~~~lrStateActiveBit }
      else lr) }

def GicState.activeIrq? (g : GicState) : Option Nat :=
  lowestSet 64 (g.active &&& g.enabled)

private def updateLpiAux (intid : Nat) (f : LpiEntry → LpiEntry) :
    List LpiEntry → List LpiEntry
  | [] => [f { intid := intid }]
  | e :: es =>
      if e.intid == intid then f e :: es
      else e :: updateLpiAux intid f es

private def findLpiAux (intid : Nat) : List LpiEntry → Option LpiEntry
  | [] => none
  | e :: es => if e.intid == intid then some e else findLpiAux intid es

private def pickPendingLpiAux (best : Option (UInt8 × Nat)) :
    List LpiEntry → Option (UInt8 × Nat)
  | [] => best
  | e :: es =>
      if e.enabled && e.pending && !e.active && !e.nmi then
        match best with
        | none => pickPendingLpiAux (some (e.priority, e.intid)) es
        | some (bp, bi) =>
            if e.priority < bp || (e.priority == bp && e.intid < bi) then
              pickPendingLpiAux (some (e.priority, e.intid)) es
            else pickPendingLpiAux best es
      else pickPendingLpiAux best es

private def containsNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if y == x then true else containsNat x ys

private def removeItsMappingAux (deviceId eventId : Nat) :
    List ItsMapping → List ItsMapping
  | [] => []
  | m :: ms =>
      if m.deviceId == deviceId && m.eventId == eventId then
        removeItsMappingAux deviceId eventId ms
      else m :: removeItsMappingAux deviceId eventId ms

private def setItsMappingAux (m : ItsMapping) : List ItsMapping → List ItsMapping
  | [] => [m]
  | x :: xs =>
      if x.deviceId == m.deviceId && x.eventId == m.eventId then m :: xs
      else x :: setItsMappingAux m xs

private def findItsMappingAux (deviceId eventId : Nat) :
    List ItsMapping → Option ItsMapping
  | [] => none
  | m :: ms =>
      if m.deviceId == deviceId && m.eventId == eventId then some m
      else findItsMappingAux deviceId eventId ms

def GicState.lpiEntry? (g : GicState) (intid : Nat) : Option LpiEntry :=
  findLpiAux intid g.lpiEntries

def GicState.setLpiConfig (g : GicState) (intid : Nat) (enabled : Bool)
    (priority : UInt8) (nmi : Bool := false) : GicState :=
  let entries := updateLpiAux intid
    (fun e => { e with enabled := enabled, priority := priority, nmi := nmi })
    g.lpiEntries
  { g with lpiEntries := entries }

def GicState.raiseLpi (g : GicState) (intid : Nat) : GicState :=
  { g with lpiEntries :=
      updateLpiAux intid (fun e => { e with pending := true }) g.lpiEntries }

/-- Configure an LPI as Non-maskable and raise it pending. -/
def GicState.raiseNmiLpi (g : GicState) (intid : Nat) : GicState :=
  ((g.setLpiConfig intid true 0x80 true).raiseLpi intid)

def GicState.clearLpiPending (g : GicState) (intid : Nat) : GicState :=
  { g with lpiEntries :=
      updateLpiAux intid (fun e => { e with pending := false }) g.lpiEntries }

def GicState.deactivateLpi (g : GicState) (intid : Nat) : GicState :=
  { g with lpiEntries :=
      updateLpiAux intid (fun e => { e with active := false }) g.lpiEntries }

def GicState.eoiLpi (g : GicState) (intid : Nat) : GicState :=
  g.deactivateLpi intid

def GicState.pendingLpi? (g : GicState) : Option Nat :=
  match pickPendingLpiAux none g.lpiEntries with
  | some (_, intid) => some intid
  | none => none

def GicState.acknowledgeLpi (g : GicState) (intid : Nat) :
    Option Nat × GicState :=
  match g.lpiEntry? intid with
  | some e =>
      if e.enabled && e.pending && !e.active then
        let g1 := { g with
          lpiEntries :=
            updateLpiAux intid (fun x => { x with pending := false, active := true })
              g.lpiEntries
          lastAck := intid }
        (some intid, g1)
      else (none, g)
  | none => (none, g)

private def findActiveLpiAux : List LpiEntry → Option Nat
  | [] => none
  | e :: es => if e.active then some e.intid else findActiveLpiAux es

def GicState.activeLpi? (g : GicState) : Option Nat :=
  findActiveLpiAux g.lpiEntries

def GicState.activeListIrq? (g : GicState) : Option Nat :=
  let rec go : List VgicListReg → Option Nat
    | [] => none
    | lr :: rest =>
        if (lr.state &&& lrStateActiveBit) != 0 then some lr.vintid
        else go rest
  go g.listRegs

private def removeVpeAux (vpeId : Nat) : List ItsVpe → List ItsVpe
  | [] => []
  | v :: vs => if v.vpeId == vpeId then removeVpeAux vpeId vs else v :: removeVpeAux vpeId vs

private def updateVlpiAux (vpeId intid : Nat) (f : VlpiEntry → VlpiEntry) :
    List VlpiEntry → List VlpiEntry
  | [] => [f { vpeId := vpeId, intid := intid }]
  | e :: es =>
      if e.vpeId == vpeId && e.intid == intid then f e :: es
      else e :: updateVlpiAux vpeId intid f es

private def findVlpiAux (vpeId intid : Nat) : List VlpiEntry → Option VlpiEntry
  | [] => none
  | e :: es =>
      if e.vpeId == vpeId && e.intid == intid then some e
      else findVlpiAux vpeId intid es

private def removeVlpiByVpeAux (vpeId : Nat) : List VlpiEntry → List VlpiEntry
  | [] => []
  | e :: es =>
      if e.vpeId == vpeId then removeVlpiByVpeAux vpeId es
      else e :: removeVlpiByVpeAux vpeId es

private def findPendingVlpiAux : List VlpiEntry → Option (Nat × Nat)
  | [] => none
  | e :: es =>
      if e.enabled && e.pending && !e.active && !e.nmi then some (e.vpeId, e.intid)
      else findPendingVlpiAux es

private def findActiveVlpiAux : List VlpiEntry → Option (Nat × Nat)
  | [] => none
  | e :: es =>
      if e.active then some (e.vpeId, e.intid)
      else findActiveVlpiAux es

private def setVsgiAux (e : VsgiEntry) : List VsgiEntry → List VsgiEntry
  | [] => [e]
  | x :: xs =>
      if x.vpeId == e.vpeId && x.sgi == e.sgi then e :: xs else x :: setVsgiAux e xs

private def findVsgiAux (vpeId sgi : Nat) : List VsgiEntry → Option VsgiEntry
  | [] => none
  | e :: es =>
      if e.vpeId == vpeId && e.sgi == sgi then some e
      else findVsgiAux vpeId sgi es

private def pickPendingVsgiAux (vpeId : Nat) (best : Option VsgiEntry) :
    List VsgiEntry → Option VsgiEntry
  | [] => best
  | e :: es =>
      if e.vpeId == vpeId && e.pending && !e.active then
        match best with
        | none => pickPendingVsgiAux vpeId (some e) es
        | some b =>
            if e.priority < b.priority || (e.priority == b.priority && e.sgi < b.sgi) then
              pickPendingVsgiAux vpeId (some e) es
            else pickPendingVsgiAux vpeId best es
      else pickPendingVsgiAux vpeId best es

private def findActiveVsgiAux (vpeId : Nat) : List VsgiEntry → Option Nat
  | [] => none
  | e :: es =>
      if e.vpeId == vpeId && e.active then some e.sgi else findActiveVsgiAux vpeId es

def vpendValidBit : UInt64 := (1 : UInt64) <<< 63
def vptDirtyBit : UInt64 := (1 : UInt64) <<< 60
def vptPendingLastBit : UInt64 := (1 : UInt64) <<< 61
def vptIdaiBit : UInt64 := (1 : UInt64) <<< 62

private def vptHasPending (g : GicState) : Bool :=
  (findPendingVlpiAux g.vlpiEntries).isSome ||
    (findPendingNmiVlpiAux g.vlpiEntries).isSome

private def vptMarkStatus (g : GicState) (dirty pendingLast : Bool) : GicState :=
  if (g.gicrVpendbaser &&& vpendValidBit) == 0 then g
  else
    let b1 := if dirty then g.gicrVpendbaser ||| vptDirtyBit
              else g.gicrVpendbaser &&& ~~~vptDirtyBit
    let b2 := if pendingLast then b1 ||| vptPendingLastBit
              else b1 &&& ~~~vptPendingLastBit
    { g with gicrVpendbaser := b2 }

def GicState.setVlpiConfig (g : GicState) (vpeId intid : Nat)
    (enabled : Bool) (priority : UInt8) (nmi : Bool := false) : GicState :=
  { g with
      vlpiEntries :=
        updateVlpiAux vpeId intid
          (fun e => { e with enabled := enabled, priority := priority, nmi := nmi })
          g.vlpiEntries }

def GicState.raiseVlpi (g : GicState) (vpeId intid : Nat) : GicState :=
  let g1 := { g with vlpiEntries := updateVlpiAux vpeId intid (fun e => { e with pending := true }) g.vlpiEntries }
  vptMarkStatus g1 true true

/-- Configure a virtual LPI as Non-maskable and raise it pending. -/
def GicState.raiseNmiVlpi (g : GicState) (vpeId intid : Nat) : GicState :=
  ((g.setVlpiConfig vpeId intid true 0x80 true).raiseVlpi vpeId intid)

def GicState.clearVlpiPending (g : GicState) (vpeId intid : Nat) : GicState :=
  let g1 := { g with vlpiEntries := updateVlpiAux vpeId intid (fun e => { e with pending := false }) g.vlpiEntries }
  vptMarkStatus g1 true (vptHasPending g1)

def GicState.acknowledgeVlpi (g : GicState) (vpeId intid : Nat) :
    Option Nat × GicState :=
  match findVlpiAux vpeId intid g.vlpiEntries with
  | some e =>
      if e.pending && !e.active then
        let g1 := { g with
          vlpiEntries :=
            updateVlpiAux vpeId intid (fun x => { x with pending := false, active := true })
              g.vlpiEntries
          lastAck := intid }
        (some intid, vptMarkStatus g1 true (vptHasPending g1))
      else (none, g)
  | none => (none, g)

def GicState.eoiVlpi (g : GicState) (vpeId intid : Nat) : GicState :=
  { g with vlpiEntries :=
      updateVlpiAux vpeId intid (fun e => { e with active := false }) g.vlpiEntries }

def GicState.eoiVlpiIntid (g : GicState) (intid : Nat) : GicState :=
  { g with vlpiEntries :=
      g.vlpiEntries.map (fun e => if e.intid == intid then { e with active := false } else e) }

def GicState.vlpiEntry? (g : GicState) (vpeId intid : Nat) : Option VlpiEntry :=
  findVlpiAux vpeId intid g.vlpiEntries

def GicState.pendingVlpi? (g : GicState) : Option (Nat × Nat) :=
  findPendingVlpiAux g.vlpiEntries

def GicState.activeVlpi? (g : GicState) : Option (Nat × Nat) :=
  findActiveVlpiAux g.vlpiEntries

def GicState.migrateVlpi (g : GicState) (oldVpe newVpe intid : Nat) : GicState :=
  match findVlpiAux oldVpe intid g.vlpiEntries with
  | none => g
  | some e =>
      let g1 := { g with vlpiEntries := removeVlpiByVpeAux oldVpe g.vlpiEntries }
      { g1 with vlpiEntries :=
          { e with vpeId := newVpe } :: g1.vlpiEntries }

def GicState.vsgiEntry? (g : GicState) (vpeId sgi : Nat) : Option VsgiEntry :=
  findVsgiAux vpeId sgi g.vsgiEntries

def GicState.raiseVsgiConfigured (g : GicState) (vpeId sgi priorityNibble : Nat)
    (group clear enable : Bool) : GicState :=
  let cur := g.vsgiEntry? vpeId sgi
  let priority : UInt8 := UInt8.ofNat ((priorityNibble &&& 0xF) * 16)
  let existingGroup := match cur with | some x => x.group | none => false
  let basePend := match cur with | some x => if clear then false else x.pending | none => false
  let baseAct := match cur with | some x => if clear then false else x.active | none => false
  let e : VsgiEntry :=
    { vpeId := vpeId, sgi := sgi, priority := priority,
      group := if group then true else existingGroup,
      pending := if enable then true else basePend, active := baseAct }
  { g with vsgiEntries := setVsgiAux e g.vsgiEntries }

def GicState.raiseVsgi (g : GicState) (vpeId sgi : Nat) : GicState :=
  g.raiseVsgiConfigured vpeId sgi 0xF false false true

def GicState.clearVsgi (g : GicState) (vpeId sgi : Nat) : GicState :=
  match g.vsgiEntry? vpeId sgi with
  | none => g
  | some e =>
      { g with vsgiEntries :=
          setVsgiAux { e with pending := false, active := false } g.vsgiEntries }

def GicState.pendingVsgiEntry? (g : GicState) (vpeId : Nat) : Option VsgiEntry :=
  pickPendingVsgiAux vpeId none g.vsgiEntries

def GicState.pendingVsgi? (g : GicState) (vpeId : Nat) : Option Nat :=
  (g.pendingVsgiEntry? vpeId).map (fun e => e.sgi)

def GicState.activeVsgi? (g : GicState) (vpeId : Nat) : Option Nat :=
  findActiveVsgiAux vpeId g.vsgiEntries

def GicState.acknowledgeVsgi (g : GicState) (vpeId sgi : Nat) :
    Option Nat × GicState :=
  match g.vsgiEntry? vpeId sgi with
  | some e =>
      if e.pending && !e.active then
        let g1 := { g with
          vsgiEntries := setVsgiAux { e with pending := false, active := true }
            g.vsgiEntries
          lastAck := e.sgi }
        (some e.sgi, g1)
      else (none, g)
  | none => (none, g)

def GicState.eoiVsgi (g : GicState) (sgi : Nat) : GicState :=
  { g with vsgiEntries :=
      g.vsgiEntries.map (fun e =>
        if e.sgi == sgi then { e with active := false } else e) }

/-- Guest/host INTID acknowledge used by the virtual CPU interface: pending list
registers are acknowledged first, then active list entries, then physical active
or pending interrupts. -/
def GicState.guestAcknowledge (g : GicState) : Option Nat × GicState :=
  match g.pendingListIrq? with
  | some (idx, _) => g.ackListReg idx
  | none =>
      match g.activeListIrq? with
      | some id => (some id, g)
      | none =>
          match g.pendingLpi? with
          | some id => g.acknowledgeLpi id
          | none =>
              match g.activeLpi? with
              | some id => (some id, g)
              | none =>
                  match g.pendingVlpi? with
                  | some (vpeId, id) => g.acknowledgeVlpi vpeId id
                  | none =>
                      match g.activeVlpi? with
                      | some (_, id) => (some id, g)
                      | none =>
                          match g.pendingVsgi? g.runningVpe with
                          | some sgi => g.acknowledgeVsgi g.runningVpe sgi
                          | none =>
                              match g.activeVsgi? g.runningVpe with
                              | some sgi => (some sgi, g)
                              | none =>
                                  match g.activeIrq? with
                                  | some id => (some id, g)
                                  | none => g.acknowledge

/-- Guest/host NMI acknowledge used by ICV_NMIAR1_EL1/ICC_NMIAR1_EL1:
    pending list registers with the NMI property take precedence over the
    virtual/physical distributor NMI bitmap/LPI, then Non-maskable vLPIs. -/
def GicState.guestAcknowledgeNmi (g : GicState) : Option Nat × GicState :=
  match g.pendingNmiListIrq? with
  | some (idx, _) => g.ackListReg idx
  | none =>
      match g.pendingNmi? with
      | some _ => g.acknowledgeNmi
      | none =>
          match g.pendingNmiVlpi? with
          | some (vpeId, id) => g.acknowledgeVlpi vpeId id
          | none => (none, g)

/-- Guest EOI deactivates both physical and virtual list-register state. -/
def GicState.guestEoi (g : GicState) (irq : Nat) : GicState :=
  let g1 := if irq >= 8192 then (g.eoiLpi irq).eoiVlpiIntid irq
            else (g.eoi irq).eoiVsgi irq
  g1.eoiListReg irq

private def highestPendingLrAux : List VgicListReg → Option VgicListReg
  | [] => none
  | lr :: rest =>
      let tail := highestPendingLrAux rest
      if (lr.state &&& lrStatePendingBit) != 0 then
        match tail with
        | none => some lr
        | some t => if lr.priority <= t.priority then some lr else some t
      else tail

def GicState.guestHppir1? (g : GicState) : Option Nat :=
  if g.pendingNmiListIrq?.isSome || g.pendingNmi?.isSome ||
      g.pendingNmiVlpi?.isSome then some intidNmi
  else
  match highestPendingLrAux g.listRegs with
  | some lr => some lr.vintid
  | none =>
      match g.pendingLpi? with
      | some id => some id
      | none =>
          match g.pendingVlpi? with
          | some (_, id) => some id
          | none =>
              match g.pendingVsgi? g.runningVpe with
              | some sgi => some sgi
              | none => g.pendingGroup1Irq?

private def activeLrPriorityAux (best : UInt8) : List VgicListReg → UInt8
  | [] => best
  | lr :: rest =>
      let best' :=
        if (lr.state &&& lrStateActiveBit) != 0 && lr.priority < best then
          lr.priority
        else best
      activeLrPriorityAux best' rest

def GicState.guestRunningPriority (g : GicState) : UInt8 :=
  activeLrPriorityAux g.runningPriority g.listRegs

def GicState.listRegsEmpty (g : GicState) : Bool :=
  g.listRegs.all (fun lr =>
    (lr.state &&& (lrStatePendingBit ||| lrStateActiveBit)) == 0)

def GicState.afterGuestEoi (g : GicState) (ichHcr : UInt64) (irq : Nat) : GicState :=
  let g1 := g.guestEoi irq
  let en := (ichHcr &&& ichHcrEnBit) != 0
  let eoiMaint := en && (ichHcr &&& ichHcrUieBit) != 0
  let lrEnpMaint := en && (ichHcr &&& ichHcrLrEnpieBit) != 0 && g1.listRegsEmpty
  let npMaint := en && (ichHcr &&& ichHcrNpieBit) != 0 && g1.pendingListIrq?.isNone
  let misr :=
    (if eoiMaint then ichMisrEoiBit else 0) |||
    (if lrEnpMaint then ichMisrLrEnpBit else 0) |||
    (if npMaint then ichMisrNpBit else 0)
  { g1 with maintenancePending := misr != 0, maintenanceMisr := misr }

def GicState.clearMaintenance (g : GicState) : GicState :=
  { g with maintenancePending := false, maintenanceMisr := 0 }

def GicState.itsEnabled (g : GicState) : Bool :=
  (g.itsCtlr &&& 1) != 0

def GicState.setItsEnabled (g : GicState) (enabled : Bool) : GicState :=
  { g with itsCtlr :=
      if enabled then g.itsCtlr ||| 1 else g.itsCtlr &&& ~~~1 }

private def removeNatAux (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if y == x then removeNatAux x ys else y :: removeNatAux x ys

private def removeItsDeviceMappingsAux (deviceId : Nat) :
    List ItsMapping → List ItsMapping
  | [] => []
  | m :: ms =>
      if m.deviceId == deviceId then removeItsDeviceMappingsAux deviceId ms
      else m :: removeItsDeviceMappingsAux deviceId ms

private def setCollectionAux (c : ItsCollection) : List ItsCollection → List ItsCollection
  | [] => [c]
  | x :: xs => if x.icid == c.icid then c :: xs else x :: setCollectionAux c xs

private def findCollectionAux (icid : Nat) : List ItsCollection → Option ItsCollection
  | [] => none
  | c :: cs => if c.icid == icid then some c else findCollectionAux icid cs

private def setVpeAux (v : ItsVpe) : List ItsVpe → List ItsVpe
  | [] => [v]
  | x :: xs => if x.vpeId == v.vpeId then v :: xs else x :: setVpeAux v xs

private def findVpeAux (vpeId : Nat) : List ItsVpe → Option ItsVpe
  | [] => none
  | v :: vs => if v.vpeId == vpeId then some v else findVpeAux vpeId vs

def GicState.mapIts (g : GicState) (deviceId eventId intid : Nat) : GicState :=
  let mapping : ItsMapping :=
    { deviceId := deviceId, eventId := eventId, intid := intid, icid := 0 }
  { g with itsMappings := setItsMappingAux mapping g.itsMappings }

def GicState.mapItsIcid (g : GicState) (deviceId eventId intid icid : Nat) : GicState :=
  let mapping : ItsMapping :=
    { deviceId := deviceId, eventId := eventId, intid := intid, icid := icid }
  { g with itsMappings := setItsMappingAux mapping g.itsMappings }

def GicState.mapItsVirtual (g : GicState) (deviceId eventId intid vpeId doorbell : Nat) :
    GicState :=
  let mapping : ItsMapping :=
    { deviceId := deviceId, eventId := eventId, intid := intid, icid := 0,
      virtual := true, vpeId := vpeId, doorbell := doorbell }
  { g with itsMappings := setItsMappingAux mapping g.itsMappings }

def GicState.itsTranslate (g : GicState) (deviceId eventId : Nat) :
    Option Nat × GicState :=
  if !g.itsEnabled then (none, g)
  else
    match findItsMappingAux deviceId eventId g.itsMappings with
    | none => (none, g)
    | some m => (some m.intid, g.raiseLpi m.intid)

def GicState.itsDoorbell (g : GicState) (deviceId eventId : Nat) : GicState :=
  (g.itsTranslate deviceId eventId).2

def GicState.itsMapping? (g : GicState) (deviceId eventId : Nat) :
    Option ItsMapping :=
  findItsMappingAux deviceId eventId g.itsMappings

def GicState.itsCollection? (g : GicState) (icid : Nat) : Option ItsCollection :=
  findCollectionAux icid g.itsCollections

def GicState.itsVpe? (g : GicState) (vpeId : Nat) : Option ItsVpe :=
  findVpeAux vpeId g.itsVpes

private def itsRecordError (g : GicState) : GicState :=
  { g with itsErrorCount := g.itsErrorCount + 1 }

def GicState.clearItsStall (g : GicState) : GicState :=
  { g with itsStalled := false }

def GicState.finishVptWriteback (g : GicState) : GicState :=
  { g with gicrVpendbaser := g.gicrVpendbaser &&& ~~~vptDirtyBit }

def GicState.applyItsCommand (g : GicState) : ItsCommand → GicState
  | .mapd deviceId =>
      if g.itsEnabled then
        if containsNat deviceId g.itsDevices then g
        else { g with itsDevices := deviceId :: g.itsDevices }
      else g
  | .mapdAt deviceId _ _ =>
      if g.itsEnabled then
        if containsNat deviceId g.itsDevices then g
        else { g with itsDevices := deviceId :: g.itsDevices }
      else g
  | .mapdInvalid deviceId _ _ =>
      if g.itsEnabled then
        { g with
            itsDevices := removeNatAux deviceId g.itsDevices,
            itsMappings := removeItsDeviceMappingsAux deviceId g.itsMappings }
      else g
  | .mapc icid rdbase =>
      if g.itsEnabled then
        { g with
            itsCollections :=
              setCollectionAux ({ icid := icid, rdbase := rdbase } : ItsCollection)
                g.itsCollections }
      else g
  | .mapcInvalid icid =>
      if g.itsEnabled then
        { g with itsCollections :=
            g.itsCollections.filter (fun c => c.icid != icid) }
      else g
  | .mapti deviceId eventId intid =>
      if g.itsEnabled && containsNat deviceId g.itsDevices && intid >= 8192 then
        g.mapIts deviceId eventId intid
      else g
  | .maptiIcid deviceId eventId intid icid =>
      if g.itsEnabled && containsNat deviceId g.itsDevices && intid >= 8192 then
        g.mapItsIcid deviceId eventId intid icid
      else g
  | .movi deviceId eventId newIcid =>
      if !g.itsEnabled then g
      else
        match findItsMappingAux deviceId eventId g.itsMappings with
        | none => g
        | some m => g.mapItsIcid deviceId eventId m.intid newIcid
  | .inv _ _ =>
      if g.itsEnabled then { g with itsInvalCount := g.itsInvalCount + 1 } else g
  | .discard deviceId eventId =>
      if !g.itsEnabled then g
      else
        match findItsMappingAux deviceId eventId g.itsMappings with
        | none => g
        | some m =>
            let g1 := { g with
              itsMappings := removeItsMappingAux deviceId eventId g.itsMappings }
            if m.virtual then g1.clearVlpiPending m.vpeId m.intid
            else g1.clearLpiPending m.intid
  | .clearLpi intid =>
      if g.itsEnabled then g.clearLpiPending intid else g
  | .clearLpiAt deviceId eventId =>
      if !g.itsEnabled then g
      else
        match findItsMappingAux deviceId eventId g.itsMappings with
        | none => g
        | some m =>
            if m.virtual then g.clearVlpiPending m.vpeId m.intid
            else g.clearLpiPending m.intid
  | .vmapp vpeId vptAddr sizeBits rdbase valid _ _ _ _ =>
      if !g.itsEnabled then g
      else if valid then
        let vpe : ItsVpe :=
          { vpeId := vpeId, vptAddr := UInt64.ofNat vptAddr,
            sizeBits := sizeBits, rdbase := rdbase }
        { g with itsVpes := setVpeAux vpe g.itsVpes }
      else
        { g with
            itsVpes := removeVpeAux vpeId g.itsVpes,
            vlpiEntries := removeVlpiByVpeAux vpeId g.vlpiEntries }
  | .vmapti deviceId eventId vpeId vintid doorbell =>
      if g.itsEnabled && containsNat deviceId g.itsDevices && vintid >= 8192 &&
          (findVpeAux vpeId g.itsVpes).isSome then
        g.mapItsVirtual deviceId eventId vintid vpeId doorbell
      else g
  | .vmovi deviceId eventId vpeId dbValid doorbell =>
      if !g.itsEnabled then g
      else
        match findItsMappingAux deviceId eventId g.itsMappings with
        | none => g
        | some m =>
            if !m.virtual then g
            else if (findVpeAux m.vpeId g.itsVpes).isNone ||
                (findVpeAux vpeId g.itsVpes).isNone then g
            else
              let newDoorbell := if dbValid then doorbell else m.doorbell
              let g1 := g.mapItsVirtual deviceId eventId m.intid vpeId newDoorbell
              g1.migrateVlpi m.vpeId vpeId m.intid
  | .vmovp vpeId rdbase _ _ _ _ =>
      if !g.itsEnabled then g
      else
        match findVpeAux vpeId g.itsVpes with
        | none => g
        | some vpe =>
            { g with itsVpes := setVpeAux { vpe with rdbase := rdbase } g.itsVpes }
  | .vinvall vpeId =>
      if g.itsEnabled && (findVpeAux vpeId g.itsVpes).isSome then
        { g with itsVInvCount := g.itsVInvCount + 1 }
      else g
  | .vsgi vpeId sgi priorityNibble group clear enable =>
      if !g.itsEnabled || (findVpeAux vpeId g.itsVpes).isNone then g
      else g.raiseVsgiConfigured vpeId sgi priorityNibble group clear enable
  | .int deviceId eventId =>
      if !g.itsEnabled then g
      else
        match findItsMappingAux deviceId eventId g.itsMappings with
        | none => g
        | some m =>
            if m.virtual then g.raiseVlpi m.vpeId m.intid
            else g.raiseLpi m.intid
  | .sync _ =>
      if g.itsEnabled then { g with itsSyncCount := g.itsSyncCount + 1 } else g
  | .invall _ =>
      if g.itsEnabled then { g with itsInvAllCount := g.itsInvAllCount + 1 } else g
  | .movall rdbase1 rdbase2 =>
      if !g.itsEnabled || rdbase1 == rdbase2 then g
      else
        { g with itsCollections :=
            g.itsCollections.map (fun c =>
              if c.rdbase == UInt64.ofNat rdbase1 then
                { c with rdbase := UInt64.ofNat rdbase2 }
              else c) }
  | .vmapi deviceId eventId vpeId doorbell =>
      if g.itsEnabled && containsNat deviceId g.itsDevices && eventId >= 8192 &&
          (findVpeAux vpeId g.itsVpes).isSome then
        g.mapItsVirtual deviceId eventId eventId vpeId doorbell
      else g

def itsCmdMapd : UInt64 := 0x08
def itsCmdMapc : UInt64 := 0x09
def itsCmdMapti : UInt64 := 0x0A
def itsCmdMovi : UInt64 := 0x01
def itsCmdInv : UInt64 := 0x0C
def itsCmdDiscard : UInt64 := 0x0F
def itsCmdClearLpi : UInt64 := 0x04
def itsCmdSync : UInt64 := 0x05
def itsCmdVmovi : UInt64 := 0x21
def itsCmdVmovp : UInt64 := 0x22
def itsCmdVsgi : UInt64 := 0x23
def itsCmdVmapp : UInt64 := 0x29
def itsCmdVmapti : UInt64 := 0x2A
def itsCmdVmapi : UInt64 := 0x2B
def itsCmdVinval : UInt64 := 0x2D
def itsCmdInt : UInt64 := 0x03
def itsCmdInvall : UInt64 := 0x0D
def itsCmdMovall : UInt64 := 0x0E

def itsAddr52Mask : UInt64 := 0x000FFFFFFFFFFFFF
def itsIttAddrMask : UInt64 := itsAddr52Mask &&& ~~~(0xFF : UInt64)
def itsDteIttMask : UInt64 := ((1 : UInt64) <<< 44) - 1
def itsL2AddrMask : UInt64 := ((1 : UInt64) <<< 51) - 1
def itsVteAddrMask : UInt64 := ((1 : UInt64) <<< 36) - 1
def itsVptAddrCmdMask : UInt64 := itsVteAddrMask <<< 16
def itsMapcTargetMask : UInt64 := (1 : UInt64) <<< 63

def encodeItsCommand (cmd : ItsCommand) : ItsCmdWords :=
  let dev (n : Nat) : UInt64 := (UInt64.ofNat n &&& 0xFFFFFFFF) <<< 32
  let low (n : Nat) : UInt64 := UInt64.ofNat n &&& 0xFFFFFFFF
  let high (n : Nat) : UInt64 := (UInt64.ofNat n &&& 0xFFFFFFFF) <<< 32
  let icidField (n : Nat) : UInt64 := UInt64.ofNat n &&& 0xFFFF
  let sizeField (eventBits : Nat) : UInt64 :=
    UInt64.ofNat ((eventBits - 1) % 32) &&& 0x1F
  let ittBits (ittAddr : Nat) : UInt64 :=
    UInt64.ofNat ittAddr &&& itsIttAddrMask
  let validBit : UInt64 := (1 : UInt64) <<< 63
  match cmd with
  | .mapd deviceId =>
      { w0 := itsCmdMapd ||| dev deviceId, w1 := sizeField 1,
        w2 := validBit, w3 := 0 }
  | .mapdAt deviceId ittAddr eventBits =>
      { w0 := itsCmdMapd ||| dev deviceId, w1 := sizeField eventBits,
        w2 := ittBits ittAddr ||| validBit, w3 := 0 }
  | .mapdInvalid deviceId ittAddr eventBits =>
      { w0 := itsCmdMapd ||| dev deviceId, w1 := sizeField eventBits,
        w2 := ittBits ittAddr, w3 := 0 }
  | .mapc icid rdbase =>
      { w0 := itsCmdMapc, w1 := 0,
        w2 := ((rdbase &&& 0xFFFF) <<< 16) ||| icidField icid ||| validBit,
        w3 := 0 }
  | .mapcInvalid icid =>
      { w0 := itsCmdMapc, w1 := 0, w2 := icidField icid, w3 := 0 }
  | .mapti deviceId eventId intid =>
      { w0 := itsCmdMapti ||| dev deviceId,
        w1 := low eventId ||| high intid, w2 := 0, w3 := 0 }
  | .maptiIcid deviceId eventId intid icid =>
      { w0 := itsCmdMapti ||| dev deviceId,
        w1 := low eventId ||| high intid, w2 := icidField icid, w3 := 0 }
  | .movi deviceId eventId newIcid =>
      { w0 := itsCmdMovi ||| dev deviceId, w1 := low eventId,
        w2 := icidField newIcid, w3 := 0 }
  | .inv deviceId eventId =>
      { w0 := itsCmdInv ||| dev deviceId, w1 := low eventId, w2 := 0, w3 := 0 }
  | .discard deviceId eventId =>
      { w0 := itsCmdDiscard ||| dev deviceId, w1 := low eventId, w2 := 0, w3 := 0 }
  | .clearLpi intid =>
      { w0 := itsCmdClearLpi, w1 := low intid, w2 := 0, w3 := 0 }
  | .clearLpiAt deviceId eventId =>
      { w0 := itsCmdClearLpi ||| dev deviceId, w1 := low eventId, w2 := 0, w3 := 0 }
  | .vmapp vpeId vptAddr sizeBits rdbase valid alloc ptz vconfAddr defaultDoorbell =>
      { w0 := itsCmdVmapp |||
          (UInt64.ofNat vconfAddr &&& itsVptAddrCmdMask) |||
          (if alloc then (1 : UInt64) <<< 8 else (0 : UInt64)) |||
          (if ptz then (1 : UInt64) <<< 9 else (0 : UInt64)),
        w1 := low defaultDoorbell |||
          ((UInt64.ofNat vpeId &&& (0xFFFF : UInt64)) <<< 32),
        w2 := ((UInt64.ofNat rdbase &&& (0xFFFF : UInt64)) <<< 16) |||
          (if valid then validBit else (0 : UInt64)),
        w3 := (UInt64.ofNat ((sizeBits - 1) % 256) &&& (0xFF : UInt64)) |||
          (UInt64.ofNat vptAddr &&& itsVptAddrCmdMask) }
  | .vmapti deviceId eventId vpeId vintid doorbell =>
      { w0 := itsCmdVmapti ||| dev deviceId,
        w1 := low eventId |||
          ((UInt64.ofNat vpeId &&& (0xFFFF : UInt64)) <<< 32),
        w2 := low vintid ||| high doorbell, w3 := 0 }
  | .vmovi deviceId eventId vpeId dbValid doorbell =>
      { w0 := itsCmdVmovi ||| dev deviceId,
        w1 := low eventId |||
          ((UInt64.ofNat vpeId &&& (0xFFFF : UInt64)) <<< 32),
        w2 := (if dbValid then (1 : UInt64) else (0 : UInt64)) ||| high doorbell,
        w3 := 0 }
  | .vmovp vpeId rdbase seqNum itsList db defaultDoorbell =>
      { w0 := itsCmdVmovp |||
          ((UInt64.ofNat seqNum &&& (0xFFFF : UInt64)) <<< 32),
        w1 := (UInt64.ofNat itsList &&& (0xFFFF : UInt64)) |||
          ((UInt64.ofNat vpeId &&& (0xFFFF : UInt64)) <<< 32),
        w2 := ((UInt64.ofNat rdbase &&& (0xFFFF : UInt64)) <<< 16) |||
          (if db then validBit else (0 : UInt64)),
        w3 := low defaultDoorbell }
  | .vinvall vpeId =>
      { w0 := itsCmdVinval,
        w1 := (UInt64.ofNat vpeId &&& (0xFFFF : UInt64)) <<< 32,
        w2 := 0, w3 := 0 }
  | .vsgi vpeId sgi priorityNibble group clear enable =>
      { w0 := itsCmdVsgi ||| ((UInt64.ofNat sgi &&& (0xF : UInt64)) <<< 32) |||
          ((UInt64.ofNat priorityNibble &&& (0xF : UInt64)) <<< 20) |||
          (if group then (1 : UInt64) <<< 10 else (0 : UInt64)) |||
          (if clear then (1 : UInt64) <<< 9 else (0 : UInt64)) |||
          (if enable then (1 : UInt64) <<< 8 else (0 : UInt64)),
        w1 := (UInt64.ofNat vpeId &&& (0xFFFF : UInt64)) <<< 32, w2 := 0, w3 := 0 }
  | .int deviceId eventId =>
      { w0 := itsCmdInt ||| dev deviceId, w1 := low eventId, w2 := 0, w3 := 0 }
  | .sync rdbase =>
      { w0 := itsCmdSync, w1 := 0,
        w2 := (UInt64.ofNat rdbase &&& (0xFFFF : UInt64)) <<< 16, w3 := 0 }
  | .invall icid =>
      { w0 := itsCmdInvall, w1 := 0, w2 := icidField icid, w3 := 0 }
  | .movall rdbase1 rdbase2 =>
      { w0 := itsCmdMovall, w1 := 0,
        w2 := (UInt64.ofNat rdbase1 &&& (0xFFFF : UInt64)) <<< 16,
        w3 := (UInt64.ofNat rdbase2 &&& (0xFFFF : UInt64)) <<< 16 }
  | .vmapi deviceId eventId vpeId doorbell =>
      { w0 := itsCmdVmapi ||| dev deviceId,
        w1 := low eventId ||| ((UInt64.ofNat vpeId &&& (0xFFFF : UInt64)) <<< 32),
        w2 := high doorbell, w3 := 0 }

def decodeItsCommand (w0 w1 w2 w3 : UInt64) : Option ItsCommand :=
  let op := w0 &&& 0xFF
  let dev := ((w0 >>> 32) &&& 0xFFFFFFFF).toNat
  let ev := (w1 &&& 0xFFFFFFFF).toNat
  let pintid := ((w1 >>> 32) &&& 0xFFFFFFFF).toNat
  let icid := (w2 &&& 0xFFFF).toNat
  if op == itsCmdMapd then
    let size := (w1 &&& 0x1F).toNat
    let ittAddr := (w2 &&& itsIttAddrMask).toNat
    let eventBits := size + 1
    let valid := ((w2 >>> 63) &&& 1) != 0
    if valid then some (.mapdAt dev ittAddr eventBits)
    else some (.mapdInvalid dev ittAddr eventBits)
  else if op == itsCmdMapc then
    let valid := ((w2 >>> 63) &&& 1) != 0
    if valid then
      let rdbase : UInt64 := (w2 >>> 16) &&& 0xFFFF
      some (.mapc icid rdbase)
    else some (.mapcInvalid icid)
  else if op == itsCmdMapti then
    if icid == 0 then some (.mapti dev ev pintid)
    else some (.maptiIcid dev ev pintid icid)
  else if op == itsCmdMovi then
    some (.movi dev ev icid)
  else if op == itsCmdInv then
    some (.inv dev ev)
  else if op == itsCmdDiscard then
    some (.discard dev ev)
  else if op == itsCmdClearLpi then
    some (.clearLpiAt dev ev)
  else if op == itsCmdVmapp then
    let vpeId := ((w1 >>> 32) &&& 0xFFFF).toNat
    let vptAddr := ((((w3 >>> 16) &&& itsVteAddrMask) <<< 16)).toNat
    let sizeBits := ((w3 &&& 0xFF).toNat) + 1
    let rdbase := ((w2 >>> 16) &&& 0xFFFF).toNat
    let valid := ((w2 >>> 63) &&& 1) != 0
    let alloc := ((w0 >>> 8) &&& 1) != 0
    let ptz := ((w0 >>> 9) &&& 1) != 0
    let vconfAddr := ((((w0 >>> 16) &&& itsVteAddrMask) <<< 16)).toNat
    let defaultDoorbell := (w1 &&& 0xFFFFFFFF).toNat
    some (.vmapp vpeId vptAddr sizeBits rdbase valid alloc ptz vconfAddr defaultDoorbell)
  else if op == itsCmdVmapti then
    let vpeId := ((w1 >>> 32) &&& 0xFFFF).toNat
    let vintid := (w2 &&& 0xFFFFFFFF).toNat
    let doorbell := ((w2 >>> 32) &&& 0xFFFFFFFF).toNat
    some (.vmapti dev ev vpeId vintid doorbell)
  else if op == itsCmdVmovi then
    let vpeId := ((w1 >>> 32) &&& 0xFFFF).toNat
    let dbValid := ((w2 &&& 1) != 0)
    let doorbell := ((w2 >>> 32) &&& 0xFFFFFFFF).toNat
    some (.vmovi dev ev vpeId dbValid doorbell)
  else if op == itsCmdVmovp then
    let seqNum := ((w0 >>> 32) &&& 0xFFFF).toNat
    let itsList := (w1 &&& 0xFFFF).toNat
    let vpeId := ((w1 >>> 32) &&& 0xFFFF).toNat
    let rdbase := ((w2 >>> 16) &&& 0xFFFF).toNat
    let db := ((w2 >>> 63) &&& 1) != 0
    let defaultDoorbell := (w3 &&& 0xFFFFFFFF).toNat
    some (.vmovp vpeId rdbase seqNum itsList db defaultDoorbell)
  else if op == itsCmdVinval then
    let vpeId := ((w1 >>> 32) &&& 0xFFFF).toNat
    some (.vinvall vpeId)
  else if op == itsCmdVsgi then
    let vpeId := ((w1 >>> 32) &&& 0xFFFF).toNat
    let sgi := ((w0 >>> 32) &&& 0xF).toNat
    let priorityNibble := ((w0 >>> 20) &&& 0xF).toNat
    let group := ((w0 >>> 10) &&& 1) != 0
    let clear := ((w0 >>> 9) &&& 1) != 0
    let enable := ((w0 >>> 8) &&& 1) != 0
    some (.vsgi vpeId sgi priorityNibble group clear enable)
  else if op == itsCmdInt then
    some (.int dev ev)
  else if op == itsCmdSync then
    let rdbase := ((w2 >>> 16) &&& 0xFFFF).toNat
    some (.sync rdbase)
  else if op == itsCmdInvall then
    some (.invall icid)
  else if op == itsCmdMovall then
    let rdbase1 := ((w2 >>> 16) &&& 0xFFFF).toNat
    let rdbase2 := ((w3 >>> 16) &&& 0xFFFF).toNat
    some (.movall rdbase1 rdbase2)
  else if op == itsCmdVmapi then
    let vpeId := ((w1 >>> 32) &&& 0xFFFF).toNat
    let doorbell := ((w2 >>> 32) &&& 0xFFFFFFFF).toNat
    some (.vmapi dev ev vpeId doorbell)
  else
    let _ := w3
    none

def writeItsCommand (mem : Memory) (addr : UInt64) (cmd : ItsCommand) : Memory :=
  let p := encodeItsCommand cmd
  (((mem.write64 addr p.w0).write64 (addr + 8) p.w1).write64 (addr + 16) p.w2).write64
    (addr + 24) p.w3

def readItsCommand (mem : Memory) (addr : UInt64) : Option ItsCommand :=
  decodeItsCommand (mem.read64 addr) (mem.read64 (addr + 8)) (mem.read64 (addr + 16))
    (mem.read64 (addr + 24))

def itsBaserType (b : UInt64) : UInt64 :=
  (b >>> 56) &&& 7

def itsBaserIndirect (b : UInt64) : Bool :=
  (b &&& ((1 : UInt64) <<< 62)) != 0

def itsBaserValid (b : UInt64) : Bool :=
  (b &&& ((1 : UInt64) <<< 63)) != 0

def itsBaserEntryBytes (b : UInt64) : Nat :=
  ((b >>> 48) &&& 0x1F).toNat + 1

def itsBaserPageBytes (b : UInt64) : Nat :=
  match ((b >>> 8) &&& 3).toNat with
  | 1 => 16384
  | 2 => 65536
  | _ => 4096

def itsBaserPages (b : UInt64) : Nat :=
  ((b &&& 0xFF).toNat) + 1

def itsBaserBase (b : UInt64) : UInt64 :=
  let ps := itsBaserPageBytes b
  if ps == 65536 then
    (((b >>> 16) &&& 0xFFFFFFFF) <<< 16) |||
      (((b >>> 12) &&& 0xF) <<< 48)
  else
    b &&& (0x0000FFFFFFFFF000 : UInt64)

def itsBaserMaxEntries (b : UInt64) : Nat :=
  itsBaserPages b * itsBaserPageBytes b / itsBaserEntryBytes b

def itsBaserEntryAddr? (baser : UInt64) (mem : Memory) (index : Nat) :
    Option UInt64 :=
  if !itsBaserValid baser then none
  else
    let pageBytes := itsBaserPageBytes baser
    let entryBytes := itsBaserEntryBytes baser
    if itsBaserIndirect baser then
      let l1EntriesPerPage := pageBytes / 8
      let l1Index := index / l1EntriesPerPage
      let l2Index := index % (pageBytes / entryBytes)
      if l1Index >= itsBaserPages baser * l1EntriesPerPage then none
      else
        let l1Addr := itsBaserBase baser + UInt64.ofNat (l1Index * 8)
        let l1 := mem.read64 l1Addr
        if ((l1 >>> 63) &&& 1) == 0 then none
        else some ((l1 &&& itsL2AddrMask) +
          UInt64.ofNat (l2Index * entryBytes))
    else
      if index >= itsBaserMaxEntries baser then none
      else some (itsBaserBase baser + UInt64.ofNat (index * entryBytes))

def itsDteWord (ittAddr : UInt64) (eventBits : Nat) : UInt64 :=
  (((ittAddr >>> 8) &&& itsDteIttMask) <<< 6) |||
    (UInt64.ofNat ((eventBits - 1) % 32) <<< 1) ||| 1

def itsDteParse (w : UInt64) : Option (UInt64 × Nat) :=
  if (w &&& 1) == 0 then none
  else
    let ittAddr := (((w >>> 6) &&& itsDteIttMask) <<< 8)
    let eventBits := (((w >>> 1) &&& 0x1F).toNat) + 1
    some (ittAddr, eventBits)

def itsCteWord (rdbase : UInt64) : UInt64 :=
  ((rdbase &&& 0xFFFF) <<< 1) ||| 1

def itsCteParse (w : UInt64) : Option UInt64 :=
  if (w &&& 1) == 0 then none
  else some ((w >>> 1) &&& 0xFFFF)

def itsVteWord (vptAddr : UInt64) (sizeBits : Nat) (rdbase : UInt64) : UInt64 :=
  (((vptAddr >>> 16) &&& itsVteAddrMask) <<< 6) |||
    (UInt64.ofNat ((sizeBits - 1) % 32) <<< 1) |||
    ((rdbase &&& 0xFFFF) <<< 42) ||| 1

def itsVteParse (w : UInt64) : Option (UInt64 × Nat × UInt64) :=
  if (w &&& 1) == 0 then none
  else
    let vptAddr := (((w >>> 6) &&& itsVteAddrMask) <<< 16)
    let sizeBits := (((w >>> 1) &&& 0x1F).toNat) + 1
    let rdbase := (w >>> 42) &&& 0xFFFF
    some (vptAddr, sizeBits, rdbase)

def GicState.itsDeviceEntryAddr? (g : GicState) (mem : Memory)
    (deviceId : Nat) : Option UInt64 :=
  if itsBaserType g.itsDeviceBaser != 1 then none
  else itsBaserEntryAddr? g.itsDeviceBaser mem deviceId

def GicState.itsReadDeviceEntry (g : GicState) (mem : Memory)
    (deviceId : Nat) : Option (UInt64 × Nat) :=
  match g.itsDeviceEntryAddr? mem deviceId with
  | none => none
  | some addr => itsDteParse (mem.read64 addr)

def GicState.itsWriteDeviceEntry (g : GicState) (mem : Memory) (deviceId : Nat)
    (ittAddr : UInt64) (eventBits : Nat) : Option Memory :=
  match g.itsDeviceEntryAddr? mem deviceId with
  | none => none
  | some addr => some (mem.write64 addr (itsDteWord ittAddr eventBits))

def GicState.itsCollectionEntryAddr? (g : GicState) (mem : Memory)
    (icid : Nat) : Option UInt64 :=
  if itsBaserType g.itsCollectionBaser != 4 then none
  else itsBaserEntryAddr? g.itsCollectionBaser mem icid

def GicState.itsReadCollection (g : GicState) (mem : Memory)
    (icid : Nat) : Option UInt64 :=
  match g.itsCollectionEntryAddr? mem icid with
  | none => none
  | some addr => itsCteParse (mem.read64 addr)

def GicState.itsWriteCollection (g : GicState) (mem : Memory)
    (icid : Nat) (rdbase : UInt64) : Option Memory :=
  match g.itsCollectionEntryAddr? mem icid with
  | none => none
  | some addr => some (mem.write64 addr (itsCteWord rdbase))

def GicState.itsVpeEntryAddr? (g : GicState) (mem : Memory)
    (vpeId : Nat) : Option UInt64 :=
  if itsBaserType g.itsVpeBaser != 2 then none
  else itsBaserEntryAddr? g.itsVpeBaser mem vpeId

def GicState.itsReadVpe (g : GicState) (mem : Memory)
    (vpeId : Nat) : Option (UInt64 × Nat × UInt64) :=
  match g.itsVpeEntryAddr? mem vpeId with
  | none => none
  | some addr => itsVteParse (mem.read64 addr)

def GicState.itsWriteVpe (g : GicState) (mem : Memory)
    (vpeId : Nat) (vptAddr : UInt64) (sizeBits : Nat)
    (rdbase : UInt64 := 0) : Option Memory :=
  match g.itsVpeEntryAddr? mem vpeId with
  | none => none
  | some addr => some (mem.write64 addr (itsVteWord vptAddr sizeBits rdbase))

def itsItePhysicalWord (intid icid : Nat) : UInt64 :=
  ((UInt64.ofNat intid &&& 0xFFFFFF) <<< 2) ||| (3 : UInt64) |||
    ((UInt64.ofNat icid &&& 0xFFFF) <<< 32)

def GicState.itsWriteIttEntryFull (g : GicState) (mem : Memory)
    (deviceId eventId intid icid : Nat) : Option Memory :=
  match g.itsReadDeviceEntry mem deviceId with
  | none => none
  | some (ittAddr, eventBits) =>
      if eventId >= (1 <<< eventBits) then none
      else
        let addr := ittAddr + UInt64.ofNat (eventId * 12)
        some ((mem.write64 addr (itsItePhysicalWord intid icid)).write32
          (addr + 8) 0x3FF)

def GicState.itsWriteIttEntry (g : GicState) (mem : Memory)
    (deviceId eventId intid : Nat) : Option Memory :=
  g.itsWriteIttEntryFull mem deviceId eventId intid 0

def itsIteVirtualWord (vintid vpeId : Nat) : UInt64 :=
  ((UInt64.ofNat vpeId &&& 0xFFFF) <<< 48) |||
    ((UInt64.ofNat vintid &&& 0xFFFFFF) <<< 2) ||| 1

def GicState.itsWriteIttEntryVirtualFull (g : GicState) (mem : Memory)
    (deviceId eventId vintid vpeId doorbell : Nat) : Option Memory :=
  match g.itsReadDeviceEntry mem deviceId with
  | none => none
  | some (ittAddr, eventBits) =>
      if eventId >= (1 <<< eventBits) then none
      else
        let addr := ittAddr + UInt64.ofNat (eventId * 12)
        some ((mem.write64 addr (itsIteVirtualWord vintid vpeId)).write32
          (addr + 8) (UInt32.ofNat (doorbell &&& 0xFFFFFF)))

def GicState.itsReadIttEntryInfo (g : GicState) (mem : Memory)
    (deviceId eventId : Nat) : Option ItsIteInfo :=
  match g.itsReadDeviceEntry mem deviceId with
  | none => none
  | some (ittAddr, eventBits) =>
      if eventId >= (1 <<< eventBits) then none
      else
        let addr := ittAddr + UInt64.ofNat (eventId * 12)
        let lower := mem.read64 addr
        if (lower &&& 1) == 0 then none
        else
          let upper := (mem.read32 (addr + 8)).toUInt64
          some { intid := ((lower >>> 2) &&& 0xFFFFFF).toNat,
                 icid := ((lower >>> 32) &&& 0xFFFF).toNat,
                 vpeId := ((lower >>> 48) &&& 0xFFFF).toNat,
                 virtual := ((lower >>> 1) &&& 1) == 0,
                 doorbell := (upper &&& 0xFFFFFF).toNat }

def GicState.itsReadIttEntryFull (g : GicState) (mem : Memory)
    (deviceId eventId : Nat) : Option (Nat × Nat) :=
  match g.itsReadDeviceEntry mem deviceId with
  | none => none
  | some (ittAddr, eventBits) =>
      if eventId >= (1 <<< eventBits) then none
      else
        let word := mem.read64 (ittAddr + UInt64.ofNat (eventId * 12))
        if (word &&& 1) == 0 || ((word >>> 1) &&& 1) == 0 then none
        else some (((word >>> 2) &&& 0xFFFFFF).toNat,
          ((word >>> 32) &&& 0xFFFF).toNat)

def GicState.itsReadIttEntry (g : GicState) (mem : Memory)
    (deviceId eventId : Nat) : Option Nat :=
  (g.itsReadIttEntryFull mem deviceId eventId).map Prod.fst

def GicState.itsClearIttEntry (g : GicState) (mem : Memory)
    (deviceId eventId : Nat) : Option Memory :=
  match g.itsReadDeviceEntry mem deviceId with
  | none => none
  | some (ittAddr, eventBits) =>
      if eventId >= (1 <<< eventBits) then none
      else
        let addr := ittAddr + UInt64.ofNat (eventId * 12)
        some ((mem.write64 addr 0).write32 (addr + 8) 0)

def GicState.itsMemoryLookup (g : GicState) (mem : Memory)
    (deviceId eventId : Nat) : Option Nat :=
  g.itsReadIttEntry mem deviceId eventId

def GicState.itsMemoryLookupFull (g : GicState) (mem : Memory)
    (deviceId eventId : Nat) : Option (Nat × Nat) :=
  g.itsReadIttEntryFull mem deviceId eventId

def GicState.itsMemoryLookupVirtual (g : GicState) (mem : Memory)
    (deviceId eventId : Nat) : Option (Nat × Nat × Nat) :=
  match g.itsReadIttEntryInfo mem deviceId eventId with
  | some ite => if ite.virtual then some (ite.intid, ite.vpeId, ite.doorbell) else none
  | none => none

def lpiConfigByte (e : LpiEntry) : UInt8 :=
  (e.priority &&& (0xFC : UInt8)) |||
    (if e.nmi then (2 : UInt8) else 0) |||
    (if e.enabled then (1 : UInt8) else 0)

private def lpiTableBase (baser : UInt64) : UInt64 :=
  baser &&& ~~~(0xFFF : UInt64)

private def setMemoryBit (m : Memory) (addr : UInt64) (bit : Nat) (v : Bool) : Memory :=
  let b := m.read8 addr
  let mask : UInt8 := UInt8.ofNat (1 <<< (bit % 8))
  let b' : UInt8 := if v then b ||| mask else b &&& ~~~mask
  m.write8 addr b'

def GicState.lpiPendingTableAddr (g : GicState) (intid : Nat) : UInt64 :=
  lpiTableBase g.gicrPendbaser + UInt64.ofNat ((intid - 8192) / 8)

private def clearPendingMemoryBit (g : GicState) (mem : Memory) (intid : Nat) : Memory :=
  if intid < 8192 || g.gicrPendbaser == 0 then mem
  else
    let off := intid - 8192
    setMemoryBit mem (lpiTableBase g.gicrPendbaser + UInt64.ofNat (off / 8))
      (off % 8) false

def vpropAddrMask : UInt64 := (((1 : UInt64) <<< 40) - 1) <<< 12
def vpendAddrMask : UInt64 := (((1 : UInt64) <<< 36) - 1) <<< 16

def GicState.vpropIdBits (g : GicState) : Nat :=
  (g.gicrVpropbaser &&& (0x1F : UInt64)).toNat

def GicState.vlpiConfigBase (g : GicState) : UInt64 :=
  g.gicrVpropbaser &&& vpropAddrMask

def vlpiConfigByte (e : VlpiEntry) : UInt8 :=
  (e.priority &&& (0xFC : UInt8)) |||
    (if e.nmi then (2 : UInt8) else 0) |||
    (if e.enabled then (1 : UInt8) else 0)

def GicState.vlpiConfigTableAddr (g : GicState) (intid : Nat) : UInt64 :=
  g.vlpiConfigBase + UInt64.ofNat (intid - 8192)

def GicState.loadVlpiConfig (g : GicState) (mem : Memory) (vpeId intid : Nat) :
    GicState :=
  if intid < 8192 then g
  else
    let b := mem.read8 (g.vlpiConfigTableAddr intid)
    { g with
        vlpiEntries :=
          updateVlpiAux vpeId intid
            (fun e : VlpiEntry => { e with
              enabled := (b &&& (1 : UInt8)) != 0,
              priority := b &&& (0xFC : UInt8),
              nmi := (b &&& (2 : UInt8)) != 0 })
            g.vlpiEntries }

def GicState.writeVlpiConfigTable (g : GicState) (mem : Memory) : Memory :=
  if g.gicrVpropbaser == 0 then mem
  else
    let base := g.vlpiConfigBase
    let rec go (m : Memory) : List VlpiEntry → Memory
      | [] => m
      | e :: es =>
          if e.intid >= 8192 then
            go (m.write8 (base + UInt64.ofNat (e.intid - 8192)) (vlpiConfigByte e)) es
          else go m es
    go mem g.vlpiEntries

def GicState.vlpiPendingBase (g : GicState) : UInt64 :=
  g.gicrVpendbaser &&& vpendAddrMask

def GicState.vlpiPendingTableAddr (g : GicState) (intid : Nat) : UInt64 :=
  g.vlpiPendingBase + UInt64.ofNat ((intid - 8192) / 8)

def GicState.loadVlpiPending (g : GicState) (mem : Memory) (vpeId intid : Nat) :
    GicState :=
  if intid < 8192 then g
  else
    let b := (mem.read8 (g.vlpiPendingTableAddr intid)).toUInt64
    let pending := ((b >>> UInt64.ofNat ((intid - 8192) % 8)) &&& 1) != 0
    { g with
        vlpiEntries :=
          updateVlpiAux vpeId intid (fun e => { e with pending := pending })
            g.vlpiEntries }

def GicState.writeVlpiPendingTable (g : GicState) (mem : Memory) : Memory :=
  if g.gicrVpendbaser == 0 then mem
  else
    let base := g.vlpiPendingBase
    let rec go (m : Memory) : List VlpiEntry → Memory
      | [] => m
      | e :: es =>
          if e.intid >= 8192 then
            let off := e.intid - 8192
            go (setMemoryBit m (base + UInt64.ofNat (off / 8)) (off % 8) e.pending) es
          else go m es
    go mem g.vlpiEntries

def GicState.scheduleVpe (g : GicState) (vpeId : Nat) : GicState :=
  match findVpeAux vpeId g.itsVpes with
  | none => g
  | some vpe =>
      { g with
          gicrVpendbaser := (vpe.vptAddr &&& vpendAddrMask) ||| vpendValidBit |||
            (if vptHasPending g then vptPendingLastBit else 0),
          runningVpe := vpeId, vpeActive := true }

def GicState.descheduleVpe (g : GicState) : GicState :=
  let base := g.gicrVpendbaser
  let idai := if (base &&& vptDirtyBit) != 0 then vptIdaiBit else 0
  { g with gicrVpendbaser := (base &&& ~~~vpendValidBit) ||| idai,
           vpeActive := false }

private def updateRunningVpeVpt (g : GicState) (vpeId : Nat) (vptAddr : UInt64) : GicState :=
  if g.vpeActive && g.runningVpe == vpeId then
    { g with gicrVpendbaser := (vptAddr &&& vpendAddrMask) ||| vpendValidBit }
  else g

private def migrateVlpiPendingMem (mem : Memory) (oldVpt newVpt : UInt64)
    (intid : Nat) : Memory :=
  if intid < 8192 || oldVpt == newVpt then mem
  else
    let off := intid - 8192
    let oldAddr := oldVpt + UInt64.ofNat (off / 8)
    let newAddr := newVpt + UInt64.ofNat (off / 8)
    let bit := off % 8
    let b := (mem.read8 oldAddr).toUInt64
    let pending := ((b >>> UInt64.ofNat bit) &&& 1) != 0
    let mem1 := setMemoryBit mem oldAddr bit false
    setMemoryBit mem1 newAddr bit pending

private def applyItsMaptiMem (g : GicState) (mem : Memory)
    (deviceId eventId intid icid : Nat) : Memory × GicState :=
  if g.itsEnabled && intid >= 8192 then
    let collectionOk :=
      if itsBaserType g.itsCollectionBaser == 4 then
        (g.itsReadCollection mem icid).isSome
      else true
    if !collectionOk then (mem, itsRecordError g)
    else
      match g.itsWriteIttEntryFull mem deviceId eventId intid icid with
      | some mem' =>
          let g1 :=
            if containsNat deviceId g.itsDevices then
              g.mapItsIcid deviceId eventId intid icid
            else g
          (mem', g1)
      | none =>
          if itsBaserType g.itsDeviceBaser == 0 then
            (mem, g.applyItsCommand (.maptiIcid deviceId eventId intid icid))
          else (mem, itsRecordError g)
  else (mem, if g.itsEnabled then itsRecordError g else g)

private def applyItsMoviMem (g : GicState) (mem : Memory)
    (deviceId eventId newIcid : Nat) : Memory × GicState :=
  match g.itsMemoryLookupFull mem deviceId eventId with
  | some (oldId, oldIcid) =>
      if g.itsEnabled then
        let collectionOk :=
          if itsBaserType g.itsCollectionBaser == 4 then
            (g.itsReadCollection mem oldIcid).isSome &&
              (g.itsReadCollection mem newIcid).isSome
          else true
        if !collectionOk then (mem, itsRecordError g)
        else
          match g.itsWriteIttEntryFull mem deviceId eventId oldId newIcid with
          | some mem' =>
              let g1 :=
                if containsNat deviceId g.itsDevices then
                  g.mapItsIcid deviceId eventId oldId newIcid
                else g
              (mem', g1)
          | none =>
              if itsBaserType g.itsDeviceBaser == 0 then
                (mem, itsRecordError g)
              else (mem, itsRecordError g)
      else (mem, if g.itsEnabled then itsRecordError g else g)
  | none => (mem, g.applyItsCommand (.movi deviceId eventId newIcid))

def GicState.applyItsCommandMem (g : GicState) (mem : Memory) :
    ItsCommand → Memory × GicState
  | .mapdAt deviceId ittAddr eventBits =>
      if g.itsEnabled then
        match g.itsWriteDeviceEntry mem deviceId (UInt64.ofNat ittAddr) eventBits with
        | some mem' =>
            let g1 :=
              if containsNat deviceId g.itsDevices then g
              else { g with itsDevices := deviceId :: g.itsDevices }
            (mem', g1)
        | none =>
            if itsBaserType g.itsDeviceBaser == 0 then
              (mem, g.applyItsCommand (.mapdAt deviceId ittAddr eventBits))
            else (mem, itsRecordError g)
      else (mem, g)
  | .mapdInvalid deviceId _ _ =>
      if g.itsEnabled then
        let g1 := { g with
          itsDevices := removeNatAux deviceId g.itsDevices,
          itsMappings := removeItsDeviceMappingsAux deviceId g.itsMappings }
        match g.itsDeviceEntryAddr? mem deviceId with
        | some addr => (mem.write64 addr 0, g1)
        | none => (mem, g1)
      else (mem, g)
  | .mapd deviceId => (mem, g.applyItsCommand (.mapd deviceId))
  | .mapc icid rdbase =>
      if g.itsEnabled then
        match g.itsWriteCollection mem icid rdbase with
        | some mem' => (mem', g.applyItsCommand (.mapc icid rdbase))
        | none => (mem, itsRecordError g)
      else (mem, g)
  | .mapcInvalid icid =>
      if g.itsEnabled then
        match g.itsCollectionEntryAddr? mem icid with
        | some addr => (mem.write64 addr 0, g.applyItsCommand (.mapcInvalid icid))
        | none => (mem, g.applyItsCommand (.mapcInvalid icid))
      else (mem, g)
  | .mapti deviceId eventId intid =>
      applyItsMaptiMem g mem deviceId eventId intid 0
  | .maptiIcid deviceId eventId intid icid =>
      applyItsMaptiMem g mem deviceId eventId intid icid
  | .movi deviceId eventId newIcid =>
      applyItsMoviMem g mem deviceId eventId newIcid
  | .vmapp vpeId vptAddr sizeBits rdbase valid alloc ptz vconfAddr defaultDoorbell =>
      if g.itsEnabled && sizeBits >= 1 && sizeBits <= 32 then
        if valid then
          match g.itsWriteVpe mem vpeId (UInt64.ofNat vptAddr) sizeBits
              (UInt64.ofNat rdbase) with
          | some mem' =>
              let g1 := g.applyItsCommand (.vmapp vpeId vptAddr sizeBits rdbase valid
                alloc ptz vconfAddr defaultDoorbell)
              (mem', updateRunningVpeVpt g1 vpeId (UInt64.ofNat vptAddr))
          | none => (mem, itsRecordError g)
        else
          let mem' :=
            match g.itsVpeEntryAddr? mem vpeId with
            | some addr => mem.write64 addr 0
            | none => mem
          let g1 := g.applyItsCommand (.vmapp vpeId vptAddr sizeBits rdbase valid
            alloc ptz vconfAddr defaultDoorbell)
          let g2 := if g.vpeActive && g.runningVpe == vpeId then g1.descheduleVpe else g1
          (mem', g2)
      else (mem, if g.itsEnabled then itsRecordError g else g)
  | .vmapti deviceId eventId vpeId vintid doorbell =>
      if g.itsEnabled && vintid >= 8192 && (doorbell == 1023 || doorbell >= 8192) then
        match g.itsReadVpe mem vpeId with
        | none => (mem, itsRecordError g)
        | some _ =>
            match g.itsWriteIttEntryVirtualFull mem deviceId eventId vintid vpeId doorbell with
            | some mem' =>
                let g1 :=
                  if containsNat deviceId g.itsDevices then
                    g.mapItsVirtual deviceId eventId vintid vpeId doorbell
                  else g
                (mem', g1)
            | none => (mem, itsRecordError g)
      else (mem, if g.itsEnabled then itsRecordError g else g)
  | .vmapi deviceId eventId vpeId doorbell =>
      if g.itsEnabled && eventId >= 8192 && (doorbell == 1023 || doorbell >= 8192) then
        match g.itsReadVpe mem vpeId with
        | none => (mem, itsRecordError g)
        | some _ =>
            match g.itsWriteIttEntryVirtualFull mem deviceId eventId eventId vpeId doorbell with
            | some mem' =>
                let g1 :=
                  if containsNat deviceId g.itsDevices then
                    g.mapItsVirtual deviceId eventId eventId vpeId doorbell
                  else g
                (mem', g1)
            | none => (mem, itsRecordError g)
      else (mem, if g.itsEnabled then itsRecordError g else g)
  | .vmovi deviceId eventId vpeId dbValid doorbell =>
      if !g.itsEnabled then (mem, g)
      else if dbValid && !(doorbell == 1023 || doorbell >= 8192) then (mem, g)
      else
        match g.itsReadIttEntryInfo mem deviceId eventId with
        | none => (mem, g.applyItsCommand (.vmovi deviceId eventId vpeId dbValid doorbell))
        | some ite =>
            if !ite.virtual then (mem, g)
            else
              let newDoorbell := if dbValid then doorbell else ite.doorbell
              match g.itsReadVpe mem ite.vpeId, g.itsReadVpe mem vpeId with
              | some (oldVpt, oldSize, _), some (newVpt, newSize, _) =>
                  if ite.intid < (1 <<< oldSize) && ite.intid < (1 <<< newSize) then
                    match g.itsWriteIttEntryVirtualFull mem deviceId eventId ite.intid
                        vpeId newDoorbell with
                    | some mem' =>
                        let mem1 := migrateVlpiPendingMem mem' oldVpt newVpt ite.intid
                        (mem1, g.applyItsCommand
                          (.vmovi deviceId eventId vpeId dbValid doorbell))
                    | none => (mem, g)
                  else (mem, g)
              | _, _ => (mem, g)
  | .vmovp vpeId rdbase seqNum itsList db defaultDoorbell =>
      if !g.itsEnabled then (mem, g)
      else
        match g.itsReadVpe mem vpeId with
        | none => (mem, itsRecordError g)
        | some (vptAddr, sizeBits, _) =>
            match g.itsWriteVpe mem vpeId vptAddr sizeBits (UInt64.ofNat rdbase) with
            | some mem' =>
                (mem', g.applyItsCommand
                  (.vmovp vpeId rdbase seqNum itsList db defaultDoorbell))
            | none => (mem, itsRecordError g)
  | .vinvall vpeId =>
      if g.itsEnabled then
        match g.itsReadVpe mem vpeId with
        | some _ => (mem, g.applyItsCommand (.vinvall vpeId))
        | none => (mem, itsRecordError g)
      else (mem, g)
  | .vsgi vpeId sgi priorityNibble group clear enable =>
      if g.itsEnabled then
        match g.itsReadVpe mem vpeId with
        | some _ => (mem, g.applyItsCommand
            (.vsgi vpeId sgi priorityNibble group clear enable))
        | none => (mem, itsRecordError g)
      else (mem, g)
  | .int deviceId eventId =>
      if !g.itsEnabled then (mem, g)
      else
        match g.itsReadIttEntryInfo mem deviceId eventId with
        | none => (mem, g.applyItsCommand (.int deviceId eventId))
        | some ite =>
            if ite.virtual then
              match g.itsReadVpe mem ite.vpeId with
              | none => (mem, g)
              | some (vpt, sizeBits, _) =>
                  if ite.intid < (1 <<< sizeBits) then
                    let g1 := g.raiseVlpi ite.vpeId ite.intid
                    let mem1 :=
                      if ite.intid >= 8192 then
                        let off := ite.intid - 8192
                        setMemoryBit mem (vpt + UInt64.ofNat (off / 8)) (off % 8) true
                      else mem
                    (mem1, g1)
                  else (mem, g)
            else if ite.intid >= 8192 then
              let g1 := g.raiseLpi ite.intid
              let mem1 :=
                if g.gicrPendbaser != 0 then
                  let off := ite.intid - 8192
                  setMemoryBit mem (g.lpiPendingTableAddr ite.intid) (off % 8) true
                else mem
              (mem1, g1)
            else (mem, g)
  | .sync rdbase =>
      (mem, g.applyItsCommand (.sync rdbase))
  | .invall icid =>
      (mem, g.applyItsCommand (.invall icid))
  | .movall rdbase1 rdbase2 =>
      (mem, g.applyItsCommand (.movall rdbase1 rdbase2))
  | .inv deviceId eventId =>
      (mem, g.applyItsCommand (.inv deviceId eventId))
  | .discard deviceId eventId =>
      match g.itsMemoryLookupFull mem deviceId eventId with
      | some (oldId, _) =>
          match g.itsClearIttEntry mem deviceId eventId with
          | some mem' =>
              let g1 := { (g.clearLpiPending oldId) with
                itsMappings := removeItsMappingAux deviceId eventId g.itsMappings }
              (clearPendingMemoryBit g1 mem' oldId, g1)
          | none => (mem, g)
      | none => (mem, g.applyItsCommand (.discard deviceId eventId))
  | .clearLpi intid =>
      let g1 := g.applyItsCommand (.clearLpi intid)
      (clearPendingMemoryBit g1 mem intid, g1)
  | .clearLpiAt deviceId eventId =>
      if !g.itsEnabled then (mem, g)
      else
        match g.itsReadIttEntryInfo mem deviceId eventId with
        | some ite =>
            if ite.virtual then
              match g.itsReadVpe mem ite.vpeId with
              | none => (mem, g)
              | some (vpt, _, _) =>
                  let g1 := g.clearVlpiPending ite.vpeId ite.intid
                  let mem1 :=
                    if ite.intid >= 8192 then
                      let off := ite.intid - 8192
                      setMemoryBit mem (vpt + UInt64.ofNat (off / 8)) (off % 8) false
                    else mem
                  (mem1, g1)
            else
              let g1 := g.clearLpiPending ite.intid
              (clearPendingMemoryBit g1 mem ite.intid, g1)
        | none =>
            let intid? :=
              (findItsMappingAux deviceId eventId g.itsMappings).map (fun m => m.intid)
            match intid? with
            | none => (mem, g)
            | some intid =>
                let g1 := g.clearLpiPending intid
                (clearPendingMemoryBit g1 mem intid, g1)

def GicState.lpiConfigTableAddr (g : GicState) (intid : Nat) : UInt64 :=
  lpiTableBase g.gicrPropbaser + UInt64.ofNat (intid - 8192)

def GicState.writeLpiConfigTable (g : GicState) (mem : Memory) : Memory :=
  let base := lpiTableBase g.gicrPropbaser
  let rec go (m : Memory) : List LpiEntry → Memory
    | [] => m
    | e :: es =>
        if e.intid >= 8192 then
          go (m.write8 (base + UInt64.ofNat (e.intid - 8192)) (lpiConfigByte e)) es
        else go m es
  go mem g.lpiEntries

def GicState.loadLpiConfig (g : GicState) (mem : Memory) (intid : Nat) : GicState :=
  if intid < 8192 then g
  else
    let b := mem.read8 (g.lpiConfigTableAddr intid)
    g.setLpiConfig intid ((b &&& (1 : UInt8)) != 0) (b &&& (0xFC : UInt8))
      ((b &&& (2 : UInt8)) != 0)

def GicState.lpiPendingInMemory (g : GicState) (mem : Memory) (intid : Nat) : Bool :=
  if intid < 8192 then false
  else
    let b := (mem.read8 (g.lpiPendingTableAddr intid)).toUInt64
    ((b >>> UInt64.ofNat ((intid - 8192) % 8)) &&& 1) != 0

def GicState.writeLpiPendingTable (g : GicState) (mem : Memory) : Memory :=
  let base := lpiTableBase g.gicrPendbaser
  let rec go (m : Memory) : List LpiEntry → Memory
    | [] => m
    | e :: es =>
        if e.intid >= 8192 then
          let off := e.intid - 8192
          go (setMemoryBit m (base + UInt64.ofNat (off / 8)) (off % 8) e.pending) es
        else go m es
  go mem g.lpiEntries

def GicState.setLpiPending (g : GicState) (intid : Nat) (pending : Bool) : GicState :=
  { g with lpiEntries :=
      updateLpiAux intid (fun e => { e with pending := pending }) g.lpiEntries }

def GicState.loadLpiPending (g : GicState) (mem : Memory) (intid : Nat) : GicState :=
  if intid < 8192 then g
  else g.setLpiPending intid (g.lpiPendingInMemory mem intid)

def GicState.itsQueueBase (g : GicState) : UInt64 :=
  lpiTableBase g.itsCbaser

def GicState.itsMemoryEnqueue (g : GicState) (mem : Memory) (cmd : ItsCommand) :
    Memory × GicState :=
  let addr := g.itsQueueBase + g.itsCwriter
  let mem' := writeItsCommand mem addr cmd
  (mem', { g with itsCwriter := g.itsCwriter + 32 })

def GicState.itsProcessQueueMemory (g : GicState) (mem : Memory) : GicState :=
  let base := g.itsQueueBase
  let pendingBytes :=
    if g.itsCwriter >= g.itsCreadr then g.itsCwriter - g.itsCreadr else 0
  let count := (pendingBytes / 32).toNat
  let rec go : Nat → GicState → GicState
    | 0, acc => acc
    | n + 1, acc =>
        match readItsCommand mem (base + acc.itsCreadr) with
        | none => { acc with itsStalled := true }
        | some cmd =>
            let g1 := acc.applyItsCommand cmd
            go n { g1 with itsCreadr := acc.itsCreadr + 32 }
  go count g

def GicState.itsMemorySubmit (g : GicState) (mem : Memory) (cmd : ItsCommand) :
    Memory × GicState :=
  let p := g.itsMemoryEnqueue mem cmd
  (p.1, p.2.itsProcessQueueMemory p.1)

def GicState.itsProcessQueueMemoryTables (g : GicState) (mem : Memory) :
    Memory × GicState :=
  let base := g.itsQueueBase
  let pendingBytes :=
    if g.itsCwriter >= g.itsCreadr then g.itsCwriter - g.itsCreadr else 0
  let count := (pendingBytes / 32).toNat
  let rec go : Nat → Memory → GicState → Memory × GicState
    | 0, m, acc => (m, acc)
    | n + 1, m, acc =>
        match readItsCommand m (base + acc.itsCreadr) with
        | none => (m, { acc with itsStalled := true })
        | some cmd =>
            let p := acc.applyItsCommandMem m cmd
            let acc1 := { p.2 with itsCreadr := acc.itsCreadr + 32 }
            go n p.1 acc1
  go count mem g

def GicState.itsMemorySubmitTables (g : GicState) (mem : Memory)
    (cmd : ItsCommand) : Memory × GicState :=
  let p := g.itsMemoryEnqueue mem cmd
  p.2.itsProcessQueueMemoryTables p.1

def GicState.itsEnqueue (g : GicState) (cmd : ItsCommand) : GicState :=
  { g with itsCommands := g.itsCommands ++ [cmd],
           itsCwriter := g.itsCwriter + 32 }

def GicState.itsProcessOne (g : GicState) : Option (ItsCommand × GicState) :=
  match g.itsCommands with
  | [] => none
  | cmd :: rest =>
      let g1 := g.applyItsCommand cmd
      some (cmd, { g1 with itsCommands := rest,
                            itsCreadr := g.itsCreadr + 32 })

def GicState.itsProcessAll (g : GicState) : GicState :=
  let rec go : List ItsCommand → GicState → GicState
    | [], acc => acc
    | cmd :: rest, acc => go rest (acc.applyItsCommand cmd)
  let g1 := go g.itsCommands g
  { g1 with itsCommands := [],
            itsCreadr := g.itsCreadr + UInt64.ofNat (g.itsCommands.length * 32) }

def GicState.itsSubmit (g : GicState) (cmd : ItsCommand) : GicState :=
  (g.itsEnqueue cmd).itsProcessAll

def GicState.itsRead (g : GicState) (offset : Nat) : UInt64 :=
  if offset == 0x0 then
    let en := g.itsCtlr &&& 1
    en ||| (if en == 0 then (2 : UInt64) else 0)
  else if offset == 0x80 then g.itsCbaser
  else if offset == 0x88 then g.itsCwriter
  else if offset == 0x90 then g.itsCreadr ||| (if g.itsStalled then 1 else 0)
  else if offset == 0x100 then g.itsDeviceBaser
  else if offset == 0x108 then g.itsCollectionBaser
  else if offset == 0x110 then g.itsVpeBaser
  else 0

def GicState.itsWrite (g : GicState) (offset : Nat) (v : UInt64) : GicState :=
  if offset == 0x0 then
    { g with itsCtlr := (g.itsCtlr &&& ~~~1) ||| (v &&& 1) }
  else if offset == 0x80 then { g with itsCbaser := v }
  else if offset == 0x88 then { g with itsCwriter := v, itsStalled := false }
  else if offset == 0x90 then { g with itsCreadr := v }
  else if offset == 0x100 then { g with itsDeviceBaser := v }
  else if offset == 0x108 then { g with itsCollectionBaser := v }
  else if offset == 0x110 then { g with itsVpeBaser := v }
  else g

private def getWord32 (x : UInt64) (wordIndex : Nat) : UInt32 :=
  if wordIndex == 0 then x.toUInt32
  else if wordIndex == 1 then (x >>> 32).toUInt32
  else 0

private def setWord32 (x : UInt64) (wordIndex : Nat) (v : UInt32) : UInt64 :=
  if wordIndex == 0 then (x &&& (0xFFFFFFFF00000000 : UInt64)) ||| v.toUInt64
  else if wordIndex == 1 then (x &&& (0x00000000FFFFFFFF : UInt64)) ||| (v.toUInt64 <<< 32)
  else x

private def getPriorityWordFor (g : GicState) (secure : Bool)
    (base : Nat) : UInt32 :=
  let p0 := g.irqPriorityFor secure base
  let p1 := g.irqPriorityFor secure (base + 1)
  let p2 := g.irqPriorityFor secure (base + 2)
  let p3 := g.irqPriorityFor secure (base + 3)
  p0.toUInt32 ||| (p1.toUInt32 <<< 8) ||| (p2.toUInt32 <<< 16) ||| (p3.toUInt32 <<< 24)

private def getPriorityWord (g : GicState) (base : Nat) : UInt32 :=
  getPriorityWordFor g true base

private def setPriorityWordFor (g : GicState) (secure : Bool)
    (base : Nat) (v : UInt32) : GicState :=
  let b (j : Nat) : UInt8 := ((v >>> UInt32.ofNat (8 * j)) &&& 0xFF).toUInt8
  g.setPriorityFor secure base (b 0) |>.setPriorityFor secure (base + 1) (b 1)
    |>.setPriorityFor secure (base + 2) (b 2) |>.setPriorityFor secure (base + 3) (b 3)

private def setPriorityWord (g : GicState) (base : Nat) (v : UInt32) : GicState :=
  let g1 := setPriorityWordFor g false base v
  setPriorityWordFor g1 true base v

private def nsMaskWord (g : GicState) (w : Nat) : UInt32 :=
  if w >= 2 then 0
  else ((g.group1NSMask >>> UInt64.ofNat (32 * w)) &&& 0xFFFFFFFF).toUInt32

private def getPriorityWordMasked (g : GicState) (base : Nat)
    (mask : UInt64) : UInt32 :=
  let b (j : Nat) : UInt32 :=
    let idx := base + j
    if (mask &&& gicBit idx) != 0 then (g.irqPriorityFor false idx).toUInt32 else 0
  b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24)

private def setPriorityWordMasked (g : GicState) (base : Nat) (v : UInt32)
    (mask : UInt64) : GicState :=
  let b (j : Nat) : UInt8 := ((v >>> UInt32.ofNat (8 * j)) &&& 0xFF).toUInt8
  let g1 := if (mask &&& gicBit base) != 0 then g.setPriorityFor false base (b 0) else g
  let g2 :=
    if (mask &&& gicBit (base + 1)) != 0 then g1.setPriorityFor false (base + 1) (b 1)
    else g1
  let g3 :=
    if (mask &&& gicBit (base + 2)) != 0 then g2.setPriorityFor false (base + 2) (b 2)
    else g2
  if (mask &&& gicBit (base + 3)) != 0 then g3.setPriorityFor false (base + 3) (b 3)
  else g3

/-- Minimal GICD memory-mapped register read used by the GICv3 model. -/
def GicState.gicdRead (g : GicState) (offset : Nat) : UInt64 :=
  if offset == 0x0 then
    (if g.group0Enabled then (1 : UInt64) else 0) |||
    (if g.distributorEnabled then (2 : UInt64) else 0) |||
    (if g.secureGroup1Enabled then (4 : UInt64) else 0) |||
    (if g.ds then (0x40 : UInt64) else 0)
  else if offset == 0x4 then
    gicdTyperNmiBit
  else if offset >= gicdInmirOffset && offset < gicdInmirOffset + 0x40 &&
      (offset - gicdInmirOffset) % 4 == 0 then
    (getWord32 g.nmiMask ((offset - gicdInmirOffset) / 4)).toUInt64
  else if offset >= 0x80 && offset < 0x100 && (offset - 0x80) % 4 == 0 then
    (getWord32 g.group1 ((offset - 0x80) / 4)).toUInt64
  else if offset >= 0xD00 && offset < 0xD80 && (offset - 0xD00) % 4 == 0 then
    (getWord32 g.group1Secure ((offset - 0xD00) / 4)).toUInt64
  else if offset >= 0x100 && offset < 0x180 && (offset - 0x100) % 4 == 0 then
    (getWord32 g.enabled ((offset - 0x100) / 4)).toUInt64
  else if offset >= 0x180 && offset < 0x200 && (offset - 0x180) % 4 == 0 then
    (getWord32 g.enabled ((offset - 0x180) / 4)).toUInt64
  else if offset >= 0x200 && offset < 0x280 && (offset - 0x200) % 4 == 0 then
    (getWord32 g.pending ((offset - 0x200) / 4)).toUInt64
  else if offset >= 0x280 && offset < 0x300 && (offset - 0x280) % 4 == 0 then
    (getWord32 g.pending ((offset - 0x280) / 4)).toUInt64
  else if offset >= 0x400 && offset < 0x500 && (offset - 0x400) % 4 == 0 then
    (getPriorityWord g (((offset - 0x400) / 4) * 4)).toUInt64
  else if offset >= 0x6000 && (offset - 0x6000) % 8 == 0 then
    let intid := (offset - 0x6000) / 8
    if intid >= 32 && intid < 64 then (g.spiTargetCpu intid).toUInt64 else 0
  else 0

/-- Minimal GICD memory-mapped register write used by the GICv3 model. -/
def GicState.gicdWrite (g : GicState) (offset : Nat) (v : UInt64) : GicState :=
  if offset == 0x0 then
    { g with
        group0Enabled := (v &&& 1) != 0
        distributorEnabled := (v &&& 2) != 0
        secureGroup1Enabled := (v &&& 4) != 0
        ds := (v &&& 0x40) != 0 }
  else if offset >= 0x80 && offset < 0x100 && (offset - 0x80) % 4 == 0 then
    { g with group1 := setWord32 g.group1 ((offset - 0x80) / 4) v.toUInt32 }
  else if offset >= 0xD00 && offset < 0xD80 && (offset - 0xD00) % 4 == 0 then
    { g with group1Secure :=
        setWord32 g.group1Secure ((offset - 0xD00) / 4) v.toUInt32 }
  else if offset >= gicdInmirOffset && offset < gicdInmirOffset + 0x40 &&
      (offset - gicdInmirOffset) % 4 == 0 then
    { g with nmiMask := setWord32 g.nmiMask ((offset - gicdInmirOffset) / 4) v.toUInt32 }
  else if offset >= 0x100 && offset < 0x180 && (offset - 0x100) % 4 == 0 then
    let w := (offset - 0x100) / 4
    let old := getWord32 g.enabled w
    { g with enabled := setWord32 g.enabled w (old ||| v.toUInt32) }
  else if offset >= 0x180 && offset < 0x200 && (offset - 0x180) % 4 == 0 then
    let w := (offset - 0x180) / 4
    let old := getWord32 g.enabled w
    { g with enabled := setWord32 g.enabled w (old &&& ~~~v.toUInt32) }
  else if offset >= 0x200 && offset < 0x280 && (offset - 0x200) % 4 == 0 then
    let w := (offset - 0x200) / 4
    let old := getWord32 g.pending w
    { g with pending := setWord32 g.pending w (old ||| v.toUInt32) }
  else if offset >= 0x280 && offset < 0x300 && (offset - 0x280) % 4 == 0 then
    let w := (offset - 0x280) / 4
    let old := getWord32 g.pending w
    { g with pending := setWord32 g.pending w (old &&& ~~~v.toUInt32) }
  else if offset >= 0x400 && offset < 0x500 && (offset - 0x400) % 4 == 0 then
    setPriorityWord g (((offset - 0x400) / 4) * 4) v.toUInt32
  else if offset >= 0x6000 && (offset - 0x6000) % 8 == 0 then
    let intid := (offset - 0x6000) / 8
    g.setSpiTarget intid (v &&& 0xFF).toNat
  else g

/-- Minimal GICR memory-mapped register read (WAKER and SGI/PPI frame). -/
def GicState.gicrRead (g : GicState) (offset : Nat) : UInt64 :=
  if offset == 0x14 then
    let asleep := !g.redistributorEnabled
    (if asleep then (2 : UInt64) else 0) ||| (if asleep then (4 : UInt64) else 0)
  else if offset == 0x10080 then
    (getWord32 g.group1 0).toUInt64
  else if offset == 0x10100 || offset == 0x10180 then
    (getWord32 g.enabled 0).toUInt64
  else if offset == 0x10200 || offset == 0x10280 then
    (getWord32 g.pending 0).toUInt64
  else if offset >= 0x10400 && offset < 0x10420 && (offset - 0x10400) % 4 == 0 then
    (getPriorityWord g (((offset - 0x10400) / 4) * 4)).toUInt64
  else if offset == gicrInmir0Offset then
    (getWord32 g.nmiMask 0).toUInt64
  else if offset == 0x70 then g.gicrPropbaser
  else if offset == 0x78 then g.gicrPendbaser
  else if offset == 0x20070 then g.gicrVpropbaser
  else if offset == 0x20078 then g.gicrVpendbaser
  else 0

/-- Minimal GICR memory-mapped register write (WAKER and SGI/PPI frame). -/
def GicState.gicrWrite (g : GicState) (offset : Nat) (v : UInt64) : GicState :=
  if offset == 0x14 then
    g.setRedistributorEnabled ((v &&& 2) == 0)
  else if offset == 0x10080 then
    { g with group1 := setWord32 g.group1 0 v.toUInt32 }
  else if offset == 0x10100 then
    let old := getWord32 g.enabled 0
    { g with enabled := setWord32 g.enabled 0 (old ||| v.toUInt32) }
  else if offset == 0x10180 then
    let old := getWord32 g.enabled 0
    { g with enabled := setWord32 g.enabled 0 (old &&& ~~~v.toUInt32) }
  else if offset == 0x10200 then
    let old := getWord32 g.pending 0
    { g with pending := setWord32 g.pending 0 (old ||| v.toUInt32) }
  else if offset == 0x10280 then
    let old := getWord32 g.pending 0
    { g with pending := setWord32 g.pending 0 (old &&& ~~~v.toUInt32) }
  else if offset >= 0x10400 && offset < 0x10420 && (offset - 0x10400) % 4 == 0 then
    setPriorityWord g (((offset - 0x10400) / 4) * 4) v.toUInt32
  else if offset == gicrInmir0Offset then
    { g with nmiMask := setWord32 g.nmiMask 0 v.toUInt32 }
  else if offset == 0x70 then { g with gicrPropbaser := v }
  else if offset == 0x78 then { g with gicrPendbaser := v }
  else if offset == 0x20070 then { g with gicrVpropbaser := v }
  else if offset == 0x20078 then
    { g with gicrVpendbaser := v,
             vpeActive := (v &&& vpendValidBit) != 0 }
  else g

/-- Secure register-view reads/writes of GICD. Priority registers access the
    Secure priority bank; legacy `gicdRead` also uses that bank. -/
def GicState.gicdReadSecure (g : GicState) (offset : Nat) : UInt64 :=
  g.gicdRead offset

def GicState.gicdWriteSecure (g : GicState) (offset : Nat) (v : UInt64) :
    GicState :=
  if offset >= 0x400 && offset < 0x500 && (offset - 0x400) % 4 == 0 then
    setPriorityWordFor g true (((offset - 0x400) / 4) * 4) v.toUInt32
  else
    g.gicdWrite offset v

/-- Non-secure GICD view: only Group1 Non-secure interrupts are visible; the
    CTLR NS view exposes EnableGrp1NS and DS but not EnableGrp0/EnableGrp1S,
    IGRPMODR is hidden, and per-interrupt registers are masked to NS INTIDs. -/
def GicState.gicdReadNonSecure (g : GicState) (offset : Nat) : UInt64 :=
  if offset == 0x0 then
    (if g.distributorEnabled then (2 : UInt64) else 0) |||
    (if g.ds then (0x40 : UInt64) else 0)
  else if offset == 0x4 then
    g.gicdRead 0x4
  else if offset >= 0x80 && offset < 0x100 && (offset - 0x80) % 4 == 0 then
    let w := (offset - 0x80) / 4
    if w < 2 then (getWord32 g.group1NSMask w).toUInt64 else 0
  else if offset >= 0xD00 && offset < 0xD80 && (offset - 0xD00) % 4 == 0 then
    0
  else if offset >= 0x100 && offset < 0x180 && (offset % 4) == 0 then
    let w := (offset - 0x100) / 4
    if w < 2 then (getWord32 g.enabled w &&& nsMaskWord g w).toUInt64 else 0
  else if offset >= 0x180 && offset < 0x200 && (offset % 4) == 0 then
    let w := (offset - 0x180) / 4
    if w < 2 then (getWord32 g.enabled w &&& nsMaskWord g w).toUInt64 else 0
  else if offset >= 0x200 && offset < 0x280 && (offset % 4) == 0 then
    let w := (offset - 0x200) / 4
    if w < 2 then (getWord32 g.pending w &&& nsMaskWord g w).toUInt64 else 0
  else if offset >= 0x280 && offset < 0x300 && (offset % 4) == 0 then
    let w := (offset - 0x280) / 4
    if w < 2 then (getWord32 g.pending w &&& nsMaskWord g w).toUInt64 else 0
  else if offset >= gicdInmirOffset && offset < gicdInmirOffset + 0x40 &&
      (offset - gicdInmirOffset) % 4 == 0 then
    let w := (offset - gicdInmirOffset) / 4
    if w < 2 then (getWord32 g.nmiMask w &&& nsMaskWord g w).toUInt64 else 0
  else if offset >= 0x400 && offset < 0x500 && (offset - 0x400) % 4 == 0 then
    let base := ((offset - 0x400) / 4) * 4
    (getPriorityWordMasked g base g.group1NSMask).toUInt64
  else if offset >= 0x6000 && (offset - 0x6000) % 8 == 0 then
    let intid := (offset - 0x6000) / 8
    if intid >= 32 && intid < 64 &&
        (g.group1NSMask &&& gicBit intid) != 0 then
      (g.spiTargetCpu intid).toUInt64
    else 0
  else 0

/-- Non-secure GICD writes only update NS-visible fields/INTIDs; Secure
    Group0/Group1S enables and secure interrupt state are preserved. -/
def GicState.gicdWriteNonSecure (g : GicState) (offset : Nat) (v : UInt64) :
    GicState :=
  if offset == 0x0 then
    { g with distributorEnabled := (v &&& 2) != 0 }
  else if offset >= 0x80 && offset < 0x100 && (offset - 0x80) % 4 == 0 then
    let w := (offset - 0x80) / 4
    if w < 2 then
      let m := nsMaskWord g w
      let old := getWord32 g.group1 w
      { g with group1 := setWord32 g.group1 w ((old &&& ~~~m) ||| (v.toUInt32 &&& m)) }
    else g
  else if offset >= 0xD00 && offset < 0xD80 && (offset - 0xD00) % 4 == 0 then
    g
  else if offset >= 0x100 && offset < 0x180 && (offset % 4) == 0 then
    let w := (offset - 0x100) / 4
    if w >= 2 then g else
      let m := nsMaskWord g w
      let old := getWord32 g.enabled w
      { g with enabled := setWord32 g.enabled w (old ||| (v.toUInt32 &&& m)) }
  else if offset >= 0x180 && offset < 0x200 && (offset % 4) == 0 then
    let w := (offset - 0x180) / 4
    if w >= 2 then g else
      let m := nsMaskWord g w
      let old := getWord32 g.enabled w
      { g with enabled := setWord32 g.enabled w (old &&& ~~~(v.toUInt32 &&& m)) }
  else if offset >= 0x200 && offset < 0x280 && (offset % 4) == 0 then
    let w := (offset - 0x200) / 4
    if w >= 2 then g else
      let m := nsMaskWord g w
      let old := getWord32 g.pending w
      { g with pending := setWord32 g.pending w (old ||| (v.toUInt32 &&& m)) }
  else if offset >= 0x280 && offset < 0x300 && (offset % 4) == 0 then
    let w := (offset - 0x280) / 4
    if w >= 2 then g else
      let m := nsMaskWord g w
      let old := getWord32 g.pending w
      { g with pending := setWord32 g.pending w (old &&& ~~~(v.toUInt32 &&& m)) }
  else if offset >= gicdInmirOffset && offset < gicdInmirOffset + 0x40 &&
      (offset - gicdInmirOffset) % 4 == 0 then
    let w := (offset - gicdInmirOffset) / 4
    if w >= 2 then g else
      let m := nsMaskWord g w
      let old := getWord32 g.nmiMask w
      { g with nmiMask :=
          setWord32 g.nmiMask w ((old &&& ~~~m) ||| (v.toUInt32 &&& m)) }
  else if offset >= 0x400 && offset < 0x500 && (offset - 0x400) % 4 == 0 then
    let base := ((offset - 0x400) / 4) * 4
    setPriorityWordMasked g base v.toUInt32 g.group1NSMask
  else if offset >= 0x6000 && (offset - 0x6000) % 8 == 0 then
    let intid := (offset - 0x6000) / 8
    if intid >= 32 && intid < 64 &&
        (g.group1NSMask &&& gicBit intid) != 0 then
      g.setSpiTarget intid (v &&& 0xFF).toNat
    else g
  else g

/-- Secure GICR view: priority registers access the Secure bank. -/
def GicState.gicrReadSecure (g : GicState) (offset : Nat) : UInt64 :=
  g.gicrRead offset

def GicState.gicrWriteSecure (g : GicState) (offset : Nat) (v : UInt64) :
    GicState :=
  if offset >= 0x10400 && offset < 0x10420 && (offset - 0x10400) % 4 == 0 then
    setPriorityWordFor g true (((offset - 0x10400) / 4) * 4) v.toUInt32
  else
    g.gicrWrite offset v

/-- Non-secure GICR view: masks SGI/PPI enable, pending, priority and INMIR0
    state to Group1 Non-secure INTIDs and hides secure group configuration. -/
def GicState.gicrReadNonSecure (g : GicState) (offset : Nat) : UInt64 :=
  if offset == 0x14 then g.gicrRead 0x14
  else if offset == 0x10080 then
    (getWord32 g.group1NSMask 0).toUInt64
  else if offset == 0x10D00 then
    0
  else if offset == 0x10100 || offset == 0x10180 then
    (getWord32 g.enabled 0 &&& nsMaskWord g 0).toUInt64
  else if offset == 0x10200 || offset == 0x10280 then
    (getWord32 g.pending 0 &&& nsMaskWord g 0).toUInt64
  else if offset >= 0x10400 && offset < 0x10420 && (offset - 0x10400) % 4 == 0 then
    let base := ((offset - 0x10400) / 4) * 4
    (getPriorityWordMasked g base g.group1NSMask).toUInt64
  else if offset == gicrInmir0Offset then
    (getWord32 g.nmiMask 0 &&& nsMaskWord g 0).toUInt64
  else if offset == 0x70 then g.gicrPropbaser
  else if offset == 0x78 then g.gicrPendbaser
  else if offset == 0x20070 then g.gicrVpropbaser
  else if offset == 0x20078 then g.gicrVpendbaser
  else 0

def GicState.gicrWriteNonSecure (g : GicState) (offset : Nat) (v : UInt64) :
    GicState :=
  if offset == 0x14 then
    g.setRedistributorEnabled ((v &&& 2) == 0)
  else if offset == 0x10080 then
    let m := nsMaskWord g 0
    let old := getWord32 g.group1 0
    { g with group1 := setWord32 g.group1 0 ((old &&& ~~~m) ||| (v.toUInt32 &&& m)) }
  else if offset == 0x10D00 then g
  else if offset == 0x10100 then
    let m := nsMaskWord g 0
    let old := getWord32 g.enabled 0
    { g with enabled := setWord32 g.enabled 0 (old ||| (v.toUInt32 &&& m)) }
  else if offset == 0x10180 then
    let m := nsMaskWord g 0
    let old := getWord32 g.enabled 0
    { g with enabled := setWord32 g.enabled 0 (old &&& ~~~(v.toUInt32 &&& m)) }
  else if offset == 0x10200 then
    let m := nsMaskWord g 0
    let old := getWord32 g.pending 0
    { g with pending := setWord32 g.pending 0 (old ||| (v.toUInt32 &&& m)) }
  else if offset == 0x10280 then
    let m := nsMaskWord g 0
    let old := getWord32 g.pending 0
    { g with pending := setWord32 g.pending 0 (old &&& ~~~(v.toUInt32 &&& m)) }
  else if offset >= 0x10400 && offset < 0x10420 && (offset - 0x10400) % 4 == 0 then
    let base := ((offset - 0x10400) / 4) * 4
    setPriorityWordMasked g base v.toUInt32 g.group1NSMask
  else if offset == gicrInmir0Offset then
    let m := nsMaskWord g 0
    let old := getWord32 g.nmiMask 0
    { g with nmiMask := setWord32 g.nmiMask 0 ((old &&& ~~~m) ||| (v.toUInt32 &&& m)) }
  else g

def vgicListRegToRaw (lr : VgicListReg) : UInt64 :=
  (lr.vintid.toUInt64 &&& (0xFFFFFFFF : UInt64)) |||
  ((lr.pintid.toUInt64 &&& (0x1FF : UInt64)) <<< 32) |||
  ((if lr.eoi then (1 : UInt64) else 0) <<< 41) |||
  ((lr.priority.toUInt64 &&& (0xFF : UInt64)) <<< 48) |||
  ((if lr.nmi then (1 : UInt64) else 0) <<< 59) |||
  ((if lr.group then (1 : UInt64) else 0) <<< 60) |||
  ((if lr.hw then (1 : UInt64) else 0) <<< 61) |||
  ((lr.state &&& (3 : UInt64)) <<< 62)

def vgicListRegOfRaw (v : UInt64) : VgicListReg :=
  { vintid := (v &&& (0xFFFFFFFF : UInt64)).toNat,
    pintid := ((v >>> 32) &&& (0x1FF : UInt64)).toNat,
    eoi := ((v >>> 41) &&& (1 : UInt64)) != 0,
    priority := ((v >>> 48) &&& (0xFF : UInt64)).toUInt8,
    nmi := ((v >>> 59) &&& (1 : UInt64)) != 0,
    group := ((v >>> 60) &&& (1 : UInt64)) != 0,
    hw := ((v >>> 61) &&& (1 : UInt64)) != 0,
    state := (v >>> 62) &&& (3 : UInt64) }

def GicState.getIchLr (g : GicState) (idx : Nat) : UInt64 :=
  match g.listReg? idx with
  | some lr => vgicListRegToRaw lr
  | none => 0

def GicState.setIchLr (g : GicState) (idx : Nat) (v : UInt64) : GicState :=
  if idx < g.listRegs.length then g.writeListReg idx (vgicListRegOfRaw v) else g

/-- ICH_EISR_EL2: bit n is set when list register n has EOI=1. -/
def GicState.ichEisrValue (g : GicState) : UInt64 :=
  (List.range 16).foldl (fun acc idx =>
    let bit := (1 : UInt64) <<< UInt64.ofNat idx
    match g.listReg? idx with
    | some lr => if lr.eoi then acc ||| bit else acc
    | none => acc) 0

/-- ICH_ELRSR_EL2: bit n is set when list register n is empty (neither
    pending nor active). -/
def GicState.ichElrsrValue (g : GicState) : UInt64 :=
  (List.range 16).foldl (fun acc idx =>
    let bit := (1 : UInt64) <<< UInt64.ofNat idx
    let empty :=
      match g.listReg? idx with
      | some lr => (lr.state &&& (lrStatePendingBit ||| lrStateActiveBit)) == 0
      | none => true
    if empty then acc ||| bit else acc) 0

theorem vgic_lr_raw_vintid_roundtrip :
    let lr : VgicListReg := {
      vintid := 42
      pintid := 7
      priority := 0x80
      group := true
      hw := false
      state := lrStatePendingBit }
    let raw := vgicListRegToRaw lr
    (vgicListRegOfRaw raw).vintid = 42 ∧
    (vgicListRegOfRaw raw).pintid = 7 ∧
    (vgicListRegOfRaw raw).priority = 0x80 ∧
    (vgicListRegOfRaw raw).group = true ∧
    (vgicListRegOfRaw raw).hw = false ∧
    (vgicListRegOfRaw raw).state = lrStatePendingBit := by
  decide

theorem vgic_lr_inject_pending :
    let g := ({} : GicState).injectListIrq 0 42
    (g.pendingListIrq?).map (fun (idx, lr) => (idx, lr.vintid, lr.state)) =
      some (0, 42, lrStatePendingBit) := by
  decide

theorem vgic_lr_ack_moves_active :
    let g := ({} : GicState).injectListIrq 1 17
    let (irq, g') := g.ackListReg 1
    irq = some 17 ∧
    (g'.listReg? 1).map (fun lr => lr.state) = some lrStateActiveBit ∧
    g'.lastAck = 17 := by
  decide

theorem vgic_lr_eoi_clears_active :
    let g := ({} : GicState).injectListIrq 0 42
    let (_, g') := g.ackListReg 0
    ((g'.eoiListReg 42).listReg? 0).map (fun lr => lr.state) = some 0 ∧
    (g'.eoiListReg 42).pendingListIrq? = none := by
  decide

theorem gic_priority_order :
    let g := ({} : GicState).raiseIrq 42 |>.raiseIrq 7
    g.pendingIrq? = some 7 := by decide

theorem gic_ack_moves_to_active :
    let g := ({} : GicState).raiseIrq 7
    let (irq, g') := g.acknowledge
    irq = some 7 ∧ g'.active = gicBit 7 ∧ g'.pending = 0 := by decide

theorem gic_eoi_clears_active :
    let g := ({} : GicState).raiseIrq 7
    let (_, g') := g.acknowledge
    (g'.eoi 7).active = 0 := by decide

theorem gic_disabled_not_pending :
    let g := (({} : GicState).disableIrq 7).raiseIrq 7
    g.pendingIrq? = none := by decide

theorem vgic_lr_guest_ack_pending :
    let g := ({} : GicState).injectListIrq 0 42
    let (irq, g') := g.guestAcknowledge
    irq = some 42 ∧
    (g'.listReg? 0).map (fun lr => lr.state) = some lrStateActiveBit ∧
    g'.lastAck = 42 := by
  decide

theorem vgic_lr_guest_ack_active_and_eoi :
    let g := ({} : GicState).injectListIrq 0 42
    let (_, g1) := g.guestAcknowledge
    let (irq2, g2) := g1.guestAcknowledge
    irq2 = some 42 ∧
    (g2.activeListIrq?) = some 42 ∧
    ((g1.guestEoi 42).listReg? 0).map (fun lr => lr.state) = some 0 ∧
    (g1.guestEoi 42).activeListIrq? = none := by
  decide

theorem gic_guest_eoi_physical :
    let g := ({} : GicState).raiseIrq 7
    let (irq, g1) := g.guestAcknowledge
    irq = some 7 ∧ g1.active = gicBit 7 ∧
    (g1.guestEoi 7).active = 0 := by
  decide

theorem gic_priority_mask_blocks :
    let g0 : GicState := { priorityMask := 0x80 }
    let g := g0.raiseIrq 7
    g.pendingIrq? = none ∧
    ({ g with priorityMask := 0x81 }).pendingIrq? = some 7 := by
  decide

theorem gic_priority_selects_highest_priority :
    let g0 : GicState := ({ priorityMask := 0xFF } : GicState).setPriority 7 0x80
    let g := (g0.setPriority 42 0x40).raiseIrq 7 |>.raiseIrq 42
    g.pendingIrq? = some 42 := by
  decide

theorem gic_maintenance_after_eoi :
    let g := (({} : GicState).injectListIrq 0 42)
    let (_, g1) := g.guestAcknowledge
    let g2 := g1.afterGuestEoi (ichHcrEnBit ||| ichHcrUieBit) 42
    let g3 := g1.afterGuestEoi ichHcrEnBit 42
    g2.maintenancePending = true ∧ g3.maintenancePending = false ∧
    g2.listRegsEmpty = true ∧ g2.activeListIrq? = none := by
  decide

theorem gic_group1_disable_blocks :
    let g := (({} : GicState).raiseIrq 7).setIgrpen1 false
    g.pendingIrq? = none ∧
    (g.setIgrpen1 true).pendingIrq? = some 7 := by
  decide

theorem gic_group0_assignment :
    let g0 := ({} : GicState).raiseIrq 7 |>.setGroup 7 false
    let g1 := g0.setGroup0Enabled true
    g0.pendingIrq? = none ∧ g0.pendingFiq? = none ∧
    g1.pendingIrq? = none ∧ g1.pendingFiq? = some 7 := by
  decide

theorem gic_group_priority_interaction :
    let g := (({} : GicState).setPriority 42 0x40).raiseIrq 42
      |>.raiseIrq 7 |>.setGroup 7 false |>.setGroup0Enabled true
    g.pendingIrq? = some 42 ∧ g.pendingFiq? = some 7 := by
  decide

theorem gic_ds_and_group_fiq_priority :
    let g0 := ({} : GicState).setGroup0Enabled true
      |>.setPriority 7 0x80 |>.setPriority 42 0x40
      |>.setGroup 7 false |>.setGroup 42 false
      |>.raiseIrq 7 |>.raiseIrq 42
    let gMasked := { g0 with priorityMask := 0x50 }
    let gBlocked := { g0 with priorityMask := 0x30 }
    let gDS := g0.setDs true
    let gCtlr := ({} : GicState).gicdWrite 0x0 0x43
    let gCtlrOff := gCtlr.gicdWrite 0x0 0x02
    let ack := g0.acknowledgeFiq
    let gAck := ack.2
    g0.pendingFiq? = some 42 ∧ g0.pendingIrq? = none ∧
    g0.group0AllowedMask &&& gicBit 42 ≠ 0 ∧
    gMasked.pendingFiq? = some 42 ∧
    gBlocked.pendingFiq? = none ∧
    gDS.pendingFiq? = none ∧ gDS.pendingIrq? = some 42 ∧
    gDS.group0Mask = 0 ∧ gDS.group1Mask = 0xFFFFFFFFFFFFFFFF ∧
    gCtlr.ds = true ∧ gCtlr.group0Enabled = true ∧
    gCtlr.distributorEnabled = true ∧ gCtlr.gicdRead 0x0 = 0x43 ∧
    gCtlrOff.ds = false ∧ gCtlrOff.gicdRead 0x0 = 0x2 ∧
    ack.1 = some 42 ∧ (gAck.active &&& gicBit 42) ≠ 0 ∧
    gAck.runningPriority = 0x40 ∧ (gAck.eoi 42).active = 0 := by
  native_decide

theorem gic_group_all_default :
    ({} : GicState).group1 = 0xFFFFFFFFFFFFFFFF ∧
    ({} : GicState).group0Enabled = false ∧
    ({} : GicState).ds = false ∧
    ({} : GicState).iccIgrpen1El1 = 1 := by
  decide

theorem gic_spi_routing_target :
    let g := ({} : GicState).setSpiTarget 42 1 |>.raiseIrq 42
    let g2 := g.setCurrentCpu 1
    g.pendingIrq? = none ∧ g2.pendingIrq? = some 42 := by
  decide

theorem gic_redistributor_gate_ppi :
    let g := ({} : GicState).setRedistributorEnabled false |>.raiseIrq 27
    g.pendingIrq? = none ∧ (g.setRedistributorEnabled true).pendingIrq? = some 27 := by
  decide

theorem gic_distributor_gate_spi :
    let g := ({} : GicState).setDistributorEnabled false |>.raiseIrq 42
    g.pendingIrq? = none ∧ (g.setDistributorEnabled true).pendingIrq? = some 42 := by
  decide

theorem gic_routing_priority_filter :
    let g := ({} : GicState).setSpiTarget 42 1 |>.setPriority 42 0x40
      |>.setPriority 7 0x80 |>.raiseIrq 42 |>.raiseIrq 7
    g.pendingIrq? = some 7 ∧ (g.setCurrentCpu 1).pendingIrq? = some 42 := by
  decide

theorem gicd_ctlr_enable_register :
    let g0 := ({} : GicState).gicdWrite 0x0 0
    let g1 := g0.gicdWrite 0x0 2
    g0.gicdRead 0x0 = 0 ∧ g0.distributorEnabled = false ∧
    g1.gicdRead 0x0 = 2 ∧ g1.distributorEnabled = true := by
  native_decide

theorem gicd_isenabler_and_pending_registers :
    let gc := ({} : GicState).gicdWrite 0x184 0xFFFFFFFF    -- clear word1 enables
    let g0 := gc.gicdWrite 0x104 0x404                     -- IRQ 34 and 42 enable (word1 bits2,10)
    let g1 := g0.gicdWrite 0x204 0x400                     -- IRQ 42 pending (word1 bit10)
    g0.gicdRead 0x104 = 0x404 ∧ ((g0.enabled &&& gicBit 34) != 0) ∧
    g1.gicdRead 0x204 = 0x400 ∧ g1.pendingIrq? = some 42 := by
  native_decide

theorem gicd_priority_register :
    let g := ({} : GicState).gicdWrite 0x428 0x00400000   -- IRQ 42 priority 0x40
    g.irqPriority 42 = 0x40 ∧ (g.gicdRead 0x428).toUInt32 = 0x00400000 := by
  native_decide

theorem gicd_irouter_routing :
    let g0 := ({} : GicState).gicdWrite (0x6000 + 8 * 42) 1 |>.raiseIrq 42
    g0.gicdRead (0x6000 + 8 * 42) = 1 ∧ g0.spiTargetCpu 42 = 1 ∧
    g0.pendingIrq? = none ∧ (g0.setCurrentCpu 1).pendingIrq? = some 42 := by
  native_decide

theorem gicr_waker_gate :
    let g0 := ({} : GicState).gicrWrite 0x14 2 |>.raiseIrq 27
    g0.gicrRead 0x14 = 6 ∧ g0.redistributorEnabled = false ∧
    g0.pendingIrq? = none ∧
    (g0.gicrWrite 0x14 0).pendingIrq? = some 27 := by
  native_decide

theorem gicr_sgi_enable_pending_priority :
    let gc := ({} : GicState).gicrWrite 0x10180 0xFFFFFFFF -- clear SGI/PPI enables
    let g0 := gc.gicrWrite 0x10100 0x80                    -- enable SGI 7
    let g1 := g0.gicrWrite 0x10200 0x80                    -- pending SGI 7
    let g2 := g1.gicrWrite 0x10404 0x40302010              -- priorities IRQ4..7 = 0x10,0x20,0x30,0x40
    g1.gicrRead 0x10100 = 0x80 ∧ g1.gicrRead 0x10200 = 0x80 ∧
    g2.irqPriority 7 = 0x40 ∧ g2.gicrRead 0x10404 = 0x40302010 ∧
    g2.pendingIrq? = some 7 := by
  native_decide

theorem gic_running_priority_and_preemption :
    let g0 := ({} : GicState).setPriority 7 0x80 |>.setPriority 42 0x40
    let g1 := g0.raiseIrq 7
    let (irq1, g2) := g1.acknowledge
    let g3 := g2.raiseIrq 42
    let (irq2, g4) := g3.acknowledge
    let g5 := g4.eoi 42
    let g6 := g5.eoi 7
    irq1 = some 7 ∧ g2.runningPriority = 0x80 ∧
    irq2 = some 42 ∧ g4.runningPriority = 0x40 ∧
    g5.runningPriority = 0x80 ∧ g6.runningPriority = 0xFF := by
  native_decide

theorem gic_equal_priority_does_not_preempt :
    let g0 := ({} : GicState).raiseIrq 7 |>.raiseIrq 42
    let (irq1, g1) := g0.acknowledge
    let (irq2, _) := g1.acknowledge
    let g3 := g1.eoi 7
    let (irq3, _) := g3.acknowledge
    irq1 = some 7 ∧ g1.runningPriority = 0x80 ∧ g1.pendingIrq? = some 42 ∧
    irq2 = none ∧ g3.runningPriority = 0xFF ∧ irq3 = some 42 := by
  native_decide

theorem gic_sgi_target_and_broadcast :
    let g0 : GicState := {}
    let gT1 := g0.sendSgi 5 0 false
    let gT2 := g0.sendSgi 5 1 false
    let gB := g0.setCpuMask 1 |>.sendSgi 5 3 true
    let gN := g0.setCpuMask 2 |>.sendSgi 5 0 true
    gT1.pending = gicBit 5 ∧ gT2.pending = 0 ∧
    gB.pending = gicBit 5 ∧ gN.pending = 0 ∧
    (g0.sendSgi 16 0 false).pending = 0 := by
  native_decide

theorem gic_hppir_rpr_dir :
    let g := (({} : GicState).setPriority 42 0x40).raiseIrq 42 |>.raiseIrq 7
    let (irq, g1) := g.acknowledge
    irq = some 42 ∧
    g.pendingGroup1Irq? = some 42 ∧
    g1.runningPriority = 0x40 ∧
    g1.pendingGroup1Irq? = some 7 ∧
    (g1.deactivate 42).active = 0 ∧
    (g1.deactivate 42).runningPriority = 0xFF := by
  decide

theorem gic_eoimode_split_priority_drop_and_dir :
    let g := { ({} : GicState).setPriority 42 0x40 with
      active := gicBit 42 ||| gicBit 7, iccCtlrEl1 := 2 }
    g.recomputeRunningPriority = 0x40 ∧
    let g1 := g.eoi 42
    g1.active &&& gicBit 42 ≠ 0 ∧
    g1.priorityDropped &&& gicBit 42 ≠ 0 ∧
    g1.runningPriority = 0x80 ∧
    let g2 := g1.deactivate 42
    g2.active &&& gicBit 42 = 0 ∧
    g2.priorityDropped &&& gicBit 42 = 0 ∧
    g2.runningPriority = 0x80 ∧
    let g3 := g2.eoi 7
    g3.active &&& gicBit 7 ≠ 0 ∧ g3.runningPriority = 0xFF ∧
    (g3.deactivate 7).active = 0 := by
  native_decide

theorem gic_eoimode_zero_eoi_deactivates :
    let g0 := ({} : GicState).setPriority 42 0x40
    let (_, g1) := g0.raiseIrq 42 |>.acknowledge
    let g2 := g1.eoi 42
    g1.eoiMode = false ∧
    g2.active = 0 ∧
    g2.priorityDropped = 0 ∧
    g2.runningPriority = 0xFF := by
  native_decide

theorem gic_hppir_ignores_priority_mask :
    let g := ({ priorityMask := 0x00 } : GicState).raiseIrq 7
    g.pendingGroup1Irq? = some 7 ∧ g.pendingIrq? = none := by
  decide

theorem vgic_guest_hppir_rpr :
    let g := ({ ({} : GicState) with
      listRegs := [{ vintid := 42, priority := 0x80, state := lrStatePendingBit }] })
    g.guestHppir1? = some 42 ∧
    g.guestRunningPriority = 0xFF ∧
    let (_, g1) := g.ackListReg 0
    g1.guestHppir1? = none ∧
    g1.guestRunningPriority = 0x80 ∧
    (((g1.deactivate 42).eoiListReg 42).guestRunningPriority) = 0xFF := by
  decide

theorem gic_lpi_priority_config_pending :
    let g0 := ({} : GicState).setLpiConfig 8192 true 0x80
    let g1 := g0.setLpiConfig 8193 true 0x40
    let g2 := g1.raiseLpi 8192 |>.raiseLpi 8193
    let g3 := g2.setLpiConfig 8193 false 0x40
    let (irq, g4) := g3.acknowledgeLpi 8192
    g2.pendingLpi? = some 8193 ∧
    g3.pendingLpi? = some 8192 ∧
    irq = some 8192 ∧
    (g4.lpiEntry? 8192).map (fun e => e.active) = some true ∧
    g4.pendingLpi? = none ∧
    (g4.eoiLpi 8192).pendingLpi? = none := by
  native_decide

theorem gic_lpi_spurious_ack :
    let (irq, _) := ({} : GicState).acknowledgeLpi 8192
    let (irq2, _) := ({} : GicState).setLpiConfig 8192 true 0x80 |>.acknowledgeLpi 8192
    irq = none ∧ irq2 = none := by
  native_decide

theorem gicr_prop_pend_baser_registers :
    let g0 := ({} : GicState).gicrWrite 0x70 0x12340000
    let g1 := g0.gicrWrite 0x78 0x56780000
    g1.gicrRead 0x70 = 0x12340000 ∧ g1.gicrRead 0x78 = 0x56780000 ∧
    g1.gicrPropbaser = 0x12340000 ∧ g1.gicrPendbaser = 0x56780000 := by
  native_decide

theorem gic_its_translation_and_doorbell :
    let g0 := ({} : GicState).setLpiConfig 8192 true 0x80
    let g1 := g0.mapIts 0x1234 5 8192
    let (idOff, gOff) := g1.itsTranslate 0x1234 5
    let g2 := g1.setItsEnabled true
    let (idOn, gOn) := g2.itsTranslate 0x1234 5
    let (idMiss, gMiss) := gOn.itsTranslate 0x1234 6
    idOff = none ∧ gOff.pendingLpi? = none ∧
    idOn = some 8192 ∧ gOn.pendingLpi? = some 8192 ∧
    idMiss = none ∧ gMiss.pendingLpi? = some 8192 := by
  native_decide

theorem gic_its_control_and_command_registers :
    let g0 := ({} : GicState).itsWrite 0x80 0x20000000
      |>.itsWrite 0x88 0x40 |>.itsWrite 0x90 0x10
    let g1 := g0.itsWrite 0x0 1
    g0.itsRead 0x0 = 2 ∧ g1.itsRead 0x0 = 1 ∧
    g1.itsRead 0x80 = 0x20000000 ∧
    g1.itsRead 0x88 = 0x40 ∧ g1.itsRead 0x90 = 0x10 ∧
    g1.itsEnabled = true := by
  native_decide

theorem gic_its_command_queue_mapti_movi_discard :
    let g0 := ({} : GicState).setLpiConfig 8192 true 0x80
      |>.setLpiConfig 8193 true 0x80 |>.setItsEnabled true
    let g1 := g0.itsSubmit (.mapd 0x1234) |>.itsSubmit (.mapti 0x1234 5 8192)
    let g2 := g1.itsDoorbell 0x1234 5
    let g3 := g2.itsSubmit (.movi 0x1234 5 7)
    let g4 := g3.itsSubmit (.inv 0x1234 5)
    let g5 := g4.itsSubmit (.clearLpiAt 0x1234 5)
    let g6 := g5.itsSubmit (.discard 0x1234 5)
    (g1.itsTranslate 0x1234 5).1 = some 8192 ∧
    g2.pendingLpi? = some 8192 ∧
    (g3.itsTranslate 0x1234 5).1 = some 8192 ∧
    (g3.itsMapping? 0x1234 5).map (fun m => m.icid) = some 7 ∧
    g3.pendingLpi? = some 8192 ∧
    (g3.lpiEntry? 8192).map (fun e => e.pending) = some true ∧
    g4.itsInvalCount = 1 ∧
    g5.pendingLpi? = none ∧
    g6.itsMappings = [] ∧ (g6.itsTranslate 0x1234 5).1 = none := by
  native_decide

theorem gic_its_command_queue_validation_and_one_step :
    let g0 := ({} : GicState).setLpiConfig 8192 true 0x80
    let gOff := g0.itsSubmit (.mapti 0x1234 5 8192)
    let g1 := g0.setItsEnabled true
    let gNoDev := g1.itsSubmit (.mapti 0x1234 5 8192)
    let gBadId := g1.itsSubmit (.mapd 0x1234) |>.itsSubmit (.mapti 0x1234 5 4096)
    let g2 := g1.itsEnqueue (.mapd 0x1234)
    let g3 := g2.itsProcessOne
    gOff.itsMappings = [] ∧ gNoDev.itsMappings = [] ∧ gBadId.itsMappings = [] ∧
    g2.itsCwriter = 32 ∧ g2.itsCreadr = 0 ∧
    g3.isSome = true ∧
    g3.map Prod.fst = some (.mapd 0x1234) ∧
    g3.map (fun p => p.2.itsDevices.contains 0x1234) = some true ∧
    g3.map (fun p => p.2.itsCommands.length) = some 0 ∧
    g3.map (fun p => p.2.itsCreadr) = some 32 := by
  native_decide

theorem its_command_memory_roundtrip :
    let mem0 := writeItsCommand Memory.zero 0x600000 (.mapti 0x1234 5 8192)
    let mem1 := writeItsCommand mem0 0x600020 (.movi 0x1234 5 8193)
    readItsCommand mem0 0x600000 = some (.mapti 0x1234 5 8192) ∧
    readItsCommand mem1 0x600020 = some (.movi 0x1234 5 8193) ∧
    readItsCommand mem1 0x600040 = none := by
  native_decide

theorem gic_lpi_config_and_pending_memory_tables :
    let g0 := ({} : GicState).setLpiConfig 8192 true 0x80
      |>.setLpiConfig 8193 false 0x40
      |>.raiseLpi 8192
    let g1 := { g0 with gicrPropbaser := 0x500000, gicrPendbaser := 0x501000 }
    let mem := g1.writeLpiPendingTable (g1.writeLpiConfigTable Memory.zero)
    let c0 := mem.read8 0x500000
    let c1 := mem.read8 0x500001
    let pbyte := mem.read8 0x501000
    let g2 := g1.loadLpiConfig mem 8192 |>.loadLpiConfig mem 8193
    let g3 := g1.loadLpiPending mem 8192 |>.loadLpiPending mem 8193
    c0 = 0x81 ∧ c1 = 0x40 ∧ pbyte = 0x01 ∧
    (g2.lpiEntry? 8192).map (fun e => e.enabled) = some true ∧
    (g2.lpiEntry? 8193).map (fun e => e.enabled) = some false ∧
    (g3.lpiEntry? 8192).map (fun e => e.pending) = some true ∧
    (g3.lpiEntry? 8193).map (fun e => e.pending) = some false := by
  native_decide

theorem gic_its_memory_command_queue :
    let g0 := ({} : GicState).setLpiConfig 8192 true 0x80
      |>.setLpiConfig 8193 true 0x80 |>.setItsEnabled true
    let g1 := { g0 with itsCbaser := 0x600000 }
    let p1 := g1.itsMemorySubmit Memory.zero (.mapd 0x1234)
    let p2 := p1.2.itsMemorySubmit p1.1 (.mapti 0x1234 5 8192)
    let g2 := p2.2.itsDoorbell 0x1234 5
    let p3 := g2.itsMemorySubmit p2.1 (.movi 0x1234 5 7)
    let g3 := p3.2
    g3.itsCwriter = 96 ∧ g3.itsCreadr = 96 ∧
    (g3.itsTranslate 0x1234 5).1 = some 8192 ∧
    (g3.itsMapping? 0x1234 5).map (fun m => m.icid) = some 7 ∧
    g3.pendingLpi? = some 8192 ∧
    readItsCommand p3.1 0x600040 = some (.movi 0x1234 5 7) := by
  native_decide

theorem vgic_guest_lpi_ack_eoi :
    let g0 := ({} : GicState).setLpiConfig 8192 true 0x80
    let g := g0.raiseLpi 8192
    let (irq, g1) := g.guestAcknowledge
    let (irq2, g2) := g1.guestAcknowledge
    irq = some 8192 ∧
    g1.pendingLpi? = none ∧ g1.activeLpi? = some 8192 ∧
    irq2 = some 8192 ∧
    (g1.guestEoi 8192).activeLpi? = none ∧
    g.pendingGroup1Irq? = none ∧
    g.guestHppir1? = some 8192 ∧
    g1.guestHppir1? = none := by
  native_decide

theorem vgic_guest_hppir_lpi :
    let g := (({} : GicState).setLpiConfig 8192 true 0x80).raiseLpi 8192
    g.guestHppir1? = some 8192 := by
  native_decide

theorem gic_secure_nonsecure_register_views :
    let g0 : GicState :=
      ({} : GicState).setGroup 42 true |>.setGroupSecure 42 true
        |>.setSecureGroup1Enabled true
        |>.setPriority 42 0x20 |>.setPriority 7 0x40
        |>.raiseIrq 42 |>.raiseIrq 7
    let gCtlr := g0.gicdWriteSecure 0x0 0x6
    let gWrite := g0.gicdWriteNonSecure 0x0 0x0
    let gNsPrio := g0.gicdWriteNonSecure 0x428 0x11223344
    let gNsGroup := g0.gicdWriteNonSecure 0x84 0
    let gNsEnable := g0.gicdWriteNonSecure 0x184 0xFFFFFFFF
    let gNsPending := g0.gicdWriteNonSecure 0x284 0xFFFFFFFF
    gCtlr.gicdReadSecure 0x0 = 0x6 ∧
    gCtlr.gicdReadNonSecure 0x0 = 0x2 ∧
    g0.gicdReadSecure 0x84 = 0xFFFFFFFF ∧
    g0.gicdReadNonSecure 0x84 = 0xFFFFFBFF ∧
    g0.gicdReadSecure 0xD04 = 0x400 ∧
    g0.gicdReadNonSecure 0xD04 = 0 ∧
    g0.gicdReadSecure 0x104 = 0xFFFFFFFF ∧
    g0.gicdReadNonSecure 0x104 = 0xFFFFFBFF ∧
    g0.gicdReadSecure 0x204 = 0x400 ∧
    g0.gicdReadNonSecure 0x204 = 0 ∧
    g0.gicdReadNonSecure 0x200 = 0x80 ∧
    gWrite.distributorEnabled = false ∧
    gWrite.secureGroup1Enabled = true ∧
    gWrite.group0Enabled = false ∧ gWrite.ds = false ∧
    gWrite.gicdReadSecure 0x0 = 0x4 ∧
    gNsPrio.irqPriority 40 = 0x44 ∧ gNsPrio.irqPriority 41 = 0x33 ∧
    gNsPrio.irqPriority 42 = 0x20 ∧ gNsPrio.irqPriority 43 = 0x11 ∧
    getWord32 gNsGroup.group1 1 = 0x400 ∧
    gNsGroup.gicdReadNonSecure 0x84 = 0 ∧
    gNsGroup.gicdReadSecure 0x84 = 0x400 ∧
    getWord32 gNsEnable.enabled 1 = 0x400 ∧
    getWord32 gNsPending.pending 1 = 0x400 := by
  native_decide

theorem gic_secure_nonsecure_priority_views :
    let gF : GicState :=
      ({} : GicState).setGroup0Enabled true |>.setGroup 7 false
        |>.setPriority 7 0x40 |>.raiseIrq 7
        |>.setPriorityMaskFor false 0x50 |>.setPriorityMaskFor true 0x30
    let gF2 := gF.setPriorityMaskFor false 0x30
      |>.setPriorityMaskFor true 0x50
    let gS : GicState :=
      ({} : GicState).setGroup 8 true |>.setGroupSecure 8 true
        |>.setSecureGroup1Enabled true |>.setPriority 8 0x40
        |>.raiseIrq 8 |>.setPriorityMaskFor false 0xFF
        |>.setPriorityMaskFor true 0x30
    let gS2 := gS.setPriorityMaskFor true 0x50
    let ackS := gS2.acknowledgeSecureIrq
    let gR : GicState :=
      ({} : GicState).setGroupSecure 7 true |>.setSecureGroup1Enabled true
        |>.raiseIrq 7 |>.setPriority 7 0x40
    let gR2 := gR.gicrWriteNonSecure 0x10404 0x11223344
    let gR3 := gR.gicrWriteNonSecure 0x10180 0xFFFFFFFF
    let gR4 := gR.gicrWriteNonSecure 0x10280 0xFFFFFFFF
    let gR5 := gR.gicrWriteNonSecure 0x10080 0
    gF.priorityMask = 0x50 ∧ gF.priorityMaskSecure = 0x30 ∧
    gF.priorityMaskFor false = 0x50 ∧ gF.priorityMaskFor true = 0x30 ∧
    gF.pendingFiq? = some 7 ∧ gF.pendingSecureFiq? = none ∧
    gF2.pendingFiq? = none ∧ gF2.pendingSecureFiq? = some 7 ∧
    gF2.pendingFiqForSecurity? false = none ∧
    gF2.pendingFiqForSecurity? true = some 7 ∧
    gS.pendingIrq? = none ∧ gS.pendingSecureIrq? = none ∧
    gS2.pendingIrq? = none ∧ gS2.pendingSecureIrq? = some 8 ∧
    gS2.pendingIrqForSecurity? false = none ∧
    gS2.pendingIrqForSecurity? true = some 8 ∧
    ackS.1 = some 8 ∧ (ackS.2.active &&& gicBit 8) ≠ 0 ∧
    gR.gicrReadSecure 0x10080 = 0xFFFFFFFF ∧
    gR.gicrReadNonSecure 0x10080 = 0xFFFFFF7F ∧
    gR.gicrReadSecure 0x10100 = 0xFFFFFFFF ∧
    gR.gicrReadNonSecure 0x10100 = 0xFFFFFF7F ∧
    gR.gicrReadSecure 0x10200 = 0x80 ∧
    gR.gicrReadNonSecure 0x10200 = 0 ∧
    gR.gicrReadSecure 0x10404 = 0x40808080 ∧
    gR.gicrReadNonSecure 0x10404 = 0x00808080 ∧
    gR2.irqPriority 4 = 0x44 ∧ gR2.irqPriority 5 = 0x33 ∧
    gR2.irqPriority 6 = 0x22 ∧ gR2.irqPriority 7 = 0x40 ∧
    getWord32 gR3.enabled 0 = 0x80 ∧
    getWord32 gR4.pending 0 = 0x80 ∧
    getWord32 gR5.group1 0 = 0x80 := by
  native_decide

theorem gic_per_interrupt_secure_nonsecure_priority_split :
    let base : GicState :=
      ({} : GicState).setGroup 7 true |>.setGroup 8 true
        |>.setGroupSecure 8 true |>.setSecureGroup1Enabled true
        |>.setPriorityFor false 7 0x40 |>.setPriorityFor true 7 0x60
        |>.setPriorityFor false 8 0x80 |>.setPriorityFor true 8 0x20
        |>.raiseIrq 7 |>.raiseIrq 8
    let gNsMask := base.setPriorityMaskFor false 0x30
    let gSecMask := base.setPriorityMaskFor true 0x10
    let gShowSec := base.gicdWriteSecure 0x404 0x10203040
    let gShowNs := base.gicdWriteNonSecure 0x404 0x11223344
    let gR1 := base.gicrWriteSecure 0x10404 0x01020304
    let gR2 := base.gicrWriteNonSecure 0x10404 0x11223344
    let ackS := base.acknowledgeSecureIrq
    gicNumPriorityBanks = 2 ∧
    base.pendingIrq? = some 7 ∧
    base.pendingSecureIrq? = some 8 ∧
    base.irqPriority 7 = 0x40 ∧ base.irqPrioritySecure 7 = 0x60 ∧
    base.irqPriority 8 = 0x80 ∧ base.irqPrioritySecure 8 = 0x20 ∧
    base.gicdReadSecure 0x404 = 0x60808080 ∧
    base.gicdReadNonSecure 0x404 = 0x40808080 ∧
    base.gicdReadSecure 0x408 = 0x80808020 ∧
    base.gicdReadNonSecure 0x408 = 0x80808000 ∧
    base.gicrReadSecure 0x10404 = 0x60808080 ∧
    base.gicrReadNonSecure 0x10404 = 0x40808080 ∧
    base.gicrReadSecure 0x10408 = 0x80808020 ∧
    base.gicrReadNonSecure 0x10408 = 0x80808000 ∧
    gNsMask.pendingIrq? = none ∧ gNsMask.pendingSecureIrq? = some 8 ∧
    gSecMask.pendingIrq? = some 7 ∧ gSecMask.pendingSecureIrq? = none ∧
    gShowSec.irqPrioritySecure 7 = 0x10 ∧
    gShowSec.irqPriority 7 = 0x40 ∧
    gShowNs.irqPriority 4 = 0x44 ∧ gShowNs.irqPriority 5 = 0x33 ∧
    gShowNs.irqPriority 6 = 0x22 ∧ gShowNs.irqPriority 7 = 0x11 ∧
    gShowNs.irqPrioritySecure 4 = 0x80 ∧
    gShowNs.irqPrioritySecure 7 = 0x60 ∧
    gR1.irqPrioritySecure 4 = 0x04 ∧ gR1.irqPrioritySecure 7 = 0x01 ∧
    gR1.irqPriority 7 = 0x40 ∧
    gR2.irqPriority 4 = 0x44 ∧ gR2.irqPriority 7 = 0x11 ∧
    gR2.irqPrioritySecure 7 = 0x60 ∧
    ackS.1 = some 8 ∧
    ackS.2.runningPrioritySecure = 0x20 ∧
    ackS.2.runningPriority = 0xFF ∧
    (ackS.2.eoi 8).runningPrioritySecure = 0xFF := by
  native_decide

end Arm64
