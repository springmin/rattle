-- SPDX-License-Identifier: Apache-2.0
import Arm64.Exec.Step
import Arm64.State.Mmu
import Arm64.State.System

namespace Arm64

/-- Stage-1 translation for an explicit access privilege, applying the
    effective FEAT_NV1, FEAT_PAN and FEAT_PAN3 permission controls. -/
def translateStage1For (m : MachineState) (va : UInt64) (access : AccessType)
    (priv : AccessPrivilege) : TranslationResult :=
  translateAccessWithControls .g4k m.sys.ttbr0El1 m.cpu.mem va access priv
    (nv1Stage1Enabled m) (dataPanEnabled m) (dataEpanEnabled m)

private def tlbEntryPermitted (m : MachineState) (e : TlbEntry)
    (access : AccessType) (priv : AccessPrivilege) : Bool :=
  checkPermissionWithPanNv1 e.attrs access priv (nv1Stage1Enabled m)
    (dataPanEnabled m) (dataEpanEnabled m)

private def translateStage1 (m : MachineState) (va : UInt64)
    (access : AccessType) (priv : AccessPrivilege) : TranslationResult :=
  translateStage1For m va access priv

inductive AccessOutcome where
  | ok (value : UInt64) (m : MachineState)
  | fault (m : MachineState) (f : TranslationFault)

/-- Data Abort ESR base and common stage-1 fault encodings. -/
def dataAbortEsrBase : UInt32 := 0x90000000
def dataAbortEsrInvalidDescriptor : UInt32 := 0x90000004
def dataAbortEsrPermission : UInt32 := 0x9000000F
def dataAbortEsrTagCheck : UInt32 := 0x90000011

/-- Data Abort ESR for an MTE TagCheck fault, including the WnR bit for stores. -/
def dataAbortEsrTagCheckWrite (isWrite : Bool) : UInt32 :=
  dataAbortEsrTagCheck ||| (if isWrite then (0x40 : UInt32) else 0)

/-- Simplified data-abort ESR_EL1 for a stage-1 translation fault. -/
def dataAbortEsr (f : TranslationFault) : UInt32 :=
  let dfsc : UInt32 :=
    match f with
    | .invalidDescriptor => 0x04
    | .accessFlag => 0x08
    | .permission => 0x0F
    | .addressSize => 0x00
    | .externalAbort => 0x10
    | .tagCheck => 0x11
  dataAbortEsrBase ||| dfsc

/-- Route a translation/data fault, using SyncExternalAbortTarget (including
    HCR_EL2.TEA and SCR_EL3.EA) for external aborts. -/
def translationFaultState (m : MachineState) (f : TranslationFault) (va : UInt64) : MachineState :=
  if f == .externalAbort then
    takeSynchronousExternalAbort m (dataAbortEsr f) va
  else
    takeException m .synchronous (svcSource m.sys.pstate) (dataAbortEsr f) va

/-- Load 64 bits through stage-1 MMU when enabled; faults enter the synchronous vector. -/
def mmuLoad64 (m : MachineState) (va : UInt64) : AccessOutcome :=
  if !mmuEnabled m.sys.sctlrEl1 then
    .ok (m.cpu.mem.read64 va) m
  else
    let priv := dataAccessPrivilege m
    match translateStage1 m va .read priv with
    | .ok pa _ => .ok (m.cpu.mem.read64 pa) m
    | .fault f =>
        let m' := translationFaultState m f va
        .fault m' f

/-- Store 64 bits through stage-1 MMU when enabled; faults enter the synchronous vector. -/
def mmuStore64 (m : MachineState) (va value : UInt64) : AccessOutcome :=
  if !mmuEnabled m.sys.sctlrEl1 then
    .ok 0 { m with cpu := { m.cpu with mem := m.cpu.mem.write64 va value } }
  else
    let priv := dataAccessPrivilege m
    match translateStage1 m va .write priv with
    | .ok pa _ =>
        .ok 0 { m with cpu := { m.cpu with mem := m.cpu.mem.write64 pa value } }
    | .fault f =>
        let m' := translationFaultState m f va
        .fault m' f


/-- MMU load with a 4 KiB TLB cache in `MachineState.tlb`. -/
def mmuLoad64Cached (m : MachineState) (va : UInt64) : AccessOutcome :=
  if !mmuEnabled m.sys.sctlrEl1 then
    .ok (m.cpu.mem.read64 va) m
  else
    let priv := dataAccessPrivilege m
    match m.tlb.lookup va with
    | some e =>
        if tlbEntryPermitted m e .read priv then
          .ok (m.cpu.mem.read64 (e.paPage ||| (va &&& 0xFFF))) m
        else
          .fault (translationFaultState m .permission va) .permission
    | none =>
        match translateStage1 m va .read priv with
        | .ok pa attrs =>
            let tlb' := m.tlb.insert va pa attrs
            .ok (m.cpu.mem.read64 pa) { m with tlb := tlb' }
        | .fault f =>
            let m' := translationFaultState m f va
            .fault m' f

/-- MMU store with a 4 KiB TLB cache in `MachineState.tlb`. -/
def mmuStore64Cached (m : MachineState) (va value : UInt64) : AccessOutcome :=
  if !mmuEnabled m.sys.sctlrEl1 then
    .ok 0 { m with cpu := { m.cpu with mem := m.cpu.mem.write64 va value } }
  else
    let priv := dataAccessPrivilege m
    match m.tlb.lookup va with
    | some e =>
        if tlbEntryPermitted m e .write priv then
          let pa := e.paPage ||| (va &&& 0xFFF)
          .ok 0 { m with cpu := { m.cpu with mem := m.cpu.mem.write64 pa value } }
        else
          .fault (translationFaultState m .permission va) .permission
    | none =>
        match translateStage1 m va .write priv with
        | .ok pa attrs =>
            let tlb' := m.tlb.insert va pa attrs
            .ok 0 { m with tlb := tlb', cpu := { m.cpu with mem := m.cpu.mem.write64 pa value } }
        | .fault f =>
            let m' := translationFaultState m f va
            .fault m' f


/-- MMU 32-bit load with TLB. -/
def mmuLoad32Cached (m : MachineState) (va : UInt64) : AccessOutcome :=
  if !mmuEnabled m.sys.sctlrEl1 then
    .ok (m.cpu.mem.read32 va).toUInt64 m
  else
    let priv := dataAccessPrivilege m
    match m.tlb.lookup va with
    | some e =>
        if tlbEntryPermitted m e .read priv then
          .ok (m.cpu.mem.read32 (e.paPage ||| (va &&& 0xFFF))).toUInt64 m
        else
          .fault (translationFaultState m .permission va) .permission
    | none =>
        match translateStage1 m va .read priv with
        | .ok pa attrs =>
            let tlb' := m.tlb.insert va pa attrs
            .ok (m.cpu.mem.read32 pa).toUInt64 { m with tlb := tlb' }
        | .fault f =>
            let m' := translationFaultState m f va
            .fault m' f

/-- MMU 32-bit store with TLB. -/
def mmuStore32Cached (m : MachineState) (va value : UInt64) : AccessOutcome :=
  if !mmuEnabled m.sys.sctlrEl1 then
    .ok 0 { m with cpu := { m.cpu with mem := m.cpu.mem.write32 va value.toUInt32 } }
  else
    let priv := dataAccessPrivilege m
    match m.tlb.lookup va with
    | some e =>
        if tlbEntryPermitted m e .write priv then
          let pa := e.paPage ||| (va &&& 0xFFF)
          .ok 0 { m with cpu := { m.cpu with mem := m.cpu.mem.write32 pa value.toUInt32 } }
        else
          .fault (translationFaultState m .permission va) .permission
    | none =>
        match translateStage1 m va .write priv with
        | .ok pa attrs =>
            let tlb' := m.tlb.insert va pa attrs
            .ok 0 { m with tlb := tlb', cpu := { m.cpu with mem := m.cpu.mem.write32 pa value.toUInt32 } }
        | .fault f =>
            let m' := translationFaultState m f va
            .fault m' f


private def readN (mem : Memory) (pa : UInt64) : Nat → UInt64
  | 0 => 0
  | n + 1 => (mem.read8 (pa + UInt64.ofNat n)).toUInt64 <<< UInt64.ofNat (8 * n) ||| readN mem pa n

private def writeN (mem : Memory) (pa v : UInt64) : Nat → Memory
  | 0 => mem
  | n + 1 =>
      let b := UInt8.ofNat ((v >>> UInt64.ofNat (8 * n)) &&& 0xFF).toNat
      writeN (mem.write8 (pa + UInt64.ofNat n) b) pa v n

/-- Generic 1/2/4/8-byte MMU load with TLB caching and explicit privilege
    (used by LDTR/STTR under FEAT_UAO). -/
def mmuLoadSizedPriv (m : MachineState) (va : UInt64) (size : Nat)
    (priv : AccessPrivilege) : AccessOutcome :=
  if !mmuEnabled m.sys.sctlrEl1 then
    .ok (readN m.cpu.mem va size) m
  else
    match m.tlb.lookup va with
    | some e =>
        if tlbEntryPermitted m e .read priv then
          .ok (readN m.cpu.mem (e.paPage ||| (va &&& 0xFFF)) size) m
        else
          .fault (translationFaultState m .permission va) .permission
    | none =>
        match translateStage1 m va .read priv with
        | .ok pa attrs =>
            let tlb' := m.tlb.insert va pa attrs
            .ok (readN m.cpu.mem pa size) { m with tlb := tlb' }
        | .fault f =>
            let m' := translationFaultState m f va
            .fault m' f

/-- Generic 1/2/4/8-byte MMU store with TLB caching and explicit privilege. -/
def mmuStoreSizedPriv (m : MachineState) (va value : UInt64) (size : Nat)
    (priv : AccessPrivilege) : AccessOutcome :=
  if !mmuEnabled m.sys.sctlrEl1 then
    .ok 0 { m with cpu := { m.cpu with mem := writeN m.cpu.mem va value size } }
  else
    match m.tlb.lookup va with
    | some e =>
        if tlbEntryPermitted m e .write priv then
          let pa := e.paPage ||| (va &&& 0xFFF)
          .ok 0 { m with cpu := { m.cpu with mem := writeN m.cpu.mem pa value size } }
        else
          .fault (translationFaultState m .permission va) .permission
    | none =>
        match translateStage1 m va .write priv with
        | .ok pa attrs =>
            let tlb' := m.tlb.insert va pa attrs
            .ok 0 { m with tlb := tlb', cpu := { m.cpu with mem := writeN m.cpu.mem pa value size } }
        | .fault f =>
            let m' := translationFaultState m f va
            .fault m' f

/-- Generic 1/2/4/8-byte MMU load with TLB caching. -/
def mmuLoadSized (m : MachineState) (va : UInt64) (size : Nat) : AccessOutcome :=
  mmuLoadSizedPriv m va size (dataAccessPrivilege m)

/-- Generic 1/2/4/8-byte MMU store with TLB caching. -/
def mmuStoreSized (m : MachineState) (va value : UInt64) (size : Nat) : AccessOutcome :=
  mmuStoreSizedPriv m va value size (dataAccessPrivilege m)


inductive WideAccessOutcome where
  | ok (lo hi : UInt64) (m : MachineState)
  | fault (m : MachineState) (f : TranslationFault)

def mmuLoad128Cached (m : MachineState) (va : UInt64) : WideAccessOutcome :=
  match mmuLoad64Cached m va with
  | .ok lo m1 =>
      match mmuLoad64Cached m1 (va + 8) with
      | .ok hi m2 => .ok lo hi m2
      | .fault m2 f => .fault m2 f
  | .fault m1 f => .fault m1 f

def mmuStore128Cached (m : MachineState) (va lo hi : UInt64) : AccessOutcome :=
  match mmuStore64Cached m va lo with
  | .ok _ m1 =>
      match mmuStore64Cached m1 (va + 8) hi with
      | .ok _ m2 => .ok 0 m2
      | .fault m2 f => .fault m2 f
  | .fault m1 f => .fault m1 f

end Arm64
