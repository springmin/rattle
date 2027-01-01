-- SPDX-License-Identifier: Apache-2.0
import Arm64.Exec.Step
import Arm64.State.Mmu
import Arm64.State.System

namespace Arm64

/-- Stage-1 translation for an explicit access privilege, applying the
    effective FEAT_NV1, FEAT_PAN/FEAT_PAN3 controls, hardware AF/dirty
    controls from the active TCR, and selecting VMSAv9-128 descriptors when
    D128 is active. Returns the possibly updated descriptor memory. -/
def translateStage1ForUpdate (m : MachineState) (va : UInt64) (access : AccessType)
    (priv : AccessPrivilege) : TranslationResult × Memory :=
  let (ha, hd, haft) := stage1HafControls m
  if d128Enabled m then
    match stage1D128Setup m with
    | some (g, ttbr, w) =>
        translateAccessD128WithHwUpdate g ttbr m.cpu.mem va access priv
          (nv1Stage1Enabled m) (dataPanEnabled m) (dataEpanEnabled m)
          (s1PermConfig m) w ha hd haft
    | none => (.fault (.translationAt 0), m.cpu.mem)
  else
    let inEl2Regime := m.sys.currentEl == .el2 ||
      (m.sys.currentEl == .el0 && elIsInHost m .el0)
    let tcr := if m.sys.currentEl == .el3 then m.sys.tcrEl3
               else if inEl2Regime then m.sys.tcrEl2
               else m.sys.tcrEl1
    let ttbr := if m.sys.currentEl == .el3 then m.sys.ttbr0El3
                else if inEl2Regime then m.sys.ttbr0El2
                else m.sys.ttbr0El1
    let g := (decodeTcrGranule tcr).getD .g4k
    translateAccessWithConfigHwUpdate g ttbr m.cpu.mem va access priv
      (nv1Stage1Enabled m) (dataPanEnabled m) (dataEpanEnabled m) (s1PermConfig m)
      ha hd haft

/-- Stage-1 translation for an explicit access privilege (result-only view). -/
def translateStage1For (m : MachineState) (va : UInt64) (access : AccessType)
    (priv : AccessPrivilege) : TranslationResult :=
  (translateStage1ForUpdate m va access priv).1

private def tlbEntryPermitted (m : MachineState) (e : TlbEntry)
    (access : AccessType) (priv : AccessPrivilege) : Bool :=
  checkPermissionFull e.attrs access priv (nv1Stage1Enabled m)
    (dataPanEnabled m) (dataEpanEnabled m) (s1PermConfig m)

inductive AccessOutcome where
  | ok (value : UInt64) (m : MachineState)
  | fault (m : MachineState) (f : TranslationFault)

/-- Data Abort ESR base and common stage-1 fault encodings. -/
def dataAbortEsrBase : UInt32 := 0x90000000
def dataAbortEsrInvalidDescriptor : UInt32 := 0x90000004
def dataAbortEsrPermission : UInt32 := 0x9000000F
def dataAbortEsrTagCheck : UInt32 := 0x90000011
def dataAbortEsrAlignment : UInt32 := 0x90000021
def dataAbortEsrWriteBit : UInt32 := 0x40

/-- Data Abort ESR for an MTE TagCheck fault, including the WnR bit for stores. -/
def dataAbortEsrTagCheckWrite (isWrite : Bool) : UInt32 :=
  dataAbortEsrTagCheck ||| (if isWrite then (0x40 : UInt32) else 0)

/-- Encode a long-descriptor FSC for a lookup level, including the D128
    level -2 and level -1 special encodings. -/
def leveledFsc (base neg2 neg1 : UInt32) (level : Int) : UInt32 :=
  if level == -2 then neg2
  else if level == -1 then neg1
  else if level < 0 then base
  else base ||| UInt32.ofNat (level.toNat % 4)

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
    | .alignment => 0x21
    | .translationAt level => leveledFsc 0x04 0x2A 0x2B level
    | .addressSizeAt level => leveledFsc 0x00 0x2C 0x29 level
    | .accessFlagAt level => leveledFsc 0x08 0x08 0x08 level
    | .permissionAt level => leveledFsc 0x0C 0x0C 0x0C level
  dataAbortEsrBase ||| dfsc

/-- Data Abort ESR including the WnR bit for store-side accesses. -/
def dataAbortEsrForAccess (f : TranslationFault) (isWrite : Bool) : UInt32 :=
  dataAbortEsr f ||| (if isWrite then dataAbortEsrWriteBit else 0)

/-- Instruction Abort ESR base for an abort taken from a lower Exception level
    (EC=0x20) and for one taken without a change of Exception level (EC=0x21). -/
def instructionAbortEsrBase : UInt32 := 0x80000000
def instructionAbortEsrSameElBase : UInt32 := 0x84000000
def instructionAbortEsrInvalidDescriptor : UInt32 := 0x80000004
def instructionAbortEsrPermission : UInt32 := 0x8000000F

/-- Instruction Abort ESR with the given fault status code. The IFSC uses the
    same lower-six-bit encoding as DFSC. -/
def instructionAbortEsr (f : TranslationFault) : UInt32 :=
  instructionAbortEsrBase ||| (dataAbortEsr f &&& 0x3F)

def instructionAbortEsrSameEl (f : TranslationFault) : UInt32 :=
  instructionAbortEsrSameElBase ||| (dataAbortEsr f &&& 0x3F)

/-- Instruction Abort ESR choosing EC=0x20 for a lower-EL target or EC=0x21
    when the abort is taken to the current Exception level. -/
def instructionAbortEsrForTarget (m : MachineState)
    (target : ExceptionLevel) (f : TranslationFault) : UInt32 :=
  if m.sys.currentEl == target then instructionAbortEsrSameEl f
  else instructionAbortEsr f

/-- Route an instruction-fetch translation fault as an Instruction Abort.
    External aborts use SyncExternalAbortTarget; other faults use ordinary
    synchronous routing to EL1/EL2/EL3. -/
def instructionAbortFaultState (m : MachineState) (f : TranslationFault)
    (va : UInt64) : MachineState :=
  let target :=
    if f == .externalAbort then syncExternalAbortTarget m
    else synchronousExceptionTarget m
  let esr := instructionAbortEsrForTarget m target f
  if f == .externalAbort then
    takeSynchronousExternalAbort m esr va
  else
    takeException m .synchronous (svcSource m.sys.pstate) esr va

/-- Route a translation/data fault, using SyncExternalAbortTarget (including
    HCR_EL2.TEA and SCR_EL3.EA) for external aborts. -/
def translationFaultState (m : MachineState) (f : TranslationFault) (va : UInt64) : MachineState :=
  if f == .externalAbort then
    takeSynchronousExternalAbort m (dataAbortEsr f) va
  else
    takeException m .synchronous (svcSource m.sys.pstate) (dataAbortEsr f) va

/-- Route a translation/data fault with an explicit WnR fault-side flag. -/
def translationFaultStateForAccess (m : MachineState) (f : TranslationFault)
    (va : UInt64) (isWrite : Bool) : MachineState :=
  let esr := dataAbortEsrForAccess f isWrite
  if f == .externalAbort then
    takeSynchronousExternalAbort m esr va
  else
    takeException m .synchronous (svcSource m.sys.pstate) esr va

/-- Load 64 bits through stage-1 MMU when enabled; faults enter the synchronous vector. -/
def mmuLoad64 (m : MachineState) (va : UInt64) : AccessOutcome :=
  if !mmuEnabledForMachine m then
    .ok (m.cpu.mem.read64 va) m
  else
    let priv := dataAccessPrivilege m
    let (tr, mem') := translateStage1ForUpdate m va .read priv
    let mMem := { m with cpu := { m.cpu with mem := mem' } }
    match tr with
    | .ok pa _ => .ok (mMem.cpu.mem.read64 pa) mMem
    | .fault f =>
        let m' := translationFaultState mMem f va
        .fault m' f

/-- Store 64 bits through stage-1 MMU when enabled; faults enter the synchronous vector. -/
def mmuStore64 (m : MachineState) (va value : UInt64) : AccessOutcome :=
  if !mmuEnabledForMachine m then
    .ok 0 { m with cpu := { m.cpu with mem := m.cpu.mem.write64 va value } }
  else
    let priv := dataAccessPrivilege m
    let (tr, mem') := translateStage1ForUpdate m va .write priv
    let mMem := { m with cpu := { m.cpu with mem := mem' } }
    match tr with
    | .ok pa _ =>
        .ok 0 { mMem with cpu := { mMem.cpu with mem := mMem.cpu.mem.write64 pa value } }
    | .fault f =>
        let m' := translationFaultState mMem f va
        .fault m' f


/-- MMU load with a 4 KiB TLB cache in `MachineState.tlb`. -/
def mmuLoad64Cached (m : MachineState) (va : UInt64) : AccessOutcome :=
  if !mmuEnabledForMachine m then
    .ok (m.cpu.mem.read64 va) m
  else
    let priv := dataAccessPrivilege m
    match (if stage1HwUpdateActive m then none else m.tlb.lookup va) with
    | some e =>
        if tlbEntryPermitted m e .read priv then
          .ok (m.cpu.mem.read64 (e.paPage ||| (va &&& 0xFFF))) m
        else
          .fault (translationFaultState m .permission va) .permission
    | none =>
        let (tr, mem') := translateStage1ForUpdate m va .read priv
        let mMem := { m with cpu := { m.cpu with mem := mem' } }
        match tr with
        | .ok pa attrs =>
            let tlb' := mMem.tlb.insert va pa attrs
            .ok (mMem.cpu.mem.read64 pa) { mMem with tlb := tlb' }
        | .fault f =>
            let m' := translationFaultState mMem f va
            .fault m' f

/-- MMU store with a 4 KiB TLB cache in `MachineState.tlb`. -/
def mmuStore64Cached (m : MachineState) (va value : UInt64) : AccessOutcome :=
  if !mmuEnabledForMachine m then
    .ok 0 { m with cpu := { m.cpu with mem := m.cpu.mem.write64 va value } }
  else
    let priv := dataAccessPrivilege m
    match (if stage1HwUpdateActive m then none else m.tlb.lookup va) with
    | some e =>
        if tlbEntryPermitted m e .write priv then
          let pa := e.paPage ||| (va &&& 0xFFF)
          .ok 0 { m with cpu := { m.cpu with mem := m.cpu.mem.write64 pa value } }
        else
          .fault (translationFaultState m .permission va) .permission
    | none =>
        let (tr, mem') := translateStage1ForUpdate m va .write priv
        let mMem := { m with cpu := { m.cpu with mem := mem' } }
        match tr with
        | .ok pa attrs =>
            let tlb' := mMem.tlb.insert va pa attrs
            .ok 0 { mMem with tlb := tlb', cpu := { mMem.cpu with mem := mMem.cpu.mem.write64 pa value } }
        | .fault f =>
            let m' := translationFaultState mMem f va
            .fault m' f


/-- MMU 32-bit load with TLB. -/
def mmuLoad32Cached (m : MachineState) (va : UInt64) : AccessOutcome :=
  if !mmuEnabledForMachine m then
    .ok (m.cpu.mem.read32 va).toUInt64 m
  else
    let priv := dataAccessPrivilege m
    match (if stage1HwUpdateActive m then none else m.tlb.lookup va) with
    | some e =>
        if tlbEntryPermitted m e .read priv then
          .ok (m.cpu.mem.read32 (e.paPage ||| (va &&& 0xFFF))).toUInt64 m
        else
          .fault (translationFaultState m .permission va) .permission
    | none =>
        let (tr, mem') := translateStage1ForUpdate m va .read priv
        let mMem := { m with cpu := { m.cpu with mem := mem' } }
        match tr with
        | .ok pa attrs =>
            let tlb' := mMem.tlb.insert va pa attrs
            .ok (mMem.cpu.mem.read32 pa).toUInt64 { mMem with tlb := tlb' }
        | .fault f =>
            let m' := translationFaultState mMem f va
            .fault m' f

/-- MMU 32-bit store with TLB. -/
def mmuStore32Cached (m : MachineState) (va value : UInt64) : AccessOutcome :=
  if !mmuEnabledForMachine m then
    .ok 0 { m with cpu := { m.cpu with mem := m.cpu.mem.write32 va value.toUInt32 } }
  else
    let priv := dataAccessPrivilege m
    match (if stage1HwUpdateActive m then none else m.tlb.lookup va) with
    | some e =>
        if tlbEntryPermitted m e .write priv then
          let pa := e.paPage ||| (va &&& 0xFFF)
          .ok 0 { m with cpu := { m.cpu with mem := m.cpu.mem.write32 pa value.toUInt32 } }
        else
          .fault (translationFaultState m .permission va) .permission
    | none =>
        let (tr, mem') := translateStage1ForUpdate m va .write priv
        let mMem := { m with cpu := { m.cpu with mem := mem' } }
        match tr with
        | .ok pa attrs =>
            let tlb' := mMem.tlb.insert va pa attrs
            .ok 0 { mMem with tlb := tlb', cpu := { mMem.cpu with mem := mMem.cpu.mem.write32 pa value.toUInt32 } }
        | .fault f =>
            let m' := translationFaultState mMem f va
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
  if !mmuEnabledForMachine m then
    .ok (readN m.cpu.mem va size) m
  else
    match (if stage1HwUpdateActive m then none else m.tlb.lookup va) with
    | some e =>
        if tlbEntryPermitted m e .read priv then
          .ok (readN m.cpu.mem (e.paPage ||| (va &&& 0xFFF)) size) m
        else
          .fault (translationFaultState m .permission va) .permission
    | none =>
        let (tr, mem') := translateStage1ForUpdate m va .read priv
        let mMem := { m with cpu := { m.cpu with mem := mem' } }
        match tr with
        | .ok pa attrs =>
            let tlb' := mMem.tlb.insert va pa attrs
            .ok (readN mMem.cpu.mem pa size) { mMem with tlb := tlb' }
        | .fault f =>
            let m' := translationFaultState mMem f va
            .fault m' f

/-- Generic 1/2/4/8-byte MMU store with TLB caching and explicit privilege. -/
def mmuStoreSizedPriv (m : MachineState) (va value : UInt64) (size : Nat)
    (priv : AccessPrivilege) : AccessOutcome :=
  if !mmuEnabledForMachine m then
    .ok 0 { m with cpu := { m.cpu with mem := writeN m.cpu.mem va value size } }
  else
    match (if stage1HwUpdateActive m then none else m.tlb.lookup va) with
    | some e =>
        if tlbEntryPermitted m e .write priv then
          let pa := e.paPage ||| (va &&& 0xFFF)
          .ok 0 { m with cpu := { m.cpu with mem := writeN m.cpu.mem pa value size } }
        else
          .fault (translationFaultState m .permission va) .permission
    | none =>
        let (tr, mem') := translateStage1ForUpdate m va .write priv
        let mMem := { m with cpu := { m.cpu with mem := mem' } }
        match tr with
        | .ok pa attrs =>
            let tlb' := mMem.tlb.insert va pa attrs
            .ok 0 { mMem with tlb := tlb', cpu := { mMem.cpu with mem := writeN mMem.cpu.mem pa value size } }
        | .fault f =>
            let m' := translationFaultState mMem f va
            .fault m' f

/-- Generic 1/2/4/8-byte MMU load with TLB caching. -/
def mmuLoadSized (m : MachineState) (va : UInt64) (size : Nat) : AccessOutcome :=
  mmuLoadSizedPriv m va size (dataAccessPrivilege m)

/-- Generic 1/2/4/8-byte MMU store with TLB caching. -/
def mmuStoreSized (m : MachineState) (va value : UInt64) (size : Nat) : AccessOutcome :=
  mmuStoreSizedPriv m va value size (dataAccessPrivilege m)

/-- FEAT_MOPS byte load through stage-1 translation with an explicit access
    privilege (CPY option bit 1 selects the unprivileged privilege). -/
def mmuLoadByteMops (m : MachineState) (va : UInt64)
    (priv : AccessPrivilege) : AccessOutcome :=
  mmuLoadSizedPriv m va 1 priv

/-- FEAT_MOPS byte store through stage-1 translation with an explicit access
    privilege and WnR=1 on translation faults (CPY option bit 0 / SET bit 0
    select the unprivileged privilege). -/
def mmuStoreByteMops (m : MachineState) (va : UInt64) (value : UInt8)
    (priv : AccessPrivilege) : AccessOutcome :=
  if !mmuEnabledForMachine m then
    .ok 0 { m with cpu := { m.cpu with mem := m.cpu.mem.write8 va value } }
  else
    match (if stage1HwUpdateActive m then none else m.tlb.lookup va) with
    | some e =>
        if tlbEntryPermitted m e .write priv then
          let pa := e.paPage ||| (va &&& 0xFFF)
          .ok 0 { m with cpu := { m.cpu with mem := m.cpu.mem.write8 pa value } }
        else
          .fault (translationFaultStateForAccess m .permission va true) .permission
    | none =>
        let (tr, mem') := translateStage1ForUpdate m va .write priv
        let mMem := { m with cpu := { m.cpu with mem := mem' } }
        match tr with
        | .ok pa attrs =>
            let tlb' := mMem.tlb.insert va pa attrs
            .ok 0 { mMem with tlb := tlb', cpu := { mMem.cpu with mem := mMem.cpu.mem.write8 pa value } }
        | .fault f =>
            .fault (translationFaultStateForAccess mMem f va true) f

/-- Translate a FEAT_GCS 64-bit data access through the stage-1 MMU.
    GCS accesses are always 8-byte aligned (Alignment fault otherwise) and use
    AccessType_GCS, whose single model permission bit is descriptor[55].
    Returns the translated physical address in the `.ok` value field. -/
def mmuTranslateGcsPriv (m : MachineState) (va : UInt64) (isWrite : Bool)
    (priv : AccessPrivilege) : AccessOutcome :=
  if (va &&& 7) != 0 then
    .fault (translationFaultStateForAccess m .alignment va isWrite) .alignment
  else if !mmuEnabledForMachine m then
    .ok va m
  else
    let access : AccessType := if isWrite then .gcsWrite else .gcsRead
    match (if stage1HwUpdateActive m then none else m.tlb.lookup va) with
    | some e =>
        if checkPermissionFull e.attrs access priv (nv1Stage1Enabled m)
            (dataPanEnabled m) (dataEpanEnabled m) (s1PermConfig m) then
          .ok (e.paPage ||| (va &&& 0xFFF)) m
        else
          .fault (translationFaultStateForAccess m .permission va isWrite) .permission
    | none =>
        let (tr, mem') := translateStage1ForUpdate m va access priv
        let mMem := { m with cpu := { m.cpu with mem := mem' } }
        match tr with
        | .ok pa attrs =>
            let tlb' := mMem.tlb.insert va pa attrs
            .ok pa { mMem with tlb := tlb' }
        | .fault f =>
            .fault (translationFaultStateForAccess mMem f va isWrite) f

/-- Plan a sequence of GCS accesses: translate every address first, returning
    all PAs and the resulting state (including any TLB fills), or the state
    after the first Data Abort. This lets multi-word GCS records avoid partial
    architectural memory or pointer updates on a fault. -/
inductive GcsPlanOutcome where
  | ok (pas : List UInt64) (m : MachineState)
  | fault (m : MachineState) (f : TranslationFault)

def mmuPlanGcsAccesses (m : MachineState) (vas : List UInt64) (isWrite : Bool)
    (priv : AccessPrivilege) : GcsPlanOutcome :=
  let rec go (mAcc : MachineState) (pas : List UInt64) : List UInt64 → GcsPlanOutcome
    | [] => .ok pas.reverse mAcc
    | va :: rest =>
        match mmuTranslateGcsPriv mAcc va isWrite priv with
        | .ok pa m' => go m' (pa :: pas) rest
        | .fault m' f => .fault m' f
  go m [] vas

/-- Single 64-bit GCS load through the stage-1 MMU with explicit privilege. -/
def mmuLoad64GcsPriv (m : MachineState) (va : UInt64)
    (priv : AccessPrivilege) : AccessOutcome :=
  match mmuPlanGcsAccesses m [va] false priv with
  | .fault m' f => .fault m' f
  | .ok [pa] m' => .ok (m'.cpu.mem.read64 pa) m'
  | _ => .fault m .invalidDescriptor

/-- Single 64-bit GCS store through the stage-1 MMU with explicit privilege. -/
def mmuStore64GcsPriv (m : MachineState) (va value : UInt64)
    (priv : AccessPrivilege) : AccessOutcome :=
  match mmuPlanGcsAccesses m [va] true priv with
  | .fault m' f => .fault m' f
  | .ok [pa] m' =>
      .ok 0 { m' with cpu := { m'.cpu with mem := m'.cpu.mem.write64 pa value } }
  | _ => .fault m .invalidDescriptor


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
