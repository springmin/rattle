-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! sched_setattr(274)/sched_getattr(275): 56-byte sched_attr layout,
    nice clamping, policy/priority validation, size handling and permission
    checks. -/

def saDecodeState (nr pid attr size flags : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) pid
      |>.set (x 1) attr
      |>.set (x 2) size
      |>.set (x 3) flags }

def saConstCheck : Bool :=
  sysSchedSetattr == 274 && sysSchedGetattr == 275 &&
  schedAttrSize == 56 && schedAttrPolicyOffset == 4 &&
  schedAttrFlagsOffset == 8 && schedAttrNiceOffset == 16 &&
  schedAttrPriorityOffset == 20 &&
  schedAttrUtilMinOffset == 48 && schedAttrUtilMaxOffset == 52 &&
  decodeSyscall (saDecodeState 274 0 0x6000 0 0) ==
    .schedSetattr 0 0x6000 0 &&
  decodeSyscall (saDecodeState 275 0 0x7000 56 0) ==
    .schedGetattr 0 0x7000 56 0

theorem sched_attr_constants_and_decode : saConstCheck = true := by
  native_decide

def saWriteAttr (m : Memory) (addr size policy flags niceBits prio : UInt64) :
    Memory :=
  let m := m.write32 addr size.toUInt32
  let m := m.write32 (addr + 4) policy.toUInt32
  let m := m.write64 (addr + 8) flags
  let m := m.write32 (addr + 16) niceBits.toUInt32
  m.write32 (addr + 20) prio.toUInt32

def saMem : Memory :=
  let m := Memory.zero
  let m := saWriteAttr m 0x6000 56 0 0 5 0
  let m := saWriteAttr m 0x6040 56 0 0 40 0
  let m := saWriteAttr m 0x6080 56 0 0 0xFFFFFFD8 0
  let m := saWriteAttr m 0x60C0 56 0 0 0 1
  let m := saWriteAttr m 0x6100 56 0 0x100 0 0
  let m := saWriteAttr m 0x6140 40 0 0 0 0
  let m := saWriteAttr m 0x6180 56 99 0 0 0
  let m := saWriteAttr m 0x61C0 56 1 0 0 10
  let m := saWriteAttr m 0x6200 56 3 0 0 0
  let m := saWriteAttr m 0x6240 56 0 0 0 0
  let m := m.write8 0x7038 0xAA
  let m := m.write8 0x7130 0xAA
  m.write8 0x7238 0xAA

def saSetup : ProcessTable :=
  let (t, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := saMem } } }
  t

private def saReadAttrTo (t : ProcessTable) (pid attr size flags : UInt64) :
    ProcessTable × UInt64 :=
  t.applySyscall 1 (.schedGetattr pid attr size flags)

def saCheck : Bool :=
  let t := saSetup
  let (t1, rSet5) := t.applySyscall 1 (.schedSetattr 0 0x6000 0)
  let (t2, rGet5) := saReadAttrTo t1 0 0x7000 56 0
  let mem5Ok := match t2.find? 1 with
    | none => false
    | some p =>
        let m := p.machine.cpu.mem
        m.read32 0x7000 == 56 && m.read32 0x7004 == 0 &&
        m.read64 0x7008 == 0 && m.read32 0x7010 == 5 &&
        m.read32 0x7014 == 0 && m.read64 0x7018 == 0 &&
        m.read64 0x7020 == 0 && m.read64 0x7028 == 0 &&
        m.read64 0x7030 == 0 && p.nice == 5 &&
        m.read8 0x7038 == 0xAA
  let (t3, rSet40) := t2.applySyscall 1 (.schedSetattr 0 0x6040 0)
  let (t4, rGet40) := saReadAttrTo t3 0 0x7000 56 0
  let nice40Ok := match t4.find? 1 with
    | none => false
    | some p => p.nice == 19 &&
        p.machine.cpu.mem.read32 0x7010 == 19
  let (t5, rSetNeg) := t4.applySyscall 1 (.schedSetattr 0 0x6080 0)
  let (t6, rGetNeg) := saReadAttrTo t5 0 0x7000 56 0
  let niceNegOk := match t6.find? 1 with
    | none => false
    | some p =>
        p.nice == -20 &&
        int32OfUInt64 ((p.machine.cpu.mem.read32 0x7010).toUInt64) == -20
  let (t7, rSetBatch) := t6.applySyscall 1 (.schedSetattr 0 0x6200 0)
  let (t8, rGetBatch) := saReadAttrTo t7 0 0x7000 56 0
  let batchOk := match t8.find? 1 with
    | none => false
    | some p =>
        p.schedPolicy == schedBatch && p.schedPriority == 0 &&
        p.machine.cpu.mem.read32 0x7004 == 3
  let (t9, rSetFifo) := t8.applySyscall 1 (.schedSetattr 0 0x61C0 0)
  let (t10, rGetFifo) := saReadAttrTo t9 0 0x7000 56 0
  let fifoOk := match t10.find? 1 with
    | none => false
    | some p =>
        p.schedPolicy == schedFifo && p.schedPriority == 10 &&
        p.machine.cpu.mem.read32 0x7004 == 1 &&
        p.machine.cpu.mem.read32 0x7014 == 10
  let (_, rBadPrio) := t.applySyscall 1 (.schedSetattr 0 0x60C0 0)
  let (_, rBadFlags) := t.applySyscall 1 (.schedSetattr 0 0x6100 0)
  let (_, rBadFlagsArg) := t.applySyscall 1 (.schedSetattr 0 0x6000 1)
  let (_, rBadPolicy) := t.applySyscall 1 (.schedSetattr 0 0x6180 0)
  let (_, rSmallSet) := t.applySyscall 1 (.schedSetattr 0 0x6140 0)
  let (_, rNullSet) := t.applySyscall 1 (.schedSetattr 0 0 0)
  let (_, rNullGet) := t.applySyscall 1 (.schedGetattr 0 0 56 0)
  let (_, rSmallGet) := t.applySyscall 1 (.schedGetattr 0 0x7000 40 0)
  let (_, rBadPidSet) := t.applySyscall 99 (.schedSetattr 0 0x6000 0)
  let (_, rBadPidGet) := t.applySyscall 99 (.schedGetattr 0 0x7000 56 0)
  let (t48, rGet48) := saReadAttrTo t2 0 0x7100 48 0
  let get48Ok := match t48.find? 1 with
    | none => false
    | some p =>
        let m := p.machine.cpu.mem
        m.read32 0x7100 == 48 && m.read8 0x7130 == 0xAA
  let (t64, rGet64) := saReadAttrTo t2 0 0x7200 64 0
  let get64Ok := match t64.find? 1 with
    | none => false
    | some p =>
        let m := p.machine.cpu.mem
        m.read32 0x7200 == 56 && m.read8 0x7238 == 0xAA
  let (tn, _) := t.applySyscall 1 (.setuid 1000)
  let (_, rNonRootFifo) := tn.applySyscall 1 (.schedSetattr 0 0x61C0 0)
  let (_, rNonRootOther) := tn.applySyscall 1 (.schedSetattr 0 0x6000 0)
  rSet5 == 0 && rGet5 == 0 && mem5Ok &&
  rSet40 == 0 && rGet40 == 0 && nice40Ok &&
  rSetNeg == 0 && rGetNeg == 0 && niceNegOk &&
  rSetBatch == 0 && rGetBatch == 0 && batchOk &&
  rSetFifo == 0 && rGetFifo == 0 && fifoOk &&
  rBadPrio == errnoValue einval &&
  rBadFlags == errnoValue einval &&
  rBadFlagsArg == errnoValue einval &&
  rBadPolicy == errnoValue einval &&
  rSmallSet == errnoValue e2big &&
  rNullSet == errnoValue einval && rNullGet == errnoValue einval &&
  rSmallGet == errnoValue einval &&
  rBadPidSet == errnoValue esrch && rBadPidGet == errnoValue esrch &&
  rGet48 == 0 && get48Ok && rGet64 == 0 && get64Ok &&
  rNonRootFifo == errnoValue eperm && rNonRootOther == 0

theorem sched_attr_semantics : saCheck = true := by
  native_decide
