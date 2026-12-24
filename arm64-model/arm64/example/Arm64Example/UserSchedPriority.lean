-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! Priority and scheduler syscalls: getpriority(141)/setpriority(140) for
    PRIO_PROCESS/PRIO_PGRP/PRIO_USER with nice clamping and permission checks,
    sched_getparam/sched_setparam, sched_getscheduler/sched_setscheduler,
    sched_get_priority_max/min and sched_rr_get_interval. -/

def schedDecodeState (nr a0 a1 a2 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2 }

def schedConstCheck : Bool :=
  sysSchedSetparam == 118 && sysSchedSetscheduler == 119 &&
  sysSchedGetscheduler == 120 && sysSchedGetparam == 121 &&
  sysSchedGetPriorityMax == 125 && sysSchedGetPriorityMin == 126 &&
  sysSchedRrGetInterval == 127 && sysSetpriority == 140 &&
  sysGetpriority == 141 &&
  prioProcess == 0 && prioPgrp == 1 && prioUser == 2 &&
  schedOther == 0 && schedFifo == 1 && schedRr == 2 &&
  schedBatch == 3 && schedIdle == 5 && schedParamSize == 4 &&
  schedRtPriorityMin == 1 && schedRtPriorityMax == 99 &&
  schedRrIntervalNs == 100000000 && niceRawBase == 20 &&
  decodeSyscall (schedDecodeState 118 0 0x7000 0) == .schedSetparam 0 0x7000 &&
  decodeSyscall (schedDecodeState 119 0 1 0x7000) ==
    .schedSetscheduler 0 1 0x7000 &&
  decodeSyscall (schedDecodeState 120 0 0 0) == .schedGetscheduler 0 &&
  decodeSyscall (schedDecodeState 121 0 0x7000 0) == .schedGetparam 0 0x7000 &&
  decodeSyscall (schedDecodeState 125 1 0 0) == .schedGetPriorityMax 1 &&
  decodeSyscall (schedDecodeState 126 1 0 0) == .schedGetPriorityMin 1 &&
  decodeSyscall (schedDecodeState 127 0 0x7100 0) == .schedRrGetInterval 0 0x7100 &&
  decodeSyscall (schedDecodeState 140 0 0 5) == .setpriority 0 0 5 &&
  decodeSyscall (schedDecodeState 141 0 0 0) == .getpriority 0 0

theorem sched_constants_and_decode : schedConstCheck = true := by
  native_decide

private def spPrio5 : UInt64 := 0x7000
private def spPrio0 : UInt64 := 0x7004
private def spPrio20 : UInt64 := 0x7008
private def spPrio50 : UInt64 := 0x700C
private def spParamBuf : UInt64 := 0x7100
private def spTsBuf : UInt64 := 0x7120

private def spMem : Memory :=
  let m := Memory.zero
  let m := m.write32 spPrio5 5
  let m := m.write32 spPrio0 0
  let m := m.write32 spPrio20 20
  let m := m.write32 spPrio50 50
  let m := m.write32 spParamBuf 0xFFFFFFFF
  let m := (List.range 24).foldl
    (fun m i => m.write8 (spTsBuf + UInt64.ofNat i) 0xAA) m
  m.write8 (spTsBuf + 16) 0x7E

def spSetup : ProcessTable :=
  let (t, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := spMem } } }
  t

def spRootCheck : Bool :=
  let t := spSetup
  let (_, rGet0) := t.applySyscall 1 (.getpriority prioProcess 0)
  let (_, rGetBadWhich) := t.applySyscall 1 (.getpriority 9 0)
  let (_, rGetBadPid) := t.applySyscall 1 (.getpriority prioProcess 65536)
  let (_, rSetBadWhich) := t.applySyscall 1 (.setpriority 9 0 0)
  let (_, rSetBadPid) := t.applySyscall 1 (.setpriority prioProcess 65536 0)
  let (t5, rSet5) := t.applySyscall 1 (.setpriority prioProcess 0 5)
  let (_, rGet5) := t5.applySyscall 1 (.getpriority prioProcess 0)
  let (tClamp, rSetClamp) := t5.applySyscall 1 (.setpriority prioProcess 0 100)
  let (_, rGetClamp) := tClamp.applySyscall 1 (.getpriority prioProcess 0)
  let (tNeg, rSetNeg) := tClamp.applySyscall 1
    (.setpriority prioProcess 0 (0 - 20))
  let (_, rGetNeg) := tNeg.applySyscall 1 (.getpriority prioProcess 0)
  let (_, rSchedGet0) := t.applySyscall 1 (.schedGetscheduler 0)
  let (_, rSchedGetBadPid) := t.applySyscall 1 (.schedGetscheduler 65536)
  let (_, rParamNull) := t.applySyscall 1 (.schedGetparam 0 0)
  let (_, rParamBadPid) := t.applySyscall 1 (.schedGetparam 65536 spParamBuf)
  let (tParam0, rParam0) := t.applySyscall 1 (.schedGetparam 0 spParamBuf)
  let (_, rSetParamNull) := t.applySyscall 1 (.schedSetparam 0 0)
  let (_, rSetParamOther5) := t.applySyscall 1 (.schedSetparam 0 spPrio5)
  let (_, rSetParamBadPid) := t.applySyscall 1 (.schedSetparam 65536 spPrio0)
  let (_, rSetParam0) := t.applySyscall 1 (.schedSetparam 0 spPrio0)
  let (_, rSetSchedBadPolicy) := t.applySyscall 1
    (.schedSetscheduler 0 9 spPrio0)
  let (_, rSetSchedFifoBadPrio) := t.applySyscall 1
    (.schedSetscheduler 0 schedFifo spPrio0)
  let (_, rSetSchedNull) := t.applySyscall 1 (.schedSetscheduler 0 schedOther 0)
  let (_, rSetSchedBadPid) := t.applySyscall 1
    (.schedSetscheduler 65536 schedOther spPrio0)
  let (tOther, rSetSchedOther) := t.applySyscall 1
    (.schedSetscheduler 0 schedOther spPrio0)
  let (tFifo, rSetSchedFifo) := t.applySyscall 1
    (.schedSetscheduler 0 schedFifo spPrio50)
  let (_, rGetSchedFifo) := tFifo.applySyscall 1 (.schedGetscheduler 0)
  let (tFifoGot, rGetParamFifo) := tFifo.applySyscall 1
    (.schedGetparam 0 spParamBuf)
  let (tFifoParam2, rSetParamFifo) := tFifoGot.applySyscall 1
    (.schedSetparam 0 spPrio20)
  let (tFifoGot2, rGetParamFifo2) := tFifoParam2.applySyscall 1
    (.schedGetparam 0 spParamBuf)
  let (_, rSetParamFifoBad) := tFifoGot.applySyscall 1
    (.schedSetparam 0 spPrio0)
  let (tRr, rSetSchedRr) := tFifoGot2.applySyscall 1
    (.schedSetscheduler 0 schedRr spPrio5)
  let (_, rGetSchedRr) := tRr.applySyscall 1 (.schedGetscheduler 0)
  let (_, rRrInt) := tRr.applySyscall 1
    (.schedRrGetInterval 0 spTsBuf)
  let (tRrInt, _) := tRr.applySyscall 1
    (.schedRrGetInterval 0 spTsBuf)
  let (_, rRrNull) := tRr.applySyscall 1 (.schedRrGetInterval 0 0)
  let (_, rRrBadPid) := tRr.applySyscall 1
    (.schedRrGetInterval 65536 spTsBuf)
  let (_, rMaxOther) := t.applySyscall 1 (.schedGetPriorityMax schedOther)
  let (_, rMaxFifo) := t.applySyscall 1 (.schedGetPriorityMax schedFifo)
  let (_, rMaxRr) := t.applySyscall 1 (.schedGetPriorityMax schedRr)
  let (_, rMaxBatch) := t.applySyscall 1 (.schedGetPriorityMax schedBatch)
  let (_, rMaxIdle) := t.applySyscall 1 (.schedGetPriorityMax schedIdle)
  let (_, rMaxBad) := t.applySyscall 1 (.schedGetPriorityMax 9)
  let (_, rMinOther) := t.applySyscall 1 (.schedGetPriorityMin schedOther)
  let (_, rMinFifo) := t.applySyscall 1 (.schedGetPriorityMin schedFifo)
  let (_, rMinRr) := t.applySyscall 1 (.schedGetPriorityMin schedRr)
  let (_, rMinBatch) := t.applySyscall 1 (.schedGetPriorityMin schedBatch)
  let (_, rMinIdle) := t.applySyscall 1 (.schedGetPriorityMin schedIdle)
  let (_, rMinBad) := t.applySyscall 1 (.schedGetPriorityMin 9)
  match tParam0.find? 1, tFifoGot.find? 1, tFifoParam2.find? 1,
        tFifoGot2.find? 1, tRr.find? 1, tRrInt.find? 1, tOther.find? 1 with
  | some pParam0, some pFifo, some pFifo2, some pFifo2Got, some pRr,
        some pRrInt, some pOther =>
      let mParam0 := pParam0.machine.cpu.mem
      let mFifo := pFifo.machine.cpu.mem
      let mFifo2 := pFifo2Got.machine.cpu.mem
      let mRr := pRr.machine.cpu.mem
      let mRrInt := pRrInt.machine.cpu.mem
      rGet0 == 20 && rGetBadWhich == errnoValue einval &&
      rGetBadPid == errnoValue esrch &&
      rSetBadWhich == errnoValue einval && rSetBadPid == errnoValue esrch &&
      rSet5 == 0 && rGet5 == 15 &&
      rSetClamp == 0 && rGetClamp == 1 &&
      rSetNeg == 0 && rGetNeg == 40 &&
      rSchedGet0 == schedOther && rSchedGetBadPid == errnoValue esrch &&
      rParamNull == errnoValue einval && rParamBadPid == errnoValue esrch &&
      rParam0 == 0 && mParam0.read32 spParamBuf == 0 &&
      rSetParamNull == errnoValue einval &&
      rSetParamOther5 == errnoValue einval &&
      rSetParamBadPid == errnoValue esrch && rSetParam0 == 0 &&
      rSetSchedBadPolicy == errnoValue einval &&
      rSetSchedFifoBadPrio == errnoValue einval &&
      rSetSchedNull == errnoValue einval &&
      rSetSchedBadPid == errnoValue esrch && rSetSchedOther == 0 &&
      rSetSchedFifo == 0 && rGetSchedFifo == schedFifo &&
      rGetParamFifo == 0 && mFifo.read32 spParamBuf == 50 &&
      rSetParamFifo == 0 && pFifo2.schedPriority == 20 &&
      rGetParamFifo2 == 0 && mFifo2.read32 spParamBuf == 20 &&
      pOther.schedPolicy == schedOther &&
      rSetParamFifoBad == errnoValue einval &&
      rSetSchedRr == 0 && rGetSchedRr == schedRr &&
      pRr.schedPriority == 5 &&
      mRr.read32 spParamBuf == 20 &&
      rRrInt == 0 && mRrInt.read64 spTsBuf == 0 &&
      mRrInt.read64 (spTsBuf + 8) == schedRrIntervalNs &&
      mRrInt.read8 (spTsBuf + 16) == 0x7E &&
      rRrNull == errnoValue efault && rRrBadPid == errnoValue esrch &&
      rMaxOther == 0 && rMaxFifo == 99 && rMaxRr == 99 &&
      rMaxBatch == 0 && rMaxIdle == 0 && rMaxBad == errnoValue einval &&
      rMinOther == 0 && rMinFifo == 1 && rMinRr == 1 &&
      rMinBatch == 0 && rMinIdle == 0 && rMinBad == errnoValue einval
  | _, _, _, _, _, _, _ => false

theorem sched_priority_root_semantics : spRootCheck = true := by
  native_decide

def spNonRootSetup : ProcessTable :=
  let (t, _) := ({} : ProcessTable).spawn
    { uid := 1000, euid := 1000,
      machine := { cpu := { mem := spMem } } }
  t

def spNonRootCheck : Bool :=
  let t := spNonRootSetup
  let (t5, rSet5) := t.applySyscall 1 (.setpriority prioProcess 0 5)
  let (_, rGet5) := t5.applySyscall 1 (.getpriority prioProcess 0)
  let (_, rLower) := t5.applySyscall 1 (.setpriority prioProcess 0 0)
  let (_, rLower2) := t5.applySyscall 1 (.setpriority prioProcess 0 (0 - 20))
  let (_, rSchedRt) := t.applySyscall 1
    (.schedSetscheduler 0 schedFifo spPrio5)
  let (_, rSchedBatch) := t.applySyscall 1
    (.schedSetscheduler 0 schedBatch spPrio0)
  let (_, rMaxFifo) := t.applySyscall 1 (.schedGetPriorityMax schedFifo)
  rSet5 == 0 && rGet5 == 15 &&
  rLower == errnoValue eacces && rLower2 == errnoValue eacces &&
  rSchedRt == errnoValue eperm && rSchedBatch == 0 &&
  rMaxFifo == 99

theorem sched_priority_unprivileged_semantics : spNonRootCheck = true := by
  native_decide

def spMultiSetup : ProcessTable :=
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := spMem } } }
  let (t2, _) := t1.spawn
    { pgid := 1, machine := { cpu := { mem := spMem } } }
  t2

def spMultiCheck : Bool :=
  let t := spMultiSetup
  let (tP1Nice5, rSet1) := t.applySyscall 1 (.setpriority prioProcess 0 5)
  let (tBoth, rSet2) := tP1Nice5.applySyscall 1
    (.setpriority prioProcess 2 10)
  let (_, rPgrpGet) := tBoth.applySyscall 1 (.getpriority prioPgrp 0)
  let (tPgrp, rPgrpSet) := tBoth.applySyscall 1
    (.setpriority prioPgrp 1 12)
  let (_, rUserGet) := tPgrp.applySyscall 1 (.getpriority prioUser 0)
  let (_, rUserMissing) := tPgrp.applySyscall 1 (.getpriority prioUser 2000)
  match tBoth.find? 1, tBoth.find? 2, tPgrp.find? 1, tPgrp.find? 2 with
  | some p1a, some p2a, some p1b, some p2b =>
      rSet1 == 0 && p1a.nice == 5 &&
      rSet2 == 0 && p2a.nice == 10 &&
      rPgrpGet == 15 &&
      rPgrpSet == 0 && p1b.nice == 12 && p2b.nice == 12 &&
      rUserGet == 8 && rUserMissing == errnoValue esrch
  | _, _, _, _ => false

theorem sched_priority_group_and_user_semantics : spMultiCheck = true := by
  native_decide
