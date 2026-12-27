-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! POSIX timers timer_create(107)/timer_settime(110)/timer_gettime(108)/
    timer_getoverrun(109)/timer_delete(111): 64-byte sigevent parsing,
    timer-id allocation, disarm/relative/absolute/periodic scheduling,
    remaining-time output, virtual-time expiry, SIGEV_NONE vs signal pending,
    overrun accounting and validation errors. -/

def ptDecodeState (nr a0 a1 a2 a3 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3 }

def ptConstCheck : Bool :=
  sysTimerCreate == 107 && sysTimerGettime == 108 &&
  sysTimerGetoverrun == 109 && sysTimerSettime == 110 &&
  sysTimerDelete == 111 && sigeventSize == 64 &&
  sigeventValueOffset == 0 && sigeventSignoOffset == 8 &&
  sigeventNotifyOffset == 12 && sigeventThreadIdOffset == 16 &&
  sigevSignal == 0 && sigevNone == 1 && sigevThread == 2 &&
  sigevThreadId == 4 &&
  decodeSyscall (ptDecodeState 107 1 0x6000 0x6200 0) ==
    .timerCreate 1 0x6000 0x6200 &&
  decodeSyscall (ptDecodeState 110 1 0 0x6100 0x6300) ==
    .timerSettime 1 0 0x6100 0x6300 &&
  decodeSyscall (ptDecodeState 108 1 0x6300 0 0) ==
    .timerGettime 1 0x6300 &&
  decodeSyscall (ptDecodeState 109 1 0 0 0) == .timerGetoverrun 1 &&
  decodeSyscall (ptDecodeState 111 1 0 0 0) == .timerDelete 1

theorem posix_timer_constants_and_decode : ptConstCheck = true := by
  native_decide

def ptWriteSigevent (m : Memory) (addr value : UInt64) (signo notify : UInt32) : Memory :=
  let m := m.write64 addr value
  let m := m.write32 (addr + UInt64.ofNat sigeventSignoOffset) signo
  m.write32 (addr + UInt64.ofNat sigeventNotifyOffset) notify

def ptWriteItimerspec (m : Memory) (addr intSec intNsec valSec valNsec : UInt64) : Memory :=
  let m := m.write64 addr intSec
  let m := m.write64 (addr + 8) intNsec
  let m := m.write64 (addr + 16) valSec
  m.write64 (addr + 24) valNsec

def ptMem : Memory :=
  let m := Memory.zero
  let m := ptWriteSigevent m 0x6000 0x1234 14 0
  let m := ptWriteSigevent m 0x6040 0x5678 0 1
  let m := ptWriteSigevent m 0x6080 0 14 2
  let m := ptWriteSigevent m 0x60C0 0 64 0
  let m := ptWriteItimerspec m 0x6100 0 0 0 0
  let m := ptWriteItimerspec m 0x6140 0 0 1 0
  let m := ptWriteItimerspec m 0x6180 0 500_000_000 1 0
  let m := ptWriteItimerspec m 0x61C0 0 0 0 1_000_000_000
  m.write64 0x6200 0xAAAAAAAAAAAAAAAA

def ptSetup : ProcessTable :=
  let (t, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := ptMem } } }
  t

private def ptMemOf (t : ProcessTable) : Memory :=
  match t.find? 1 with
  | some p => p.machine.cpu.mem
  | none => Memory.zero

private def ptPending (t : ProcessTable) : SigSet :=
  match t.find? 1 with
  | some p => p.signals.pending
  | none => 0

def ptCreateDeleteCheck : Bool :=
  let t := ptSetup
  let (_, rBadClock) := t.applySyscall 1 (.timerCreate 99 0x6000 0x6200)
  let (_, rNullId) := t.applySyscall 1 (.timerCreate 1 0x6000 0)
  let (_, rBadNotify) := t.applySyscall 1 (.timerCreate 1 0x6080 0x6200)
  let (_, rBadSigno) := t.applySyscall 1 (.timerCreate 1 0x60C0 0x6200)
  let (tC, rCreate) := t.applySyscall 1 (.timerCreate 1 0x6000 0x6200)
  let mC := ptMemOf tC
  let tid := (mC.read32 0x6200).toUInt64
  let (_, rGet0) := tC.applySyscall 1 (.timerGettime tid 0x6300)
  let (tS0, rSet0) := tC.applySyscall 1 (.timerSettime tid 0 0x6100 0x6340)
  let mS0 := ptMemOf tS0
  let (_, rOver0) := tS0.applySyscall 1 (.timerGetoverrun tid)
  let (tDel, rDel) := tS0.applySyscall 1 (.timerDelete tid)
  let (_, rGetAfter) := tDel.applySyscall 1 (.timerGettime tid 0x6300)
  let (_, rSetAfter) := tDel.applySyscall 1 (.timerSettime tid 0 0x6100 0)
  let (_, rDelAfter) := tDel.applySyscall 1 (.timerDelete tid)
  rBadClock == errnoValue einval && rNullId == errnoValue efault &&
  rBadNotify == errnoValue einval && rBadSigno == errnoValue einval &&
  rCreate == 0 && tid == 1 && mC.read64 0x6200 == 0xAAAAAAAA00000001 &&
  rGet0 == 0 && mS0.read64 0x6300 == 0 && mS0.read64 0x6310 == 0 &&
  rSet0 == 0 && mS0.read64 0x6340 == 0 && mS0.read64 0x6350 == 0 &&
  rOver0 == 0 && rDel == 0 &&
  rGetAfter == errnoValue einval && rSetAfter == errnoValue einval &&
  rDelAfter == errnoValue einval

def ptTimedCheck : Bool :=
  let t := ptSetup
  let (tC, rCreate) := t.applySyscall 1 (.timerCreate 1 0x6040 0x6200)
  let tid := ((ptMemOf tC).read32 0x6200).toUInt64
  let (_, rBadFlags) := tC.applySyscall 1
    (.timerSettime tid 2 0x6140 0)
  let (_, rNullNew) := tC.applySyscall 1 (.timerSettime tid 0 0 0)
  let (_, rBadTs) := tC.applySyscall 1
    (.timerSettime tid 0 0x61C0 0)
  let (tS, rSet) := tC.applySyscall 1
    (.timerSettime tid 0 0x6140 0x6340)
  let (tSGet, rGet0) := tS.applySyscall 1 (.timerGettime tid 0x6300)
  let tHalf := tS.advanceVirtualTime 500_000_000
  let (tHalfGet, rGetHalf) := tHalf.applySyscall 1 (.timerGettime tid 0x6300)
  let (tDisarm, rDisarm) := tHalf.applySyscall 1
    (.timerSettime tid 0 0x6100 0x6340)
  let mD := ptMemOf tDisarm
  let tLate := tHalf.advanceVirtualTime 2_000_000_000
  let (tLateGet, rGetLate) := tLate.applySyscall 1 (.timerGettime tid 0x6300)
  rCreate == 0 && tid == 1 && rBadFlags == errnoValue einval &&
  rNullNew == errnoValue efault && rBadTs == errnoValue einval &&
  rSet == 0 && rGet0 == 0 && (ptMemOf tSGet).read64 0x6300 == 0 &&
  (ptMemOf tSGet).read64 0x6310 == 1 &&
  rGetHalf == 0 && (ptMemOf tHalfGet).read64 0x6300 == 0 &&
  (ptMemOf tHalfGet).read64 0x6310 == 0 &&
  (ptMemOf tHalfGet).read64 0x6318 == 500_000_000 &&
  rDisarm == 0 && mD.read64 0x6340 == 0 &&
  mD.read64 0x6358 == 500_000_000 && mD.read64 0x6310 == 0 &&
  rGetLate == 0 && (ptMemOf tLateGet).read64 0x6310 == 0 &&
  ptPending tLate == 0

def ptSignalCheck : Bool :=
  let t := ptSetup
  let (tC, rCreate) := t.applySyscall 1 (.timerCreate 1 0x6000 0x6200)
  let tid := ((ptMemOf tC).read32 0x6200).toUInt64
  let (tS, rSet) := tC.applySyscall 1
    (.timerSettime tid 0 0x6180 0)
  let tAdv := tS.advanceVirtualTime 2_200_000_000
  let (_, rOver) := tAdv.applySyscall 1 (.timerGetoverrun tid)
  let (tAdvGet, rGet) := tAdv.applySyscall 1 (.timerGettime tid 0x6300)
  let mG := ptMemOf tAdvGet
  rCreate == 0 && tid == 1 && rSet == 0 &&
  ptPending tAdv == sigBit sigAlrm && rOver == 2 &&
  rGet == 0 && mG.read64 0x6308 == 500_000_000 &&
  mG.read64 0x6318 == 300_000_000

theorem posix_timer_semantics :
    ptCreateDeleteCheck = true ∧ ptTimedCheck = true ∧ ptSignalCheck = true := by
  native_decide
