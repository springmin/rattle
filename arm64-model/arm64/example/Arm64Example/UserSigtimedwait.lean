-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! rt_sigpending(136) and rt_sigtimedwait(137): blocked pending query,
    immediate consumption, set filtering, timeout-zero EAGAIN, timed virtual
    advance firing interval timers and infinite timeout advancing to the next
    interval-timer deadline. -/

def stwDecodeState (nr a0 a1 a2 a3 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3 }

def stwConstCheck : Bool :=
  sysRtSigpending == 136 && sysRtSigtimedwait == 137 &&
  siginfoSize == 128 && siginfoSignoOffset == 0 &&
  decodeSyscall (stwDecodeState 136 0x7020 8 0 0) == .rtSigpending 0x7020 8 &&
  decodeSyscall (stwDecodeState 137 0x7000 0x7080 0x7030 8) ==
    .rtSigtimedwait 0x7000 0x7080 0x7030 8

theorem sigtimedwait_constants_and_decode : stwConstCheck = true := by
  native_decide

def stwMem : Memory :=
  let m := Memory.zero
  let m := m.write64 0x7000 (sigBit sigAlrm)
  let m := m.write64 0x7008 (sigBit sigUsr1)
  let m := m.write64 0x7048 100_000_000
  let m := m.write64 0x7058 1_000_000_000
  let m := m.write64 0x7318 50_000
  m.write64 0x7338 30_000

def stwSetup : ProcessTable :=
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := stwMem } } }
  t1

def stwCheck : Bool :=
  let t := stwSetup
  -- Validation and initial empty state.
  let (_, rPendNull) := t.applySyscall 1 (.rtSigpending 0 8)
  let (_, rPendSize) := t.applySyscall 1 (.rtSigpending 0x7020 4)
  let (_, rWaitNull) := t.applySyscall 1
    (.rtSigtimedwait 0 0x7080 0x7030 8)
  let (_, rWaitSize) := t.applySyscall 1
    (.rtSigtimedwait 0x7000 0x7080 0x7030 4)
  let (_, rBadTimeout) := t.applySyscall 1
    (.rtSigtimedwait 0x7000 0x7080 0x7050 8)
  let (tP0, rP0) := t.applySyscall 1 (.rtSigpending 0x7020 8)
  let (tW0, rW0) := tP0.applySyscall 1
    (.rtSigtimedwait 0x7000 0x7080 0x7030 8)
  -- Block SIGALRM, kill self with SIGALRM, query pending, consume immediately.
  let (tBlock, rBlock) := tW0.applySyscall 1 (.rtSigprocmask 0 0x7000 0)
  let (tKill1, rKill1) := tBlock.applySyscall 1 (.kill 1 (UInt64.ofNat sigAlrm))
  let (tPend1, rPend1) := tKill1.applySyscall 1 (.rtSigpending 0x7280 8)
  let (tW1, rW1) := tPend1.applySyscall 1
    (.rtSigtimedwait 0x7000 0x7080 0x7030 8)
  -- Pending signal outside the wait set stays pending and returns EAGAIN.
  let (tKillU, rKillU) := tW1.applySyscall 1 (.kill 1 (UInt64.ofNat sigUsr1))
  let (tWNo, rWNo) := tKillU.applySyscall 1
    (.rtSigtimedwait 0x7000 0x7100 0x7030 8)
  let (tWU, rWU) := tKillU.applySyscall 1
    (.rtSigtimedwait 0x7008 0x7100 0x7030 8)
  -- Timed wait 100ms: ITIMER_REAL fires at 50ms, signal is consumed.
  let (tSetT, rSetT) := tWU.applySyscall 1
    (.setitimer itimerReal 0x7300 0)
  let (tWT, rWT) := tSetT.applySyscall 1
    (.rtSigtimedwait 0x7000 0x7180 0x7040 8)
  let (tCurT, rCurT) := tWT.applySyscall 1
    (.getitimer itimerReal 0x7340)
  -- Infinite timeout (NULL) advances to next ITIMER_REAL deadline (100+30ms).
  let (tSetI, rSetI) := tCurT.applySyscall 1
    (.setitimer itimerReal 0x7320 0)
  let (tWI, rWI) := tSetI.applySyscall 1
    (.rtSigtimedwait 0x7000 0x7200 0 8)
  let tFinal := tWI
  match tFinal.find? 1 with
  | some p =>
      let m := p.machine.cpu.mem
      rPendNull == errnoValue efault && rPendSize == errnoValue einval &&
      rWaitNull == errnoValue efault && rWaitSize == errnoValue einval &&
      rBadTimeout == errnoValue einval && rP0 == 0 &&
      m.read64 0x7020 == 0 && rW0 == errnoValue eagain &&
      rBlock == 0 && rKill1 == 0 && rPend1 == 0 &&
      m.read64 0x7280 == sigBit sigAlrm &&
      rW1 == 14 && m.read32 0x7080 == sigAlrm.toUInt32 &&
      ((tW1.find? 1).map (fun q => q.signals.pending) == some 0) &&
      rKillU == 0 && rWNo == errnoValue eagain &&
      ((tWNo.find? 1).map (fun q => q.signals.pending) ==
        some (sigBit sigUsr1)) &&
      rWU == 10 && m.read32 0x7100 == sigUsr1.toUInt32 &&
      ((tWU.find? 1).map (fun q => q.signals.pending) == some 0) &&
      rSetT == 0 && rWT == 14 && tWT.virtualNs == 100_000_000 &&
      m.read32 0x7180 == sigAlrm.toUInt32 &&
      rCurT == 0 && m.read64 0x7340 == 0 && m.read64 0x7358 == 0 &&
      ((tWT.find? 1).map (fun q => q.signals.pending) == some 0) &&
      rSetI == 0 && rWI == 14 && tWI.virtualNs == 130_000_000 &&
      m.read32 0x7200 == sigAlrm.toUInt32 &&
      ((tWI.find? 1).map (fun q => q.signals.pending) == some 0)
  | none => false

theorem rt_sigpending_and_rt_sigtimedwait_with_itimer :
    stwCheck = true := by
  native_decide
