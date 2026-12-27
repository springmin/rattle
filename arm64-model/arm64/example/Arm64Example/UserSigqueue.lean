-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! rt_sigqueueinfo(138)/rt_tgsigqueueinfo(240): queued siginfo metadata
    copies, real-time per-signal FIFO pending-retention and standard-signal
    coalescing, consumed via rt_sigtimedwait. -/

def sqDecodeState (nr a0 a1 a2 a3 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3 }

def sqConstCheck : Bool :=
  sysRtSigqueueinfo == 138 && sysRtTgsigqueueinfo == 240 &&
  siQueueCode == -1 &&
  decodeSyscall (sqDecodeState 138 0 32 0x6000 0) ==
    .rtSigqueueinfo 0 32 0x6000 &&
  decodeSyscall (sqDecodeState 240 1 1 32 0x6000) ==
    .rtTgsigqueueinfo 1 1 32 0x6000

theorem sigqueue_constants_and_decode : sqConstCheck = true := by
  native_decide

def sqWriteInfo (m : Memory) (addr signo value : UInt64) (marker : UInt8) : Memory :=
  let m := m.write32 addr signo.toUInt32
  let m := m.write32 (addr + 8) 0xFFFFFFFF
  let m := m.write32 (addr + 16) 1
  let m := m.write32 (addr + 20) 0
  let m := m.write64 (addr + 24) value
  m.write8 (addr + 96) marker

def sqMem : Memory :=
  let m := Memory.zero
  let m := sqWriteInfo m 0x6000 32 0x1111 0xAB
  let m := sqWriteInfo m 0x6100 32 0x2222 0xCD
  let m := sqWriteInfo m 0x6200 33 0x3333 0xEF
  let m := sqWriteInfo m 0x6300 10 0x4444 0x55
  let m := sqWriteInfo m 0x6400 32 0x5555 0x77
  let m := sqWriteInfo m 0x6500 33 0x6666 0x88
  let m := sqWriteInfo m 0x6600 32 0x7777 0x99
  let m := m.write64 0x7300 (sigBit 32 ||| sigBit 33)
  let m := m.write64 0x7310 (sigBit 32)
  let m := m.write64 0x7320 (sigBit 33)
  let m := m.write64 0x7330 (sigBit 10)
  m

def sqSetup : ProcessTable :=
  let (t, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := sqMem } } }
  t

private def sqPending (t : ProcessTable) : SigSet :=
  match t.find? 1 with
  | some p => p.signals.pending
  | none => 0

private def sqQueueLen (t : ProcessTable) : Nat :=
  match t.find? 1 with
  | some p => p.signals.queue.entries.length
  | none => 0

private def sqMemOf (t : ProcessTable) : Memory :=
  match t.find? 1 with
  | some p => p.machine.cpu.mem
  | none => Memory.zero

def sqCheck : Bool :=
  let t := sqSetup
  let (_, rInvalidSigno) := t.applySyscall 1 (.rtSigqueueinfo 0 64 0x6000)
  let (_, rZeroSigno) := t.applySyscall 1 (.rtSigqueueinfo 0 0 0x6000)
  let (_, rNullInfo) := t.applySyscall 1 (.rtSigqueueinfo 0 32 0)
  let (_, rBadPid) := t.applySyscall 1 (.rtSigqueueinfo 99 32 0x6000)
  let (t1, rQ1) := t.applySyscall 1 (.rtSigqueueinfo 0 32 0x6000)
  let (t2, rQ2) := t1.applySyscall 1 (.rtSigqueueinfo 1 32 0x6100)
  let (t3, rQ3) := t2.applySyscall 1 (.rtSigqueueinfo 0 33 0x6200)
  let queuedOk :=
    rQ1 == 0 && rQ2 == 0 && rQ3 == 0 &&
    sqPending t3 == (sigBit 32 ||| sigBit 33) &&
    sqQueueLen t3 == 3 &&
    (match t3.find? 1 with
     | some p => p.signals.queue.entries.map (fun e => e.signo) == [32, 32, 33]
     | none => false)
  let (t4, rW1) := t3.applySyscall 1 (.rtSigtimedwait 0x7300 0x7000 0x7400 8)
  let m1 := sqMemOf t4
  let w1Ok :=
    rW1 == 32 &&
    m1.read32 0x7000 == 32 && m1.read32 0x7008 == 0xFFFFFFFF &&
    m1.read32 0x7010 == 1 && m1.read64 0x7018 == 0x1111 &&
    m1.read8 0x7060 == 0xAB &&
    sqPending t4 == (sigBit 32 ||| sigBit 33) && sqQueueLen t4 == 2
  let (t5, rW2) := t4.applySyscall 1 (.rtSigtimedwait 0x7300 0x7100 0x7400 8)
  let m2 := sqMemOf t5
  let w2Ok :=
    rW2 == 32 &&
    m2.read32 0x7100 == 32 && m2.read32 0x7108 == 0xFFFFFFFF &&
    m2.read64 0x7118 == 0x2222 && m2.read8 0x7160 == 0xCD &&
    sqPending t5 == sigBit 33 && sqQueueLen t5 == 1
  let (t6, rW3) := t5.applySyscall 1 (.rtSigtimedwait 0x7300 0x7200 0x7400 8)
  let m3 := sqMemOf t6
  let w3Ok :=
    rW3 == 33 && m3.read32 0x7200 == 33 &&
    m3.read64 0x7218 == 0x3333 && m3.read8 0x7260 == 0xEF &&
    sqPending t6 == 0 && sqQueueLen t6 == 0
  let (_, rW4) := t6.applySyscall 1 (.rtSigtimedwait 0x7300 0x7000 0x7400 8)
  let (tN1, rN1) := t.applySyscall 1 (.rtSigqueueinfo 0 10 0x6300)
  let (tN2, rNW) := tN1.applySyscall 1 (.rtSigtimedwait 0x7330 0x7000 0x7400 8)
  let mN := sqMemOf tN2
  let nonRtOk :=
    rN1 == 0 && rNW == 10 && sqPending tN1 == sigBit 10 &&
    sqPending tN2 == 0 && sqQueueLen tN2 == 0 &&
    mN.read64 0x7018 == 0x4444 && mN.read8 0x7060 == 0x55
  let (tt1, rt1) := t.applySyscall 1 (.rtTgsigqueueinfo 1 1 32 0x6400)
  let (tt2, rtw) := tt1.applySyscall 1 (.rtSigtimedwait 0x7310 0x7000 0x7400 8)
  let mT := sqMemOf tt2
  let tgsigOk :=
    rt1 == 0 && rtw == 32 && sqPending tt1 == sigBit 32 &&
    sqPending tt2 == 0 && sqQueueLen tt2 == 0 &&
    mT.read64 0x7018 == 0x5555 && mT.read8 0x7060 == 0x77
  let (_, rTgInvalid) := t.applySyscall 1 (.rtTgsigqueueinfo 1 1 64 0x6400)
  let (_, rTgZero) := t.applySyscall 1 (.rtTgsigqueueinfo 1 1 0 0x6400)
  let (_, rTgNull) := t.applySyscall 1 (.rtTgsigqueueinfo 1 1 32 0)
  let (_, rTgBadTgid) := t.applySyscall 1 (.rtTgsigqueueinfo 99 1 32 0x6400)
  let (_, rTgBadTid) := t.applySyscall 1 (.rtTgsigqueueinfo 1 99 32 0x6400)
  let (ttg0, rTgZeroArg) := t.applySyscall 1 (.rtTgsigqueueinfo 0 1 32 0x6600)
  let (tp1, _) := t.applySyscall 1 (.rtSigqueueinfo 0 33 0x6500)
  let (tp2, _) := tp1.applySyscall 1 (.rtSigqueueinfo 0 32 0x6600)
  let (tp3, rP1) := tp2.applySyscall 1 (.rtSigtimedwait 0x7300 0x7000 0x7400 8)
  let (tp4, rP2) := tp3.applySyscall 1 (.rtSigtimedwait 0x7300 0x7100 0x7400 8)
  let mP1 := sqMemOf tp3
  let mP2 := sqMemOf tp4
  let priorityOk :=
    rP1 == 32 && mP1.read64 0x7018 == 0x7777 &&
    rP2 == 33 && mP2.read64 0x7118 == 0x6666 &&
    sqPending tp4 == 0 && sqQueueLen tp4 == 0
  rInvalidSigno == errnoValue einval && rZeroSigno == 0 &&
  rNullInfo == errnoValue efault && rBadPid == errnoValue esrch &&
  queuedOk && w1Ok && w2Ok && w3Ok &&
  rW4 == errnoValue eagain && nonRtOk && tgsigOk &&
  rTgInvalid == errnoValue einval && rTgZero == 0 &&
  rTgNull == errnoValue efault && rTgBadTgid == errnoValue esrch &&
  rTgBadTid == errnoValue esrch && rTgZeroArg == 0 &&
  sqPending ttg0 == sigBit 32 && priorityOk

theorem sigqueue_info_queue_semantics : sqCheck = true := by
  native_decide
