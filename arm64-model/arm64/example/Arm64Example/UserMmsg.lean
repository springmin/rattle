-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! sendmmsg(269) and recvmmsg(243): 64-byte mmsghdr vectors with msg_len
    updates, multi-message socket gather/scatter round trips, partial-prefix
    error return, timeout validation, zero-vlen and invalid-fd behavior. -/

def mmsgDecodeState (nr a0 a1 a2 a3 a4 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3
      |>.set (x 4) a4 }

def mmsgConstCheck : Bool :=
  sysSendmmsg == 269 && sysRecvmmsg == 243 &&
  mmsghdrSize == 64 && mmsghdrMsgLenOffset == 56 &&
  decodeSyscall (mmsgDecodeState 269 3 0x6300 2 0 0) ==
    .sendmmsg 3 0x6300 2 0 &&
  decodeSyscall (mmsgDecodeState 243 3 0x6500 2 0 0x6700) ==
    .recvmmsg 3 0x6500 2 0 0x6700

theorem sendmmsg_recvmmsg_constants_and_decode : mmsgConstCheck = true := by
  native_decide

def mmsgWriteIov (m : Memory) (addr base len : UInt64) : Memory :=
  (m.write64 addr base).write64 (addr + 8) len

def mmsgWriteMsghdr (m : Memory) (addr iov : UInt64) : Memory :=
  let m := m.write64 (addr + UInt64.ofNat msghdrIovOffset) iov
  m.write64 (addr + UInt64.ofNat msghdrIovlenOffset) 1

def mmsgMem : Memory :=
  let m := Memory.zero
  let m := m.write8 0x6100 65
  let m := m.write8 0x6101 66
  let m := m.write8 0x6110 67
  let m := m.write8 0x6111 68
  let m := m.write8 0x6112 69
  let m := mmsgWriteIov m 0x6200 0x6100 2
  let m := mmsgWriteIov m 0x6220 0x6110 3
  let m := mmsgWriteMsghdr m 0x6300 0x6200
  let m := mmsgWriteMsghdr m 0x6340 0x6220
  let m := mmsgWriteIov m 0x6400 0x6600 2
  let m := mmsgWriteIov m 0x6420 0x6610 3
  let m := mmsgWriteMsghdr m 0x6500 0x6400
  let m := mmsgWriteMsghdr m 0x6540 0x6420
  let m := m.write64 0x6700 0
  m.write64 0x6708 1_000_000_000

def mmsgSetup : ProcessTable :=
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := mmsgMem } } }
  t1

private def mmsgMemOf (t : ProcessTable) : Memory :=
  match t.find? 1 with
  | some p => p.machine.cpu.mem
  | none => Memory.zero

def mmsgCheck : Bool :=
  let t := mmsgSetup
  let (tPair, rPair) := t.applySyscall 1
    (.socketpair afUnix sockStream 0 0x6000)
  let memPair := mmsgMemOf tPair
  let fdA := (memPair.read32 0x6000).toUInt64
  let fdB := (memPair.read32 0x6004).toUInt64
  let (_, rZeroSend) := tPair.applySyscall 1
    (.sendmmsg fdA 0x6300 0 0)
  let (_, rZeroRecv) := tPair.applySyscall 1
    (.recvmmsg fdB 0x6500 0 0 0)
  let (_, rBadFdSend) := tPair.applySyscall 1
    (.sendmmsg 99 0x6300 1 0)
  let (_, rBadFdRecv) := tPair.applySyscall 1
    (.recvmmsg 99 0x6500 1 0 0)
  let (_, rBadTimeout) := tPair.applySyscall 1
    (.recvmmsg fdB 0x6500 2 0 0x6700)
  -- Send two messages in one call, writing both mmsghdr msg_len fields.
  let (tSent, rSent) := tPair.applySyscall 1
    (.sendmmsg fdA 0x6300 2 0)
  let memSent := mmsgMemOf tSent
  let sendOk :=
    rSent == 2 &&
    memSent.read32 (0x6300 + UInt64.ofNat mmsghdrMsgLenOffset) == 2 &&
    memSent.read32 (0x6340 + UInt64.ofNat mmsghdrMsgLenOffset) == 3
  -- Receive both messages back, splitting the 5 queued bytes 2+3.
  let (tRecv, rRecv) := tSent.applySyscall 1
    (.recvmmsg fdB 0x6500 2 0 0)
  let memRecv := mmsgMemOf tRecv
  let recvOk :=
    rRecv == 2 &&
    memRecv.read32 (0x6500 + UInt64.ofNat mmsghdrMsgLenOffset) == 2 &&
    memRecv.read32 (0x6540 + UInt64.ofNat mmsghdrMsgLenOffset) == 3 &&
    memRecv.read8 0x6600 == 65 && memRecv.read8 0x6601 == 66 &&
    memRecv.read8 0x6610 == 67 && memRecv.read8 0x6611 == 68 &&
    memRecv.read8 0x6612 == 69
  -- Empty queue returns EAGAIN on the first message.
  let (_, rEmptyRecv) := tRecv.applySyscall 1
    (.recvmmsg fdB 0x6500 2 0 0)
  -- One queued message then recvmmsg(vlen=2) returns partial count 1.
  let (tSent1, rSent1) := tRecv.applySyscall 1
    (.sendmmsg fdA 0x6300 1 0)
  let (_, rPartial) := tSent1.applySyscall 1
    (.recvmmsg fdB 0x6500 2 0 0)
  rPair == 0 && fdA != 0 && fdB != 0 &&
  rZeroSend == 0 && rZeroRecv == 0 &&
  rBadFdSend == errnoValue ebadf && rBadFdRecv == errnoValue ebadf &&
  rBadTimeout == errnoValue einval &&
  sendOk && recvOk && rEmptyRecv == errnoValue eagain &&
  rSent1 == 1 && rPartial == 1

theorem sendmmsg_recvmmsg_semantics : mmsgCheck = true := by
  native_decide
