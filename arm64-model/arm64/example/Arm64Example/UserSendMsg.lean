-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! sendmsg(211)/recvmsg(212): msghdr/iovec layout handling, scatter/gather
    transfers over AF_UNIX socketpairs and AF_INET loopback streams,
    source sockaddr output and validation/error paths. -/

def smDecodeState (nr fd msg flags : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) fd
      |>.set (x 1) msg
      |>.set (x 2) flags }

def smConstCheck : Bool :=
  sysSendmsg == 211 && sysRecvmsg == 212 &&
  msghdrSize == 56 && msghdrNameOffset == 0 && msghdrNamelenOffset == 8 &&
  msghdrIovOffset == 16 && msghdrIovlenOffset == 24 &&
  msghdrControlOffset == 32 && msghdrControllenOffset == 40 &&
  msghdrFlagsOffset == 48 &&
  decodeSyscall (smDecodeState 211 3 0x6300 0) == .sendmsg 3 0x6300 0 &&
  decodeSyscall (smDecodeState 212 4 0x6340 0) == .recvmsg 4 0x6340 0

theorem sendmsg_recvmsg_constants_and_decode : smConstCheck = true := by
  native_decide

def smWriteMsg (m : Memory) (addr name iov iovlen control controllen flags : UInt64)
    (namelen : UInt32) : Memory :=
  let m := m.write64 addr name
  let m := m.write32 (addr + 8) namelen
  let m := m.write64 (addr + 16) iov
  let m := m.write64 (addr + 24) iovlen
  let m := m.write64 (addr + 32) control
  let m := m.write64 (addr + 40) controllen
  m.write32 (addr + 48) flags.toUInt32

def smWriteIov (m : Memory) (addr base len : UInt64) : Memory :=
  (m.write64 addr base).write64 (addr + 8) len

def smMem : Memory :=
  let m := fdWriteBytesAt Memory.zero 0x6000 [104, 101, 108]
  let m := fdWriteBytesAt m 0x6010 [108, 111]
  let m := fdWriteBytesAt m 0x6040 [120, 121]
  let m := smWriteIov m 0x6200 0x6000 3
  let m := smWriteIov m 0x6210 0x6010 2
  let m := smWriteIov m 0x6250 0x6100 2
  let m := smWriteIov m 0x6260 0x6110 3
  let m := smWriteIov m 0x6280 0x6040 2
  let m := smWriteMsg m 0x6300 0 0x6200 2 0 0 0 0
  let m := smWriteMsg m 0x6340 0 0x6250 2 0 0 0 0
  let m := smWriteMsg m 0x6380 0x6180 0x6250 2 0 0 0 16
  let m := smWriteMsg m 0x63C0 0 0 0 0 0 0 0
  let m := smWriteMsg m 0x6400 0 0x6280 1 0 0 0 0
  let m := smWriteMsg m 0x6440 0 0x6200 1025 0 0 0 0
  let m := m.write32 0x6180 0xEEEE
  let m := m.write32 0x6500 2
  let m := m.write8 0x6502 0x12
  let m := m.write8 0x6503 0x34
  m.write32 0x6504 loopbackAddr

def smSetup : ProcessTable :=
  let (t, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := smMem } } }
  t

def smUnixCheck : Bool :=
  let t := smSetup
  let (t1, rPair) := t.applySyscall 1 (.socketpair afUnix sockStream 0 0x6480)
  let (t2, rSend) := t1.applySyscall 1 (.sendmsg 3 0x6300 0)
  let (t3, rRecv) := t2.applySyscall 1 (.recvmsg 4 0x6340 0)
  let recvOk := match t3.find? 1 with
    | none => false
    | some p =>
        let m := p.machine.cpu.mem
        fdReadBytesAt m 0x6100 2 == [104, 101] &&
        fdReadBytesAt m 0x6110 3 == [108, 108, 111] &&
        m.read32 (0x6340 + 48) == 0 &&
        m.read64 (0x6340 + 40) == 0
  let (_, rEmpty) := t3.applySyscall 1 (.recvmsg 4 0x6340 0)
  let (t4, rSendZero) := t3.applySyscall 1 (.sendmsg 3 0x63C0 0)
  let (t5, rSendXY) := t4.applySyscall 1 (.sendmsg 3 0x6400 0)
  let (t6, rRecvSrc) := t5.applySyscall 1 (.recvmsg 4 0x6380 0)
  let srcOk := match t6.find? 1 with
    | none => false
    | some p =>
        let m := p.machine.cpu.mem
        fdReadBytesAt m 0x6100 2 == [120, 121] &&
        m.read32 (0x6180) == 0xEEEE &&
        m.read32 (0x6380 + 8) == 0 &&
        m.read32 (0x6380 + 48) == 0 &&
        m.read64 (0x6380 + 40) == 0
  let (_, rNullSend) := t.applySyscall 1 (.sendmsg 3 0 0)
  let (_, rNullRecv) := t.applySyscall 1 (.recvmsg 4 0 0)
  let (_, rBadIov) := t1.applySyscall 1 (.sendmsg 3 0x6440 0)
  let (_, rBadFdSend) := t.applySyscall 1 (.sendmsg 99 0x6300 0)
  let (_, rBadFdRecv) := t.applySyscall 1 (.recvmsg 99 0x6340 0)
  let (tu, su) := t.applySyscall 1 (.socket afInet sockStream 0)
  let (_, rUnconnSend) := tu.applySyscall 1 (.sendmsg su 0x6300 0)
  let (_, rUnconnRecv) := tu.applySyscall 1 (.recvmsg su 0x6340 0)
  let (ts, rShutWr) := t1.applySyscall 1 (.shutdown 3 shutWr)
  let (_, rShutSend) := ts.applySyscall 1 (.sendmsg 3 0x6300 0)
  let (tr, rShutRd) := t1.applySyscall 1 (.shutdown 4 shutRd)
  let (_, rShutRecv) := tr.applySyscall 1 (.recvmsg 4 0x6340 0)
  rPair == 0 && rSend == 5 && rRecv == 5 && recvOk &&
  rEmpty == errnoValue eagain && rSendZero == 0 && rSendXY == 2 &&
  rRecvSrc == 2 && srcOk &&
  rNullSend == errnoValue efault && rNullRecv == errnoValue efault &&
  rBadIov == errnoValue einval &&
  rBadFdSend == errnoValue ebadf && rBadFdRecv == errnoValue ebadf &&
  su == 3 && rUnconnSend == errnoValue enotconn &&
  rUnconnRecv == errnoValue enotconn &&
  rShutWr == 0 && rShutSend == errnoValue epipe &&
  rShutRd == 0 && rShutRecv == 0

theorem sendmsg_recvmsg_unix_semantics : smUnixCheck = true := by
  native_decide

def smInetCheck : Bool :=
  let t := smSetup
  let (ta, srv) := t.applySyscall 1 (.socket afInet sockStream 0)
  let (tb, rBind) := ta.applySyscall 1 (.bind srv 0x6500 sockaddrInSize)
  let (tc, rListen) := tb.applySyscall 1 (.listen srv 1)
  let (td, cli) := tc.applySyscall 1 (.socket afInet sockStream 0)
  let (te, rConnect) := td.applySyscall 1 (.connect cli 0x6500 sockaddrInSize)
  let (tf, rAccept) := te.applySyscall 1 (.accept srv 0 0)
  let (tg, rSend) := tf.applySyscall 1 (.sendmsg cli 0x6300 0)
  let (th, rRecv) := tg.applySyscall 1 (.recvmsg 5 0x6380 0)
  match th.find? 1 with
  | none => false
  | some p =>
      let m := p.machine.cpu.mem
      srv == 3 && cli == 4 && rBind == 0 && rListen == 0 &&
      rConnect == 0 && rAccept == 5 &&
      rSend == 5 && rRecv == 5 &&
      fdReadBytesAt m 0x6100 2 == [104, 101] &&
      fdReadBytesAt m 0x6110 3 == [108, 108, 111] &&
      (m.read32 0x6180 &&& 0xFFFF) == 2 &&
      m.read32 0x6184 == loopbackAddr &&
      m.read32 (0x6380 + 8) == sockaddrInSize.toUInt32 &&
      m.read32 (0x6380 + 48) == 0 &&
      m.read64 (0x6380 + 40) == 0 &&
      (m.read8 0x6182 != 0 || m.read8 0x6183 != 0)

theorem sendmsg_recvmsg_inet_semantics : smInetCheck = true := by
  native_decide
