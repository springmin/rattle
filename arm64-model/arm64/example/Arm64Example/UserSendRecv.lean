-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! sendto(206)/recvfrom(207): AF_UNIX socketpair and AF_INET loopback
    stream transfers, source sockaddr reporting, zero-length/zero-copy
    semantics, shutdown and error paths. -/

def srDecodeState (nr fd buf len flags addr addrlen : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) fd
      |>.set (x 1) buf
      |>.set (x 2) len
      |>.set (x 3) flags
      |>.set (x 4) addr
      |>.set (x 5) addrlen }

def srConstCheck : Bool :=
  sysSendto == 206 && sysRecvfrom == 207 &&
  decodeSyscall (srDecodeState 206 3 0x6000 5 0 0x6200 16) ==
    .sendto 3 0x6000 5 0 0x6200 16 &&
  decodeSyscall (srDecodeState 207 4 0x6100 5 0 0x6200 0x6300) ==
    .recvfrom 4 0x6100 5 0 0x6200 0x6300

theorem sendto_recvfrom_constants_and_decode : srConstCheck = true := by
  native_decide

def srMem : Memory :=
  let m := fdWriteBytesAt Memory.zero 0x6000 [104, 101, 108, 108, 111]
  let m := m.write32 0x6300 16
  let m := m.write32 0x6200 0xEEEE
  let m := m.write32 0x6500 2
  let m := m.write8 0x6502 0x12
  let m := m.write8 0x6503 0x34
  m.write32 0x6504 loopbackAddr

def srSetup : ProcessTable :=
  let (t, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := srMem } } }
  t

def srUnixCheck : Bool :=
  let t := srSetup
  let (t1, rPair) := t.applySyscall 1 (.socketpair afUnix sockStream 0 0x6400)
  let fdsOk := match t1.find? 1 with
    | none => false
    | some p => p.machine.cpu.mem.read32 0x6400 == 3 &&
        p.machine.cpu.mem.read32 0x6404 == 4
  let (t2, rSend) := t1.applySyscall 1 (.sendto 3 0x6000 5 0 0 0)
  let (t3, rRecv) := t2.applySyscall 1 (.recvfrom 4 0x6100 5 0 0 0)
  let recvOk := match t3.find? 1 with
    | none => false
    | some p => fdReadBytesAt p.machine.cpu.mem 0x6100 5 ==
        [104, 101, 108, 108, 111]
  let (_, rEmpty) := t3.applySyscall 1 (.recvfrom 4 0x6100 5 0 0 0)
  let (t4, rSendZero) := t3.applySyscall 1 (.sendto 3 0x6000 0 0 0 0)
  let (t5, rSendAddr) := t4.applySyscall 1
    (.sendto 3 0x6000 3 0 0x6200 16)
  let (t6, rRecvZero) := t5.applySyscall 1 (.recvfrom 4 0x6100 0 0 0 0)
  let (t7, rRecvAddr) := t6.applySyscall 1
    (.recvfrom 4 0x6100 3 0 0x6200 0x6300)
  let addrOk := match t7.find? 1 with
    | none => false
    | some p =>
        let m := p.machine.cpu.mem
        fdReadBytesAt m 0x6100 3 == [104, 101, 108] &&
        m.read32 0x6200 == 0xEEEE && m.read32 0x6300 == 0
  let (_, rBadAddrLen) := t3.applySyscall 1
    (.recvfrom 4 0x6100 5 0 0x6200 0)
  let (_, rBadFdSend) := t.applySyscall 1 (.sendto 99 0x6000 5 0 0 0)
  let (_, rBadFdRecv) := t.applySyscall 1 (.recvfrom 99 0x6100 5 0 0 0)
  let (_, rStdinSend) := t.applySyscall 1 (.sendto 0 0x6000 5 0 0 0)
  let (_, rStdinRecv) := t.applySyscall 1 (.recvfrom 0 0x6100 5 0 0 0)
  let (tu, su) := t.applySyscall 1 (.socket afInet sockStream 0)
  let (_, rUnconnSend) := tu.applySyscall 1 (.sendto su 0x6000 5 0 0 0)
  let (_, rUnconnRecv) := tu.applySyscall 1 (.recvfrom su 0x6100 5 0 0 0)
  let (ts, rShutWr) := t1.applySyscall 1 (.shutdown 3 shutWr)
  let (_, rShutSend) := ts.applySyscall 1 (.sendto 3 0x6000 5 0 0 0)
  let (tr, rShutRd) := t1.applySyscall 1 (.shutdown 4 shutRd)
  let (_, rShutRecv) := tr.applySyscall 1 (.recvfrom 4 0x6100 5 0 0 0)
  rPair == 0 && fdsOk && rSend == 5 && rRecv == 5 && recvOk &&
  rEmpty == errnoValue eagain && rSendZero == 0 && rSendAddr == 3 &&
  rRecvZero == 0 && rRecvAddr == 3 && addrOk &&
  rBadAddrLen == errnoValue efault &&
  rBadFdSend == errnoValue ebadf && rBadFdRecv == errnoValue ebadf &&
  rStdinSend == errnoValue ebadf && rStdinRecv == errnoValue ebadf &&
  su == 3 && rUnconnSend == errnoValue enotconn &&
  rUnconnRecv == errnoValue enotconn &&
  rShutWr == 0 && rShutSend == errnoValue epipe &&
  rShutRd == 0 && rShutRecv == 0

theorem sendto_recvfrom_unix_semantics : srUnixCheck = true := by
  native_decide

def srInetCheck : Bool :=
  let t := srSetup
  let (ta, srv) := t.applySyscall 1 (.socket afInet sockStream 0)
  let (tb, rBind) := ta.applySyscall 1 (.bind srv 0x6500 sockaddrInSize)
  let (tc, rListen) := tb.applySyscall 1 (.listen srv 1)
  let (td, cli) := tc.applySyscall 1 (.socket afInet sockStream 0)
  let (te, rConnect) := td.applySyscall 1 (.connect cli 0x6500 sockaddrInSize)
  let (tf, rAccept) := te.applySyscall 1 (.accept srv 0 0)
  let (tg, rSend) := tf.applySyscall 1 (.sendto cli 0x6000 2 0 0 0)
  let (th, rRecv) := tg.applySyscall 1
    (.recvfrom 5 0x6100 2 0 0x6200 0x6300)
  match th.find? 1 with
  | none => false
  | some p =>
      let m := p.machine.cpu.mem
      srv == 3 && cli == 4 && rBind == 0 && rListen == 0 &&
      rConnect == 0 && rAccept == 5 &&
      rSend == 2 && rRecv == 2 &&
      fdReadBytesAt m 0x6100 2 == [104, 101] &&
      (m.read32 0x6200 &&& 0xFFFF) == 2 &&
      m.read32 0x6204 == loopbackAddr &&
      m.read32 0x6300 == sockaddrInSize.toUInt32 &&
      (m.read8 0x6202 != 0 || m.read8 0x6203 != 0)

theorem sendto_recvfrom_inet_semantics : srInetCheck = true := by
  native_decide
