-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! Linux stream socket syscalls: socket/socketpair/bind/listen/connect/accept4,
    sockaddr_in handling, read/write queues, shutdown and socket options. -/

def sockDecodeState (nr a0 a1 a2 a3 a4 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3
      |>.set (x 4) a4 }

def sockConstCheck : Bool :=
  sysSocket == 198 && sysSocketpair == 199 && sysBind == 200 &&
  sysListen == 201 && sysAccept == 202 && sysAccept4 == 242 &&
  sysConnect == 203 && sysGetsockname == 204 && sysGetpeername == 205 &&
  sysSetsockopt == 208 && sysGetsockopt == 209 && sysShutdown == 210 &&
  afUnix == 1 && afInet == 2 && sockStream == 1 && sockTypeMask == 0xF &&
  sockCloexec == 0x80000 && sockNonblock == 0x800 && sockFlagsMask == 0x80800 &&
  solSocket == 1 && soReuseAddr == 2 && shutRd == 0 && shutWr == 1 &&
  shutRdwr == 2 && sockaddrInSize == 16 && loopbackAddr == 0x0100007F &&
  eafnosupport == 97 && esocktnosupport == 94 && eprotonosupport == 93 &&
  eaddrinuse == 98 && eisconn == 106 && enotconn == 107 && econnrefused == 111 &&
  decodeSyscall (sockDecodeState 198 2 1 0 0 0) == .socket 2 1 0 &&
  decodeSyscall (sockDecodeState 199 1 1 0 0x6000 0) ==
    .socketpair 1 1 0 0x6000 &&
  decodeSyscall (sockDecodeState 200 3 0x6000 16 0 0) == .bind 3 0x6000 16 &&
  decodeSyscall (sockDecodeState 242 3 0x6020 0x6030 0x80000 0) ==
    .accept4 3 0x6020 0x6030 0x80000 &&
  decodeSyscall (sockDecodeState 208 3 1 2 0x6040 8) ==
    .setsockopt 3 1 2 0x6040 8 &&
  decodeSyscall (sockDecodeState 210 3 2 0 0 0) == .shutdown 3 2

theorem socket_constants_and_decode : sockConstCheck = true := by
  native_decide

def sockProcMem : Memory :=
  let m := writeSockaddrIn Memory.zero 0x6000 12345
  let m := writeSockaddrIn m 0x6010 54321
  let m := fdWriteBytesAt m 0x6100 [97, 98, 99, 100, 101, 102]
  let m := m.write32 0x6040 0
  m.write32 0x6044 4

def sockSetup : ProcessTable :=
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := sockProcMem } } }
  t1

def socketpairCheck : Bool :=
  let t := sockSetup
  let (t1, rPair) := t.applySyscall 1
    (.socketpair afUnix (sockStream ||| sockCloexec ||| sockNonblock) 0 0x6000)
  match t1.find? 1 with
  | none => false
  | some p1 =>
      let fd0 := (p1.machine.cpu.mem.read32 0x6000).toUInt64
      let fd1 := (p1.machine.cpu.mem.read32 0x6004).toUInt64
      let (t2, rWr) := t1.applySyscall 1 (.write fd0 0x6100 3)
      let (t3, rRd) := t2.applySyscall 1 (.read fd1 0x6200 3)
      let (t4, rAgain) := t3.applySyscall 1 (.read fd1 0x6200 3)
      let (t5, rClose) := t4.applySyscall 1 (.close fd0)
      let (t6, rEof) := t5.applySyscall 1 (.read fd1 0x6200 3)
      let (_, rEpipe) := t6.applySyscall 1 (.write fd1 0x6100 1)
      let (t7, rPair2) := t6.applySyscall 1 (.socketpair afUnix sockStream 0 0x6008)
      let fd2 := match t7.find? 1 with
        | some p => (p.machine.cpu.mem.read32 0x6008).toUInt64
        | none => 0
      let (t8, rShut) := t7.applySyscall 1 (.shutdown fd2 shutWr)
      let (_, rShutWr) := t8.applySyscall 1 (.write fd2 0x6100 1)
      let (_, rBadShut) := t8.applySyscall 1 (.shutdown fd2 3)
      rPair == 0 && fd0 == 3 && fd1 == 4 &&
      p1.fds.lookup 3 == some { kind := .socket 1, cloexec := true } &&
      p1.fds.lookup 4 == some { kind := .socket 2, cloexec := true } &&
      t1.sockets.length == 2 &&
      rWr == 3 && rRd == 3 &&
      (t3.find? 1).map (fun p =>
        fdReadBytesAt p.machine.cpu.mem 0x6200 3 == [97, 98, 99]) == some true &&
      rAgain == errnoValue eagain &&
      rClose == 0 && rEof == 0 && rEpipe == errnoValue epipe &&
      rPair2 == 0 && rShut == 0 && rShutWr == errnoValue epipe && rBadShut == errnoValue einval

theorem socketpair_stream_queues_shutdown :
    socketpairCheck = true := by
  native_decide

def inetSocketCheck : Bool :=
  let t := sockSetup
  let (t1, lfd) := t.applySyscall 1 (.socket afInet (sockStream ||| sockCloexec) 0)
  let (_, rBadDomain) := t.applySyscall 1 (.socket 99 sockStream 0)
  let (_, rBadType) := t.applySyscall 1 (.socket afInet 2 0)
  let (_, rBadProto) := t.applySyscall 1 (.socket afInet sockStream 1)
  let (t2, rSockOpt) := t1.applySyscall 1 (.setsockopt lfd solSocket soReuseAddr 0 0)
  let (t3, rGetOpt) := t2.applySyscall 1 (.getsockopt lfd solSocket soReuseAddr 0x6040 0x6044)
  let (t4, rBind) := t3.applySyscall 1 (.bind lfd 0x6000 16)
  let (_, rBindAgain) := t4.applySyscall 1 (.bind lfd 0x6000 16)
  let (t5, rListen) := t4.applySyscall 1 (.listen lfd 8)
  let (t6, cfd) := t5.applySyscall 1 (.socket afInet sockStream 0)
  let (t7, rConn) := t6.applySyscall 1 (.connect cfd 0x6000 16)
  let (_, rConnAgain) := t7.applySyscall 1 (.connect cfd 0x6000 16)
  let (_, rConnRefused) := t6.applySyscall 1 (.connect cfd 0x6010 16)
  let (t8, sfd) := t7.applySyscall 1
    (.accept4 lfd 0x6020 0x6030 sockCloexec)
  let (_, rAcceptEmpty) := t8.applySyscall 1 (.accept lfd 0x6020 0x6030)
  let (_, rPeerListener) := t8.applySyscall 1 (.getpeername lfd 0x6020 0x6030)
  let (t10, rPeerClient) := t8.applySyscall 1 (.getpeername sfd 0x6020 0x6030)
  let (t11, rNameServer) := t10.applySyscall 1 (.getsockname lfd 0x6020 0x6030)
  let (t12, rWr1) := t11.applySyscall 1 (.write cfd 0x6100 5)
  let (t13, rRd1) := t12.applySyscall 1 (.read sfd 0x6200 5)
  let (t14, rWr2) := t13.applySyscall 1 (.write sfd 0x6100 6)
  let (t15, rRd2) := t14.applySyscall 1 (.read cfd 0x6210 6)
  let (t16, fdConflict) := t15.applySyscall 1 (.socket afInet sockStream 0)
  let (_, rConflict) := t16.applySyscall 1 (.bind fdConflict 0x6000 16)
  let (t17, rShut) := t16.applySyscall 1 (.shutdown cfd shutWr)
  let (_, rShutWr) := t17.applySyscall 1 (.write cfd 0x6100 1)
  match t3.find? 1, t8.find? 1, t10.find? 1, t13.find? 1, t15.find? 1 with
  | some p3, some p8, some p10, some p13, some p15 =>
      let m3 := p3.machine.cpu.mem
      let m8 := p8.machine.cpu.mem
      let m10 := p10.machine.cpu.mem
      let m13 := p13.machine.cpu.mem
      let m15 := p15.machine.cpu.mem
      lfd == 3 && rBadDomain == errnoValue eafnosupport &&
      rBadType == errnoValue esocktnosupport &&
      rBadProto == errnoValue eprotonosupport &&
      rSockOpt == 0 && rGetOpt == 0 &&
      m3.read32 0x6040 == 1 && m3.read32 0x6044 == 4 &&
      rBind == 0 && rBindAgain == errnoValue einval && rListen == 0 &&
      cfd == 4 && rConn == 0 && rConnAgain == errnoValue eisconn &&
      rConnRefused == errnoValue econnrefused &&
      sfd == 5 &&
      p8.fds.lookup 5 == some { kind := .socket 3, cloexec := true } &&
      ((t8.sockets.find? (fun e => e.1 == 3)).map (fun e => e.2.backlog.isEmpty) == some true) &&
      parseSockaddrIn m8 0x6020 16 == some 40000 &&
      m8.read32 0x6030 == 16 &&
      rAcceptEmpty == errnoValue eagain &&
      rPeerListener == errnoValue enotconn &&
      rPeerClient == 0 &&
      parseSockaddrIn m10 0x6020 16 == some 40000 &&
      rNameServer == 0 && parseSockaddrIn m10 0x6020 16 == some 40000 &&
      rWr1 == 5 && rRd1 == 5 &&
      fdReadBytesAt m13 0x6200 5 == [97, 98, 99, 100, 101] &&
      rWr2 == 6 && rRd2 == 6 &&
      fdReadBytesAt m15 0x6210 6 == [97, 98, 99, 100, 101, 102] &&
      rConflict == errnoValue eaddrinuse &&
      rShut == 0 && rShutWr == errnoValue epipe
  | _, _, _, _, _ => false

theorem socket_inet_bind_listen_connect_accept :
    inetSocketCheck = true := by
  native_decide
