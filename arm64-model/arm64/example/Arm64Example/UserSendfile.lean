-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! sendfile(71), sync(81) and syncfs(267): file-to-file and file-to-socket
    copying, implicit vs explicit offset updates, access-mode and negative
    offset validation, and sync/syncfs descriptor checks. -/

def sfDecodeState (nr a0 a1 a2 a3 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3 }

def sfConstCheck : Bool :=
  sysSendfile == 71 && sysSync == 81 && sysSyncfs == 267 &&
  decodeSyscall (sfDecodeState 71 4 3 0 2) == .sendfile 4 3 0 2 &&
  decodeSyscall { regs := RegFile.zero.set (x 8) 81 } == .sync &&
  decodeSyscall (sfDecodeState 267 3 0 0 0) == .syncfs 3

theorem sendfile_sync_constants_and_decode : sfConstCheck = true := by
  native_decide

def sfPutCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

def sfMem : Memory :=
  let m := sfPutCStr Memory.zero 0x6000 "in.txt"
  let m := sfPutCStr m 0x6010 "out.txt"
  let m := m.write64 0x6200 1
  m.write64 0x6220 0xFFFFFFFFFFFFFFFF

def sfSetup : ProcessTable :=
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := sfMem } } }
  { t1 with filesystem := [("in.txt", [97, 98, 99, 100, 101]), ("out.txt", [])] }

private def sfMemOf (t : ProcessTable) : Memory :=
  match t.find? 1 with
  | some p => p.machine.cpu.mem
  | none => Memory.zero

def sfCheck : Bool :=
  let t := sfSetup
  let (tIn, inFd) := t.applySyscall 1 (.openat atFdcwd 0x6000 oRdonly 0)
  let (tOut, outFd) := tIn.applySyscall 1 (.openat atFdcwd 0x6010 oRdwr 0)
  let (tRo, roOutFd) := tIn.applySyscall 1 (.openat atFdcwd 0x6010 oRdonly 0)
  let (tWo, woInFd) := tIn.applySyscall 1 (.openat atFdcwd 0x6000 oWronly 0)
  -- Implicit current-offset copy: "abc" from input offset 0, both offsets advance.
  let (tSf1, rSf1) := tOut.applySyscall 1 (.sendfile outFd inFd 0 3)
  let sf1Ok :=
    rSf1 == 3 && tSf1.fsFind? "out.txt" == some [97, 98, 99] &&
    (tSf1.openFiles.lookup 1).map (fun (d : FileDesc) => d.offset) == some 3 &&
    (tSf1.openFiles.lookup 2).map (fun (d : FileDesc) => d.offset) == some 3
  -- Explicit offset pointer copies input bytes 1..2 without moving input offset.
  let (tSf2, rSf2) := tSf1.applySyscall 1 (.sendfile outFd inFd 0x6200 2)
  let sf2Ok :=
    rSf2 == 2 && tSf2.fsFind? "out.txt" == some [97, 98, 99, 98, 99] &&
    (sfMemOf tSf2).read64 0x6200 == 3 &&
    (tSf2.openFiles.lookup 1).map (fun (d : FileDesc) => d.offset) == some 3 &&
    (tSf2.openFiles.lookup 2).map (fun (d : FileDesc) => d.offset) == some 5
  -- Implicit copy consumes remaining "de" from input offset 3.
  let (tSf3, rSf3) := tSf2.applySyscall 1 (.sendfile outFd inFd 0 10)
  let sf3Ok :=
    rSf3 == 2 &&
    tSf3.fsFind? "out.txt" == some [97, 98, 99, 98, 99, 100, 101] &&
    (tSf3.openFiles.lookup 1).map (fun (d : FileDesc) => d.offset) == some 5 &&
    (tSf3.openFiles.lookup 2).map (fun (d : FileDesc) => d.offset) == some 7
  -- File-to-socket queueing through socketpair peer receive queue.
  let (tSock, rSock) := tIn.applySyscall 1
    (.socketpair afUnix sockStream 0 0x6410)
  let mSock := sfMemOf tSock
  let sockA := (mSock.read32 0x6410).toUInt64
  let sockB := (mSock.read32 0x6414).toUInt64
  let (tSfSock, rSfSock) := tSock.applySyscall 1
    (.sendfile sockA inFd 0 2)
  let (tSockR, rSockR) := tSfSock.applySyscall 1 (.read sockB 0x6300 2)
  let mSockR := sfMemOf tSockR
  let sockOk :=
    rSock == 0 && sockA != 0 && sockB != 0 &&
    rSfSock == 2 && rSockR == 2 &&
    mSockR.read8 0x6300 == 97 && mSockR.read8 0x6301 == 98
  -- Error paths: invalid fds, access modes, negative explicit offset.
  let (_, rBadOut) := tOut.applySyscall 1 (.sendfile 99 inFd 0 1)
  let (_, rBadIn) := tOut.applySyscall 1 (.sendfile outFd 99 0 1)
  let (_, rRoOut) := tRo.applySyscall 1 (.sendfile roOutFd inFd 0 1)
  let (_, rWoIn) := tWo.applySyscall 1 (.sendfile outFd woInFd 0 1)
  let (_, rNegOff) := tOut.applySyscall 1 (.sendfile outFd inFd 0x6220 1)
  let (_, rZero) := tOut.applySyscall 1 (.sendfile outFd inFd 0 0)
  -- sync and syncfs descriptor validation.
  let (_, rSync) := tOut.applySyscall 1 .sync
  let (_, rSyncfs) := tOut.applySyscall 1 (.syncfs outFd)
  let (_, rSyncfsBad) := tOut.applySyscall 1 (.syncfs 99)
  let (_, rSyncBadPid) := tOut.applySyscall 99 .sync
  outFd != 0 && sf1Ok && sf2Ok && sf3Ok && sockOk &&
  rBadOut == errnoValue ebadf && rBadIn == errnoValue ebadf &&
  rRoOut == errnoValue ebadf && rWoIn == errnoValue ebadf &&
  rNegOff == errnoValue einval && rZero == 0 &&
  rSync == 0 && rSyncfs == 0 && rSyncfsBad == errnoValue ebadf &&
  rSyncBadPid == errnoValue esrch

theorem sendfile_syncfs_semantics : sfCheck = true := by
  native_decide
