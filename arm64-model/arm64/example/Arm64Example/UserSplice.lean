-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! vmsplice(75)/splice(76)/tee(77): pipe/file transfers, offsets,
    flags and fd validation, EAGAIN/EOF behavior and user iovec transfers. -/

def spDecodeState (nr a0 a1 a2 a3 a4 a5 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3
      |>.set (x 4) a4
      |>.set (x 5) a5 }

def spConstCheck : Bool :=
  sysVmsplice == 75 && sysSplice == 76 && sysTee == 77 &&
  spliceFMove == 1 && spliceFNonblock == 2 && spliceFMore == 4 &&
  spliceFGift == 8 && spliceSupportedFlagsMask == 15 &&
  decodeSyscall (spDecodeState 75 4 0x6200 1 0 0 0) ==
    .vmsplice 4 0x6200 1 0 &&
  decodeSyscall (spDecodeState 76 3 0 6 0 5 2) ==
    .splice 3 0 6 0 5 2 &&
  decodeSyscall (spDecodeState 77 3 6 5 0 0 0) ==
    .tee 3 6 5 0

theorem splice_constants_and_decode : spConstCheck = true := by
  native_decide

def spPutCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

def spMem : Memory :=
  let m := Memory.zero
  let m := spPutCStr m 0x6000 "src.txt"
  let m := spPutCStr m 0x6010 "dst.txt"
  let m := fdWriteBytesAt m 0x6400 "VMS!".toUTF8.toList
  let m := fdWriteBytesAt m 0x6410 "WXYZ".toUTF8.toList
  let m := fdWriteBytesAt m 0x6420 "hello".toUTF8.toList
  let m := fdWriteBytesAt m 0x6430 "abcde".toUTF8.toList
  let m := fdWriteBytesAt m 0x6440 "pq".toUTF8.toList
  let m := fdWriteBytesAt m 0x6450 "rs".toUTF8.toList
  let m := fdWriteBytesAt m 0x6460 "XY".toUTF8.toList
  let m := m.write64 0x6200 0x6400
  let m := m.write64 0x6208 4
  let m := m.write64 0x6220 0x6500
  let m := m.write64 0x6228 2
  let m := m.write64 0x6230 0x6510
  let m := m.write64 0x6238 2
  let m := m.write64 0x6300 2
  let m := m.write64 0x6308 4
  let m := m.write64 0x6310 0xFFFFFFFFFFFFFFFF
  m

def spTable : ProcessTable :=
  let base : ProcessTable :=
    { filesystem := [("src.txt", "abcdef".toUTF8.toList),
                     ("dst.txt", "0123456789".toUTF8.toList)] }
  let (t, _) := base.spawn
    { machine := { cpu := { mem := spMem } } }
  t

private def spMemOf (t : ProcessTable) : Memory :=
  match t.find? 1 with
  | some p => p.machine.cpu.mem
  | none => Memory.zero

private def spBytesOf (t : ProcessTable) (addr : UInt64) (n : Nat) : List UInt8 :=
  (List.range n).map (fun i => (spMemOf t).read8 (addr + UInt64.ofNat i))

private def spFile (t : ProcessTable) (path : String) : String :=
  match t.filesystem.find? (fun e => e.1 == path) with
  | some e => String.fromUTF8! (ByteArray.mk e.2.toArray)
  | none => ""

def spCheck : Bool :=
  let t := spTable
  let (t, rP1) := t.applySyscall 1 (.pipe2 0x6100 0)
  let (t, rP2) := t.applySyscall 1 (.pipe2 0x6110 0)
  -- fds: pipe1 read=3 write=4, pipe2 read=5 write=6.
  let (t, rW1) := t.applySyscall 1 (.write 4 0x6420 5)
  let (t, rTee1) := t.applySyscall 1 (.tee 3 6 5 0)
  let (t, rRd5a) := t.applySyscall 1 (.read 5 0x6520 8)
  let got5a := spBytesOf t 0x6520 5
  let (t, rRd3a) := t.applySyscall 1 (.read 3 0x6530 5)
  let got3a := spBytesOf t 0x6530 5
  -- Empty pipe with live writer: splice/tee/vmsplice return EAGAIN.
  let (_, rSpEmpty) := t.applySyscall 1 (.splice 3 0 6 0 1 0)
  let (_, rTeeEmpty) := t.applySyscall 1 (.tee 3 6 1 0)
  let (_, rVmEmpty) := t.applySyscall 1 (.vmsplice 3 0x6200 1 0)
  -- Tee flags and wrong pipe ends.
  let (_, rTeeFlags) := t.applySyscall 1 (.tee 3 6 1 0x80)
  let (_, rTeeInWrite) := t.applySyscall 1 (.tee 4 6 1 0)
  let (_, rTeeOutRead) := t.applySyscall 1 (.tee 3 5 1 0)
  -- Tee duplicates a prefix without consuming input.
  let (t, _) := t.applySyscall 1 (.write 4 0x6430 5)
  let (t, rTee2) := t.applySyscall 1 (.tee 3 6 3 0)
  let (t, rRd5b) := t.applySyscall 1 (.read 5 0x6540 3)
  let got5b := spBytesOf t 0x6540 3
  let (t, rRd3b) := t.applySyscall 1 (.read 3 0x6550 5)
  let got3b := spBytesOf t 0x6550 5
  -- Splice moves bytes from one pipe to another.
  let (t, _) := t.applySyscall 1 (.write 4 0x6430 5)
  let (t, rSpPipe) := t.applySyscall 1 (.splice 3 0 6 0 2 0)
  let (t, rRd5c) := t.applySyscall 1 (.read 5 0x6560 2)
  let got5c := spBytesOf t 0x6560 2
  let (t, rRd3c) := t.applySyscall 1 (.read 3 0x6570 5)
  let got3c := spBytesOf t 0x6570 3
  -- vmsplice writes user bytes into a pipe and reads pipe bytes into iovecs.
  let (t, rVmWrite) := t.applySyscall 1 (.vmsplice 4 0x6200 1 0)
  let (t, rRdVm) := t.applySyscall 1 (.read 3 0x6580 4)
  let gotVm := spBytesOf t 0x6580 4
  let (t, _) := t.applySyscall 1 (.write 4 0x6410 4)
  let (t, rVmRead) := t.applySyscall 1 (.vmsplice 3 0x6220 2 0)
  let gotIovA := spBytesOf t 0x6500 2
  let gotIovB := spBytesOf t 0x6510 2
  let (_, rVmFlags) := t.applySyscall 1 (.vmsplice 4 0x6200 1 0x80)
  let (_, rVmTooMany) := t.applySyscall 1 (.vmsplice 4 0x6200 2000 0)
  -- Open regular files (expected fds 7 and 8).
  let (t, rOpenS) := t.applySyscall 1 (.openat atFdcwd 0x6000 oRdonly 0)
  let srcFd := rOpenS
  let (t, rOpenD) := t.applySyscall 1 (.openat atFdcwd 0x6010 oRdwr 0)
  let dstFd := rOpenD
  let (_, rVmFile) := t.applySyscall 1 (.vmsplice srcFd 0x6200 1 0)
  let (_, rSpFileFile) := t.applySyscall 1 (.splice srcFd 0 dstFd 0 2 0)
  let (_, rSpFlags) := t.applySyscall 1 (.splice 3 0 6 0 1 0x80)
  let (_, rSpPipeOff) := t.applySyscall 1 (.splice 3 0x6300 6 0 1 0)
  let (_, rSpInWrite) := t.applySyscall 1 (.splice 4 0 6 0 1 0)
  let (_, rSpOutRead) := t.applySyscall 1 (.splice 3 0 5 0 1 0)
  let (_, rSpOutRO) := t.applySyscall 1 (.splice 3 0 srcFd 0 1 0)
  let (_, rSpNeg) := t.applySyscall 1 (.splice srcFd 0x6310 6 0 1 0)
  -- File->pipe with explicit offset updates the pointer but not file offset.
  let (t, rSpInOff) := t.applySyscall 1 (.splice srcFd 0x6300 6 0 3 0)
  let offAfter := (spMemOf t).read64 0x6300
  let (t, rRdSpIn) := t.applySyscall 1 (.read 5 0x6590 3)
  let gotSpIn := spBytesOf t 0x6590 3
  let (t, rSpInSeq1) := t.applySyscall 1 (.splice srcFd 0 6 0 2 0)
  let (t, rRdSpSeq1) := t.applySyscall 1 (.read 5 0x65A0 2)
  let gotSpSeq1 := spBytesOf t 0x65A0 2
  let (t, rSpInSeq2) := t.applySyscall 1 (.splice srcFd 0 6 0 2 0)
  let (t, rRdSpSeq2) := t.applySyscall 1 (.read 5 0x65B0 2)
  let gotSpSeq2 := spBytesOf t 0x65B0 2
  -- Pipe->file with explicit offset then file-offset sequential writes.
  let (t, _) := t.applySyscall 1 (.write 4 0x6460 2)
  let (t, rSpOutOff) := t.applySyscall 1 (.splice 3 0 dstFd 0x6308 2 0)
  let offOutAfter := (spMemOf t).read64 0x6308
  let file1 := spFile t "dst.txt"
  let (t, _) := t.applySyscall 1 (.write 4 0x6440 2)
  let (t, rSpOutSeq1) := t.applySyscall 1 (.splice 3 0 dstFd 0 2 0)
  let file2 := spFile t "dst.txt"
  let (t, _) := t.applySyscall 1 (.write 4 0x6450 2)
  let (t, rSpOutSeq2) := t.applySyscall 1 (.splice 3 0 dstFd 0 2 0)
  let file3 := spFile t "dst.txt"
  -- Closing pipe1's writer turns empty-pipe operations into EOF (0).
  let (t, rClose) := t.applySyscall 1 (.close 4)
  let (_, rSpEof) := t.applySyscall 1 (.splice 3 0 6 0 1 0)
  let (_, rTeeEof) := t.applySyscall 1 (.tee 3 6 1 0)
  let (_, rVmEof) := t.applySyscall 1 (.vmsplice 3 0x6200 1 0)
  rP1 == 0 && rP2 == 0 && rW1 == 5 && rTee1 == 5 &&
  rRd5a == 5 && got5a == "hello".toUTF8.toList &&
  rRd3a == 5 && got3a == "hello".toUTF8.toList &&
  rSpEmpty == errnoValue eagain && rTeeEmpty == errnoValue eagain &&
  rVmEmpty == errnoValue eagain &&
  rTeeFlags == errnoValue einval &&
  rTeeInWrite == errnoValue ebadf && rTeeOutRead == errnoValue ebadf &&
  rTee2 == 3 && rRd5b == 3 && got5b == "abc".toUTF8.toList &&
  rRd3b == 5 && got3b == "abcde".toUTF8.toList &&
  rSpPipe == 2 && rRd5c == 2 && got5c == "ab".toUTF8.toList &&
  rRd3c == 3 && got3c == "cde".toUTF8.toList &&
  rVmWrite == 4 && rRdVm == 4 && gotVm == "VMS!".toUTF8.toList &&
  rVmRead == 4 && gotIovA == "WX".toUTF8.toList &&
  gotIovB == "YZ".toUTF8.toList &&
  rVmFlags == errnoValue einval && rVmTooMany == errnoValue einval &&
  srcFd == 7 && dstFd == 8 && rVmFile == errnoValue ebadf &&
  rSpFileFile == errnoValue einval && rSpFlags == errnoValue einval &&
  rSpPipeOff == errnoValue espipe && rSpInWrite == errnoValue ebadf &&
  rSpOutRead == errnoValue ebadf && rSpOutRO == errnoValue ebadf &&
  rSpNeg == errnoValue einval &&
  rSpInOff == 3 && offAfter == 5 && rRdSpIn == 3 &&
  gotSpIn == "cde".toUTF8.toList &&
  rSpInSeq1 == 2 && rRdSpSeq1 == 2 && gotSpSeq1 == "ab".toUTF8.toList &&
  rSpInSeq2 == 2 && rRdSpSeq2 == 2 && gotSpSeq2 == "cd".toUTF8.toList &&
  rSpOutOff == 2 && offOutAfter == 6 && file1 == "0123XY6789" &&
  rSpOutSeq1 == 2 && file2 == "pq23XY6789" &&
  rSpOutSeq2 == 2 && file3 == "pqrsXY6789" &&
  rClose == 0 && rSpEof == 0 && rTeeEof == 0 && rVmEof == 0

theorem splice_tee_vmsplice_semantics : spCheck = true := by
  native_decide
