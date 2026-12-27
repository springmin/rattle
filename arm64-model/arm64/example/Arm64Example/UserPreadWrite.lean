-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! pread64(67) and pwrite64(68): positioned file I/O that leaves the shared
    open-file offset unchanged, zero-filled pwrite extension, access-mode and
    negative-offset validation, and ESPIPE for non-file descriptors. -/

def pwDecodeState (nr a0 a1 a2 a3 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3 }

def pwConstCheck : Bool :=
  sysPread64 == 67 && sysPwrite64 == 68 &&
  decodeSyscall (pwDecodeState 67 3 0x6200 3 1) ==
    .pread64 3 0x6200 3 1 &&
  decodeSyscall (pwDecodeState 68 3 0x6100 2 2) ==
    .pwrite64 3 0x6100 2 2

theorem pread_pwrite_constants_and_decode : pwConstCheck = true := by
  native_decide

def pwPutCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

def pwProcMem : Memory :=
  let m := Memory.zero
  let m := pwPutCStr m 0x6000 "pread.txt"
  fdWriteBytesAt m 0x6100 [88, 89]

def pwSetup : ProcessTable :=
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := pwProcMem } } }
  { t1 with filesystem := [("pread.txt", [97, 98, 99, 100, 101])] }

private def pwMemOf (t : ProcessTable) : Memory :=
  match t.find? 1 with
  | some p => p.machine.cpu.mem
  | none => Memory.zero

private def pwReadU32 (t : ProcessTable) (addr : UInt64) : UInt32 :=
  (pwMemOf t).read32 addr

private def pwOffset? (t : ProcessTable) : Option Nat :=
  (t.openFiles.lookup 1).map (fun d => d.offset)

def pwCheck : Bool :=
  let t := pwSetup
  let (tOpen, fd) := t.applySyscall 1 (.openat atFdcwd 0x6000 oRdwr 0)
  let (tPre1, rPre1) := tOpen.applySyscall 1 (.pread64 fd 0x6200 3 1)
  let mPre1 := pwMemOf tPre1
  let pre1Ok :=
    rPre1 == 3 && mPre1.read8 0x6200 == 98 && mPre1.read8 0x6201 == 99 &&
    mPre1.read8 0x6202 == 100 && pwOffset? tPre1 == some 0
  let (tPw1, rPw1) := tPre1.applySyscall 1 (.pwrite64 fd 0x6100 2 2)
  let pw1Ok :=
    rPw1 == 2 && tPw1.fsFind? "pread.txt" == some [97, 98, 88, 89, 101] &&
    pwOffset? tPw1 == some 0
  let (tRead, rRead) := tPw1.applySyscall 1 (.read fd 0x6300 5)
  let mRead := pwMemOf tRead
  let readOk :=
    rRead == 5 && mRead.read8 0x6300 == 97 && mRead.read8 0x6301 == 98 &&
    mRead.read8 0x6302 == 88 && mRead.read8 0x6303 == 89 &&
    mRead.read8 0x6304 == 101 && pwOffset? tRead == some 5
  let (tPast, rPast) := tRead.applySyscall 1 (.pread64 fd 0x6200 4 10)
  let pastOk := rPast == 0 && pwOffset? tPast == some 5
  let (tExt, rExt) := tPast.applySyscall 1 (.pwrite64 fd 0x6100 2 6)
  let extOk :=
    rExt == 2 &&
    tExt.fsFind? "pread.txt" == some [97, 98, 88, 89, 101, 0, 88, 89] &&
    pwOffset? tExt == some 5
  let (_tZeroR, rZeroR) := tOpen.applySyscall 1 (.pread64 fd 0x6200 0 0)
  let (tZeroW, rZeroW) := tOpen.applySyscall 1 (.pwrite64 fd 0x6100 0 100)
  let zeroOk :=
    rZeroR == 0 && rZeroW == 0 &&
    tZeroW.fsFind? "pread.txt" == some [97, 98, 99, 100, 101]
  let (_, rBadOffR) := tOpen.applySyscall 1
    (.pread64 fd 0x6200 1 0xFFFFFFFFFFFFFFFF)
  let (_, rBadOffW) := tOpen.applySyscall 1
    (.pwrite64 fd 0x6100 1 0xFFFFFFFFFFFFFFFF)
  let (_, rBadFdR) := tOpen.applySyscall 1 (.pread64 99 0x6200 1 0)
  let (_, rBadFdW) := tOpen.applySyscall 1 (.pwrite64 99 0x6100 1 0)
  let (tRo, fdRo) := tOpen.applySyscall 1 (.openat atFdcwd 0x6000 oRdonly 0)
  let (_, rWrRo) := tRo.applySyscall 1 (.pwrite64 fdRo 0x6100 1 0)
  let (tRoRd, rRdRo) := tRo.applySyscall 1 (.pread64 fdRo 0x6200 3 1)
  let mRoRd := pwMemOf tRoRd
  let roOk :=
    rWrRo == errnoValue ebadf && rRdRo == 3 &&
    mRoRd.read8 0x6200 == 98 && mRoRd.read8 0x6201 == 99 &&
    mRoRd.read8 0x6202 == 100
  let (tWo, fdWo) := tOpen.applySyscall 1 (.openat atFdcwd 0x6000 oWronly 0)
  let (_, rRdWo) := tWo.applySyscall 1 (.pread64 fdWo 0x6200 1 0)
  let (tWoPw, rWrWo) := tWo.applySyscall 1 (.pwrite64 fdWo 0x6100 1 0)
  let woOk :=
    rRdWo == errnoValue ebadf && rWrWo == 1 &&
    tWoPw.fsFind? "pread.txt" == some [88, 98, 99, 100, 101]
  let (tPipe, rPipe) := tOpen.applySyscall 1 (.pipe2 0x6400 0)
  let pipeR := (pwReadU32 tPipe 0x6400).toUInt64
  let pipeW := (pwReadU32 tPipe 0x6404).toUInt64
  let (_, rPipeRead) := tPipe.applySyscall 1 (.pread64 pipeR 0x6200 1 0)
  let (_, rPipeWrite) := tPipe.applySyscall 1 (.pwrite64 pipeW 0x6100 1 0)
  let pipeOk :=
    rPipe == 0 && pipeR != 0 && pipeW != 0 &&
    rPipeRead == errnoValue espipe && rPipeWrite == errnoValue espipe
  fd == 3 && pre1Ok && pw1Ok && readOk && pastOk && extOk &&
  zeroOk && rBadOffR == errnoValue einval &&
  rBadOffW == errnoValue einval && rBadFdR == errnoValue ebadf &&
  rBadFdW == errnoValue ebadf && roOk && woOk && pipeOk

theorem pread64_pwrite64_semantics : pwCheck = true := by
  native_decide
