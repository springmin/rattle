-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! preadv(69) and pwritev(70): positioned gather/scatter iovec file I/O
    preserving the shared file offset, zero-filled pwritev extension, iovec
    bounds validation, access-mode checks and ESPIPE on non-file descriptors. -/

def pvwDecodeState (nr a0 a1 a2 a3 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3 }

def pvwConstCheck : Bool :=
  sysPreadv == 69 && sysPwritev == 70 &&
  decodeSyscall (pvwDecodeState 69 3 0x6540 2 1) ==
    .preadv 3 0x6540 2 1 &&
  decodeSyscall (pvwDecodeState 70 3 0x6500 2 2) ==
    .pwritev 3 0x6500 2 2

theorem preadv_pwritev_constants_and_decode : pvwConstCheck = true := by
  native_decide

def pvwPutCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

def pvwWriteIov (m : Memory) (addr base0 len0 base1 len1 : UInt64) : Memory :=
  let m := m.write64 addr base0
  let m := m.write64 (addr + 8) len0
  let m := m.write64 (addr + 16) base1
  m.write64 (addr + 24) len1

def pvwProcMem : Memory :=
  let m := Memory.zero
  let m := pvwPutCStr m 0x6000 "preadv.txt"
  let m := m.write8 0x6100 88
  let m := m.write8 0x6110 89
  let m := m.write8 0x6111 90
  let m := pvwWriteIov m 0x6500 0x6100 1 0x6110 2
  let m := pvwWriteIov m 0x6540 0x6200 2 0x6220 3
  let m := pvwWriteIov m 0x6580 0x6200 0 0x6220 0
  let m := pvwWriteIov m 0x65C0 0x6200 16_777_217 0 0
  m

def pvwSetup : ProcessTable :=
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := pvwProcMem } } }
  { t1 with filesystem := [("preadv.txt", [97, 98, 99, 100, 101])] }

private def pvwMemOf (t : ProcessTable) : Memory :=
  match t.find? 1 with
  | some p => p.machine.cpu.mem
  | none => Memory.zero

private def pvwOffset? (t : ProcessTable) : Option Nat :=
  (t.openFiles.lookup 1).map (fun d => d.offset)

def pvwCheck : Bool :=
  let t := pvwSetup
  let (tOpen, fd) := t.applySyscall 1 (.openat atFdcwd 0x6000 oRdwr 0)
  -- Scatter 4 bytes from offset 1 into a 2+3 iovec pair.
  let (tPre1, rPre1) := tOpen.applySyscall 1 (.preadv fd 0x6540 2 1)
  let mPre1 := pvwMemOf tPre1
  let pre1Ok :=
    rPre1 == 4 && mPre1.read8 0x6200 == 98 && mPre1.read8 0x6201 == 99 &&
    mPre1.read8 0x6220 == 100 && mPre1.read8 0x6221 == 101 &&
    mPre1.read8 0x6222 == 0 && pvwOffset? tPre1 == some 0
  -- Gather "XYZ" from a 1+2 iovec pair at offset 2.
  let (tPw1, rPw1) := tPre1.applySyscall 1 (.pwritev fd 0x6500 2 2)
  let pw1Ok :=
    rPw1 == 3 && tPw1.fsFind? "preadv.txt" == some [97, 98, 88, 89, 90] &&
    pvwOffset? tPw1 == some 0
  -- Read back all 5 bytes through the 2+3 scatter iovec at offset 0.
  let (tPre2, rPre2) := tPw1.applySyscall 1 (.preadv fd 0x6540 2 0)
  let mPre2 := pvwMemOf tPre2
  let pre2Ok :=
    rPre2 == 5 && mPre2.read8 0x6200 == 97 && mPre2.read8 0x6201 == 98 &&
    mPre2.read8 0x6220 == 88 && mPre2.read8 0x6221 == 89 &&
    mPre2.read8 0x6222 == 90 && pvwOffset? tPre2 == some 0
  -- pwritev beyond EOF zero-fills holes and still leaves offset at 0.
  let (tExt, rExt) := tPre2.applySyscall 1 (.pwritev fd 0x6500 2 7)
  let extOk :=
    rExt == 3 &&
    tExt.fsFind? "preadv.txt" == some [97, 98, 88, 89, 90, 0, 0, 88, 89, 90] &&
    pvwOffset? tExt == some 0
  let (_, rPast) := tExt.applySyscall 1 (.preadv fd 0x6540 2 20)
  let (_, rEmpty) := tOpen.applySyscall 1 (.pwritev fd 0x6580 2 100)
  let (_, rBadCnt) := tOpen.applySyscall 1 (.preadv fd 0x6540 1025 0)
  let (_, rHugeR) := tOpen.applySyscall 1 (.preadv fd 0x65C0 1 0)
  let (_, rHugeW) := tOpen.applySyscall 1 (.pwritev fd 0x65C0 1 0)
  let (_, rBadFdR) := tOpen.applySyscall 1 (.preadv 99 0x6540 2 0)
  let (_, rBadFdW) := tOpen.applySyscall 1 (.pwritev 99 0x6500 2 0)
  let (_, rBadOffR) := tOpen.applySyscall 1
    (.preadv fd 0x6540 2 0xFFFFFFFFFFFFFFFF)
  let (_, rBadOffW) := tOpen.applySyscall 1
    (.pwritev fd 0x6500 2 0xFFFFFFFFFFFFFFFF)
  -- Access-mode checks and non-file ESPIPE.
  let (tRo, fdRo) := tOpen.applySyscall 1 (.openat atFdcwd 0x6000 oRdonly 0)
  let (_, rWrRo) := tRo.applySyscall 1 (.pwritev fdRo 0x6500 2 0)
  let (tRoRd, rRdRo) := tRo.applySyscall 1 (.preadv fdRo 0x6540 2 1)
  let mRoRo := pvwMemOf tRoRd
  let roOk :=
    rWrRo == errnoValue ebadf && rRdRo == 4 &&
    mRoRo.read8 0x6200 == 98 && mRoRo.read8 0x6220 == 100 &&
    mRoRo.read8 0x6221 == 101
  let (tWo, fdWo) := tOpen.applySyscall 1 (.openat atFdcwd 0x6000 oWronly 0)
  let (_, rRdWo) := tWo.applySyscall 1 (.preadv fdWo 0x6540 2 0)
  let (tWoPw, rWrWo) := tWo.applySyscall 1 (.pwritev fdWo 0x6500 2 0)
  let woOk :=
    rRdWo == errnoValue ebadf && rWrWo == 3 &&
    tWoPw.fsFind? "preadv.txt" == some [88, 89, 90, 100, 101]
  let (_, rStdin) := tOpen.applySyscall 1 (.preadv 0 0x6540 2 0)
  let (_, rStdout) := tOpen.applySyscall 1 (.pwritev 1 0x6500 2 0)
  fd == 3 && pre1Ok && pw1Ok && pre2Ok && extOk &&
  rPast == 0 && rEmpty == 0 &&
  rBadCnt == errnoValue einval && rHugeR == errnoValue einval &&
  rHugeW == errnoValue einval && rBadFdR == errnoValue ebadf &&
  rBadFdW == errnoValue ebadf && rBadOffR == errnoValue einval &&
  rBadOffW == errnoValue einval &&
  rStdin == errnoValue espipe && rStdout == errnoValue espipe &&
  roOk && woOk

theorem preadv_pwritev_semantics : pvwCheck = true := by
  native_decide
