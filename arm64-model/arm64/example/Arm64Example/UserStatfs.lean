-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! statfs(43)/fstatfs(44): 120-byte Linux AArch64 `struct statfs` layout,
    deterministic filesystem values, path/fd validation and canary safety. -/

def sfsDecodeState (nr a0 a1 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1 }

def sfsConstCheck : Bool :=
  sysStatfs == 43 && sysFstatfs == 44 && statfsStructSize == 120 &&
  statfsTypeOffset == 0 && statfsBsizeOffset == 8 &&
  statfsBlocksOffset == 16 && statfsBfreeOffset == 24 &&
  statfsBavailOffset == 32 && statfsFilesOffset == 40 &&
  statfsFfreeOffset == 48 && statfsFsidOffset == 56 &&
  statfsNamelenOffset == 64 && statfsFrsizeOffset == 72 &&
  statfsFlagsOffset == 80 &&
  statfsTypeVal == 0x01021994 && statfsBsize == 4096 &&
  statfsBlocks == 4096 && statfsBfree == 2048 &&
  statfsBavail == 2048 && statfsFiles == 1024 && statfsFfree == 512 &&
  statfsNamelen == 255 && statfsFrsize == 4096 && statfsFlags == 0 &&
  decodeSyscall (sfsDecodeState 43 0x6000 0x7000) == .statfs 0x6000 0x7000 &&
  decodeSyscall (sfsDecodeState 44 1 0x7000) == .fstatfs 1 0x7000

theorem statfs_constants_and_decode : sfsConstCheck = true := by
  native_decide

def sfsPutCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

private def sfsBuf : UInt64 := 0x7000

private def sfsMem : Memory :=
  let m := Memory.zero
  let m := sfsPutCStr m 0x6000 "/"
  let m := sfsPutCStr m 0x6010 "file.txt"
  let m := sfsPutCStr m 0x6030 "dir"
  let m := sfsPutCStr m 0x6040 "link"
  let m := sfsPutCStr m 0x6050 "missing"
  let m := sfsPutCStr m 0x6070 ""
  let m := (List.range 137).foldl
    (fun m i => m.write8 (sfsBuf + UInt64.ofNat i - 1) 0xAA) m
  m

def sfsSetup : ProcessTable :=
  let base : ProcessTable :=
    { filesystem := [("file.txt", [1, 2, 3])],
      directories := ["dir"],
      symlinks := [("link", "file.txt")] }
  let (t, _) := base.spawn
    { machine := { cpu := { mem := sfsMem } } }
  t

private def sfsStatsOk (m : Memory) : Bool :=
  m.read64 (sfsBuf + UInt64.ofNat statfsTypeOffset) == statfsTypeVal &&
  m.read64 (sfsBuf + UInt64.ofNat statfsBsizeOffset) == statfsBsize &&
  m.read64 (sfsBuf + UInt64.ofNat statfsBlocksOffset) == statfsBlocks &&
  m.read64 (sfsBuf + UInt64.ofNat statfsBfreeOffset) == statfsBfree &&
  m.read64 (sfsBuf + UInt64.ofNat statfsBavailOffset) == statfsBavail &&
  m.read64 (sfsBuf + UInt64.ofNat statfsFilesOffset) == statfsFiles &&
  m.read64 (sfsBuf + UInt64.ofNat statfsFfreeOffset) == statfsFfree &&
  m.read64 (sfsBuf + UInt64.ofNat statfsFsidOffset) == 0 &&
  m.read64 (sfsBuf + UInt64.ofNat statfsNamelenOffset) == statfsNamelen &&
  m.read64 (sfsBuf + UInt64.ofNat statfsFrsizeOffset) == statfsFrsize &&
  m.read64 (sfsBuf + UInt64.ofNat statfsFlagsOffset) == statfsFlags &&
  fdReadBytesAt m (sfsBuf + 88) 32 == List.replicate 32 0 &&
  m.read8 (sfsBuf - 1) == 0xAA &&
  m.read8 (sfsBuf + 120) == 0xAA &&
  m.read8 (sfsBuf + 135) == 0xAA

def sfsRootCheck : Bool :=
  let t := sfsSetup
  let (_, rNullPath) := t.applySyscall 1 (.statfs 0 sfsBuf)
  let (_, rNullBuf) := t.applySyscall 1 (.statfs 0x6000 0)
  let (_, rMissing) := t.applySyscall 1 (.statfs 0x6050 sfsBuf)
  let (_, rEmpty) := t.applySyscall 1 (.statfs 0x6070 sfsBuf)
  let (tRoot, rRoot) := t.applySyscall 1 (.statfs 0x6000 sfsBuf)
  let (tFile, rFile) := t.applySyscall 1 (.statfs 0x6010 sfsBuf)
  let (tDir, rDir) := t.applySyscall 1 (.statfs 0x6030 sfsBuf)
  let (tLink, rLink) := t.applySyscall 1 (.statfs 0x6040 sfsBuf)
  let (_, rFBad) := t.applySyscall 1 (.fstatfs 999 sfsBuf)
  let (_, rFNull) := t.applySyscall 1 (.fstatfs 0 0)
  let (tFBadNull, rFBadNull) := t.applySyscall 1 (.fstatfs 999 0)
  let (tF, rF) := t.applySyscall 1 (.fstatfs 0 sfsBuf)
  match tRoot.find? 1, tFile.find? 1, tDir.find? 1, tLink.find? 1,
        tF.find? 1, tFBadNull.find? 1 with
  | some pRoot, some pFile, some pDir, some pLink, some pF, some _ =>
      rNullPath == errnoValue efault && rNullBuf == errnoValue efault &&
      rMissing == errnoValue enoent && rEmpty == errnoValue enoent &&
      rRoot == 0 && sfsStatsOk pRoot.machine.cpu.mem &&
      rFile == 0 && sfsStatsOk pFile.machine.cpu.mem &&
      rDir == 0 && sfsStatsOk pDir.machine.cpu.mem &&
      rLink == 0 && sfsStatsOk pLink.machine.cpu.mem &&
      rFBad == errnoValue ebadf && rFNull == errnoValue efault &&
      rFBadNull == errnoValue ebadf &&
      rF == 0 && sfsStatsOk pF.machine.cpu.mem
  | _, _, _, _, _, _ => false

theorem statfs_fstatfs_semantics : sfsRootCheck = true := by
  native_decide
