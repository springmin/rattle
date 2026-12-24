-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! memfd_create(279): anonymous in-memory file descriptors, name/flags
    validation, read/write/lseek/ftruncate/fstat integration. -/

def mfdDecodeState (nr a0 a1 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1 }

def mfdConstCheck : Bool :=
  sysMemfdCreate == 279 && mfdCloexec == 1 && mfdAllowSealing == 2 &&
  memfdSupportedFlagsMask == 3 && memfdNameMaxLen == 249 &&
  decodeSyscall (mfdDecodeState 279 0x6000 0) == .memfdCreate 0x6000 0 &&
  decodeSyscall (mfdDecodeState 279 0x6010 1) == .memfdCreate 0x6010 1

theorem memfd_constants_and_decode : mfdConstCheck = true := by
  native_decide

def mfdPutCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

private def mfdName249 : String := String.mk (List.replicate 249 'a')
private def mfdName250 : String := String.mk (List.replicate 250 'a')

private def mfdMem : Memory :=
  let m := Memory.zero
  let m := mfdPutCStr m 0x6000 "memfd-test"
  let m := mfdPutCStr m 0x6020 "cloexec"
  let m := mfdPutCStr m 0x6040 "sealing"
  let m := mfdPutCStr m 0x6060 ""
  let m := mfdPutCStr m 0x6100 mfdName249
  let m := mfdPutCStr m 0x6300 mfdName250
  let m := fdWriteBytesAt m 0x6500 [104, 101, 108, 108, 111]
  m

def mfdSetup : ProcessTable :=
  let (t, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := mfdMem } } }
  t

private def mfdPath1 : String := "memfd:1:memfd-test"

def mfdCheck : Bool :=
  let t := mfdSetup
  let (_, rBadFlags) := t.applySyscall 1 (.memfdCreate 0x6000 0x1000000)
  let (_, rBadName) := t.applySyscall 1 (.memfdCreate 0x6300 0)
  let (_, rNull) := t.applySyscall 1 (.memfdCreate 0 0)
  let (tCreate, rCreate) := t.applySyscall 1 (.memfdCreate 0x6000 0)
  let (tWt, rWrite) := tCreate.applySyscall 1 (.write 3 0x6500 5)
  let (tSet, rSet) := tWt.applySyscall 1 (.lseek 3 0 seekSet)
  let (tRd, rRead) := tSet.applySyscall 1 (.read 3 0x6600 5)
  let (tEnd, rEnd) := tRd.applySyscall 1 (.lseek 3 0 seekEnd)
  let (tTrunc, rTrunc) := tEnd.applySyscall 1 (.ftruncate 3 3)
  let (tEnd2, rEnd2) := tTrunc.applySyscall 1 (.lseek 3 0 seekEnd)
  let (tStat, rStat) := tEnd2.applySyscall 1 (.fstat 3 0x6700)
  let (tClo, rClo) := t.applySyscall 1 (.memfdCreate 0x6020 mfdCloexec)
  let (_, rCloFlags) := tClo.applySyscall 1 (.fcntl 3 1 0)
  let (tSeal, rSeal) := t.applySyscall 1 (.memfdCreate 0x6040 mfdAllowSealing)
  let (tEmpty, rEmpty) := t.applySyscall 1 (.memfdCreate 0x6060 0)
  let (tLong, rLong) := t.applySyscall 1 (.memfdCreate 0x6100 0)
  match tCreate.find? 1, tClo.find? 1, tSeal.find? 1, tEmpty.find? 1,
        tLong.find? 1, tStat.find? 1 with
  | some pCreate, some pClo, some pSeal, some pEmpty, some pLong, some pStat =>
      rBadFlags == errnoValue einval &&
      rBadName == errnoValue einval && rNull == errnoValue efault &&
      rCreate == 3 && tCreate.nextFileId == 2 &&
      pCreate.fds.has 3 && pCreate.fds.has 0 && pCreate.fds.has 1 &&
      pCreate.fds.has 2 &&
      (tCreate.openFiles.lookup 1).isSome &&
      tCreate.filesystem.any (fun e => e.1 == mfdPath1 && e.2.isEmpty) &&
      rWrite == 5 &&
      tWt.filesystem.any (fun e =>
        e.1 == mfdPath1 && e.2 == [104, 101, 108, 108, 111]) &&
      rSet == 0 && rRead == 5 &&
      fdReadBytesAt pStat.machine.cpu.mem 0x6600 5 == [104, 101, 108, 108, 111] &&
      rEnd == 5 && rTrunc == 0 && rEnd2 == 3 &&
      rStat == 0 &&
      pStat.machine.cpu.mem.read64 (0x6700 + UInt64.ofNat statSizeOffset) == 3 &&
      rClo == 3 &&
      ((pClo.fds.lookup 3).map (fun e => e.cloexec) == some true) &&
      rCloFlags == 1 &&
      rSeal == 3 &&
      rEmpty == 3 &&
      rLong == 3 &&
      (tSeal.openFiles.lookup 1).isSome &&
      (tLong.filesystem.any (fun e => e.1 == "memfd:1:" ++ mfdName249 && e.2.isEmpty))
  | _, _, _, _, _, _ => false

theorem memfd_create_semantics : mfdCheck = true := by
  native_decide
