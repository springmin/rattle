-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! msync(227): page-alignment/flag validation and writeback of shared
    file mappings only. -/

def msDecodeState (nr a0 a1 a2 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2 }

def msConstCheck : Bool :=
  sysMsync == 227 && msAsync == 1 && msInvalidate == 2 && msSync == 4 &&
  msyncSupportedFlagsMask == 7 &&
  decodeSyscall (msDecodeState 227 0x20000000 0x1000 msSync) ==
    .msync 0x20000000 0x1000 msSync

theorem msync_constants_and_decode : msConstCheck = true := by
  native_decide

def msMem : Memory :=
  let m := fdWriteBytesAt Memory.zero 0x6000 "data.txt".toUTF8.toList
  m.write8 0x6008 0

def msSetup : ProcessTable :=
  let t0 : ProcessTable :=
    { filesystem := [("data.txt", [97, 98, 99, 100, 101, 102])] }
  let (t, _) := t0.spawn { machine := { cpu := { mem := msMem } } }
  t

private def msWriteMem (t : ProcessTable) (addr : UInt64) (bytes : List UInt8) :
    ProcessTable :=
  match t.find? 1 with
  | none => t
  | some p =>
      let mem := fdWriteBytesAt p.machine.cpu.mem addr bytes
      { t with entries := t.entries.map (fun (e : UInt64 × Process) =>
          if e.1 == 1 then
            (e.1, { e.2 with machine := { e.2.machine with
              cpu := { e.2.machine.cpu with mem := mem } } })
          else e) }

def msSyncCheck : Bool :=
  let t := msSetup
  let (t1, fd) := t.applySyscall 1 (.openat atFdcwd 0x6000 oRdwr 0)
  let (t2, base) := t1.applySyscall 1
    (.mmap 0 6 (protRead ||| protWrite) mapShared fd 0)
  let tWritten := msWriteMem t2 base [88, 89, 90]
  let beforeSync := tWritten.filesystem ==
    [("data.txt", [97, 98, 99, 100, 101, 102])]
  let (tSync, rSync) := tWritten.applySyscall 1 (.msync base 0x1000 msSync)
  let afterSync := tSync.filesystem ==
    [("data.txt", [88, 89, 90, 100, 101, 102])]
  let (_, rUnaligned) := tSync.applySyscall 1
    (.msync (base + 1) 0x1000 msSync)
  let (_, rBadFlag) := tSync.applySyscall 1 (.msync base 0x1000 8)
  let (_, rBoth) := tSync.applySyscall 1
    (.msync base 0x1000 (msAsync ||| msSync))
  let (_, rZeroFlags) := tSync.applySyscall 1 (.msync base 0x1000 0)
  let (_, rAsync) := tSync.applySyscall 1 (.msync base 0x1000 msAsync)
  let (_, rInvalidate) := tSync.applySyscall 1
    (.msync base 0x1000 msInvalidate)
  let (_, rAsyncInv) := tSync.applySyscall 1
    (.msync base 0x1000 (msAsync ||| msInvalidate))
  let (_, rSyncInv) := tSync.applySyscall 1
    (.msync base 0x1000 (msSync ||| msInvalidate))
  let (_, rLenZero) := tSync.applySyscall 1 (.msync base 0 msSync)
  let (tP1, baseP) := t1.applySyscall 1
    (.mmap 0 6 (protRead ||| protWrite) mapPrivate fd 0)
  let tPWritten := msWriteMem tP1 baseP [65]
  let (tP, rPrivate) := tPWritten.applySyscall 1 (.msync baseP 0x1000 msSync)
  let privateUnchanged := tP.filesystem ==
    [("data.txt", [97, 98, 99, 100, 101, 102])]
  fd == 3 && base == 0x20000000 && beforeSync && rSync == 0 && afterSync &&
  rUnaligned == errnoValue einval && rBadFlag == errnoValue einval &&
  rBoth == errnoValue einval && rZeroFlags == 0 && rAsync == 0 &&
  rInvalidate == 0 && rAsyncInv == 0 && rSyncInv == 0 &&
  rLenZero == 0 && baseP == 0x20000000 && rPrivate == 0 &&
  privateUnchanged &&
  (tSync.find? 1).map (fun p => p.fileMappings.length) == some 1

theorem msync_writeback_and_validation : msSyncCheck = true := by
  native_decide
