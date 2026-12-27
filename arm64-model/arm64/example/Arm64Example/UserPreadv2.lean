-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! preadv2(286)/pwritev2(287): RWF_* flag semantics (APPEND/DSYNC/SYNC/
    HIPRI/NOWAIT), explicit vs -1 current-offset handling, positioned I/O
    offset invariance, multi-segment gather/scatter, validation and ESPIPE. -/

def rw2DecodeState (nr a0 a1 a2 a3 a4 a5 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3
      |>.set (x 4) a4
      |>.set (x 5) a5 }

def rw2ConstCheck : Bool :=
  sysPreadv2 == 286 && sysPwritev2 == 287 &&
  rwfHipri == 1 && rwfDsync == 2 && rwfSync == 4 &&
  rwfNowait == 8 && rwfAppend == 16 && rwfSupportedMask == 31 &&
  decodeSyscall (rw2DecodeState 286 3 0x6200 1 2 0 0) ==
    .preadv2 3 0x6200 1 2 0 &&
  decodeSyscall (rw2DecodeState 287 3 0x6200 1 0xFFFFFFFFFFFFFFFF 0 16) ==
    .pwritev2 3 0x6200 1 0xFFFFFFFFFFFFFFFF 16 &&
  decodeSyscall (rw2DecodeState 287 3 0x6200 1 4 16 0) ==
    .pwritev2 3 0x6200 1 4 16

theorem preadv2_constants_and_decode : rw2ConstCheck = true := by
  native_decide

def rw2PutIov (m : Memory) (addr base len : UInt64) : Memory :=
  (m.write64 addr base).write64 (addr + 8) len

def rw2Mem : Memory :=
  let m := Memory.zero
  let m := (fdWriteBytesAt m 0x6000 "f.txt".toUTF8.toList).write8 0x6005 0
  let m := fdWriteBytesAt m 0x6400 "XY".toUTF8.toList
  let m := fdWriteBytesAt m 0x6410 "pp".toUTF8.toList
  let m := fdWriteBytesAt m 0x6420 "QQ".toUTF8.toList
  let m := fdWriteBytesAt m 0x6430 "qq".toUTF8.toList
  let m := fdWriteBytesAt m 0x6440 "zz".toUTF8.toList
  let m := fdWriteBytesAt m 0x6450 "ss".toUTF8.toList
  let m := rw2PutIov m 0x6200 0x6500 10
  let m := rw2PutIov m 0x6220 0x6510 3
  let m := rw2PutIov m 0x6230 0x6520 3
  let m := rw2PutIov m 0x6240 0x6400 2
  let m := rw2PutIov m 0x6250 0x6410 2
  let m := rw2PutIov m 0x6260 0x6420 2
  let m := rw2PutIov m 0x6270 0x6430 2
  let m := rw2PutIov m 0x6280 0x6440 2
  let m := rw2PutIov m 0x6290 0x6450 2
  m

def rw2Table : ProcessTable :=
  let base : ProcessTable :=
    { filesystem := [("f.txt", "abcdefghij".toUTF8.toList)] }
  let (t, _) := base.spawn
    { machine := { cpu := { mem := rw2Mem } } }
  t

private def rw2MemOf (t : ProcessTable) : Memory :=
  match t.find? 1 with
  | some p => p.machine.cpu.mem
  | none => Memory.zero

private def rw2BytesOf (t : ProcessTable) (addr : UInt64) (n : Nat) : List UInt8 :=
  (List.range n).map (fun i => (rw2MemOf t).read8 (addr + UInt64.ofNat i))

private def rw2File (t : ProcessTable) (path : String) : String :=
  match t.filesystem.find? (fun e => e.1 == path) with
  | some e => String.fromUTF8! (ByteArray.mk e.2.toArray)
  | none => ""

def rw2Check : Bool :=
  let t := rw2Table
  let (t, rOpen) := t.applySyscall 1 (.openat atFdcwd 0x6000 oRdwr 0)
  let (t, rPipe) := t.applySyscall 1 (.pipe2 0x6100 0)
  -- fds: file=3, pipe read=4, pipe write=5.
  let (t, rReadPos) := t.applySyscall 1 (.preadv2 3 0x6200 1 2 0)
  let readPos := rw2BytesOf t 0x6500 8
  let (t, rCur0) := t.applySyscall 1 (.lseek 3 0 seekCur)
  let (t, rReadCur) :=
    t.applySyscall 1 (.preadv2 3 0x6200 1 0xFFFFFFFFFFFFFFFF 0)
  let readCur := rw2BytesOf t 0x6500 10
  let (t, rCur1) := t.applySyscall 1 (.lseek 3 0 seekCur)
  let (_, rNeg) := t.applySyscall 1 (.preadv2 3 0x6200 1 0xFFFFFFFFFFFFFFFE 0)
  let (t, rSeek0) := t.applySyscall 1 (.lseek 3 0 seekSet)
  let (t, rMulti) := t.applySyscall 1 (.preadv2 3 0x6220 2 1 0)
  let multiA := rw2BytesOf t 0x6510 3
  let multiB := rw2BytesOf t 0x6520 3
  let (t, rAllFlags) := t.applySyscall 1
    (.preadv2 3 0x6200 1 0
      (rwfHipri ||| rwfDsync ||| rwfSync ||| rwfNowait))
  let allFlagsData := rw2BytesOf t 0x6500 10
  let (_, rReadBadFlag) := t.applySyscall 1 (.preadv2 3 0x6200 1 0 0x80)
  let (_, rReadMany) := t.applySyscall 1 (.preadv2 3 0x6200 2000 0 0)
  let (_, rReadPipe) := t.applySyscall 1 (.preadv2 4 0x6200 1 0 0)
  let (_, rReadBadFd) := t.applySyscall 1 (.preadv2 999 0x6200 1 0 0)
  -- pwritev2 positioned write at offset 3 keeps file offset 0.
  let (t, rWritePos) := t.applySyscall 1 (.pwritev2 3 0x6240 1 3 0)
  let file1 := rw2File t "f.txt"
  let (t, rWCur0) := t.applySyscall 1 (.lseek 3 0 seekCur)
  -- offset -1 uses and advances the file offset (0 -> 2).
  let (t, rWriteCur) :=
    t.applySyscall 1 (.pwritev2 3 0x6260 1 0xFFFFFFFFFFFFFFFF 0)
  let file2 := rw2File t "f.txt"
  let (t, rWCur1) := t.applySyscall 1 (.lseek 3 0 seekCur)
  -- RWF_APPEND appends with explicit offset (offset unchanged) and with -1
  -- (file offset advances to the new end).
  let (t, rAppendPos) :=
    t.applySyscall 1 (.pwritev2 3 0x6250 1 0 rwfAppend)
  let file3 := rw2File t "f.txt"
  let (t, rWCur2) := t.applySyscall 1 (.lseek 3 0 seekCur)
  let (t, rAppendCur) :=
    t.applySyscall 1 (.pwritev2 3 0x6270 1 0xFFFFFFFFFFFFFFFF rwfAppend)
  let file4 := rw2File t "f.txt"
  let (t, rWCur3) := t.applySyscall 1 (.lseek 3 0 seekCur)
  let (t, rWriteSync) := t.applySyscall 1
    (.pwritev2 3 0x6290 1 0 (rwfDsync ||| rwfSync ||| rwfHipri ||| rwfNowait))
  let file5 := rw2File t "f.txt"
  let (t, rWCur4) := t.applySyscall 1 (.lseek 3 0 seekCur)
  let (_, rWriteBadFlag) := t.applySyscall 1 (.pwritev2 3 0x6240 1 0 0x80)
  let (_, rWriteNeg) :=
    t.applySyscall 1 (.pwritev2 3 0x6240 1 0xFFFFFFFFFFFFFFFE 0)
  let (_, rWritePipe) := t.applySyscall 1 (.pwritev2 5 0x6240 1 0 0)
  rOpen == 3 && rPipe == 0 &&
  rReadPos == 8 && readPos == "cdefghij".toUTF8.toList && rCur0 == 0 &&
  rReadCur == 10 && readCur == "abcdefghij".toUTF8.toList && rCur1 == 10 &&
  rNeg == errnoValue einval && rSeek0 == 0 &&
  rMulti == 6 && multiA == "bcd".toUTF8.toList &&
  multiB == "efg".toUTF8.toList &&
  rAllFlags == 10 && allFlagsData == "abcdefghij".toUTF8.toList &&
  rReadBadFlag == errnoValue eopnotsupp &&
  rReadMany == errnoValue einval && rReadPipe == errnoValue espipe &&
  rReadBadFd == errnoValue ebadf &&
  rWritePos == 2 && file1 == "abcXYfghij" && rWCur0 == 0 &&
  rWriteCur == 2 && file2 == "QQcXYfghij" && rWCur1 == 2 &&
  rAppendPos == 2 && file3 == "QQcXYfghijpp" && rWCur2 == 2 &&
  rAppendCur == 2 && file4 == "QQcXYfghijppqq" && rWCur3 == 14 &&
  rWriteSync == 2 && file5 == "sscXYfghijppqq" && rWCur4 == 14 &&
  rWriteBadFlag == errnoValue eopnotsupp &&
  rWriteNeg == errnoValue einval && rWritePipe == errnoValue espipe

theorem preadv2_pwritev2_semantics : rw2Check = true := by
  native_decide
