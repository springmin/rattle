-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! copy_file_range(285): implicit/explicit input and output offset updating,
    truncating to source EOF, extending destination content, zero-length
    behavior, access-mode validation and EINVAL/EBADF error paths. -/

def cfrDecodeState (nr a0 a1 a2 a3 a4 a5 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3
      |>.set (x 4) a4
      |>.set (x 5) a5 }

def cfrConstCheck : Bool :=
  sysCopyFileRange == 285 &&
  decodeSyscall (cfrDecodeState 285 3 0x6200 4 0x6220 2 0) ==
    .copyFileRange 3 0x6200 4 0x6220 2 0

theorem copy_file_range_constants_and_decode : cfrConstCheck = true := by
  native_decide

def cfrPutCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

def cfrMem : Memory :=
  let m := cfrPutCStr Memory.zero 0x6000 "in.txt"
  let m := cfrPutCStr m 0x6010 "out.txt"
  let m := m.write64 0x6200 1
  let m := m.write64 0x6220 0
  let m := m.write64 0x6230 0xFFFFFFFFFFFFFFFF
  m

def cfrSetup : ProcessTable :=
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := cfrMem } } }
  { t1 with filesystem := [("in.txt", [97, 98, 99, 100, 101]), ("out.txt", [])] }

def cfrExtMem : Memory :=
  (cfrMem.write64 0x6200 0).write64 0x6220 4

def cfrExtSetup : ProcessTable :=
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := cfrExtMem } } }
  { t1 with filesystem :=
      [("in.txt", [97, 98, 99, 100, 101]),
       ("out.txt", [98, 99, 99, 100, 101])] }

private def cfrMemOf (t : ProcessTable) : Memory :=
  match t.find? 1 with
  | some p => p.machine.cpu.mem
  | none => Memory.zero

private def cfrFile (t : ProcessTable) (path : String) : String :=
  match t.filesystem.find? (fun e => e.1 == path) with
  | some e => String.fromUTF8! (ByteArray.mk e.2.toArray)
  | none => ""

private def cfrOffset (t : ProcessTable) (fd : UInt64) : Option Nat :=
  match t.find? 1 with
  | none => none
  | some p =>
      match p.fds.lookup fd with
      | none => none
      | some e =>
          match e.kind with
          | .file id => (t.openFiles.lookup id).map (fun (d : FileDesc) => d.offset)
          | _ => none

def cfrCheck : Bool :=
  let t := cfrSetup
  let (tIn, inFd) := t.applySyscall 1 (.openat atFdcwd 0x6000 oRdonly 0)
  let (tOut, outFd) := tIn.applySyscall 1 (.openat atFdcwd 0x6010 oRdwr 0)
  let (tRo, roFd) := tIn.applySyscall 1 (.openat atFdcwd 0x6010 oRdonly 0)
  let (tWo, woFd) := tIn.applySyscall 1 (.openat atFdcwd 0x6000 oWronly 0)
  -- Implicit offsets: copy "abc", advance both offsets to 3.
  let (t1, r1) := tOut.applySyscall 1 (.copyFileRange inFd 0 outFd 0 3 0)
  let ok1 := r1 == 3 && cfrFile t1 "out.txt" == "abc" &&
    cfrOffset t1 inFd == some 3 && cfrOffset t1 outFd == some 3
  -- Explicit in/out pointers: copy "bc" from in[1..2] to out[0..1],
  -- overwriting "abc" -> "bcc"; descriptors keep offsets, pointers advance.
  let (t2, r2) := t1.applySyscall 1
    (.copyFileRange inFd 0x6200 outFd 0x6220 2 0)
  let m2 := cfrMemOf t2
  let ok2 := r2 == 2 && cfrFile t2 "out.txt" == "bcc" &&
    m2.read64 0x6200 == 3 && m2.read64 0x6220 == 2 &&
    cfrOffset t2 inFd == some 3 && cfrOffset t2 outFd == some 3
  -- Implicit copy consumes remaining "de" to current out offset 3.
  let (t3, r3) := t2.applySyscall 1 (.copyFileRange inFd 0 outFd 0 10 0)
  let ok3 := r3 == 2 && cfrFile t3 "out.txt" == "bccde" &&
    cfrOffset t3 inFd == some 5 && cfrOffset t3 outFd == some 5
  -- Explicit input 0 / output 4 extends output with "ab" -> "bccdab".
  let tExt := cfrExtSetup
  let (tExtIn, extInFd) := tExt.applySyscall 1 (.openat atFdcwd 0x6000 oRdonly 0)
  let (tExtOut, extOutFd) := tExtIn.applySyscall 1 (.openat atFdcwd 0x6010 oRdwr 0)
  let (t5, r5) := tExtOut.applySyscall 1
    (.copyFileRange extInFd 0x6200 extOutFd 0x6220 2 0)
  let m5 := cfrMemOf t5
  let ok4 := r5 == 2 && cfrFile t5 "out.txt" == "bccdab" &&
    m5.read64 0x6200 == 2 && m5.read64 0x6220 == 6 &&
    cfrOffset t5 extInFd == some 0 && cfrOffset t5 extOutFd == some 0
  -- Zero-length copy succeeds and leaves offsets/content unchanged.
  let (t6, r6) := tOut.applySyscall 1 (.copyFileRange inFd 0 outFd 0 0 0)
  let ok6 := r6 == 0 && cfrFile t6 "out.txt" == "" &&
    cfrOffset t6 inFd == some 0 && cfrOffset t6 outFd == some 0
  -- Error paths.
  let (_, rFlags) := tOut.applySyscall 1 (.copyFileRange inFd 0 outFd 0 1 1)
  let (_, rBadIn) := tOut.applySyscall 1 (.copyFileRange 99 0 outFd 0 1 0)
  let (_, rBadOut) := tOut.applySyscall 1 (.copyFileRange inFd 0 99 0 1 0)
  let (_, rNonFileIn) := tOut.applySyscall 1 (.copyFileRange 0 0 outFd 0 1 0)
  let (_, rNonFileOut) := tOut.applySyscall 1 (.copyFileRange inFd 0 0 0 1 0)
  let (_, rRoOut) := tRo.applySyscall 1 (.copyFileRange inFd 0 roFd 0 1 0)
  let (_, rWoIn) := tWo.applySyscall 1 (.copyFileRange woFd 0 outFd 0 1 0)
  let (_, rNegOff) := tOut.applySyscall 1
    (.copyFileRange inFd 0x6230 outFd 0 1 0)
  let (_, rBadPid) := tOut.applySyscall 99 (.copyFileRange inFd 0 outFd 0 1 0)
  inFd != 0 && outFd != 0 && ok1 && ok2 && ok3 && ok4 && ok6 &&
  rFlags == errnoValue einval && rBadIn == errnoValue ebadf &&
  rBadOut == errnoValue ebadf && rNonFileIn == errnoValue einval &&
  rNonFileOut == errnoValue einval && rRoOut == errnoValue ebadf &&
  rWoIn == errnoValue ebadf && rNegOff == errnoValue einval &&
  rBadPid == errnoValue esrch

theorem copy_file_range_semantics : cfrCheck = true := by
  native_decide
