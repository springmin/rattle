-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! Linux cwd/access syscalls: getcwd, chdir and faccessat, including
    cwd-relative path resolution across openat, mkdirat, symlinkat and
    symlink following in the Arm64User model. -/

def cwdDecodeState (nr a0 a1 a2 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2 }

def cwdConstCheck : Bool :=
  sysGetcwd == 17 && sysFaccessat == 48 && sysChdir == 49 &&
  erange == 34 && faccessOk == 0 && faccessRok == 4 &&
  faccessWok == 2 && faccessXok == 1 && faccessModeMask == 7 &&
  decodeSyscall (cwdDecodeState 17 0x7000 64 0) == .getcwd 0x7000 64 &&
  decodeSyscall (cwdDecodeState 49 0x6000 0 0) == .chdir 0x6000 &&
  decodeSyscall (cwdDecodeState 48 atFdcwd 0x6010 4) ==
    .faccessat atFdcwd 0x6010 4 &&
  normalizePath "/dir/sub/../file.txt" == "dir/file.txt" &&
  normalizePath "/" == "." && normalizePath "." == "." && normalizePath "" == "" &&
  resolvePathWithCwd "dir" "../top.txt" == "top.txt" &&
  resolvePathWithCwd "dir/sub" "/abs/x" == "abs/x"

theorem cwd_constants_decode_normalize : cwdConstCheck = true := by
  native_decide

def cwdPutCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

def cwdMem : Memory :=
  let m := Memory.zero
  let m := cwdPutCStr m 0x6000 "."
  let m := cwdPutCStr m 0x6010 ".."
  let m := cwdPutCStr m 0x6020 "dir"
  let m := cwdPutCStr m 0x6030 "dir/sub"
  let m := cwdPutCStr m 0x6040 "file.txt"
  let m := cwdPutCStr m 0x6050 "dir/file.txt"
  let m := cwdPutCStr m 0x6060 "missing"
  let m := cwdPutCStr m 0x6070 "top.txt"
  let m := cwdPutCStr m 0x6080 "link"
  let m := cwdPutCStr m 0x6090 "dirlink"
  let m := cwdPutCStr m 0x60A0 "/dir/sub"
  let m := cwdPutCStr m 0x60B0 "/"
  let m := cwdPutCStr m 0x60C0 "../.."
  let m := cwdPutCStr m 0x60D0 "newdir"
  let m := cwdPutCStr m 0x60E0 "lnk"
  let m := cwdPutCStr m 0x60F0 "sub"
  m

def cwdTable : ProcessTable :=
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := cwdMem } } }
  { t1 with
      directories := ["dir", "dir/sub"]
      filesystem := [("top.txt", [65, 66, 67]), ("dir/file.txt", [120, 121, 122])]
      symlinks := [("dir/link", "file.txt"), ("link", "dir/file.txt"),
                   ("dirlink", "dir")] }

def cwdRootGetcwdCheck : Bool :=
  let t := cwdTable
  let (t1, r1) := t.applySyscall 1 (.getcwd 0x7000 64)
  let (t2, r1s) := t1.applySyscall 1 (.getcwd 0x7040 1)
  let (t3, r1z) := t2.applySyscall 1 (.getcwd 0x7040 0)
  let (t4, r1n) := t3.applySyscall 1 (.getcwd 0 64)
  match t4.find? 1 with
  | none => false
  | some p => r1 == 2 && r1s == errnoValue erange &&
      r1z == errnoValue einval && r1n == errnoValue efault &&
      fdReadBytesAt p.machine.cpu.mem 0x7000 2 == [47, 0]

theorem cwd_getcwd_root : cwdRootGetcwdCheck = true := by
  native_decide

def cwdAccessCheck : Bool :=
  let t := cwdTable
  let (_, rTop) := t.applySyscall 1 (.faccessat atFdcwd 0x6070 faccessRok)
  let (_, rMiss) := t.applySyscall 1 (.faccessat atFdcwd 0x6060 faccessOk)
  let (_, rDir) := t.applySyscall 1 (.faccessat atFdcwd 0x6020 faccessOk)
  let (_, rLink) := t.applySyscall 1 (.faccessat atFdcwd 0x6080 faccessOk)
  let (_, rBadMode) := t.applySyscall 1 (.faccessat atFdcwd 0x6070 8)
  rTop == 0 && rMiss == errnoValue enoent && rDir == 0 &&
  rLink == 0 && rBadMode == errnoValue einval

theorem cwd_faccessat : cwdAccessCheck = true := by
  native_decide

def cwdChdirFlowCheck : Bool :=
  let t := cwdTable
  let (t0, rMiss) := t.applySyscall 1 (.chdir 0x6060)
  let (t0b, rFile) := t0.applySyscall 1 (.chdir 0x6070)
  let (t1, rDir) := t0b.applySyscall 1 (.chdir 0x6020)
  let (t2, rGet1) := t1.applySyscall 1 (.getcwd 0x7100 64)
  let (t2b, rRelOpen) := t2.applySyscall 1 (.openat atFdcwd 0x6040 oRdonly 0)
  let (t3, rRd) := match rRelOpen with
    | fd => t2b.applySyscall 1 (.read fd 0x7200 3)
  let (t3b, rRelAccess) := t3.applySyscall 1
    (.faccessat atFdcwd 0x6040 faccessRok)
  let (t4, rLinkCreate) := t3b.applySyscall 1
    (.symlinkat 0x6040 atFdcwd 0x60E0)
  let (t4b, rLinkAccess) := t4.applySyscall 1
    (.faccessat atFdcwd 0x60E0 faccessOk)
  let (t5, rMkdir) := t4b.applySyscall 1 (.mkdirat atFdcwd 0x60D0 0)
  let (t5b, rMkdirAccess) := t5.applySyscall 1
    (.faccessat atFdcwd 0x60D0 faccessOk)
  let (t6, rUp) := t5b.applySyscall 1 (.chdir 0x6010)
  let (t7, rRootGet) := t6.applySyscall 1 (.getcwd 0x7300 64)
  let (t8, rAbs) := t7.applySyscall 1 (.chdir 0x60A0)
  let (t9, rSubGet) := t8.applySyscall 1 (.getcwd 0x7400 64)
  let (t10, rBack) := t9.applySyscall 1 (.chdir 0x60C0)
  let (t10b, rBackGet) := t10.applySyscall 1 (.getcwd 0x7500 64)
  let (t11, rDirLink) := t10b.applySyscall 1 (.chdir 0x6090)
  let (t12, rDirLinkGet) := t11.applySyscall 1 (.getcwd 0x7600 64)
  match t12.find? 1 with
  | some p12 =>
      let m := p12.machine.cpu.mem
      rMiss == errnoValue enoent && rFile == errnoValue enotdir &&
      rDir == 0 && rGet1 == 5 &&
      fdReadBytesAt m 0x7100 5 == [47, 100, 105, 114, 0] &&
      fdReadBytesAt m 0x7200 3 == [120, 121, 122] && rRd == 3 &&
      rRelAccess == 0 && rLinkCreate == 0 && rLinkAccess == 0 &&
      rMkdir == 0 && rMkdirAccess == 0 &&
      rUp == 0 && rRootGet == 2 &&
      fdReadBytesAt m 0x7300 2 == [47, 0] &&
      rAbs == 0 && rSubGet == 9 &&
      fdReadBytesAt m 0x7400 9 == [47, 100, 105, 114, 47, 115, 117, 98, 0] &&
      rBack == 0 && rBackGet == 2 &&
      fdReadBytesAt m 0x7500 2 == [47, 0] &&
      rDirLink == 0 && rDirLinkGet == 5 &&
      fdReadBytesAt m 0x7600 5 == [47, 100, 105, 114, 0] &&
      m.read8 0x7400 == 47
  | none => false

theorem cwd_chdir_relative_resolution : cwdChdirFlowCheck = true := by
  native_decide
