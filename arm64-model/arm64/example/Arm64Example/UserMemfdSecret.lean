-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! memfd_secret(447): anonymous secret file descriptor creation, flags
    validation, read/write/lseek/ftruncate/pread behavior, non-CLOEXEC flag
    and rejection of memfd sealing fcntl commands. -/

def secretDecodeState (nr flags : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) flags }

def secretConstCheck : Bool :=
  sysMemfdSecret == 447 &&
  decodeSyscall (secretDecodeState 447 0) == .memfdSecret 0 &&
  decodeSyscall (secretDecodeState 447 1) == .memfdSecret 1

theorem memfd_secret_constants_and_decode : secretConstCheck = true := by
  native_decide

def secretInitMem : Memory :=
  fdWriteBytesAt Memory.zero 0x6000 "hello".toUTF8.toList

def secretSetup : ProcessTable :=
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := secretInitMem } } }
  t1

private def secretMemOf (t : ProcessTable) : Memory :=
  match t.find? 1 with
  | some p => p.machine.cpu.mem
  | none => Memory.zero

private def secretBytes (t : ProcessTable) (addr : UInt64) (n : Nat) : List UInt8 :=
  (List.range n).map (fun i => (secretMemOf t).read8 (addr + UInt64.ofNat i))

def secretCheck : Bool :=
  let t := secretSetup
  let (t1, fd) := t.applySyscall 1 (.memfdSecret 0)
  let (t2, rGetFd) := t1.applySyscall 1 (.fcntl fd fGetFd 0)
  let (t3, rGetFl) := t2.applySyscall 1 (.fcntl fd fGetFl 0)
  let (t4, rWrite) := t3.applySyscall 1 (.write fd 0x6000 5)
  let (t5, rSeek0) := t4.applySyscall 1 (.lseek fd 0 seekSet)
  let (t6, rRead) := t5.applySyscall 1 (.read fd 0x6100 5)
  let (t7, rTrunc) := t6.applySyscall 1 (.ftruncate fd 3)
  let (t8, rEnd) := t7.applySyscall 1 (.lseek fd 0 seekEnd)
  let (t9, rPread) := t8.applySyscall 1 (.pread64 fd 0x6120 2 0)
  let (_, rGetSeals) := t9.applySyscall 1 (.fcntl fd fGetSeals 0)
  let (_, rAddSeals) := t9.applySyscall 1 (.fcntl fd fAddSeals 0)
  let (_, rBadFlags) := t.applySyscall 1 (.memfdSecret 1)
  let (_, rBadPid) := t.applySyscall 99 (.memfdSecret 0)
  fd == 3 && rGetFd == 0 && rGetFl == oRdwr &&
  rWrite == 5 && rSeek0 == 0 && rRead == 5 &&
  secretBytes t6 0x6100 5 == "hello".toUTF8.toList &&
  rTrunc == 0 && rEnd == 3 &&
  rPread == 2 && secretBytes t9 0x6120 2 == "he".toUTF8.toList &&
  rGetSeals == errnoValue einval && rAddSeals == errnoValue einval &&
  rBadFlags == errnoValue einval && rBadPid == errnoValue esrch

theorem memfd_secret_semantics : secretCheck = true := by
  native_decide
