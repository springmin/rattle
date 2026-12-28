-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! getrlimit(163)/setrlimit(164): default and updated rlimit64 read/write,
    resource validation, null-pointer EFAULT and cur > max EINVAL. -/

def rlDecodeState (nr resource rlim : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) resource
      |>.set (x 1) rlim }

def rlConstCheck : Bool :=
  sysGetrlimit == 163 && sysSetrlimit == 164 && rlimitNlimits == 16 &&
  rlimitNofile == 7 && rlimitStack == 3 &&
  decodeSyscall (rlDecodeState 163 rlimitNofile 0x6100) ==
    .getrlimit rlimitNofile 0x6100 &&
  decodeSyscall (rlDecodeState 164 rlimitNofile 0x6000) ==
    .setrlimit rlimitNofile 0x6000

theorem getrlimit_setrlimit_constants_and_decode : rlConstCheck = true := by
  native_decide

def rlSetup : ProcessTable :=
  let m := (Memory.zero.write64 0x6000 2048).write64 0x6008 4096
  let m := (m.write64 0x6020 5000).write64 0x6028 4096
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := m } } }
  t1

private def rlMemOf (t : ProcessTable) : Memory :=
  match t.find? 1 with
  | some p => p.machine.cpu.mem
  | none => Memory.zero

def rlCheck : Bool :=
  let t := rlSetup
  let (t1, rGetNofile) := t.applySyscall 1
    (.getrlimit rlimitNofile 0x6100)
  let m1 := rlMemOf t1
  let (t2, rGetStack) := t1.applySyscall 1
    (.getrlimit rlimitStack 0x6120)
  let m2 := rlMemOf t2
  let (t3, rSetNofile) := t2.applySyscall 1
    (.setrlimit rlimitNofile 0x6000)
  let (t4, rGetUpdated) := t3.applySyscall 1
    (.getrlimit rlimitNofile 0x6140)
  let m4 := rlMemOf t4
  let (t5, rGetUpdatedStack) := t4.applySyscall 1
    (.getrlimit rlimitStack 0x6160)
  let m5 := rlMemOf t5
  let (_, rBadResourceGet) := t.applySyscall 1 (.getrlimit 16 0x6100)
  let (_, rBadResourceSet) := t.applySyscall 1 (.setrlimit 16 0x6000)
  let (_, rNullGet) := t.applySyscall 1 (.getrlimit rlimitNofile 0)
  let (_, rNullSet) := t.applySyscall 1 (.setrlimit rlimitNofile 0)
  let (_, rCurGtMax) := t.applySyscall 1
    (.setrlimit rlimitNofile 0x6020)
  let (_, rBadPid) := t.applySyscall 99 (.getrlimit rlimitNofile 0x6100)
  rGetNofile == 0 && m1.read64 0x6100 == 1024 && m1.read64 0x6108 == 4096 &&
  rGetStack == 0 && m2.read64 0x6120 == 0x800000 &&
  m2.read64 0x6128 == rlimInfinity &&
  rSetNofile == 0 && rGetUpdated == 0 &&
  m4.read64 0x6140 == 2048 && m4.read64 0x6148 == 4096 &&
  rGetUpdatedStack == 0 && m5.read64 0x6160 == 0x800000 &&
  m5.read64 0x6168 == rlimInfinity &&
  rBadResourceGet == errnoValue einval &&
  rBadResourceSet == errnoValue einval &&
  rNullGet == errnoValue efault && rNullSet == errnoValue efault &&
  rCurGtMax == errnoValue einval && rBadPid == errnoValue esrch

theorem getrlimit_setrlimit_semantics : rlCheck = true := by
  native_decide
