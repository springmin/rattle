-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! mincore(232): page-aligned address validation, zero-length behavior,
    ceiling page count, resident vector byte writes/overwrite and
    EINVAL/EFAULT/ENOMEM paths. -/

def mincoreDecodeState (nr addr len vec : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) addr
      |>.set (x 1) len
      |>.set (x 2) vec }

def mincoreConstCheck : Bool :=
  sysMincore == 232 && mincorePageSize == 4096 && mincoreMaxLen == 16777216 &&
  decodeSyscall (mincoreDecodeState 232 0x20000000 4096 0x7000) ==
    .mincore 0x20000000 4096 0x7000

theorem mincore_constants_and_decode : mincoreConstCheck = true := by
  native_decide

def mincoreSetup : ProcessTable :=
  let m : Memory := Memory.zero.write8 0x7040 99
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := m } } }
  t1

private def mincoreMemOf (t : ProcessTable) : Memory :=
  match t.find? 1 with
  | some p => p.machine.cpu.mem
  | none => Memory.zero

def mincoreCheck : Bool :=
  let t := mincoreSetup
  let (t1, rOne) := t.applySyscall 1 (.mincore 0x20000000 4096 0x7000)
  let m1 := mincoreMemOf t1
  let (t2, rTwo) := t1.applySyscall 1 (.mincore 0x20000000 8192 0x7010)
  let m2 := mincoreMemOf t2
  let (t3, rPartial) := t2.applySyscall 1 (.mincore 0x20000000 1 0x7020)
  let m3 := mincoreMemOf t3
  let (_, rZeroLen) := t3.applySyscall 1 (.mincore 0x20000000 0 0)
  let (_, rBadAlign) := t3.applySyscall 1 (.mincore 0x20000001 4096 0x7000)
  let (_, rNullVec) := t3.applySyscall 1 (.mincore 0x20000000 4096 0)
  let (_, rHuge) := t3.applySyscall 1
    (.mincore 0x20000000 (mincoreMaxLen + 1) 0x7000)
  let (t4, rOverwrite) := t3.applySyscall 1 (.mincore 0x20000000 4096 0x7040)
  let m4 := mincoreMemOf t4
  rOne == 0 && m1.read8 0x7000 == 1 && m1.read8 0x7001 == 0 &&
  rTwo == 0 && m2.read8 0x7010 == 1 && m2.read8 0x7011 == 1 &&
  m2.read8 0x7012 == 0 &&
  rPartial == 0 && m3.read8 0x7020 == 1 && m3.read8 0x7021 == 0 &&
  rZeroLen == 0 && rBadAlign == errnoValue einval &&
  rNullVec == errnoValue efault && rHuge == errnoValue enomem &&
  rOverwrite == 0 && m4.read8 0x7040 == 1 &&
  (mincoreMemOf t).read8 0x7040 == 99

theorem mincore_semantics : mincoreCheck = true := by
  native_decide
