-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! fallocate(47): allocation/extend, KEEP_SIZE, PUNCH_HOLE, ZERO_RANGE,
    writable-fd checks and mode/range validation. -/

def faDecodeState (nr a0 a1 a2 a3 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3 }

def faConstCheck : Bool :=
  sysFallocate == 47 && fallocKeepSize == 1 && fallocPunchHole == 2 &&
  fallocZeroRange == 0x10 && fallocSupportedModesMask == 0x13 &&
  decodeSyscall (faDecodeState 47 3 0 10 20) == .fallocate 3 0 10 20 &&
  decodeSyscall (faDecodeState 47 3 0x13 0 4) == .fallocate 3 0x13 0 4

theorem fallocate_constants_and_decode : faConstCheck = true := by
  native_decide

def faPutCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

def faMem : Memory :=
  let m := Memory.zero
  let m := faPutCStr m 0x6000 "f.txt"
  m

def faTable : ProcessTable :=
  let base : ProcessTable :=
    { filesystem := [("f.txt", [97, 98, 99, 100, 101, 102, 103, 104, 105, 106])] }
  let (t, _) := base.spawn
    { machine := { cpu := { mem := faMem } } }
  t

private def faExpectedAfterZero : List UInt8 :=
  [97, 98, 0, 0, 0, 0, 0, 0, 0, 106] ++ List.replicate 15 0

def faSemanticsCheck : Bool :=
  let t := faTable
  let (tW, fdW) := t.applySyscall 1 (.openat atFdcwd 0x6000 oRdwr 0)
  let (tRO, fdRO) := t.applySyscall 1 (.openat atFdcwd 0x6000 oRdonly 0)
  let (_, rBadFd) := tW.applySyscall 1 (.fallocate 999 0 0 1)
  let (_, rRoFd) := tRO.applySyscall 1 (.fallocate fdRO 0 0 1)
  let (_, rBadMode) := tW.applySyscall 1 (.fallocate fdW 0x100 0 1)
  let (_, rPunchNoKeep) :=
    tW.applySyscall 1 (.fallocate fdW fallocPunchHole 0 2)
  let (_, rPunchZero) := tW.applySyscall 1
    (.fallocate fdW (fallocPunchHole ||| fallocZeroRange ||| fallocKeepSize) 0 2)
  let (_, rLenZero) := tW.applySyscall 1 (.fallocate fdW 0 0 0)
  let (_, rOverflow) := tW.applySyscall 1
    (.fallocate fdW 0 0xFFFFFFFFFFFFFFFF 2)
  let (_, rHuge) := tW.applySyscall 1 (.fallocate fdW 0 16_777_215 2)
  let (tMode0, rMode0) := tW.applySyscall 1 (.fallocate fdW 0 10 10)
  let (tKeep, rKeep) := tMode0.applySyscall 1
    (.fallocate fdW fallocKeepSize 30 5)
  let (tSize, rStatSize) := tKeep.applySyscall 1 (.fstat fdW 0x7000)
  let (tPunch, rPunch) := tKeep.applySyscall 1
    (.fallocate fdW (fallocPunchHole ||| fallocKeepSize) 2 4)
  let (tZero, rZero) := tPunch.applySyscall 1
    (.fallocate fdW fallocZeroRange 6 3)
  let (tZeroExt, rZeroExt) := tZero.applySyscall 1
    (.fallocate fdW fallocZeroRange 20 5)
  let (tFinal, rFinal) := tZeroExt.applySyscall 1
    (.fallocate fdW 0 0 2)
  let (tFinal, rStatFinal) := tFinal.applySyscall 1 (.fstat fdW 0x7100)
  match tSize.find? 1, tFinal.find? 1 with
  | some pSize, some pFinal =>
      fdW == 3 && fdRO == 3 &&
      rBadFd == errnoValue ebadf && rRoFd == errnoValue ebadf &&
      rBadMode == errnoValue eopnotsupp &&
      rPunchNoKeep == errnoValue einval &&
      rPunchZero == errnoValue einval &&
      rLenZero == errnoValue einval &&
      rOverflow == errnoValue einval &&
      rHuge == errnoValue enomem &&
      rMode0 == 0 && rKeep == 0 && rStatSize == 0 &&
      pSize.machine.cpu.mem.read64
        (0x7000 + UInt64.ofNat statSizeOffset) == 20 &&
      rPunch == 0 && rZero == 0 && rZeroExt == 0 &&
      rFinal == 0 && rStatFinal == 0 &&
      pFinal.machine.cpu.mem.read64
        (0x7100 + UInt64.ofNat statSizeOffset) == 25 &&
      tZero.fsFind? "f.txt" == some
        ([97, 98, 0, 0, 0, 0, 0, 0, 0, 106] ++ List.replicate 10 0) &&
      tFinal.fsFind? "f.txt" == some faExpectedAfterZero
  | _, _ => false

theorem fallocate_semantics : faSemanticsCheck = true := by
  native_decide
