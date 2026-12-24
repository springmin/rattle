-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! madvise(233): page/advice/length validation, DONTNEED page zeroing,
    DONTNEED_LOCKED alias and non-destructive advice acceptance. -/

def mdDecodeState (nr a0 a1 a2 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2 }

def mdConstCheck : Bool :=
  sysMadvise == 233 && madvDontneed == 4 && madvFree == 8 &&
  madvDontneedLocked == 24 &&
  madviseAdviceValid 0 && madviseAdviceValid 1 && madviseAdviceValid 2 &&
  madviseAdviceValid 3 && madviseAdviceValid 4 && madviseAdviceValid 8 &&
  madviseAdviceValid 10 && madviseAdviceValid 16 && madviseAdviceValid 23 &&
  madviseAdviceValid 24 &&
  !madviseAdviceValid 5 && !madviseAdviceValid 6 &&
  !madviseAdviceValid 7 && !madviseAdviceValid 9 &&
  !madviseAdviceValid 25 && !madviseAdviceValid 100 &&
  decodeSyscall (mdDecodeState 233 0x20000000 0x1000 madvDontneed) ==
    .madvise 0x20000000 0x1000 madvDontneed

theorem madvise_constants_and_decode : mdConstCheck = true := by
  native_decide

def mdMem : Memory :=
  let m := Memory.zero
  let m := m.write8 0x1FFFFFFF 0xBB
  let m := m.write8 0x20000000 0x11
  let m := m.write8 0x20000001 0x22
  let m := m.write8 0x20000FFF 0x33
  let m := m.write8 0x20001000 0x44
  m

def mdSetup : ProcessTable :=
  let (t, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := mdMem } } }
  t

def mdSemanticsCheck : Bool :=
  let t := mdSetup
  let (tDone, rDone) := t.applySyscall 1
    (.madvise 0x20000000 1 madvDontneed)
  let (tLocked, rLocked) := t.applySyscall 1
    (.madvise 0x20000000 0x1000 madvDontneedLocked)
  let (tNormal, rNormal) := t.applySyscall 1 (.madvise 0x20000000 0x1000 0)
  let (tFree, rFree) := t.applySyscall 1
    (.madvise 0x20000000 0x1000 madvFree)
  let (tLen0, rLen0) := t.applySyscall 1
    (.madvise 0x20000000 0 madvDontneed)
  let (_, rUnaligned) := t.applySyscall 1
    (.madvise 0x20000001 0x1000 madvDontneed)
  let (_, rBad5) := t.applySyscall 1 (.madvise 0x20000000 0x1000 5)
  let (_, rBad6) := t.applySyscall 1 (.madvise 0x20000000 0x1000 6)
  let (_, rBad7) := t.applySyscall 1 (.madvise 0x20000000 0x1000 7)
  let (_, rBad9) := t.applySyscall 1 (.madvise 0x20000000 0x1000 9)
  let (_, rBad25) := t.applySyscall 1 (.madvise 0x20000000 0x1000 25)
  let (_, rBad100) := t.applySyscall 1 (.madvise 0x20000000 0x1000 100)
  let (_, rHuge) := t.applySyscall 1
    (.madvise 0x20000000 16_777_217 madvDontneed)
  match tDone.find? 1, tLocked.find? 1, tNormal.find? 1,
        tFree.find? 1, tLen0.find? 1 with
  | some pDone, some pLocked, some pNormal, some pFree, some pLen0 =>
      let mDone := pDone.machine.cpu.mem
      let mLocked := pLocked.machine.cpu.mem
      let mNormal := pNormal.machine.cpu.mem
      let mFree := pFree.machine.cpu.mem
      let mLen0 := pLen0.machine.cpu.mem
      rDone == 0 && mDone.read8 0x20000000 == 0 &&
      mDone.read8 0x20000001 == 0 && mDone.read8 0x20000FFF == 0 &&
      mDone.read8 0x20001000 == 0x44 && mDone.read8 0x1FFFFFFF == 0xBB &&
      rLocked == 0 && mLocked.read8 0x20000000 == 0 &&
      mLocked.read8 0x20000FFF == 0 &&
      mLocked.read8 0x20001000 == 0x44 &&
      rNormal == 0 && mNormal.read8 0x20000000 == 0x11 &&
      mNormal.read8 0x20000FFF == 0x33 &&
      rFree == 0 && mFree.read8 0x20000000 == 0x11 &&
      mFree.read8 0x20000FFF == 0x33 &&
      rLen0 == 0 && mLen0.read8 0x20000000 == 0x11 &&
      mLen0.read8 0x20000FFF == 0x33 &&
      rUnaligned == errnoValue einval &&
      rBad5 == errnoValue einval && rBad6 == errnoValue einval &&
      rBad7 == errnoValue einval && rBad9 == errnoValue einval &&
      rBad25 == errnoValue einval && rBad100 == errnoValue einval &&
      rHuge == errnoValue enomem
  | _, _, _, _, _ => false

theorem madvise_validation_and_dontneed : mdSemanticsCheck = true := by
  native_decide
