-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! memfd sealing via fcntl F_ADD_SEALS/F_GET_SEALS: implicit F_SEAL_SEAL on
    non-sealable memfds, non-memfd/invalid-bit validation, F_SEAL_SEAL lockout,
    grow/shrink seal checks on writes and ftruncate, write/future-write seal
    blocking write/pwrite/pwritev while permitting truncation. -/

def sealDecodeState (nr a0 a1 a2 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2 }

def sealConstCheck : Bool :=
  fAddSeals == 1033 && fGetSeals == 1034 &&
  fSealSeal == 1 && fSealShrink == 2 && fSealGrow == 4 &&
  fSealWrite == 8 && fSealFutureWrite == 0x10 && fSealExec == 0x20 &&
  fSealSupportedMask == 0x3F &&
  decodeSyscall (sealDecodeState 25 3 fAddSeals 2) ==
    .fcntl 3 fAddSeals 2 &&
  decodeSyscall (sealDecodeState 25 3 fGetSeals 0) ==
    .fcntl 3 fGetSeals 0

theorem memfd_seal_constants_and_decode : sealConstCheck = true := by
  native_decide

def sealPutCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

def sealMem : Memory :=
  let m := sealPutCStr Memory.zero 0x6000 "seal.txt"
  let m := fdWriteBytesAt m 0x6100 [65, 66, 67, 68, 69]
  let m := m.write64 0x6200 0x6100
  m.write64 0x6208 2

def sealSetup : ProcessTable :=
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := sealMem } } }
  { t1 with filesystem := [("seal.txt", [])] }

private def sealMemOf (t : ProcessTable) : Memory :=
  match t.find? 1 with
  | some p => p.machine.cpu.mem
  | none => Memory.zero

def sealCheck : Bool :=
  let t := sealSetup
  -- Non-sealable memfd behaves as implicitly F_SEAL_SEAL.
  let (t1, fdNoAllow) := t.applySyscall 1 (.memfdCreate 0x6000 0)
  let (_, rNoAllowGet) := t1.applySyscall 1 (.fcntl fdNoAllow fGetSeals 0)
  let (_, rNoAllowAdd0) := t1.applySyscall 1
    (.fcntl fdNoAllow fAddSeals 0)
  let (_, rNoAllowAdd) := t1.applySyscall 1
    (.fcntl fdNoAllow fAddSeals fSealShrink)
  let noAllowOk :=
    rNoAllowGet == fSealSeal && rNoAllowAdd0 == errnoValue eperm &&
    rNoAllowAdd == errnoValue eperm
  -- Regular files reject sealing commands with EINVAL.
  let (t2, fdAllow) := t1.applySyscall 1
    (.memfdCreate 0x6000 mfdAllowSealing)
  let (t3, regFd) := t2.applySyscall 1
    (.openat atFdcwd 0x6000 oRdwr 0)
  let (_, rRegGet) := t3.applySyscall 1 (.fcntl regFd fGetSeals 0)
  let (_, rRegAdd) := t3.applySyscall 1 (.fcntl regFd fAddSeals 0)
  -- Sealable memfd: invalid bits, add/get, and F_SEAL_SEAL lockout.
  let (_, rAllowGet0) := t3.applySyscall 1 (.fcntl fdAllow fGetSeals 0)
  let (_, rBadSealBits) := t3.applySyscall 1
    (.fcntl fdAllow fAddSeals 0x40)
  let (t4, rAddShrink) := t3.applySyscall 1
    (.fcntl fdAllow fAddSeals fSealShrink)
  let (_, rGetShrink) := t4.applySyscall 1 (.fcntl fdAllow fGetSeals 0)
  let (t5, rAddGrow) := t4.applySyscall 1
    (.fcntl fdAllow fAddSeals fSealGrow)
  let (t6, rAddSeal) := t5.applySyscall 1
    (.fcntl fdAllow fAddSeals fSealSeal)
  let (_, rAfterSeal) := t6.applySyscall 1
    (.fcntl fdAllow fAddSeals fSealWrite)
  let (_, rGetLocked) := t6.applySyscall 1 (.fcntl fdAllow fGetSeals 0)
  let sealAdminOk :=
    rRegGet == errnoValue einval && rRegAdd == errnoValue einval &&
    rAllowGet0 == 0 && rBadSealBits == errnoValue einval &&
    rAddShrink == 0 && rGetShrink == fSealShrink &&
    rAddGrow == 0 && rAddSeal == 0 && rAfterSeal == errnoValue eperm &&
    rGetLocked == (fSealSeal ||| fSealShrink ||| fSealGrow)
  -- Shrink seal blocks shrinking but permits growing.
  let (tS0, fdS) := t3.applySyscall 1 (.memfdCreate 0x6000 mfdAllowSealing)
  let (tS1, rSWr) := tS0.applySyscall 1 (.write fdS 0x6100 5)
  let (tS2, rSSeal) := tS1.applySyscall 1
    (.fcntl fdS fAddSeals fSealShrink)
  let (_, rSShrink) := tS2.applySyscall 1 (.ftruncate fdS 3)
  let (tS3, rSGrow) := tS2.applySyscall 1 (.ftruncate fdS 8)
  let (_, rSShrink2) := tS3.applySyscall 1 (.ftruncate fdS 4)
  let (_, rSEnd) := tS3.applySyscall 1 (.lseek fdS 0 seekEnd)
  let shrinkOk :=
    rSWr == 5 && rSSeal == 0 && rSShrink == errnoValue eperm &&
    rSGrow == 0 && rSShrink2 == errnoValue eperm && rSEnd == 8
  -- Grow seal blocks extending writes/truncate but permits in-size writes.
  let (tG0, fdG) := t3.applySyscall 1 (.memfdCreate 0x6000 mfdAllowSealing)
  let (tG1, rGWr0) := tG0.applySyscall 1 (.write fdG 0x6100 5)
  let (tG2, rGSeal) := tG1.applySyscall 1
    (.fcntl fdG fAddSeals fSealGrow)
  let (tG3, rGIn) := tG2.applySyscall 1 (.pwrite64 fdG 0x6100 2 0)
  let (_, rGExtend) := tG3.applySyscall 1 (.pwrite64 fdG 0x6100 2 5)
  let (_, rGExtendV) := tG3.applySyscall 1 (.pwritev fdG 0x6200 1 5)
  let (_, rGTruncGrow) := tG3.applySyscall 1 (.ftruncate fdG 9)
  let (tG4, rGTruncShrink) := tG3.applySyscall 1 (.ftruncate fdG 3)
  let (_, rGEnd) := tG4.applySyscall 1 (.lseek fdG 0 seekEnd)
  let (_, rGAppendWr) := tG3.applySyscall 1 (.lseek fdG 0 seekEnd)
  let (_, rGWrExtend) := tG3.applySyscall 1 (.write fdG 0x6100 2)
  let growOk :=
    rGWr0 == 5 && rGSeal == 0 && rGIn == 2 &&
    rGExtend == errnoValue eperm && rGExtendV == errnoValue eperm &&
    rGTruncGrow == errnoValue eperm && rGTruncShrink == 0 &&
    rGEnd == 3 && rGAppendWr == 5 && rGWrExtend == errnoValue eperm
  -- Write and future-write seals block writes but preserve ftruncate.
  let (tW0, fdW) := t3.applySyscall 1 (.memfdCreate 0x6000 mfdAllowSealing)
  let (tW1, rWWr0) := tW0.applySyscall 1 (.write fdW 0x6100 5)
  let (tW2, rWSeal) := tW1.applySyscall 1
    (.fcntl fdW fAddSeals fSealWrite)
  let (_, rWWr) := tW2.applySyscall 1 (.write fdW 0x6100 2)
  let (_, rWPw) := tW2.applySyscall 1 (.pwrite64 fdW 0x6100 2 0)
  let (_, rWPwv) := tW2.applySyscall 1 (.pwritev fdW 0x6200 1 0)
  let (_, rWTrunc) := tW2.applySyscall 1 (.ftruncate fdW 3)
  let writeSealOk :=
    rWWr0 == 5 && rWSeal == 0 && rWWr == errnoValue eperm &&
    rWPw == errnoValue eperm && rWPwv == errnoValue eperm && rWTrunc == 0
  let (tF0, fdF) := t3.applySyscall 1 (.memfdCreate 0x6000 mfdAllowSealing)
  let (tF1, rFWr0) := tF0.applySyscall 1 (.write fdF 0x6100 5)
  let (tF2, rFSeal) := tF1.applySyscall 1
    (.fcntl fdF fAddSeals fSealFutureWrite)
  let (_, rFWr) := tF2.applySyscall 1 (.write fdF 0x6100 2)
  let (_, rFPw) := tF2.applySyscall 1 (.pwrite64 fdF 0x6100 2 0)
  let (_, rFPwv) := tF2.applySyscall 1 (.pwritev fdF 0x6200 1 0)
  let (_, rFTrunc) := tF2.applySyscall 1 (.ftruncate fdF 3)
  let futureOk :=
    rFWr0 == 5 && rFSeal == 0 && rFWr == errnoValue eperm &&
    rFPw == errnoValue eperm && rFPwv == errnoValue eperm && rFTrunc == 0
  noAllowOk && sealAdminOk && shrinkOk && growOk && writeSealOk && futureOk

theorem memfd_seal_semantics : sealCheck = true := by
  native_decide
