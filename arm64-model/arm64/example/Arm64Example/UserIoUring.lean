-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! io_uring core ABI: setup params/flags/cq validation and ring fd creation,
    enter submission accounting/validation, and register/unregister of buffers,
    files and eventfd. -/

def iouDecodeState (nr a0 a1 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1 }

def iouConstCheck : Bool :=
  sysIoUringSetup == 425 && sysIoUringEnter == 426 &&
  sysIoUringRegister == 427 && ioUringMaxEntries == 32768 &&
  ioUringFeatures == 1 && ioUringMaxRegistered == 1024 &&
  decodeSyscall (iouDecodeState 425 4 0x6100) ==
    .ioUringSetup 4 0x6100 &&
  decodeSyscall (iouDecodeState 426 3 2) ==
    .ioUringEnter 3 2 0 0 0 0 &&
  decodeSyscall (iouDecodeState 427 3 4) ==
    .ioUringRegister 3 4 0 0

theorem iou_ring_constants_and_decode : iouConstCheck = true := by
  native_decide

def iouMemory : Memory :=
  let m := Memory.zero
  -- params at 0x6000: sq/cq/flags zero, features written by setup at +20.
  let m := (m.write32 0x6000 0).write32 0x6004 0 |> fun x => x.write32 0x6008 0
  -- bad flags params at 0x6100.
  let m := (m.write32 0x6104 0).write32 0x6108 0x20000
  -- explicit cqsize=16 at 0x6200.
  let m := (m.write32 0x6204 16).write32 0x6208 8
  -- invalid cqsize=3 at 0x6300.
  let m := (m.write32 0x6304 3).write32 0x6308 8
  -- disabled ring params at 0x6400.
  let m := (m.write32 0x6404 0).write32 0x6408 64
  -- eventfd fd number pointer 4, wrong target 0, missing 99.
  let m := (m.write32 0x6500 4).write32 0x6504 0
  m.write32 0x6508 99

def iouTable : ProcessTable :=
  let (t, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := iouMemory } } }
  t

def iouCheck : Bool :=
  let t := iouTable
  -- setup validation and core creation
  let (_, rZero) := t.applySyscall 1 (.ioUringSetup 0 0x6000)
  let (_, rBig) := t.applySyscall 1 (.ioUringSetup 32769 0x6000)
  let (_, rNull) := t.applySyscall 1 (.ioUringSetup 4 0)
  let (_, rBadFlags) := t.applySyscall 1 (.ioUringSetup 4 0x6100)
  let (_, rCqBad) := t.applySyscall 1 (.ioUringSetup 4 0x6300)
  let (t1, rSetup) := t.applySyscall 1 (.ioUringSetup 4 0x6000)
  let (_, rCq) := t.applySyscall 1 (.ioUringSetup 4 0x6200)
  let (tCq, _) := t.applySyscall 1 (.ioUringSetup 4 0x6200)
  let (tDis, _) := t.applySyscall 1 (.ioUringSetup 4 0x6400)
  let setupOk :=
    match t1.ioUringFind? 1 with
    | some ring => ring.entries == 4 && ring.cqEntries == 8 &&
        ring.flags == 0 && ring.enabled && ring.submitCount == 0
    | none => false
  let fdOk :=
    match (t1.find? 1).bind (fun p => p.fds.lookup 3) with
    | some e => match e.kind with
        | .ioUring id => id == 1
        | _ => false
    | none => false
  let memOk :=
    match t1.find? 1 with
    | some p => p.machine.cpu.mem.read32 0x6000 == 4 &&
        p.machine.cpu.mem.read32 0x6004 == 8 &&
        p.machine.cpu.mem.read32 0x6008 == 0 &&
        p.machine.cpu.mem.read32 0x6014 == 1
    | none => false
  let cqOk :=
    match tCq.ioUringFind? 1 with
    | some ring => ring.cqEntries == 16
    | none => false
  let disOk :=
    match tDis.ioUringFind? 1 with
    | some ring => !ring.enabled
    | none => false
  -- enter accounting and errors
  let (t3, rEnter) := t1.applySyscall 1 (.ioUringEnter 3 3 8 0 0 0)
  let enterOk :=
    match t3.ioUringFind? 1 with
    | some ring => ring.submitCount == 3
    | none => false
  let (_, rTooMany) := t1.applySyscall 1 (.ioUringEnter 3 5 0 0 0 0)
  let (_, rCqBig) := t1.applySyscall 1 (.ioUringEnter 3 1 9 0 0 0)
  let (_, rEnterBadFlags) := t1.applySyscall 1 (.ioUringEnter 3 1 0 16 0 0)
  let (_, rEnterBadSig) := t1.applySyscall 1 (.ioUringEnter 3 1 0 0 1 0)
  let (_, rEnterMissing) := t1.applySyscall 1 (.ioUringEnter 99 0 0 0 0 0)
  let (_, rEnterWrongFd) := t1.applySyscall 1 (.ioUringEnter 0 0 0 0 0 0)
  let (_, rEnterDisabled) := tDis.applySyscall 1 (.ioUringEnter 3 0 0 0 0 0)
  -- register buffers/files
  let (tBuf, rRegBuf) := t1.applySyscall 1 (.ioUringRegister 3 0 0x7000 2)
  let (_, rRegBufNull) := t1.applySyscall 1 (.ioUringRegister 3 0 0 2)
  let (_, rRegBufZeroNr) := t1.applySyscall 1 (.ioUringRegister 3 0 0x7000 0)
  let (_, rRegBufBigNr) := t1.applySyscall 1 (.ioUringRegister 3 0 0x7000 1025)
  let (_, rUnregBufBadNr) := t1.applySyscall 1 (.ioUringRegister 3 1 0 1)
  let bufOk :=
    match tBuf.ioUringFind? 1 with
    | some ring => ring.registeredBuffers == 2
    | none => false
  let (tUnregBuf, rUnregBuf) := tBuf.applySyscall 1 (.ioUringRegister 3 1 0 0)
  let unregBufOk :=
    match tUnregBuf.ioUringFind? 1 with
    | some ring => ring.registeredBuffers == 0
    | none => false
  let (tFile, rRegFile) := t1.applySyscall 1 (.ioUringRegister 3 2 0x7000 1)
  let (_, rRegFileNull) := t1.applySyscall 1 (.ioUringRegister 3 2 0 1)
  let fileOk :=
    match tFile.ioUringFind? 1 with
    | some ring => ring.registeredFiles == 1
    | none => false
  let (tUnregFile, rUnregFile) := tFile.applySyscall 1 (.ioUringRegister 3 3 0 0)
  let unregFileOk :=
    match tUnregFile.ioUringFind? 1 with
    | some ring => ring.registeredFiles == 0
    | none => false
  -- eventfd registration
  let (t2, rEventfd) := t1.applySyscall 1 (.eventfd2 0 0)
  let (tEv, rRegEv) := t2.applySyscall 1 (.ioUringRegister 3 4 0x6500 1)
  let evOk := rEventfd == 4 &&
    match tEv.ioUringFind? 1 with
    | some ring => ring.eventfdFd == 4
    | none => false
  let (_, rRegEvBadNr) := t2.applySyscall 1 (.ioUringRegister 3 4 0x6500 0)
  let (_, rRegEvNull) := t2.applySyscall 1 (.ioUringRegister 3 4 0 1)
  let (_, rRegEvWrong) := t2.applySyscall 1 (.ioUringRegister 3 4 0x6504 1)
  let (_, rRegEvMissing) := t2.applySyscall 1 (.ioUringRegister 3 4 0x6508 1)
  let (tUnregEv, rUnregEv) := tEv.applySyscall 1 (.ioUringRegister 3 5 0 0)
  let unregEvOk :=
    match tUnregEv.ioUringFind? 1 with
    | some ring => ring.eventfdFd == 0
    | none => false
  let (_, rRegUnknown) := t1.applySyscall 1 (.ioUringRegister 3 6 0 0)
  let (_, rRegWrongFd) := t1.applySyscall 1 (.ioUringRegister 0 0 0x7000 2)
  let (_, rRegMissing) := t1.applySyscall 1 (.ioUringRegister 99 0 0x7000 2)
  rZero == errnoValue einval && rBig == errnoValue einval &&
  rNull == errnoValue efault && rBadFlags == errnoValue einval &&
  rCqBad == errnoValue einval && rSetup == 3 && rCq == 3 &&
  setupOk && fdOk && memOk && cqOk && disOk &&
  rEnter == 3 && enterOk &&
  rTooMany == errnoValue einval && rCqBig == errnoValue einval &&
  rEnterBadFlags == errnoValue einval && rEnterBadSig == errnoValue einval &&
  rEnterMissing == errnoValue ebadf && rEnterWrongFd == errnoValue ebadf &&
  rEnterDisabled == errnoValue einval &&
  rRegBuf == 0 && bufOk && rRegBufNull == errnoValue efault &&
  rRegBufZeroNr == errnoValue einval && rRegBufBigNr == errnoValue einval &&
  rUnregBufBadNr == errnoValue einval && rUnregBuf == 0 && unregBufOk &&
  rRegFile == 0 && fileOk && rRegFileNull == errnoValue efault &&
  rUnregFile == 0 && unregFileOk &&
  rRegEv == 0 && evOk && rRegEvBadNr == errnoValue einval &&
  rRegEvNull == errnoValue efault && rRegEvWrong == errnoValue ebadf &&
  rRegEvMissing == errnoValue ebadf && rUnregEv == 0 && unregEvOk &&
  rRegUnknown == errnoValue einval &&
  rRegWrongFd == errnoValue ebadf && rRegMissing == errnoValue ebadf

theorem io_uring_core_semantics : iouCheck = true := by
  native_decide
