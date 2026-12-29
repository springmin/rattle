-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! Legacy AIO core: io_setup(0), io_destroy(1), io_submit(2), io_cancel(3),
    io_getevents(4), io_pgetevents(292) and io_pgetevents_time64(416)
    with iocb validation, completion-event queues and user event copies. -/

def aioDecodeState (nr a0 a1 a2 a3 a4 a5 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3
      |>.set (x 4) a4
      |>.set (x 5) a5 }

def aioDecode (nr a0 a1 a2 a3 a4 a5 : UInt64) : Syscall :=
  decodeSyscall (aioDecodeState nr a0 a1 a2 a3 a4 a5)

def aioConstCheck : Bool :=
  sysIoSetup == 0 && sysIoDestroy == 1 && sysIoSubmit == 2 &&
  sysIoCancel == 3 && sysIoGetevents == 4 && sysIoPgetevents == 292 &&
  sysIoPgeteventsTime64 == 416 && aioMaxEvents == 65536 &&
  iocbCmdPread == 0 && iocbCmdPwrite == 1 && iocbCmdFsync == 2 &&
  iocbCmdFdsync == 3 && iocbCmdPoll == 5 && iocbCmdNoop == 6 &&
  iocbCmdPreadv == 7 && iocbCmdPwritev == 8 &&
  iocbSupportedFlagsMask == 3 && aioEventSize == 32 &&
  aioOpcodeValid iocbCmdPread && aioOpcodeValid iocbCmdPwritev &&
  !aioOpcodeValid 4 &&
  aioDecode 0 8 0x1000 0 0 0 0 == .unknown 0 8 0x1000 0 0 0 0 &&
  aioDecode 1 1 0 0 0 0 0 == .unknown 1 1 0 0 0 0 0 &&
  aioDecode 2 1 2 0x3000 0 0 0 == .unknown 2 1 2 0x3000 0 0 0 &&
  aioDecode 3 1 0x2000 0x3200 0 0 0 ==
    .unknown 3 1 0x2000 0x3200 0 0 0 &&
  aioDecode 4 1 0 2 0x3100 0x3300 0 ==
    .unknown 4 1 0 2 0x3100 0x3300 0 &&
  aioDecode 292 1 0 2 0x3100 0 0 ==
    .unknown 292 1 0 2 0x3100 0 0 &&
  aioDecode 416 1 0 2 0x3100 0 0 ==
    .unknown 416 1 0 2 0x3100 0 0

theorem aio_constants_and_decode : aioConstCheck = true := by
  native_decide

def aioPutIocb (m : Memory) (addr data : UInt64) (opcode fildes flags : UInt32)
    (buf nbytes offset : UInt64) : Memory :=
  let m := (m.write64 addr data).write32 (addr + 16) opcode
  let m := m.write32 (addr + 20) fildes
  let m := (m.write64 (addr + 24) buf).write64 (addr + 32) nbytes
  let m := (m.write64 (addr + 40) offset).write32 (addr + 56) flags
  m

def aioMemory : Memory :=
  let m := Memory.zero
  -- ctx pointers
  let m := (m.write64 0x1000 0).write64 0x1008 0
  -- iocbs
  let m := aioPutIocb m 0x2000 0x1111 0 3 0 0x4000 128 0
  let m := aioPutIocb m 0x2100 0x2222 6 0 0 0 0 0
  let m := aioPutIocb m 0x2200 0x3333 4 0 0 0 0 0
  let m := aioPutIocb m 0x2300 0x4444 0 0 8 0 0 0
  let m := aioPutIocb m 0x2400 0x5555 0 0 0 0 16 0
  -- iocb pointer arrays
  let m := (m.write64 0x3000 0x2000).write64 0x3008 0x2100
  let m := (m.write64 0x3020 0).write64 0x3028 0x2200
  let m := (m.write64 0x3030 0x2300).write64 0x3038 0x2400
  -- timeout timespecs
  let m := (m.write64 0x3300 0).write64 0x3308 0
  let m := (m.write64 0x3320 1).write64 0x3328 1000000000
  m

def aioCtxLen (t : ProcessTable) (ctxId : UInt64) : Nat :=
  match t.aioFind? ctxId with
  | some ctx => ctx.events.length
  | none => 0

def aioCheck : Bool :=
  let (t0, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := aioMemory } } }
  -- io_setup context creation and validation.
  let (tSetup, rSetup) := t0.applySyscall 1
    (.unknown sysIoSetup 8 0x1000 0 0 0 0)
  let mSetup := match tSetup.find? 1 with
    | some p => p.machine.cpu.mem | none => Memory.zero
  let setupOk := rSetup == 0 && (mSetup.read64 0x1000).toNat == 1 &&
    aioCtxLen tSetup 1 == 0 && tSetup.nextAioId == 2
  let (_, rSetupAgain) := tSetup.applySyscall 1
    (.unknown sysIoSetup 8 0x1000 0 0 0 0)
  let (_, rSetupZero) := t0.applySyscall 1
    (.unknown sysIoSetup 0 0x1008 0 0 0 0)
  let (_, rSetupBig) := t0.applySyscall 1
    (.unknown sysIoSetup 65537 0x1008 0 0 0 0)
  let (_, rSetupNull) := t0.applySyscall 1
    (.unknown sysIoSetup 8 0 0 0 0 0)
  let setupErrors := rSetupAgain == errnoValue einval &&
    rSetupZero == errnoValue einval && rSetupBig == errnoValue einval &&
    rSetupNull == errnoValue efault
  -- io_submit validation and submission.
  let (tSub, rSub) := tSetup.applySyscall 1
    (.unknown sysIoSubmit 1 2 0x3000 0 0 0)
  let subOk := rSub == 2 && aioCtxLen tSub 1 == 2
  let (_, rSubNoCtx) := tSetup.applySyscall 1
    (.unknown sysIoSubmit 99 1 0x3000 0 0 0)
  let (_, rSubZero) := tSetup.applySyscall 1
    (.unknown sysIoSubmit 1 0 0 0 0 0)
  let (_, rSubNullPtr) := tSetup.applySyscall 1
    (.unknown sysIoSubmit 1 1 0 0 0 0)
  let (_, rSubNullIocb) := tSetup.applySyscall 1
    (.unknown sysIoSubmit 1 1 0x3020 0 0 0)
  let (_, rSubBadOp) := tSetup.applySyscall 1
    (.unknown sysIoSubmit 1 1 0x3028 0 0 0)
  let (_, rSubBadFlags) := tSetup.applySyscall 1
    (.unknown sysIoSubmit 1 1 0x3030 0 0 0)
  let (_, rSubBadBuf) := tSetup.applySyscall 1
    (.unknown sysIoSubmit 1 1 0x3038 0 0 0)
  let subErrors := rSubNoCtx == errnoValue einval &&
    rSubZero == 0 && rSubNullPtr == errnoValue efault &&
    rSubNullIocb == errnoValue efault && rSubBadOp == errnoValue einval &&
    rSubBadFlags == errnoValue einval && rSubBadBuf == errnoValue efault
  -- io_getevents copies two events and empties the queue.
  let (tGet, rGet) := tSub.applySyscall 1
    (.unknown sysIoGetevents 1 0 2 0x3100 0 0)
  let mGet := match tGet.find? 1 with
    | some p => p.machine.cpu.mem | none => Memory.zero
  let getOk := rGet == 2 && aioCtxLen tGet 1 == 0 &&
    (mGet.read64 0x3100).toNat == 0x1111 && (mGet.read64 0x3108).toNat == 0x2000 &&
    (mGet.read64 0x3110).toNat == 128 && (mGet.read64 0x3118).toNat == 0 &&
    (mGet.read64 0x3120).toNat == 0x2222 && (mGet.read64 0x3128).toNat == 0x2100 &&
    (mGet.read64 0x3130).toNat == 0 && (mGet.read64 0x3138).toNat == 0
  let (_, rGetEmpty) := tGet.applySyscall 1
    (.unknown sysIoGetevents 1 0 2 0x3100 0 0)
  let getErrors1 := rGetEmpty == 0
  let (_, rGetNoCtx) := tSub.applySyscall 1
    (.unknown sysIoGetevents 99 0 1 0x3100 0 0)
  let (_, rGetMinGtNr) := tSub.applySyscall 1
    (.unknown sysIoGetevents 1 3 2 0x3100 0 0)
  let (_, rGetZeroNr) := tSub.applySyscall 1
    (.unknown sysIoGetevents 1 0 0 0 0 0)
  let (_, rGetNullEvents) := tSub.applySyscall 1
    (.unknown sysIoGetevents 1 0 1 0 0 0)
  let (_, rGetBadTimeout) := tSub.applySyscall 1
    (.unknown sysIoGetevents 1 0 1 0x3100 0x3320 0)
  let getErrors2 := rGetNoCtx == errnoValue einval &&
    rGetMinGtNr == errnoValue einval && rGetZeroNr == 0 &&
    rGetNullEvents == errnoValue efault &&
    rGetBadTimeout == errnoValue einval
  -- io_pgetevents and its time64 alias submit/consume one event each.
  let (tSub1, _) := tSetup.applySyscall 1
    (.unknown sysIoSubmit 1 1 0x3000 0 0 0)
  let (_, rPget) := tSub1.applySyscall 1
    (.unknown sysIoPgetevents 1 0 1 0x3100 0 0)
  let (tSub2, _) := tSetup.applySyscall 1
    (.unknown sysIoSubmit 1 1 0x3000 0 0 0)
  let (_, rPget64) := tSub2.applySyscall 1
    (.unknown sysIoPgeteventsTime64 1 0 1 0x3100 0 0)
  let pgetOk := rPget == 1 && rPget64 == 1
  -- io_cancel removes a completed event, writes result and errors.
  let (tCancel, rCancel) := tSub1.applySyscall 1
    (.unknown sysIoCancel 1 0x2000 0x3200 0 0 0)
  let mCancel := match tCancel.find? 1 with
    | some p => p.machine.cpu.mem | none => Memory.zero
  let cancelOk := rCancel == 0 && aioCtxLen tCancel 1 == 0 &&
    (mCancel.read64 0x3200).toNat == 0x1111 && (mCancel.read64 0x3208).toNat == 0x2000 &&
    (mCancel.read64 0x3210).toNat == 128 && (mCancel.read64 0x3218).toNat == 0
  let (_, rCancelAgain) := tCancel.applySyscall 1
    (.unknown sysIoCancel 1 0x2000 0x3200 0 0 0)
  let (_, rCancelNoCtx) := tSub1.applySyscall 1
    (.unknown sysIoCancel 99 0x2000 0x3200 0 0 0)
  let (_, rCancelNull) := tSub1.applySyscall 1
    (.unknown sysIoCancel 1 0 0x3200 0 0 0)
  let cancelErrors := rCancelAgain == errnoValue eagain &&
    rCancelNoCtx == errnoValue einval && rCancelNull == errnoValue efault
  -- io_destroy removes context; repeated destroy fails.
  let (tDestroy, rDestroy) := tGet.applySyscall 1
    (.unknown sysIoDestroy 1 0 0 0 0 0)
  let destroyOk := rDestroy == 0 && (tDestroy.aioFind? 1).isNone
  let (_, rDestroyAgain) := tDestroy.applySyscall 1
    (.unknown sysIoDestroy 1 0 0 0 0 0)
  let (_, rSubmitDestroyed) := tDestroy.applySyscall 1
    (.unknown sysIoSubmit 1 1 0x3000 0 0 0)
  let destroyErrors := rDestroyAgain == errnoValue einval &&
    rSubmitDestroyed == errnoValue einval
  setupOk && setupErrors && subOk && subErrors && getOk && getErrors1 &&
  getErrors2 && pgetOk && cancelOk && cancelErrors && destroyOk &&
  destroyErrors

theorem aio_core_semantics : aioCheck = true := by
  native_decide
