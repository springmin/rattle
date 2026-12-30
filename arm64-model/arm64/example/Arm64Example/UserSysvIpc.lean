-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! SysV IPC core: msgget/msgctl/msgrcv/msgsnd (186-189),
    semget/semctl/semtimedop/semop (190-193, 420) and
    shmget/shmctl/shmat/shmdt (194-197). -/

def ipcDecodeState (nr a0 a1 a2 a3 a4 a5 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3
      |>.set (x 4) a4
      |>.set (x 5) a5 }

def ipcDecode (nr a0 a1 a2 a3 a4 a5 : UInt64) : Syscall :=
  decodeSyscall (ipcDecodeState nr a0 a1 a2 a3 a4 a5)

def ipcConstCheck : Bool :=
  sysMsgget == 186 && sysMsgctl == 187 && sysMsgrcv == 188 &&
  sysMsgsnd == 189 && sysSemget == 190 && sysSemctl == 191 &&
  sysSemtimedop == 192 && sysSemop == 193 && sysShmget == 194 &&
  sysShmctl == 195 && sysShmat == 196 && sysShmdt == 197 &&
  sysSemtimedopTime64 == 420 && ipcCreat == 512 && ipcExcl == 1024 &&
  ipcNowait == 2048 && ipcModeMask == 511 && msgNoerror == 4096 &&
  semMaxValue == 32767 && shmAttachBase == 1073741824 &&
  shmAttachStride == 4096 &&
  ipcDecode 186 0x1111 0x180 0 0 0 0 == .unknown 186 0x1111 0x180 0 0 0 0 &&
  ipcDecode 187 1 0 0x2000 0 0 0 == .unknown 187 1 0 0x2000 0 0 0 &&
  ipcDecode 188 1 0x3000 16 10 0 0 == .unknown 188 1 0x3000 16 10 0 0 &&
  ipcDecode 189 1 0x2000 5 0 0 0 == .unknown 189 1 0x2000 5 0 0 0 &&
  ipcDecode 190 0 2 0x180 0 0 0 == .unknown 190 0 2 0x180 0 0 0 &&
  ipcDecode 191 1 0 16 5 0 0 == .unknown 191 1 0 16 5 0 0 &&
  ipcDecode 192 1 0x4000 2 0 0 0 == .unknown 192 1 0x4000 2 0 0 0 &&
  ipcDecode 193 1 0x4000 2 0 0 0 == .unknown 193 1 0x4000 2 0 0 0 &&
  ipcDecode 194 0x4444 8192 0x180 0 0 0 ==
    .unknown 194 0x4444 8192 0x180 0 0 0 &&
  ipcDecode 195 1 2 0x5500 0 0 0 == .unknown 195 1 2 0x5500 0 0 0 &&
  ipcDecode 196 1 0 0 0 0 0 == .unknown 196 1 0 0 0 0 0 &&
  ipcDecode 197 0x40001000 0 0 0 0 0 ==
    .unknown 197 0x40001000 0 0 0 0 0 &&
  ipcDecode 420 1 0x4000 2 0 0 0 == .unknown 420 1 0x4000 2 0 0 0

theorem sysv_ipc_constants_and_decode : ipcConstCheck = true := by
  native_decide

def ipcPutBytes (m : Memory) (addr : UInt64) (s : String) : Memory :=
  fdWriteBytesAt m addr s.toUTF8.toList

def ipcMemory : Memory :=
  let m := (Memory.zero).write64 0x2000 10
  let m := ipcPutBytes m 0x2008 "hello"
  let m := m.write64 0x2100 20
  let m := ipcPutBytes m 0x2108 "abcdef"
  let m := m.write64 0x2200 0
  let m := m.write64 0x2300 7
  let m := m.write32 0x4000 0
  let m := m.write32 0x4004 3
  let m := m.write32 0x4008 1
  let m := m.write32 0x400C 0xFFFFFFFF
  let m := m.write32 0x4100 9
  let m := m.write32 0x4104 1
  let m := m.write32 0x4200 0
  let m := m.write32 0x4204 0xFFFFFFF8
  let m := m.write32 0x4300 0
  let m := m.write32 0x4304 0
  let m := m.write32 0x4400 0
  let m := m.write32 0x4404 1
  let m := m.write32 0x4408 1
  let m := m.write32 0x4410 1
  let m := m.write32 0x4414 0xFFFFFF9C
  let m := m.write32 0x4500 0
  let m := m.write32 0x4504 1
  let m := m.write32 0x4600 1
  let m := m.write32 0x4604 2
  let m := m.write32 0x5200 0
  let m := m.write32 0x5204 0
  let m := m.write32 0x5300 7
  let m := m.write32 0x5304 8
  let m := m.write32 0x5380 40000
  let m := m.write32 0x5384 1
  let m := m.write64 0x5480 511
  let m := m.write64 0x5580 511
  m

def ipcMem (t : ProcessTable) : Memory :=
  match t.find? 1 with
  | some p => p.machine.cpu.mem
  | none => Memory.zero

def ipcBase : ProcessTable :=
  let (t, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := ipcMemory } } }
  t

def ipcCheck : Bool :=
  -- msgget.
  let (tM1, rM1) := ipcBase.applySyscall 1 (.unknown sysMsgget 0 0 0 0 0 0)
  let msgPrivateOk := rM1 == 1 &&
    (match tM1.msgQueues.find? (fun q => q.id == 1) with
     | some q => q.key == 0 && q.qbytes == 16384 && q.messages.isEmpty
     | none => false)
  let (tMK, rMK) := ipcBase.applySyscall 1
    (.unknown sysMsgget 0x1111 (ipcCreat ||| 384) 0 0 0 0)
  let msgKeyedOk := rMK == 1 && tMK.nextMsgId == 2 &&
    (match tMK.msgQueues.find? (fun q => q.id == 1) with
     | some q => q.key == 0x1111 && q.mode == 384
     | none => false)
  let (_, rMKAgain) := tMK.applySyscall 1
    (.unknown sysMsgget 0x1111 0 0 0 0 0)
  let (_, rMKExcl) := tMK.applySyscall 1
    (.unknown sysMsgget 0x1111 (ipcCreat ||| ipcExcl) 0 0 0 0)
  let (_, rMKMiss) := ipcBase.applySyscall 1
    (.unknown sysMsgget 0x2222 0 0 0 0 0)
  let (_, rMKBadFlags) := ipcBase.applySyscall 1
    (.unknown sysMsgget 0 0x100000 0 0 0 0)
  let msgGetErrors := rMKAgain == 1 && rMKExcl == errnoValue eexist &&
    rMKMiss == errnoValue enoent && rMKBadFlags == errnoValue einval
  -- msgsnd / msgrcv.
  let (tS1, rS1) := tM1.applySyscall 1 (.unknown sysMsgsnd 1 0x2000 5 0 0 0)
  let (tS2, rS2) := tS1.applySyscall 1 (.unknown sysMsgsnd 1 0x2100 6 0 0 0)
  let msgSendOk := rS1 == 0 && rS2 == 0 &&
    (match tS2.msgQueues.find? (fun q => q.id == 1) with
     | some q => q.messages.length == 2 &&
         q.messages.head? == some (10, "hello".toUTF8.toList)
     | none => false)
  let (_, rSMsgp) := tM1.applySyscall 1 (.unknown sysMsgsnd 1 0 5 0 0 0)
  let (_, rSBig) := tM1.applySyscall 1 (.unknown sysMsgsnd 1 0x2000 9000 0 0 0)
  let (_, rSFlags) := tM1.applySyscall 1 (.unknown sysMsgsnd 1 0x2000 5 1 0 0)
  let (_, rSType0) := tM1.applySyscall 1 (.unknown sysMsgsnd 1 0x2200 5 0 0 0)
  let (_, rSBadId) := tM1.applySyscall 1 (.unknown sysMsgsnd 99 0x2000 5 0 0 0)
  let msgSendErrors := rSMsgp == errnoValue efault &&
    rSBig == errnoValue einval && rSFlags == errnoValue einval &&
    rSType0 == errnoValue einval && rSBadId == errnoValue einval
  let (tBig1, rBig1) := tM1.applySyscall 1 (.unknown sysMsgsnd 1 0x2300 8192 0 0 0)
  let (tBig2, rBig2) := tBig1.applySyscall 1 (.unknown sysMsgsnd 1 0x2300 8192 0 0 0)
  let (_, rBig3) := tBig2.applySyscall 1 (.unknown sysMsgsnd 1 0x2300 8192 0 0 0)
  let msgFullOk := rBig1 == 0 && rBig2 == 0 && rBig3 == errnoValue eagain
  let (tR1, rR1) := tS2.applySyscall 1
    (.unknown sysMsgrcv 1 0x3000 16 10 0 0)
  let mR1 := ipcMem tR1
  let msgRecvOk := rR1 == 5 && mR1.read64 0x3000 == 10 &&
    mR1.read8 0x3008 == 104 && mR1.read8 0x300C == 111 &&
    (match tR1.msgQueues.find? (fun q => q.id == 1) with
     | some q => q.messages.length == 1 && q.messages.head?.map (·.1) == some 20
     | none => false)
  let (_, rRNoMatch) := tR1.applySyscall 1
    (.unknown sysMsgrcv 1 0x3000 16 10 0 0)
  let (_, rRTruncErr) := tR1.applySyscall 1
    (.unknown sysMsgrcv 1 0x3000 3 0 0 0)
  let (tRTrunc, rRTrunc) := tR1.applySyscall 1
    (.unknown sysMsgrcv 1 0x3000 3 0 msgNoerror 0)
  let mRT := ipcMem tRTrunc
  let msgRecvTruncOk := rRNoMatch == errnoValue eagain &&
    rRTruncErr == errnoValue e2big && rRTrunc == 3 &&
    mRT.read64 0x3000 == 20 && mRT.read8 0x3008 == 97 &&
    mRT.read8 0x300A == 99 &&
    (match tRTrunc.msgQueues.find? (fun q => q.id == 1) with
     | some q => q.messages.isEmpty
     | none => false)
  let (_, rREmpty) := tRTrunc.applySyscall 1
    (.unknown sysMsgrcv 1 0x3000 16 0 ipcNowait 0)
  let (_, rRNull) := tS2.applySyscall 1
    (.unknown sysMsgrcv 1 0 16 0 0 0)
  let (_, rRFlags) := tS2.applySyscall 1
    (.unknown sysMsgrcv 1 0x3000 16 0 1 0)
  let (_, rRBadId) := tS2.applySyscall 1
    (.unknown sysMsgrcv 99 0x3000 16 0 0 0)
  let msgRecvErrors := rREmpty == errnoValue eagain &&
    rRNull == errnoValue efault && rRFlags == errnoValue einval &&
    rRBadId == errnoValue einval
  -- msgctl.
  let (tStat, rStat) := tS2.applySyscall 1
    (.unknown sysMsgctl 1 ipcStat 0x5000 0 0 0)
  let mStat := ipcMem tStat
  let msgStatOk := rStat == 0 && mStat.read64 0x5000 == 0 &&
    mStat.read64 0x5010 == 16384 && mStat.read64 0x5018 == 2
  let (tSet, rSet) := tS2.applySyscall 1
    (.unknown sysMsgctl 1 ipcSet 0x5480 0 0 0)
  let msgSetOk := rSet == 0 &&
    (match tSet.msgQueues.find? (fun q => q.id == 1) with
     | some q => q.mode == 511
     | none => false)
  let (_, rMStatNull) := tS2.applySyscall 1
    (.unknown sysMsgctl 1 ipcStat 0 0 0 0)
  let (_, rMSetNull) := tS2.applySyscall 1
    (.unknown sysMsgctl 1 ipcSet 0 0 0 0)
  let (_, rMBadCmd) := tS2.applySyscall 1
    (.unknown sysMsgctl 1 99 0 0 0 0)
  let (tRmid, rRmid) := tS2.applySyscall 1
    (.unknown sysMsgctl 1 ipcRmid 0 0 0 0)
  let (_, rAfterRmid) := tRmid.applySyscall 1
    (.unknown sysMsgctl 1 ipcStat 0x5000 0 0 0)
  let msgErrors := rRmid == 0 && rAfterRmid == errnoValue einval &&
    rMStatNull == errnoValue efault && rMSetNull == errnoValue efault &&
    rMBadCmd == errnoValue einval && tRmid.msgQueues.isEmpty
  -- semget.
  let (tSem, rSem) := ipcBase.applySyscall 1
    (.unknown sysSemget 0 2 (ipcCreat ||| 384) 0 0 0)
  let semGetOk := rSem == 1 && tSem.nextSemId == 2 &&
    (match tSem.semSets.find? (fun (s : SemSet) => s.id == 1) with
     | some s => s.values == [0, 0] && s.mode == 384
     | none => false)
  let (tSemK, rSemK) := ipcBase.applySyscall 1
    (.unknown sysSemget 0x3333 2 (ipcCreat ||| 384) 0 0 0)
  let (_, rSemKAgain) := tSemK.applySyscall 1
    (.unknown sysSemget 0x3333 2 0 0 0 0)
  let (_, rSemKExcl) := tSemK.applySyscall 1
    (.unknown sysSemget 0x3333 2 (ipcCreat ||| ipcExcl) 0 0 0)
  let (_, rSemKBig) := tSemK.applySyscall 1
    (.unknown sysSemget 0x3333 3 0 0 0 0)
  let (_, rSemMiss) := ipcBase.applySyscall 1
    (.unknown sysSemget 0x4444 2 0 0 0 0)
  let (_, rSemZero) := ipcBase.applySyscall 1
    (.unknown sysSemget 0 0 (ipcCreat ||| 384) 0 0 0)
  let (_, rSemBig) := ipcBase.applySyscall 1
    (.unknown sysSemget 0 257 (ipcCreat ||| 384) 0 0 0)
  let (_, rSemBadFlags) := ipcBase.applySyscall 1
    (.unknown sysSemget 0 2 0x100000 0 0 0)
  let semGetErrors := rSemK == 1 && rSemKAgain == 1 &&
    rSemKExcl == errnoValue eexist && rSemKBig == errnoValue einval &&
    rSemMiss == errnoValue enoent && rSemZero == errnoValue einval &&
    rSemBig == errnoValue einval && rSemBadFlags == errnoValue einval
  -- semctl.
  let (tSv, rSv) := tSem.applySyscall 1
    (.unknown sysSemctl 1 0 semSetval 5 0 0)
  let (_, rSgv) := tSv.applySyscall 1
    (.unknown sysSemctl 1 0 semGetval 0 0 0)
  let (_, rSgv1) := tSv.applySyscall 1
    (.unknown sysSemctl 1 1 semGetval 0 0 0)
  let (_, rSgvBad) := tSv.applySyscall 1
    (.unknown sysSemctl 1 9 semGetval 0 0 0)
  let (_, rSsvBad) := tSv.applySyscall 1
    (.unknown sysSemctl 1 9 semSetval 1 0 0)
  let (_, rSsvRange) := tSv.applySyscall 1
    (.unknown sysSemctl 1 0 semSetval 32768 0 0)
  let semSetOk := rSv == 0 && rSgv == 5 && rSgv1 == 0 &&
    rSgvBad == errnoValue einval && rSsvBad == errnoValue einval &&
    rSsvRange == errnoValue erange
  let (tSall, rSall) := tSv.applySyscall 1
    (.unknown sysSemctl 1 0 semSetall 0x5300 0 0)
  let (tSgetall, rSgetall) := tSall.applySyscall 1
    (.unknown sysSemctl 1 0 semGetall 0x5200 0 0)
  let mSg := ipcMem tSgetall
  let (_, rSallRange) := tSv.applySyscall 1
    (.unknown sysSemctl 1 0 semSetall 0x5380 0 0)
  let (_, rSallNull) := tSv.applySyscall 1
    (.unknown sysSemctl 1 0 semSetall 0 0 0)
  let (_, rSgetallNull) := tSv.applySyscall 1
    (.unknown sysSemctl 1 0 semGetall 0 0 0)
  let semAllOk := rSall == 0 && rSgetall == 0 &&
    mSg.read32 0x5200 == 7 && mSg.read32 0x5204 == 8 &&
    rSallRange == errnoValue erange && rSallNull == errnoValue efault &&
    rSgetallNull == errnoValue efault
  let (_, rSpids) := tSem.applySyscall 1
    (.unknown sysSemctl 1 0 semGetpid 0 0 0)
  let (tSstat, rSstat) := tSem.applySyscall 1
    (.unknown sysSemctl 1 0 ipcStat 0x5000 0 0)
  let mSs := ipcMem tSstat
  let (tSset, rSset) := tSem.applySyscall 1
    (.unknown sysSemctl 1 0 ipcSet 0x5480 0 0)
  let semStatOk := rSpids == 1 && rSstat == 0 &&
    mSs.read64 0x5000 == 0 && mSs.read64 0x5010 == 2 &&
    rSset == 0 &&
    (match tSset.semSets.find? (fun (s : SemSet) => s.id == 1) with
     | some s => s.mode == 511
     | none => false)
  let (_, rSstatNull) := tSem.applySyscall 1
    (.unknown sysSemctl 1 0 ipcStat 0 0 0)
  let (_, rSsetNull) := tSem.applySyscall 1
    (.unknown sysSemctl 1 0 ipcSet 0 0 0)
  let (_, rSBadCmd) := tSem.applySyscall 1
    (.unknown sysSemctl 1 0 99 0 0 0)
  let (_, rSBadId) := tSem.applySyscall 1
    (.unknown sysSemctl 99 0 semGetval 0 0 0)
  let semCtlErrors := rSstatNull == errnoValue efault &&
    rSsetNull == errnoValue efault && rSBadCmd == errnoValue einval &&
    rSBadId == errnoValue einval
  -- semop / semtimedop.
  let (tOp, rOp) := tSall.applySyscall 1
    (.unknown sysSemop 1 0x4000 2 0 0 0)
  let (_, rOpVal0) := tOp.applySyscall 1
    (.unknown sysSemctl 1 0 semGetval 0 0 0)
  let (_, rOpVal1) := tOp.applySyscall 1
    (.unknown sysSemctl 1 1 semGetval 0 0 0)
  let semOpOk := rOp == 0 && rOpVal0 == 10 && rOpVal1 == 7
  let (_, rOpBadNum) := tSall.applySyscall 1
    (.unknown sysSemop 1 0x4100 1 0 0 0)
  let (_, rOpOver) := tSall.applySyscall 1
    (.unknown sysSemop 1 0x4200 1 0 0 0)
  let (_, rOpZero) := tSall.applySyscall 1
    (.unknown sysSemop 1 0x4300 1 0 0 0)
  let (_, rOpAtomic) := tSall.applySyscall 1
    (.unknown sysSemop 1 0x4400 2 0 0 0)
  let (_, rOpAfterAtomic) := tSall.applySyscall 1
    (.unknown sysSemctl 1 0 semGetval 0 0 0)
  let (tZ, _) := tSall.applySyscall 1
    (.unknown sysSemctl 1 0 semSetval 0 0 0)
  let (_, rOpZeroOk) := tZ.applySyscall 1
    (.unknown sysSemop 1 0x4300 1 0 0 0)
  let (_, rOpBadId) := tSall.applySyscall 1
    (.unknown sysSemop 99 0x4000 2 0 0 0)
  let (_, rOpNs0) := tSall.applySyscall 1
    (.unknown sysSemop 1 0x4000 0 0 0 0)
  let (_, rOpBig) := tSall.applySyscall 1
    (.unknown sysSemop 1 0x4000 501 0 0 0)
  let (_, rOpNull) := tSall.applySyscall 1
    (.unknown sysSemop 1 0 2 0 0 0)
  let (_, rTimed) := tSall.applySyscall 1
    (.unknown sysSemtimedop 1 0x4500 1 0 0 0)
  let (tTimed, rTimed2) := tSall.applySyscall 1
    (.unknown sysSemtimedopTime64 1 0x4600 1 0 0 0)
  let (_, rTimedVal) := tTimed.applySyscall 1
    (.unknown sysSemctl 1 1 semGetval 0 0 0)
  let semOpErrors := rOpBadNum == errnoValue einval &&
    rOpOver == errnoValue eagain && rOpZero == errnoValue eagain &&
    rOpAtomic == errnoValue eagain && rOpAfterAtomic == 7 &&
    rOpZeroOk == 0 && rOpBadId == errnoValue einval &&
    rOpNs0 == errnoValue einval && rOpBig == errnoValue e2big &&
    rOpNull == errnoValue efault && rTimed == 0 && rTimed2 == 0 &&
    rTimedVal == 10
  let (tSrm, rSrm) := tSem.applySyscall 1
    (.unknown sysSemctl 1 0 ipcRmid 0 0 0)
  let (_, rAfterSrm) := tSrm.applySyscall 1
    (.unknown sysSemctl 1 0 semGetval 0 0 0)
  let semRmidOk := rSrm == 0 && rAfterSrm == errnoValue einval
  -- shmget.
  let (tShm, rShm) := ipcBase.applySyscall 1
    (.unknown sysShmget 0 4096 (ipcCreat ||| 384) 0 0 0)
  let shmGetOk := rShm == 1 && tShm.nextShmId == 2 &&
    (match tShm.shmSegs.find? (fun (s : ShmSeg) => s.id == 1) with
     | some s => s.size == 4096 && s.mode == 384 && s.key == 0
     | none => false)
  let (tShmK, rShmK) := ipcBase.applySyscall 1
    (.unknown sysShmget 0x5555 8192 (ipcCreat ||| 384) 0 0 0)
  let (_, rShmKAgain) := tShmK.applySyscall 1
    (.unknown sysShmget 0x5555 8192 0 0 0 0)
  let (_, rShmKExcl) := tShmK.applySyscall 1
    (.unknown sysShmget 0x5555 8192 (ipcCreat ||| ipcExcl) 0 0 0)
  let (_, rShmMiss) := ipcBase.applySyscall 1
    (.unknown sysShmget 0x6666 4096 0 0 0 0)
  let (_, rShmZero) := ipcBase.applySyscall 1
    (.unknown sysShmget 0 0 (ipcCreat ||| 384) 0 0 0)
  let (_, rShmHuge) := ipcBase.applySyscall 1
    (.unknown sysShmget 0 268435457 (ipcCreat ||| 384) 0 0 0)
  let (_, rShmBadFlags) := ipcBase.applySyscall 1
    (.unknown sysShmget 0 4096 0x100000 0 0 0)
  let shmGetErrors := rShmK == 1 && rShmKAgain == 1 &&
    rShmKExcl == errnoValue eexist && rShmMiss == errnoValue enoent &&
    rShmZero == errnoValue einval && rShmHuge == errnoValue einval &&
    rShmBadFlags == errnoValue einval
  -- shmat / shmdt / shmctl.
  let (tAtt, rAtt) := tShm.applySyscall 1 (.unknown sysShmat 1 0 0 0 0 0)
  let addr1 := shmAttachBase + shmAttachStride
  let shmAttachOk := rAtt == addr1 && tAtt.shmAttaches.length == 1 &&
    tAtt.shmAttaches.any (fun e => e.1 == 1 && e.2.1 == addr1 && e.2.2 == 1)
  let (tAttR, rAttR) := tShm.applySyscall 1
    (.unknown sysShmat 1 0 shmRdonly 0 0 0)
  let (_, rAttBadFlag) := tShm.applySyscall 1
    (.unknown sysShmat 1 0 shmExec 0 0 0)
  let (_, rAttBadId) := tShm.applySyscall 1
    (.unknown sysShmat 99 0 0 0 0 0)
  let (tDet, rDet) := tAtt.applySyscall 1 (.unknown sysShmdt addr1 0 0 0 0 0)
  let (_, rDetAgain) := tDet.applySyscall 1
    (.unknown sysShmdt addr1 0 0 0 0 0)
  let shmAttachDetachOk := rAttR == addr1 && tDet.shmAttaches.isEmpty &&
    rDet == 0 && rDetAgain == errnoValue einval &&
    rAttBadFlag == errnoValue einval && rAttBadId == errnoValue einval
  let (tShStat, rShStat) := tShm.applySyscall 1
    (.unknown sysShmctl 1 ipcStat 0x5000 0 0 0)
  let mSh := ipcMem tShStat
  let (tShSet, rShSet) := tShm.applySyscall 1
    (.unknown sysShmctl 1 ipcSet 0x5580 0 0 0)
  let shmStatOk := rShStat == 0 && mSh.read64 0x5000 == 0 &&
    mSh.read64 0x5008 == 4096 && mSh.read64 0x5010 == 384 &&
    rShSet == 0 &&
    (match tShSet.shmSegs.find? (fun (s : ShmSeg) => s.id == 1) with
     | some s => s.mode == 511
     | none => false)
  let (_, rShStatNull) := tShm.applySyscall 1
    (.unknown sysShmctl 1 ipcStat 0 0 0 0)
  let (_, rShSetNull) := tShm.applySyscall 1
    (.unknown sysShmctl 1 ipcSet 0 0 0 0)
  let (_, rShBadCmd) := tShm.applySyscall 1
    (.unknown sysShmctl 1 99 0 0 0 0)
  let (_, rShBadId) := tShm.applySyscall 1
    (.unknown sysShmctl 99 ipcStat 0x5000 0 0 0)
  let (tShmRd, rShmRd) := tAtt.applySyscall 1
    (.unknown sysShmctl 1 ipcRmid 0 0 0 0)
  let (_, rShmAfterRd) := tShmRd.applySyscall 1
    (.unknown sysShmctl 1 ipcStat 0x5000 0 0 0)
  let (_, rShmDetAfterRd) := tShmRd.applySyscall 1
    (.unknown sysShmdt addr1 0 0 0 0 0)
  let shmCtlErrors := rShStatNull == errnoValue efault &&
    rShSetNull == errnoValue efault && rShBadCmd == errnoValue einval &&
    rShBadId == errnoValue einval && rShmRd == 0 &&
    rShmAfterRd == errnoValue einval && rShmDetAfterRd == errnoValue einval &&
    tShmRd.shmSegs.isEmpty && tShmRd.shmAttaches.isEmpty
  msgPrivateOk && msgKeyedOk && msgGetErrors && msgSendOk && msgSendErrors &&
  msgFullOk && msgRecvOk && msgRecvTruncOk && msgRecvErrors &&
  msgStatOk && msgSetOk && msgErrors && semGetOk && semGetErrors &&
  semSetOk && semAllOk && semStatOk && semCtlErrors && semOpOk &&
  semOpErrors && semRmidOk && shmGetOk && shmGetErrors && shmAttachOk &&
  shmAttachDetachOk && shmStatOk && shmCtlErrors

theorem sysv_ipc_core_semantics : ipcCheck = true := by
  native_decide
