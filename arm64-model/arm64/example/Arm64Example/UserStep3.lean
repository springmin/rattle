-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

def s3DecodeState (nr a0 a1 a2 a3 a4 a5 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3
      |>.set (x 4) a4
      |>.set (x 5) a5 }

def s3Decode (nr a0 a1 a2 a3 a4 a5 : UInt64) : Syscall :=
  decodeSyscall (s3DecodeState nr a0 a1 a2 a3 a4 a5)

def s3ConstCheck : Bool :=
  sysMqOpen == 180 && sysMqUnlink == 181 && sysMqTimedsend == 182 &&
  sysMqTimedreceive == 183 && sysMqNotify == 184 && sysMqGetsetattr == 185 &&
  sysMqTimedsendTime64 == 418 && sysMqTimedreceiveTime64 == 419 &&
  sysPerfEventOpen == 241 && sysFanotifyInit == 262 && sysFanotifyMark == 263 &&
  sysBpf == 280 && sysUserfaultfd == 282 &&
  s3Decode 180 0x1000 66 420 0x3000 0 0 ==
    .unknown 180 0x1000 66 420 0x3000 0 0 &&
  s3Decode 181 0x1000 0 0 0 0 0 == .unknown 181 0x1000 0 0 0 0 0 &&
  s3Decode 418 3 0x2000 5 3 0 0 == .unknown 418 3 0x2000 5 3 0 0 &&
  s3Decode 419 3 0x2100 16 0x2200 0 0 == .unknown 419 3 0x2100 16 0x2200 0 0 &&
  s3Decode 262 3 0x80000 0 0 0 0 == .unknown 262 3 0x80000 0 0 0 0 &&
  s3Decode 263 3 1 16 atFdcwd 0x1200 0 == .unknown 263 3 1 16 atFdcwd 0x1200 0 &&
  s3Decode 280 0 0x4000 32 0 0 0 == .unknown 280 0 0x4000 32 0 0 0 &&
  s3Decode 282 0x80800 0 0 0 0 0 == .unknown 282 0x80800 0 0 0 0 0 &&
  s3Decode 241 0x6000 0 0 0xFFFFFFFFFFFFFFFF 0 0 ==
    .unknown 241 0x6000 0 0 0xFFFFFFFFFFFFFFFF 0 0

theorem step3_constants_and_decode : s3ConstCheck = true := by
  native_decide

def s3PutCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

def s3Memory : Memory :=
  let m := s3PutCStr Memory.zero 0x1000 "/mqtest"
  let m := s3PutCStr m 0x1100 "/missing"
  let m := s3PutCStr m 0x1200 "s3file"
  let m := s3PutCStr m 0x1300 "missingfile"
  let m := fdWriteBytesAt m 0x2000 "hello".toUTF8.toList
  let m := m.write64 0x3008 2
  let m := m.write64 0x3010 512
  let m := m.write64 0x3108 4
  let m := m.write64 0x3110 1024
  let m := m.write64 0x3308 0
  let m := m.write64 0x3310 512
  let m := m.write32 0x3400 0
  let m := m.write32 0x3410 2
  -- bpf attrs
  let m := m.write32 0x4000 1
  let m := m.write32 0x4004 8
  let m := m.write32 0x4008 8
  let m := m.write32 0x400C 8
  let m := m.write32 0x4010 0
  let m := m.write32 0x4100 3
  let m := m.write64 0x4108 0x4200
  let m := m.write64 0x4110 0x4210
  let m := m.write32 0x4300 3
  let m := m.write64 0x4308 0x4200
  let m := m.write64 0x4310 0x4220
  let m := m.write32 0x4400 3
  let m := m.write64 0x4408 0
  let m := m.write64 0x4410 0x4230
  let m := m.write32 0x4500 3
  let m := m.write64 0x4508 0x4200
  let m := m.write32 0x4600 3
  let m := m.write32 0x4700 3
  let m := m.write64 0x4708 0x4200
  let m := m.write64 0x4710 0x4218
  let m := m.write64 0x4718 1
  let m := m.write32 0x4800 3
  let m := m.write64 0x4808 0x4240
  let m := m.write64 0x4810 0x4210
  let m := m.write64 0x4818 2
  let m := m.write32 0x4900 99
  let m := m.write64 0x4908 0x4200
  let m := m.write64 0x4910 0x4220
  let m := m.write32 0x5000 1
  let m := m.write32 0x5004 2
  let m := m.write64 0x5008 0x4250
  let m := m.write64 0x4200 11
  let m := m.write64 0x4210 77
  let m := m.write64 0x4218 88
  let m := m.write64 0x4240 99
  let m := m.write64 0x4250 1
  -- perf attr
  let m := m.write32 0x6000 1
  let m := m.write32 0x6004 64
  let m := m.write64 0x6008 123
  let m := m.write32 0x6100 1
  let m := m.write32 0x6104 32
  let m := m.write32 0x6200 99
  let m := m.write32 0x6204 64
  m

def s3Mem (t : ProcessTable) : Memory :=
  match t.find? 1 with
  | some p => p.machine.cpu.mem
  | none => Memory.zero

def s3Base : ProcessTable :=
  let (t, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := s3Memory } } }
  { t with filesystem := [("s3file", [])] }

def s3Check : Bool :=
  -- MQ.
  let tMq := s3Base
  let (tMq1, rOpen) := tMq.applySyscall 1
    (.unknown sysMqOpen 0x1000 66 420 0x3000 0 0)
  let mqOpenOk := rOpen == 3 &&
    (match tMq1.mqQueues.find? (fun q => q.name == "/mqtest") with
     | some q => q.maxmsg == 2 && q.msgsize == 512
     | none => false)
  let (tMq2, rOpen2) := tMq1.applySyscall 1
    (.unknown sysMqOpen 0x1000 2 0 0 0 0)
  let (_, rOpenMiss) := tMq.applySyscall 1
    (.unknown sysMqOpen 0x1100 2 0 0 0 0)
  let (_, rOpenExcl) := tMq1.applySyscall 1
    (.unknown sysMqOpen 0x1000 194 0 0 0 0)
  let (_, rOpenBadF) := tMq.applySyscall 1
    (.unknown sysMqOpen 0x1000 0x100000 0 0 0 0)
  let (_, rOpenNull) := tMq.applySyscall 1
    (.unknown sysMqOpen 0 66 0 0 0 0)
  let mqOpenErrors := rOpen2 == 4 && rOpenMiss == errnoValue enoent &&
    rOpenExcl == errnoValue eexist && rOpenBadF == errnoValue einval &&
    rOpenNull == errnoValue efault
  let (tSend, rSend) := tMq1.applySyscall 1
    (.unknown sysMqTimedsend 3 0x2000 5 3 0 0)
  let (tRecv, rRecv) := tSend.applySyscall 1
    (.unknown sysMqTimedreceive 3 0x2100 16 0x2200 0 0)
  let mNew := s3Mem tRecv
  let mqRecvOk := rSend == 0 && rRecv == 5 &&
    mNew.read64 0x2200 == 3 && mNew.read8 0x2100 == 104 &&
    mNew.read8 0x2104 == 111
  let (_, rRecvEmpty) := tRecv.applySyscall 1
    (.unknown sysMqTimedreceive 3 0x2100 16 0 0 0)
  let (tSend2, rSend2) := tRecv.applySyscall 1
    (.unknown sysMqTimedsend 3 0x2000 5 2 0 0)
  let (_, rRecvSmall) := tSend2.applySyscall 1
    (.unknown sysMqTimedreceive 3 0x2100 3 0 0 0)
  let (tRecv2, rRecv2) := tSend2.applySyscall 1
    (.unknown sysMqTimedreceive 3 0x2100 16 0 0 0)
  let (tSend3, rSend3) := tRecv2.applySyscall 1
    (.unknown sysMqTimedsend 3 0x2000 5 0 0 0)
  let (tSend4, rSend4) := tSend3.applySyscall 1
    (.unknown sysMqTimedsend 3 0x2000 5 0 0 0)
  let (_, rSendFull) := tSend4.applySyscall 1
    (.unknown sysMqTimedsend 3 0x2000 5 0 0 0)
  let mqSendErrors := rRecvEmpty == errnoValue eagain &&
    rSend2 == 0 && rRecvSmall == errnoValue emsgsize && rRecv2 == 5 &&
    rSend3 == 0 && rSend4 == 0 && rSendFull == errnoValue eagain
  let (_, rSendNull) := tMq1.applySyscall 1
    (.unknown sysMqTimedsend 3 0 5 0 0 0)
  let (_, rSendBig) := tMq1.applySyscall 1
    (.unknown sysMqTimedsend 3 0x2000 9000 0 0 0)
  let (_, rSendPrio) := tMq1.applySyscall 1
    (.unknown sysMqTimedsend 3 0x2000 5 32768 0 0)
  let (_, rSendBadFd) := tMq1.applySyscall 1
    (.unknown sysMqTimedsend 99 0x2000 5 0 0 0)
  let (_, rSendStd) := tMq1.applySyscall 1
    (.unknown sysMqTimedsend 0 0x2000 5 0 0 0)
  let mqSendVal := rSendNull == errnoValue efault &&
    rSendBig == errnoValue emsgsize && rSendPrio == errnoValue einval &&
    rSendBadFd == errnoValue ebadf && rSendStd == errnoValue einval
  let (_, rNotify0) := tMq1.applySyscall 1 (.unknown sysMqNotify 3 0x3400 0 0 0 0)
  let (_, rNotify2) := tMq1.applySyscall 1 (.unknown sysMqNotify 3 0x3410 0 0 0 0)
  let (_, rNotifyNull) := tMq1.applySyscall 1 (.unknown sysMqNotify 3 0 0 0 0 0)
  let mqNotifyOk := rNotify0 == 0 && rNotify2 == errnoValue einval &&
    rNotifyNull == 0
  let (tAttr, rAttr) := tMq1.applySyscall 1
    (.unknown sysMqGetsetattr 3 0 0x3200 0 0 0)
  let mA := s3Mem tAttr
  let (tSetattr, rSetattr) := tMq1.applySyscall 1
    (.unknown sysMqGetsetattr 3 0x3100 0x3200 0 0 0)
  let (_, rAttrBad) := tMq1.applySyscall 1
    (.unknown sysMqGetsetattr 3 0x3300 0 0 0 0)
  let mqAttrOk := rAttr == 0 && mA.read64 0x3208 == 2 &&
    mA.read64 0x3210 == 512 && rSetattr == 0 &&
    (match tSetattr.mqQueues.find? (fun q => q.id == 1) with
     | some q => q.maxmsg == 4 && q.msgsize == 1024
     | none => false) && rAttrBad == errnoValue einval
  let (_, rRecv64) := tSend.applySyscall 1
    (.unknown sysMqTimedreceiveTime64 3 0x2100 16 0 0 0)
  let (tUnlink, rUnlink) := tMq1.applySyscall 1
    (.unknown sysMqUnlink 0x1000 0 0 0 0 0)
  let (_, rUnlink2) := tUnlink.applySyscall 1
    (.unknown sysMqUnlink 0x1000 0 0 0 0 0)
  let (_, rUnlinkNull) := tMq1.applySyscall 1
    (.unknown sysMqUnlink 0 0 0 0 0 0)
  let (_, rReopen) := tUnlink.applySyscall 1
    (.unknown sysMqOpen 0x1000 2 0 0 0 0)
  let (_, rSendAfterUnlink) := tUnlink.applySyscall 1
    (.unknown sysMqTimedsend 3 0x2000 5 0 0 0)
  let mqUnlinkOk := rRecv64 == 5 && rUnlink == 0 &&
    rUnlink2 == errnoValue enoent && rUnlinkNull == errnoValue efault &&
    rReopen == errnoValue enoent && rSendAfterUnlink == 0
  -- Fanotify.
  let (tFan0, rFanInit) := s3Base.applySyscall 1
    (.unknown sysFanotifyInit 3 0x80000 0 0 0 0)
  let (_, rFanBadFlags) := s3Base.applySyscall 1
    (.unknown sysFanotifyInit 0x100 0 0 0 0 0)
  let (_, rFanBadEvent) := s3Base.applySyscall 1
    (.unknown sysFanotifyInit 0 0x40000 0 0 0 0)
  let (tFanMark, rFanMark) := tFan0.applySyscall 1
    (.unknown sysFanotifyMark 3 1 16 atFdcwd 0x1200 0)
  let fanMarkOk := rFanInit == 3 && rFanBadFlags == errnoValue einval &&
    rFanBadEvent == errnoValue einval && rFanMark == 0 &&
    (match tFanMark.fanotifyInstances.find? (fun e => e.1 == 1) with
     | some (_, _, mark) => mark == 16
     | none => false)
  let (tFanRem, rFanRem) := tFanMark.applySyscall 1
    (.unknown sysFanotifyMark 3 2 16 atFdcwd 0x1200 0)
  let (_, rFanFlush) := tFanMark.applySyscall 1
    (.unknown sysFanotifyMark 3 fanMarkFlush 0 atFdcwd 0x1200 0)
  let (_, rFanMask0) := tFan0.applySyscall 1
    (.unknown sysFanotifyMark 3 1 0 atFdcwd 0x1200 0)
  let (_, rFanBoth) := tFan0.applySyscall 1
    (.unknown sysFanotifyMark 3 3 16 atFdcwd 0x1200 0)
  let (_, rFanBadF) := tFan0.applySyscall 1
    (.unknown sysFanotifyMark 3 0x200 16 atFdcwd 0x1200 0)
  let (_, rFanNull) := tFan0.applySyscall 1
    (.unknown sysFanotifyMark 3 1 16 atFdcwd 0 0)
  let (_, rFanMiss) := tFan0.applySyscall 1
    (.unknown sysFanotifyMark 3 1 16 atFdcwd 0x1300 0)
  let (_, rFanStd) := tFan0.applySyscall 1
    (.unknown sysFanotifyMark 0 1 16 atFdcwd 0x1200 0)
  let (_, rFanBadFd) := tFan0.applySyscall 1
    (.unknown sysFanotifyMark 99 1 16 atFdcwd 0x1200 0)
  let fanMarkErrors := rFanRem == 0 &&
    (match tFanRem.fanotifyInstances.find? (fun e => e.1 == 1) with
     | some (_, _, mark) => mark == 0
     | none => false) && rFanFlush == 0 &&
    rFanMask0 == errnoValue einval && rFanBoth == errnoValue einval &&
    rFanBadF == errnoValue einval && rFanNull == errnoValue efault &&
    rFanMiss == errnoValue enoent && rFanStd == errnoValue einval &&
    rFanBadFd == errnoValue ebadf
  -- userfaultfd.
  let (tU0, rU0) := s3Base.applySyscall 1 (.unknown sysUserfaultfd 0 0 0 0 0 0)
  let (tU1, rU1) := tU0.applySyscall 1 (.unknown sysUserfaultfd 0x80800 0 0 0 0 0)
  let (tU2, rU2) := tU1.applySyscall 1 (.unknown sysUserfaultfd 1 0 0 0 0 0)
  let (_, rUBad) := s3Base.applySyscall 1 (.unknown sysUserfaultfd 2 0 0 0 0 0)
  let uffdOk := rU0 == 3 && rU1 == 4 && rU2 == 5 &&
    rUBad == errnoValue einval && tU2.userfaultfds.length == 3
  -- perk_event_open.
  let (tPerf, rPerf) := s3Base.applySyscall 1
    (.unknown sysPerfEventOpen 0x6000 0 0 0xFFFFFFFFFFFFFFFF 0 0)
  let perfOk := rPerf == 3 &&
    (match tPerf.perfEvents.find? (fun ev => ev.id == 1) with
     | some ev => ev.attrType == 1 && ev.attrSize == 64 && ev.config == 123
     | none => false)
  let (_, rPerfNull) := s3Base.applySyscall 1
    (.unknown sysPerfEventOpen 0 0 0 0xFFFFFFFFFFFFFFFF 0 0)
  let (_, rPerfSize) := s3Base.applySyscall 1
    (.unknown sysPerfEventOpen 0x6100 0 0 0xFFFFFFFFFFFFFFFF 0 0)
  let (_, rPerfType) := s3Base.applySyscall 1
    (.unknown sysPerfEventOpen 0x6200 0 0 0xFFFFFFFFFFFFFFFF 0 0)
  let (_, rPerfGroup) := s3Base.applySyscall 1
    (.unknown sysPerfEventOpen 0x6000 0 0 99 0 0)
  let (_, rPerfFlags) := s3Base.applySyscall 1
    (.unknown sysPerfEventOpen 0x6000 0 0 0xFFFFFFFFFFFFFFFF 0x100 0)
  let (_, rPerfCpu) := s3Base.applySyscall 1
    (.unknown sysPerfEventOpen 0x6000 0 2000 0xFFFFFFFFFFFFFFFF 0 0)
  let perfErrors := rPerfNull == errnoValue efault &&
    rPerfSize == errnoValue einval && rPerfType == errnoValue einval &&
    rPerfGroup == errnoValue ebadf && rPerfFlags == errnoValue einval &&
    rPerfCpu == errnoValue einval
  -- BPF.
  let (tBpf0, rBpfCreate) := s3Base.applySyscall 1
    (.unknown sysBpf bpfMapCreate 0x4000 32 0 0 0)
  let bpfCreateOk := rBpfCreate == 3 &&
    (match tBpf0.bpfMaps.find? (fun m => m.id == 1) with
     | some m => m.mapType == 1 && m.keySize == 8 && m.valueSize == 8 &&
         m.maxEntries == 8 && !m.frozen
     | none => false)
  let (tBpfUpd, rBpfUpd) := tBpf0.applySyscall 1
    (.unknown sysBpf bpfMapUpdateElem 0x4100 32 0 0 0)
  let (tBpfLook, rBpfLook) := tBpfUpd.applySyscall 1
    (.unknown sysBpf bpfMapLookupElem 0x4300 32 0 0 0)
  let mB := s3Mem tBpfLook
  let (_, rBpfNoexist) := tBpfUpd.applySyscall 1
    (.unknown sysBpf bpfMapUpdateElem 0x4700 32 0 0 0)
  let (_, rBpfExist) := tBpfUpd.applySyscall 1
    (.unknown sysBpf bpfMapUpdateElem 0x4800 32 0 0 0)
  let (tBpfNext, rBpfNext) := tBpfUpd.applySyscall 1
    (.unknown sysBpf bpfMapGetNextKey 0x4400 32 0 0 0)
  let mBN := s3Mem tBpfNext
  let bpfOpsOk := rBpfUpd == 0 && rBpfLook == 0 && mB.read64 0x4220 == 77 &&
    rBpfNoexist == errnoValue eexist && rBpfExist == errnoValue enoent &&
    rBpfNext == 0 && mBN.read64 0x4230 == 11
  let (tBpfFrz, rBpfFrz) := tBpfUpd.applySyscall 1
    (.unknown sysBpf bpfMapFreeze 0x4600 32 0 0 0)
  let (_, rBpfFrzUpd) := tBpfFrz.applySyscall 1
    (.unknown sysBpf bpfMapUpdateElem 0x4100 32 0 0 0)
  let (_, rBpfFrzDel) := tBpfFrz.applySyscall 1
    (.unknown sysBpf bpfMapDeleteElem 0x4500 32 0 0 0)
  let (tBpfDel, rBpfDel) := tBpfUpd.applySyscall 1
    (.unknown sysBpf bpfMapDeleteElem 0x4500 32 0 0 0)
  let (_, rBpfDelAgain) := tBpfDel.applySyscall 1
    (.unknown sysBpf bpfMapLookupElem 0x4300 32 0 0 0)
  let bpfFrzOk := rBpfFrz == 0 && rBpfFrzUpd == errnoValue eperm &&
    rBpfFrzDel == errnoValue eperm && rBpfDel == 0 &&
    rBpfDelAgain == errnoValue enoent
  let (_, rBpfBadCmd) := s3Base.applySyscall 1
    (.unknown sysBpf 99 0x4000 32 0 0 0)
  let (_, rBpfNull) := s3Base.applySyscall 1
    (.unknown sysBpf bpfMapCreate 0 32 0 0 0)
  let (_, rBpfShort) := s3Base.applySyscall 1
    (.unknown sysBpf bpfMapCreate 0x4000 16 0 0 0)
  let (_, rBpfBadFd) := s3Base.applySyscall 1
    (.unknown sysBpf bpfMapLookupElem 0x4900 32 0 0 0)
  let (tProg, rProg) := s3Base.applySyscall 1
    (.unknown sysBpf bpfProgLoad 0x5000 72 0 0 0)
  let (tProgBad, rProgBad) := tProg.applySyscall 1
    (.unknown sysBpf bpfProgLoad 0x5200 72 0 0 0)
  let bpfErrors := rBpfBadCmd == errnoValue einval &&
    rBpfNull == errnoValue efault && rBpfShort == errnoValue einval &&
    rBpfBadFd == errnoValue ebadf && rProg == 3 &&
    (match tProg.bpfProgs.find? (fun pr => pr.id == 1) with
     | some pr => pr.progType == 1 && pr.insnCount == 2
     | none => false) && rProgBad == errnoValue einval
  mqOpenOk && mqOpenErrors && mqRecvOk && mqSendErrors && mqSendVal &&
  mqNotifyOk && mqAttrOk && mqUnlinkOk && fanMarkOk && fanMarkErrors &&
  uffdOk && perfOk && perfErrors && bpfCreateOk && bpfOpsOk && bpfFrzOk &&
  bpfErrors

theorem step3_core_semantics : s3Check = true := by
  native_decide
