-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! membarrier(283): command query mask, global/expedited barriers, registration
    bitmask persistence and GET_REGISTRATIONS, private expedited command
    registration EPERM checks, flags validation and execve reset. -/

def mbDecodeState (nr a0 a1 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1 }

def mbConstCheck : Bool :=
  sysMembarrier == 283 && membarrierCmdQuery == 0 &&
  membarrierCmdGlobal == 1 && membarrierCmdGlobalExpedited == 2 &&
  membarrierCmdRegisterGlobalExpedited == 4 &&
  membarrierCmdPrivateExpedited == 8 &&
  membarrierCmdRegisterPrivateExpedited == 16 &&
  membarrierCmdPrivateExpeditedSyncCore == 32 &&
  membarrierCmdRegisterPrivateExpeditedSyncCore == 64 &&
  membarrierCmdPrivateExpeditedRseq == 128 &&
  membarrierCmdRegisterPrivateExpeditedRseq == 256 &&
  membarrierCmdGetRegistrations == 512 &&
  membarrierCmdFlagCpu == 1 && membarrierQueryMask == 1023 &&
  decodeSyscall (mbDecodeState 283 16 0) == .membarrier 16 0

theorem membarrier_constants_and_decode : mbConstCheck = true := by
  native_decide

def mbSetup : ProcessTable :=
  let (t, _) := ({} : ProcessTable).spawn {}
  t

def mbCheck : Bool :=
  let t := mbSetup
  let (_, rQuery) := t.applySyscall 1 (.membarrier membarrierCmdQuery 0)
  let (_, rGlobal) := t.applySyscall 1 (.membarrier membarrierCmdGlobal 0)
  let (_, rGlobalExp) := t.applySyscall 1
    (.membarrier membarrierCmdGlobalExpedited 0)
  let (_, rBeforePriv) := t.applySyscall 1
    (.membarrier membarrierCmdPrivateExpedited 0)
  let (_, rBeforeSync) := t.applySyscall 1
    (.membarrier membarrierCmdPrivateExpeditedSyncCore 0)
  let (_, rBeforeRseq) := t.applySyscall 1
    (.membarrier membarrierCmdPrivateExpeditedRseq 0)
  let (_, rRegs0) := t.applySyscall 1
    (.membarrier membarrierCmdGetRegistrations 0)
  let (_, rQueryFlags) := t.applySyscall 1
    (.membarrier membarrierCmdQuery membarrierCmdFlagCpu)
  let (_, rGlobalFlags) := t.applySyscall 1
    (.membarrier membarrierCmdGlobalExpedited membarrierCmdFlagCpu)
  let (_, rRseqBadFlags) := t.applySyscall 1
    (.membarrier membarrierCmdPrivateExpeditedRseq 2)
  let (tRegG, rRegG) := t.applySyscall 1
    (.membarrier membarrierCmdRegisterGlobalExpedited 0)
  let (tRegP, rRegP) := tRegG.applySyscall 1
    (.membarrier membarrierCmdRegisterPrivateExpedited 0)
  let (tRegS, rRegS) := tRegP.applySyscall 1
    (.membarrier membarrierCmdRegisterPrivateExpeditedSyncCore 0)
  let (tRegR, rRegR) := tRegS.applySyscall 1
    (.membarrier membarrierCmdRegisterPrivateExpeditedRseq 0)
  let (tRegAgain, rRegAgain) := tRegR.applySyscall 1
    (.membarrier membarrierCmdRegisterPrivateExpedited 0)
  let (_, rRegs1) := tRegAgain.applySyscall 1
    (.membarrier membarrierCmdGetRegistrations 0)
  let (_, rPriv) := tRegAgain.applySyscall 1
    (.membarrier membarrierCmdPrivateExpedited 0)
  let (_, rSync) := tRegAgain.applySyscall 1
    (.membarrier membarrierCmdPrivateExpeditedSyncCore 0)
  let (_, rRseq) := tRegAgain.applySyscall 1
    (.membarrier membarrierCmdPrivateExpeditedRseq 0)
  let (_, rRseqCpu) := tRegAgain.applySyscall 1
    (.membarrier membarrierCmdPrivateExpeditedRseq membarrierCmdFlagCpu)
  let (_, rUnknown) := tRegAgain.applySyscall 1 (.membarrier 3 0)
  let expectedRegs : UInt64 :=
    membarrierCmdRegisterGlobalExpedited |||
    membarrierCmdRegisterPrivateExpedited |||
    membarrierCmdRegisterPrivateExpeditedSyncCore |||
    membarrierCmdRegisterPrivateExpeditedRseq
  let tableRegs := (tRegAgain.find? 1).map (fun (p : Process) => p.membarrierRegs)
  let pFinal : Process := match tRegAgain.find? 1 with | some p => p | none => {}
  let execImage : Arm64User.Elf.Image :=
    { entry := 0x400000, sp := 0x7FFF_F000, mem := Memory.zero }
  let pExec : Process := pFinal.execve execImage [] []
  rQuery == membarrierQueryMask &&
  rGlobal == 0 && rGlobalExp == 0 &&
  rBeforePriv == errnoValue eperm && rBeforeSync == errnoValue eperm &&
  rBeforeRseq == errnoValue eperm && rRegs0 == 0 &&
  rQueryFlags == errnoValue einval && rGlobalFlags == errnoValue einval &&
  rRseqBadFlags == errnoValue einval &&
  rRegG == 0 && rRegP == 0 && rRegS == 0 && rRegR == 0 &&
  rRegAgain == 0 && rRegs1 == expectedRegs && rRegs1 == 340 &&
  rPriv == 0 && rSync == 0 && rRseq == 0 && rRseqCpu == 0 &&
  rUnknown == errnoValue einval &&
  tableRegs == some expectedRegs && pFinal.membarrierRegs == expectedRegs &&
  pExec.membarrierRegs == 0

theorem membarrier_registration_and_query : mbCheck = true := by
  native_decide
