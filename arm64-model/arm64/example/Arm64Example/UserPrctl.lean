-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! prctl(167): PR_SET/GET_NAME, PR_SET/GET_PDEATHSIG, PR_SET/GET_DUMPABLE,
    PR_SET/GET_NO_NEW_PRIVS, EFAULT/EINVAL validation and 16-byte task-name
    truncation. -/

def prctlDecodeState (nr a0 a1 a2 a3 a4 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3
      |>.set (x 4) a4 }

def prctlConstCheck : Bool :=
  sysPrctl == 167 &&
  prSetPdeathsig == 1 && prGetPdeathsig == 2 &&
  prGetDumpable == 3 && prSetDumpable == 4 &&
  prSetName == 15 && prGetName == 16 &&
  prSetNoNewPrivs == 38 && prGetNoNewPrivs == 39 &&
  taskCommSize == 16 && prctlMaxSignal == 64 &&
  prctlDefaultDumpable == 1 &&
  decodeSyscall (prctlDecodeState 167 15 0x6000 0 0 0) ==
    .prctl 15 0x6000 0 0 0 &&
  decodeSyscall (prctlDecodeState 167 2 0x6100 0 0 0) ==
    .prctl 2 0x6100 0 0 0

theorem prctl_constants_and_decode : prctlConstCheck = true := by
  native_decide

private def prNameSrc : UInt64 := 0x7000
private def prName16Src : UInt64 := 0x7020
private def prGetBuf : UInt64 := 0x7100
private def prPdeathPtr : UInt64 := 0x7200

private def prNameHello : List UInt8 := taskCommEncoding "hello-prctl"
private def prNameTrunc : List UInt8 := taskCommEncoding "0123456789ABCDEF"

-- Explicit byte layouts for the two source strings and the get buffer.
private def prHelloBytes : List UInt8 :=
  "hello-prctl".toUTF8.toList ++ [0, 0, 0, 0, 0]
private def prTruncBytes : List UInt8 :=
  "0123456789ABCDEF".toUTF8.toList

private def prMem : Memory :=
  let m := fdWriteBytesAt Memory.zero prNameSrc prHelloBytes
  let m := fdWriteBytesAt m prName16Src prTruncBytes
  let m := (List.range 24).foldl
    (fun m i => m.write8 (prGetBuf + UInt64.ofNat i) 0xAA) m
  m.write8 (prGetBuf - 1) 0x7E

def prSetup : ProcessTable :=
  let (t, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := prMem } } }
  t

def prCheck : Bool :=
  let t := prSetup
  let (_, rBadOpt) := t.applySyscall 1 (.prctl 999 0 0 0 0)
  let (_, rBadSig) := t.applySyscall 1 (.prctl prSetPdeathsig 65 0 0 0)
  let (tSig, rSig) := t.applySyscall 1 (.prctl prSetPdeathsig 64 0 0 0)
  let (_, rSigNull) := tSig.applySyscall 1 (.prctl prGetPdeathsig 0 0 0 0)
  let (tSigGet, rSigGet) := tSig.applySyscall 1
    (.prctl prGetPdeathsig prPdeathPtr 0 0 0)
  let (_, rDumpBad) := tSigGet.applySyscall 1 (.prctl prSetDumpable 2 0 0 0)
  let (tDump0, rDump0) := tSigGet.applySyscall 1 (.prctl prSetDumpable 0 0 0 0)
  let (_, rDumpGet0) := tDump0.applySyscall 1 (.prctl prGetDumpable 0 0 0 0)
  let (tDump1, rDump1) := tDump0.applySyscall 1 (.prctl prSetDumpable 1 0 0 0)
  let (_, rDumpGet1) := tDump1.applySyscall 1 (.prctl prGetDumpable 0 0 0 0)
  let (_, rNameSetNull) := tDump1.applySyscall 1 (.prctl prSetName 0 0 0 0)
  let (_, rNameGetNull) := tDump1.applySyscall 1 (.prctl prGetName 0 0 0 0)
  let (tName, rNameSet) := tDump1.applySyscall 1
    (.prctl prSetName prNameSrc 0 0 0)
  let (tNameGet, rNameGet) := tName.applySyscall 1
    (.prctl prGetName prGetBuf 0 0 0)
  let (tName16, rNameSet16) := tDump1.applySyscall 1
    (.prctl prSetName prName16Src 0 0 0)
  let (tName16Get, rNameGet16) := tName16.applySyscall 1
    (.prctl prGetName prGetBuf 0 0 0)
  let (_, rNnpGet0) := tDump1.applySyscall 1 (.prctl prGetNoNewPrivs 0 0 0 0)
  let (_, rNnpSet0) := tDump1.applySyscall 1 (.prctl prSetNoNewPrivs 0 0 0 0)
  let (tNnp, rNnpSet1) := tDump1.applySyscall 1 (.prctl prSetNoNewPrivs 1 0 0 0)
  let (_, rNnpGet1) := tNnp.applySyscall 1 (.prctl prGetNoNewPrivs 0 0 0 0)
  let (_, rNnpSet2) := tNnp.applySyscall 1 (.prctl prSetNoNewPrivs 2 0 0 0)
  let (_, rNnpAgain) := tNnp.applySyscall 1 (.prctl prSetNoNewPrivs 1 0 0 0)
  match tSigGet.find? 1, tNameGet.find? 1, tName16Get.find? 1, tNnp.find? 1 with
  | some pSig, some pName, some pName16, some pNnp =>
      let mSig := pSig.machine.cpu.mem
      let mName := pName.machine.cpu.mem
      let mName16 := pName16.machine.cpu.mem
      rBadOpt == errnoValue einval &&
      rBadSig == errnoValue einval &&
      rSig == 0 && pSig.pdeathsig == 64 &&
      rSigNull == errnoValue efault && rSigGet == 0 &&
      mSig.read32 prPdeathPtr == 64 &&
      rDumpBad == errnoValue einval &&
      rDump0 == 0 && rDumpGet0 == 0 &&
      rDump1 == 0 && rDumpGet1 == 1 &&
      rNameSetNull == errnoValue efault && rNameGetNull == errnoValue efault &&
      rNameSet == 0 && pName.comm == prNameHello &&
      rNameGet == 0 &&
      fdReadBytesAt mName prGetBuf 16 == prNameHello &&
      mName.read8 (prGetBuf - 1) == 0x7E &&
      mName.read8 (prGetBuf + 16) == 0xAA &&
      mName.read8 (prGetBuf + 23) == 0xAA &&
      rNameSet16 == 0 && pName16.comm == prNameTrunc &&
      rNameGet16 == 0 &&
      fdReadBytesAt mName16 prGetBuf 16 == prNameTrunc &&
      rNnpGet0 == 0 && rNnpSet0 == errnoValue einval &&
      rNnpSet1 == 0 && pNnp.noNewPrivs == 1 &&
      rNnpGet1 == 1 && rNnpSet2 == errnoValue einval &&
      rNnpAgain == 0
  | _, _, _, _ => false

theorem prctl_semantics : prCheck = true := by
  native_decide
