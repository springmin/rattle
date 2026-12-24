-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! uname(160) and the Linux AArch64 `struct new_utsname` layout:
    six NUL-padded 65-byte fields (390 bytes total), deterministic
    Linux/aarch64 identity strings, NULL-pointer EFAULT and zero padding. -/

def utsDecodeState (nr a0 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0 }

def utsConstCheck : Bool :=
  sysUname == 160 && utsFieldSize == 65 &&
  utsSysnameOffset == 0 && utsNodenameOffset == 65 &&
  utsReleaseOffset == 130 && utsVersionOffset == 195 &&
  utsMachineOffset == 260 && utsDomainnameOffset == 325 &&
  utsStructSize == 390 &&
  utsSysname == "Linux" && utsNodename == "arm64-model" &&
  utsRelease == "6.18.0-arm64-model" &&
  utsVersion == "#1 SMP PREEMPT arm64-model" &&
  utsMachine == "aarch64" && utsDomainname == "(none)" &&
  decodeSyscall (utsDecodeState 160 0x6000) == .uname 0x6000

theorem uname_constants_and_decode : utsConstCheck = true := by
  native_decide

private def utsFieldBytes (s : String) : List UInt8 :=
  let bytes := s.toUTF8.toList
  bytes ++ List.replicate (utsFieldSize - bytes.length) 0

private def expectedUtsBytes : List UInt8 :=
  utsFieldBytes utsSysname ++ utsFieldBytes utsNodename ++
  utsFieldBytes utsRelease ++ utsFieldBytes utsVersion ++
  utsFieldBytes utsMachine ++ utsFieldBytes utsDomainname

private def utsBuf : UInt64 := 0x7000

private def utsInitialMemory : Memory :=
  let filled := (List.range utsStructSize).foldl
    (fun m i => m.write8 (utsBuf + UInt64.ofNat i) 0xAA) Memory.zero
  let filled := filled.write8 (utsBuf - 1) 0x7E
  filled.write8 (utsBuf + UInt64.ofNat utsStructSize) 0xE7

def utsSetup : ProcessTable :=
  let (t, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := utsInitialMemory } } }
  t

def unameCheck : Bool :=
  let t := utsSetup
  let (_, rBad) := t.applySyscall 1 (.uname 0)
  let (tGood, rGood) := t.applySyscall 1 (.uname utsBuf)
  match tGood.find? 1 with
  | some p =>
      let m := p.machine.cpu.mem
      rBad == errnoValue efault && rGood == 0 &&
      expectedUtsBytes.length == utsStructSize &&
      fdReadBytesAt m utsBuf utsStructSize == expectedUtsBytes &&
      m.read8 (utsBuf - 1) == 0x7E &&
      m.read8 (utsBuf + UInt64.ofNat utsStructSize) == 0xE7 &&
      readCStringAt m utsBuf == some "Linux" &&
      readCStringAt m (utsBuf + UInt64.ofNat utsNodenameOffset) ==
        some "arm64-model" &&
      readCStringAt m (utsBuf + UInt64.ofNat utsReleaseOffset) ==
        some "6.18.0-arm64-model" &&
      readCStringAt m (utsBuf + UInt64.ofNat utsVersionOffset) ==
        some "#1 SMP PREEMPT arm64-model" &&
      readCStringAt m (utsBuf + UInt64.ofNat utsMachineOffset) ==
        some "aarch64" &&
      readCStringAt m (utsBuf + UInt64.ofNat utsDomainnameOffset) ==
        some "(none)" &&
      -- Every byte in each field after its NUL terminator stays zero.
      fdReadBytesAt m (utsBuf + UInt64.ofNat utsMachineOffset) 8 ==
        let bytes := utsMachine.toUTF8.toList
        bytes ++ List.replicate (8 - bytes.length) 0
  | none => false

theorem uname_new_utsname_semantics : unameCheck = true := by
  native_decide
