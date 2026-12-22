-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! Linux AArch64 syscall ABI extension: getgid/getegid, set_tid_address
    (thread clear-child-tid pointer and exit-time clearing), deterministic
    getrandom, and readv/writev iovec validation. -/

def abiDecodeState (nr : UInt64) (a0 a1 a2 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2 }

theorem abi_syscall_numbers_and_decode :
    sysReadv = 65 ∧ sysWritev = 66 ∧
    sysSetTidAddress = 96 ∧
    sysGetgid = 176 ∧ sysGetegid = 177 ∧
    sysGetrandom = 278 ∧
    iovMaxCount = 1024 ∧ iovSizeBytes = 16 ∧
    grndValidFlagsMask = 7 ∧
    getrandomByteStep = 73 ∧ getrandomByteSeed = 90 ∧
    decodeSyscall (abiDecodeState 65 3 0x6000 2) = .readv 3 0x6000 2 ∧
    decodeSyscall (abiDecodeState 66 1 0x6100 2) = .writev 1 0x6100 2 ∧
    decodeSyscall (abiDecodeState 96 0x7000 0 0) = .setTidAddress 0x7000 ∧
    decodeSyscall (abiDecodeState 176 0 0 0) = .getgid ∧
    decodeSyscall (abiDecodeState 177 0 0 0) = .getegid ∧
    decodeSyscall (abiDecodeState 278 0x8000 16 0) = .getrandom 0x8000 16 0 ∧
    getrandomByte 0 = 0x5A ∧ getrandomByte 1 = 0xA3 ∧ getrandomByte 2 = 0xEC := by
  decide +kernel

theorem abi_getgid_getegid :
    let p : Process := { pid := 5, tid := 7 }
    (p.applySyscall .getgid).2 = 0 ∧
    (p.applySyscall .getegid).2 = 0 := by
  decide +kernel

def abiTidProcess : Process :=
  { pid := 5, tid := 7, machine := { cpu := { mem := Memory.zero } } }

theorem abi_set_tid_address_and_exit_clear :
    let (p1, r1) := abiTidProcess.applySyscall (.setTidAddress 0x7000)
    let (p2, r0) := p1.applySyscall (.setTidAddress 0)
    let p3 := p1.exitThread 7 9
    r1 = 7 ∧ p1.clearTid = some 0x7000 ∧
    r0 = 7 ∧ p2.clearTid = none ∧
    p3.clearTid = none ∧ p3.exitCode = some 9 ∧
    p3.machine.cpu.mem.read32 0x7000 = 0 := by
  decide +kernel

theorem abi_getrandom_pattern_and_validation :
    let p0 : Process := { machine := { cpu := { mem := Memory.zero } } }
    let (p1, r1) := p0.applySyscall (.getrandom 0x8000 8 0)
    let (pBad, rBad) := p0.applySyscall (.getrandom 0x8000 8 8)
    let (_, rZero) := p0.applySyscall (.getrandom 0x8000 0 0)
    let m := p1.machine.cpu.mem
    r1 = 8 ∧
    m.read8 0x8000 = getrandomByte 0 ∧
    m.read8 0x8001 = getrandomByte 1 ∧
    m.read8 0x8007 = getrandomByte 7 ∧
    rBad = errnoValue einval ∧
    pBad.machine.cpu.mem.read8 0x8000 = 0 ∧
    rZero = 0 := by
  native_decide

def abiIovecMem : Memory :=
  let mem := Memory.zero
  let mem := mem.write64 0x6000 0x1000
  let mem := mem.write64 0x6008 5
  let mem := mem.write64 0x6010 0x2000
  mem.write64 0x6018 7

theorem abi_readv_writev_validation :
    let p : Process := { machine := { cpu := { mem := abiIovecMem } } }
    let (_, wOk) := p.applySyscall (.writev 1 0x6000 2)
    let (_, wBad) := p.applySyscall (.writev 1 0x6000 1025)
    let (_, rOk) := p.applySyscall (.readv 0 0x6000 2)
    let (_, rBad) := p.applySyscall (.readv 0 0x6000 1025)
    iovecTotalBytes abiIovecMem 0x6000 2 = some 12 ∧
    wOk = 12 ∧ wBad = errnoValue einval ∧
    rOk = 0 ∧ rBad = errnoValue einval ∧
    iovecTotalBytes abiIovecMem 0x6000 1025 = none := by
  decide +kernel
