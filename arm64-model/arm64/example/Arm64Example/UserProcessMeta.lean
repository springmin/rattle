-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! Process metadata core: ioprio_set(30)/ioprio_get(31) validation and
    process/pgrp/user priority updates, capget(90)/capset(91) capability
    word-format handling and permission checks, personality(92) query/update.
    Syscall constructors are at the Lean runtime tag limit, so these syscall
    numbers decode through `Syscall.unknown` and are dispatched by number. -/

def pmDecodeState (nr a0 a1 a2 a3 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3 }

def pmConstCheck : Bool :=
  sysIoprioSet == 30 && sysIoprioGet == 31 &&
  sysCapget == 90 && sysCapset == 91 && sysPersonality == 92 &&
  ioprioClassShift == 13 && ioprioClassMask == 7 &&
  ioprioPrioMask == 8191 && ioprioClassNone == 0 &&
  ioprioClassRt == 1 && ioprioClassBe == 2 && ioprioClassIdle == 3 &&
  ioprioWhoProcess == 1 && ioprioWhoPgrp == 2 && ioprioWhoUser == 3 &&
  ioprioLevelMask == 7 && ioprioDefault == 16388 &&
  capVersion1 == 0x19980330 && capVersion2 == 0x20071026 &&
  capVersion3 == 0x20080522 && capabilityFullMask == 0x1FFFFFFFFFF &&
  personalityGet == 0xFFFFFFFF && personalitySupportedMask == 0x0FFE00FF &&
  decodeSyscall (pmDecodeState 30 1 0 4 0) == .unknown 30 1 0 4 0 0 0 &&
  decodeSyscall (pmDecodeState 31 1 0 0 0) == .unknown 31 1 0 0 0 0 0 &&
  decodeSyscall (pmDecodeState 90 0x1000 0x2000 0 0) ==
    .unknown 90 0x1000 0x2000 0 0 0 0 &&
  decodeSyscall (pmDecodeState 91 0x1000 0x2000 0 0) ==
    .unknown 91 0x1000 0x2000 0 0 0 0 &&
  decodeSyscall (pmDecodeState 92 0 0 0 0) == .unknown 92 0 0 0 0 0 0

theorem process_meta_constants_and_decode : pmConstCheck = true := by
  native_decide

def pmMemory : Memory :=
  let m := Memory.zero
  -- capget header (version3, pid 0) and output data area
  let m := (m.write32 0x7000 capVersion3.toUInt32).write32 0x7004 0
  let m := (m.write32 0x7100 123).write32 0x7110 123
  -- invalid-version probe header
  let m := m.write32 0x7200 0
  -- oversized pid header
  let m := (m.write32 0x7300 capVersion3.toUInt32).write32 0x7304 0x80000000
  -- missing-target header
  let m := (m.write32 0x7308 capVersion3.toUInt32).write32 0x730C 42
  let m := (m.write32 0x7310 capVersion3.toUInt32).write32 0x7314 2
  -- version1 header
  let m := (m.write32 0x7400 capVersion1.toUInt32).write32 0x7404 0
  -- capset headers
  let m := (m.write32 0x7500 capVersion3.toUInt32).write32 0x7504 0
  let m := (m.write32 0x7510 capVersion3.toUInt32).write32 0x7514 0
  let m := (m.write32 0x7520 capVersion3.toUInt32).write32 0x7524 2
  let m := (m.write32 0x7530 999).write32 0x7534 0
  -- valid capability set: eff=1, perm=3, inh=1, high words 0
  let m := (m.write32 0x7600 1).write32 0x7604 3
  let m := m.write32 0x7608 1
  let m := (m.write32 0x7610 0).write32 0x7614 0
  let m := m.write32 0x7618 0
  -- invalid-eff subset: eff=1, perm=0
  let m := (m.write32 0x7620 1).write32 0x7624 0
  let m := m.write32 0x7628 0
  let m := (m.write32 0x7630 0).write32 0x7634 0
  let m := m.write32 0x7638 0
  -- invalid-perm subset: perm=4
  let m := (m.write32 0x7640 1).write32 0x7644 4
  let m := (m.write32 0x7648 0).write32 0x7650 0
  let m := (m.write32 0x7654 0).write32 0x7658 0
  -- invalid-inh subset: inh=8
  let m := (m.write32 0x7660 1).write32 0x7664 3
  let m := (m.write32 0x7668 8).write32 0x7670 0
  let m := (m.write32 0x7674 0).write32 0x7678 0
  -- unknown capability bit 41 in effective high word (bit 9 of upper 32)
  let m := (m.write32 0x7680 0).write32 0x7684 3
  let m := m.write32 0x7688 0
  let m := (m.write32 0x7690 512).write32 0x7694 0
  let m := m.write32 0x7698 0
  m

def pmCheck : Bool :=
  let (t0, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := pmMemory } } }
  -- ioprio_set/get on the current process.
  let (tIdle, rSetIdle) := t0.applySyscall 1
    (.unknown sysIoprioSet ioprioWhoProcess 0 24576 0 0 0)
  let idleOk := rSetIdle == 0 &&
    (match tIdle.find? 1 with
     | some p => p.ioPriority == 24576
     | none => false)
  let (_, rGetIdle) := tIdle.applySyscall 1
    (.unknown sysIoprioGet ioprioWhoProcess 0 0 0 0 0)
  let (tBe, rSetBe) := t0.applySyscall 1
    (.unknown sysIoprioSet ioprioWhoProcess 0 16399 0 0 0)
  let beOk := rSetBe == 0 && rGetIdle == 24576 &&
    (match tBe.find? 1 with
     | some p => p.ioPriority == 16399
     | none => false)
  let (tRt, rSetRt) := t0.applySyscall 1
    (.unknown sysIoprioSet ioprioWhoProcess 0 8199 0 0 0)
  let (_, rGetRt) := tRt.applySyscall 1
    (.unknown sysIoprioGet ioprioWhoProcess 0 0 0 0 0)
  let rtOk := rSetRt == 0 && rGetRt == 8199
  -- pgrp and user matches across current and child.
  let (tChild0, _) := t0.spawn { pgid := 1, uid := 0 }
  let (tChild, _) := tChild0.spawn { pgid := 1, uid := 7 }
  let (tGrp, rSetGrp) := tChild.applySyscall 1
    (.unknown sysIoprioSet ioprioWhoPgrp 1 16388 0 0 0)
  let grpOk := rSetGrp == 0 &&
    (match tGrp.find? 1, tGrp.find? 2 with
     | some a, some b => a.ioPriority == 16388 && b.ioPriority == 16388
     | _, _ => false) &&
    (match tGrp.find? 3 with
     | some c => c.ioPriority == ioprioDefault
     | none => false)
  let (tUser, rSetUser) := tChild.applySyscall 1
    (.unknown sysIoprioSet ioprioWhoUser 7 24576 0 0 0)
  let userOk := rSetUser == 0 &&
    (match tUser.find? 3 with
     | some c => c.ioPriority == 24576
     | none => false) &&
    (match tUser.find? 1 with
     | some a => a.ioPriority == ioprioDefault
     | none => false)
  let (_, rGetPresencePgrp) := tGrp.applySyscall 1
    (.unknown sysIoprioGet ioprioWhoPgrp 1 0 0 0 0)
  let (_, rGetPresenceUser) := tUser.applySyscall 1
    (.unknown sysIoprioGet ioprioWhoUser 7 0 0 0 0)
  let (_, rSetBadWhich) := t0.applySyscall 1
    (.unknown sysIoprioSet 4 0 0 0 0 0)
  let (_, rSetBadClass) := t0.applySyscall 1
    (.unknown sysIoprioSet ioprioWhoProcess 0 49152 0 0 0)
  let (_, rSetBadNone) := t0.applySyscall 1
    (.unknown sysIoprioSet ioprioWhoProcess 0 1 0 0 0)
  let (_, rSetBadIdle) := t0.applySyscall 1
    (.unknown sysIoprioSet ioprioWhoProcess 0 24577 0 0 0)
  let (_, rSetHighBits) := t0.applySyscall 1
    (.unknown sysIoprioSet ioprioWhoProcess 0 65536 0 0 0)
  let (_, rSetMissing) := t0.applySyscall 1
    (.unknown sysIoprioSet ioprioWhoProcess 99 16388 0 0 0)
  let (_, rGetMissing) := t0.applySyscall 1
    (.unknown sysIoprioGet ioprioWhoProcess 99 0 0 0 0)
  let (_, rGetBadWhich) := t0.applySyscall 1
    (.unknown sysIoprioGet 0 0 0 0 0 0)
  let ioprioErrors := rGetPresencePgrp == 16388 &&
    rGetPresenceUser == 24576 &&
    rSetBadWhich == errnoValue einval &&
    rSetBadClass == errnoValue einval &&
    rSetBadNone == errnoValue einval &&
    rSetBadIdle == errnoValue einval &&
    rSetHighBits == errnoValue einval &&
    rSetMissing == errnoValue esrch &&
    rGetMissing == errnoValue esrch &&
    rGetBadWhich == errnoValue einval
  -- capget version3 output and errors.
  let (tCapGet, rCapGet) := t0.applySyscall 1
    (.unknown sysCapget 0x7000 0x7100 0 0 0 0)
  let mCapGet := match tCapGet.find? 1 with
    | some p => p.machine.cpu.mem | none => Memory.zero
  let capGetOk := rCapGet == 0 &&
    (mCapGet.read32 0x7100).toNat == 0xFFFFFFFF &&
    (mCapGet.read32 0x7104).toNat == 0xFFFFFFFF &&
    (mCapGet.read32 0x7108).toNat == 0 &&
    (mCapGet.read32 0x710C).toNat == 511 &&
    (mCapGet.read32 0x7110).toNat == 511 &&
    (mCapGet.read32 0x7114).toNat == 0
  let (tCapV1, rCapV1) := t0.applySyscall 1
    (.unknown sysCapget 0x7400 0x7100 0 0 0 0)
  let mCapV1 := match tCapV1.find? 1 with
    | some p => p.machine.cpu.mem | none => Memory.zero
  let capV1Ok := rCapV1 == 0 &&
    (mCapV1.read32 0x7100).toNat == 0xFFFFFFFF &&
    (mCapV1.read32 0x7104).toNat == 0xFFFFFFFF &&
    (mCapV1.read32 0x7108).toNat == 0 &&
    (mCapV1.read32 0x7110).toNat == 123
  let (tCapVer, rCapVer) := t0.applySyscall 1
    (.unknown sysCapget 0x7200 0 0 0 0 0)
  let mCapVer := match tCapVer.find? 1 with
    | some p => p.machine.cpu.mem | none => Memory.zero
  let capVerOk := rCapVer == errnoValue einval &&
    (mCapVer.read32 0x7200).toNat == 537396514
  let (_, rCapNullHdr) := t0.applySyscall 1
    (.unknown sysCapget 0 0x7100 0 0 0 0)
  let (_, rCapNullData) := t0.applySyscall 1
    (.unknown sysCapget 0x7000 0 0 0 0 0)
  let (_, rCapBadPid) := t0.applySyscall 1
    (.unknown sysCapget 0x7300 0x7100 0 0 0 0)
  let (_, rCapMissingPid) := t0.applySyscall 1
    (.unknown sysCapget 0x7308 0x7100 0 0 0 0)
  let capGetErrors := rCapNullHdr == errnoValue efault &&
    rCapNullData == errnoValue efault &&
    rCapBadPid == errnoValue einval &&
    rCapMissingPid == errnoValue esrch
  -- capset success then get round-trip and permission/format failures.
  let (tCapSet, rCapSet) := t0.applySyscall 1
    (.unknown sysCapset 0x7500 0x7600 0 0 0 0)
  let capSetOk := rCapSet == 0 &&
    (match tCapSet.find? 1 with
     | some p => p.capEffective == 1 && p.capPermitted == 3 &&
         p.capInheritable == 1
     | none => false)
  let (tRound, rRound) := tCapSet.applySyscall 1
    (.unknown sysCapget 0x7000 0x7100 0 0 0 0)
  let mRound := match tRound.find? 1 with
    | some p => p.machine.cpu.mem | none => Memory.zero
  let capRoundOk := rRound == 0 &&
    (mRound.read32 0x7100).toNat == 1 &&
    (mRound.read32 0x7104).toNat == 3 &&
    (mRound.read32 0x7108).toNat == 1
  let (_, rCapSubsetEff) := t0.applySyscall 1
    (.unknown sysCapset 0x7500 0x7620 0 0 0 0)
  let (_, rCapSubsetPerm) := tCapSet.applySyscall 1
    (.unknown sysCapset 0x7500 0x7640 0 0 0 0)
  let (_, rCapSubsetInh) := tCapSet.applySyscall 1
    (.unknown sysCapset 0x7500 0x7660 0 0 0 0)
  let (_, rCapUnknownBit) := t0.applySyscall 1
    (.unknown sysCapset 0x7500 0x7680 0 0 0 0)
  let (_, rCapOtherPid) := t0.applySyscall 1
    (.unknown sysCapset 0x7520 0x7600 0 0 0 0)
  let (tCapSetVer, rCapSetVer) := t0.applySyscall 1
    (.unknown sysCapset 0x7530 0x7600 0 0 0 0)
  let mCapSetVer := match tCapSetVer.find? 1 with
    | some p => p.machine.cpu.mem | none => Memory.zero
  let capSetErrors := rCapSubsetEff == errnoValue eperm &&
    rCapSubsetPerm == errnoValue eperm &&
    rCapSubsetInh == errnoValue eperm &&
    rCapUnknownBit == errnoValue einval &&
    rCapOtherPid == errnoValue eperm &&
    rCapSetVer == errnoValue einval &&
    (mCapSetVer.read32 0x7530).toNat == 537396514
  let (_, rCapSetNullHdr) := t0.applySyscall 1
    (.unknown sysCapset 0 0x7600 0 0 0 0)
  let (_, rCapSetNullData) := t0.applySyscall 1
    (.unknown sysCapset 0x7500 0 0 0 0 0)
  let capSetNull := rCapSetNullHdr == errnoValue efault &&
    rCapSetNullData == errnoValue efault
  -- personality query/update/errors.
  let (_, rPersGet) := t0.applySyscall 1
    (.unknown sysPersonality personalityGet 0 0 0 0 0)
  let (tPers, rPers) := t0.applySyscall 1
    (.unknown sysPersonality 0x40000 0 0 0 0 0)
  let persSetOk := rPersGet == 0 && rPers == 0 &&
    (match tPers.find? 1 with
     | some p => p.personality == 0x40000
     | none => false)
  let (tPers2, rPers2) := tPers.applySyscall 1
    (.unknown sysPersonality 0x60000 0 0 0 0 0)
  let (_, rPersGet2) := tPers2.applySyscall 1
    (.unknown sysPersonality personalityGet 0 0 0 0 0)
  let persRoundOk := rPers2 == 0x40000 && rPersGet2 == 0x60000
  let (_, rPersBad) := t0.applySyscall 1
    (.unknown sysPersonality 0x10000000 0 0 0 0 0)
  let (_, rPersLowBad) := t0.applySyscall 1
    (.unknown sysPersonality 0x100 0 0 0 0 0)
  let persErrors := rPersBad == errnoValue einval &&
    rPersLowBad == errnoValue einval
  idleOk && beOk && rtOk && grpOk && userOk && ioprioErrors &&
  capGetOk && capV1Ok && capVerOk && capGetErrors && capSetOk &&
  capRoundOk && capSetErrors && capSetNull &&
  persSetOk && persRoundOk && persErrors

theorem process_meta_core_semantics : pmCheck = true := by
  native_decide
