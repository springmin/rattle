-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! Key management and file-handle core: add_key(217), request_key(218),
    keyctl(219), name_to_handle_at(264), open_by_handle_at(265) and
    adjtimex(171). -/

def khDecodeState (nr a0 a1 a2 a3 a4 a5 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3
      |>.set (x 4) a4
      |>.set (x 5) a5 }

def khDecode (nr a0 a1 a2 a3 a4 a5 : UInt64) : Syscall :=
  decodeSyscall (khDecodeState nr a0 a1 a2 a3 a4 a5)

def khConstCheck : Bool :=
  sysAddKey == 217 && sysRequestKey == 218 && sysKeyctl == 219 &&
  sysNameToHandleAt == 264 && sysOpenByHandleAt == 265 &&
  sysAdjtimex == 171 && keyMaxPayload == 32767 && keyctlUpdate == 2 &&
  keyctlRevoke == 3 && keyctlClear == 7 && keyctlLink == 8 &&
  keyctlUnlink == 9 && keyctlRead == 11 && enokey == 126 &&
  ekeyrevoked == 128 && nameToHandleSupportedFlagsMask == 0x1600 &&
  maxHandleSz == 128 && fileHandleType == 1 &&
  fileHandleRequiredSize == 8 && estale == 116 &&
  khDecode 171 0x4100 0 0 0 0 0 == .unknown 171 0x4100 0 0 0 0 0 &&
  khDecode 217 0x3000 0x3100 0x3600 3 5 0 ==
    .unknown 217 0x3000 0x3100 0x3600 3 5 0 &&
  khDecode 218 0x3000 0x3100 0 5 0 0 ==
    .unknown 218 0x3000 0x3100 0 5 0 0 &&
  khDecode 219 11 1 0x3800 16 0 0 ==
    .unknown 219 11 1 0x3800 16 0 0 &&
  khDecode 264 atFdcwd 0x3400 0x4000 0x4020 0 0 ==
    .unknown 264 atFdcwd 0x3400 0x4000 0x4020 0 0 &&
  khDecode 265 atFdcwd 0x4000 0 0 0 0 ==
    .unknown 265 atFdcwd 0x4000 0 0 0 0

theorem keys_handles_constants_and_decode : khConstCheck = true := by
  native_decide

def khPutCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

def khPayload (s : String) : List UInt8 := s.toUTF8.toList

def khMemory : Memory :=
  let m := khPutCStr Memory.zero 0x3000 "user"
  let m := khPutCStr m 0x3100 "mykey"
  let m := khPutCStr m 0x3200 "other"
  let m := khPutCStr m 0x3300 "callout"
  let m := khPutCStr m 0x3400 "keyfile"
  let m := khPutCStr m 0x3500 "missing"
  let m := fdWriteBytesAt m 0x3600 (khPayload "abc")
  let m := fdWriteBytesAt m 0x3700 (khPayload "xy")
  let m := (m.write32 0x4000 0).write32 0x4004 0
  let m := m.write64 0x4008 0
  let m := (m.write32 0x4020 0).write32 0x4100 0
  m

def khMem (t : ProcessTable) : Memory :=
  match t.find? 1 with
  | some p => p.machine.cpu.mem
  | none => Memory.zero

def khCheck : Bool :=
  let (t0, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := khMemory } } }
  let tFs := { t0 with filesystem := [("keyfile", [])] }
  let (tRoot, _) := ({} : ProcessTable).spawn
    { uid := 1000, euid := 1000, machine := { cpu := { mem := khMemory } } }
  -- add_key creation, duplicate update and errors.
  let (tKey1, rKey1) := tFs.applySyscall 1
    (.unknown sysAddKey 0x3000 0x3100 0x3600 3 5 0)
  let key1Ok := rKey1 == 1 &&
    (match tKey1.keys.find? (fun k => k.id == 1) with
     | some k => k.keyType == "user" && k.description == "mykey" &&
         k.payload == khPayload "abc" && k.keyring == 5 && !k.revoked
     | none => false)
  let (tKeyUpd, rKeyUpd) := tKey1.applySyscall 1
    (.unknown sysAddKey 0x3000 0x3100 0x3700 2 5 0)
  let keyUpdOk := rKeyUpd == 1 && tKeyUpd.keys.length == 1 &&
    (match tKeyUpd.keys.find? (fun k => k.id == 1) with
     | some k => k.payload == khPayload "xy"
     | none => false)
  let (tKey2, rKey2) := tKey1.applySyscall 1
    (.unknown sysAddKey 0x3000 0x3100 0x3700 2 6 0)
  let key2Ok := rKey2 == 2 && tKey2.keys.length == 2
  let (_, rAddNullType) := tFs.applySyscall 1
    (.unknown sysAddKey 0 0x3100 0x3600 3 5 0)
  let (_, rAddNullDesc) := tFs.applySyscall 1
    (.unknown sysAddKey 0x3000 0 0x3600 3 5 0)
  let (_, rAddEmpty) := tFs.applySyscall 1
    (.unknown sysAddKey 0x3900 0x3100 0x3600 3 5 0)
  let (_, rAddBig) := tFs.applySyscall 1
    (.unknown sysAddKey 0x3000 0x3100 0x3600 40000 5 0)
  let (_, rAddNullPayload) := tFs.applySyscall 1
    (.unknown sysAddKey 0x3000 0x3100 0 3 5 0)
  let addErrors := rAddNullType == errnoValue efault &&
    rAddNullDesc == errnoValue efault && rAddEmpty == errnoValue einval &&
    rAddBig == errnoValue einval && rAddNullPayload == errnoValue efault
  -- request_key.
  let (_, rReqFound) := tKey2.applySyscall 1
    (.unknown sysRequestKey 0x3000 0x3100 0x3300 5 0 0)
  let (_, rReqMissing) := tKey2.applySyscall 1
    (.unknown sysRequestKey 0x3000 0x3200 0 5 0 0)
  let (_, rReqNull) := tKey2.applySyscall 1
    (.unknown sysRequestKey 0 0x3100 0 5 0 0)
  let reqOk := rReqFound == 1 && rReqMissing == errnoValue enokey &&
    rReqNull == errnoValue efault
  -- keyctl update/read/link/unlink/revoke/clear/errors.
  let (_, rKcUpd) := tKey1.applySyscall 1
    (.unknown sysKeyctl keyctlUpdate 1 0x3600 3 0 0)
  let (_, rKcReadLen) := tKey1.applySyscall 1
    (.unknown sysKeyctl keyctlRead 1 0 0 0 0)
  let (tKcRead, rKcRead) := tKey1.applySyscall 1
    (.unknown sysKeyctl keyctlRead 1 0x3800 16 0 0)
  let mRead := khMem tKcRead
  let kcReadOk := rKcUpd == 0 && rKcReadLen == 3 && rKcRead == 3 &&
    mRead.read8 0x3800 == 97 && mRead.read8 0x3801 == 98 &&
    mRead.read8 0x3802 == 99
  let (_, rKcReadSmall) := tKey1.applySyscall 1
    (.unknown sysKeyctl keyctlRead 1 0x3800 2 0 0)
  let (tKcLink, rKcLink) := tKey1.applySyscall 1
    (.unknown sysKeyctl keyctlLink 1 7 0 0 0)
  let linkOk := rKcLink == 0 &&
    (match tKcLink.keys.find? (fun k => k.id == 1) with
     | some k => k.keyring == 7
     | none => false)
  let (_, rKcUnlinkBad) := tKcLink.applySyscall 1
    (.unknown sysKeyctl keyctlUnlink 1 6 0 0 0)
  let (tKcUnlink, rKcUnlink) := tKcLink.applySyscall 1
    (.unknown sysKeyctl keyctlUnlink 1 7 0 0 0)
  let unlinkOk := rKcUnlinkBad == errnoValue enokey && rKcUnlink == 0 &&
    (match tKcUnlink.keys.find? (fun k => k.id == 1) with
     | some k => k.keyring == 0
     | none => false)
  let (tKcRevoke, rKcRevoke) := tKey1.applySyscall 1
    (.unknown sysKeyctl keyctlRevoke 1 0 0 0 0)
  let revokeOk := rKcRevoke == 0 &&
    (match tKcRevoke.keys.find? (fun k => k.id == 1) with
     | some k => k.revoked
     | none => false)
  let (_, rKcUpdRevoked) := tKcRevoke.applySyscall 1
    (.unknown sysKeyctl keyctlUpdate 1 0x3600 3 0 0)
  let (_, rKcReadRevoked) := tKcRevoke.applySyscall 1
    (.unknown sysKeyctl keyctlRead 1 0x3800 16 0 0)
  let (_, rReqAfterRevoke) := tKcRevoke.applySyscall 1
    (.unknown sysKeyctl keyctlRevoke 99 0 0 0 0)
  let (tKcClear, rKcClear) := tKey2.applySyscall 1
    (.unknown sysKeyctl keyctlClear 6 0 0 0 0)
  let clearOk := rKcClear == 0 && tKcClear.keys.length == 1
  let (_, rKcClearAgain) := tKcClear.applySyscall 1
    (.unknown sysKeyctl keyctlClear 6 0 0 0 0)
  let (_, rKcBadOp) := tKey1.applySyscall 1
    (.unknown sysKeyctl 99 0 0 0 0 0)
  let kcErrors := rKcReadSmall == errnoValue erange &&
    rKcUpdRevoked == errnoValue ekeyrevoked &&
    rKcReadRevoked == errnoValue ekeyrevoked &&
    rReqAfterRevoke == errnoValue enokey &&
    rKcClearAgain == errnoValue enokey &&
    rKcBadOp == errnoValue eopnotsupp
  -- name_to_handle_at overflow probe then success and repeat.
  let (tH0, rH0) := tFs.applySyscall 1
    (.unknown sysNameToHandleAt atFdcwd 0x3400 0x4000 0x4020 0 0)
  let mH0 := khMem tH0
  let hOverflowOk := rH0 == errnoValue eoverflow &&
    (mH0.read32 0x4000).toNat == 8 && (mH0.read32 0x4020).toNat == 1
  let memH1 := (let m := khMem tH0
    m.write32 0x4000 8)
  let (tHBase, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := memH1 } } }
  let tHBase := { tHBase with filesystem := [("keyfile", [])] }
  let (tH1, rH1) := tHBase.applySyscall 1
    (.unknown sysNameToHandleAt atFdcwd 0x3400 0x4000 0x4020 0 0)
  let mH1 := khMem tH1
  let h1Ok := rH1 == 0 && (mH1.read32 0x4000).toNat == 8 &&
    (mH1.read32 0x4004).toNat == 1 && (mH1.read64 0x4008).toNat == 1 &&
    (mH1.read32 0x4020).toNat == 1 && tH1.handles == [(1, "keyfile")]
  let (tH2, rH2) := tH1.applySyscall 1
    (.unknown sysNameToHandleAt atFdcwd 0x3400 0x4000 0x4020 0 0)
  let h2Ok := rH2 == 0 && (khMem tH2).read64 0x4008 == 1 &&
    tH2.nextHandleId == 2
  let (_, rHBadFlags) := tHBase.applySyscall 1
    (.unknown sysNameToHandleAt atFdcwd 0x3400 0x4000 0x4020 1 0)
  let (_, rHMissing) := tHBase.applySyscall 1
    (.unknown sysNameToHandleAt atFdcwd 0x3500 0x4000 0x4020 0 0)
  let (_, rHNull) := tHBase.applySyscall 1
    (.unknown sysNameToHandleAt atFdcwd 0x3400 0 0x4020 0 0)
  let memHBig := memH1.write32 0x4000 129
  let (tHBig0, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := memHBig } } }
  let tHBig := { tHBig0 with filesystem := [("keyfile", [])] }
  let (_, rHBig) := tHBig.applySyscall 1
    (.unknown sysNameToHandleAt atFdcwd 0x3400 0x4000 0x4020 0 0)
  let hErrors := rHBadFlags == errnoValue einval &&
    rHMissing == errnoValue enoent && rHNull == errnoValue efault &&
    rHBig == errnoValue einval
  -- open_by_handle_at success, stale and validation errors.
  let (tOpen, rOpen) := tH1.applySyscall 1
    (.unknown sysOpenByHandleAt atFdcwd 0x4000 0 0 0 0)
  let openOk := rOpen == 3 &&
    (match tOpen.find? 1 with
     | some p => (p.fds.lookup 3).isSome
     | none => false)
  let memHFull := khMem tH1
  let (tStale0, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := memHFull } } }
  let tStale := { tStale0 with filesystem := [("keyfile", [])] }
  let (_, rOpenStale) := tStale.applySyscall 1
    (.unknown sysOpenByHandleAt atFdcwd 0x4000 0 0 0 0)
  let (_, rOpenBadMount) := tH1.applySyscall 1
    (.unknown sysOpenByHandleAt 99 0x4000 0 0 0 0)
  let (_, rOpenNull) := tH1.applySyscall 1
    (.unknown sysOpenByHandleAt atFdcwd 0 0 0 0 0)
  let openErrors := rOpenStale == errnoValue estale &&
    rOpenBadMount == errnoValue ebadf && rOpenNull == errnoValue efault
  -- adjtimex alias query and set/error.
  let (tAt, rAt) := tFs.applySyscall 1
    (.unknown sysAdjtimex 0x4100 0 0 0 0 0)
  let atQueryOk := rAt == 0 && tAt.timexModes == 0
  let memAtSet := (let m := khMemory.write32 0x4100 (adjOffset ||| adjStatus).toUInt32
    let m := m.write64 0x4108 777
    m.write32 0x4128 9)
  let (tAtSet0, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := memAtSet } } }
  let (tAtSet, rAtSet) := tAtSet0.applySyscall 1
    (.unknown sysAdjtimex 0x4100 0 0 0 0 0)
  let atSetOk := rAtSet == 0 && tAtSet.timexOffset == 777 &&
    tAtSet.timexStatus == 9
  let (_, rAtNull) := tFs.applySyscall 1
    (.unknown sysAdjtimex 0 0 0 0 0 0)
  let (tRootSet0, _) := ({} : ProcessTable).spawn
    { uid := 1000, euid := 1000, machine := { cpu := { mem := memAtSet } } }
  let (_, rAtPerm) := tRootSet0.applySyscall 1
    (.unknown sysAdjtimex 0x4100 0 0 0 0 0)
  let atErrors := rAtNull == errnoValue efault && rAtPerm == errnoValue eperm
  key1Ok && keyUpdOk && key2Ok && addErrors && reqOk && kcReadOk && linkOk &&
  unlinkOk && revokeOk && clearOk && kcErrors && hOverflowOk && h1Ok &&
  h2Ok && hErrors && openOk && openErrors && atQueryOk && atSetOk && atErrors

theorem keys_handles_core_semantics : khCheck = true := by
  native_decide
