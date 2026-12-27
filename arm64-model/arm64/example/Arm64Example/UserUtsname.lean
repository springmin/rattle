-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! sethostname(161)/setdomainname(162): dynamic UTS nodename/domainname
    updates observed through uname, 64-byte length limit, null-pointer and
    privilege validation while other utsname fields remain fixed. -/

def utsSetDecodeState (nr a0 a1 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1 }

def utsSetConstCheck : Bool :=
  sysSethostname == 161 && sysSetdomainname == 162 &&
  utsHostnameMaxLen == 64 &&
  decodeSyscall (utsSetDecodeState 161 0x6000 8) ==
    .sethostname 0x6000 8 &&
  decodeSyscall (utsSetDecodeState 162 0x6010 11) ==
    .setdomainname 0x6010 11

theorem sethostname_setdomainname_constants_and_decode :
    utsSetConstCheck = true := by
  native_decide

def utsPutCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

def utsSetMem : Memory :=
  let m := Memory.zero
  let m := utsPutCStr m 0x6000 "testhost"
  let m := utsPutCStr m 0x6010 "example.org"
  m

def utsSetSetup : ProcessTable :=
  let (t, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := utsSetMem } } }
  t

private def utsSetMemOf (t : ProcessTable) : Memory :=
  match t.find? 1 with
  | some p => p.machine.cpu.mem
  | none => Memory.zero

def utsSetCheck : Bool :=
  let t := utsSetSetup
  -- Default uname identity.
  let (tU0, rU0) := t.applySyscall 1 (.uname 0x7000)
  let m0 := utsSetMemOf tU0
  let defaultOk :=
    rU0 == 0 &&
    readCStringAt m0 (0x7000 + UInt64.ofNat utsNodenameOffset) == some "arm64-model" &&
    readCStringAt m0 (0x7000 + UInt64.ofNat utsDomainnameOffset) == some "(none)"
  -- Root updates hostname and domainname.
  let (tH, rH) := tU0.applySyscall 1 (.sethostname 0x6000 8)
  let (tD, rD) := tH.applySyscall 1 (.setdomainname 0x6010 11)
  let (tU1, rU1) := tD.applySyscall 1 (.uname 0x7000)
  let m1 := utsSetMemOf tU1
  let updateOk :=
    rH == 0 && rD == 0 && rU1 == 0 &&
    readCStringAt m1 (0x7000 + UInt64.ofNat utsSysnameOffset) == some "Linux" &&
    readCStringAt m1 (0x7000 + UInt64.ofNat utsNodenameOffset) == some "testhost" &&
    readCStringAt m1 (0x7000 + UInt64.ofNat utsReleaseOffset) ==
      some "6.18.0-arm64-model" &&
    readCStringAt m1 (0x7000 + UInt64.ofNat utsVersionOffset) ==
      some "#1 SMP PREEMPT arm64-model" &&
    readCStringAt m1 (0x7000 + UInt64.ofNat utsMachineOffset) ==
      some "aarch64" &&
    readCStringAt m1 (0x7000 + UInt64.ofNat utsDomainnameOffset) ==
      some "example.org"
  -- Validation: null data, overlong name, bad pid, non-root EPERM.
  let longPtr : UInt64 := 0x6040
  let tLong0 := { t with
    entries := t.entries.map (fun (e : UInt64 × Process) =>
      if e.1 == 1 then
        (e.1, { e.2 with machine := { e.2.machine with
          cpu := { e.2.machine.cpu with
            mem := (List.range 65).foldl (fun m i =>
              m.write8 (longPtr + UInt64.ofNat i) 97) e.2.machine.cpu.mem } } })
      else e) }
  let (tRoot, rRoot) := tLong0.applySyscall 1 (.setuid 0)
  let (_, rNullH) := tRoot.applySyscall 1 (.sethostname 0 4)
  let (_, rNullD) := tRoot.applySyscall 1 (.setdomainname 0 4)
  let (_, rLongH) := tRoot.applySyscall 1 (.sethostname longPtr 65)
  let (_, rLongD) := tRoot.applySyscall 1 (.setdomainname longPtr 65)
  let (_, rBadPid) := tRoot.applySyscall 99 (.sethostname 0x6000 8)
  let (tUser, _) := tRoot.applySyscall 1 (.setuid 1000)
  let (_, rUserH) := tUser.applySyscall 1 (.sethostname 0x6000 8)
  let (_, rUserD) := tUser.applySyscall 1 (.setdomainname 0x6010 11)
  let (tEmpty, rEmpty) := tRoot.applySyscall 1 (.sethostname 0 0)
  let (tUEmpty, _) := tEmpty.applySyscall 1 (.uname 0x7000)
  let emptyOk :=
    rEmpty == 0 &&
    readCStringAt (utsSetMemOf tUEmpty)
      (0x7000 + UInt64.ofNat utsNodenameOffset) == some ""
  defaultOk && updateOk && rRoot == 0 &&
  rNullH == errnoValue efault && rNullD == errnoValue efault &&
  rLongH == errnoValue einval && rLongD == errnoValue einval &&
  rBadPid == errnoValue esrch &&
  rUserH == errnoValue eperm && rUserD == errnoValue eperm && emptyOk

theorem sethostname_setdomainname_semantics : utsSetCheck = true := by
  native_decide
