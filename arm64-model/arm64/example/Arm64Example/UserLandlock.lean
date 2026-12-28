-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! Landlock core ABI: create_ruleset version/errata/attr validation,
    ruleset fd creation, add_rule path_beneath validation and restrict_self
    with no_new_privs requirement and domain tracking. -/

def llDecodeState (nr a0 a1 a2 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2 }

def llConstCheck : Bool :=
  sysLandlockCreateRuleset == 444 && sysLandlockAddRule == 445 &&
  sysLandlockRestrictSelf == 446 && landlockAbiVersion == 1 &&
  landlockRulePathBeneath == 1 && enomsg == 42 && ebadfd == 77 &&
  decodeSyscall (llDecodeState 444 0x6100 16 0) ==
    .landlockCreateRuleset 0x6100 16 0 &&
  decodeSyscall (llDecodeState 445 4 1 0x6200) ==
    .landlockAddRule 4 1 0x6200 0 &&
  decodeSyscall (llDecodeState 446 4 0 0) ==
    .landlockRestrictSelf 4 0

theorem landlock_constants_and_decode : llConstCheck = true := by
  native_decide

def llPutCStr (m : Memory) (addr : UInt64) (s : String) : Memory :=
  let bytes := s.toUTF8.toList
  (fdWriteBytesAt m addr bytes).write8 (addr + UInt64.ofNat bytes.length) 0

def llSetup : ProcessTable :=
  let m := llPutCStr Memory.zero 0x6000 "llfile"
  let m := (m.write64 0x6100 0x7FFF).write64 0x6108 0
  let m := (m.write64 0x6200 2).write32 0x6208 3
  let m := (m.write64 0x6210 0).write32 0x6218 3
  let m := (m.write64 0x6220 0x8000).write32 0x6228 3
  let m := (m.write64 0x6230 2).write32 0x6238 99
  let m := (m.write64 0x6240 2).write32 0x6248 4
  let m := (m.write64 0x6250 0).write64 0x6258 0
  let m := (m.write64 0x6260 0x8000).write64 0x6268 0
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { mem := m } } }
  let (t2, _) := t1.applySyscall 1
    (.openat atFdcwd 0x6000 (oCreat ||| oRdwr) 420)
  t2

def llCheck : Bool :=
  let t := llSetup
  let (_, rVer) := t.applySyscall 1 (.landlockCreateRuleset 0 0 1)
  let (_, rErr) := t.applySyscall 1 (.landlockCreateRuleset 0 0 2)
  let (_, rVerBad) := t.applySyscall 1 (.landlockCreateRuleset 0x6100 0 1)
  let (t1, rCreate) := t.applySyscall 1
    (.landlockCreateRuleset 0x6100 16 0)
  let fd := 4
  let (_, rNullAttr) := t.applySyscall 1 (.landlockCreateRuleset 0 8 0)
  let (_, rSmall) := t.applySyscall 1 (.landlockCreateRuleset 0x6100 4 0)
  let (_, rBig) := t.applySyscall 1 (.landlockCreateRuleset 0x6100 17 0)
  let (_, rEmpty) := t.applySyscall 1 (.landlockCreateRuleset 0x6250 16 0)
  let (_, rBadBits) := t.applySyscall 1 (.landlockCreateRuleset 0x6260 16 0)
  let (t2, rAdd) := t1.applySyscall 1
    (.landlockAddRule fd landlockRulePathBeneath 0x6200 0)
  let (_, rAddEmpty) := t1.applySyscall 1
    (.landlockAddRule fd landlockRulePathBeneath 0x6210 0)
  let (_, rAddBadBits) := t1.applySyscall 1
    (.landlockAddRule fd landlockRulePathBeneath 0x6220 0)
  let (_, rBadType) := t1.applySyscall 1
    (.landlockAddRule fd 2 0x6200 0)
  let (_, rBadFlags) := t1.applySyscall 1
    (.landlockAddRule fd landlockRulePathBeneath 0x6200 1)
  let (_, rNullOrigin) := t1.applySyscall 1
    (.landlockAddRule fd landlockRulePathBeneath 0 0)
  let (_, rBadParent) := t1.applySyscall 1
    (.landlockAddRule fd landlockRulePathBeneath 0x6230 0)
  let (_, rRulesetParent) := t1.applySyscall 1
    (.landlockAddRule fd landlockRulePathBeneath 0x6240 0)
  let (_, rBadRulesetFd) := t1.applySyscall 1
    (.landlockAddRule 3 landlockRulePathBeneath 0x6200 0)
  let (_, rRulesetFdMissing) := t1.applySyscall 1
    (.landlockAddRule 99 landlockRulePathBeneath 0x6200 0)
  let (_, rRestrictNoPriv) := t2.applySyscall 1
    (.landlockRestrictSelf fd 0)
  let (t3, rPrctl) := t2.applySyscall 1
    (.prctl prSetNoNewPrivs 1 0 0 0)
  let (t4, rRestrict) := t3.applySyscall 1
    (.landlockRestrictSelf fd 0)
  let rulesetOk :=
    match t4.rulesetFind? 1 with
    | some rs => rs.restricted && rs.handledFs == 0x7FFF &&
        rs.handledNet == 0 && rs.rules.length == 1
    | none => false
  let domainOk :=
    match t4.find? 1 with
    | some p => p.landlockDomains == 1 && p.noNewPrivs != 0
    | none => false
  let (_, rRestrictBadFlags) := t3.applySyscall 1
    (.landlockRestrictSelf fd 1)
  let (_, rRestrictBadFd) := t3.applySyscall 1
    (.landlockRestrictSelf 3 0)
  let (_, rRestrictMissing) := t3.applySyscall 1
    (.landlockRestrictSelf 99 0)
  let fdOk :=
    match (t1.find? 1).bind (fun p => p.fds.lookup fd) with
    | some e => match e.kind with
        | .ruleset id => id == 1
        | _ => false
    | none => false
  rVer == landlockAbiVersion && rErr == landlockErrataMask &&
  rVerBad == errnoValue einval &&
  rCreate == fd && fdOk &&
  rNullAttr == errnoValue efault && rSmall == errnoValue einval &&
  rBig == errnoValue e2big && rEmpty == errnoValue enomsg &&
  rBadBits == errnoValue einval &&
  rAdd == 0 && rAddEmpty == errnoValue enomsg &&
  rAddBadBits == errnoValue einval && rBadType == errnoValue einval &&
  rBadFlags == errnoValue einval && rNullOrigin == errnoValue efault &&
  rBadParent == errnoValue ebadf && rRulesetParent == errnoValue ebadfd &&
  rBadRulesetFd == errnoValue ebadfd &&
  rRulesetFdMissing == errnoValue ebadf &&
  rRestrictNoPriv == errnoValue eperm && rPrctl == 0 &&
  rRestrict == 0 && rulesetOk && domainOk &&
  rRestrictBadFlags == errnoValue einval &&
  rRestrictBadFd == errnoValue ebadfd &&
  rRestrictMissing == errnoValue ebadf

theorem landlock_core_semantics : llCheck = true := by
  native_decide
