-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! close_range(436): range closing, CLOSE_RANGE_CLOEXEC/UNSHARE,
    u32 argument truncation and validation. -/

def crDecodeState (nr a0 a1 a2 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2 }

def crConstCheck : Bool :=
  sysCloseRange == 436 && closeRangeUnshare == 2 &&
  closeRangeCloexec == 4 && closeRangeSupportedFlagsMask == 6 &&
  decodeSyscall (crDecodeState 436 3 5 0) == .closeRange 3 5 0 &&
  decodeSyscall (crDecodeState 436 10 12 4) == .closeRange 10 12 4

theorem close_range_constants_and_decode : crConstCheck = true := by
  native_decide

private def crFds : FdTable :=
  [(0, { kind := .stdin }),
   (1, { kind := .stdout }),
   (2, { kind := .stderr }),
   (3, { kind := .pipeRead 1 }),
   (4, { kind := .pipeWrite 1 }),
   (5, { kind := .file 7 }),
   (6, { kind := .file 8 })]

def crSetup : ProcessTable :=
  let (t, _) := ({} : ProcessTable).spawn
    { fds := crFds }
  t

def crCheck : Bool :=
  let t := crSetup
  let (tClose, rClose) := t.applySyscall 1 (.closeRange 3 5 0)
  let (_, rBadOrder) := t.applySyscall 1 (.closeRange 5 3 0)
  let (_, rBadFlags) := t.applySyscall 1 (.closeRange 3 3 8)
  let (tClo, rClo) := t.applySyscall 1 (.closeRange 3 4 4)
  let (tBoth, rBoth) := t.applySyscall 1 (.closeRange 3 4 6)
  let (tUnshare, rUnshare) := t.applySyscall 1 (.closeRange 3 4 2)
  let (tTrunc, rTrunc) := t.applySyscall 1
    (.closeRange 0x100000003 0x100000004 0)
  let (tTail, rTail) := t.applySyscall 1
    (.closeRange 3 0xFFFFFFFFFFFFFFFF 0)
  match tClose.find? 1, tClo.find? 1, tBoth.find? 1, tUnshare.find? 1,
        tTrunc.find? 1, tTail.find? 1 with
  | some pClose, some pClo, some pBoth, some pUn,
        some pTrunc, some pTail =>
      rClose == 0 &&
      pClose.fds.has 0 && pClose.fds.has 1 && pClose.fds.has 2 &&
      !pClose.fds.has 3 && !pClose.fds.has 4 && !pClose.fds.has 5 &&
      pClose.fds.has 6 &&
      rBadOrder == errnoValue einval && rBadFlags == errnoValue einval &&
      rClo == 0 && pClo.fds.has 3 && pClo.fds.has 4 &&
      ((pClo.fds.lookup 3).map (fun e => e.cloexec) == some true) &&
      ((pClo.fds.lookup 4).map (fun e => e.cloexec) == some true) &&
      ((pClo.fds.lookup 5).map (fun e => e.cloexec) == some false) &&
      rBoth == 0 && ((pBoth.fds.lookup 3).map (fun e => e.cloexec) == some true) &&
      rUnshare == 0 && !pUn.fds.has 3 && !pUn.fds.has 4 && pUn.fds.has 5 &&
      rTrunc == 0 && !pTrunc.fds.has 3 && !pTrunc.fds.has 4 &&
      pTrunc.fds.has 5 && pTrunc.fds.has 6 &&
      rTail == 0 && pTail.fds.has 0 && pTail.fds.has 1 && pTail.fds.has 2 &&
      !pTail.fds.has 3 && !pTail.fds.has 4 && !pTail.fds.has 5 &&
      !pTail.fds.has 6
  | _, _, _, _, _, _ => false

theorem close_range_semantics : crCheck = true := by
  native_decide
