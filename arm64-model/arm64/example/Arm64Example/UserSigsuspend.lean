-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! rt_sigsuspend(133): validation, temporary mask replacement (excluding
    SIGKILL/SIGSTOP), immediate pending-signal handler frame capture, saved
    old-mask restoration through rt_sigreturn, and EINTR return semantics. -/

def suspDecodeState (nr a0 a1 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1 }

def suspConstCheck : Bool :=
  sysRtSigsuspend == 133 &&
  decodeSyscall (suspDecodeState 133 0x7050 8) == .rtSigsuspend 0x7050 8

theorem rt_sigsuspend_constants_and_decode : suspConstCheck = true := by
  native_decide

def suspMem : Memory :=
  let m := Memory.zero
  -- rt_sigaction struct: handler 0x400200, flags/restorer/mask zero.
  let m := m.write64 0x7000 0x400200
  -- Old blocked mask: SIGALRM | SIGUSR1.
  let m := m.write64 0x7040 (sigBit sigAlrm ||| sigBit sigUsr1)
  m

def suspSetup : ProcessTable :=
  let (t1, _) := ({} : ProcessTable).spawn
    { machine := { cpu := { pc := 0x400100, sp := 0x80000, mem := suspMem } } }
  t1

def suspCheck : Bool :=
  let t := suspSetup
  let (_, rNull) := t.applySyscall 1 (.rtSigsuspend 0 8)
  let (_, rBadSize) := t.applySyscall 1 (.rtSigsuspend 0x7050 4)
  let (tAct, rAct) := t.applySyscall 1
    (.rtSigaction (UInt64.ofNat sigAlrm) 0x7000 0)
  let (tBlock, rBlock) := tAct.applySyscall 1
    (.rtSigprocmask 0 0x7040 0)
  let (tKill, rKill) := tBlock.applySyscall 1
    (.kill 1 (UInt64.ofNat sigAlrm))
  -- Suspending with a mask that still blocks SIGALRM leaves state pending.
  let (tBlocked, rBlocked) := tKill.applySyscall 1 (.rtSigsuspend 0x7040 8)
  -- Suspending with empty mask delivers pending SIGALRM and returns EINTR.
  let (tSusp, rSusp) := tKill.applySyscall 1 (.rtSigsuspend 0x7050 8)
  let (tRet, rRet) := tSusp.applySyscall 1 .rtSigreturn
  match tSusp.find? 1, tRet.find? 1 with
  | some pSusp, some pRet =>
      let m := pSusp.machine.cpu.mem
      let oldMask := sigBit sigAlrm ||| sigBit sigUsr1
      rNull == errnoValue efault && rBadSize == errnoValue einval &&
      rAct == 0 && rBlock == 0 && rKill == 0 &&
      rBlocked == errnoValue eintr &&
      ((tBlocked.find? 1).map (fun q => q.signals.pending) == some (sigBit sigAlrm)) &&
      ((tBlocked.find? 1).map (fun q => q.signals.blocked) == some oldMask) &&
      rSusp == errnoValue eintr &&
      pSusp.machine.cpu.pc == 0x400200 &&
      pSusp.machine.cpu.sp == 0x7FFE0 &&
      pSusp.signals.blocked == sigBit sigAlrm &&
      pSusp.signals.pending == 0 &&
      m.read64 0x7FFF8 == oldMask &&
      rRet == 0 &&
      pRet.machine.cpu.pc == 0x400100 &&
      pRet.machine.cpu.sp == 0x80000 &&
      pRet.signals.blocked == oldMask
  | _, _ => false

theorem rt_sigsuspend_mask_swap_frame_and_restore : suspCheck = true := by
  native_decide
