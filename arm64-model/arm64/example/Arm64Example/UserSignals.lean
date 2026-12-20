-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

def sigactionTraceImage : Memory :=
  let mem := Memory.zero
  -- new action at 0x6000: handler=0x5000, flags=SA_ONSTACK, restorer=0x5100, mask=sigBit 2
  let mem := mem.write64 0x6000 0x5000
  let mem := mem.write64 0x6008 saOnStack
  let mem := mem.write64 0x6010 0x5100
  let mem := mem.write64 0x6018 (sigBit 2)
  -- second action at 0x6040: handler=0x5200, flags=0, restorer=0, mask=sigBit 3
  let mem := mem.write64 0x6040 0x5200
  let mem := mem.write64 0x6048 0
  let mem := mem.write64 0x6050 0
  let mem := mem.write64 0x6058 (sigBit 3)
  -- alternate stack at 0x6200: sp=0x70000000, flags=0, size=0x1000
  let mem := mem.write64 0x6200 0x70000000
  let mem := mem.write32 0x6208 0
  let mem := mem.write64 0x6210 0x1000
  -- disabled alternate stack at 0x6400
  let mem := mem.write64 0x6400 0
  let mem := mem.write32 0x6408 ssDisable.toUInt32
  mem.write64 0x6410 0

def sigactionProcess : Process :=
  { machine := { cpu := { pc := 0x400100, sp := 0x7FFF_F000, mem := sigactionTraceImage } } }

def sigactionInstalled :=
  let (p1, _) := sigactionProcess.applySyscall (.sigaltstack 0x6200 0)
  (p1.applySyscall (.rtSigaction (UInt64.ofNat sigTerm) 0x6000 0)).1

theorem rt_sigaction_installs_action :
    (sigactionProcess.applySyscall (.rtSigaction (UInt64.ofNat sigTerm) 0x6000 0)).2 = 0 ∧
    (sigactionInstalled.sigactionFor sigTerm).handler = 0x5000 ∧
    (sigactionInstalled.sigactionFor sigTerm).flags = saOnStack ∧
    (sigactionInstalled.sigactionFor sigTerm).restorer = 0x5100 ∧
    (sigactionInstalled.sigactionFor sigTerm).mask = sigBit 2 := by
  native_decide

def sigactionOldactCheck : Bool :=
  let (p1, r1) := sigactionProcess.applySyscall (.rtSigaction (UInt64.ofNat sigTerm) 0x6000 0)
  let (p2, r2) := p1.applySyscall (.rtSigaction (UInt64.ofNat sigTerm) 0x6040 0x6100)
  let mem := p2.machine.cpu.mem
  r1 == 0 && r2 == 0 &&
  mem.read64 0x6100 == 0x5000 &&
  mem.read64 0x6108 == saOnStack &&
  mem.read64 0x6110 == 0x5100 &&
  mem.read64 0x6118 == sigBit 2 &&
  (p2.sigactionFor sigTerm).handler == 0x5200 &&
  (p2.sigactionFor sigTerm).flags == 0 &&
  (p2.sigactionFor sigTerm).mask == sigBit 3

theorem rt_sigaction_reads_oldact : sigactionOldactCheck = true := by
  native_decide

def sigactionInvalidCheck : Bool :=
  let (_, r0) := sigactionProcess.applySyscall (.rtSigaction 0 0x6000 0)
  let (_, r64) := sigactionProcess.applySyscall (.rtSigaction 64 0x6000 0)
  r0 == errnoValue einval && r64 == errnoValue einval

theorem rt_sigaction_invalid_signo : sigactionInvalidCheck = true := by
  native_decide

def sigaltstackAfter :=
  (sigactionProcess.applySyscall (.sigaltstack 0x6200 0x6300)).1

theorem sigaltstack_install :
    sigaltstackAfter.altStack.sp = 0x70000000 ∧
    sigaltstackAfter.altStack.size = 0x1000 ∧
    sigaltstackAfter.altStack.flags = 0 ∧
    sigaltstackAfter.machine.cpu.mem.read64 0x6300 = 0 ∧
    sigaltstackAfter.machine.cpu.mem.read64 0x6310 = 0 := by
  native_decide

def sigaltstackQueryCheck : Bool :=
  let (p1, r1) := sigactionProcess.applySyscall (.sigaltstack 0x6200 0x6300)
  let (p2, r2) := p1.applySyscall (.sigaltstack 0 0x6320)
  r1 == 0 && r2 == 0 &&
  p2.machine.cpu.mem.read64 0x6320 == 0x70000000 &&
  p2.machine.cpu.mem.read32 0x6328 == 0 &&
  p2.machine.cpu.mem.read64 0x6330 == 0x1000

theorem sigaltstack_query_old : sigaltstackQueryCheck = true := by
  native_decide

def sigaltstackDisableCheck : Bool :=
  let (p1, _) := sigactionProcess.applySyscall (.sigaltstack 0x6200 0)
  let (p2, r) := p1.applySyscall (.sigaltstack 0x6400 0)
  r == 0 && p2.altStack.sp == 0 && p2.altStack.size == 0

theorem sigaltstack_disable_clears : sigaltstackDisableCheck = true := by
  native_decide

def onStackDeliveryProcess : Process :=
  let p := sigactionInstalled.raiseSignal sigTerm
  p

def onStackDeliveryResult := onStackDeliveryProcess.deliverSignalToHandler

def onStackDeliveryCheck : Bool :=
  match onStackDeliveryResult with
  | none => false
  | some (frame, p2) =>
      let frameAddr := p2.machine.cpu.sp
      let memFrame := SignalFrame.readFromMemory p2.machine.cpu.mem frameAddr
      p2.machine.cpu.pc == 0x5000 &&
      frameAddr == 0x70000FE0 &&
      frame.savedPc == 0x400100 &&
      frame.savedSp == 0x7FFF_F000 &&
      memFrame.signo == sigTerm &&
      memFrame.savedPc == 0x400100 &&
      memFrame.savedSp == 0x7FFF_F000 &&
      (p2.signals.blocked &&& sigBit sigTerm) != 0 &&
      (p2.signals.blocked &&& sigBit 2) != 0 &&
      let p3 := p2.returnFromSignalHandler frameAddr
      p3.machine.cpu.pc == 0x400100 &&
      p3.machine.cpu.sp == 0x7FFF_F000 &&
      p3.signals.blocked == (sigactionInstalled.raiseSignal sigTerm).signals.blocked

theorem signal_delivery_uses_altstack :
    onStackDeliveryCheck = true := by
  native_decide

def ignoredActionCheck : Bool :=
  let mem := sigactionProcess.machine.cpu.mem.write64 0x6500 sigIgn
  let p0 := { sigactionProcess with machine := { sigactionProcess.machine with
    cpu := { sigactionProcess.machine.cpu with mem := mem } } }
  let (p1, _) := p0.applySyscall (.rtSigaction (UInt64.ofNat sigTerm) 0x6500 0)
  (p1.raiseSignal sigTerm).deliverSignalToHandler.isNone

theorem sig_ign_not_delivered : ignoredActionCheck = true := by
  native_decide

def sigaltstackDecodeState : State :=
  { regs := RegFile.zero.set (x 8) 132 |>.set (x 0) 0x6200 |>.set (x 1) 0x6300 }

theorem decode_sigaltstack :
    decodeSyscall sigaltstackDecodeState = .sigaltstack 0x6200 0x6300 := by
  decide +kernel

#eval (match onStackDeliveryResult with | some (_, p) => p.machine.cpu.sp | none => 0)
