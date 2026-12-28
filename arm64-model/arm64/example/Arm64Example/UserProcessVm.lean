-- SPDX-License-Identifier: Apache-2.0
import Arm64User

open Arm64 Arm64User.Linux Arm64User.Machine

/-! process_vm_readv(270)/process_vm_writev(271): cross-process iovec
    gather/scatter, min(local,remote) length truncation, self and child
    process memory access, flags/target/iov-count validation. -/

def pvmDecodeState (nr a0 a1 a2 a3 a4 a5 : UInt64) : State :=
  { regs := RegFile.zero
      |>.set (x 8) nr
      |>.set (x 0) a0
      |>.set (x 1) a1
      |>.set (x 2) a2
      |>.set (x 3) a3
      |>.set (x 4) a4
      |>.set (x 5) a5 }

def pvmConstCheck : Bool :=
  sysProcessVmReadv == 270 && sysProcessVmWritev == 271 &&
  decodeSyscall (pvmDecodeState 270 1 0x6100 1 0x6120 1 0) ==
    .processVmReadv 1 0x6100 1 0x6120 1 0 &&
  decodeSyscall (pvmDecodeState 271 2 0x6100 1 0x6120 1 0) ==
    .processVmWritev 2 0x6100 1 0x6120 1 0

theorem process_vm_constants_and_decode : pvmConstCheck = true := by
  native_decide

def pvmPutIov (m : Memory) (addr base len : UInt64) : Memory :=
  (m.write64 addr base).write64 (addr + 8) len

def pvmBaseMem : Memory :=
  let m := fdWriteBytesAt Memory.zero 0x6000 [11, 12, 13, 14, 15]
  let m := pvmPutIov m 0x6100 0x6000 5
  let m := pvmPutIov m 0x6110 0x6200 5
  let m := pvmPutIov m 0x6130 0x6300 3
  let m := pvmPutIov m 0x6140 0x6400 5
  m

def pvmChildMem : Memory :=
  let m := fdWriteBytesAt Memory.zero 0x7000 [21, 22, 23, 24, 25]
  let m := pvmPutIov m 0x6120 0x7000 5
  m

def pvmSetup : ProcessTable :=
  let base : ProcessTable := {}
  let (t1, _) := base.spawn { machine := { cpu := { mem := pvmBaseMem } } }
  let (t2, _) := t1.spawn { machine := { cpu := { mem := pvmChildMem } } }
  t2

private def pvmMemOf (t : ProcessTable) (pid : UInt64) : Memory :=
  match t.find? pid with
  | some p => p.machine.cpu.mem
  | none => Memory.zero

private def pvmBytesOf (t : ProcessTable) (pid : UInt64) (addr : UInt64)
    (n : Nat) : List UInt8 :=
  (List.range n).map (fun i => (pvmMemOf t pid).read8 (addr + UInt64.ofNat i))

def pvmCheck : Bool :=
  let t := pvmSetup
  -- Write local pid1 bytes [11..15] into target pid2 at 0x7000.
  let (t1, rWrite) := t.applySyscall 1
    (.processVmWritev 2 0x6100 1 0x6120 1 0)
  let childData := pvmBytesOf t1 2 0x7000 5
  let localUnchanged := pvmBytesOf t1 1 0x6000 5 == [11, 12, 13, 14, 15]
  -- Read target pid2 bytes into local pid1 buffer 0x6200.
  let (t2, rRead) := t1.applySyscall 1
    (.processVmReadv 2 0x6110 1 0x6120 1 0)
  let localCopy := pvmBytesOf t2 1 0x6200 5
  -- Partial read: local iov length 3 vs remote length 5 returns 3.
  let (t3, rPartial) := t2.applySyscall 1
    (.processVmReadv 2 0x6130 1 0x6120 1 0)
  let partialCopy := pvmBytesOf t3 1 0x6300 3
  let partialTail := pvmBytesOf t3 1 0x6303 2
  -- Self readv: pid1 reads its own 0x6000 into 0x6200.
  let (t4, rSelfRead) := t3.applySyscall 1
    (.processVmReadv 1 0x6110 1 0x6100 1 0)
  let selfCopy := pvmBytesOf t4 1 0x6200 5
  -- Self writev: pid1 writes 0x6000 into its own 0x6400.
  let (t5, rSelfWrite) := t3.applySyscall 1
    (.processVmWritev 1 0x6100 1 0x6140 1 0)
  let selfWritten := pvmBytesOf t5 1 0x6400 5
  -- Error paths.
  let (_, rFlagsR) := t.applySyscall 1
    (.processVmReadv 2 0x6100 1 0x6120 1 1)
  let (_, rFlagsW) := t.applySyscall 1
    (.processVmWritev 2 0x6100 1 0x6120 1 1)
  let (_, rMissingR) := t.applySyscall 1
    (.processVmReadv 999 0x6100 1 0x6120 1 0)
  let (_, rMissingW) := t.applySyscall 1
    (.processVmWritev 999 0x6100 1 0x6120 1 0)
  let (_, rIovMax) := t.applySyscall 1
    (.processVmReadv 2 0x6100 1025 0x6120 1 0)
  let (_, rBadCaller) := t.applySyscall 99
    (.processVmReadv 1 0x6100 1 0x6120 1 0)
  rWrite == 5 && childData == [11, 12, 13, 14, 15] && localUnchanged &&
  rRead == 5 && localCopy == [11, 12, 13, 14, 15] &&
  rPartial == 3 && partialCopy == [11, 12, 13] && partialTail == [0, 0] &&
  rSelfRead == 5 && selfCopy == [11, 12, 13, 14, 15] &&
  rSelfWrite == 5 && selfWritten == [11, 12, 13, 14, 15] &&
  rFlagsR == errnoValue einval && rFlagsW == errnoValue einval &&
  rMissingR == errnoValue esrch && rMissingW == errnoValue esrch &&
  rIovMax == errnoValue einval && rBadCaller == errnoValue esrch

theorem process_vm_readv_writev_semantics : pvmCheck = true := by
  native_decide
