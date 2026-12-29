-- SPDX-License-Identifier: Apache-2.0
import Arm64
import Arm64User.Linux.Abi
import Arm64User.Linux.Syscall

namespace Arm64User.Linux

/-- vDSO entry points modelled for the initial Linux user machine. -/
inductive VdsoFunction where
  | gettimeofday
  | clockGettime
  | getcpu
  | time
deriving DecidableEq, Repr, Inhabited

structure VdsoState where
  base : UInt64 := 0x7FFF_0000
  valid : Bool := false
  clockMode : UInt64 := 0
deriving DecidableEq, Repr, Inhabited

def VdsoState.install (s : VdsoState) (base : UInt64) : VdsoState :=
  { s with base := base, valid := true }

def VdsoState.pageBase (s : VdsoState) : Option UInt64 :=
  if s.valid then some (s.base &&& ~~~(0xFFF : UInt64)) else none

def VdsoFunction.offset : VdsoFunction → UInt64
  | .gettimeofday => 0x000
  | .clockGettime => 0x040
  | .getcpu => 0x080
  | .time => 0x0C0

def VdsoState.entryFor (s : VdsoState) (fn : VdsoFunction) : Option UInt64 :=
  match s.pageBase with
  | none => none
  | some base => some (base + fn.offset)

def VdsoFunction.abiSyscallNr : VdsoFunction → UInt64
  | .gettimeofday => 169
  | .clockGettime => sysClockGettime
  | .getcpu => 168
  | .time => 153

def VdsoFunction.stubCode (fn : VdsoFunction) : List Arm64.Instr :=
  [ .movz (Arm64.x 8) fn.abiSyscallNr.toUInt32 0,
    .svc 0,
    .ret (Arm64.x 30) ]

private def writeCodeWords (mem : Arm64.Memory) (addr : UInt64) :
    List UInt32 → Arm64.Memory
  | [] => mem
  | w :: ws => writeCodeWords (mem.write32 addr w) (addr + 4) ws

private def writeFunction (mem : Arm64.Memory) (base : UInt64) (fn : VdsoFunction) : Arm64.Memory :=
  writeCodeWords mem (base + fn.offset) (fn.stubCode.map Arm64.encode)

def VdsoState.writePage (s : VdsoState) (mem : Arm64.Memory) : Arm64.Memory :=
  match s.pageBase with
  | none => mem
  | some base =>
      let mem := writeFunction mem base .gettimeofday
      let mem := writeFunction mem base .clockGettime
      let mem := writeFunction mem base .getcpu
      writeFunction mem base .time

/-- The kernel syscall a vDSO helper stands for when the fast path falls back. -/
def VdsoFunction.fallbackSyscall : VdsoFunction → Syscall
  | .gettimeofday => .unknown 169 0 0 0 0 0 0
  | .clockGettime => .unknown sysClockGettime 0 0 0 0 0 0
  | .getcpu => .unknown 168 0 0 0 0 0 0
  | .time => .unknown 153 0 0 0 0 0 0

theorem vdso_install_sets_valid :
    ({} : VdsoState).install 0x7FFF_1000 = { base := 0x7FFF_1000, valid := true, clockMode := 0 } := by
  decide

theorem vdso_clock_fallback_nr :
    VdsoFunction.clockGettime.abiSyscallNr = sysClockGettime := by decide

end Arm64User.Linux
