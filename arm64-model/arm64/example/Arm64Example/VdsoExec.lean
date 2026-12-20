-- SPDX-License-Identifier: Apache-2.0
import Arm64User

set_option maxRecDepth 4096

open Arm64 Arm64User.Linux

def vdsoBase : UInt64 := 0x7FFF_1000

def vdsoExecMemory : Memory :=
  (({} : VdsoState).install vdsoBase).writePage Memory.zero

def vdsoEntry : UInt64 := vdsoBase + VdsoFunction.clockGettime.offset

def vdsoState0 : State :=
  { pc := vdsoEntry, sp := 0x7FFF_F000, mem := vdsoExecMemory,
    regs := RegFile.zero.set (x 30) 0x5000 }

def stepOk (o : Outcome) : State :=
  match o with
  | .running s => s
  | _ => {}

def vdsoState1 := stepOk (step vdsoState0)

def vdsoState2 := stepOk (step vdsoState1)

def vdsoSvcState : State :=
  match step vdsoState1 with
  | .svc s _ => s
  | _ => {}

def vdsoSvcImm : UInt32 :=
  match step vdsoState1 with
  | .svc _ imm => imm
  | _ => 999

theorem vdso_stub_moves_syscall_number :
    vdsoState1.getReg (x 8) = 113 ∧ vdsoState1.pc = vdsoEntry + 4 := by
  decide

theorem vdso_stub_svc :
    vdsoSvcState.pc = vdsoEntry + 8 ∧
    vdsoSvcImm = 0 ∧
    vdsoSvcState.getReg (x 8) = 113 := by
  decide

theorem vdso_stub_ret :
    (stepOk (step vdsoSvcState)).pc = 0x5000 := by
  decide

#eval vdsoEntry
