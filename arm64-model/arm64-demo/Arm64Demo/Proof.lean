-- SPDX-License-Identifier: Apache-2.0
import Arm64
import Arm64Demo.Compiler

namespace Arm64Demo

open Arm64

private def loadProgramAux (i : Nat) (mem : Memory) : List Instr → Memory
  | [] => mem
  | x :: xs =>
      loadProgramAux (i + 1) (mem.write32 (0x400000 + UInt64.ofNat (4 * i)) (encode x)) xs

def loadProgram (code : List Instr) : Memory := loadProgramAux 0 Memory.zero code

def compiledState (e : Expr) : State :=
  { pc := 0x400000, sp := 0x7FFF_F000, mem := loadProgram (program e) }

def runExit (e : Expr) : Int :=
  match run? (compiledState e) 200 with
  | .halted c => c
  | _ => -1

theorem eval_add_mul : eval (.bin .mul (.bin .add (.const 2) (.const 3)) (.const 4)) = 20 := by
  decide

/-- Kernel-checked run of the compiled ELF instruction stream for `2 3 add 4 mul`. -/
theorem compiled_add_mul_exits_20 :
    runExit (.bin .mul (.bin .add (.const 2) (.const 3)) (.const 4)) = 20 := by
  native_decide

theorem compiled_sub_add_exits_11 :
    runExit (.bin .add (.bin .sub (.const 10) (.const 3)) (.const 4)) = 11 := by
  native_decide

end Arm64Demo
