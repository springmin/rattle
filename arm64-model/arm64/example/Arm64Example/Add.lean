-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-- `movz x0, #42; movz x8, #93; svc #0` (Linux `exit(42)`). -/
def exitProgram : List UInt32 :=
  [encode (.movz (x 0) 42 0),
   encode (.movz (x 8) 93 0),
   encode (.svc 0)]

def exitState : State :=
  match exitProgram with
  | [a, b, c] =>
      let mem := (((Memory.zero.write32 0x1000 a).write32 0x1004 b).write32 0x1008 c)
      { pc := 0x1000, sp := 0x800000, mem := mem }
  | _ => default

def runCode (r : RunResult) : Int :=
  match r with
  | .halted c => c
  | _ => -1

theorem add_encodes :
    encode (.addReg (x 0) (x 0) (x 1) 0) = 0x8B010000 := by decide +kernel

theorem add_decodes :
    decode? 0x8B010000 = some (.addReg (x 0) (x 0) (x 1) 0) := by decide +kernel

theorem movz_encodes :
    encode (.movz (x 0) 1 0) = 0xD2800020 := by decide +kernel

theorem exit_program_halts :
    runCode (run? exitState 4) = 42 := by decide +kernel
