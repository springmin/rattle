-- SPDX-License-Identifier: Apache-2.0
import Arm64Demo.Compiler

open Arm64Demo

def main (args : List String) : IO UInt32 := do
  let some e := parse args
    | IO.eprintln "usage: compile EXPRESSION\n\
        EXPRESSION is in postfix, as in 1 2 add 7 mul neg. Supports signed integers,\n\
        neg, add, sub, mul, and, or, xor. The ELF exits with eval(EXPRESSION) mod 256."
      return 1
  let out ← IO.getStdout
  out.write (buildElf e)
  out.flush
  return 0
