-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_CSSC: scalar ABS/CNT/CTZ and SMAX/SMIN/UMAX/UMIN register and
    immediate forms, including 32/64-bit encodings and edge cases. -/

abbrev csscReg (is64 : Bool) (op : VMinMaxKind) (rd rn rm : Reg) : Instr :=
  .vFp (.scalarMinMaxReg is64 op rd rn rm)

abbrev csscImm (is64 : Bool) (op : VMinMaxKind) (rd rn : Reg) (imm8 : UInt32) : Instr :=
  .vFp (.scalarMinMaxImm is64 op rd rn imm8)

abbrev csscBits (is64 : Bool) (op : BitOpKind) (rd rn : Reg) : Instr :=
  .vFp (.misc (.bitsOp is64 op rd rn))

theorem cssc_encodings :
    encode (csscBits false .abs (x 0) (x 1)) = 0x5AC02020 ∧
    encode (csscBits true .abs (x 0) (x 1)) = 0xDAC02020 ∧
    encode (csscBits false .cnt (x 0) (x 1)) = 0x5AC01C20 ∧
    encode (csscBits true .cnt (x 0) (x 1)) = 0xDAC01C20 ∧
    encode (csscBits false .ctz (x 0) (x 1)) = 0x5AC01820 ∧
    encode (csscBits true .ctz (x 0) (x 1)) = 0xDAC01820 ∧
    encode (csscReg false .smax (x 0) (x 1) (x 2)) = 0x1AC26020 ∧
    encode (csscReg true .smax (x 0) (x 1) (x 2)) = 0x9AC26020 ∧
    encode (csscReg true .umax (x 0) (x 1) (x 2)) = 0x9AC26420 ∧
    encode (csscReg true .smin (x 0) (x 1) (x 2)) = 0x9AC26820 ∧
    encode (csscReg true .umin (x 0) (x 1) (x 2)) = 0x9AC26C20 ∧
    encode (csscImm false .smax (x 0) (x 1) 17) = 0x11C04420 ∧
    encode (csscImm true .smax (x 0) (x 1) 17) = 0x91C04420 ∧
    encode (csscImm true .umax (x 0) (x 1) 17) = 0x91C44420 ∧
    encode (csscImm true .smin (x 0) (x 1) 17) = 0x91C84420 ∧
    encode (csscImm true .umin (x 0) (x 1) 17) = 0x91CC4420 ∧
    encode (csscImm true .smax (x 3) (x 5) 255) = 0x91C3FCA3 ∧
    decode? 0x5AC02020 = some (csscBits false .abs (x 0) (x 1)) ∧
    decode? 0xDAC02020 = some (csscBits true .abs (x 0) (x 1)) ∧
    decode? 0x5AC01C20 = some (csscBits false .cnt (x 0) (x 1)) ∧
    decode? 0xDAC01C20 = some (csscBits true .cnt (x 0) (x 1)) ∧
    decode? 0x5AC01820 = some (csscBits false .ctz (x 0) (x 1)) ∧
    decode? 0xDAC01820 = some (csscBits true .ctz (x 0) (x 1)) ∧
    decode? 0x1AC26020 = some (csscReg false .smax (x 0) (x 1) (x 2)) ∧
    decode? 0x9AC26020 = some (csscReg true .smax (x 0) (x 1) (x 2)) ∧
    decode? 0x9AC26420 = some (csscReg true .umax (x 0) (x 1) (x 2)) ∧
    decode? 0x9AC26820 = some (csscReg true .smin (x 0) (x 1) (x 2)) ∧
    decode? 0x9AC26C20 = some (csscReg true .umin (x 0) (x 1) (x 2)) ∧
    decode? 0x11C04420 = some (csscImm false .smax (x 0) (x 1) 17) ∧
    decode? 0x91C04420 = some (csscImm true .smax (x 0) (x 1) 17) ∧
    decode? 0x91C44420 = some (csscImm true .umax (x 0) (x 1) 17) ∧
    decode? 0x91C84420 = some (csscImm true .smin (x 0) (x 1) 17) ∧
    decode? 0x91CC4420 = some (csscImm true .umin (x 0) (x 1) 17) := by
  decide +kernel

def csscExecInstr (i : Instr) (x1 x2 : UInt64) : UInt64 :=
  let s : State :=
    { pc := 0x1000
      mem := (Memory.zero).write32 0x1000 (encode i)
      regs := (RegFile.zero.set (x 1) x1).set (x 2) x2 }
  match step s with
  | .running s' => s'.getReg (x 0)
  | _ => 0xFFFFFFFFFFFFFFFF

def csscExecReg (is64 : Bool) (op : VMinMaxKind) (x1 x2 : UInt64) : UInt64 :=
  csscExecInstr (csscReg is64 op (x 0) (x 1) (x 2)) x1 x2

def csscExecImm (is64 : Bool) (op : VMinMaxKind) (imm8 : UInt32) (x1 : UInt64) : UInt64 :=
  csscExecInstr (csscImm is64 op (x 0) (x 1) imm8) x1 0

def csscBitsExec (is64 : Bool) (op : BitOpKind) (x1 : UInt64) : UInt64 :=
  csscExecInstr (csscBits is64 op (x 0) (x 1)) x1 0

def csscBitChecks : Bool :=
  csscBitsExec true .abs (intToU64 (-5)) == 5 &&
  csscBitsExec true .abs 0x8000000000000000 == 0x8000000000000000 &&
  csscBitsExec false .abs 0xFFFFFFFFFFFFFFFB == 5 &&
  csscBitsExec false .abs 0x80000000 == 0x80000000 &&
  csscBitsExec true .cnt 0xF0F0F0F0F0F0F0F0 == 32 &&
  csscBitsExec false .cnt 0xFFFFFFFF == 32 &&
  csscBitsExec true .ctz 0x8000000000000000 == 63 &&
  csscBitsExec true .ctz 0 == 64 &&
  csscBitsExec false .ctz 0x0000000000010000 == 16 &&
  csscBitsExec false .ctz 0 == 32 &&
  csscBitsExec true .ctz 0xFFFFFFFFFFFFFFF8 == 3 &&
  csscBitsExec false .cnt 0x80000000 == 1

theorem cssc_bitcount_abs_execution : csscBitChecks = true := by
  native_decide

def csscMinMaxRegChecks : Bool :=
  csscExecReg true .smax (intToU64 (-10)) 20 == 20 &&
  csscExecReg true .smax (intToU64 (-10)) (intToU64 (-20)) == (intToU64 (-10)) &&
  csscExecReg true .smin (intToU64 (-10)) 20 == (intToU64 (-10)) &&
  csscExecReg true .umin 0xFFFFFFFFFFFFFFFF 1 == 1 &&
  csscExecReg true .umax 0xFFFFFFFFFFFFFFFF 1 == 0xFFFFFFFFFFFFFFFF &&
  csscExecReg true .umin 0 1 == 0 &&
  csscExecReg false .smax 0xFFFFFFF6 20 == 20 &&
  csscExecReg false .smin 0xFFFFFFF6 20 == 0xFFFFFFF6 &&
  csscExecReg false .umax 0xFFFFFFF6 20 == 0xFFFFFFF6 &&
  csscExecReg false .umin 0xFFFFFFF6 20 == 20 &&
  csscExecReg false .umax 10 0xFFFFFFFF == 0xFFFFFFFF &&
  csscExecReg false .smax 0x80000000 0 == 0

theorem cssc_minmax_reg_execution : csscMinMaxRegChecks = true := by
  native_decide

def csscMinMaxImmChecks : Bool :=
  csscExecImm true .smax 0xCE (intToU64 (-100)) == (intToU64 (-50)) &&
  csscExecImm true .smax 0x32 (intToU64 (-100)) == 50 &&
  csscExecImm true .smin 0xCE (intToU64 (-100)) == (intToU64 (-100)) &&
  csscExecImm true .smin 0x32 (intToU64 (-100)) == (intToU64 (-100)) &&
  csscExecImm true .umax 200 300 == 300 &&
  csscExecImm true .umin 200 300 == 200 &&
  csscExecImm true .umin 255 300 == 255 &&
  csscExecImm false .smax 0xE2 0xFFFFFFD8 == 0xFFFFFFE2 &&
  csscExecImm false .smin 0xCE 0xFFFFFF9C == 0xFFFFFF9C &&
  csscExecImm false .umax 200 300 == 300 &&
  csscExecImm false .umin 200 300 == 200 &&
  csscExecImm false .umin 255 0xFFFFFFFF == 255

theorem cssc_minmax_imm_execution : csscMinMaxImmChecks = true := by
  native_decide
