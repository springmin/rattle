-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! 32-bit data-processing two-source variable shifts and divisions:
    LSLV/LSRV/ASRV/RORV/UDIV/SDIV W forms (encoded in the 0x1AC00000 group,
    represented as `Instr.vFp (VecFpOp.dp2W ...)` to stay within the runtime
    constructor tag budget of the main `Instr` type). -/

def dp2WEncodeDecodeCheck : Bool :=
  encode (.vFp (.dp2W .udiv (x 0) (x 1) (x 2))) == (0x1AC20820 : UInt32) &&
  encode (.vFp (.dp2W .sdiv (x 0) (x 1) (x 2))) == (0x1AC20C20 : UInt32) &&
  encode (.vFp (.dp2W .lslv (x 0) (x 1) (x 2))) == (0x1AC22020 : UInt32) &&
  encode (.vFp (.dp2W .lsrv (x 0) (x 1) (x 2))) == (0x1AC22420 : UInt32) &&
  encode (.vFp (.dp2W .asrv (x 0) (x 1) (x 2))) == (0x1AC22820 : UInt32) &&
  encode (.vFp (.dp2W .rorv (x 0) (x 1) (x 2))) == (0x1AC22C20 : UInt32) &&
  decode? (0x1AC20820 : UInt32) ==
    some (.vFp (.dp2W .udiv (x 0) (x 1) (x 2))) &&
  decode? (0x1AC20C20 : UInt32) ==
    some (.vFp (.dp2W .sdiv (x 0) (x 1) (x 2))) &&
  decode? (0x1AC22020 : UInt32) ==
    some (.vFp (.dp2W .lslv (x 0) (x 1) (x 2))) &&
  decode? (0x1AC22420 : UInt32) ==
    some (.vFp (.dp2W .lsrv (x 0) (x 1) (x 2))) &&
  decode? (0x1AC22820 : UInt32) ==
    some (.vFp (.dp2W .asrv (x 0) (x 1) (x 2))) &&
  decode? (0x1AC22C20 : UInt32) ==
    some (.vFp (.dp2W .rorv (x 0) (x 1) (x 2))) &&
  decode? (encode (.vFp (.dp2W .lslv (x 9) (x 10) (x 11)))) ==
    some (.vFp (.dp2W .lslv (x 9) (x 10) (x 11)))

theorem dp2w_encode_decode_roundtrip : dp2WEncodeDecodeCheck = true := by
  native_decide

def dp2WExec (kind : Dp2WKind) (rn rm : UInt64) : UInt64 :=
  let i : Instr := .vFp (.dp2W kind (x 0) (x 1) (x 2))
  let s : State :=
    { pc := 0x1000
      mem := (Memory.zero).write32 0x1000 (encode i)
      regs := (RegFile.zero.set (x 1) rn).set (x 2) rm }
  match step s with
  | .running s' => s'.getReg (x 0)
  | _ => 0xFFFFFFFFFFFFFFFF

def dp2WExecCheck : Bool :=
  -- 32-bit shifts use only low 32-bit source, mask the amount with 31,
  -- and zero-extend the 32-bit result.
  dp2WExec .lslv 0xFFFF000000000001 33 == 2 &&
  dp2WExec .lslv 0xFFFF000000000001 32 == 1 &&
  dp2WExec .lslv 0x80000001 1 == 2 &&
  dp2WExec .lsrv 0xFFFFFFFF80000000 31 == 1 &&
  dp2WExec .lsrv 0x80000000 33 == 0x40000000 &&
  dp2WExec .asrv 0x0000000080000000 1 == 0xC0000000 &&
  dp2WExec .asrv 0xFFFFFFFF80000000 31 == 0xFFFFFFFF &&
  dp2WExec .rorv 0x80000001 1 == 0xC0000000 &&
  dp2WExec .rorv 0x80000001 32 == 0x80000001 &&
  -- Unsigned division is 32-bit, divide-by-zero yields zero.
  dp2WExec .udiv 100 7 == 14 &&
  dp2WExec .udiv 0x0000000500000005 2 == 2 &&
  dp2WExec .udiv 42 0 == 0 &&
  -- Signed division truncates toward zero, handles negative operands,
  -- INT32_MIN / -1 overflow, and zero-extends the 32-bit result.
  dp2WExec .sdiv 0xFFFFFF9C 7 == 0xFFFFFFF2 &&
  dp2WExec .sdiv 100 0xFFFFFFF9 == 0xFFFFFFF2 &&
  dp2WExec .sdiv 0xFFFFFF9C 0xFFFFFFF9 == 14 &&
  dp2WExec .sdiv 0x80000000 0xFFFFFFFF == 0x80000000 &&
  dp2WExec .sdiv 42 0 == 0

theorem dp2w_execution_semantics : dp2WExecCheck = true := by
  native_decide
