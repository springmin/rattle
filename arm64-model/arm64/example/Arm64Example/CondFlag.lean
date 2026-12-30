-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_FlagM/FlagM2 condition-flag operations and the SB speculation barrier:
    encoding/decoding, CFINV, AXFLAG/XAFLAG conversions, and no-op SB execution. -/

def condFlagInstr (op : CondFlagOp) : Instr :=
  .vFp (.misc (.smeZtOp (.condFlag op)))

def sbInstr : Instr :=
  .vFp (.misc (.barrierOp .sb 0))

def runFlagInstr (i : Instr) (f : Flags) : State :=
  match exec ({ pc := 0x4000, flags := f } : State) i with
  | .running s => s
  | _ => {}

def mkFlags (n z c v : Bool) : Flags := { n, z, c, v }

theorem sb_and_cond_flag_encodings :
    encode sbInstr = 0xD50330FF ∧
    encode (.vFp (.misc (.barrierOp .sb 15))) = 0xD50330FF ∧
    encode (condFlagInstr .cfinv) = 0xD500401F ∧
    encode (condFlagInstr .axflag) = 0xD500405F ∧
    encode (condFlagInstr .xaflag) = 0xD500403F ∧
    decode? 0xD50330FF = some sbInstr ∧
    decode? 0xD500401F = some (condFlagInstr .cfinv) ∧
    decode? 0xD500405F = some (condFlagInstr .axflag) ∧
    decode? 0xD500403F = some (condFlagInstr .xaflag) := by
  decide +kernel

theorem cond_flag_execution :
    let fAll := mkFlags true true true true
    let fC0Z0 := mkFlags true false false true
    let fC0Z1 := mkFlags false true false true
    let fC1Z0 := mkFlags true false true true
    let fC1Z1 := mkFlags false true true false
    let sbRes := runFlagInstr sbInstr fAll
    (sbRes.flags = fAll ∧ sbRes.pc = 0x4004) ∧
    (runFlagInstr (condFlagInstr .cfinv) fAll).flags =
      mkFlags true true false true ∧
    (runFlagInstr (condFlagInstr .cfinv) fC0Z0).flags =
      mkFlags true false true true ∧
    (runFlagInstr (condFlagInstr .axflag) fAll).flags =
      mkFlags false true true false ∧
    (runFlagInstr (condFlagInstr .axflag) fC0Z0).flags =
      mkFlags true false false false ∧
    (runFlagInstr (condFlagInstr .axflag) fC0Z1).flags =
      mkFlags false false true true ∧
    (runFlagInstr (condFlagInstr .axflag) fC1Z0).flags =
      mkFlags false false true false ∧
    (runFlagInstr (condFlagInstr .xaflag) (mkFlags true false true true)).flags =
      mkFlags false true false false ∧
    (runFlagInstr (condFlagInstr .xaflag) (mkFlags true true false false)).flags =
      mkFlags false true false false ∧
    (runFlagInstr (condFlagInstr .xaflag) (mkFlags true false true false)).flags =
      mkFlags false false true false ∧
    (runFlagInstr (condFlagInstr .xaflag) fC1Z1).flags =
      mkFlags false true true false ∧
    (runFlagInstr (condFlagInstr .xaflag)
      (runFlagInstr (condFlagInstr .axflag) fC0Z0).flags).flags =
      mkFlags false false false false ∧
    (runFlagInstr (condFlagInstr .xaflag)
      (runFlagInstr (condFlagInstr .axflag) fC0Z1).flags).flags =
      mkFlags false true false false ∧
    (runFlagInstr (condFlagInstr .xaflag)
      (runFlagInstr (condFlagInstr .axflag) fC1Z0).flags).flags =
      mkFlags false false true false ∧
    (runFlagInstr (condFlagInstr .xaflag)
      (runFlagInstr (condFlagInstr .axflag) fC1Z1).flags).flags =
      mkFlags false true true false := by
  native_decide
