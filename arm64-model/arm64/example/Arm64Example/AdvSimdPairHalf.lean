-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD pairwise min/max (SMAXP/SMINP/UMAXP/UMINP) and halving
    add/sub (SHADD/UHADD/SRHADD/URHADD/SHSUB/UHSUB) across B/H/S. -/

def advMinMaxP (op : VMinMaxKind) (size : VecSize) (rd rn rm : Reg) : Instr :=
  .vFp (.vMinMaxP size op rd rn rm)

def advHAddSub (kind : VHAddSubKind) (size : VecSize) (rd rn rm : Reg) : Instr :=
  .vFp (.vHAddSub kind size rd rn rm)

def pairHalfEncodingSamples : List (Instr × UInt32) :=
  [ (advMinMaxP .smax .b8 (x 0) (x 1) (x 2), 0x0E22A420),
    (advMinMaxP .smax .b16 (x 0) (x 1) (x 2), 0x4E22A420),
    (advMinMaxP .smax .h4 (x 0) (x 1) (x 2), 0x0E62A420),
    (advMinMaxP .smax .h8 (x 0) (x 1) (x 2), 0x4E62A420),
    (advMinMaxP .smax .s2 (x 0) (x 1) (x 2), 0x0EA2A420),
    (advMinMaxP .smax .s4 (x 0) (x 1) (x 2), 0x4EA2A420),
    (advMinMaxP .smin .b8 (x 0) (x 1) (x 2), 0x0E22AC20),
    (advMinMaxP .smin .b16 (x 0) (x 1) (x 2), 0x4E22AC20),
    (advMinMaxP .smin .h4 (x 0) (x 1) (x 2), 0x0E62AC20),
    (advMinMaxP .smin .h8 (x 0) (x 1) (x 2), 0x4E62AC20),
    (advMinMaxP .smin .s2 (x 0) (x 1) (x 2), 0x0EA2AC20),
    (advMinMaxP .smin .s4 (x 0) (x 1) (x 2), 0x4EA2AC20),
    (advMinMaxP .umax .b8 (x 0) (x 1) (x 2), 0x2E22A420),
    (advMinMaxP .umax .b16 (x 0) (x 1) (x 2), 0x6E22A420),
    (advMinMaxP .umax .h4 (x 0) (x 1) (x 2), 0x2E62A420),
    (advMinMaxP .umax .h8 (x 0) (x 1) (x 2), 0x6E62A420),
    (advMinMaxP .umax .s2 (x 0) (x 1) (x 2), 0x2EA2A420),
    (advMinMaxP .umax .s4 (x 0) (x 1) (x 2), 0x6EA2A420),
    (advMinMaxP .umin .b8 (x 0) (x 1) (x 2), 0x2E22AC20),
    (advMinMaxP .umin .b16 (x 0) (x 1) (x 2), 0x6E22AC20),
    (advMinMaxP .umin .h4 (x 0) (x 1) (x 2), 0x2E62AC20),
    (advMinMaxP .umin .h8 (x 0) (x 1) (x 2), 0x6E62AC20),
    (advMinMaxP .umin .s2 (x 0) (x 1) (x 2), 0x2EA2AC20),
    (advMinMaxP .umin .s4 (x 0) (x 1) (x 2), 0x6EA2AC20),
    (advHAddSub .shadd .b8 (x 0) (x 1) (x 2), 0x0E220420),
    (advHAddSub .shadd .b16 (x 0) (x 1) (x 2), 0x4E220420),
    (advHAddSub .shadd .h4 (x 0) (x 1) (x 2), 0x0E620420),
    (advHAddSub .shadd .h8 (x 0) (x 1) (x 2), 0x4E620420),
    (advHAddSub .shadd .s2 (x 0) (x 1) (x 2), 0x0EA20420),
    (advHAddSub .shadd .s4 (x 0) (x 1) (x 2), 0x4EA20420),
    (advHAddSub .uhadd .b8 (x 0) (x 1) (x 2), 0x2E220420),
    (advHAddSub .uhadd .b16 (x 0) (x 1) (x 2), 0x6E220420),
    (advHAddSub .uhadd .h4 (x 0) (x 1) (x 2), 0x2E620420),
    (advHAddSub .uhadd .h8 (x 0) (x 1) (x 2), 0x6E620420),
    (advHAddSub .uhadd .s2 (x 0) (x 1) (x 2), 0x2EA20420),
    (advHAddSub .uhadd .s4 (x 0) (x 1) (x 2), 0x6EA20420),
    (advHAddSub .srhadd .b8 (x 0) (x 1) (x 2), 0x0E221420),
    (advHAddSub .srhadd .b16 (x 0) (x 1) (x 2), 0x4E221420),
    (advHAddSub .srhadd .h4 (x 0) (x 1) (x 2), 0x0E621420),
    (advHAddSub .srhadd .h8 (x 0) (x 1) (x 2), 0x4E621420),
    (advHAddSub .srhadd .s2 (x 0) (x 1) (x 2), 0x0EA21420),
    (advHAddSub .srhadd .s4 (x 0) (x 1) (x 2), 0x4EA21420),
    (advHAddSub .urhadd .b8 (x 0) (x 1) (x 2), 0x2E221420),
    (advHAddSub .urhadd .b16 (x 0) (x 1) (x 2), 0x6E221420),
    (advHAddSub .urhadd .h4 (x 0) (x 1) (x 2), 0x2E621420),
    (advHAddSub .urhadd .h8 (x 0) (x 1) (x 2), 0x6E621420),
    (advHAddSub .urhadd .s2 (x 0) (x 1) (x 2), 0x2EA21420),
    (advHAddSub .urhadd .s4 (x 0) (x 1) (x 2), 0x6EA21420),
    (advHAddSub .shsub .b8 (x 0) (x 1) (x 2), 0x0E222420),
    (advHAddSub .shsub .b16 (x 0) (x 1) (x 2), 0x4E222420),
    (advHAddSub .shsub .h4 (x 0) (x 1) (x 2), 0x0E622420),
    (advHAddSub .shsub .h8 (x 0) (x 1) (x 2), 0x4E622420),
    (advHAddSub .shsub .s2 (x 0) (x 1) (x 2), 0x0EA22420),
    (advHAddSub .shsub .s4 (x 0) (x 1) (x 2), 0x4EA22420),
    (advHAddSub .uhsub .b8 (x 0) (x 1) (x 2), 0x2E222420),
    (advHAddSub .uhsub .b16 (x 0) (x 1) (x 2), 0x6E222420),
    (advHAddSub .uhsub .h4 (x 0) (x 1) (x 2), 0x2E622420),
    (advHAddSub .uhsub .h8 (x 0) (x 1) (x 2), 0x6E622420),
    (advHAddSub .uhsub .s2 (x 0) (x 1) (x 2), 0x2EA22420),
    (advHAddSub .uhsub .s4 (x 0) (x 1) (x 2), 0x6EA22420)
  ]

theorem adv_pair_half_encodings :
    pairHalfEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

def pairHalfFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def pairHalfRun (fp : FpState) (instr : Instr) : FpState :=
  let s0 : State := { pc := 0x1000, fp := fp }
  match exec s0 instr with
  | .running s' => s'.fp
  | _ => {}

def pairHalfState : FpState :=
  pairHalfFp [
    (1, { lo := 0xAB550000807FFF01, hi := 0x55ABFF01807FFE02 }),
    (2, { lo := 0x55ABFF01807FFE02, hi := 0xAA5400017F80FD03 }),
    (3, { lo := 0xFFFF7FFF80000001, hi := 0xFFFE7FFE80011234 }),
    (4, { lo := 0x00007FFF80000002, hi := 0x0001FFFF7FFF8000 }),
    (5, { lo := 0x8000000000000001, hi := 0xFFFFFFFF7FFFFFFF }),
    (6, { lo := 0x8000000000000002, hi := 0x0000000180000000 })
  ]

def pairHalfExecCases : List (Instr × UInt64 × UInt64) :=
  [ (advMinMaxP .smax .b8 (x 20) (x 1) (x 2), 0x55017F0255007F01, 0x0000000000000000),
    (advMinMaxP .smax .b16 (x 20) (x 1) (x 2), 0x55017F0255007F01, 0x54017F0355017F02),
    (advMinMaxP .smax .h4 (x 20) (x 3) (x 4), 0x7FFF00027FFF0001, 0x0000000000000000),
    (advMinMaxP .smax .h8 (x 20) (x 3) (x 4), 0x7FFE12347FFF0001, 0x00017FFF7FFF0002),
    (advMinMaxP .smax .s2 (x 20) (x 5) (x 6), 0x0000000200000001, 0x0000000000000000),
    (advMinMaxP .smax .s4 (x 20) (x 5) (x 6), 0x7FFFFFFF00000001, 0x0000000100000002),
    (advMinMaxP .smin .b8 (x 20) (x 1) (x 2), 0xABFF80FEAB0080FF, 0x0000000000000000),
    (advMinMaxP .smin .b16 (x 20) (x 1) (x 2), 0xABFF80FEAB0080FF, 0xAA0080FDABFF80FE),
    (advMinMaxP .smin .h4 (x 20) (x 3) (x 4), 0x00008000FFFF8000, 0x0000000000000000),
    (advMinMaxP .smin .h8 (x 20) (x 3) (x 4), 0xFFFE8001FFFF8000, 0xFFFF800000008000),
    (advMinMaxP .smin .s2 (x 20) (x 5) (x 6), 0x8000000080000000, 0x0000000000000000),
    (advMinMaxP .smin .s4 (x 20) (x 5) (x 6), 0xFFFFFFFF80000000, 0x8000000080000000),
    (advMinMaxP .umax .b8 (x 20) (x 1) (x 2), 0xABFF80FEAB0080FF, 0x0000000000000000),
    (advMinMaxP .umax .b16 (x 20) (x 1) (x 2), 0xABFF80FEAB0080FF, 0xAA0180FDABFF80FE),
    (advMinMaxP .umax .h4 (x 20) (x 3) (x 4), 0x7FFF8000FFFF8000, 0x0000000000000000),
    (advMinMaxP .umax .h8 (x 20) (x 3) (x 4), 0xFFFE8001FFFF8000, 0xFFFF80007FFF8000),
    (advMinMaxP .umax .s2 (x 20) (x 5) (x 6), 0x8000000080000000, 0x0000000000000000),
    (advMinMaxP .umax .s4 (x 20) (x 5) (x 6), 0xFFFFFFFF80000000, 0x8000000080000000),
    (advMinMaxP .umin .b8 (x 20) (x 1) (x 2), 0x55017F0255007F01, 0x0000000000000000),
    (advMinMaxP .umin .b16 (x 20) (x 1) (x 2), 0x55017F0255007F01, 0x54007F0355017F02),
    (advMinMaxP .umin .h4 (x 20) (x 3) (x 4), 0x000000027FFF0001, 0x0000000000000000),
    (advMinMaxP .umin .h8 (x 20) (x 3) (x 4), 0x7FFE12347FFF0001, 0x00017FFF00000002),
    (advMinMaxP .umin .s2 (x 20) (x 5) (x 6), 0x0000000200000001, 0x0000000000000000),
    (advMinMaxP .umin .s4 (x 20) (x 5) (x 6), 0x7FFFFFFF00000001, 0x0000000100000002),
    (advHAddSub .shadd .b8 (x 20) (x 1) (x 2), 0x0000FF00807FFE01, 0x0000000000000000),
    (advHAddSub .shadd .b16 (x 20) (x 1) (x 2), 0x0000FF00807FFE01, 0xFFFFFF01FFFFFD02),
    (advHAddSub .shadd .h4 (x 20) (x 3) (x 4), 0xFFFF7FFF80000001, 0x0000000000000000),
    (advHAddSub .shadd .h8 (x 20) (x 3) (x 4), 0xFFFF7FFF80000001, 0xFFFF3FFE0000C91A),
    (advHAddSub .shadd .s2 (x 20) (x 5) (x 6), 0x8000000000000001, 0x0000000000000000),
    (advHAddSub .shadd .s4 (x 20) (x 5) (x 6), 0x8000000000000001, 0x00000000FFFFFFFF),
    (advHAddSub .uhadd .b8 (x 20) (x 1) (x 2), 0x80807F00807FFE01, 0x0000000000000000),
    (advHAddSub .uhadd .b16 (x 20) (x 1) (x 2), 0x80807F00807FFE01, 0x7F7F7F017F7FFD02),
    (advHAddSub .uhadd .h4 (x 20) (x 3) (x 4), 0x7FFF7FFF80000001, 0x0000000000000000),
    (advHAddSub .uhadd .h8 (x 20) (x 3) (x 4), 0x7FFF7FFF80000001, 0x7FFFBFFE8000491A),
    (advHAddSub .uhadd .s2 (x 20) (x 5) (x 6), 0x8000000000000001, 0x0000000000000000),
    (advHAddSub .uhadd .s4 (x 20) (x 5) (x 6), 0x8000000000000001, 0x800000007FFFFFFF),
    (advHAddSub .srhadd .b8 (x 20) (x 1) (x 2), 0x00000001807FFF02, 0x0000000000000000),
    (advHAddSub .srhadd .b16 (x 20) (x 1) (x 2), 0x00000001807FFF02, 0x000000010000FE03),
    (advHAddSub .srhadd .h4 (x 20) (x 3) (x 4), 0x00007FFF80000002, 0x0000000000000000),
    (advHAddSub .srhadd .h8 (x 20) (x 3) (x 4), 0x00007FFF80000002, 0x00003FFF0000C91A),
    (advHAddSub .srhadd .s2 (x 20) (x 5) (x 6), 0x8000000000000002, 0x0000000000000000),
    (advHAddSub .srhadd .s4 (x 20) (x 5) (x 6), 0x8000000000000002, 0x0000000000000000),
    (advHAddSub .urhadd .b8 (x 20) (x 1) (x 2), 0x80808001807FFF02, 0x0000000000000000),
    (advHAddSub .urhadd .b16 (x 20) (x 1) (x 2), 0x80808001807FFF02, 0x808080018080FE03),
    (advHAddSub .urhadd .h4 (x 20) (x 3) (x 4), 0x80007FFF80000002, 0x0000000000000000),
    (advHAddSub .urhadd .h8 (x 20) (x 3) (x 4), 0x80007FFF80000002, 0x8000BFFF8000491A),
    (advHAddSub .urhadd .s2 (x 20) (x 5) (x 6), 0x8000000000000002, 0x0000000000000000),
    (advHAddSub .urhadd .s4 (x 20) (x 5) (x 6), 0x8000000000000002, 0x8000000080000000),
    (advHAddSub .shsub .b8 (x 20) (x 1) (x 2), 0xAB5500FF000000FF, 0x0000000000000000),
    (advHAddSub .shsub .b16 (x 20) (x 1) (x 2), 0xAB5500FF000000FF, 0x55ABFF00807F00FF),
    (advHAddSub .shsub .h4 (x 20) (x 3) (x 4), 0xFFFF00000000FFFF, 0x0000000000000000),
    (advHAddSub .shsub .h8 (x 20) (x 3) (x 4), 0xFFFF00000000FFFF, 0xFFFE3FFF8001491A),
    (advHAddSub .shsub .s2 (x 20) (x 5) (x 6), 0x00000000FFFFFFFF, 0x0000000000000000),
    (advHAddSub .shsub .s4 (x 20) (x 5) (x 6), 0x00000000FFFFFFFF, 0xFFFFFFFF7FFFFFFF),
    (advHAddSub .uhsub .b8 (x 20) (x 1) (x 2), 0x2BD580FF000000FF, 0x0000000000000000),
    (advHAddSub .uhsub .b16 (x 20) (x 1) (x 2), 0x2BD580FF000000FF, 0xD52B7F0000FF00FF),
    (advHAddSub .uhsub .h4 (x 20) (x 3) (x 4), 0x7FFF00000000FFFF, 0x0000000000000000),
    (advHAddSub .uhsub .h8 (x 20) (x 3) (x 4), 0x7FFF00000000FFFF, 0x7FFEBFFF0001C91A),
    (advHAddSub .uhsub .s2 (x 20) (x 5) (x 6), 0x00000000FFFFFFFF, 0x0000000000000000),
    (advHAddSub .uhsub .s4 (x 20) (x 5) (x 6), 0x00000000FFFFFFFF, 0x7FFFFFFFFFFFFFFF)
  ]

theorem adv_pair_half_execution :
    pairHalfExecCases.all (fun c =>
      let fp := pairHalfRun pairHalfState c.1
      fp.getV (x 20) = { lo := c.2.1, hi := c.2.2 }) = true := by
  native_decide
