-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD immediate saturating shifts, rounding right shifts and
    narrowing shift instructions. -/

def advShiftImm (size : VecSize) (op : VShiftKind) (shift : UInt32)
    (rd rn : Reg) : Instr :=
  .vShiftImm size op shift rd rn

def advNarrowShift (kind : VNarrowShiftKind) (high : Bool)
    (destBits shift : UInt32) (vd vn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vNarrowShift kind high destBits shift vd vn)))

def shiftImmEncodingSamples : List (Instr × UInt32) :=
  [ (advShiftImm .h4 .sqshl 3 (x 0) (x 1), 0x0F137420)
  , (advShiftImm .h8 .sqshl 3 (x 0) (x 1), 0x4F137420)
  , (advShiftImm .s4 .uqshl 3 (x 0) (x 1), 0x6F237420)
  , (advShiftImm .h4 .sqshlu 3 (x 0) (x 1), 0x2F136420)
  , (advShiftImm .h4 .srshr 3 (x 0) (x 1), 0x0F1D2420)
  , (advShiftImm .s4 .urshr 3 (x 0) (x 1), 0x6F3D2420)
  , (advNarrowShift .sqshrn false 8 3 (x 0) (x 1), 0x0F0D9420)
  , (advNarrowShift .sqshrn true 8 3 (x 0) (x 1), 0x4F0D9420)
  , (advNarrowShift .uqshrn false 8 3 (x 0) (x 1), 0x2F0D9420)
  , (advNarrowShift .sqrshrn false 8 3 (x 0) (x 1), 0x0F0D9C20)
  , (advNarrowShift .uqrshrn false 16 5 (x 0) (x 1), 0x2F1B9C20)
  , (advNarrowShift .sqshrun false 8 3 (x 0) (x 1), 0x2F0D8420)
  , (advNarrowShift .sqshrun true 8 3 (x 0) (x 1), 0x6F0D8420)
  , (advNarrowShift .sqrshrun false 8 3 (x 0) (x 1), 0x2F0D8C20)
  , (advNarrowShift .sqrshrun true 8 3 (x 0) (x 1), 0x6F0D8C20)
  , (advNarrowShift .shrn false 8 1 (x 0) (x 1), 0x0F0F8420)
  , (advNarrowShift .shrn true 8 1 (x 0) (x 1), 0x4F0F8420)
  , (advNarrowShift .rshrn false 8 1 (x 0) (x 1), 0x0F0F8C20)
  , (advNarrowShift .rshrn true 8 1 (x 0) (x 1), 0x4F0F8C20)
  , (advNarrowShift .shrn false 8 8 (x 0) (x 1), 0x0F088420)
  , (advNarrowShift .rshrn false 8 8 (x 0) (x 1), 0x0F088C20)
  , (advNarrowShift .shrn false 16 5 (x 0) (x 1), 0x0F1B8420)
  , (advNarrowShift .rshrn false 16 5 (x 0) (x 1), 0x0F1B8C20)
  , (advNarrowShift .shrn false 32 7 (x 0) (x 1), 0x0F398420)
  , (advNarrowShift .rshrn false 32 7 (x 0) (x 1), 0x0F398C20)
  , (advNarrowShift .shrn false 32 32 (x 0) (x 1), 0x0F208420)
  , (advNarrowShift .rshrn false 32 32 (x 0) (x 1), 0x0F208C20)
  , (advShiftImm .b8 .sri 3 (x 0) (x 1), 0x2F0D4420)
  , (advShiftImm .b16 .sri 3 (x 0) (x 1), 0x6F0D4420)
  , (advShiftImm .h4 .sri 5 (x 0) (x 1), 0x2F1B4420)
  , (advShiftImm .h8 .sri 5 (x 0) (x 1), 0x6F1B4420)
  , (advShiftImm .s2 .sri 7 (x 0) (x 1), 0x2F394420)
  , (advShiftImm .s4 .sri 7 (x 0) (x 1), 0x6F394420)
  , (advShiftImm .d2 .sri 64 (x 0) (x 1), 0x6F404420)
  , (advShiftImm .b8 .sli 3 (x 0) (x 1), 0x2F0B5420)
  , (advShiftImm .b16 .sli 3 (x 0) (x 1), 0x6F0B5420)
  , (advShiftImm .h4 .sli 5 (x 0) (x 1), 0x2F155420)
  , (advShiftImm .h8 .sli 5 (x 0) (x 1), 0x6F155420)
  , (advShiftImm .s2 .sli 7 (x 0) (x 1), 0x2F275420)
  , (advShiftImm .s4 .sli 7 (x 0) (x 1), 0x6F275420)
  , (advShiftImm .d2 .sli 63 (x 0) (x 1), 0x6F7F5420)
  , (advShiftImm .b8 .sli 0 (x 0) (x 1), 0x2F085420)
  , (advShiftImm .b8 .sri 8 (x 0) (x 1), 0x2F084420)
  ]

theorem adv_shift_imm_encodings :
    shiftImmEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

def shiftImmFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def shiftImmRun (fp : FpState) (instr : Instr) : FpState :=
  let s0 : State := { pc := 0x1000, fp := fp }
  match exec s0 instr with
  | .running s' => s'.fp
  | _ => {}

def shiftImmState : FpState :=
  shiftImmFp [
    (1, { lo := 0x55C040FF807F0100, hi := 0x08817EF00FFE02AA }),
    (2, { lo := 0x80007FFF00010000, hi := 0x1234C0004000FFFF }),
    (3, { lo := 0x0000000100000000, hi := 0x800000007FFFFFFF }),
    (4, { lo := 0x8000000000000000, hi := 0x7FFFFFFFFFFFFFFF }),
    (8, { lo := 0xAAAAAAAAAAAAAAAA, hi := 0 })
  ]

theorem adv_shift_imm_execution :
    let s1 := shiftImmRun shiftImmState
      (advShiftImm .b8 .sqshl 3 (x 20) (x 1))
    let s2 := shiftImmRun shiftImmState
      (advShiftImm .b8 .uqshl 3 (x 21) (x 1))
    let s3 := shiftImmRun shiftImmState
      (advShiftImm .b8 .sqshlu 3 (x 22) (x 1))
    let s4 := shiftImmRun shiftImmState
      (advShiftImm .b8 .srshr 3 (x 23) (x 1))
    let s5 := shiftImmRun shiftImmState
      (advShiftImm .b8 .urshr 3 (x 24) (x 1))
    let s6 := shiftImmRun shiftImmState
      (advShiftImm .b8 .srshr 8 (x 25) (x 1))
    let s7 := shiftImmRun shiftImmState
      (advShiftImm .b8 .urshr 8 (x 26) (x 1))
    let s8 := shiftImmRun shiftImmState
      (advShiftImm .b16 .sqshl 3 (x 27) (x 1))
    let s9 := shiftImmRun shiftImmState
      (advShiftImm .h4 .sqshl 3 (x 28) (x 2))
    let s10 := shiftImmRun shiftImmState
      (advShiftImm .h4 .sqshlu 3 (x 29) (x 2))
    let s11 := shiftImmRun shiftImmState
      (advShiftImm .d2 .srshr 3 (x 30) (x 4))
    let s12 := shiftImmRun shiftImmState
      (advShiftImm .d2 .urshr 3 (x 31) (x 4))
    s1.getV (x 20) = { lo := 0x7F807FF8807F0800, hi := 0 } ∧
    s2.getV (x 21) = { lo := 0xFFFFFFFFFFFF0800, hi := 0 } ∧
    s3.getV (x 22) = { lo := 0xFF00FF0000FF0800, hi := 0 } ∧
    s4.getV (x 23) = { lo := 0x0BF80800F0100000, hi := 0 } ∧
    s5.getV (x 24) = { lo := 0x0B18082010100000, hi := 0 } ∧
    s6.getV (x 25) = { lo := 0, hi := 0 } ∧
    s7.getV (x 26) = { lo := 0x0001000101000000, hi := 0 } ∧
    s8.getV (x 27) = { lo := 0x7F807FF8807F0800, hi := 0x40807F8078F01080 } ∧
    s9.getV (x 28) = { lo := 0x80007FFF00080000, hi := 0 } ∧
    s10.getV (x 29) = { lo := 0x0000FFFF00080000, hi := 0 } ∧
    s11.getV (x 30) = { lo := 0xF000000000000000, hi := 0x1000000000000000 } ∧
    s12.getV (x 31) = { lo := 0x1000000000000000, hi := 0x1000000000000000 } := by
  native_decide

theorem adv_narrow_shift_execution :
    let n1 := shiftImmRun shiftImmState
      (advNarrowShift .sqshrn false 8 3 (x 20) (x 2))
    let n2 := shiftImmRun shiftImmState
      (advNarrowShift .sqshrn true 8 3 (x 8) (x 2))
    let n3 := shiftImmRun shiftImmState
      (advNarrowShift .uqrshrn false 8 3 (x 21) (x 2))
    let n4 := shiftImmRun shiftImmState
      (advNarrowShift .sqrshrun false 8 3 (x 22) (x 2))
    let n5 := shiftImmRun shiftImmState
      (advNarrowShift .sqshrn false 16 3 (x 23) (x 3))
    let n6 := shiftImmRun shiftImmState
      (advNarrowShift .sqrshrun false 16 3 (x 24) (x 3))
    let n7 := shiftImmRun shiftImmState
      (advNarrowShift .sqshrn false 32 3 (x 25) (x 4))
    let n8 := shiftImmRun shiftImmState
      (advNarrowShift .uqrshrn false 32 3 (x 26) (x 4))
    let n9 := shiftImmRun shiftImmState
      (advNarrowShift .sqrshrun false 32 3 (x 27) (x 4))
    n1.getV (x 20) = { lo := 0x7F807FFF807F0000, hi := 0 } ∧
    n2.getV (x 8) = { lo := 0xAAAAAAAAAAAAAAAA, hi := 0x7F807FFF807F0000 } ∧
    n3.getV (x 21) = { lo := 0xFFFFFFFFFFFF0000, hi := 0 } ∧
    n4.getV (x 22) = { lo := 0xFF00FF0000FF0000, hi := 0 } ∧
    n5.getV (x 23) = { lo := 0x80007FFF00000000, hi := 0 } ∧
    n6.getV (x 24) = { lo := 0x0000FFFF00000000, hi := 0 } ∧
    n7.getV (x 25) = { lo := 0x7FFFFFFF80000000, hi := 0 } ∧
    n8.getV (x 26) = { lo := 0xFFFFFFFFFFFFFFFF, hi := 0 } ∧
    n9.getV (x 27) = { lo := 0xFFFFFFFF00000000, hi := 0 } := by
  native_decide

theorem adv_shift_insert_execution :
    let shiftInsertState : FpState := shiftImmFp [
      (1, { lo := 0x55C040FF807F0100, hi := 0x08817EF00FFE02AA }),
      (2, { lo := 0x80007FFF00010000, hi := 0x1234C0004000FFFF }) ]
    (shiftImmRun shiftInsertState (advShiftImm .b8 .sri 3 (x 2) (x 1))).getV (x 2) = { lo := 0x8A1868FF100F0000, hi := 0x0000000000000000 } ∧
    (shiftImmRun shiftInsertState (advShiftImm .b8 .sli 3 (x 2) (x 1))).getV (x 2) = { lo := 0xA80007FF00F90800, hi := 0x0000000000000000 } ∧
    (shiftImmRun shiftInsertState (advShiftImm .b8 .sli 0 (x 2) (x 1))).getV (x 2) = { lo := 0x55C040FF807F0100, hi := 0x0000000000000000 } ∧
    (shiftImmRun shiftInsertState (advShiftImm .b8 .sri 8 (x 2) (x 1))).getV (x 2) = { lo := 0x80007FFF00010000, hi := 0x0000000000000000 } ∧
    (shiftImmRun shiftInsertState (advShiftImm .b16 .sri 3 (x 2) (x 1))).getV (x 2) = { lo := 0x8A1868FF100F0000, hi := 0x0130CF1E411FE0F5 } ∧
    (shiftImmRun shiftInsertState (advShiftImm .b16 .sli 3 (x 2) (x 1))).getV (x 2) = { lo := 0xA80007FF00F90800, hi := 0x420CF08078F01757 } ∧
    (shiftImmRun shiftInsertState (advShiftImm .h4 .sli 5 (x 2) (x 1))).getV (x 2) = { lo := 0xB8001FFF0FE12000, hi := 0x0000000000000000 } ∧
    (shiftImmRun shiftInsertState (advShiftImm .h4 .sri 16 (x 2) (x 1))).getV (x 2) = { lo := 0x80007FFF00010000, hi := 0x0000000000000000 } ∧
    (shiftImmRun shiftInsertState (advShiftImm .s2 .sri 7 (x 2) (x 1))).getV (x 2) = { lo := 0x80AB80810100FE02, hi := 0x0000000000000000 } ∧
    (shiftImmRun shiftInsertState (advShiftImm .s4 .sli 31 (x 2) (x 1))).getV (x 2) = { lo := 0x80007FFF00010000, hi := 0x1234C0004000FFFF } ∧
    (shiftImmRun shiftInsertState (advShiftImm .d2 .sri 3 (x 2) (x 1))).getV (x 2) = { lo := 0x8AB8081FF00FE020, hi := 0x01102FDE01FFC055 } ∧
    (shiftImmRun shiftInsertState (advShiftImm .d2 .sli 63 (x 2) (x 1))).getV (x 2) = { lo := 0x00007FFF00010000, hi := 0x1234C0004000FFFF } ∧
    (shiftImmRun shiftInsertState (advShiftImm .d2 .sri 64 (x 2) (x 1))).getV (x 2) = { lo := 0x80007FFF00010000, hi := 0x1234C0004000FFFF } := by
  native_decide

theorem adv_narrow_shift_non_saturating_execution :
    let s1 := shiftImmRun shiftImmState (advNarrowShift .shrn false 8 1 (x 20) (x 1))
    let s2 := shiftImmRun shiftImmState (advNarrowShift .shrn true 8 1 (x 8) (x 1))
    let s3 := shiftImmRun shiftImmState (advNarrowShift .rshrn false 8 1 (x 20) (x 1))
    let s4 := shiftImmRun shiftImmState (advNarrowShift .rshrn true 8 1 (x 8) (x 1))
    let s5 := shiftImmRun shiftImmState (advNarrowShift .shrn false 8 8 (x 20) (x 1))
    let s6 := shiftImmRun shiftImmState (advNarrowShift .rshrn false 8 8 (x 20) (x 1))
    let s7 := shiftImmRun shiftImmState (advNarrowShift .shrn false 16 5 (x 20) (x 2))
    let s8 := shiftImmRun shiftImmState (advNarrowShift .rshrn false 16 5 (x 20) (x 2))
    let s9 := shiftImmRun shiftImmState (advNarrowShift .shrn false 32 7 (x 20) (x 2))
    let s10 := shiftImmRun shiftImmState (advNarrowShift .rshrn false 32 7 (x 20) (x 2))
    let s11 := shiftImmRun shiftImmState (advNarrowShift .shrn false 32 32 (x 20) (x 2))
    let s12 := shiftImmRun shiftImmState (advNarrowShift .rshrn false 32 32 (x 20) (x 2))
    s1.getV (x 20) = { lo := 0x4078FF55E07F3F80, hi := 0x0000000000000000 } ∧
    s2.getV (x 8) = { lo := 0xAAAAAAAAAAAAAAAA, hi := 0x4078FF55E07F3F80 } ∧
    s3.getV (x 20) = { lo := 0x4178FF55E0804080, hi := 0x0000000000000000 } ∧
    s4.getV (x 8) = { lo := 0xAAAAAAAAAAAAAAAA, hi := 0x4178FF55E0804080 } ∧
    s5.getV (x 20) = { lo := 0x087E0F0255408001, hi := 0x0000000000000000 } ∧
    s6.getV (x 20) = { lo := 0x097F100356418001, hi := 0x0000000000000000 } ∧
    s7.getV (x 20) = { lo := 0xA60007FF03FF0800, hi := 0x0000000000000000 } ∧
    s8.getV (x 20) = { lo := 0xA600080004000800, hi := 0x0000000000000000 } ∧
    s9.getV (x 20) = { lo := 0x008001FFFE000200, hi := 0x0000000000000000 } ∧
    s10.getV (x 20) = { lo := 0x00800200FE000200, hi := 0x0000000000000000 } ∧
    s11.getV (x 20) = { lo := 0x1234C00080007FFF, hi := 0x0000000000000000 } ∧
    s12.getV (x 20) = { lo := 0x1234C00080007FFF, hi := 0x0000000000000000 } := by
  native_decide
