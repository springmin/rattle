-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE trigonometric instructions FTSMUL, FTSSEL and FTMAD. -/

def trigZFrom (bits : Nat) : Nat → List UInt64 → ZReg → ZReg
  | _, [], acc => acc
  | i, v :: vs, acc => trigZFrom bits (i + 1) vs (acc.setLane bits i v)

def trigZLanes (bits : Nat) (vals : List UInt64) : ZReg :=
  trigZFrom bits 0 vals ZReg.zero

theorem sve_trig_encodes :
    encode (.vFp (.misc (.sveTrig 16 (.ftsmul (x 0) (x 0) (x 1))))) = 0x65410C00 ∧
    encode (.vFp (.misc (.sveTrig 32 (.ftsmul (x 0) (x 0) (x 1))))) = 0x65810C00 ∧
    encode (.vFp (.misc (.sveTrig 64 (.ftsmul (x 0) (x 0) (x 1))))) = 0x65C10C00 ∧
    encode (.vFp (.misc (.sveTrig 16 (.ftsmul (x 5) (x 7) (x 9))))) = 0x65490CE5 ∧
    encode (.vFp (.misc (.sveTrig 64 (.ftsmul (x 31) (x 30) (x 29))))) = 0x65DD0FDF ∧
    encode (.vFp (.misc (.sveTrig 16 (.ftssel (x 0) (x 0) (x 1))))) = 0x0461B000 ∧
    encode (.vFp (.misc (.sveTrig 32 (.ftssel (x 0) (x 0) (x 1))))) = 0x04A1B000 ∧
    encode (.vFp (.misc (.sveTrig 64 (.ftssel (x 0) (x 0) (x 1))))) = 0x04E1B000 ∧
    encode (.vFp (.misc (.sveTrig 16 (.ftssel (x 5) (x 7) (x 9))))) = 0x0469B0E5 ∧
    encode (.vFp (.misc (.sveTrig 64 (.ftssel (x 31) (x 30) (x 29))))) = 0x04FDB3DF ∧
    encode (.vFp (.misc (.sveTrig 16 (.ftmad 0 (x 0) (x 1))))) = 0x65508020 ∧
    encode (.vFp (.misc (.sveTrig 32 (.ftmad 0 (x 0) (x 1))))) = 0x65908020 ∧
    encode (.vFp (.misc (.sveTrig 64 (.ftmad 0 (x 0) (x 1))))) = 0x65D08020 ∧
    encode (.vFp (.misc (.sveTrig 64 (.ftmad 7 (x 0) (x 1))))) = 0x65D78020 ∧
    encode (.vFp (.misc (.sveTrig 32 (.ftmad 3 (x 5) (x 7))))) = 0x659380E5 := by
  decide +kernel

theorem sve_trig_roundtrip :
    decode? (encode (.vFp (.misc (.sveTrig 16 (.ftsmul (x 5) (x 7) (x 9)))))) =
      some (.vFp (.misc (.sveTrig 16 (.ftsmul (x 5) (x 7) (x 9))))) ∧
    decode? (encode (.vFp (.misc (.sveTrig 64 (.ftssel (x 31) (x 30) (x 29)))))) =
      some (.vFp (.misc (.sveTrig 64 (.ftssel (x 31) (x 30) (x 29))))) ∧
    decode? (encode (.vFp (.misc (.sveTrig 32 (.ftmad 3 (x 5) (x 7)))))) =
      some (.vFp (.misc (.sveTrig 32 (.ftmad 3 (x 5) (x 7))))) := by
  decide +kernel

theorem ftsmul_lane_semantics :
    ftsmulLane 16 0x3C00 1 = 0xBC00 ∧
    ftsmulLane 16 0x3E00 1 = 0xC080 ∧
    ftsmulLane 16 0xC000 0 = 0x4400 ∧
    ftsmulLane 16 0x0000 1 = 0x8000 ∧
    ftsmulLane 16 0x0000 0 = 0x0000 ∧
    ftsmulLane 16 0x7C00 1 = 0xFC00 ∧
    ftsmulLane 16 0x7E00 1 = 0x7E00 ∧
    ftsmulLane 32 0x40000000 1 = 0xC0800000 ∧
    ftsmulLane 32 0xBF800000 0 = 0x3F800000 ∧
    ftsmulLane 32 0x40400000 0 = 0x41100000 ∧
    ftsmulLane 32 0x00000000 1 = 0x80000000 ∧
    ftsmulLane 32 0x7F800000 1 = 0xFF800000 ∧
    ftsmulLane 32 0x7FC00000 1 = 0x7FC00000 ∧
    ftsmulLane 64 0x3FE0000000000000 1 = 0xBFD0000000000000 ∧
    ftsmulLane 64 0x4008000000000000 0 = 0x4022000000000000 ∧
    ftsmulLane 64 0x0000000000000000 1 = 0x8000000000000000 ∧
    ftsmulLane 64 0x7FF0000000000000 1 = 0xFFF0000000000000 := by
  decide +kernel

theorem ftssel_lane_semantics :
    ftsselLane 16 0x3E00 0 = 0x3E00 ∧
    ftsselLane 16 0x3E00 1 = 0x3C00 ∧
    ftsselLane 16 0x3E00 2 = 0xBE00 ∧
    ftsselLane 16 0x3E00 3 = 0xBC00 ∧
    ftsselLane 16 0x8000 2 = 0x0000 ∧
    ftsselLane 32 0xBF800000 0 = 0xBF800000 ∧
    ftsselLane 32 0xBF800000 1 = 0x3F800000 ∧
    ftsselLane 32 0xBF800000 2 = 0x3F800000 ∧
    ftsselLane 32 0xBF800000 3 = 0xBF800000 ∧
    ftsselLane 64 0x4004000000000000 0 = 0x4004000000000000 ∧
    ftsselLane 64 0x4004000000000000 1 = 0x3FF0000000000000 ∧
    ftsselLane 64 0x4004000000000000 2 = 0xC004000000000000 ∧
    ftsselLane 64 0x4004000000000000 3 = 0xBFF0000000000000 := by
  decide +kernel

theorem ftmad_lane_semantics :
    ftmadLane 16 0 0x0000 0x0000 = 0x3C00 ∧
    ftmadLane 16 1 0x0000 0x0000 = 0xB155 ∧
    ftmadLane 16 2 0x0000 0x0000 = 0x2030 ∧
    ftmadLane 16 1 0x0000 0x8000 = 0xB800 ∧
    ftmadLane 16 2 0x0000 0x8000 = 0x293A ∧
    ftmadLane 16 0 0x3800 0x3800 = 0x3D00 ∧
    ftmadLane 16 0 0x3800 0xB800 = 0x3D00 ∧
    ftmadLane 32 1 0x00000000 0x00000000 = 0xBE2AAAAB ∧
    ftmadLane 32 1 0x00000000 0x80000000 = 0xBF000000 ∧
    ftmadLane 32 2 0x00000000 0x80000000 = 0x3D2AAAA6 ∧
    ftmadLane 32 0 0x3F000000 0x3F000000 = 0x3FA00000 ∧
    ftmadLane 32 0 0x3F000000 0xBF000000 = 0x3FA00000 ∧
    ftmadLane 64 1 0x0000000000000000 0x0000000000000000 = 0xBFC5555555555543 ∧
    ftmadLane 64 2 0x0000000000000000 0x0000000000000000 = 0x3F8111111110F30C ∧
    ftmadLane 64 7 0x0000000000000000 0x8000000000000000 = 0xBDA8F76380FBB401 ∧
    ftmadLane 64 0 0x3FE0000000000000 0x3FE0000000000000 = 0x3FF4000000000000 ∧
    ftmadLane 64 0 0x3FE0000000000000 0xBFE0000000000000 = 0x3FF4000000000000 := by
  decide +kernel

def trigX : ZReg := trigZLanes 32 [0x3F800000, 0xBF800000, 0x3F000000, 0x40400000]
def trigY : ZReg := trigZLanes 32 [1, 0, 1, 2]
def trigYf : ZReg :=
  trigZLanes 32 [0x3F800000, 0x00000000, 0x3F800000, 0x40000000]

theorem sve_trig_vector_semantics :
    let sx := sveFtsmulZ 32 128 trigX trigY
    let tx := sveFtsselZ 32 128 trigX trigY
    let ux := sveFtmadZ 32 0 128 trigX trigYf
    sx.getLane 32 0 = 0xBF800000 ∧ sx.getLane 32 1 = 0x3F800000 ∧
    sx.getLane 32 2 = 0xBE800000 ∧ sx.getLane 32 3 = 0x41100000 ∧
    tx.getLane 32 0 = 0x3F800000 ∧ tx.getLane 32 1 = 0xBF800000 ∧
    tx.getLane 32 2 = 0x3F800000 ∧ tx.getLane 32 3 = 0xC0400000 ∧
    ux.getLane 32 0 = 0x40000000 ∧ ux.getLane 32 1 = 0x3F800000 ∧
    ux.getLane 32 2 = 0x3FC00000 ∧ ux.getLane 32 3 = 0x40E00000 := by
  native_decide

def trigExecState : State :=
  { pc := 0x2000
    sve := { vl := 128,
             p := fun _ => PReg.zero,
             z := fun j =>
               if j = (x 0) then trigX
               else if j = (x 1) then trigYf
               else ZReg.zero } }

theorem sve_trig_exec_steps :
    let s1 := match exec trigExecState (.vFp (.misc (.sveTrig 32 (.ftsmul (x 2) (x 0) (x 1))))) with
      | .running s => s
      | _ => {}
    let s2 := match exec trigExecState (.vFp (.misc (.sveTrig 32 (.ftssel (x 2) (x 0) (x 1))))) with
      | .running s => s
      | _ => {}
    let s3 := match exec trigExecState (.vFp (.misc (.sveTrig 32 (.ftmad 0 (x 0) (x 1))))) with
      | .running s => s
      | _ => {}
    s1.pc = 0x2004 ∧ (s1.sve.getZ (x 2)).getLane 32 0 = 0x3F800000 ∧
    (s1.sve.getZ (x 2)).getLane 32 2 = 0x3E800000 ∧
    s2.pc = 0x2004 ∧ (s2.sve.getZ (x 2)).getLane 32 0 = 0x3F800000 ∧
    (s2.sve.getZ (x 2)).getLane 32 2 = 0x3F000000 ∧
    s3.pc = 0x2004 ∧ (s3.sve.getZ (x 0)).getLane 32 0 = 0x40000000 ∧
    (s3.sve.getZ (x 0)).getLane 32 2 = 0x3FC00000 := by
  native_decide
