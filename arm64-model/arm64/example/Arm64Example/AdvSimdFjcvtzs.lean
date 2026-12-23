-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FJCVTZS: floating-point JavaScript convert to signed 32-bit fixed
    point, rounding toward zero, with modulo-2^32 wrapping and PSTATE.Z
    exactness flag. -/

def advFjcvtzs (rd rn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.vFjcvtzs rd rn)))

def fjEncodingSamples : List (Instr × UInt32) :=
  [ (advFjcvtzs (x 0) (x 1), 0x1E7E0020)
  , (advFjcvtzs (x 5) (x 7), 0x1E7E00E5)
  , (advFjcvtzs (x 31) (x 31), 0x1E7E03FF)
  ]

theorem adv_fjcvtzs_encodings :
    fjEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

def fjFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def fjRun (src : VReg) (instr : Instr) : UInt64 × Flags :=
  let s0 : State := { pc := 0x16000, fp := fjFp [(1, src)] }
  match exec s0 instr with
  | .running s' => (s'.getReg (x 0), s'.flags)
  | _ => (0, {})

def fjD0 : VReg := { lo := 0x405EF00000000000, hi := 0 }
def fjD1 : VReg := { lo := 0xC05EF00000000000, hi := 0 }
def fjD2 : VReg := { lo := 0x41E0000000000000, hi := 0 }
def fjD3 : VReg := { lo := 0x405EC00000000000, hi := 0 }
def fjD4 : VReg := { lo := 0x41F0000007B00000, hi := 0 }
def fjD5 : VReg := { lo := 0x7FF8000000000000, hi := 0 }
def fjD6 : VReg := { lo := 0x7FF0000000000000, hi := 0 }
def fjD7 : VReg := { lo := 0xFFF0000000000000, hi := 0 }
def fjD8 : VReg := { lo := 0x8000000000000000, hi := 0 }
def fjD9 : VReg := { lo := 0x3FE0000000000000, hi := 0 }
def fjD10 : VReg := { lo := 0xBFE0000000000000, hi := 0 }
def fjD11 : VReg := { lo := 0x7E37E43C8800759C, hi := 0 }
def fjD12 : VReg := { lo := 0xFE37E43C8800759C, hi := 0 }
def fjD13 : VReg := { lo := 0x0000000000000000, hi := 0 }
def fjD14 : VReg := { lo := 0x3FF0000000000000, hi := 0 }
def fjD15 : VReg := { lo := 0xBFF0000000000000, hi := 0 }
def fjD16 : VReg := { lo := 0x41DFFFFFFFC00000, hi := 0 }
def fjD17 : VReg := { lo := 0x41DFFFFFFFE00000, hi := 0 }
def fjD18 : VReg := { lo := 0xC1E0000000000000, hi := 0 }
def fjD19 : VReg := { lo := 0xC1E0000000200000, hi := 0 }
def fjD20 : VReg := { lo := 0xC1DFFFFFFFC00000, hi := 0 }
def fjD21 : VReg := { lo := 0x41F0000000000000, hi := 0 }
def fjD22 : VReg := { lo := 0xC1F0000000000000, hi := 0 }
def fjD23 : VReg := { lo := 0xC1EFFFFFFFE00000, hi := 0 }

def fjExecCheck : Bool :=
  fjRun fjD0
    (advFjcvtzs (x 0) (x 1)) ==
      (123, ⟨false, false, false, false⟩) &&
  fjRun fjD1
    (advFjcvtzs (x 0) (x 1)) ==
      (4294967173, ⟨false, false, false, false⟩) &&
  fjRun fjD2
    (advFjcvtzs (x 0) (x 1)) ==
      (2147483648, ⟨false, false, false, false⟩) &&
  fjRun fjD3
    (advFjcvtzs (x 0) (x 1)) ==
      (123, ⟨false, true, false, false⟩) &&
  fjRun fjD4
    (advFjcvtzs (x 0) (x 1)) ==
      (123, ⟨false, false, false, false⟩) &&
  fjRun fjD5
    (advFjcvtzs (x 0) (x 1)) ==
      (0, ⟨false, false, false, false⟩) &&
  fjRun fjD6
    (advFjcvtzs (x 0) (x 1)) ==
      (0, ⟨false, false, false, false⟩) &&
  fjRun fjD7
    (advFjcvtzs (x 0) (x 1)) ==
      (0, ⟨false, false, false, false⟩) &&
  fjRun fjD8
    (advFjcvtzs (x 0) (x 1)) ==
      (0, ⟨false, false, false, false⟩) &&
  fjRun fjD9
    (advFjcvtzs (x 0) (x 1)) ==
      (0, ⟨false, false, false, false⟩) &&
  fjRun fjD10
    (advFjcvtzs (x 0) (x 1)) ==
      (0, ⟨false, false, false, false⟩) &&
  fjRun fjD11
    (advFjcvtzs (x 0) (x 1)) ==
      (0, ⟨false, false, false, false⟩) &&
  fjRun fjD12
    (advFjcvtzs (x 0) (x 1)) ==
      (0, ⟨false, false, false, false⟩) &&
  fjRun fjD13
    (advFjcvtzs (x 0) (x 1)) ==
      (0, ⟨false, true, false, false⟩) &&
  fjRun fjD14
    (advFjcvtzs (x 0) (x 1)) ==
      (1, ⟨false, true, false, false⟩) &&
  fjRun fjD15
    (advFjcvtzs (x 0) (x 1)) ==
      (4294967295, ⟨false, true, false, false⟩) &&
  fjRun fjD16
    (advFjcvtzs (x 0) (x 1)) ==
      (2147483647, ⟨false, true, false, false⟩) &&
  fjRun fjD17
    (advFjcvtzs (x 0) (x 1)) ==
      (2147483647, ⟨false, false, false, false⟩) &&
  fjRun fjD18
    (advFjcvtzs (x 0) (x 1)) ==
      (2147483648, ⟨false, true, false, false⟩) &&
  fjRun fjD19
    (advFjcvtzs (x 0) (x 1)) ==
      (2147483647, ⟨false, false, false, false⟩) &&
  fjRun fjD20
    (advFjcvtzs (x 0) (x 1)) ==
      (2147483649, ⟨false, true, false, false⟩) &&
  fjRun fjD21
    (advFjcvtzs (x 0) (x 1)) ==
      (0, ⟨false, false, false, false⟩) &&
  fjRun fjD22
    (advFjcvtzs (x 0) (x 1)) ==
      (0, ⟨false, false, false, false⟩) &&
  fjRun fjD23
    (advFjcvtzs (x 0) (x 1)) ==
      (1, ⟨false, false, false, false⟩)

theorem adv_fjcvtzs_execution : fjExecCheck = true := by
  native_decide

theorem adv_fjcvtzs_access_requires_fa64 :
    miscNeedsFa64 (.smeZtOp (.vFjcvtzs (x 0) (x 1))) = true ∧
    instrNeedsFa64 (advFjcvtzs (x 0) (x 1)) = true := by
  native_decide
