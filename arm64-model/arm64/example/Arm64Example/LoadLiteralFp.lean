-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FP/SIMD and integer literal loads: LDR S/D/Q, label and
    LDRSW Xt, label with positive and negative PC-relative imm19. -/

def llFp (bits : UInt32) (rt : Reg) (imm19 : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.ldrLiteralFp bits rt imm19)))

def llSw (rt : Reg) (imm19 : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.ldrLiteralSw rt imm19)))

def litFpEncodingSamples : List (Instr × UInt32) :=
  [ (llFp 32 (x 0) 1, 0x1C000020)
  , (llFp 64 (x 0) 1, 0x5C000020)
  , (llFp 128 (x 0) 1, 0x9C000020)
  , (llSw (x 0) 1, 0x98000020)
  , (llFp 32 (x 1) 0x7FFFF, 0x1CFFFFE1)
  , (llSw (x 31) 0x40000, 0x9880001F)
  ]

theorem literal_fp_encodings :
    litFpEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

def litFpMem : Memory :=
  let m := Memory.zero.write32 0x1008 0x3F800000
  let m := m.write32 0x100C 0x7FFFFFFF
  let m := m.write64 0x1010 0x3FF0000000000000
  let m := m.write64 0x1018 0x1111222233334444
  let m := m.write64 0x1020 0x5555666677778888
  m.write32 0x1028 0x80000001

def litFpState : State :=
  { pc := 0x1000, sp := 0x7FFF_F000
    flags := { n := true, z := false, c := true, v := false }
    mem := litFpMem }

def litFpRun (s : State) (i : Instr) : Option State :=
  match exec s i with
  | .running s' => some s'
  | _ => none

theorem literal_fp_execution :
    (litFpRun litFpState (llFp 32 (x 1) 2)).map (fun s => s.fp.getS (x 1)) =
      some 0x3F800000 ∧
    (litFpRun litFpState (llFp 32 (x 1) 2)).map (fun s => s.pc) = some 0x1004 ∧
    (litFpRun litFpState (llFp 32 (x 1) 2)).map (fun s => s.flags) =
      some litFpState.flags ∧
    (litFpRun litFpState (llFp 64 (x 2) 4)).map (fun s => s.fp.getD (x 2)) =
      some 0x3FF0000000000000 ∧
    (litFpRun litFpState (llFp 128 (x 3) 6)).map
        (fun s => (s.fp.getV (x 3)).lo) = some 0x1111222233334444 ∧
    (litFpRun litFpState (llFp 128 (x 3) 6)).map
        (fun s => (s.fp.getV (x 3)).hi) = some 0x5555666677778888 ∧
    (litFpRun litFpState (llSw (x 4) 3)).map (fun s => s.getReg (x 4)) =
      some 0x7FFFFFFF ∧
    (litFpRun litFpState (llSw (x 5) 10)).map (fun s => s.getReg (x 5)) =
      some 0xFFFFFFFF80000001 ∧
    (litFpRun { litFpState with pc := 0x1010 } (llFp 32 (x 6) 0x7FFFF)).map
        (fun s => s.fp.getS (x 6)) = some 0x7FFFFFFF ∧
    (litFpRun litFpState (llSw (x 7) 2)).map (fun s => s.getReg (x 1)) =
      some 0 := by
  native_decide

theorem literal_fp_not_fa64_or_streaming :
    instrUsesStreamingVl (llFp 32 (x 0) 1) = false ∧
    miscNeedsFa64 (.smeZtOp (.ldrLiteralFp 64 (x 0) 1)) = false ∧
    accessTrapOfMisc? ({} : MachineState) (.smeZtOp (.ldrLiteralSw (x 0) 1)) = none ∧
    accessTrapOfMisc? ({} : MachineState) (.smeZtOp (.ldrLiteralFp 128 (x 0) 1)) = none := by
  native_decide
