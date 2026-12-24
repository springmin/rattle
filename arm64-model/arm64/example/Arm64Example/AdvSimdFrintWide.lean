-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FRINT32Z/FRINT32X/FRINT64Z/FRINT64X scalar and vector rounding. -/

def advFrintWide (wide roundingX scalar : Bool) (size : VecSize) (rd rn : Reg) : Instr :=
  .vFp (.vFrintWide wide roundingX scalar size rd rn)

def frintWideEncodingSamples : List (Instr × UInt32) :=
  [ (advFrintWide false false true .s2 (x 0) (x 1), 0x1E284020),
    (advFrintWide false false true .d2 (x 0) (x 1), 0x1E684020),
    (advFrintWide false false false .s2 (x 0) (x 1), 0x0E21E820),
    (advFrintWide false false false .s4 (x 0) (x 1), 0x4E21E820),
    (advFrintWide false false false .d2 (x 0) (x 1), 0x4E61E820),
    (advFrintWide false true true .s2 (x 0) (x 1), 0x1E28C020),
    (advFrintWide false true true .d2 (x 0) (x 1), 0x1E68C020),
    (advFrintWide false true false .s2 (x 0) (x 1), 0x2E21E820),
    (advFrintWide false true false .s4 (x 0) (x 1), 0x6E21E820),
    (advFrintWide false true false .d2 (x 0) (x 1), 0x6E61E820),
    (advFrintWide true false true .s2 (x 0) (x 1), 0x1E294020),
    (advFrintWide true false true .d2 (x 0) (x 1), 0x1E694020),
    (advFrintWide true false false .s2 (x 0) (x 1), 0x0E21F820),
    (advFrintWide true false false .s4 (x 0) (x 1), 0x4E21F820),
    (advFrintWide true false false .d2 (x 0) (x 1), 0x4E61F820),
    (advFrintWide true true true .s2 (x 0) (x 1), 0x1E29C020),
    (advFrintWide true true true .d2 (x 0) (x 1), 0x1E69C020),
    (advFrintWide true true false .s2 (x 0) (x 1), 0x2E21F820),
    (advFrintWide true true false .s4 (x 0) (x 1), 0x6E21F820),
    (advFrintWide true true false .d2 (x 0) (x 1), 0x6E61F820)
  ]

theorem adv_frintwide_encodings :
    frintWideEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

def frintWideFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def frintWideRun (fp : FpState) (instr : Instr) : FpState :=
  let s0 : State := { pc := 0x1000, fp := fp }
  match exec s0 instr with
  | .running s' => s'.fp
  | _ => {}

def frintWideState : FpState :=
  frintWideFp [
    (1, { lo := 0x000000003FC00000, hi := 0 }),
    (2, { lo := 0x00000000BFC00000, hi := 0 }),
    (3, { lo := 0x000000007FC00001, hi := 0 }),
    (4, { lo := 0x000000005F000000, hi := 0 }),
    (5, { lo := 0x3FF8000000000000, hi := 0 }),
    (6, { lo := 0x7FF8000000000001, hi := 0 }),
    (7, { lo := 0x43E0000000000000, hi := 0 }),
    (8, { lo := 0x402000003FC00000, hi := 0xC0200000BFC00000 }),
    (9, { lo := 0x3FF8000000000000, hi := 0xC004000000000000 }),
    (10, { lo := 0x000000004F000000, hi := 0 }),
    (20, { lo := 0xFFFFFFFFFFFFFFFF, hi := 0xFFFFFFFFFFFFFFFF })
  ]

def frintWideExecCases : List (Instr × UInt64 × UInt64) :=
  [ (advFrintWide false false true .s2 (x 20) (x 1), 0x000000003F800000, 0x0000000000000000),
    (advFrintWide false true true .s2 (x 20) (x 1), 0x0000000040000000, 0x0000000000000000),
    (advFrintWide false false true .s2 (x 20) (x 2), 0x00000000BF800000, 0x0000000000000000),
    (advFrintWide false true true .s2 (x 20) (x 2), 0x00000000C0000000, 0x0000000000000000),
    (advFrintWide true false true .s2 (x 20) (x 10), 0x000000004F000000, 0x0000000000000000),
    (advFrintWide false true true .s2 (x 20) (x 10), 0x00000000CF000000, 0x0000000000000000),
    (advFrintWide true false true .s2 (x 20) (x 4), 0x00000000DF000000, 0x0000000000000000),
    (advFrintWide false true true .s2 (x 20) (x 3), 0x00000000CF000000, 0x0000000000000000),
    (advFrintWide false false true .d2 (x 20) (x 5), 0x3FF0000000000000, 0x0000000000000000),
    (advFrintWide false true true .d2 (x 20) (x 5), 0x4000000000000000, 0x0000000000000000),
    (advFrintWide true false true .d2 (x 20) (x 5), 0x3FF0000000000000, 0x0000000000000000),
    (advFrintWide true true true .d2 (x 20) (x 5), 0x4000000000000000, 0x0000000000000000),
    (advFrintWide false true true .d2 (x 20) (x 6), 0xC1E0000000000000, 0x0000000000000000),
    (advFrintWide false true true .d2 (x 20) (x 7), 0xC1E0000000000000, 0x0000000000000000),
    (advFrintWide true true true .d2 (x 20) (x 7), 0xC3E0000000000000, 0x0000000000000000),
    (advFrintWide false false false .s2 (x 20) (x 8), 0x400000003F800000, 0x0000000000000000),
    (advFrintWide false false false .s4 (x 20) (x 8), 0x400000003F800000, 0xC0000000BF800000),
    (advFrintWide false false false .d2 (x 20) (x 9), 0x3FF0000000000000, 0xC000000000000000),
    (advFrintWide false true false .s2 (x 20) (x 8), 0x4000000040000000, 0x0000000000000000),
    (advFrintWide false true false .s4 (x 20) (x 8), 0x4000000040000000, 0xC0000000C0000000),
    (advFrintWide false true false .d2 (x 20) (x 9), 0x4000000000000000, 0xC000000000000000),
    (advFrintWide true false false .s2 (x 20) (x 8), 0x400000003F800000, 0x0000000000000000),
    (advFrintWide true false false .s4 (x 20) (x 8), 0x400000003F800000, 0xC0000000BF800000),
    (advFrintWide true false false .d2 (x 20) (x 9), 0x3FF0000000000000, 0xC000000000000000),
    (advFrintWide true true false .s2 (x 20) (x 8), 0x4000000040000000, 0x0000000000000000),
    (advFrintWide true true false .s4 (x 20) (x 8), 0x4000000040000000, 0xC0000000C0000000),
    (advFrintWide true true false .d2 (x 20) (x 9), 0x4000000000000000, 0xC000000000000000)
  ]

theorem adv_frintwide_execution :
    frintWideExecCases.all (fun c =>
      let fp := frintWideRun frintWideState c.1
      fp.getV (x 20) = { lo := c.2.1, hi := c.2.2 }) = true := by
  native_decide
