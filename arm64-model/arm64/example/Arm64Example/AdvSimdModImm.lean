-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AdvSIMD modified immediate: MVNI (LSL/MSL), vector ORR/BIC immediate and MOVI regression. -/

def advModImm (kind : VModImmKind) (size : VecSize) (imm8 shift : UInt32) (rd : Reg) : Instr :=
  .vFp (.vModImm kind size imm8 shift rd)

def modImmEncodingSamples : List (Instr × UInt32) :=
  [ (advModImm .mvni .s2 0xAB 0 (x 0), 0x2F050560),
    (advModImm .mvni .s2 0xAB 8 (x 0), 0x2F052560),
    (advModImm .mvni .s2 0xAB 16 (x 0), 0x2F054560),
    (advModImm .mvni .s2 0xAB 24 (x 0), 0x2F056560),
    (advModImm .mvni .s4 0xAB 0 (x 0), 0x6F050560),
    (advModImm .mvni .s4 0xAB 8 (x 0), 0x6F052560),
    (advModImm .mvni .s4 0xAB 16 (x 0), 0x6F054560),
    (advModImm .mvni .s4 0xAB 24 (x 0), 0x6F056560),
    (advModImm .mvni .h4 0xAB 0 (x 0), 0x2F058560),
    (advModImm .mvni .h4 0xAB 8 (x 0), 0x2F05A560),
    (advModImm .mvni .h8 0xAB 0 (x 0), 0x6F058560),
    (advModImm .mvni .h8 0xAB 8 (x 0), 0x6F05A560),
    (advModImm .mvniMsl .s2 0xAB 8 (x 0), 0x2F05C560),
    (advModImm .mvniMsl .s2 0xAB 16 (x 0), 0x2F05D560),
    (advModImm .mvniMsl .s4 0xAB 8 (x 0), 0x6F05C560),
    (advModImm .mvniMsl .s4 0xAB 16 (x 0), 0x6F05D560),
    (advModImm .orr .s2 0xAB 0 (x 0), 0x0F051560),
    (advModImm .orr .s2 0xAB 8 (x 0), 0x0F053560),
    (advModImm .orr .s2 0xAB 16 (x 0), 0x0F055560),
    (advModImm .orr .s2 0xAB 24 (x 0), 0x0F057560),
    (advModImm .orr .s4 0xAB 0 (x 0), 0x4F051560),
    (advModImm .orr .s4 0xAB 8 (x 0), 0x4F053560),
    (advModImm .orr .s4 0xAB 16 (x 0), 0x4F055560),
    (advModImm .orr .s4 0xAB 24 (x 0), 0x4F057560),
    (advModImm .orr .h4 0xAB 0 (x 0), 0x0F059560),
    (advModImm .orr .h4 0xAB 8 (x 0), 0x0F05B560),
    (advModImm .orr .h8 0xAB 0 (x 0), 0x4F059560),
    (advModImm .orr .h8 0xAB 8 (x 0), 0x4F05B560),
    (advModImm .bic .s2 0xAB 0 (x 0), 0x2F051560),
    (advModImm .bic .s2 0xAB 8 (x 0), 0x2F053560),
    (advModImm .bic .s2 0xAB 16 (x 0), 0x2F055560),
    (advModImm .bic .s2 0xAB 24 (x 0), 0x2F057560),
    (advModImm .bic .s4 0xAB 0 (x 0), 0x6F051560),
    (advModImm .bic .s4 0xAB 8 (x 0), 0x6F053560),
    (advModImm .bic .s4 0xAB 16 (x 0), 0x6F055560),
    (advModImm .bic .s4 0xAB 24 (x 0), 0x6F057560),
    (advModImm .bic .h4 0xAB 0 (x 0), 0x2F059560),
    (advModImm .bic .h4 0xAB 8 (x 0), 0x2F05B560),
    (advModImm .bic .h8 0xAB 0 (x 0), 0x6F059560),
    (advModImm .bic .h8 0xAB 8 (x 0), 0x6F05B560),
    (.vMovi .b16 0xAB 0 (x 0), 0x4F05E560),
    (.vMovi .b8 0xAB 0 (x 0), 0x0F05E560),
    (.vMovi .h8 0xAB 8 (x 0), 0x4F05A560),
    (.vMovi .s4 0xAB 16 (x 0), 0x4F054560),
    (.vMovi .d2 0x1 0 (x 0), 0x6F00E420)
  ]

theorem adv_mod_imm_encodings :
    modImmEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

def modImmFp : FpState :=
  { regs := { v := fun i =>
      if i.val == 0 then { lo := 0x5A5A5A5A5A5A5A5A, hi := 0x5A5A5A5A5A5A5A5A }
      else {} } }

def modImmRun (fp : FpState) (instr : Instr) : FpState :=
  let s0 : State := { pc := 0x1000, fp := fp }
  match exec s0 instr with
  | .running s' => s'.fp
  | _ => {}

def modImmExecCases : List (Instr × UInt64 × UInt64) :=
  [ (advModImm .mvni .s2 0xAB 0 (x 0), 0xFFFFFF54FFFFFF54, 0x0000000000000000),
    (advModImm .mvni .s2 0xAB 8 (x 0), 0xFFFF54FFFFFF54FF, 0x0000000000000000),
    (advModImm .mvni .s2 0xAB 16 (x 0), 0xFF54FFFFFF54FFFF, 0x0000000000000000),
    (advModImm .mvni .s2 0xAB 24 (x 0), 0x54FFFFFF54FFFFFF, 0x0000000000000000),
    (advModImm .mvni .s4 0xAB 0 (x 0), 0xFFFFFF54FFFFFF54, 0xFFFFFF54FFFFFF54),
    (advModImm .mvni .s4 0xAB 8 (x 0), 0xFFFF54FFFFFF54FF, 0xFFFF54FFFFFF54FF),
    (advModImm .mvni .s4 0xAB 16 (x 0), 0xFF54FFFFFF54FFFF, 0xFF54FFFFFF54FFFF),
    (advModImm .mvni .s4 0xAB 24 (x 0), 0x54FFFFFF54FFFFFF, 0x54FFFFFF54FFFFFF),
    (advModImm .mvni .h4 0xAB 0 (x 0), 0xFF54FF54FF54FF54, 0x0000000000000000),
    (advModImm .mvni .h4 0xAB 8 (x 0), 0x54FF54FF54FF54FF, 0x0000000000000000),
    (advModImm .mvni .h8 0xAB 0 (x 0), 0xFF54FF54FF54FF54, 0xFF54FF54FF54FF54),
    (advModImm .mvni .h8 0xAB 8 (x 0), 0x54FF54FF54FF54FF, 0x54FF54FF54FF54FF),
    (advModImm .mvniMsl .s2 0xAB 8 (x 0), 0xFFFF5400FFFF5400, 0x0000000000000000),
    (advModImm .mvniMsl .s2 0xAB 16 (x 0), 0xFF540000FF540000, 0x0000000000000000),
    (advModImm .mvniMsl .s4 0xAB 8 (x 0), 0xFFFF5400FFFF5400, 0xFFFF5400FFFF5400),
    (advModImm .mvniMsl .s4 0xAB 16 (x 0), 0xFF540000FF540000, 0xFF540000FF540000),
    (advModImm .orr .s2 0xAB 0 (x 0), 0x5A5A5AFB5A5A5AFB, 0x0000000000000000),
    (advModImm .orr .s2 0xAB 8 (x 0), 0x5A5AFB5A5A5AFB5A, 0x0000000000000000),
    (advModImm .orr .s2 0xAB 16 (x 0), 0x5AFB5A5A5AFB5A5A, 0x0000000000000000),
    (advModImm .orr .s2 0xAB 24 (x 0), 0xFB5A5A5AFB5A5A5A, 0x0000000000000000),
    (advModImm .orr .s4 0xAB 0 (x 0), 0x5A5A5AFB5A5A5AFB, 0x5A5A5AFB5A5A5AFB),
    (advModImm .orr .s4 0xAB 8 (x 0), 0x5A5AFB5A5A5AFB5A, 0x5A5AFB5A5A5AFB5A),
    (advModImm .orr .s4 0xAB 16 (x 0), 0x5AFB5A5A5AFB5A5A, 0x5AFB5A5A5AFB5A5A),
    (advModImm .orr .s4 0xAB 24 (x 0), 0xFB5A5A5AFB5A5A5A, 0xFB5A5A5AFB5A5A5A),
    (advModImm .orr .h4 0xAB 0 (x 0), 0x5AFB5AFB5AFB5AFB, 0x0000000000000000),
    (advModImm .orr .h4 0xAB 8 (x 0), 0xFB5AFB5AFB5AFB5A, 0x0000000000000000),
    (advModImm .orr .h8 0xAB 0 (x 0), 0x5AFB5AFB5AFB5AFB, 0x5AFB5AFB5AFB5AFB),
    (advModImm .orr .h8 0xAB 8 (x 0), 0xFB5AFB5AFB5AFB5A, 0xFB5AFB5AFB5AFB5A),
    (advModImm .bic .s2 0xAB 0 (x 0), 0x5A5A5A505A5A5A50, 0x0000000000000000),
    (advModImm .bic .s2 0xAB 8 (x 0), 0x5A5A505A5A5A505A, 0x0000000000000000),
    (advModImm .bic .s2 0xAB 16 (x 0), 0x5A505A5A5A505A5A, 0x0000000000000000),
    (advModImm .bic .s2 0xAB 24 (x 0), 0x505A5A5A505A5A5A, 0x0000000000000000),
    (advModImm .bic .s4 0xAB 0 (x 0), 0x5A5A5A505A5A5A50, 0x5A5A5A505A5A5A50),
    (advModImm .bic .s4 0xAB 8 (x 0), 0x5A5A505A5A5A505A, 0x5A5A505A5A5A505A),
    (advModImm .bic .s4 0xAB 16 (x 0), 0x5A505A5A5A505A5A, 0x5A505A5A5A505A5A),
    (advModImm .bic .s4 0xAB 24 (x 0), 0x505A5A5A505A5A5A, 0x505A5A5A505A5A5A),
    (advModImm .bic .h4 0xAB 0 (x 0), 0x5A505A505A505A50, 0x0000000000000000),
    (advModImm .bic .h4 0xAB 8 (x 0), 0x505A505A505A505A, 0x0000000000000000),
    (advModImm .bic .h8 0xAB 0 (x 0), 0x5A505A505A505A50, 0x5A505A505A505A50),
    (advModImm .bic .h8 0xAB 8 (x 0), 0x505A505A505A505A, 0x505A505A505A505A),
    (.vMovi .b16 0xAB 0 (x 0), 0xABABABABABABABAB, 0xABABABABABABABAB),
    (.vMovi .b8 0xAB 0 (x 0), 0xABABABABABABABAB, 0x0000000000000000),
    (.vMovi .h8 0xAB 8 (x 0), 0xAB00AB00AB00AB00, 0xAB00AB00AB00AB00),
    (.vMovi .s4 0xAB 16 (x 0), 0x00AB000000AB0000, 0x00AB000000AB0000),
    (.vMovi .d2 0x1 0 (x 0), 0x00000000000000FF, 0x00000000000000FF)
  ]

theorem adv_mod_imm_execution :
    modImmExecCases.all (fun c =>
      let fp := modImmRun modImmFp c.1
      fp.getV (x 0) = { lo := c.2.1, hi := c.2.2 }) = true := by
  native_decide
