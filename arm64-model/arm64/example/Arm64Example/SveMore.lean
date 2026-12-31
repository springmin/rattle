-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-- Encoding and round-trip checks for SVE shifts, MUL, FP arithmetic, compares and divide. -/
theorem sve_lsl_s_encodes :
    encode (.vFp (.misc (.sveShift .lsl 32 (x 0) (x 1) 3))) = 0x04639C20 := by
  decide +kernel

theorem sve_lsr_s_encodes :
    encode (.vFp (.misc (.sveShift .lsr 32 (x 0) (x 1) 2))) = 0x047E9420 := by
  decide +kernel

theorem sve_asr_s_encodes :
    encode (.vFp (.misc (.sveShift .asr 32 (x 0) (x 1) 2))) = 0x047E9020 := by
  decide +kernel

theorem sve_lsl_d_63_encodes :
    encode (.vFp (.misc (.sveShift .lsl 64 (x 0) (x 1) 63))) = 0x04FF9C20 := by
  decide +kernel

theorem sve_lsr_b_full_encodes :
    encode (.vFp (.misc (.sveShift .lsr 8 (x 0) (x 1) 8))) = 0x04289420 := by
  decide +kernel

theorem sve_mul_s_encodes :
    encode (.vFp (.misc (.sveMul 32 (x 0) (x 1) (x 2)))) = 0x04A26020 := by
  decide +kernel

theorem sve_mul_b_encodes :
    encode (.vFp (.misc (.sveMul 8 (x 0) (x 1) (x 2)))) = 0x04226020 := by
  decide +kernel

theorem sve_fadd_s_encodes :
    encode (.vFp (.misc (.sveFpBin .s4 .fadd (x 0) (x 1) (x 2)))) = 0x65820020 := by
  decide +kernel

theorem sve_fsub_s_encodes :
    encode (.vFp (.misc (.sveFpBin .s4 .fsub (x 0) (x 1) (x 2)))) = 0x65820420 := by
  decide +kernel

theorem sve_fmul_d_encodes :
    encode (.vFp (.misc (.sveFpBin .d2 .fmul (x 0) (x 1) (x 2)))) = 0x65C20820 := by
  decide +kernel

theorem sve_cmpeq_encodes :
    encode (.vFp (.misc (.sveCmp .eq 32 3 0 (x 1) (x 2)))) = 0x2482A023 := by
  decide +kernel

theorem sve_cmpne_encodes :
    encode (.vFp (.misc (.sveCmp .ne 32 3 0 (x 1) (x 2)))) = 0x2482A033 := by
  decide +kernel

theorem sve_cmpgt_encodes :
    encode (.vFp (.misc (.sveCmp .gt 32 2 3 (x 4) (x 5)))) = 0x24858C92 := by
  decide +kernel

theorem sve_cmplo_alias_decodes :
    decode? 0x24840CB2 =
      some (.vFp (.misc (.sveCmp .hi 32 2 3 (x 5) (x 4)))) := by
  decide +kernel

theorem sve_sdiv_encodes :
    encode (.vFp (.misc (.sveDiv false 32 0 (x 4) (x 5)))) = 0x049400A4 := by
  decide +kernel

theorem sve_udiv_encodes :
    encode (.vFp (.misc (.sveDiv true 32 0 (x 4) (x 5)))) = 0x049500A4 := by
  decide +kernel

theorem sve_lsl_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveShift .lsl 32 (x 0) (x 1) 3)))) =
      some (.vFp (.misc (.sveShift .lsl 32 (x 0) (x 1) 3))) := by
  decide +kernel

theorem sve_lsl_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveShift .lsl 64 (x 0) (x 1) 63)))) =
      some (.vFp (.misc (.sveShift .lsl 64 (x 0) (x 1) 63))) := by
  decide +kernel

theorem sve_lsr_b_full_roundtrip :
    decode? (encode (.vFp (.misc (.sveShift .lsr 8 (x 0) (x 1) 8)))) =
      some (.vFp (.misc (.sveShift .lsr 8 (x 0) (x 1) 8))) := by
  decide +kernel

theorem sve_asr_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveShift .asr 16 (x 2) (x 3) 15)))) =
      some (.vFp (.misc (.sveShift .asr 16 (x 2) (x 3) 15))) := by
  decide +kernel

theorem sve_mul_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveMul 32 (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.sveMul 32 (x 0) (x 1) (x 2)))) := by
  decide +kernel

theorem sve_fmul_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpBin .d2 .fmul (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.sveFpBin .d2 .fmul (x 0) (x 1) (x 2)))) := by
  decide +kernel

theorem sve_cmpeq_roundtrip :
    decode? (encode (.vFp (.misc (.sveCmp .eq 32 3 0 (x 1) (x 2))))) =
      some (.vFp (.misc (.sveCmp .eq 32 3 0 (x 1) (x 2)))) := by
  decide +kernel

theorem sve_cmpgt_roundtrip :
    decode? (encode (.vFp (.misc (.sveCmp .gt 32 2 3 (x 4) (x 5))))) =
      some (.vFp (.misc (.sveCmp .gt 32 2 3 (x 4) (x 5)))) := by
  decide +kernel

theorem sve_sdiv_roundtrip :
    decode? (encode (.vFp (.misc (.sveDiv false 32 0 (x 4) (x 5))))) =
      some (.vFp (.misc (.sveDiv false 32 0 (x 4) (x 5)))) := by
  decide +kernel

theorem sve_udiv_roundtrip :
    decode? (encode (.vFp (.misc (.sveDiv true 32 0 (x 4) (x 5))))) =
      some (.vFp (.misc (.sveDiv true 32 0 (x 4) (x 5)))) := by
  decide +kernel

/-! SVE2 DUP lane, MLA/MLS, SMULH/UMULH, EXT, EOR3, predicated min/max and SME control. -/

theorem sve_dup_s_encodes :
    encode (.vFp (.misc (.sveDupLane 32 (x 0) (x 1) 3))) = 0x053C2020 := by
  decide +kernel

theorem sve_dup_b_encodes :
    encode (.vFp (.misc (.sveDupLane 8 (x 0) (x 1) 7))) = 0x052F2020 := by
  decide +kernel

theorem sve_mla_encodes :
    encode (.vFp (.misc (.sveMla false 32 0 (x 0) (x 1) (x 2)))) = 0x04824020 := by
  decide +kernel

theorem sve_mls_encodes :
    encode (.vFp (.misc (.sveMla true 32 0 (x 0) (x 1) (x 2)))) = 0x04826020 := by
  decide +kernel

theorem sve_smulh_s_encodes :
    encode (.vFp (.misc (.sveMulh true 32 (x 0) (x 1) (x 2)))) = 0x04A26820 := by
  decide +kernel

theorem sve_umulh_s_encodes :
    encode (.vFp (.misc (.sveMulh false 32 (x 0) (x 1) (x 2)))) = 0x04A26C20 := by
  decide +kernel

theorem sve_smulh_d_encodes :
    encode (.vFp (.misc (.sveMulh true 64 (x 0) (x 1) (x 2)))) = 0x04E26820 := by
  decide +kernel

theorem sve_ext_encodes :
    encode (.vFp (.misc (.sveExt (x 0) (x 1) 3))) = 0x05200C20 := by
  decide +kernel

theorem sve_ext_hi_encodes :
    encode (.vFp (.misc (.sveExt (x 2) (x 3) 5))) = 0x05201462 := by
  decide +kernel

theorem sve_eor3_encodes :
    encode (.vFp (.misc (.sveEor3 (x 1) (x 2) (x 3)))) = 0x04223861 := by
  decide +kernel

theorem sve_smax_encodes :
    encode (.vFp (.misc (.svePredBin 0 32 .smax (x 1) (x 2)))) = 0x04880041 := by
  decide +kernel

theorem sve_umax_encodes :
    encode (.vFp (.misc (.svePredBin 0 32 .umax (x 1) (x 2)))) = 0x04890041 := by
  decide +kernel

theorem sve_smin_encodes :
    encode (.vFp (.misc (.svePredBin 0 32 .smin (x 1) (x 2)))) = 0x048A0041 := by
  decide +kernel

theorem sve_umin_encodes :
    encode (.vFp (.misc (.svePredBin 0 32 .umin (x 1) (x 2)))) = 0x048B0041 := by
  decide +kernel

theorem sve_dup_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveDupLane 32 (x 0) (x 1) 3)))) =
      some (.vFp (.misc (.sveDupLane 32 (x 0) (x 1) 3))) := by
  decide +kernel

theorem sve_mla_roundtrip :
    decode? (encode (.vFp (.misc (.sveMla false 32 0 (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.sveMla false 32 0 (x 0) (x 1) (x 2)))) := by
  decide +kernel

theorem sve_mulh_roundtrip :
    decode? (encode (.vFp (.misc (.sveMulh false 32 (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.sveMulh false 32 (x 0) (x 1) (x 2)))) := by
  decide +kernel

theorem sve_ext_roundtrip :
    decode? (encode (.vFp (.misc (.sveExt (x 0) (x 1) 3)))) =
      some (.vFp (.misc (.sveExt (x 0) (x 1) 3))) := by
  decide +kernel

theorem sve_eor3_roundtrip :
    decode? (encode (.vFp (.misc (.sveEor3 (x 1) (x 2) (x 3))))) =
      some (.vFp (.misc (.sveEor3 (x 1) (x 2) (x 3)))) := by
  decide +kernel

theorem sve_smax_roundtrip :
    decode? (encode (.vFp (.misc (.svePredBin 0 32 .smax (x 1) (x 2))))) =
      some (.vFp (.misc (.svePredBin 0 32 .smax (x 1) (x 2)))) := by
  decide +kernel

theorem sve_mulh_lane_signed_example :
    sveMulhLane true 32 0xFFFFFFFF 2 = 0xFFFFFFFF := by
  decide +kernel

theorem sve_mulh_lane_unsigned_example :
    sveMulhLane false 32 0xFFFFFFFF 2 = 1 := by
  decide +kernel

theorem sme_smstart_encodes :
    encode (.vFp (.misc (.smeControl true true true))) = 0xD503477F := by
  decide +kernel

theorem sme_smstart_sm_encodes :
    encode (.vFp (.misc (.smeControl true true false))) = 0xD503437F := by
  decide +kernel

theorem sme_smstart_za_encodes :
    encode (.vFp (.misc (.smeControl true false true))) = 0xD503457F := by
  decide +kernel

theorem sme_smstop_encodes :
    encode (.vFp (.misc (.smeControl false true true))) = 0xD503467F := by
  decide +kernel

theorem sme_smstop_sm_encodes :
    encode (.vFp (.misc (.smeControl false true false))) = 0xD503427F := by
  decide +kernel

theorem sme_smstop_za_encodes :
    encode (.vFp (.misc (.smeControl false false true))) = 0xD503447F := by
  decide +kernel

theorem sme_zero_za_encodes :
    encode (.vFp (.misc .smeZeroZa)) = 0xC00800FF := by
  decide +kernel

theorem sme_smstart_roundtrip :
    decode? (encode (.vFp (.misc (.smeControl true true true)))) =
      some (.vFp (.misc (.smeControl true true true))) := by
  decide +kernel

theorem sme_zero_za_roundtrip :
    decode? (encode (.vFp (.misc .smeZeroZa))) =
      some (.vFp (.misc .smeZeroZa)) := by
  decide +kernel

theorem sme_svcr_code : SysRegId.svcr.code = 0xD53B4240 := by
  decide +kernel

theorem sme_svcr_msr_mrs :
    let m : MachineState := {}
    let m' := writeSysReg m .svcr 3
    readSysReg m' .svcr = 3 ∧ m'.cpu.sme.sm = true ∧ m'.cpu.sme.zaActive = true := by
  decide +kernel

def smeRunStart : State :=
  match exec { pc := 0 } (.vFp (.misc (.smeControl true true true))) with
  | .running s => s
  | _ => {}

theorem sme_smstart_sets_svcr :
    smeRunStart.sme.svcr = 3 ∧ smeRunStart.pc = 4 := by
  decide +kernel

/-! SME ZA tile MOVA and LD1/ST1 encoding, decoding and element round-trips. -/

theorem sme_mova_read_s_encodes :
    encode (.vFp (.misc (.smeMova false 32 false 0 (x 12) 0 0 (x 0)))) = 0xC0820000 := by
  decide +kernel

theorem sme_mova_write_s_encodes :
    encode (.vFp (.misc (.smeMova true 32 false 0 (x 12) 0 0 (x 0)))) = 0xC0800000 := by
  decide +kernel

theorem sme_mova_read_tile1_encodes :
    encode (.vFp (.misc (.smeMova false 32 false 1 (x 12) 0 0 (x 0)))) = 0xC0820080 := by
  decide +kernel

theorem sme_mova_read_vertical_encodes :
    encode (.vFp (.misc (.smeMova false 32 true 0 (x 12) 0 0 (x 0)))) = 0xC0828000 := by
  decide +kernel

theorem sme_mova_read_w13_encodes :
    encode (.vFp (.misc (.smeMova false 32 false 0 (x 13) 0 0 (x 0)))) = 0xC0822000 := by
  decide +kernel

theorem sme_mova_read_p1_encodes :
    encode (.vFp (.misc (.smeMova false 32 false 0 (x 12) 0 1 (x 0)))) = 0xC0820400 := by
  decide +kernel

theorem sme_mova_read_imm1_encodes :
    encode (.vFp (.misc (.smeMova false 32 false 0 (x 12) 1 0 (x 0)))) = 0xC0820020 := by
  decide +kernel

theorem sme_mova_read_b_encodes :
    encode (.vFp (.misc (.smeMova false 8 false 0 (x 12) 0 0 (x 0)))) = 0xC0020000 := by
  decide +kernel

theorem sme_mova_read_d_encodes :
    encode (.vFp (.misc (.smeMova false 64 false 0 (x 12) 0 0 (x 0)))) = 0xC0C20000 := by
  decide +kernel

theorem sme_ld1w_za_encodes :
    encode (.vFp (.misc (.smeZaMem true 32 false 0 (x 12) 0 0 (x 0) (x 31)))) = 0xE09F0000 := by
  decide +kernel

theorem sme_st1w_za_encodes :
    encode (.vFp (.misc (.smeZaMem false 32 false 0 (x 12) 0 0 (x 0) (x 31)))) = 0xE0BF0000 := by
  decide +kernel

theorem sme_ld1b_za_encodes :
    encode (.vFp (.misc (.smeZaMem true 8 false 0 (x 12) 0 0 (x 0) (x 31)))) = 0xE01F0000 := by
  decide +kernel

theorem sme_ld1d_za_encodes :
    encode (.vFp (.misc (.smeZaMem true 64 false 0 (x 12) 0 0 (x 0) (x 31)))) = 0xE0DF0000 := by
  decide +kernel

theorem sme_ld1w_za_full_encodes :
    encode (.vFp (.misc (.smeZaMem true 32 true 3 (x 13) 3 5 (x 7) (x 31)))) = 0xE09FB4EF := by
  decide +kernel

theorem sme_mova_read_roundtrip :
    decode? (encode (.vFp (.misc (.smeMova false 32 true 3 (x 14) 2 6 (x 7))))) =
      some (.vFp (.misc (.smeMova false 32 true 3 (x 14) 2 6 (x 7)))) := by
  decide +kernel

theorem sme_mova_write_roundtrip :
    decode? (encode (.vFp (.misc (.smeMova true 64 false 5 (x 15) 1 4 (x 9))))) =
      some (.vFp (.misc (.smeMova true 64 false 5 (x 15) 1 4 (x 9)))) := by
  decide +kernel

theorem sme_ld1w_za_roundtrip :
    decode? (encode (.vFp (.misc (.smeZaMem true 32 true 3 (x 13) 3 5 (x 7) (x 31))))) =
      some (.vFp (.misc (.smeZaMem true 32 true 3 (x 13) 3 5 (x 7) (x 31)))) := by
  decide +kernel

theorem sme_st1d_za_roundtrip :
    decode? (encode (.vFp (.misc (.smeZaMem false 64 false 7 (x 15) 1 2 (x 3) (x 31))))) =
      some (.vFp (.misc (.smeZaMem false 64 false 7 (x 15) 1 2 (x 3) (x 31)))) := by
  decide +kernel

theorem sme_row_elem_roundtrip :
    smeRowGetElem (smeRowSetElem ZReg.zero 0x11223344 4 4) 4 4 = 0x11223344 := by
  decide +kernel

def smeElemTest : SmeState :=
  ({} : SmeState).setElem true 32 128 0 0 0 1 0xAABBCCDD

theorem sme_elem_roundtrip :
    smeElemTest.getElem true 32 128 0 0 0 1 = 0xAABBCCDD := by
  decide +kernel

/-! SME2 MOVAZ and ZT0 load/store. -/

theorem sme_movaz_s_encodes :
    encode (.vFp (.misc (.smeMovaz 32 false 0 (x 12) 0 (x 0)))) = 0xC0820200 := by
  decide +kernel

theorem sme_movaz_b_encodes :
    encode (.vFp (.misc (.smeMovaz 8 false 0 (x 12) 0 (x 0)))) = 0xC0020200 := by
  decide +kernel

theorem sme_movaz_d_encodes :
    encode (.vFp (.misc (.smeMovaz 64 false 0 (x 12) 0 (x 0)))) = 0xC0C20200 := by
  decide +kernel

theorem sme_movaz_full_encodes :
    encode (.vFp (.misc (.smeMovaz 32 true 1 (x 15) 1 (x 1)))) = 0xC082E2A1 := by
  decide +kernel

theorem sme_zt0_load_encodes :
    encode (.vFp (.misc (.smeZtOp (.loadMem (x 0))))) = 0xE11F8000 := by
  decide +kernel

theorem sme_zt0_store_encodes :
    encode (.vFp (.misc (.smeZtOp (.storeMem (x 7))))) = 0xE13F80E0 := by
  decide +kernel

theorem sme_movaz_roundtrip :
    decode? (encode (.vFp (.misc (.smeMovaz 32 true 1 (x 15) 1 (x 1))))) =
      some (.vFp (.misc (.smeMovaz 32 true 1 (x 15) 1 (x 1)))) := by
  decide +kernel

theorem sme_zt0_load_roundtrip :
    decode? (encode (.vFp (.misc (.smeZtOp (.loadMem (x 7)))))) =
      some (.vFp (.misc (.smeZtOp (.loadMem (x 7))))) := by
  decide +kernel

theorem sme_zt0_store_roundtrip :
    decode? (encode (.vFp (.misc (.smeZtOp (.storeMem (x 5)))))) =
      some (.vFp (.misc (.smeZtOp (.storeMem (x 5))))) := by
  decide +kernel

theorem sme_zt0_store_load_word :
    let zt := (ZReg.zero.setWord 0 0x1122334455667788)
    let m := smeStoreZt0Mem zt Memory.zero 0x1000
    m.read64 0x1000 = 0x1122334455667788 := by
  decide +kernel

/-! SME ADDHA/ADDVA vector-to-tile arithmetic. -/

theorem sme_addha_encodes :
    encode (.vFp (.misc (.smeAddZa false 0 0 0 (x 0)))) = 0xC0900000 := by
  decide +kernel

theorem sme_addva_encodes :
    encode (.vFp (.misc (.smeAddZa true 0 0 0 (x 0)))) = 0xC0910000 := by
  decide +kernel

theorem sme_addha_full_encodes :
    encode (.vFp (.misc (.smeAddZa false 1 2 3 (x 4)))) = 0xC0906881 := by
  decide +kernel

theorem sme_addva_full_encodes :
    encode (.vFp (.misc (.smeAddZa true 1 2 3 (x 4)))) = 0xC0916881 := by
  decide +kernel

theorem sme_addha_roundtrip :
    decode? (encode (.vFp (.misc (.smeAddZa false 1 2 3 (x 4))))) =
      some (.vFp (.misc (.smeAddZa false 1 2 3 (x 4)))) := by
  decide +kernel

theorem sme_addva_roundtrip :
    decode? (encode (.vFp (.misc (.smeAddZa true 1 2 3 (x 4))))) =
      some (.vFp (.misc (.smeAddZa true 1 2 3 (x 4)))) := by
  decide +kernel

/-! SME SMOPA/UMOPA/SUMOPA/USMOPA outer-product accumulate into 32-bit ZA tiles. -/

theorem sme_smopa_encodes :
    encode (.vFp (.misc (.smeMopa true true false 8 32 0 0 0 (x 0) (x 0)))) = 0xA0800000 := by
  decide +kernel

theorem sme_umopa_encodes :
    encode (.vFp (.misc (.smeMopa false false false 8 32 0 0 0 (x 0) (x 0)))) = 0xA1A00000 := by
  decide +kernel

theorem sme_sumopa_encodes :
    encode (.vFp (.misc (.smeMopa true false false 8 32 0 0 0 (x 0) (x 0)))) = 0xA0A00000 := by
  decide +kernel

theorem sme_usmopa_encodes :
    encode (.vFp (.misc (.smeMopa false true false 8 32 0 0 0 (x 0) (x 0)))) = 0xA1800000 := by
  decide +kernel

theorem sme_smopa_full_encodes :
    encode (.vFp (.misc (.smeMopa true true false 8 32 1 2 3 (x 4) (x 5)))) = 0xA0856881 := by
  decide +kernel

theorem sme_smopa_h_encodes :
    encode (.vFp (.misc (.smeMopa true true false 16 32 0 2 2 (x 6) (x 7)))) = 0xA08748C8 := by
  decide +kernel

theorem sme_smopa_roundtrip :
    decode? (encode (.vFp (.misc (.smeMopa true true false 8 32 1 2 3 (x 4) (x 5))))) =
      some (.vFp (.misc (.smeMopa true true false 8 32 1 2 3 (x 4) (x 5)))) := by
  decide +kernel

theorem sme_umopa_roundtrip :
    decode? (encode (.vFp (.misc (.smeMopa false false false 16 32 0 1 2 (x 7) (x 8))))) =
      some (.vFp (.misc (.smeMopa false false false 16 32 0 1 2 (x 7) (x 8)))) := by
  decide +kernel

theorem sme_sumopa_roundtrip :
    decode? (encode (.vFp (.misc (.smeMopa true false false 8 32 3 4 5 (x 6) (x 7))))) =
      some (.vFp (.misc (.smeMopa true false false 8 32 3 4 5 (x 6) (x 7)))) := by
  decide +kernel

theorem sme_usmopa_roundtrip :
    decode? (encode (.vFp (.misc (.smeMopa false true false 8 32 2 1 0 (x 3) (x 4))))) =
      some (.vFp (.misc (.smeMopa false true false 8 32 2 1 0 (x 3) (x 4)))) := by
  decide +kernel

/-! SME2 LUTI2/LUTI4 lookup-table instructions using ZT0. -/

theorem sme_luti2_b_encodes :
    encode (.vFp (.misc (.smeLuti false 8 1 0 (x 0) (x 4)))) = 0xC0CC0080 := by
  decide +kernel

theorem sme_luti2_x2_encodes :
    encode (.vFp (.misc (.smeLuti false 8 2 0 (x 0) (x 4)))) = 0xC08C4080 := by
  decide +kernel

theorem sme_luti2_x4_encodes :
    encode (.vFp (.misc (.smeLuti false 8 4 0 (x 0) (x 0)))) = 0xC08C8000 := by
  decide +kernel

theorem sme_luti4_b_encodes :
    encode (.vFp (.misc (.smeLuti true 8 1 0 (x 0) (x 4)))) = 0xC0CA0080 := by
  decide +kernel

theorem sme_luti4_s_encodes :
    encode (.vFp (.misc (.smeLuti true 32 1 0 (x 0) (x 4)))) = 0xC0CA2080 := by
  decide +kernel

theorem sme_luti2_h_imm1_encodes :
    encode (.vFp (.misc (.smeLuti false 16 1 1 (x 0) (x 0)))) = 0xC0CC5000 := by
  decide +kernel

theorem sme_luti2_roundtrip :
    decode? (encode (.vFp (.misc (.smeLuti false 8 2 1 (x 2) (x 4))))) =
      some (.vFp (.misc (.smeLuti false 8 2 1 (x 2) (x 4)))) := by
  decide +kernel

theorem sme_luti4_roundtrip :
    decode? (encode (.vFp (.misc (.smeLuti true 32 1 3 (x 7) (x 9))))) =
      some (.vFp (.misc (.smeLuti true 32 1 3 (x 7) (x 9)))) := by
  decide +kernel

theorem sme_luti4_x4_roundtrip :
    decode? (encode (.vFp (.misc (.smeLuti true 16 4 1 (x 4) (x 8))))) =
      some (.vFp (.misc (.smeLuti true 16 4 1 (x 4) (x 8)))) := by
  decide +kernel

theorem sme_bit_slice_example :
    smeBitSlice (sveReplicateZ 8 128 0x55) 128 0 2 = 1 ∧
    smeBitSlice (sveReplicateZ 8 128 0x55) 128 2 2 = 1 := by
  decide +kernel

theorem sme_luti2_lane_example :
    let zt0 := sveReplicateZ 8 512 0x55
    let src := sveReplicateZ 8 128 0x55
    smeLutiLane false 8 128 0 3 0 src zt0 = 0x55 := by
  decide +kernel

/-! Additional load/store, SIMD and 32-bit shift encodings exercised by real programs. -/

theorem ldr_w_sxtw_scaled_encodes :
    encode (.vFp (.misc (.memRegOffset 32 true false false (x 8) (x 20) (x 8) 6 true))) =
      0xB868DA88 := by
  decide +kernel

theorem ldrb_w_uxtw_encodes :
    encode (.vFp (.misc (.memRegOffset 8 true false false (x 12) (x 21) (x 9) 2 false))) =
      0x38694AAC := by
  decide +kernel

theorem ldur_q_encodes :
    encode (.vFp (.misc (.qUnscaled true (x 0) (x 9) 36))) = 0x3CC24120 := by
  decide +kernel

theorem stur_q_encodes :
    encode (.vFp (.misc (.qUnscaled false (x 0) (x 9) 36))) = 0x3C824120 := by
  decide +kernel

theorem strb_post_encodes :
    encode (.vFp (.misc (.byteMemIndexed false false false 8 .post (x 12) (x 11) 1))) =
      0x3800156C := by
  decide +kernel

theorem ldrb_post_encodes :
    encode (.vFp (.misc (.byteMemIndexed true false false 8 .post (x 12) (x 11) 1))) =
      0x3840156C := by
  decide +kernel

theorem ldrsb_x_post_encodes :
    encode (.vFp (.misc (.byteMemIndexed true true true 8 .post (x 12) (x 11) 1))) =
      0x3880156C := by
  decide +kernel

theorem dup_v1_2d_encodes :
    encode (.vFp (.misc (.vdupGpr 64 (x 1) (x 9)))) = 0x4E080D21 := by
  decide +kernel

theorem ushl_v0_2d_encodes :
    encode (.vFp (.misc (.vShiftVec true .d2 (x 0) (x 1) (x 0)))) = 0x6EE04420 := by
  decide +kernel

theorem sshl_v0_16b_encodes :
    encode (.vFp (.misc (.vShiftVec false .b16 (x 0) (x 1) (x 0)))) = 0x4E204420 := by
  decide +kernel

theorem xtn_v0_2s_encodes :
    encode (.vFp (.misc (.vxtn false 32 (x 0) (x 0)))) = 0x0EA12800 := by
  decide +kernel

theorem xtn2_v0_4s_encodes :
    encode (.vFp (.misc (.vxtn true 32 (x 0) (x 0)))) = 0x4EA12800 := by
  decide +kernel

theorem shll_v18_4s_encodes :
    encode (.vFp (.misc (.vshll false 16 (x 18) (x 6)))) = 0x2E6138D2 := by
  decide +kernel

theorem shll2_v19_4s_encodes :
    encode (.vFp (.misc (.vshll true 16 (x 19) (x 7)))) = 0x6E6138F3 := by
  decide +kernel

theorem orr_v0_8b_encodes :
    encode (.vFp (.misc (.vBitwiseQ0 1 (x 0) (x 0) (x 1)))) = 0x0EA11C00 := by
  decide +kernel

theorem mem_reg_offset_roundtrip :
    decode? (encode (.vFp (.misc (.memRegOffset 32 true false false (x 8) (x 20) (x 8) 6 true)))) =
      some (.vFp (.misc (.memRegOffset 32 true false false (x 8) (x 20) (x 8) 6 true))) := by
  decide +kernel

theorem ldur_q_roundtrip :
    decode? (encode (.vFp (.misc (.qUnscaled true (x 0) (x 9) 36)))) =
      some (.vFp (.misc (.qUnscaled true (x 0) (x 9) 36))) := by
  decide +kernel

theorem strb_post_roundtrip :
    decode? (encode (.vFp (.misc (.byteMemIndexed false false false 8 .post (x 12) (x 11) 1)))) =
      some (.vFp (.misc (.byteMemIndexed false false false 8 .post (x 12) (x 11) 1))) := by
  decide +kernel

theorem dup_gpr_roundtrip :
    decode? (encode (.vFp (.misc (.vdupGpr 64 (x 1) (x 9))))) =
      some (.vFp (.misc (.vdupGpr 64 (x 1) (x 9)))) := by
  decide +kernel

theorem vshift_vec_roundtrip :
    decode? (encode (.vFp (.misc (.vShiftVec true .d2 (x 0) (x 1) (x 0))))) =
      some (.vFp (.misc (.vShiftVec true .d2 (x 0) (x 1) (x 0)))) := by
  decide +kernel

theorem vxtn_roundtrip :
    decode? (encode (.vFp (.misc (.vxtn true 32 (x 0) (x 0))))) =
      some (.vFp (.misc (.vxtn true 32 (x 0) (x 0)))) := by
  decide +kernel

theorem vshll_roundtrip :
    decode? (encode (.vFp (.misc (.vshll true 16 (x 19) (x 7))))) =
      some (.vFp (.misc (.vshll true 16 (x 19) (x 7)))) := by
  decide +kernel

theorem vbitwise_q0_roundtrip :
    decode? (encode (.vFp (.misc (.vBitwiseQ0 1 (x 0) (x 0) (x 1))))) =
      some (.vFp (.misc (.vBitwiseQ0 1 (x 0) (x 0) (x 1)))) := by
  decide +kernel

theorem ror32_example :
    shiftValue32 .ror 0x00000018 17 = 0x000C0000 ∧
    shiftValue32 .ror 0x00000018 19 = 0x00030000 := by
  decide +kernel

/-! SVE/SVE2 permute, select, predicate count, VL scalar arithmetic, saturating arithmetic
and widening unpack encodings, round-trips and semantic checks. -/

theorem sve_zip1_b_encodes :
    encode (.vFp (.misc (.svePerm .zip1 8 (x 5) (x 10) (x 20)))) = 0x05346145 := by
  decide +kernel

theorem sve_zip2_b_encodes :
    encode (.vFp (.misc (.svePerm .zip2 8 (x 5) (x 10) (x 20)))) = 0x05346545 := by
  decide +kernel

theorem sve_uzp1_h_encodes :
    encode (.vFp (.misc (.svePerm .uzp1 16 (x 5) (x 10) (x 20)))) = 0x05746945 := by
  decide +kernel

theorem sve_uzp2_d_encodes :
    encode (.vFp (.misc (.svePerm .uzp2 64 (x 5) (x 10) (x 20)))) = 0x05F46D45 := by
  decide +kernel

theorem sve_trn1_s_encodes :
    encode (.vFp (.misc (.svePerm .trn1 32 (x 5) (x 10) (x 20)))) = 0x05B47145 := by
  decide +kernel

theorem sve_trn2_b_encodes :
    encode (.vFp (.misc (.svePerm .trn2 8 (x 5) (x 10) (x 20)))) = 0x05347545 := by
  decide +kernel

theorem sve_rev_b_encodes :
    encode (.vFp (.misc (.sveRev 8 (x 5) (x 10)))) = 0x05383945 := by
  decide +kernel

theorem sve_rev_s_encodes :
    encode (.vFp (.misc (.sveRev 32 (x 5) (x 10)))) = 0x05B83945 := by
  decide +kernel

theorem sve_sel_s_encodes :
    encode (.vFp (.misc (.sveSel (.single 32 3 (x 5) (x 10) (x 20))))) = 0x05B4CD45 := by
  decide +kernel

theorem sve_cntp_b_encodes :
    encode (.vFp (.misc (.svePredCount (.cntp 8 (x 5) 3 10)))) = 0x25208D45 := by
  decide +kernel

theorem sve_cntp_s_encodes :
    encode (.vFp (.misc (.svePredCount (.cntp 32 (x 5) 3 10)))) = 0x25A08D45 := by
  decide +kernel

theorem sve_rdvl_1_encodes :
    encode (.vFp (.misc (.sveRdvl (x 5) 1))) = 0x04BF5025 := by
  decide +kernel

theorem sve_rdvl_neg32_encodes :
    encode (.vFp (.misc (.sveRdvl (x 5) 32))) = 0x04BF5405 := by
  decide +kernel

theorem sve_addvl_2_encodes :
    encode (.vFp (.misc (.sveAddvl (x 5) (x 10) 2))) = 0x042A5045 := by
  decide +kernel

theorem sve_addvl_neg3_encodes :
    encode (.vFp (.misc (.sveAddvl (x 5) (x 10) 61))) = 0x042A57A5 := by
  decide +kernel

theorem sve_sqadd_b_encodes :
    encode (.vFp (.misc (.sveSatArith .sqadd 8 (x 5) (x 10) (x 20)))) = 0x04341145 := by
  decide +kernel

theorem sve_uqadd_s_encodes :
    encode (.vFp (.misc (.sveSatArith .uqadd 32 (x 5) (x 10) (x 20)))) = 0x04B41545 := by
  decide +kernel

theorem sve_sqsub_s_encodes :
    encode (.vFp (.misc (.sveSatArith .sqsub 32 (x 5) (x 10) (x 20)))) = 0x04B41945 := by
  decide +kernel

theorem sve_uqsub_s_encodes :
    encode (.vFp (.misc (.sveSatArith .uqsub 32 (x 5) (x 10) (x 20)))) = 0x04B41D45 := by
  decide +kernel

theorem sve_sunpklo_h_encodes :
    encode (.vFp (.misc (.sveUnpk true false 16 (x 5) (x 10)))) = 0x05703945 := by
  decide +kernel

theorem sve_sunpkhi_h_encodes :
    encode (.vFp (.misc (.sveUnpk true true 16 (x 5) (x 10)))) = 0x05713945 := by
  decide +kernel

theorem sve_uunpklo_h_encodes :
    encode (.vFp (.misc (.sveUnpk false false 16 (x 5) (x 10)))) = 0x05723945 := by
  decide +kernel

theorem sve_uunpkhi_h_encodes :
    encode (.vFp (.misc (.sveUnpk false true 16 (x 5) (x 10)))) = 0x05733945 := by
  decide +kernel

theorem sve_perm_zip1_roundtrip :
    decode? (encode (.vFp (.misc (.svePerm .zip1 8 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.svePerm .zip1 8 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_perm_trn2_roundtrip :
    decode? (encode (.vFp (.misc (.svePerm .trn2 8 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.svePerm .trn2 8 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_rev_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveRev 64 (x 6) (x 7))))) =
      some (.vFp (.misc (.sveRev 64 (x 6) (x 7)))) := by
  decide +kernel

theorem sve_sel_b_roundtrip :
    decode? (encode (.vFp (.misc (.sveSel (.single 8 5 (x 1) (x 2) (x 3)))))) =
      some (.vFp (.misc (.sveSel (.single 8 5 (x 1) (x 2) (x 3))))) := by
  decide +kernel

theorem sve_cntp_d_roundtrip :
    decode? (encode (.vFp (.misc (.svePredCount (.cntp 64 (x 7) 4 9))))) =
      some (.vFp (.misc (.svePredCount (.cntp 64 (x 7) 4 9)))) := by
  decide +kernel

theorem sve_rdvl_neg_roundtrip :
    decode? (encode (.vFp (.misc (.sveRdvl (x 9) 32)))) =
      some (.vFp (.misc (.sveRdvl (x 9) 32))) := by
  decide +kernel

theorem sve_addvl_neg_roundtrip :
    decode? (encode (.vFp (.misc (.sveAddvl (x 3) (x 17) 61)))) =
      some (.vFp (.misc (.sveAddvl (x 3) (x 17) 61))) := by
  decide +kernel

theorem sve_sat_uqsub_roundtrip :
    decode? (encode (.vFp (.misc (.sveSatArith .uqsub 32 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveSatArith .uqsub 32 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_unpk_hi_roundtrip :
    decode? (encode (.vFp (.misc (.sveUnpk true true 32 (x 4) (x 11))))) =
      some (.vFp (.misc (.sveUnpk true true 32 (x 4) (x 11)))) := by
  decide +kernel

theorem sve_sqadd_sat_8 :
    sveSatArithLane .sqadd 8 0x7F 1 = 0x7F ∧
    sveSatArithLane .sqadd 8 0x80 0xFF = 0x80 := by
  decide +kernel

theorem sve_sqsub_sat_32 :
    sveSatArithLane .sqsub 32 0x80000000 1 = 0x80000000 ∧
    sveSatArithLane .sqsub 32 0x7FFFFFFF 0xFFFFFFFF = 0x7FFFFFFF := by
  decide +kernel

theorem sve_uqadd_sat_32 :
    sveSatArithLane .uqadd 32 0xFFFFFFFF 1 = 0xFFFFFFFF := by
  decide +kernel

theorem sve_uqsub_sat_64 :
    sveSatArithLane .uqsub 64 0 1 = 0 ∧
    sveSatArithLane .uqsub 64 0xFFFFFFFFFFFFFFFF 1 = 0xFFFFFFFFFFFFFFFE := by
  decide +kernel

theorem sve_sel_semantic :
    let z1 := sveReplicateZ 8 128 0x11
    let z2 := sveReplicateZ 8 128 0x22
    let r := sveSelZ 8 128 (svePtrueMask 3 8 128) z1 z2
    r.getLane 8 0 = 0x11 ∧ r.getLane 8 2 = 0x11 ∧ r.getLane 8 3 = 0x22 := by
  decide +kernel

theorem sve_cntp_semantic :
    sveCntpVal 8 128 (svePtrueMask 31 8 128) (svePtrueMask 5 8 128) = 5 := by
  decide +kernel

theorem sve_unpk_semantic :
    let src := sveReplicateZ 8 128 0x80
    let dst := sveUnpkZ true false 16 128 src
    dst.getLane 16 0 = 0xFF80 ∧ dst.getLane 16 7 = 0xFF80 ∧
      dst.getLane 16 8 = 0 := by
  decide +kernel

def sveRdvlRun : State :=
  match exec { pc := 0, sve := { vl := 128 } } (.vFp (.misc (.sveRdvl (x 5) 1))) with
  | .running s => s
  | _ => {}

theorem sve_rdvl_vl128 :
    sveRdvlRun.getReg (x 5) = 16 := by
  decide +kernel

def sveAddvlRun : State :=
  let s0 : State := ({ pc := 0, sve := { vl := 128 } } : State).setReg (x 10) 100
  match exec s0 (.vFp (.misc (.sveAddvl (x 6) (x 10) 61))) with
  | .running s => s
  | _ => {}

theorem sve_addvl_vl128_neg3 :
    sveAddvlRun.getReg (x 6) = 52 := by
  decide +kernel

/-! SVE scalar+scalar contiguous memory, FP FMA family, FP compare predicates and
shifted W-register ADD decoding. -/

theorem sve_ld1w_scalar_scalar_encodes :
    encode (.vFp (.misc (.sveContigScalar false 32 (x 0) (x 2) (x 3) 1))) = 0xA5434440 := by
  decide +kernel

theorem sve_st1w_scalar_scalar_encodes :
    encode (.vFp (.misc (.sveContigScalar true 32 (x 0) (x 2) (x 3) 1))) = 0xE5434440 := by
  decide +kernel

theorem sve_ld1b_scalar_scalar_encodes :
    encode (.vFp (.misc (.sveContigScalar false 8 (x 4) (x 5) (x 6) 2))) = 0xA40648A4 := by
  decide +kernel

theorem sve_ld1w_scalar_scalar_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigScalar false 32 (x 5) (x 9) (x 17) 3)))) =
      some (.vFp (.misc (.sveContigScalar false 32 (x 5) (x 9) (x 17) 3))) := by
  decide +kernel

theorem sve_st1d_scalar_scalar_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigScalar true 64 (x 7) (x 10) (x 20) 4)))) =
      some (.vFp (.misc (.sveContigScalar true 64 (x 7) (x 10) (x 20) 4))) := by
  decide +kernel

theorem sve_fmla_s_encodes :
    encode (.vFp (.misc (.sveFpFma .fmla 32 0 (x 0) (x 1) (x 2)))) = 0x65A20020 := by
  decide +kernel

theorem sve_fmla_d_encodes :
    encode (.vFp (.misc (.sveFpFma .fmla 64 0 (x 0) (x 1) (x 2)))) = 0x65E20020 := by
  decide +kernel

theorem sve_fmad_s_encodes :
    encode (.vFp (.misc (.sveFpFma .fmad 32 3 (x 5) (x 10) (x 20)))) = 0x65B48D45 := by
  decide +kernel

theorem sve_fmls_s_encodes :
    encode (.vFp (.misc (.sveFpFma .fmls 32 3 (x 5) (x 10) (x 20)))) = 0x65B42D45 := by
  decide +kernel

theorem sve_fmsb_s_encodes :
    encode (.vFp (.misc (.sveFpFma .fmsb 32 3 (x 5) (x 10) (x 20)))) = 0x65B4AD45 := by
  decide +kernel

theorem sve_fp_fma_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpFma .fmad 64 4 (x 3) (x 8) (x 11))))) =
      some (.vFp (.misc (.sveFpFma .fmad 64 4 (x 3) (x 8) (x 11)))) := by
  decide +kernel

theorem sve_fp_cmp_gt_encodes :
    encode (.vFp (.misc (.sveFpCmp .gt 32 5 3 (x 10) (x 20)))) = 0x65944D55 := by
  decide +kernel

theorem sve_fp_cmp_ge_encodes :
    encode (.vFp (.misc (.sveFpCmp .ge 32 5 3 (x 10) (x 20)))) = 0x65944D45 := by
  decide +kernel

theorem sve_fp_cmp_eq_encodes :
    encode (.vFp (.misc (.sveFpCmp .eq 32 5 3 (x 10) (x 20)))) = 0x65946D45 := by
  decide +kernel

theorem sve_fp_cmp_ne_encodes :
    encode (.vFp (.misc (.sveFpCmp .ne 32 5 3 (x 10) (x 20)))) = 0x65946D55 := by
  decide +kernel

theorem sve_fp_cmp_acge_encodes :
    encode (.vFp (.misc (.sveFpCmp .acge 32 5 3 (x 10) (x 20)))) = 0x6594CD55 := by
  decide +kernel

theorem sve_fp_cmp_acgt_encodes :
    encode (.vFp (.misc (.sveFpCmp .acgt 32 5 3 (x 10) (x 20)))) = 0x6594ED55 := by
  decide +kernel

theorem sve_fp_cmp_gt_d_encodes :
    encode (.vFp (.misc (.sveFpCmp .gt 64 5 3 (x 10) (x 20)))) = 0x65D44D55 := by
  decide +kernel

theorem sve_fp_cmp_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpCmp .acge 64 7 4 (x 12) (x 21))))) =
      some (.vFp (.misc (.sveFpCmp .acge 64 7 4 (x 12) (x 21)))) := by
  decide +kernel

theorem add_w_lsr_encodes :
    encode (.addWReg (x 17) (x 17) (x 18) 257) = 0x0B520631 := by
  decide +kernel

theorem add_w_lsr_decodes :
    decode? 0x0B520631 = some (.addWReg (x 17) (x 17) (x 18) 257) := by
  decide +kernel

theorem packed_shift_lsr :
    packedShiftKind 257 = .lsr ∧ packedShiftAmount 257 = 1 := by
  decide +kernel

theorem sve_cntb_encodes :
    encode (.vFp (.misc (.sveCount false false 8 (x 5) 31 0))) = 0x0420E3E5 := by
  decide +kernel

theorem sve_cntw_encodes :
    encode (.vFp (.misc (.sveCount false false 32 (x 5) 31 0))) = 0x04A0E3E5 := by
  decide +kernel

theorem sve_cntd_encodes :
    encode (.vFp (.misc (.sveCount false false 64 (x 5) 31 0))) = 0x04E0E3E5 := by
  decide +kernel

theorem sve_cntb_vl4_encodes :
    encode (.vFp (.misc (.sveCount false false 8 (x 5) 4 0))) = 0x0420E085 := by
  decide +kernel

theorem sve_cntb_mul4_encodes :
    encode (.vFp (.misc (.sveCount false false 8 (x 5) 31 3))) = 0x0423E3E5 := by
  decide +kernel

theorem sve_incb_encodes :
    encode (.vFp (.misc (.sveCount true false 8 (x 5) 31 0))) = 0x0430E3E5 := by
  decide +kernel

theorem sve_decb_encodes :
    encode (.vFp (.misc (.sveCount true true 8 (x 5) 31 0))) = 0x0430E7E5 := by
  decide +kernel

theorem sve_incw_vl2_encodes :
    encode (.vFp (.misc (.sveCount true false 32 (x 5) 2 0))) = 0x04B0E045 := by
  decide +kernel

theorem sve_count_roundtrip :
    decode? (encode (.vFp (.misc (.sveCount true true 64 (x 7) 3 5)))) =
      some (.vFp (.misc (.sveCount true true 64 (x 7) 3 5))) := by
  decide +kernel

theorem ldr_s_reg_offset_encodes :
    encode (.vFp (.misc (.fpRegOffset 32 true (x 0) (x 24) (x 18) 3 false))) = 0xBC726B00 := by
  decide +kernel

theorem str_s_reg_offset_encodes :
    encode (.vFp (.misc (.fpRegOffset 32 false (x 0) (x 24) (x 18) 3 false))) = 0xBC326B00 := by
  decide +kernel

theorem ldr_d_reg_offset_encodes :
    encode (.vFp (.misc (.fpRegOffset 64 true (x 1) (x 24) (x 18) 3 false))) = 0xFC726B01 := by
  decide +kernel

theorem ldr_q_reg_offset_encodes :
    encode (.vFp (.misc (.fpRegOffset 128 true (x 4) (x 24) (x 18) 3 false))) = 0x3CF26B04 := by
  decide +kernel

theorem str_d_reg_offset_scaled_encodes :
    encode (.vFp (.misc (.fpRegOffset 64 false (x 3) (x 24) (x 18) 3 true))) = 0xFC327B03 := by
  decide +kernel

theorem ldr_q_reg_offset_roundtrip :
    decode? (encode (.vFp (.misc (.fpRegOffset 128 false (x 5) (x 9) (x 17) 2 true)))) =
      some (.vFp (.misc (.fpRegOffset 128 false (x 5) (x 9) (x 17) 2 true))) := by
  decide +kernel

theorem ldr_s_reg_offset_roundtrip :
    decode? (encode (.vFp (.misc (.fpRegOffset 32 true (x 2) (x 11) (x 7) 6 false)))) =
      some (.vFp (.misc (.fpRegOffset 32 true (x 2) (x 11) (x 7) 6 false))) := by
  decide +kernel

def sveCntwRun : State :=
  match exec { pc := 0, sve := { vl := 128 } } (.vFp (.misc (.sveCount false false 32 (x 5) 31 0))) with
  | .running s => s
  | _ => {}

theorem sve_cntw_vl128 :
    sveCntwRun.getReg (x 5) = 4 := by
  decide +kernel

theorem shift_lsr_w_example :
    shiftValue32 .lsr 20 1 = 10 := by
  decide +kernel

/-! SME FMOPA/FMOPS 32-bit floating-point outer-product accumulate. -/

theorem sme_fmopa_encodes :
    encode (.vFp (.misc (.smeFpMopa false 0 0 1 (x 0) (x 1)))) = 0x80812000 := by
  decide +kernel

theorem sme_fmops_encodes :
    encode (.vFp (.misc (.smeFpMopa true 0 0 1 (x 0) (x 1)))) = 0x80812010 := by
  decide +kernel

theorem sme_fmopa_tile1_encodes :
    encode (.vFp (.misc (.smeFpMopa false 1 2 3 (x 4) (x 5)))) = 0x80856881 := by
  decide +kernel

theorem sme_fmopa_roundtrip :
    decode? (encode (.vFp (.misc (.smeFpMopa false 1 2 3 (x 4) (x 5))))) =
      some (.vFp (.misc (.smeFpMopa false 1 2 3 (x 4) (x 5)))) := by
  decide +kernel

theorem sme_fmops_roundtrip :
    decode? (encode (.vFp (.misc (.smeFpMopa true 2 4 5 (x 7) (x 9))))) =
      some (.vFp (.misc (.smeFpMopa true 2 4 5 (x 7) (x 9)))) := by
  decide +kernel

/-! SME BFMOPA/BFMOPS BF16-to-FP32 outer-product accumulate. -/

theorem sme_bfmopa_encodes :
    encode (.vFp (.misc (.smeBfMopa false 0 0 1 (x 0) (x 1)))) = 0x81812000 := by
  decide +kernel

theorem sme_bfmops_encodes :
    encode (.vFp (.misc (.smeBfMopa true 0 0 1 (x 0) (x 1)))) = 0x81812010 := by
  decide +kernel

theorem sme_bfmopa_tile1_encodes :
    encode (.vFp (.misc (.smeBfMopa false 1 2 3 (x 4) (x 5)))) = 0x81856881 := by
  decide +kernel

theorem sme_bfmopa_tile2_encodes :
    encode (.vFp (.misc (.smeBfMopa false 2 4 5 (x 6) (x 7)))) = 0x8187B0C2 := by
  decide +kernel

theorem sme_bfmopa_roundtrip :
    decode? (encode (.vFp (.misc (.smeBfMopa false 1 2 3 (x 4) (x 5))))) =
      some (.vFp (.misc (.smeBfMopa false 1 2 3 (x 4) (x 5)))) := by
  decide +kernel

theorem sme_bfmops_roundtrip :
    decode? (encode (.vFp (.misc (.smeBfMopa true 2 4 5 (x 6) (x 7))))) =
      some (.vFp (.misc (.smeBfMopa true 2 4 5 (x 6) (x 7)))) := by
  decide +kernel

/-! SVE2 BSL/BSL1N/BSL2N/NBSL/BCAX bitwise-select instructions. -/

theorem sve_bsl_encodes :
    encode (.vFp (.misc (.sveBitwise .bsl (x 5) (x 10) (x 20)))) = 0x042A3E85 := by
  decide +kernel

theorem sve_bsl1n_encodes :
    encode (.vFp (.misc (.sveBitwise .bsl1n (x 5) (x 10) (x 20)))) = 0x046A3E85 := by
  decide +kernel

theorem sve_bsl2n_encodes :
    encode (.vFp (.misc (.sveBitwise .bsl2n (x 5) (x 10) (x 20)))) = 0x04AA3E85 := by
  decide +kernel

theorem sve_nbsl_encodes :
    encode (.vFp (.misc (.sveBitwise .nbsl (x 5) (x 10) (x 20)))) = 0x04EA3E85 := by
  decide +kernel

theorem sve_bcax_encodes :
    encode (.vFp (.misc (.sveBitwise .bcax (x 5) (x 10) (x 20)))) = 0x046A3A85 := by
  decide +kernel

theorem sve_bsl_roundtrip :
    decode? (encode (.vFp (.misc (.sveBitwise .bsl (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveBitwise .bsl (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_bsl1n_roundtrip :
    decode? (encode (.vFp (.misc (.sveBitwise .bsl1n (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveBitwise .bsl1n (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_bsl2n_roundtrip :
    decode? (encode (.vFp (.misc (.sveBitwise .bsl2n (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveBitwise .bsl2n (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_nbsl_roundtrip :
    decode? (encode (.vFp (.misc (.sveBitwise .nbsl (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveBitwise .nbsl (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_bcax_roundtrip :
    decode? (encode (.vFp (.misc (.sveBitwise .bcax (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveBitwise .bcax (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_bitwise_semantic :
    let a := sveReplicateZ 8 128 0x0F
    let b := sveReplicateZ 8 128 0x33
    let c := sveReplicateZ 8 128 0x55
    (sveBitwiseZ .bsl a b c).getLane 8 0 = 0x27 ∧
    (sveBitwiseZ .bsl1n a b c).getLane 8 0 = 0x72 ∧
    (sveBitwiseZ .bsl2n a b c).getLane 8 0 = 0x8D ∧
    (sveBitwiseZ .nbsl a b c).getLane 8 0 = 0xD8 ∧
    (sveBitwiseZ .bcax a b c).getLane 8 0 = 0x2D := by
  decide +kernel

/-! SVE LD1RB/H/W/D replicate loads and PFALSE. -/

theorem sve_ld1rb_encodes :
    encode (.vFp (.misc (.sveLoadReplicate 8 (x 0) (x 1) 0 0))) = 0x84408020 := by
  decide +kernel

theorem sve_ld1rw_encodes :
    encode (.vFp (.misc (.sveLoadReplicate 32 (x 0) (x 1) 0 0))) = 0x8540C020 := by
  decide +kernel

theorem sve_ld1rh_imm_encodes :
    encode (.vFp (.misc (.sveLoadReplicate 16 (x 5) (x 10) 2 2))) = 0x84C2A945 := by
  decide +kernel

theorem sve_ld1rd_imm_encodes :
    encode (.vFp (.misc (.sveLoadReplicate 64 (x 5) (x 10) 2 2))) = 0x85C2E945 := by
  decide +kernel

theorem sve_pfalse_p0_encodes :
    encode (.vFp (.misc (.svePfalse 0))) = 0x2518E400 := by
  decide +kernel

theorem sve_pfalse_p15_encodes :
    encode (.vFp (.misc (.svePfalse 15))) = 0x2518E40F := by
  decide +kernel

theorem sve_ld1rw_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadReplicate 32 (x 3) (x 7) 4 5)))) =
      some (.vFp (.misc (.sveLoadReplicate 32 (x 3) (x 7) 4 5))) := by
  decide +kernel

theorem sve_ld1rb_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadReplicate 8 (x 2) (x 9) 1 3)))) =
      some (.vFp (.misc (.sveLoadReplicate 8 (x 2) (x 9) 1 3))) := by
  decide +kernel

theorem sve_pfalse_roundtrip :
    decode? (encode (.vFp (.misc (.svePfalse 7)))) =
      some (.vFp (.misc (.svePfalse 7))) := by
  decide +kernel

def svePfalseRun : State :=
  let s0 : State := { pc := 0 }
  let s1 := match exec s0 (.vFp (.misc (.svePtrue false 8 31 3))) with | .running s => s | _ => s0
  match exec s1 (.vFp (.misc (.svePfalse 3))) with | .running s => s | _ => s1

theorem sve_pfalse_clears_predicate :
    svePfalseRun.sve.getP 3 = PReg.zero := by
  decide +kernel

/-! SVE MOVPRFX predicated copy and SME2 ZERO {ZT0}. -/

theorem sve_movprfx_s_z_encodes :
    encode (.vFp (.misc (.sveMovprfx 32 0 false (x 0) (x 1)))) = 0x04902020 := by
  decide +kernel

theorem sve_movprfx_s_m_encodes :
    encode (.vFp (.misc (.sveMovprfx 32 0 true (x 0) (x 1)))) = 0x04912020 := by
  decide +kernel

theorem sve_movprfx_b_m_encodes :
    encode (.vFp (.misc (.sveMovprfx 8 3 true (x 0) (x 10)))) = 0x04112D40 := by
  decide +kernel

theorem sve_movprfx_d_z_encodes :
    encode (.vFp (.misc (.sveMovprfx 64 2 false (x 5) (x 20)))) = 0x04D02A85 := by
  decide +kernel

theorem sve_movprfx_roundtrip :
    decode? (encode (.vFp (.misc (.sveMovprfx 16 1 true (x 4) (x 11))))) =
      some (.vFp (.misc (.sveMovprfx 16 1 true (x 4) (x 11)))) := by
  decide +kernel

theorem sve_movprfx_semantic :
    let src := sveReplicateZ 32 128 0x11111111
    let dst := sveReplicateZ 32 128 0x22222222
    let pred := svePtrueMask 2 32 128
    let z := sveMovprfxZ 32 128 pred false dst src
    let m := sveMovprfxZ 32 128 pred true dst src
    z.getLane 32 0 = 0x11111111 ∧ z.getLane 32 2 = 0 ∧
    m.getLane 32 0 = 0x11111111 ∧ m.getLane 32 2 = 0x22222222 := by
  decide +kernel

theorem sme_zero_zt0_encodes :
    encode (.vFp (.misc .smeZeroZt0)) = 0xC0480001 := by
  decide +kernel

theorem sme_zero_zt0_roundtrip :
    decode? (encode (.vFp (.misc .smeZeroZt0))) =
      some (.vFp (.misc .smeZeroZt0)) := by
  decide +kernel

/-! SVE predicated floating-point FDIV/FMAX/FMIN/FMAXNM/FMINNM. -/

theorem sve_fdiv_s_encodes :
    encode (.vFp (.misc (.sveFpPredBin .s4 .fdiv 0 (x 0) (x 1)))) = 0x658D8020 := by
  decide +kernel

theorem sve_fdiv_d_encodes :
    encode (.vFp (.misc (.sveFpPredBin .d2 .fdiv 0 (x 0) (x 1)))) = 0x65CD8020 := by
  decide +kernel

theorem sve_fmax_s_encodes :
    encode (.vFp (.misc (.sveFpPredBin .s4 .fmax 0 (x 0) (x 1)))) = 0x65868020 := by
  decide +kernel

theorem sve_fmin_s_encodes :
    encode (.vFp (.misc (.sveFpPredBin .s4 .fmin 0 (x 0) (x 1)))) = 0x65878020 := by
  decide +kernel

theorem sve_fmaxnm_s_encodes :
    encode (.vFp (.misc (.sveFpPredBin .s4 .fmaxnm 0 (x 0) (x 1)))) = 0x65848020 := by
  decide +kernel

theorem sve_fminnm_s_encodes :
    encode (.vFp (.misc (.sveFpPredBin .s4 .fminnm 0 (x 0) (x 1)))) = 0x65858020 := by
  decide +kernel

theorem sve_fdiv_partial_encodes :
    encode (.vFp (.misc (.sveFpPredBin .s4 .fdiv 3 (x 5) (x 10)))) = 0x658D8D45 := by
  decide +kernel

theorem sve_fdiv_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpPredBin .s4 .fdiv 0 (x 0) (x 1))))) =
      some (.vFp (.misc (.sveFpPredBin .s4 .fdiv 0 (x 0) (x 1)))) := by
  decide +kernel

theorem sve_fmax_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpPredBin .d2 .fmax 3 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveFpPredBin .d2 .fmax 3 (x 5) (x 10)))) := by
  decide +kernel

theorem sve_fminnm_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpPredBin .s4 .fminnm 2 (x 4) (x 9))))) =
      some (.vFp (.misc (.sveFpPredBin .s4 .fminnm 2 (x 4) (x 9)))) := by
  decide +kernel

theorem sve_fdiv_predicated_semantic :
    let zd := sveReplicateZ 32 128 0x41200000  -- 10.0
    let zm := sveReplicateZ 32 128 0x40000000  -- 2.0
    let pred := svePtrueMask 2 32 128          -- first two lanes active
    let r := sveFpPredBinZ 32 128 .fdiv pred zd zm
    r.getLane 32 0 = 0x40A00000 ∧              -- 5.0
    r.getLane 32 2 = 0x41200000 := by          -- inactive lane preserved
  decide +kernel

/-! SVE integer immediate min/max and MOV (immediate). -/

theorem sve_smax_b_1_encodes :
    encode (.vFp (.misc (.sveImmMinMax true true 8 (x 0) 1))) = 0x2528C020 := by
  decide +kernel

theorem sve_smax_h_neg1_encodes :
    encode (.vFp (.misc (.sveImmMinMax true true 16 (x 0) 0xFF))) = 0x2568DFE0 := by
  decide +kernel

theorem sve_smin_s_neg1_zd5_encodes :
    encode (.vFp (.misc (.sveImmMinMax true false 32 (x 5) 0xFF))) = 0x25AADFE5 := by
  decide +kernel

theorem sve_umax_d_5_encodes :
    encode (.vFp (.misc (.sveImmMinMax false true 64 (x 0) 5))) = 0x25E9C0A0 := by
  decide +kernel

theorem sve_umin_d_255_encodes :
    encode (.vFp (.misc (.sveImmMinMax false false 64 (x 0) 0xFF))) = 0x25EBDFE0 := by
  decide +kernel

theorem sve_mov_imm_b_neg1_encodes :
    encode (.vFp (.misc (.sveMovImm 8 (x 5) 0xFF false))) = 0x2538DFE5 := by
  decide +kernel

theorem sve_mov_imm_h_1200_encodes :
    encode (.vFp (.misc (.sveMovImm 16 (x 5) 0x12 true))) = 0x2578E245 := by
  decide +kernel

theorem sve_mov_imm_s_neg128_encodes :
    encode (.vFp (.misc (.sveMovImm 32 (x 5) 0x80 false))) = 0x25B8D005 := by
  decide +kernel

theorem sve_mov_imm_d_12_encodes :
    encode (.vFp (.misc (.sveMovImm 64 (x 5) 0x12 false))) = 0x25F8C245 := by
  decide +kernel

theorem sve_imm_minmax_smin_roundtrip :
    decode? (encode (.vFp (.misc (.sveImmMinMax true false 32 (x 5) 0xFF)))) =
      some (.vFp (.misc (.sveImmMinMax true false 32 (x 5) 0xFF))) := by
  decide +kernel

theorem sve_imm_minmax_umax_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveImmMinMax false true 64 (x 3) 5)))) =
      some (.vFp (.misc (.sveImmMinMax false true 64 (x 3) 5))) := by
  decide +kernel

theorem sve_mov_imm_h_shift_roundtrip :
    decode? (encode (.vFp (.misc (.sveMovImm 16 (x 5) 0x12 true)))) =
      some (.vFp (.misc (.sveMovImm 16 (x 5) 0x12 true))) := by
  decide +kernel

theorem sve_mov_imm_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveMovImm 64 (x 0) 0x80 false)))) =
      some (.vFp (.misc (.sveMovImm 64 (x 0) 0x80 false))) := by
  decide +kernel

def sveImmSrc32 : ZReg :=
  (((ZReg.zero.setLane 32 0 0xFFFFFFF0).setLane 32 1 0x20)
    |>.setLane 32 2 0xFFFFFF80).setLane 32 3 0xFF

theorem sve_imm_minmax_semantics :
    let s := sveImmSrc32
    let a := sveImmMinMaxZ true true 32 128 10 s
    let b := sveImmMinMaxZ true false 32 128 0xFF s
    let c := sveImmMinMaxZ false true 32 128 100 s
    let d := sveImmMinMaxZ false false 32 128 50 s
    a.getLane 32 0 = 10 ∧ a.getLane 32 1 = 32 ∧
    a.getLane 32 2 = 10 ∧ a.getLane 32 3 = 255 ∧
    b.getLane 32 0 = 0xFFFFFFF0 ∧ b.getLane 32 1 = 0xFFFFFFFF ∧
    b.getLane 32 2 = 0xFFFFFF80 ∧ b.getLane 32 3 = 0xFFFFFFFF ∧
    c.getLane 32 0 = 0xFFFFFFF0 ∧ c.getLane 32 1 = 100 ∧
    c.getLane 32 2 = 0xFFFFFF80 ∧ c.getLane 32 3 = 255 ∧
    d.getLane 32 0 = 50 ∧ d.getLane 32 1 = 32 ∧
    d.getLane 32 2 = 50 ∧ d.getLane 32 3 = 50 := by
  decide +kernel

theorem sve_mov_imm_semantics :
    (sveMovImmZ 8 128 0xFF false).getLane 8 0 = 0xFF ∧
    (sveMovImmZ 8 128 0xFF false).getLane 8 15 = 0xFF ∧
    (sveMovImmZ 16 128 0x12 true).getLane 16 0 = 0x1200 ∧
    (sveMovImmZ 16 128 0x12 true).getLane 16 7 = 0x1200 ∧
    (sveMovImmZ 32 128 0x80 false).getLane 32 2 = 0xFFFFFF80 ∧
    (sveMovImmZ 64 128 0xFF true).getLane 64 1 = 0xFFFFFFFFFFFFFF00 := by
  decide +kernel

/-! SVE2 DUPM logical bitmask immediate. -/

theorem sve_dupm_s_ff_encodes :
    encode (.vFp (.misc (.sveDupM 0 0 7 (x 0)))) = 0x05C000E0 := by
  decide +kernel

theorem sve_dupm_s_80_encodes :
    encode (.vFp (.misc (.sveDupM 0 0x19 0 (x 0)))) = 0x05C0C800 := by
  decide +kernel

theorem sve_dupm_s_ff00_encodes :
    encode (.vFp (.misc (.sveDupM 0 0x18 7 (x 0)))) = 0x05C0C0E0 := by
  decide +kernel

theorem sve_dupm_d_ff_encodes :
    encode (.vFp (.misc (.sveDupM 1 0 7 (x 0)))) = 0x05C200E0 := by
  decide +kernel

theorem sve_dupm_d_bit63_encodes :
    encode (.vFp (.misc (.sveDupM 1 1 0 (x 0)))) = 0x05C20800 := by
  decide +kernel

theorem sve_dupm_s_00ff00ff_encodes :
    encode (.vFp (.misc (.sveDupM 0 0 0x27 (x 0)))) = 0x05C004E0 := by
  decide +kernel

theorem sve_dupm_roundtrip :
    decode? (encode (.vFp (.misc (.sveDupM 0 0x19 0 (x 3))))) =
      some (.vFp (.misc (.sveDupM 0 0x19 0 (x 3)))) := by
  decide +kernel

theorem sve_dupm_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveDupM 1 1 0 (x 0))))) =
      some (.vFp (.misc (.sveDupM 1 1 0 (x 0)))) := by
  decide +kernel

theorem sve_dupm_invalid_imms :
    decode? 0x05C007E0 = none := by
  decide +kernel

theorem sve_dupm_semantics :
    (sveDupMZ 128 0 0 7).isSome = true ∧
    ((sveDupMZ 128 0 0 7).getD ZReg.zero).getLane 32 0 = 0xFF ∧
    ((sveDupMZ 128 0 0 7).getD ZReg.zero).getLane 32 3 = 0xFF ∧
    ((sveDupMZ 128 0 0 7).getD ZReg.zero).getLane 64 0 = 0x000000FF000000FF ∧
    ((sveDupMZ 128 0 0 7).getD ZReg.zero).getLane 64 1 = 0x000000FF000000FF ∧
    (sveDupMZ 128 1 0 7).isSome = true ∧
    ((sveDupMZ 128 1 0 7).getD ZReg.zero).getLane 64 0 = 0xFF ∧
    ((sveDupMZ 128 1 0 7).getD ZReg.zero).getLane 64 1 = 0xFF ∧
    sveDupMZ 128 0 0 63 = none := by
  decide +kernel

/-! SVE predicated integer unary operations ABS/NEG/CLS/CLZ/CNT/NOT/RBIT. -/

theorem sve_abs_s_encodes :
    encode (.vFp (.misc (.sveUnaryInt .sabs 32 0 (x 0) (x 1)))) = 0x0496A020 := by
  decide +kernel

theorem sve_neg_s_encodes :
    encode (.vFp (.misc (.sveUnaryInt .sneg 32 0 (x 0) (x 1)))) = 0x0497A020 := by
  decide +kernel

theorem sve_cls_s_encodes :
    encode (.vFp (.misc (.sveUnaryInt .scls 32 0 (x 0) (x 1)))) = 0x0498A020 := by
  decide +kernel

theorem sve_clz_s_encodes :
    encode (.vFp (.misc (.sveUnaryInt .sclz 32 0 (x 0) (x 1)))) = 0x0499A020 := by
  decide +kernel

theorem sve_cnt_s_encodes :
    encode (.vFp (.misc (.sveUnaryInt .scnt 32 0 (x 0) (x 1)))) = 0x049AA020 := by
  decide +kernel

theorem sve_not_s_encodes :
    encode (.vFp (.misc (.sveUnaryInt .snot 32 0 (x 0) (x 1)))) = 0x049EA020 := by
  decide +kernel

theorem sve_rbit_s_encodes :
    encode (.vFp (.misc (.sveUnaryInt .srbit 32 0 (x 0) (x 1)))) = 0x05A78020 := by
  decide +kernel

theorem sve_abs_d_partial_encodes :
    encode (.vFp (.misc (.sveUnaryInt .sabs 64 3 (x 5) (x 10)))) = 0x04D6AD45 := by
  decide +kernel

theorem sve_rbit_d_partial_encodes :
    encode (.vFp (.misc (.sveUnaryInt .srbit 64 7 (x 31) (x 31)))) = 0x05E79FFF := by
  decide +kernel

theorem sve_rbit_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveUnaryInt .srbit 16 2 (x 4) (x 9))))) =
      some (.vFp (.misc (.sveUnaryInt .srbit 16 2 (x 4) (x 9)))) := by
  decide +kernel

theorem sve_neg_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveUnaryInt .sneg 64 5 (x 7) (x 9))))) =
      some (.vFp (.misc (.sveUnaryInt .sneg 64 5 (x 7) (x 9)))) := by
  decide +kernel

def sveUnarySrc : ZReg :=
  (((ZReg.zero.setLane 32 0 0xFFFFFFFB).setLane 32 1 1)
    |>.setLane 32 2 0x80000000).setLane 32 3 0x7FFFFFFF

def sveUnaryDst : ZReg :=
  (((ZReg.zero.setLane 32 0 0x11111111).setLane 32 1 0x22222222)
    |>.setLane 32 2 0x33333333).setLane 32 3 0x44444444

theorem sve_unary_int_semantics :
    let pred := svePtrueMask 2 32 128
    let s := sveUnarySrc
    let d := sveUnaryDst
    let a := sveUnaryIntZ .sabs 32 128 pred d s
    let n := sveUnaryIntZ .sneg 32 128 pred d s
    let nt := sveUnaryIntZ .snot 32 128 pred d s
    let cl := sveUnaryIntZ .scls 32 128 pred d s
    let cz := sveUnaryIntZ .sclz 32 128 pred d s
    let ct := sveUnaryIntZ .scnt 32 128 pred d s
    let rb := sveUnaryIntZ .srbit 32 128 pred d s
    a.getLane 32 0 = 5 ∧ a.getLane 32 1 = 1 ∧
    a.getLane 32 2 = 0x33333333 ∧ a.getLane 32 3 = 0x44444444 ∧
    n.getLane 32 0 = 5 ∧ n.getLane 32 1 = 0xFFFFFFFF ∧
    n.getLane 32 2 = 0x33333333 ∧
    nt.getLane 32 0 = 4 ∧ nt.getLane 32 1 = 0xFFFFFFFE ∧
    nt.getLane 32 2 = 0x33333333 ∧
    cl.getLane 32 0 = 28 ∧ cl.getLane 32 1 = 30 ∧
    cl.getLane 32 2 = 0x33333333 ∧
    cz.getLane 32 0 = 0 ∧ cz.getLane 32 1 = 31 ∧
    cz.getLane 32 2 = 0x33333333 ∧
    ct.getLane 32 0 = 31 ∧ ct.getLane 32 1 = 1 ∧
    ct.getLane 32 2 = 0x33333333 ∧
    rb.getLane 32 0 = 0xDFFFFFFF ∧ rb.getLane 32 1 = 0x80000000 ∧
    rb.getLane 32 2 = 0x33333333 := by
  decide +kernel

theorem sve_abs_b_wraparound :
    let src := (ZReg.zero.setLane 8 0 0x80).setLane 8 1 0xFF
    let r := sveUnaryIntZ .sabs 8 128 (svePtrueMask 31 8 128) ZReg.zero src
    r.getLane 8 0 = 0x80 ∧ r.getLane 8 1 = 1 := by
  decide +kernel

theorem sve_rbit_d_semantics :
    let src := (ZReg.zero.setLane 64 0 0x0000000000000008).setLane 64 1 0x8000000000000000
    let r := sveUnaryIntZ .srbit 64 128 (svePtrueMask 31 8 128) ZReg.zero src
    r.getLane 64 0 = 0x1000000000000000 ∧ r.getLane 64 1 = 1 := by
  decide +kernel

/-! SVE predicated floating-point unary FABS/FNEG/FSQRT. -/

theorem sve_fabs_s_encodes :
    encode (.vFp (.misc (.sveFpUnary .fabs .s4 0 (x 0) (x 1)))) = 0x049CA020 := by
  decide +kernel

theorem sve_fneg_s_encodes :
    encode (.vFp (.misc (.sveFpUnary .fneg .s4 0 (x 0) (x 1)))) = 0x049DA020 := by
  decide +kernel

theorem sve_fsqrt_s_encodes :
    encode (.vFp (.misc (.sveFpUnary .fsqrt .s4 0 (x 0) (x 1)))) = 0x658DA020 := by
  decide +kernel

theorem sve_fabs_d_encodes :
    encode (.vFp (.misc (.sveFpUnary .fabs .d2 0 (x 0) (x 1)))) = 0x04DCA020 := by
  decide +kernel

theorem sve_fneg_d_encodes :
    encode (.vFp (.misc (.sveFpUnary .fneg .d2 0 (x 0) (x 1)))) = 0x04DDA020 := by
  decide +kernel

theorem sve_fsqrt_d_encodes :
    encode (.vFp (.misc (.sveFpUnary .fsqrt .d2 0 (x 0) (x 1)))) = 0x65CDA020 := by
  decide +kernel

theorem sve_fabs_s_partial_encodes :
    encode (.vFp (.misc (.sveFpUnary .fabs .s4 3 (x 5) (x 10)))) = 0x049CAD45 := by
  decide +kernel

theorem sve_fsqrt_d_partial_encodes :
    encode (.vFp (.misc (.sveFpUnary .fsqrt .d2 3 (x 5) (x 10)))) = 0x65CDAD45 := by
  decide +kernel

theorem sve_fneg_d_z31_encodes :
    encode (.vFp (.misc (.sveFpUnary .fneg .d2 7 (x 31) (x 31)))) = 0x04DDBFFF := by
  decide +kernel

theorem sve_fabs_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpUnary .fabs .s4 2 (x 4) (x 9))))) =
      some (.vFp (.misc (.sveFpUnary .fabs .s4 2 (x 4) (x 9)))) := by
  decide +kernel

theorem sve_fsqrt_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpUnary .fsqrt .d2 5 (x 7) (x 9))))) =
      some (.vFp (.misc (.sveFpUnary .fsqrt .d2 5 (x 7) (x 9)))) := by
  decide +kernel

def sveFpUnarySignedSrc : ZReg :=
  (((ZReg.zero.setLane 32 0 0xC0800000).setLane 32 1 0x41100000)
    |>.setLane 32 2 0xC1800000).setLane 32 3 0x40000000

def sveFpUnarySqrtSrc : ZReg :=
  (((ZReg.zero.setLane 32 0 0x40800000).setLane 32 1 0x41100000)
    |>.setLane 32 2 0x41800000).setLane 32 3 0x40100000

def sveFpUnaryDst : ZReg :=
  (((ZReg.zero.setLane 32 0 0x40000000).setLane 32 1 0x40400000)
    |>.setLane 32 2 0x40800000).setLane 32 3 0x40A00000

theorem sve_fp_unary_s_semantics :
    let pred := svePtrueMask 2 32 128
    let d := sveFpUnaryDst
    let sd := sveFpUnarySignedSrc
    let sq := sveFpUnarySqrtSrc
    let a := sveFpUnaryZ 32 128 .fabs pred d sd
    let n := sveFpUnaryZ 32 128 .fneg pred d sd
    let s := sveFpUnaryZ 32 128 .fsqrt pred d sq
    a.getLane 32 0 = 0x40800000 ∧ a.getLane 32 1 = 0x41100000 ∧
    a.getLane 32 2 = 0x40800000 ∧ a.getLane 32 3 = 0x40A00000 ∧
    n.getLane 32 0 = 0x40800000 ∧ n.getLane 32 1 = 0xC1100000 ∧
    n.getLane 32 2 = 0x40800000 ∧ n.getLane 32 3 = 0x40A00000 ∧
    s.getLane 32 0 = 0x40000000 ∧ s.getLane 32 1 = 0x40400000 ∧
    s.getLane 32 2 = 0x40800000 ∧ s.getLane 32 3 = 0x40A00000 := by
  decide +kernel

theorem sve_fp_unary_d_semantics :
    let pred := svePtrueMask 31 64 128
    let src := ((ZReg.zero.setLane 64 0 0xC010000000000000).setLane 64 1 0x4022000000000000)
    let a := sveFpUnaryZ 64 128 .fabs pred ZReg.zero src
    let n := sveFpUnaryZ 64 128 .fneg pred ZReg.zero src
    let s := sveFpUnaryZ 64 128 .fsqrt pred ZReg.zero
      ((ZReg.zero.setLane 64 0 0x4010000000000000).setLane 64 1 0x4022000000000000)
    a.getLane 64 0 = 0x4010000000000000 ∧
    a.getLane 64 1 = 0x4022000000000000 ∧
    n.getLane 64 0 = 0x4010000000000000 ∧
    n.getLane 64 1 = 0xC022000000000000 ∧
    s.getLane 64 0 = 0x4000000000000000 ∧
    s.getLane 64 1 = 0x4008000000000000 := by
  decide +kernel

/-! SVE predicated floating-point rounding and conversion. -/

theorem sve_frintn_s_encodes :
    encode (.vFp (.misc (.sveFpRint .n .s4 0 (x 0) (x 1)))) = 0x6580A020 := by
  decide +kernel

theorem sve_frintp_s_encodes :
    encode (.vFp (.misc (.sveFpRint .p .s4 0 (x 0) (x 1)))) = 0x6581A020 := by
  decide +kernel

theorem sve_frintm_s_encodes :
    encode (.vFp (.misc (.sveFpRint .m .s4 0 (x 0) (x 1)))) = 0x6582A020 := by
  decide +kernel

theorem sve_frintz_s_encodes :
    encode (.vFp (.misc (.sveFpRint .z .s4 0 (x 0) (x 1)))) = 0x6583A020 := by
  decide +kernel

theorem sve_frinta_s_encodes :
    encode (.vFp (.misc (.sveFpRint .a .s4 0 (x 0) (x 1)))) = 0x6584A020 := by
  decide +kernel

theorem sve_frintx_s_encodes :
    encode (.vFp (.misc (.sveFpRint .x .s4 0 (x 0) (x 1)))) = 0x6586A020 := by
  decide +kernel

theorem sve_frinti_s_encodes :
    encode (.vFp (.misc (.sveFpRint .i .s4 0 (x 0) (x 1)))) = 0x6587A020 := by
  decide +kernel

theorem sve_frintn_s_partial_encodes :
    encode (.vFp (.misc (.sveFpRint .n .s4 3 (x 5) (x 10)))) = 0x6580AD45 := by
  decide +kernel

theorem sve_frintn_d_encodes :
    encode (.vFp (.misc (.sveFpRint .n .d2 0 (x 0) (x 1)))) = 0x65C0A020 := by
  decide +kernel

theorem sve_scvtf_s_encodes :
    encode (.vFp (.misc (.sveFpCvt .scvtf .s4 0 (x 0) (x 1)))) = 0x6594A020 := by
  decide +kernel

theorem sve_ucvtf_s_encodes :
    encode (.vFp (.misc (.sveFpCvt .ucvtf .s4 0 (x 0) (x 1)))) = 0x6595A020 := by
  decide +kernel

theorem sve_fcvtzs_s_encodes :
    encode (.vFp (.misc (.sveFpCvt .fcvtzs .s4 0 (x 0) (x 1)))) = 0x659CA020 := by
  decide +kernel

theorem sve_fcvtzu_s_encodes :
    encode (.vFp (.misc (.sveFpCvt .fcvtzu .s4 0 (x 0) (x 1)))) = 0x659DA020 := by
  decide +kernel

theorem sve_scvtf_d_encodes :
    encode (.vFp (.misc (.sveFpCvt .scvtf .d2 0 (x 0) (x 1)))) = 0x65D6A020 := by
  decide +kernel

theorem sve_fcvtzs_d_encodes :
    encode (.vFp (.misc (.sveFpCvt .fcvtzs .d2 0 (x 0) (x 1)))) = 0x65DEA020 := by
  decide +kernel

theorem sve_scvtf_d_partial_encodes :
    encode (.vFp (.misc (.sveFpCvt .scvtf .d2 3 (x 5) (x 10)))) = 0x65D6AD45 := by
  decide +kernel

theorem sve_frintm_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpRint .m .s4 2 (x 4) (x 9))))) =
      some (.vFp (.misc (.sveFpRint .m .s4 2 (x 4) (x 9)))) := by
  decide +kernel

theorem sve_fcvtzs_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpCvt .fcvtzs .d2 5 (x 7) (x 9))))) =
      some (.vFp (.misc (.sveFpCvt .fcvtzs .d2 5 (x 7) (x 9)))) := by
  decide +kernel

def sveFpRoundSrc : ZReg :=
  (((ZReg.zero.setLane 32 0 0x40100000).setLane 32 1 0xC0100000)
    |>.setLane 32 2 0x3FE00000).setLane 32 3 0xBFE00000

def sveFpRoundMergeDst : ZReg :=
  (((ZReg.zero.setLane 32 0 0x3F800000).setLane 32 1 0x3F800000)
    |>.setLane 32 2 0x40A00000).setLane 32 3 0x40C00000

theorem sve_fp_rint_s_semantics :
    let full := svePtrueMask 31 32 128
    let part := svePtrueMask 2 32 128
    let src := sveFpRoundSrc
    let n := sveFpRintZ 32 128 .n part sveFpRoundMergeDst src
    let p := sveFpRintZ 32 128 .p full ZReg.zero src
    let m := sveFpRintZ 32 128 .m full ZReg.zero src
    let z := sveFpRintZ 32 128 .z full ZReg.zero src
    let a := sveFpRintZ 32 128 .a full ZReg.zero src
    let x := sveFpRintZ 32 128 .x full ZReg.zero src
    let i := sveFpRintZ 32 128 .i full ZReg.zero src
    n.getLane 32 0 = 0x40000000 ∧ n.getLane 32 1 = 0xC0000000 ∧
    n.getLane 32 2 = 0x40A00000 ∧ n.getLane 32 3 = 0x40C00000 ∧
    p.getLane 32 0 = 0x40400000 ∧ p.getLane 32 1 = 0xC0000000 ∧
    p.getLane 32 2 = 0x40000000 ∧ p.getLane 32 3 = 0xBF800000 ∧
    m.getLane 32 0 = 0x40000000 ∧ m.getLane 32 1 = 0xC0400000 ∧
    m.getLane 32 2 = 0x3F800000 ∧ m.getLane 32 3 = 0xC0000000 ∧
    z.getLane 32 0 = 0x40000000 ∧ z.getLane 32 1 = 0xC0000000 ∧
    z.getLane 32 2 = 0x3F800000 ∧ z.getLane 32 3 = 0xBF800000 ∧
    a.getLane 32 0 = 0x40000000 ∧ a.getLane 32 1 = 0xC0000000 ∧
    a.getLane 32 2 = 0x40000000 ∧ a.getLane 32 3 = 0xC0000000 ∧
    x.getLane 32 0 = 0x40000000 ∧ x.getLane 32 1 = 0xC0000000 ∧
    x.getLane 32 2 = 0x40000000 ∧ x.getLane 32 3 = 0xC0000000 ∧
    i.getLane 32 0 = 0x40000000 ∧ i.getLane 32 1 = 0xC0000000 ∧
    i.getLane 32 2 = 0x40000000 ∧ i.getLane 32 3 = 0xC0000000 := by
  native_decide

theorem sve_fp_cvt_s_semantics :
    let full := svePtrueMask 31 32 128
    let part := svePtrueMask 2 32 128
    let signedInts := (((ZReg.zero.setLane 32 0 0xFFFFFFFB).setLane 32 1 7)
      |>.setLane 32 2 0).setLane 32 3 3
    let unsignedInts := (((ZReg.zero.setLane 32 0 5).setLane 32 1 7)
      |>.setLane 32 2 0).setLane 32 3 3
    let signedFloats := (((ZReg.zero.setLane 32 0 0x40980000).setLane 32 1 0xC0700000)
      |>.setLane 32 2 0x41000000).setLane 32 3 0xBF000000
    let unsignedFloats := (((ZReg.zero.setLane 32 0 0x40980000).setLane 32 1 0x40700000)
      |>.setLane 32 2 0x41000000).setLane 32 3 0x3F000000
    let mergeDst := (((ZReg.zero.setLane 32 0 0x3F800000).setLane 32 1 0x3F800000)
      |>.setLane 32 2 0x41100000).setLane 32 3 0x41100000
    let sc := sveFpCvtZ 32 128 .scvtf part mergeDst signedInts
    let uc := sveFpCvtZ 32 128 .ucvtf full ZReg.zero unsignedInts
    let fz := sveFpCvtZ 32 128 .fcvtzs full ZReg.zero signedFloats
    let fu := sveFpCvtZ 32 128 .fcvtzu full ZReg.zero unsignedFloats
    sc.getLane 32 0 = 0xC0A00000 ∧ sc.getLane 32 1 = 0x40E00000 ∧
    sc.getLane 32 2 = 0x41100000 ∧ sc.getLane 32 3 = 0x41100000 ∧
    uc.getLane 32 0 = 0x40A00000 ∧ uc.getLane 32 1 = 0x40E00000 ∧
    uc.getLane 32 2 = 0x00000000 ∧ uc.getLane 32 3 = 0x40400000 ∧
    fz.getLane 32 0 = 4 ∧ fz.getLane 32 1 = 0xFFFFFFFD ∧
    fz.getLane 32 2 = 8 ∧ fz.getLane 32 3 = 0 ∧
    fu.getLane 32 0 = 4 ∧ fu.getLane 32 1 = 3 ∧
    fu.getLane 32 2 = 8 ∧ fu.getLane 32 3 = 0 := by
  native_decide

theorem sve_fp_cvt_d_semantics :
    let full := svePtrueMask 31 64 128
    let ints := (ZReg.zero.setLane 64 0 0xFFFFFFFFFFFFFFFB).setLane 64 1 7
    let floats := (ZReg.zero.setLane 64 0 0xC00E000000000000).setLane 64 1 0x4020000000000000
    let sc := sveFpCvtZ 64 128 .scvtf full ZReg.zero ints
    let fz := sveFpCvtZ 64 128 .fcvtzs full ZReg.zero floats
    sc.getLane 64 0 = 0xC014000000000000 ∧
    sc.getLane 64 1 = 0x401C000000000000 ∧
    fz.getLane 64 0 = 0xFFFFFFFFFFFFFFFD ∧
    fz.getLane 64 1 = 8 := by
  native_decide

/-! SVE predicated cross-size FP conversions (S<->D and integer<->FP). -/

theorem sve_fcvt_s_from_d_encodes :
    encode (.vFp (.misc (.sveFpCross .fcvt true 0 (x 0) (x 1)))) = 0x65CAA020 := by
  decide +kernel

theorem sve_fcvt_d_from_s_encodes :
    encode (.vFp (.misc (.sveFpCross .fcvt false 0 (x 0) (x 1)))) = 0x65CBA020 := by
  decide +kernel

theorem sve_scvtf_d_from_s_encodes :
    encode (.vFp (.misc (.sveFpCross .scvtf false 0 (x 0) (x 1)))) = 0x65D0A020 := by
  decide +kernel

theorem sve_scvtf_s_from_d_encodes :
    encode (.vFp (.misc (.sveFpCross .scvtf true 0 (x 0) (x 1)))) = 0x65D4A020 := by
  decide +kernel

theorem sve_ucvtf_d_from_s_encodes :
    encode (.vFp (.misc (.sveFpCross .ucvtf false 0 (x 0) (x 1)))) = 0x65D1A020 := by
  decide +kernel

theorem sve_ucvtf_s_from_d_encodes :
    encode (.vFp (.misc (.sveFpCross .ucvtf true 0 (x 0) (x 1)))) = 0x65D5A020 := by
  decide +kernel

theorem sve_fcvtzs_s_from_d_encodes :
    encode (.vFp (.misc (.sveFpCross .fcvtzs true 0 (x 0) (x 1)))) = 0x65D8A020 := by
  decide +kernel

theorem sve_fcvtzs_d_from_s_encodes :
    encode (.vFp (.misc (.sveFpCross .fcvtzs false 0 (x 0) (x 1)))) = 0x65DCA020 := by
  decide +kernel

theorem sve_fcvtzu_s_from_d_encodes :
    encode (.vFp (.misc (.sveFpCross .fcvtzu true 0 (x 0) (x 1)))) = 0x65D9A020 := by
  decide +kernel

theorem sve_fcvtzu_d_from_s_encodes :
    encode (.vFp (.misc (.sveFpCross .fcvtzu false 0 (x 0) (x 1)))) = 0x65DDA020 := by
  decide +kernel

theorem sve_scvtf_s_from_d_partial_encodes :
    encode (.vFp (.misc (.sveFpCross .scvtf true 3 (x 5) (x 10)))) = 0x65D4AD45 := by
  decide +kernel

theorem sve_fcvt_s_from_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpCross .fcvt true 2 (x 4) (x 9))))) =
      some (.vFp (.misc (.sveFpCross .fcvt true 2 (x 4) (x 9)))) := by
  decide +kernel

theorem sve_fcvtzs_d_from_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpCross .fcvtzs false 5 (x 7) (x 9))))) =
      some (.vFp (.misc (.sveFpCross .fcvtzs false 5 (x 7) (x 9)))) := by
  decide +kernel

theorem sve_fp_cross_float_semantics :
    let full := svePtrueMask 31 64 128
    let oneSlot := svePtrueMask 1 64 128
    let doubleSrc := (ZReg.zero.setLane 64 0 0x4004000000000000)
      |>.setLane 64 1 0xC010000000000000
    let floatSrc := (((ZReg.zero.setLane 32 0 0x40200000).setLane 32 1 0xC0800000)
      |>.setLane 32 2 0x41000000).setLane 32 3 0xC1800000
    let allOnes := sveReplicateZ 64 128 0xFFFFFFFFFFFFFFFF
    let narrow := sveFpCrossZ 128 .fcvt true full ZReg.zero doubleSrc
    let narrowPart := sveFpCrossZ 128 .fcvt true oneSlot allOnes doubleSrc
    let widen := sveFpCrossZ 128 .fcvt false full ZReg.zero floatSrc
    narrow.getLane 64 0 = 0x0000000040200000 ∧
    narrow.getLane 64 1 = 0x00000000C0800000 ∧
    narrowPart.getLane 64 0 = 0x0000000040200000 ∧
    narrowPart.getLane 64 1 = 0xFFFFFFFFFFFFFFFF ∧
    widen.getLane 64 0 = 0x4004000000000000 ∧
    widen.getLane 64 1 = 0x4020000000000000 := by
  native_decide

theorem sve_fp_cross_int_semantics :
    let full := svePtrueMask 31 64 128
    let doubleSigned := (ZReg.zero.setLane 64 0 0x4004000000000000)
      |>.setLane 64 1 0xC013000000000000
    let doubleUnsigned := (ZReg.zero.setLane 64 0 0x4013000000000000)
      |>.setLane 64 1 0x4020000000000000
    let floatSignedSparse := (((ZReg.zero.setLane 32 0 0xC0980000).setLane 32 1 0)
      |>.setLane 32 2 0xBF800000).setLane 32 3 0
    let floatUnsignedSparse := (((ZReg.zero.setLane 32 0 0x40980000).setLane 32 1 0)
      |>.setLane 32 2 0x41000000).setLane 32 3 0
    let int64Src := (ZReg.zero.setLane 64 0 0xFFFFFFFFFFFFFFFC)
      |>.setLane 64 1 0xFFFFFFFFFFFFFFFF
    let int32Sparse := (((ZReg.zero.setLane 32 0 5).setLane 32 1 0)
      |>.setLane 32 2 9).setLane 32 3 0
    let fzS := sveFpCrossZ 128 .fcvtzs true full ZReg.zero doubleSigned
    let fzD := sveFpCrossZ 128 .fcvtzs false full ZReg.zero floatSignedSparse
    let fuS := sveFpCrossZ 128 .fcvtzu true full ZReg.zero doubleUnsigned
    let fuD := sveFpCrossZ 128 .fcvtzu false full ZReg.zero floatUnsignedSparse
    let scS := sveFpCrossZ 128 .scvtf true full ZReg.zero int64Src
    let ucD := sveFpCrossZ 128 .ucvtf false full ZReg.zero int32Sparse
    fzS.getLane 64 0 = 2 ∧ fzS.getLane 64 1 = 0xFFFFFFFFFFFFFFFC ∧
    fzD.getLane 64 0 = 0xFFFFFFFFFFFFFFFC ∧ fzD.getLane 64 1 = 0xFFFFFFFFFFFFFFFF ∧
    fuS.getLane 64 0 = 4 ∧ fuS.getLane 64 1 = 8 ∧
    fuD.getLane 64 0 = 4 ∧ fuD.getLane 64 1 = 8 ∧
    scS.getLane 64 0 = 0x00000000C0800000 ∧
    scS.getLane 64 1 = 0x00000000BF800000 ∧
    ucD.getLane 64 0 = 0x4014000000000000 ∧
    ucD.getLane 64 1 = 0x4022000000000000 := by
  native_decide

/-! SVE predicated variable shifts LSL/LSR/ASR. -/

theorem sve_varshift_lsl_s_encodes :
    encode (.vFp (.misc (.sveVarShift .lsl 32 0 (x 0) (x 1)))) = 0x04938020 := by
  decide +kernel

theorem sve_varshift_lsr_s_encodes :
    encode (.vFp (.misc (.sveVarShift .lsr 32 0 (x 0) (x 1)))) = 0x04918020 := by
  decide +kernel

theorem sve_varshift_asr_s_encodes :
    encode (.vFp (.misc (.sveVarShift .asr 32 0 (x 0) (x 1)))) = 0x04908020 := by
  decide +kernel

theorem sve_varshift_lsl_b_encodes :
    encode (.vFp (.misc (.sveVarShift .lsl 8 0 (x 0) (x 1)))) = 0x04138020 := by
  decide +kernel

theorem sve_varshift_asr_d_encodes :
    encode (.vFp (.misc (.sveVarShift .asr 64 0 (x 0) (x 1)))) = 0x04D08020 := by
  decide +kernel

theorem sve_varshift_lsl_h_partial_encodes :
    encode (.vFp (.misc (.sveVarShift .lsl 16 3 (x 10) (x 20)))) = 0x04538E8A := by
  decide +kernel

theorem sve_varshift_asr_d_partial_encodes :
    encode (.vFp (.misc (.sveVarShift .asr 64 3 (x 10) (x 20)))) = 0x04D08E8A := by
  decide +kernel

theorem sve_varshift_lsl_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveVarShift .lsl 32 2 (x 4) (x 9))))) =
      some (.vFp (.misc (.sveVarShift .lsl 32 2 (x 4) (x 9)))) := by
  decide +kernel

theorem sve_varshift_asr_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveVarShift .asr 64 5 (x 7) (x 9))))) =
      some (.vFp (.misc (.sveVarShift .asr 64 5 (x 7) (x 9)))) := by
  decide +kernel

def sveVarShiftSrc32 : ZReg :=
  (((ZReg.zero.setLane 32 0 0x80000000).setLane 32 1 0xFFFF0000)
    |>.setLane 32 2 0x12345678).setLane 32 3 1

def sveVarShiftAmt32 : ZReg :=
  (((ZReg.zero.setLane 32 0 33).setLane 32 1 8)
    |>.setLane 32 2 4).setLane 32 3 31

theorem sve_var_shift_s_semantics :
    let part := svePtrueMask 2 32 128
    let full := svePtrueMask 31 32 128
    let src := sveVarShiftSrc32
    let amt := sveVarShiftAmt32
    let l := sveVarShiftZ .lsl 32 128 part src amt
    let r := sveVarShiftZ .lsr 32 128 full src amt
    let a := sveVarShiftZ .asr 32 128 full src amt
    l.getLane 32 0 = 0 ∧ l.getLane 32 1 = 0xFF000000 ∧
    l.getLane 32 2 = 0x12345678 ∧ l.getLane 32 3 = 1 ∧
    r.getLane 32 0 = 0 ∧ r.getLane 32 1 = 0x00FFFF00 ∧
    r.getLane 32 2 = 0x01234567 ∧ r.getLane 32 3 = 0 ∧
    a.getLane 32 0 = 0xFFFFFFFF ∧ a.getLane 32 1 = 0xFFFFFF00 ∧
    a.getLane 32 2 = 0x01234567 ∧ a.getLane 32 3 = 0 := by
  native_decide

theorem sve_var_shift_b_lsl_semantics :
    let full := svePtrueMask 31 8 128
    let src := (((ZReg.zero.setLane 8 0 0x80).setLane 8 1 0x01)
      |>.setLane 8 2 0x55).setLane 8 3 0xFF
    let amt := (((ZReg.zero.setLane 8 0 1).setLane 8 1 7)
      |>.setLane 8 2 1).setLane 8 3 0
    let r := sveVarShiftZ .lsl 8 128 full src amt
    r.getLane 8 0 = 0 ∧ r.getLane 8 1 = 0x80 ∧
    r.getLane 8 2 = 0xAA ∧ r.getLane 8 3 = 0xFF := by
  native_decide

theorem sve_var_shift_d_asr_semantics :
    let full := svePtrueMask 31 64 128
    let src := (ZReg.zero.setLane 64 0 0x8000000000000000).setLane 64 1 0x7FFFFFFFFFFFFFFF
    let amt := (ZReg.zero.setLane 64 0 63).setLane 64 1 0
    let r := sveVarShiftZ .asr 64 128 full src amt
    r.getLane 64 0 = 0xFFFFFFFFFFFFFFFF ∧ r.getLane 64 1 = 0x7FFFFFFFFFFFFFFF := by
  native_decide

/-! SVE2 SABD/UABD absolute difference and PMUL polynomial multiply. -/

theorem sve_sabd_b_encodes :
    encode (.vFp (.misc (.sveAbd false 8 0 (x 0) (x 1)))) = 0x040C0020 := by
  decide +kernel

theorem sve_sabd_h_encodes :
    encode (.vFp (.misc (.sveAbd false 16 0 (x 0) (x 1)))) = 0x044C0020 := by
  decide +kernel

theorem sve_sabd_s_encodes :
    encode (.vFp (.misc (.sveAbd false 32 0 (x 0) (x 1)))) = 0x048C0020 := by
  decide +kernel

theorem sve_sabd_d_encodes :
    encode (.vFp (.misc (.sveAbd false 64 0 (x 0) (x 1)))) = 0x04CC0020 := by
  decide +kernel

theorem sve_uabd_b_encodes :
    encode (.vFp (.misc (.sveAbd true 8 0 (x 0) (x 1)))) = 0x040D0020 := by
  decide +kernel

theorem sve_uabd_s_encodes :
    encode (.vFp (.misc (.sveAbd true 32 0 (x 0) (x 1)))) = 0x048D0020 := by
  decide +kernel

theorem sve_sabd_s_partial_encodes :
    encode (.vFp (.misc (.sveAbd false 32 3 (x 5) (x 10)))) = 0x048C0D45 := by
  decide +kernel

theorem sve_uabd_d_partial_encodes :
    encode (.vFp (.misc (.sveAbd true 64 3 (x 5) (x 10)))) = 0x04CD0D45 := by
  decide +kernel

theorem sve_pmul_0_1_2_encodes :
    encode (.vFp (.misc (.svePmul (x 0) (x 1) (x 2)))) = 0x04226420 := by
  decide +kernel

theorem sve_pmul_5_10_20_encodes :
    encode (.vFp (.misc (.svePmul (x 5) (x 10) (x 20)))) = 0x04346545 := by
  decide +kernel

theorem sve_pmul_31_encodes :
    encode (.vFp (.misc (.svePmul (x 31) (x 31) (x 31)))) = 0x043F67FF := by
  decide +kernel

theorem sve_sabd_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveAbd false 32 2 (x 4) (x 9))))) =
      some (.vFp (.misc (.sveAbd false 32 2 (x 4) (x 9)))) := by
  decide +kernel

theorem sve_pmul_roundtrip :
    decode? (encode (.vFp (.misc (.svePmul (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.svePmul (x 5) (x 10) (x 20)))) := by
  decide +kernel

def sveAbdA32 : ZReg :=
  (((ZReg.zero.setLane 32 0 0xFFFFFFF0).setLane 32 1 0x20)
    |>.setLane 32 2 0x11111111).setLane 32 3 0x22222222

def sveAbdB32 : ZReg :=
  (((ZReg.zero.setLane 32 0 0x10).setLane 32 1 0xFFFFFF80)
    |>.setLane 32 2 0x33333333).setLane 32 3 0x44444444

theorem sve_abd_semantics :
    let part := svePtrueMask 2 32 128
    let full := svePtrueMask 31 32 128
    let a := sveAbdA32
    let b := sveAbdB32
    let s := sveAbdZ false 32 128 part a b
    let u := sveAbdZ true 32 128 full a b
    s.getLane 32 0 = 32 ∧ s.getLane 32 1 = 160 ∧
    s.getLane 32 2 = 0x11111111 ∧ s.getLane 32 3 = 0x22222222 ∧
    u.getLane 32 0 = 0xFFFFFFE0 ∧ u.getLane 32 1 = 0xFFFFFF60 ∧
    u.getLane 32 2 = 0x22222222 ∧ u.getLane 32 3 = 0x22222222 := by
  native_decide

theorem sve_abd_b_boundary :
    let full := svePtrueMask 31 8 128
    let a := (ZReg.zero.setLane 8 0 0x80).setLane 8 1 0x7F
    let b := (ZReg.zero.setLane 8 0 0x7F).setLane 8 1 0x80
    let r := sveAbdZ false 8 128 full a b
    r.getLane 8 0 = 0xFF ∧ r.getLane 8 1 = 0xFF := by
  native_decide

theorem sve_pmul_semantics :
    let a := (((ZReg.zero.setLane 8 0 0x01).setLane 8 1 0x03)
      |>.setLane 8 2 0x12).setLane 8 3 0x80
    let b := (((ZReg.zero.setLane 8 0 0x02).setLane 8 1 0x05)
      |>.setLane 8 2 0x34).setLane 8 3 0x02
    let r := svePmulZ 128 a b
    r.getLane 8 0 = 0x02 ∧ r.getLane 8 1 = 0x0F ∧
    r.getLane 8 2 = 0x28 ∧ r.getLane 8 3 = 0x00 := by
  decide +kernel

/-! SVE TBL one/two-register table lookup. -/

theorem sve_tbl1_encodes :
    encode (.vFp (.misc (.sveTbl 1 (x 0) (x 1) (x 2)))) = 0x05223020 := by
  decide +kernel

theorem sve_tbl2_5_10_12_encodes :
    encode (.vFp (.misc (.sveTbl 2 (x 5) (x 10) (x 12)))) = 0x052C2945 := by
  decide +kernel

theorem sve_tbl2_0_3_5_encodes :
    encode (.vFp (.misc (.sveTbl 2 (x 0) (x 3) (x 5)))) = 0x05252860 := by
  decide +kernel

theorem sve_tbl1_roundtrip :
    decode? (encode (.vFp (.misc (.sveTbl 1 (x 4) (x 9) (x 12))))) =
      some (.vFp (.misc (.sveTbl 1 (x 4) (x 9) (x 12)))) := by
  decide +kernel

theorem sve_tbl2_roundtrip :
    decode? (encode (.vFp (.misc (.sveTbl 2 (x 5) (x 10) (x 12))))) =
      some (.vFp (.misc (.sveTbl 2 (x 5) (x 10) (x 12)))) := by
  decide +kernel

def sveByteTable (base : UInt64) : ZReg :=
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        go fuel (i + 1) (acc.setLane 8 i ((base + UInt64.ofNat i) &&& 0xFF))
  go 16 0 ZReg.zero

def sveTblIdx1 : ZReg :=
  (((((((ZReg.zero.setLane 8 0 0).setLane 8 1 1).setLane 8 2 15)
    |>.setLane 8 3 16).setLane 8 4 31).setLane 8 5 255)
    |>.setLane 8 6 5).setLane 8 7 4

def sveTblIdx2 : ZReg :=
  (((((((ZReg.zero.setLane 8 0 0).setLane 8 1 15).setLane 8 2 16)
    |>.setLane 8 3 31).setLane 8 4 32).setLane 8 5 255)
    |>.setLane 8 6 17).setLane 8 7 14

theorem sve_tbl_semantics :
    let t1 := sveByteTable 0x10
    let t2 := sveByteTable 0x50
    let r1 := sveTblZ 128 1 t1 ZReg.zero sveTblIdx1
    let r2 := sveTblZ 128 2 t1 t2 sveTblIdx2
    r1.getLane 8 0 = 0x10 ∧ r1.getLane 8 1 = 0x11 ∧
    r1.getLane 8 2 = 0x1F ∧ r1.getLane 8 3 = 0 ∧
    r1.getLane 8 4 = 0 ∧ r1.getLane 8 5 = 0 ∧
    r1.getLane 8 6 = 0x15 ∧ r1.getLane 8 7 = 0x14 ∧
    r2.getLane 8 0 = 0x10 ∧ r2.getLane 8 1 = 0x1F ∧
    r2.getLane 8 2 = 0x50 ∧ r2.getLane 8 3 = 0x5F ∧
    r2.getLane 8 4 = 0 ∧ r2.getLane 8 5 = 0 ∧
    r2.getLane 8 6 = 0x51 ∧ r2.getLane 8 7 = 0x1E := by
  decide +kernel

/-! SVE floating-point reductions FADDV/FMAXV/FMINV/FMAXNMV/FMINNMV. -/

theorem sve_faddv_s_encodes :
    encode (.vFp (.misc (.sveFpReduce .fadd .s4 (x 0) 0 (x 1)))) = 0x65802020 := by
  decide +kernel

theorem sve_fmaxv_s_encodes :
    encode (.vFp (.misc (.sveFpReduce .fmax .s4 (x 0) 0 (x 1)))) = 0x65862020 := by
  decide +kernel

theorem sve_fminv_s_encodes :
    encode (.vFp (.misc (.sveFpReduce .fmin .s4 (x 0) 0 (x 1)))) = 0x65872020 := by
  decide +kernel

theorem sve_fmaxnmv_s_encodes :
    encode (.vFp (.misc (.sveFpReduce .fmaxnm .s4 (x 0) 0 (x 1)))) = 0x65842020 := by
  decide +kernel

theorem sve_fminnmv_s_encodes :
    encode (.vFp (.misc (.sveFpReduce .fminnm .s4 (x 0) 0 (x 1)))) = 0x65852020 := by
  decide +kernel

theorem sve_faddv_d_encodes :
    encode (.vFp (.misc (.sveFpReduce .fadd .d2 (x 0) 0 (x 1)))) = 0x65C02020 := by
  decide +kernel

theorem sve_faddv_s_partial_encodes :
    encode (.vFp (.misc (.sveFpReduce .fadd .s4 (x 5) 3 (x 10)))) = 0x65802D45 := by
  decide +kernel

theorem sve_fmaxv_d_partial_encodes :
    encode (.vFp (.misc (.sveFpReduce .fmax .d2 (x 0) 2 (x 1)))) = 0x65C62820 := by
  decide +kernel

theorem sve_faddv_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpReduce .fadd .s4 (x 4) 2 (x 9))))) =
      some (.vFp (.misc (.sveFpReduce .fadd .s4 (x 4) 2 (x 9)))) := by
  decide +kernel

theorem sve_fmaxnmv_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpReduce .fmaxnm .d2 (x 7) 5 (x 9))))) =
      some (.vFp (.misc (.sveFpReduce .fmaxnm .d2 (x 7) 5 (x 9)))) := by
  decide +kernel

def sveFpReduceSrcS : ZReg :=
  (((ZReg.zero.setLane 32 0 0x3F800000).setLane 32 1 0x40200000)
    |>.setLane 32 2 0xC0800000).setLane 32 3 0x41000000

theorem sve_fp_reduce_s_semantics :
    let full := svePtrueMask 31 32 128
    let part := svePtrueMask 2 32 128
    let src := sveFpReduceSrcS
    sveFpReduce .fadd 32 128 full src = 0x40F00000 ∧
    sveFpReduce .fmax 32 128 full src = 0x41000000 ∧
    sveFpReduce .fmin 32 128 full src = 0xC0800000 ∧
    sveFpReduce .fmaxnm 32 128 full src = 0x41000000 ∧
    sveFpReduce .fminnm 32 128 full src = 0xC0800000 ∧
    sveFpReduce .fadd 32 128 part src = 0x40600000 ∧
    sveFpReduce .fmax 32 128 part src = 0x40200000 ∧
    sveFpReduce .fmin 32 128 part src = 0x3F800000 := by
  native_decide

theorem sve_fp_reduce_d_semantics :
    let full := svePtrueMask 31 64 128
    let src := (ZReg.zero.setLane 64 0 0x3FF8000000000000)
      |>.setLane 64 1 0xC000000000000000
    sveFpReduce .fadd 64 128 full src = 0xBFE0000000000000 ∧
    sveFpReduce .fmax 64 128 full src = 0x3FF8000000000000 ∧
    sveFpReduce .fmin 64 128 full src = 0xC000000000000000 := by
  native_decide

/-! SVE integer reductions SMAXV/SMINV/UMAXV/UMINV. -/

theorem sve_smaxv_s_encodes :
    encode (.vFp (.misc (.sveIntReduce true true 32 (x 0) 0 (x 1)))) = 0x04882020 := by
  decide +kernel

theorem sve_sminv_s_encodes :
    encode (.vFp (.misc (.sveIntReduce true false 32 (x 0) 0 (x 1)))) = 0x048A2020 := by
  decide +kernel

theorem sve_umaxv_s_encodes :
    encode (.vFp (.misc (.sveIntReduce false true 32 (x 0) 0 (x 1)))) = 0x04892020 := by
  decide +kernel

theorem sve_uminv_s_encodes :
    encode (.vFp (.misc (.sveIntReduce false false 32 (x 0) 0 (x 1)))) = 0x048B2020 := by
  decide +kernel

theorem sve_smaxv_b_encodes :
    encode (.vFp (.misc (.sveIntReduce true true 8 (x 0) 0 (x 1)))) = 0x04082020 := by
  decide +kernel

theorem sve_smaxv_h_encodes :
    encode (.vFp (.misc (.sveIntReduce true true 16 (x 0) 0 (x 1)))) = 0x04482020 := by
  decide +kernel

theorem sve_smaxv_d_encodes :
    encode (.vFp (.misc (.sveIntReduce true true 64 (x 0) 0 (x 1)))) = 0x04C82020 := by
  decide +kernel

theorem sve_smaxv_s_partial_encodes :
    encode (.vFp (.misc (.sveIntReduce true true 32 (x 5) 3 (x 10)))) = 0x04882D45 := by
  decide +kernel

theorem sve_sminv_b_partial_encodes :
    encode (.vFp (.misc (.sveIntReduce true false 8 (x 5) 3 (x 10)))) = 0x040A2D45 := by
  decide +kernel

theorem sve_umaxv_h_partial_encodes :
    encode (.vFp (.misc (.sveIntReduce false true 16 (x 5) 3 (x 10)))) = 0x04492D45 := by
  decide +kernel

theorem sve_uminv_d_partial_encodes :
    encode (.vFp (.misc (.sveIntReduce false false 64 (x 5) 3 (x 10)))) = 0x04CB2D45 := by
  decide +kernel

theorem sve_smaxv_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveIntReduce true true 32 (x 5) 3 (x 10))))) =
      some (.vFp (.misc (.sveIntReduce true true 32 (x 5) 3 (x 10)))) := by
  decide +kernel

theorem sve_uminv_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveIntReduce false false 64 (x 5) 3 (x 10))))) =
      some (.vFp (.misc (.sveIntReduce false false 64 (x 5) 3 (x 10)))) := by
  decide +kernel

def sveIntReduceSrcS : ZReg :=
  (((ZReg.zero.setLane 32 0 0xFFFFFFF6).setLane 32 1 0x14)
    |>.setLane 32 2 0xFFFFFFFB).setLane 32 3 7

theorem sve_int_reduce_s_semantics :
    let full := svePtrueMask 31 32 128
    let part := svePtrueMask 2 32 128
    let src := sveIntReduceSrcS
    sveIntReduce true true 32 128 full src = 0x14 ∧
    sveIntReduce true false 32 128 full src = 0xFFFFFFF6 ∧
    sveIntReduce false true 32 128 full src = 0xFFFFFFFB ∧
    sveIntReduce false false 32 128 full src = 7 ∧
    sveIntReduce false true 32 128 part src = 0xFFFFFFF6 ∧
    sveIntReduce false false 32 128 part src = 0x14 := by
  decide +kernel

theorem sve_int_reduce_bh_d_semantics :
    let fullB := svePtrueMask 31 8 128
    let fullH := svePtrueMask 31 16 128
    let fullD := svePtrueMask 31 64 128
    let srcB := (((ZReg.zero.setLane 8 0 0x80).setLane 8 1 0x7F)
      |>.setLane 8 2 0xFF).setLane 8 3 0
    let srcH := (((ZReg.zero.setLane 16 0 0x8000).setLane 16 1 0x7FFF)
      |>.setLane 16 2 0xFFFF).setLane 16 3 1
    let srcD := (ZReg.zero.setLane 64 0 0x8000000000000000)
      |>.setLane 64 1 0x7FFFFFFFFFFFFFFF
    sveIntReduce true true 8 128 fullB srcB = 0x7F ∧
    sveIntReduce true false 8 128 fullB srcB = 0x80 ∧
    sveIntReduce false true 8 128 fullB srcB = 0xFF ∧
    sveIntReduce false false 8 128 fullB srcB = 0 ∧
    sveIntReduce true true 16 128 fullH srcH = 0x7FFF ∧
    sveIntReduce true false 16 128 fullH srcH = 0x8000 ∧
    sveIntReduce false true 16 128 fullH srcH = 0xFFFF ∧
    sveIntReduce false false 16 128 fullH srcH = 0 ∧
    sveIntReduce true true 64 128 fullD srcD = 0x7FFFFFFFFFFFFFFF ∧
    sveIntReduce true false 64 128 fullD srcD = 0x8000000000000000 ∧
    sveIntReduce false true 64 128 fullD srcD = 0x8000000000000000 ∧
    sveIntReduce false false 64 128 fullD srcD = 0x7FFFFFFFFFFFFFFF := by
  native_decide

/-! SVE bitwise reductions ANDV/ORV/EORV. -/

theorem sve_andv_b_encodes :
    encode (.vFp (.misc (.sveBitReduce .and 8 (x 0) 0 (x 1)))) = 0x041A2020 := by
  decide +kernel

theorem sve_orv_b_encodes :
    encode (.vFp (.misc (.sveBitReduce .orr 8 (x 0) 0 (x 1)))) = 0x04182020 := by
  decide +kernel

theorem sve_eorv_b_encodes :
    encode (.vFp (.misc (.sveBitReduce .eor 8 (x 0) 0 (x 1)))) = 0x04192020 := by
  decide +kernel

theorem sve_andv_h_encodes :
    encode (.vFp (.misc (.sveBitReduce .and 16 (x 0) 0 (x 1)))) = 0x045A2020 := by
  decide +kernel

theorem sve_andv_s_encodes :
    encode (.vFp (.misc (.sveBitReduce .and 32 (x 0) 0 (x 1)))) = 0x049A2020 := by
  decide +kernel

theorem sve_andv_d_encodes :
    encode (.vFp (.misc (.sveBitReduce .and 64 (x 0) 0 (x 1)))) = 0x04DA2020 := by
  decide +kernel

theorem sve_orv_h_encodes :
    encode (.vFp (.misc (.sveBitReduce .orr 16 (x 0) 0 (x 1)))) = 0x04582020 := by
  decide +kernel

theorem sve_eorv_s_encodes :
    encode (.vFp (.misc (.sveBitReduce .eor 32 (x 0) 0 (x 1)))) = 0x04992020 := by
  decide +kernel

theorem sve_andv_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveBitReduce .and 32 (x 5) 3 (x 10))))) =
      some (.vFp (.misc (.sveBitReduce .and 32 (x 5) 3 (x 10)))) := by
  decide +kernel

theorem sve_eorv_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveBitReduce .eor 64 (x 5) 3 (x 10))))) =
      some (.vFp (.misc (.sveBitReduce .eor 64 (x 5) 3 (x 10)))) := by
  decide +kernel

theorem sve_bit_reduce_s_semantics :
    let full := svePtrueMask 31 32 128
    let part := svePtrueMask 2 32 128
    let src := (((ZReg.zero.setLane 32 0 0xF0F0F0F0).setLane 32 1 0x0FF00FF0)
      |>.setLane 32 2 0x12345678).setLane 32 3 0x00FF00FF
    sveBitReduce .and 32 128 full src = 0x00300070 ∧
    sveBitReduce .orr 32 128 full src = 0xFFFFFFFF ∧
    sveBitReduce .eor 32 128 full src = 0xEDCBA987 ∧
    sveBitReduce .orr 32 128 part src = 0xFFF0FFF0 ∧
    sveBitReduce .and 32 128 PReg.zero src = 0xFFFFFFFF ∧
    sveBitReduce .orr 32 128 PReg.zero src = 0 ∧
    sveBitReduce .eor 32 128 PReg.zero src = 0 := by
  decide +kernel

theorem sve_bit_reduce_d_semantics :
    let full := svePtrueMask 31 64 128
    let src := (ZReg.zero.setLane 64 0 0xFFFF0000FFFF0000)
      |>.setLane 64 1 0x0F0F0F0F0F0F0F0F
    sveBitReduce .and 64 128 full src = 0x0F0F00000F0F0000 ∧
    sveBitReduce .orr 64 128 full src = 0xFFFF0F0FFFFF0F0F ∧
    sveBitReduce .eor 64 128 full src = 0xF0F00F0FF0F00F0F ∧
    sveBitReduce .and 64 128 PReg.zero src = 0xFFFFFFFFFFFFFFFF ∧
    sveBitReduce .orr 64 128 PReg.zero src = 0 ∧
    sveBitReduce .eor 64 128 PReg.zero src = 0 := by
  decide +kernel

/-! SVE2 signed/unsigned rounding variable shifts SRSHL/URSHL. -/

theorem sve_srshl_s_encodes :
    encode (.vFp (.misc (.sveRshl false 32 0 (x 0) (x 1)))) = 0x44828020 := by
  decide +kernel

theorem sve_urshl_s_encodes :
    encode (.vFp (.misc (.sveRshl true 32 0 (x 0) (x 1)))) = 0x44838020 := by
  decide +kernel

theorem sve_srshl_d_encodes :
    encode (.vFp (.misc (.sveRshl false 64 0 (x 0) (x 1)))) = 0x44C28020 := by
  decide +kernel

theorem sve_urshl_b_encodes :
    encode (.vFp (.misc (.sveRshl true 8 0 (x 0) (x 1)))) = 0x44038020 := by
  decide +kernel

theorem sve_srshl_s_partial_encodes :
    encode (.vFp (.misc (.sveRshl false 32 1 (x 0) (x 1)))) = 0x44828420 := by
  decide +kernel

theorem sve_srshl_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveRshl false 32 2 (x 4) (x 9))))) =
      some (.vFp (.misc (.sveRshl false 32 2 (x 4) (x 9)))) := by
  decide +kernel

theorem sve_urshl_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveRshl true 64 5 (x 7) (x 9))))) =
      some (.vFp (.misc (.sveRshl true 64 5 (x 7) (x 9)))) := by
  decide +kernel

def sveRshlSrcMix : ZReg :=
  (((ZReg.zero.setLane 32 0 0xFFFFFFFD).setLane 32 1 3)
    |>.setLane 32 2 0x7FFFFFFF).setLane 32 3 0x80000000

def sveRshlAmtMix : ZReg :=
  (((ZReg.zero.setLane 32 0 1).setLane 32 1 0xFFFFFFFF)
    |>.setLane 32 2 31).setLane 32 3 0xFFFFFFE1

theorem sve_rshl_s_semantics :
    let full := svePtrueMask 31 32 128
    let part := svePtrueMask 2 32 128
    let src := sveRshlSrcMix
    let amt := sveRshlAmtMix
    let ps := sveRshlZ false 32 128 part src amt
    let s := sveRshlZ false 32 128 full src amt
    let u := sveRshlZ true 32 128 full src amt
    ps.getLane 32 0 = 0xFFFFFFFA ∧ ps.getLane 32 1 = 2 ∧
    ps.getLane 32 2 = 0x7FFFFFFF ∧ ps.getLane 32 3 = 0x80000000 ∧
    s.getLane 32 0 = 0xFFFFFFFA ∧ s.getLane 32 1 = 2 ∧
    s.getLane 32 2 = 0x80000000 ∧ s.getLane 32 3 = 0xFFFFFFFF ∧
    u.getLane 32 0 = 0xFFFFFFFA ∧ u.getLane 32 1 = 2 ∧
    u.getLane 32 2 = 0x80000000 ∧ u.getLane 32 3 = 1 := by
  decide +kernel

theorem sve_rshl_edge_semantics :
    let full := svePtrueMask 31 32 128
    let srcEdge := (((ZReg.zero.setLane 32 0 0x80000000).setLane 32 1 0x80000000)
      |>.setLane 32 2 1).setLane 32 3 1
    let amtEdge := (((ZReg.zero.setLane 32 0 32).setLane 32 1 0xFFFFFFE0)
      |>.setLane 32 2 0).setLane 32 3 2
    let srcU := (((ZReg.zero.setLane 32 0 0xFFFFFFFF).setLane 32 1 0x80000000)
      |>.setLane 32 2 5).setLane 32 3 5
    let amtU := (((ZReg.zero.setLane 32 0 0xFFFFFFE0).setLane 32 1 32)
      |>.setLane 32 2 0).setLane 32 3 0xFFFFFFDF
    let se := sveRshlZ false 32 128 full srcEdge amtEdge
    let ue := sveRshlZ true 32 128 full srcU amtU
    se.getLane 32 0 = 0 ∧ se.getLane 32 1 = 0 ∧
    se.getLane 32 2 = 1 ∧ se.getLane 32 3 = 4 ∧
    ue.getLane 32 0 = 1 ∧ ue.getLane 32 1 = 0 ∧
    ue.getLane 32 2 = 5 ∧ ue.getLane 32 3 = 0 := by
  decide +kernel

/-! SVE LASTA/LASTB last-active-element instructions. -/

theorem sve_lasta_b_encodes :
    encode (.vFp (.misc (.sveLast true 8 (x 0) 0 (x 1)))) = 0x05228020 := by
  decide +kernel

theorem sve_lastb_b_encodes :
    encode (.vFp (.misc (.sveLast false 8 (x 0) 0 (x 1)))) = 0x05238020 := by
  decide +kernel

theorem sve_lasta_h_encodes :
    encode (.vFp (.misc (.sveLast true 16 (x 0) 0 (x 1)))) = 0x05628020 := by
  decide +kernel

theorem sve_lasta_s_encodes :
    encode (.vFp (.misc (.sveLast true 32 (x 0) 0 (x 1)))) = 0x05A28020 := by
  decide +kernel

theorem sve_lasta_d_encodes :
    encode (.vFp (.misc (.sveLast true 64 (x 0) 0 (x 1)))) = 0x05E28020 := by
  decide +kernel

theorem sve_lastb_s_partial_encodes :
    encode (.vFp (.misc (.sveLast false 32 (x 0) 3 (x 10)))) = 0x05A38D40 := by
  decide +kernel

theorem sve_lasta_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveLast true 32 (x 4) 2 (x 9))))) =
      some (.vFp (.misc (.sveLast true 32 (x 4) 2 (x 9)))) := by
  decide +kernel

theorem sve_lastb_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveLast false 64 (x 7) 5 (x 9))))) =
      some (.vFp (.misc (.sveLast false 64 (x 7) 5 (x 9)))) := by
  decide +kernel

theorem sve_last_s_semantics :
    let src := (((ZReg.zero.setLane 32 0 11).setLane 32 1 22)
      |>.setLane 32 2 33).setLane 32 3 44
    let vl2 := svePtrueMask 2 32 128
    let vl3 := svePtrueMask 3 32 128
    let full := svePtrueMask 31 32 128
    sveLast true 32 128 vl2 src = 33 ∧
    sveLast false 32 128 vl2 src = 22 ∧
    sveLast true 32 128 vl3 src = 44 ∧
    sveLast false 32 128 vl3 src = 33 ∧
    sveLast true 32 128 PReg.zero src = 11 ∧
    sveLast false 32 128 PReg.zero src = 44 ∧
    sveLast true 32 128 full src = 11 ∧
    sveLast false 32 128 full src = 44 := by
  decide +kernel

theorem sve_last_bhd_semantics :
    let srcB := sveByteTable 0x10
    let srcH := (((((((ZReg.zero.setLane 16 0 0x100).setLane 16 1 0x200)
      |>.setLane 16 2 0x300).setLane 16 3 0x400).setLane 16 4 0x500)
      |>.setLane 16 5 0x600).setLane 16 6 0x700).setLane 16 7 0x800
    let srcD := (ZReg.zero.setLane 64 0 0x1111111111111111)
      |>.setLane 64 1 0x2222222222222222
    sveLast true 8 128 (svePtrueMask 8 8 128) srcB = 0x18 ∧
    sveLast false 8 128 (svePtrueMask 8 8 128) srcB = 0x17 ∧
    sveLast true 16 128 (svePtrueMask 3 16 128) srcH = 0x400 ∧
    sveLast false 16 128 (svePtrueMask 3 16 128) srcH = 0x300 ∧
    sveLast true 64 128 (svePtrueMask 1 64 128) srcD = 0x2222222222222222 ∧
    sveLast false 64 128 (svePtrueMask 1 64 128) srcD = 0x1111111111111111 := by
  decide +kernel

/-! SVE first-fault register SETFFR/RDFFR/WRFFR. -/

theorem sve_setffr_encodes :
    encode (.vFp (.misc .sveSetffr)) = 0x252C9000 := by
  decide +kernel

theorem sve_wrffr_p0_encodes :
    encode (.vFp (.misc (.sveWrffr 0))) = 0x25289000 := by
  decide +kernel

theorem sve_wrffr_p5_encodes :
    encode (.vFp (.misc (.sveWrffr 5))) = 0x252890A0 := by
  decide +kernel

theorem sve_wrffr_p15_encodes :
    encode (.vFp (.misc (.sveWrffr 15))) = 0x252891E0 := by
  decide +kernel

theorem sve_rdffr_p0_encodes :
    encode (.vFp (.misc (.sveRdffr 0 0 false))) = 0x2519F000 := by
  decide +kernel

theorem sve_rdffr_p5_encodes :
    encode (.vFp (.misc (.sveRdffr 5 0 false))) = 0x2519F005 := by
  decide +kernel

theorem sve_rdffr_p15_encodes :
    encode (.vFp (.misc (.sveRdffr 15 0 false))) = 0x2519F00F := by
  decide +kernel

theorem sve_rdffr_p0_p0_encodes :
    encode (.vFp (.misc (.sveRdffr 0 0 true))) = 0x2518F000 := by
  decide +kernel

theorem sve_rdffr_p5_p2_encodes :
    encode (.vFp (.misc (.sveRdffr 5 2 true))) = 0x2518F045 := by
  decide +kernel

theorem sve_rdffr_p15_p15_encodes :
    encode (.vFp (.misc (.sveRdffr 15 15 true))) = 0x2518F1EF := by
  decide +kernel

theorem sve_wrffr_roundtrip :
    decode? (encode (.vFp (.misc (.sveWrffr 5)))) =
      some (.vFp (.misc (.sveWrffr 5))) := by
  decide +kernel

theorem sve_rdffr_pred_roundtrip :
    decode? (encode (.vFp (.misc (.sveRdffr 5 2 true)))) =
      some (.vFp (.misc (.sveRdffr 5 2 true))) := by
  decide +kernel

theorem sve_setffr_roundtrip :
    decode? (encode (.vFp (.misc .sveSetffr))) = some (.vFp (.misc .sveSetffr)) := by
  decide +kernel

def sveFfrStateSet : State :=
  match exec { pc := 0 } (.vFp (.misc .sveSetffr)) with
  | .running s => s
  | _ => { pc := 0 }

theorem sve_setffr_semantics :
    sveFfrStateSet.sve.ffr.w0 = 0xFFFF ∧
    sveFfrStateSet.sve.ffr.w1 = 0 := by
  decide +kernel

def sveFfrWriteState : State :=
  let s0 : State := { pc := 0, sve := ({} : SveState).setP 5 (svePtrueMask 8 8 128) }
  match exec s0 (.vFp (.misc (.sveWrffr 5))) with
  | .running s => s
  | _ => s0

def sveFfrReadState : State :=
  match exec sveFfrWriteState (.vFp (.misc (.sveRdffr 3 0 false))) with
  | .running s => s
  | _ => sveFfrWriteState

theorem sve_wrffr_rdffr_semantics :
    sveFfrWriteState.sve.ffr.w0 = 0xFF ∧
    sveFfrReadState.sve.getP 3 = svePtrueMask 8 8 128 := by
  decide +kernel

def sveFfrPredState : State :=
  let s0 : State := { sveFfrStateSet with sve := sveFfrStateSet.sve.setP 4 (svePtrueMask 8 8 128) }
  match exec s0 (.vFp (.misc (.sveRdffr 5 4 true))) with
  | .running s => s
  | _ => s0

theorem sve_rdffr_predicated_semantics :
    sveFfrPredState.sve.getP 5 = svePtrueMask 8 8 128 := by
  decide +kernel

/-! SVE FADDA floating-point accumulating reduction. -/

theorem sve_fadda_s_encodes :
    encode (.vFp (.misc (.sveFpAddAcc .s4 (x 0) 0 (x 1)))) = 0x65982020 := by
  decide +kernel

theorem sve_fadda_d_encodes :
    encode (.vFp (.misc (.sveFpAddAcc .d2 (x 0) 0 (x 1)))) = 0x65D82020 := by
  decide +kernel

theorem sve_fadda_s_partial_encodes :
    encode (.vFp (.misc (.sveFpAddAcc .s4 (x 5) 3 (x 10)))) = 0x65982D45 := by
  decide +kernel

theorem sve_fadda_d_partial_encodes :
    encode (.vFp (.misc (.sveFpAddAcc .d2 (x 7) 7 (x 31)))) = 0x65D83FE7 := by
  decide +kernel

theorem sve_fadda_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpAddAcc .s4 (x 5) 3 (x 10))))) =
      some (.vFp (.misc (.sveFpAddAcc .s4 (x 5) 3 (x 10)))) := by
  decide +kernel

theorem sve_fadda_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpAddAcc .d2 (x 7) 7 (x 31))))) =
      some (.vFp (.misc (.sveFpAddAcc .d2 (x 7) 7 (x 31)))) := by
  decide +kernel

theorem sve_fadda_semantics :
    let srcS := (((ZReg.zero.setLane 32 0 0x3F800000).setLane 32 1 0x40000000)
      |>.setLane 32 2 0x40400000).setLane 32 3 0x40800000
    let full := svePtrueMask 31 32 128
    let part := svePtrueMask 2 32 128
    let srcD := (ZReg.zero.setLane 64 0 0x3FF8000000000000)
      |>.setLane 64 1 0x4004000000000000
    sveFpAddAcc 32 128 0x41200000 full srcS = 0x41A00000 ∧
    sveFpAddAcc 32 128 0x41200000 part srcS = 0x41500000 ∧
    sveFpAddAcc 32 128 0x41200000 PReg.zero srcS = 0x41200000 ∧
    sveFpAddAcc 64 128 0x4024000000000000 (svePtrueMask 31 64 128) srcD =
      0x402C000000000000 := by
  native_decide

/-! SVE gather loads and scatter stores. -/

theorem sve_ld1w_uxtw_encodes :
    encode (.vFp (.misc (.sveGather false 32 false false 0 (x 0) (x 1) (x 2)))) =
      0x85024020 := by
  decide +kernel

theorem sve_ld1w_uxtw_scaled_encodes :
    encode (.vFp (.misc (.sveGather false 32 false true 0 (x 0) (x 1) (x 2)))) =
      0x85224020 := by
  decide +kernel

theorem sve_ld1w_sxtw_encodes :
    encode (.vFp (.misc (.sveGather false 32 true false 0 (x 0) (x 1) (x 2)))) =
      0x85424020 := by
  decide +kernel

theorem sve_ld1w_sxtw_scaled_encodes :
    encode (.vFp (.misc (.sveGather false 32 true true 0 (x 0) (x 1) (x 2)))) =
      0x85624020 := by
  decide +kernel

theorem sve_st1w_uxtw_encodes :
    encode (.vFp (.misc (.sveGather true 32 false false 0 (x 0) (x 1) (x 2)))) =
      0xE5428020 := by
  decide +kernel

theorem sve_st1w_uxtw_scaled_encodes :
    encode (.vFp (.misc (.sveGather true 32 false true 0 (x 0) (x 1) (x 2)))) =
      0xE5628020 := by
  decide +kernel

theorem sve_st1w_sxtw_encodes :
    encode (.vFp (.misc (.sveGather true 32 true false 0 (x 0) (x 1) (x 2)))) =
      0xE542C020 := by
  decide +kernel

theorem sve_st1w_sxtw_scaled_encodes :
    encode (.vFp (.misc (.sveGather true 32 true true 0 (x 0) (x 1) (x 2)))) =
      0xE562C020 := by
  decide +kernel

theorem sve_ld1d_unscaled_encodes :
    encode (.vFp (.misc (.sveGather false 64 false false 0 (x 0) (x 1) (x 2)))) =
      0xC5C2C020 := by
  decide +kernel

theorem sve_ld1d_scaled_encodes :
    encode (.vFp (.misc (.sveGather false 64 false true 0 (x 0) (x 1) (x 2)))) =
      0xC5E2C020 := by
  decide +kernel

theorem sve_st1d_unscaled_encodes :
    encode (.vFp (.misc (.sveGather true 64 false false 0 (x 0) (x 1) (x 2)))) =
      0xE582A020 := by
  decide +kernel

theorem sve_st1d_scaled_encodes :
    encode (.vFp (.misc (.sveGather true 64 false true 0 (x 0) (x 1) (x 2)))) =
      0xE5A2A020 := by
  decide +kernel

theorem sve_ld1w_partial_encodes :
    encode (.vFp (.misc (.sveGather false 32 false true 1 (x 0) (x 1) (x 2)))) =
      0x85224420 := by
  decide +kernel

theorem sve_ld1w_sxtw_scaled_roundtrip :
    decode? (encode (.vFp (.misc (.sveGather false 32 true true 2 (x 4) (x 9) (x 12))))) =
      some (.vFp (.misc (.sveGather false 32 true true 2 (x 4) (x 9) (x 12)))) := by
  decide +kernel

theorem sve_st1d_scaled_roundtrip :
    decode? (encode (.vFp (.misc (.sveGather true 64 false true 5 (x 7) (x 9) (x 17))))) =
      some (.vFp (.misc (.sveGather true 64 false true 5 (x 7) (x 9) (x 17)))) := by
  decide +kernel

theorem sve_gather_scatter_semantics :
    let mem0 := (((Memory.zero.write64 0x1000 0x2222222211111111).write64 0x1008
      0x4444444433333333).write64 0x1010 0x6666666655555555)
    let idxU := (((ZReg.zero.setLane 32 0 0).setLane 32 1 1)
      |>.setLane 32 2 2).setLane 32 3 3
    let idxS := (((ZReg.zero.setLane 32 0 0xFFFFFFFC).setLane 32 1 0xFFFFFFFD)
      |>.setLane 32 2 0xFFFFFFFE).setLane 32 3 0xFFFFFFFF
    let full := svePtrueMask 31 32 128
    let part := svePtrueMask 2 32 128
    let gU := sveGatherZ mem0 0x1000 idxU full 32 128 false true
    let gS := sveGatherZ mem0 0x1010 idxS full 32 128 true true
    let gP := sveGatherZ mem0 0x1000 idxU part 32 128 false true
    let vals := (((ZReg.zero.setLane 32 0 10).setLane 32 1 20)
      |>.setLane 32 2 30).setLane 32 3 40
    let idxSc := (((ZReg.zero.setLane 32 0 2).setLane 32 1 0)
      |>.setLane 32 2 3).setLane 32 3 1
    let scMem := sveScatterMem Memory.zero 0x2000 idxSc full 32 128 false true vals
    let idxD := (ZReg.zero.setLane 64 0 0).setLane 64 1 2
    let memD := (((Memory.zero.write64 0x3000 0x1111111111111111).write64 0x3008
      0x2222222222222222).write64 0x3010 0x3333333333333333)
    let gD := sveGatherZ memD 0x3000 idxD (svePtrueMask 31 64 128) 64 128 false true
    gU.getLane 32 0 = 0x11111111 ∧ gU.getLane 32 1 = 0x22222222 ∧
    gU.getLane 32 2 = 0x33333333 ∧ gU.getLane 32 3 = 0x44444444 ∧
    gS.getLane 32 0 = 0x11111111 ∧ gS.getLane 32 1 = 0x22222222 ∧
    gS.getLane 32 2 = 0x33333333 ∧ gS.getLane 32 3 = 0x44444444 ∧
    gP.getLane 32 0 = 0x11111111 ∧ gP.getLane 32 1 = 0x22222222 ∧
    gP.getLane 32 2 = 0 ∧ gP.getLane 32 3 = 0 ∧
    scMem.read64 0x2000 = 0x0000002800000014 ∧
    scMem.read64 0x2008 = 0x0000001E0000000A ∧
    gD.getLane 64 0 = 0x1111111111111111 ∧
    gD.getLane 64 1 = 0x3333333333333333 := by
  native_decide

/-! SVE predicated MOV/CPY immediate and GPR forms. -/

theorem sve_mov_pred_imm_b_neg1_encodes :
    encode (.vFp (.misc (.sveMovPredImm 8 (x 0) 0xFF false 0))) = 0x05105FE0 := by
  decide +kernel

theorem sve_mov_pred_imm_h_1200_encodes :
    encode (.vFp (.misc (.sveMovPredImm 16 (x 0) 0x12 true 0))) = 0x05506240 := by
  decide +kernel

theorem sve_mov_pred_imm_s_7_encodes :
    encode (.vFp (.misc (.sveMovPredImm 32 (x 0) 7 false 0))) = 0x059040E0 := by
  decide +kernel

theorem sve_mov_pred_imm_d_15_encodes :
    encode (.vFp (.misc (.sveMovPredImm 64 (x 0) 15 false 0))) = 0x05D041E0 := by
  decide +kernel

theorem sve_mov_pred_imm_s_p1_encodes :
    encode (.vFp (.misc (.sveMovPredImm 32 (x 0) 7 false 1))) = 0x059140E0 := by
  decide +kernel

theorem sve_mov_pred_imm_s_neg128_z5_p3_encodes :
    encode (.vFp (.misc (.sveMovPredImm 32 (x 5) 0x80 false 3))) = 0x05935005 := by
  decide +kernel

theorem sve_mov_pred_gpr_b_encodes :
    encode (.vFp (.misc (.sveMovPredGpr 8 (x 0) (x 1) 0))) = 0x0528A020 := by
  decide +kernel

theorem sve_mov_pred_gpr_h_encodes :
    encode (.vFp (.misc (.sveMovPredGpr 16 (x 0) (x 1) 0))) = 0x0568A020 := by
  decide +kernel

theorem sve_mov_pred_gpr_s_encodes :
    encode (.vFp (.misc (.sveMovPredGpr 32 (x 0) (x 1) 0))) = 0x05A8A020 := by
  decide +kernel

theorem sve_mov_pred_gpr_d_encodes :
    encode (.vFp (.misc (.sveMovPredGpr 64 (x 0) (x 1) 0))) = 0x05E8A020 := by
  decide +kernel

theorem sve_mov_pred_gpr_s_z5_p3_encodes :
    encode (.vFp (.misc (.sveMovPredGpr 32 (x 5) (x 10) 3))) = 0x05A8AD45 := by
  decide +kernel

theorem sve_mov_pred_imm_roundtrip :
    decode? (encode (.vFp (.misc (.sveMovPredImm 16 (x 5) 0x12 true 3)))) =
      some (.vFp (.misc (.sveMovPredImm 16 (x 5) 0x12 true 3))) := by
  decide +kernel

theorem sve_mov_pred_gpr_roundtrip :
    decode? (encode (.vFp (.misc (.sveMovPredGpr 32 (x 5) (x 10) 3)))) =
      some (.vFp (.misc (.sveMovPredGpr 32 (x 5) (x 10) 3))) := by
  decide +kernel

def sveMovPredInitS : ZReg :=
  (((ZReg.zero.setLane 32 0 1).setLane 32 1 2)
    |>.setLane 32 2 3).setLane 32 3 4

theorem sve_mov_pred_semantics :
    let part := svePtrueMask 2 32 128
    let fullS := svePtrueMask 31 32 128
    let init := sveMovPredInitS
    let a := sveMovPredImmZ 32 128 7 false part init
    let b := sveMovPredImmZ 32 128 0x80 false fullS init
    let c := sveMovPredGprZ 32 128 part init 0x1122334455667788
    let d := sveMovPredGprZ 64 128 (svePtrueMask 31 64 128) ZReg.zero
      0x1122334455667788
    a.getLane 32 0 = 7 ∧ a.getLane 32 1 = 7 ∧
    a.getLane 32 2 = 3 ∧ a.getLane 32 3 = 4 ∧
    b.getLane 32 0 = 0xFFFFFF80 ∧ b.getLane 32 3 = 0xFFFFFF80 ∧
    c.getLane 32 0 = 0x55667788 ∧ c.getLane 32 1 = 0x55667788 ∧
    c.getLane 32 2 = 3 ∧ c.getLane 32 3 = 4 ∧
    d.getLane 64 0 = 0x1122334455667788 ∧
    d.getLane 64 1 = 0x1122334455667788 := by
  decide +kernel

theorem sve_mov_pred_width_semantics :
    let full8 := svePtrueMask 31 8 128
    let full16 := svePtrueMask 31 16 128
    let full32 := svePtrueMask 31 32 128
    let full64 := svePtrueMask 31 64 128
    let src := sveMovPredInitS
    (sveMovPredImmZ 16 128 0x12 true full16 ZReg.zero).getLane 16 7 = 0x1200 ∧
    (sveMovPredImmZ 8 128 0xFF false full8 ZReg.zero).getLane 8 15 = 0xFF ∧
    (sveMovPredImmZ 64 128 15 false full64 ZReg.zero).getLane 64 1 = 15 ∧
    (sveMovPredGprZ 8 128 full8 ZReg.zero 0x1122334455667788).getLane 8 15 = 0x88 ∧
    (sveMovPredGprZ 16 128 full16 ZReg.zero 0x1122334455667788).getLane 16 7 = 0x7788 ∧
    (sveMovPredGprZ 32 128 full32 src 0x55667788).getLane 32 0 = 0x55667788 ∧
    (sveMovPredGprZ 32 128 full32 src 0x55667788).getLane 32 3 = 0x55667788 := by
  decide +kernel

/-! SVE2 rounding shift right SRSHR/URSHR. -/

theorem sve_srshr_b_1_encodes :
    encode (.vFp (.misc (.sveRoundShift false 8 0 (x 0) 1))) = 0x040C81E0 := by
  decide +kernel

theorem sve_srshr_h_1_encodes :
    encode (.vFp (.misc (.sveRoundShift false 16 0 (x 0) 1))) = 0x040C83E0 := by
  decide +kernel

theorem sve_srshr_h_3_encodes :
    encode (.vFp (.misc (.sveRoundShift false 16 0 (x 0) 3))) = 0x040C83A0 := by
  decide +kernel

theorem sve_urshr_h_2_encodes :
    encode (.vFp (.misc (.sveRoundShift true 16 0 (x 0) 2))) = 0x040D83C0 := by
  decide +kernel

theorem sve_srshr_s_3_encodes :
    encode (.vFp (.misc (.sveRoundShift false 32 0 (x 0) 3))) = 0x044C83A0 := by
  decide +kernel

theorem sve_urshr_s_3_encodes :
    encode (.vFp (.misc (.sveRoundShift true 32 0 (x 0) 3))) = 0x044D83A0 := by
  decide +kernel

theorem sve_srshr_s_3_z5_p3_encodes :
    encode (.vFp (.misc (.sveRoundShift false 32 3 (x 5) 3))) = 0x044C8FA5 := by
  decide +kernel

theorem sve_srshr_d_32_encodes :
    encode (.vFp (.misc (.sveRoundShift false 64 0 (x 0) 32))) = 0x04CC8000 := by
  decide +kernel

theorem sve_srshr_d_63_encodes :
    encode (.vFp (.misc (.sveRoundShift false 64 0 (x 0) 63))) = 0x048C8020 := by
  decide +kernel

theorem sve_urshr_d_5_encodes :
    encode (.vFp (.misc (.sveRoundShift true 64 0 (x 0) 5))) = 0x04CD8360 := by
  decide +kernel

theorem sve_srshr_b_8_encodes :
    encode (.vFp (.misc (.sveRoundShift false 8 0 (x 0) 8))) = 0x040C8100 := by
  decide +kernel

theorem sve_srshr_roundtrip_b : 
    decode? (encode (.vFp (.misc (.sveRoundShift false 8 2 (x 5) 8)))) =
      some (.vFp (.misc (.sveRoundShift false 8 2 (x 5) 8))) := by
  decide +kernel

theorem sve_urshr_roundtrip_h :
    decode? (encode (.vFp (.misc (.sveRoundShift true 16 1 (x 7) 15)))) =
      some (.vFp (.misc (.sveRoundShift true 16 1 (x 7) 15))) := by
  decide +kernel

theorem sve_srshr_roundtrip_s :
    decode? (encode (.vFp (.misc (.sveRoundShift false 32 3 (x 9) 32)))) =
      some (.vFp (.misc (.sveRoundShift false 32 3 (x 9) 32))) := by
  decide +kernel

theorem sve_urshr_roundtrip_d :
    decode? (encode (.vFp (.misc (.sveRoundShift true 64 4 (x 12) 63)))) =
      some (.vFp (.misc (.sveRoundShift true 64 4 (x 12) 63))) := by
  decide +kernel

theorem sve_round_shift_semantics :
    let inS := (((ZReg.zero.setLane 32 0 0).setLane 32 1 7)
      |>.setLane 32 2 0xFFFFFFFF).setLane 32 3 0xFFFFFFF8
    let sr := sveRoundShiftZ false 32 128 (svePtrueMask 31 32 128) inS 3
    let ur := sveRoundShiftZ true 32 128 (svePtrueMask 31 32 128) inS 3
    let pr := sveRoundShiftZ false 32 128 (svePtrueMask 2 32 128) inS 3
    let inD := (ZReg.zero.setLane 64 0 0).setLane 64 1 0xFFFFFFFFFFFFFFFF
    let sd33 := sveRoundShiftZ false 64 128 (svePtrueMask 31 64 128) inD 33
    let ud63 := sveRoundShiftZ true 64 128 (svePtrueMask 31 64 128) inD 63
    let sd1 := sveRoundShiftZ false 64 128 (svePtrueMask 31 64 128) inD 1
    sr.getLane 32 0 = 0 ∧ sr.getLane 32 1 = 1 ∧
    sr.getLane 32 2 = 0 ∧ sr.getLane 32 3 = 0xFFFFFFFF ∧
    ur.getLane 32 0 = 0 ∧ ur.getLane 32 1 = 1 ∧
    ur.getLane 32 2 = 0x20000000 ∧ ur.getLane 32 3 = 0x1FFFFFFF ∧
    pr.getLane 32 0 = 0 ∧ pr.getLane 32 1 = 1 ∧
    pr.getLane 32 2 = 0xFFFFFFFF ∧ pr.getLane 32 3 = 0xFFFFFFF8 ∧
    sd33.getLane 64 0 = 0 ∧ sd33.getLane 64 1 = 0 ∧
    ud63.getLane 64 0 = 0 ∧ ud63.getLane 64 1 = 2 ∧
    sd1.getLane 64 0 = 0 ∧ sd1.getLane 64 1 = 0 := by
  decide +kernel

def sveRoundShiftInB : ZReg :=
  let z := ZReg.zero
  let z := (((z.setLane 8 0 0).setLane 8 1 1).setLane 8 2 2).setLane 8 3 3
  let z := (((z.setLane 8 4 4).setLane 8 5 5).setLane 8 6 6).setLane 8 7 7
  let z := ((z.setLane 8 8 0x80).setLane 8 9 0xFF).setLane 8 10 0xFE
  z.setLane 8 15 0xF9

def sveRoundShiftInH : ZReg :=
  let z := ZReg.zero
  let z := (((z.setLane 16 0 0).setLane 16 1 1).setLane 16 2 7).setLane 16 3 8
  let z := (((z.setLane 16 4 15).setLane 16 5 16).setLane 16 6 0x7FFF)
  z.setLane 16 7 0x8000

theorem sve_round_shift_width_semantics :
    let inB := sveRoundShiftInB
    let sb := sveRoundShiftZ false 8 128 (svePtrueMask 31 8 128) inB 1
    let ub8 := sveRoundShiftZ true 8 128 (svePtrueMask 31 8 128) inB 8
    let inH := sveRoundShiftInH
    let uh4 := sveRoundShiftZ true 16 128 (svePtrueMask 31 16 128) inH 4
    let sh16 := sveRoundShiftZ false 16 128 (svePtrueMask 31 16 128) inH 16
    sb.getLane 8 1 = 1 ∧ sb.getLane 8 7 = 4 ∧
    sb.getLane 8 8 = 0xC0 ∧ sb.getLane 8 9 = 0 ∧
    sb.getLane 8 10 = 0xFF ∧ sb.getLane 8 15 = 0xFD ∧
    ub8.getLane 8 7 = 0 ∧ ub8.getLane 8 8 = 1 ∧ ub8.getLane 8 15 = 1 ∧
    uh4.getLane 16 0 = 0 ∧ uh4.getLane 16 1 = 0 ∧
    uh4.getLane 16 3 = 1 ∧ uh4.getLane 16 6 = 0x800 ∧
    uh4.getLane 16 7 = 0x800 ∧
    sh16.getLane 16 0 = 0 ∧ sh16.getLane 16 7 = 0 := by
  decide +kernel

/-! SVE2 SDOT/UDOT byte dot-product accumulate. -/

theorem sve_sdot_encodes :
    encode (.vFp (.misc (.sveDot true (x 0) (x 1) (x 2)))) = 0x44820020 := by
  decide +kernel

theorem sve_udot_encodes :
    encode (.vFp (.misc (.sveDot false (x 3) (x 4) (x 5)))) = 0x44850483 := by
  decide +kernel

theorem sve_sdot_z5_encodes :
    encode (.vFp (.misc (.sveDot true (x 5) (x 10) (x 20)))) = 0x44940145 := by
  decide +kernel

theorem sve_udot_z5_encodes :
    encode (.vFp (.misc (.sveDot false (x 5) (x 10) (x 20)))) = 0x44940545 := by
  decide +kernel

theorem sve_sdot_roundtrip :
    decode? (encode (.vFp (.misc (.sveDot true (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveDot true (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_udot_roundtrip :
    decode? (encode (.vFp (.misc (.sveDot false (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveDot false (x 5) (x 10) (x 20)))) := by
  decide +kernel

def sveDotAcc : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 0).setLane 32 1 1)
  let z := (z.setLane 32 2 0xFFFFFFFF).setLane 32 3 0x7FFFFFFF
  z

def sveDotA : ZReg :=
  let z := ZReg.zero
  let z := (((z.setLane 8 0 1).setLane 8 1 0xFE).setLane 8 2 3).setLane 8 3 4
  let z := (((z.setLane 8 4 0x80).setLane 8 5 0x7F).setLane 8 6 0xFF).setLane 8 7 1
  let z := (((z.setLane 8 8 5).setLane 8 9 6).setLane 8 10 7).setLane 8 11 8
  let z := (((z.setLane 8 12 9).setLane 8 13 10).setLane 8 14 11).setLane 8 15 12
  z

def sveDotB : ZReg :=
  let z := ZReg.zero
  let z := (((z.setLane 8 0 2).setLane 8 1 3).setLane 8 2 0xFC).setLane 8 3 5
  let z := (((z.setLane 8 4 0xFF).setLane 8 5 0x80).setLane 8 6 2).setLane 8 7 3
  let z := (((z.setLane 8 8 1).setLane 8 9 1).setLane 8 10 1).setLane 8 11 1
  let z := (((z.setLane 8 12 1).setLane 8 13 1).setLane 8 14 1).setLane 8 15 1
  z

theorem sve_dot_semantics :
    let sd := sveDotZ true 128 sveDotAcc sveDotA sveDotB
    let ud := sveDotZ false 128 sveDotAcc sveDotA sveDotB
    sd.getLane 32 0 = 0x4 ∧ sd.getLane 32 1 = 0xFFFFC102 ∧
    sd.getLane 32 2 = 0x19 ∧ sd.getLane 32 3 = 0x80000029 ∧
    ud.getLane 32 0 = 0x604 ∧ ud.getLane 32 1 = 0xC102 ∧
    ud.getLane 32 2 = 0x19 ∧ ud.getLane 32 3 = 0x80000029 := by
  decide +kernel

/-! SVE2 MATCH/NMATCH byte equality predicates. -/

theorem sve_match_encodes :
    encode (.vFp (.misc (.sveMatch false 0 1 (x 2) (x 3)))) = 0x45238440 := by
  decide +kernel

theorem sve_nmatch_encodes :
    encode (.vFp (.misc (.sveMatch true 4 5 (x 6) (x 7)))) = 0x452794D4 := by
  decide +kernel

theorem sve_match_z10_encodes :
    encode (.vFp (.misc (.sveMatch false 1 2 (x 10) (x 20)))) = 0x45348941 := by
  decide +kernel

theorem sve_nmatch_z10_encodes :
    encode (.vFp (.misc (.sveMatch true 1 2 (x 10) (x 20)))) = 0x45348951 := by
  decide +kernel

theorem sve_match_roundtrip :
    decode? (encode (.vFp (.misc (.sveMatch false 1 2 (x 10) (x 20))))) =
      some (.vFp (.misc (.sveMatch false 1 2 (x 10) (x 20)))) := by
  decide +kernel

theorem sve_nmatch_roundtrip :
    decode? (encode (.vFp (.misc (.sveMatch true 4 5 (x 6) (x 7))))) =
      some (.vFp (.misc (.sveMatch true 4 5 (x 6) (x 7)))) := by
  decide +kernel

def sveMatchIn0 : ZReg :=
  let z := ZReg.zero
  let z := (((z.setLane 8 0 1).setLane 8 1 2).setLane 8 2 3).setLane 8 3 4
  let z := (((z.setLane 8 4 5).setLane 8 5 0x55).setLane 8 6 7).setLane 8 7 8
  let z := (((z.setLane 8 8 9).setLane 8 9 10).setLane 8 10 11).setLane 8 11 12
  let z := (((z.setLane 8 12 13).setLane 8 13 14).setLane 8 14 15).setLane 8 15 16
  z

def sveMatchIn1 : ZReg :=
  let z := ZReg.zero
  let z := (((z.setLane 8 0 1).setLane 8 1 2).setLane 8 2 0).setLane 8 3 4
  let z := (((z.setLane 8 4 5).setLane 8 5 0xAA).setLane 8 6 7).setLane 8 7 8
  let z := (((z.setLane 8 8 9).setLane 8 9 10).setLane 8 10 11).setLane 8 11 12
  let z := (((z.setLane 8 12 13).setLane 8 13 14).setLane 8 14 15).setLane 8 15 16
  z

theorem sve_match_semantics :
    let pf := svePtrueMask 31 8 128
    let pp := svePtrueMask 4 8 128
    let m := sveMatchP false 128 pf sveMatchIn0 sveMatchIn1
    let n := sveMatchP true 128 pf sveMatchIn0 sveMatchIn1
    let mp := sveMatchP false 128 pp sveMatchIn0 sveMatchIn1
    let np := sveMatchP true 128 pp sveMatchIn0 sveMatchIn1
    m.getBit 0 = true ∧ m.getBit 2 = false ∧ m.getBit 5 = false ∧
    m.getBit 15 = true ∧
    n.getBit 0 = false ∧ n.getBit 2 = true ∧ n.getBit 5 = true ∧
    n.getBit 15 = false ∧
    mp.getBit 0 = true ∧ mp.getBit 2 = false ∧ mp.getBit 3 = true ∧
    mp.getBit 4 = false ∧
    np.getBit 2 = true ∧ np.getBit 3 = false ∧ np.getBit 4 = false := by
  decide +kernel

/-! SVE2 narrowing shifts SHRNB/SHRNT/RSHRNB/RSHRNT. -/

theorem sve_shrnt_b_encodes :
    encode (.vFp (.misc (.sveNarrowShift false true 8 (x 0) (x 1) 3))) =
      0x452D1420 := by
  decide +kernel

theorem sve_shrnb_b_encodes :
    encode (.vFp (.misc (.sveNarrowShift false false 8 (x 2) (x 3) 3))) =
      0x452D1062 := by
  decide +kernel

theorem sve_rshrnt_b_encodes :
    encode (.vFp (.misc (.sveNarrowShift true true 8 (x 4) (x 5) 3))) =
      0x452D1CA4 := by
  decide +kernel

theorem sve_rshrnb_b_encodes :
    encode (.vFp (.misc (.sveNarrowShift true false 8 (x 6) (x 7) 3))) =
      0x452D18E6 := by
  decide +kernel

theorem sve_shrnt_s_encodes :
    encode (.vFp (.misc (.sveNarrowShift false true 32 (x 8) (x 9) 7))) =
      0x45791528 := by
  decide +kernel

theorem sve_shrnb_s_encodes :
    encode (.vFp (.misc (.sveNarrowShift false false 32 (x 10) (x 11) 7))) =
      0x4579116A := by
  decide +kernel

theorem sve_rshrnt_s_encodes :
    encode (.vFp (.misc (.sveNarrowShift true true 32 (x 12) (x 13) 7))) =
      0x45791DAC := by
  decide +kernel

theorem sve_rshrnb_s_encodes :
    encode (.vFp (.misc (.sveNarrowShift true false 32 (x 14) (x 15) 7))) =
      0x457919EE := by
  decide +kernel

theorem sve_shrnt_b_m1_encodes :
    encode (.vFp (.misc (.sveNarrowShift false true 8 (x 0) (x 1) 1))) =
      0x452F1420 := by
  decide +kernel

theorem sve_shrnt_s_m32_encodes :
    encode (.vFp (.misc (.sveNarrowShift false true 32 (x 0) (x 1) 32))) =
      0x45601420 := by
  decide +kernel

theorem sve_shrnt_b_roundtrip :
    decode? (encode (.vFp (.misc (.sveNarrowShift false true 8 (x 0) (x 1) 3)))) =
      some (.vFp (.misc (.sveNarrowShift false true 8 (x 0) (x 1) 3))) := by
  decide +kernel

theorem sve_rshrnb_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveNarrowShift true false 32 (x 14) (x 15) 7)))) =
      some (.vFp (.misc (.sveNarrowShift true false 32 (x 14) (x 15) 7))) := by
  decide +kernel

theorem sve_shrnt_b_m1_roundtrip :
    decode? (encode (.vFp (.misc (.sveNarrowShift false true 8 (x 0) (x 1) 1)))) =
      some (.vFp (.misc (.sveNarrowShift false true 8 (x 0) (x 1) 1))) := by
  decide +kernel

theorem sve_shrnt_s_m32_roundtrip :
    decode? (encode (.vFp (.misc (.sveNarrowShift false true 32 (x 0) (x 1) 32)))) =
      some (.vFp (.misc (.sveNarrowShift false true 32 (x 0) (x 1) 32))) := by
  decide +kernel

def sveNarrowSrcH : ZReg :=
  let z := ZReg.zero
  let z := (((z.setLane 16 0 0).setLane 16 1 7).setLane 16 2 8).setLane 16 3 15
  let z := (((z.setLane 16 4 0x8000).setLane 16 5 0xFFFF).setLane 16 6 0x1234)
  z.setLane 16 7 0xABCD

def sveNarrowSrcD : ZReg :=
  let z := ZReg.zero
  (z.setLane 64 0 0).setLane 64 1 0x80000000000000FF

theorem sve_narrow_shift_semantics_b :
    let ee := sveReplicateZ 8 128 0xEE
    let sb := sveNarrowShiftZ false false 8 128 ee sveNarrowSrcH 3
    let st := sveNarrowShiftZ false true 8 128 ee sveNarrowSrcH 3
    let rb := sveNarrowShiftZ true false 8 128 ee sveNarrowSrcH 3
    let rt := sveNarrowShiftZ true true 8 128 ee sveNarrowSrcH 3
    sb.getLane 8 0 = 0 ∧ sb.getLane 8 4 = 1 ∧ sb.getLane 8 10 = 0xFF ∧
    sb.getLane 8 12 = 0x46 ∧ sb.getLane 8 14 = 0x79 ∧ sb.getLane 8 1 = 0 ∧
    st.getLane 8 0 = 0xEE ∧ st.getLane 8 1 = 0 ∧ st.getLane 8 7 = 1 ∧
    st.getLane 8 11 = 0xFF ∧ st.getLane 8 13 = 0x46 ∧ st.getLane 8 15 = 0x79 ∧
    rb.getLane 8 0 = 0 ∧ rb.getLane 8 2 = 1 ∧ rb.getLane 8 4 = 1 ∧
    rb.getLane 8 6 = 2 ∧ rb.getLane 8 12 = 0x47 ∧ rb.getLane 8 14 = 0x7A ∧
    rt.getLane 8 0 = 0xEE ∧ rt.getLane 8 3 = 1 ∧ rt.getLane 8 5 = 1 ∧
    rt.getLane 8 7 = 2 ∧ rt.getLane 8 13 = 0x47 ∧ rt.getLane 8 15 = 0x7A := by
  decide +kernel

theorem sve_narrow_shift_semantics_s :
    let f := sveReplicateZ 8 128 0x11
    let sb := sveNarrowShiftZ false false 32 128 f sveNarrowSrcD 7
    let st := sveNarrowShiftZ false true 32 128 f sveNarrowSrcD 7
    let rb := sveNarrowShiftZ true false 32 128 f sveNarrowSrcD 7
    let rt := sveNarrowShiftZ true true 32 128 f sveNarrowSrcD 7
    sb.getLane 32 0 = 0 ∧ sb.getLane 32 1 = 0 ∧
    sb.getLane 32 2 = 1 ∧ sb.getLane 32 3 = 0 ∧
    st.getLane 32 0 = 0x11111111 ∧ st.getLane 32 1 = 0 ∧
    st.getLane 32 2 = 0x11111111 ∧ st.getLane 32 3 = 1 ∧
    rb.getLane 32 2 = 2 ∧ rb.getLane 32 3 = 0 ∧
    rt.getLane 32 0 = 0x11111111 ∧ rt.getLane 32 1 = 0 ∧
    rt.getLane 32 2 = 0x11111111 ∧ rt.getLane 32 3 = 2 := by
  decide +kernel

/-! SVE2 saturating extract narrow SQXTNB/SQXTNT/UQXTNB/UQXTNT/SQXTUNB/SQXTUNT. -/

theorem sve_sqxtnb_b_encodes :
    encode (.vFp (.misc (.sveSqxtn .sqxtn false 8 (x 0) (x 1)))) = 0x45284020 := by
  decide +kernel

theorem sve_sqxtnt_b_encodes :
    encode (.vFp (.misc (.sveSqxtn .sqxtn true 8 (x 0) (x 1)))) = 0x45284420 := by
  decide +kernel

theorem sve_uqxtnb_b_encodes :
    encode (.vFp (.misc (.sveSqxtn .uqxtn false 8 (x 0) (x 1)))) = 0x45284820 := by
  decide +kernel

theorem sve_uqxtnt_b_encodes :
    encode (.vFp (.misc (.sveSqxtn .uqxtn true 8 (x 0) (x 1)))) = 0x45284C20 := by
  decide +kernel

theorem sve_sqxtunb_b_encodes :
    encode (.vFp (.misc (.sveSqxtn .sqxtun false 8 (x 0) (x 1)))) = 0x45285020 := by
  decide +kernel

theorem sve_sqxtunt_b_encodes :
    encode (.vFp (.misc (.sveSqxtn .sqxtun true 8 (x 0) (x 1)))) = 0x45285420 := by
  decide +kernel

theorem sve_sqxtnb_h_encodes :
    encode (.vFp (.misc (.sveSqxtn .sqxtn false 16 (x 0) (x 1)))) = 0x45304020 := by
  decide +kernel

theorem sve_sqxtnb_s_encodes :
    encode (.vFp (.misc (.sveSqxtn .sqxtn false 32 (x 2) (x 3)))) = 0x45604062 := by
  decide +kernel

theorem sve_sqxtnt_s_encodes :
    encode (.vFp (.misc (.sveSqxtn .sqxtn true 32 (x 2) (x 3)))) = 0x45604462 := by
  decide +kernel

theorem sve_uqxtnb_s_encodes :
    encode (.vFp (.misc (.sveSqxtn .uqxtn false 32 (x 2) (x 3)))) = 0x45604862 := by
  decide +kernel

theorem sve_uqxtnt_s_encodes :
    encode (.vFp (.misc (.sveSqxtn .uqxtn true 32 (x 2) (x 3)))) = 0x45604C62 := by
  decide +kernel

theorem sve_sqxtunb_s_encodes :
    encode (.vFp (.misc (.sveSqxtn .sqxtun false 32 (x 2) (x 3)))) = 0x45605062 := by
  decide +kernel

theorem sve_sqxtunt_s_encodes :
    encode (.vFp (.misc (.sveSqxtn .sqxtun true 32 (x 2) (x 3)))) = 0x45605462 := by
  decide +kernel

theorem sve_sqxtn_roundtrip :
    decode? (encode (.vFp (.misc (.sveSqxtn .sqxtun true 8 (x 0) (x 1))))) =
      some (.vFp (.misc (.sveSqxtn .sqxtun true 8 (x 0) (x 1)))) := by
  decide +kernel

theorem sve_uqxtn_roundtrip :
    decode? (encode (.vFp (.misc (.sveSqxtn .uqxtn false 32 (x 2) (x 3))))) =
      some (.vFp (.misc (.sveSqxtn .uqxtn false 32 (x 2) (x 3)))) := by
  decide +kernel

def sveSqxtnSrcH : ZReg := sveNarrowSrcH

def sveSqxtnSrcS : ZReg :=
  let z := ZReg.zero
  let z := (((z.setLane 32 0 0).setLane 32 1 0x7FFFFFFF).setLane 32 2 0x80000000)
  z.setLane 32 3 0xFFFFFFFF

def sveSqxtnSrcD : ZReg :=
  let z := ZReg.zero
  (z.setLane 64 0 0x7FFFFFFFFFFFFFFF).setLane 64 1 0x8000000000000000

theorem sve_sqxtn_semantics_b :
    let ee := sveReplicateZ 8 128 0xEE
    let sqnb := sveSqxtnZ .sqxtn false 8 128 ee sveSqxtnSrcH
    let sqnt := sveSqxtnZ .sqxtn true 8 128 ee sveSqxtnSrcH
    let uqnb := sveSqxtnZ .uqxtn false 8 128 ee sveSqxtnSrcH
    let squnb := sveSqxtnZ .sqxtun false 8 128 ee sveSqxtnSrcH
    sqnb.getLane 8 0 = 0 ∧ sqnb.getLane 8 2 = 7 ∧
    sqnb.getLane 8 4 = 8 ∧ sqnb.getLane 8 6 = 15 ∧
    sqnb.getLane 8 8 = 0x80 ∧ sqnb.getLane 8 10 = 0xFF ∧
    sqnb.getLane 8 12 = 0x7F ∧ sqnb.getLane 8 14 = 0x80 ∧
    sqnb.getLane 8 1 = 0 ∧
    sqnt.getLane 8 0 = 0xEE ∧ sqnt.getLane 8 1 = 0 ∧
    sqnt.getLane 8 3 = 7 ∧ sqnt.getLane 8 9 = 0x80 ∧
    sqnt.getLane 8 11 = 0xFF ∧ sqnt.getLane 8 15 = 0x80 ∧
    uqnb.getLane 8 2 = 7 ∧ uqnb.getLane 8 6 = 15 ∧
    uqnb.getLane 8 8 = 0xFF ∧ uqnb.getLane 8 14 = 0xFF ∧
    squnb.getLane 8 2 = 7 ∧ squnb.getLane 8 8 = 0 ∧
    squnb.getLane 8 12 = 0xFF ∧ squnb.getLane 8 14 = 0 := by
  decide +kernel

theorem sve_sqxtn_semantics_hs :
    let ee := sveReplicateZ 8 128 0xEE
    let f11 := sveReplicateZ 8 128 0x11
    let hnb := sveSqxtnZ .sqxtn false 16 128 ee sveSqxtnSrcS
    let hnt := sveSqxtnZ .sqxtn true 16 128 ee sveSqxtnSrcS
    let snb := sveSqxtnZ .sqxtn false 32 128 f11 sveSqxtnSrcD
    let snt := sveSqxtnZ .sqxtn true 32 128 f11 sveSqxtnSrcD
    hnb.getLane 16 0 = 0 ∧ hnb.getLane 16 1 = 0 ∧
    hnb.getLane 16 2 = 0x7FFF ∧ hnb.getLane 16 3 = 0 ∧
    hnb.getLane 16 4 = 0x8000 ∧ hnb.getLane 16 6 = 0xFFFF ∧
    hnt.getLane 16 0 = 0xEEEE ∧ hnt.getLane 16 1 = 0 ∧
    hnt.getLane 16 2 = 0xEEEE ∧ hnt.getLane 16 3 = 0x7FFF ∧
    hnt.getLane 16 4 = 0xEEEE ∧ hnt.getLane 16 5 = 0x8000 ∧
    snb.getLane 32 0 = 0x7FFFFFFF ∧ snb.getLane 32 1 = 0 ∧
    snb.getLane 32 2 = 0x80000000 ∧ snb.getLane 32 3 = 0 ∧
    snt.getLane 32 0 = 0x11111111 ∧ snt.getLane 32 1 = 0x7FFFFFFF ∧
    snt.getLane 32 2 = 0x11111111 ∧ snt.getLane 32 3 = 0x80000000 := by
  decide +kernel

/-! SVE2 add high narrow ADDHNB/ADDHNT/RADDHNB/RADDHNT. -/

theorem sve_addhnb_b_encodes :
    encode (.vFp (.misc (.sveAddhn false false 8 (x 0) (x 1) (x 2)))) = 0x45626020 := by
  decide +kernel

theorem sve_addhnt_b_encodes :
    encode (.vFp (.misc (.sveAddhn false true 8 (x 0) (x 1) (x 2)))) = 0x45626420 := by
  decide +kernel

theorem sve_raddhnb_b_encodes :
    encode (.vFp (.misc (.sveAddhn true false 8 (x 0) (x 1) (x 2)))) = 0x45626820 := by
  decide +kernel

theorem sve_raddhnt_b_encodes :
    encode (.vFp (.misc (.sveAddhn true true 8 (x 0) (x 1) (x 2)))) = 0x45626C20 := by
  decide +kernel

theorem sve_addhnb_h_encodes :
    encode (.vFp (.misc (.sveAddhn false false 16 (x 0) (x 1) (x 2)))) = 0x45A26020 := by
  decide +kernel

theorem sve_addhnb_s_encodes :
    encode (.vFp (.misc (.sveAddhn false false 32 (x 2) (x 3) (x 4)))) = 0x45E46062 := by
  decide +kernel

theorem sve_addhnt_s_encodes :
    encode (.vFp (.misc (.sveAddhn false true 32 (x 2) (x 3) (x 4)))) = 0x45E46462 := by
  decide +kernel

theorem sve_raddhnb_s_encodes :
    encode (.vFp (.misc (.sveAddhn true false 32 (x 2) (x 3) (x 4)))) = 0x45E46862 := by
  decide +kernel

theorem sve_raddhnt_s_encodes :
    encode (.vFp (.misc (.sveAddhn true true 32 (x 2) (x 3) (x 4)))) = 0x45E46C62 := by
  decide +kernel

theorem sve_addhn_roundtrip :
    decode? (encode (.vFp (.misc (.sveAddhn true true 8 (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.sveAddhn true true 8 (x 0) (x 1) (x 2)))) := by
  decide +kernel

theorem sve_addhn_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveAddhn true false 32 (x 2) (x 3) (x 4))))) =
      some (.vFp (.misc (.sveAddhn true false 32 (x 2) (x 3) (x 4)))) := by
  decide +kernel

def sveAddhnAH : ZReg :=
  let z := ZReg.zero
  let z := (((z.setLane 16 0 0).setLane 16 1 1).setLane 16 2 0x7FFF)
  let z := (((z.setLane 16 3 0x8000).setLane 16 4 0xFFFF).setLane 16 5 0x0100)
  let z := (z.setLane 16 6 0x0080).setLane 16 7 0x0180
  z

def sveAddhnBH : ZReg :=
  let z := ZReg.zero
  let z := (((z.setLane 16 0 0).setLane 16 1 0xFFFF).setLane 16 2 0x7FFF)
  let z := (((z.setLane 16 3 0x8000).setLane 16 4 1).setLane 16 5 0xFF00)
  let z := (z.setLane 16 6 0xFF80).setLane 16 7 0x007F
  z

def sveAddhnAS : ZReg :=
  let z := ZReg.zero
  let z := (((z.setLane 32 0 0).setLane 32 1 0x0000FFFF).setLane 32 2 0x7FFFFFFF)
  z.setLane 32 3 0x80008000

def sveAddhnBS : ZReg :=
  let z := ZReg.zero
  let z := (((z.setLane 32 0 0).setLane 32 1 1).setLane 32 2 0x7FFFFFFF)
  z.setLane 32 3 0x00008000

def sveAddhnAD : ZReg :=
  let z := ZReg.zero
  (z.setLane 64 0 0).setLane 64 1 0x00000000FFFFFFFF

def sveAddhnBD : ZReg :=
  let z := ZReg.zero
  (z.setLane 64 0 0).setLane 64 1 0x0000000100000000

theorem sve_addhn_semantics_b :
    let ee := sveReplicateZ 8 128 0xEE
    let ab := sveAddhnZ false false 8 128 ee sveAddhnAH sveAddhnBH
    let aTop := sveAddhnZ false true 8 128 ee sveAddhnAH sveAddhnBH
    let rb := sveAddhnZ true false 8 128 ee sveAddhnAH sveAddhnBH
    let rt := sveAddhnZ true true 8 128 ee sveAddhnAH sveAddhnBH
    ab.getLane 8 0 = 0 ∧ ab.getLane 8 4 = 0xFF ∧
    ab.getLane 8 14 = 1 ∧ ab.getLane 8 1 = 0 ∧
    aTop.getLane 8 0 = 0xEE ∧ aTop.getLane 8 5 = 0xFF ∧
    aTop.getLane 8 15 = 1 ∧
    rb.getLane 8 0 = 0 ∧ rb.getLane 8 4 = 0 ∧
    rb.getLane 8 14 = 2 ∧
    rt.getLane 8 0 = 0xEE ∧ rt.getLane 8 15 = 2 := by
  decide +kernel

theorem sve_addhn_semantics_hs :
    let ee := sveReplicateZ 8 128 0xEE
    let f11 := sveReplicateZ 8 128 0x11
    let hab := sveAddhnZ false false 16 128 ee sveAddhnAS sveAddhnBS
    let hat := sveAddhnZ false true 16 128 ee sveAddhnAS sveAddhnBS
    let hrb := sveAddhnZ true false 16 128 ee sveAddhnAS sveAddhnBS
    let sab := sveAddhnZ false false 32 128 f11 sveAddhnAD sveAddhnBD
    let sat := sveAddhnZ false true 32 128 f11 sveAddhnAD sveAddhnBD
    let srb := sveAddhnZ true false 32 128 f11 sveAddhnAD sveAddhnBD
    let srt := sveAddhnZ true true 32 128 f11 sveAddhnAD sveAddhnBD
    hab.getLane 16 0 = 0 ∧ hab.getLane 16 2 = 1 ∧
    hab.getLane 16 4 = 0xFFFF ∧ hab.getLane 16 6 = 0x8001 ∧
    hat.getLane 16 0 = 0xEEEE ∧ hat.getLane 16 3 = 1 ∧
    hat.getLane 16 5 = 0xFFFF ∧ hat.getLane 16 7 = 0x8001 ∧
    hrb.getLane 16 2 = 1 ∧ hrb.getLane 16 4 = 0 ∧ hrb.getLane 16 6 = 0x8001 ∧
    sab.getLane 32 0 = 0 ∧ sab.getLane 32 2 = 1 ∧ sab.getLane 32 1 = 0 ∧
    sat.getLane 32 0 = 0x11111111 ∧ sat.getLane 32 2 = 0x11111111 ∧
    sat.getLane 32 3 = 1 ∧
    srb.getLane 32 0 = 0 ∧ srb.getLane 32 2 = 2 ∧
    srt.getLane 32 2 = 0x11111111 ∧ srt.getLane 32 3 = 2 := by
  decide +kernel

/-! SVE2 subtract high narrow SUBHNB/SUBHNT/RSUBHNB/RSUBHNT. -/

theorem sve_subhnb_b_encodes :
    encode (.vFp (.misc (.sveSubhn false false 8 (x 0) (x 1) (x 2)))) = 0x45627020 := by
  decide +kernel

theorem sve_subhnt_b_encodes :
    encode (.vFp (.misc (.sveSubhn false true 8 (x 0) (x 1) (x 2)))) = 0x45627420 := by
  decide +kernel

theorem sve_rsubhnb_b_encodes :
    encode (.vFp (.misc (.sveSubhn true false 8 (x 0) (x 1) (x 2)))) = 0x45627820 := by
  decide +kernel

theorem sve_rsubhnt_b_encodes :
    encode (.vFp (.misc (.sveSubhn true true 8 (x 0) (x 1) (x 2)))) = 0x45627C20 := by
  decide +kernel

theorem sve_subhnb_h_encodes :
    encode (.vFp (.misc (.sveSubhn false false 16 (x 0) (x 1) (x 2)))) = 0x45A27020 := by
  decide +kernel

theorem sve_subhnt_h_encodes :
    encode (.vFp (.misc (.sveSubhn false true 16 (x 0) (x 1) (x 2)))) = 0x45A27420 := by
  decide +kernel

theorem sve_rsubhnb_h_encodes :
    encode (.vFp (.misc (.sveSubhn true false 16 (x 0) (x 1) (x 2)))) = 0x45A27820 := by
  decide +kernel

theorem sve_rsubhnt_h_encodes :
    encode (.vFp (.misc (.sveSubhn true true 16 (x 0) (x 1) (x 2)))) = 0x45A27C20 := by
  decide +kernel

theorem sve_subhnb_s_encodes :
    encode (.vFp (.misc (.sveSubhn false false 32 (x 2) (x 3) (x 4)))) = 0x45E47062 := by
  decide +kernel

theorem sve_subhnt_s_encodes :
    encode (.vFp (.misc (.sveSubhn false true 32 (x 2) (x 3) (x 4)))) = 0x45E47462 := by
  decide +kernel

theorem sve_rsubhnb_s_encodes :
    encode (.vFp (.misc (.sveSubhn true false 32 (x 2) (x 3) (x 4)))) = 0x45E47862 := by
  decide +kernel

theorem sve_rsubhnt_s_encodes :
    encode (.vFp (.misc (.sveSubhn true true 32 (x 2) (x 3) (x 4)))) = 0x45E47C62 := by
  decide +kernel

theorem sve_subhn_roundtrip :
    decode? (encode (.vFp (.misc (.sveSubhn false true 8 (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.sveSubhn false true 8 (x 0) (x 1) (x 2)))) := by
  decide +kernel

theorem sve_rsubhn_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveSubhn true false 32 (x 2) (x 3) (x 4))))) =
      some (.vFp (.misc (.sveSubhn true false 32 (x 2) (x 3) (x 4)))) := by
  decide +kernel

theorem sve_subhn_semantics_b :
    let ee := sveReplicateZ 8 128 0xEE
    let sab := sveSubhnZ false false 8 128 ee sveAddhnAH sveAddhnBH
    let saTop := sveSubhnZ false true 8 128 ee sveAddhnAH sveAddhnBH
    let srb := sveSubhnZ true false 8 128 ee sveAddhnAH sveAddhnBH
    let srt := sveSubhnZ true true 8 128 ee sveAddhnAH sveAddhnBH
    sab.getLane 8 0 = 0 ∧ sab.getLane 8 4 = 0 ∧
    sab.getLane 8 8 = 0xFF ∧ sab.getLane 8 10 = 2 ∧
    sab.getLane 8 12 = 1 ∧ sab.getLane 8 14 = 1 ∧
    saTop.getLane 8 0 = 0xEE ∧ saTop.getLane 8 9 = 0xFF ∧
    saTop.getLane 8 11 = 2 ∧ saTop.getLane 8 13 = 1 ∧
    saTop.getLane 8 15 = 1 ∧
    srb.getLane 8 10 = 2 ∧ srb.getLane 8 12 = 1 ∧
    srb.getLane 8 14 = 1 ∧
    srt.getLane 8 11 = 2 ∧ srt.getLane 8 13 = 1 ∧
    srt.getLane 8 15 = 1 := by
  decide +kernel

theorem sve_subhn_semantics_hs :
    let ee := sveReplicateZ 8 128 0xEE
    let f11 := sveReplicateZ 8 128 0x11
    let hab := sveSubhnZ false false 16 128 ee sveAddhnAS sveAddhnBS
    let hat := sveSubhnZ false true 16 128 ee sveAddhnAS sveAddhnBS
    let hrb := sveSubhnZ true false 16 128 ee sveAddhnAS sveAddhnBS
    let srb := sveSubhnZ false false 32 128 f11 sveAddhnAD sveAddhnBD
    let srt := sveSubhnZ false true 32 128 f11 sveAddhnAD sveAddhnBD
    let rr := sveSubhnZ true false 32 128 f11 sveAddhnAD sveAddhnBD
    hab.getLane 16 0 = 0 ∧ hab.getLane 16 2 = 0 ∧
    hab.getLane 16 4 = 0 ∧ hab.getLane 16 6 = 0x8000 ∧
    hat.getLane 16 0 = 0xEEEE ∧ hat.getLane 16 7 = 0x8000 ∧
    hrb.getLane 16 2 = 1 ∧ hrb.getLane 16 6 = 0x8000 ∧
    srb.getLane 32 0 = 0 ∧ srb.getLane 32 2 = 0xFFFFFFFF ∧
    srt.getLane 32 0 = 0x11111111 ∧ srt.getLane 32 3 = 0xFFFFFFFF ∧
    rr.getLane 32 0 = 0 ∧ rr.getLane 32 2 = 0 := by
  decide +kernel

/-! SVE2 saturating accumulate SUQADD/USQADD. -/

theorem sve_suqadd_s_encodes :
    encode (.vFp (.misc (.sveSatAcc false 32 0 (x 0) (x 1)))) = 0x449C8020 := by
  decide +kernel

theorem sve_usqadd_b_encodes :
    encode (.vFp (.misc (.sveSatAcc true 8 1 (x 2) (x 3)))) = 0x441D8462 := by
  decide +kernel

theorem sve_suqadd_h_encodes :
    encode (.vFp (.misc (.sveSatAcc false 16 2 (x 4) (x 5)))) = 0x445C88A4 := by
  decide +kernel

theorem sve_usqadd_d_encodes :
    encode (.vFp (.misc (.sveSatAcc true 64 3 (x 6) (x 7)))) = 0x44DD8CE6 := by
  decide +kernel

theorem sve_suqadd_z5_encodes :
    encode (.vFp (.misc (.sveSatAcc false 32 3 (x 5) (x 10)))) = 0x449C8D45 := by
  decide +kernel

theorem sve_usqadd_z5_encodes :
    encode (.vFp (.misc (.sveSatAcc true 32 3 (x 5) (x 10)))) = 0x449D8D45 := by
  decide +kernel

theorem sve_suqadd_roundtrip :
    decode? (encode (.vFp (.misc (.sveSatAcc false 32 3 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveSatAcc false 32 3 (x 5) (x 10)))) := by
  decide +kernel

theorem sve_usqadd_roundtrip :
    decode? (encode (.vFp (.misc (.sveSatAcc true 8 1 (x 2) (x 3))))) =
      some (.vFp (.misc (.sveSatAcc true 8 1 (x 2) (x 3)))) := by
  decide +kernel

def sveSatAccInAS : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 0x7FFFFFFF).setLane 32 1 0x7FFFFFFF)
  let z := z.setLane 32 2 0x80000000
  z.setLane 32 3 0x80000000

def sveSatAccInBS : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 1).setLane 32 1 0xFFFFFFFF)
  let z := z.setLane 32 2 0xFFFFFFFF
  z.setLane 32 3 1

theorem sve_satacc_semantics :
    let full := svePtrueMask 31 32 128
    let part := svePtrueMask 2 32 128
    let su := sveSatAccZ false 32 128 full sveSatAccInAS sveSatAccInBS
    let us := sveSatAccZ true 32 128 full sveSatAccInAS sveSatAccInBS
    let sup := sveSatAccZ false 32 128 part sveSatAccInAS sveSatAccInBS
    let usp := sveSatAccZ true 32 128 part sveSatAccInAS sveSatAccInBS
    su.getLane 32 0 = 0x7FFFFFFF ∧ su.getLane 32 1 = 0x7FFFFFFF ∧
    su.getLane 32 2 = 0x7FFFFFFF ∧ su.getLane 32 3 = 0x80000001 ∧
    us.getLane 32 0 = 0x80000000 ∧ us.getLane 32 1 = 0x7FFFFFFE ∧
    us.getLane 32 2 = 0x7FFFFFFF ∧ us.getLane 32 3 = 0x80000001 ∧
    sup.getLane 32 0 = 0x7FFFFFFF ∧ sup.getLane 32 1 = 0x7FFFFFFF ∧
    sup.getLane 32 2 = 0x80000000 ∧ sup.getLane 32 3 = 0x80000000 ∧
    usp.getLane 32 0 = 0x80000000 ∧ usp.getLane 32 1 = 0x7FFFFFFE ∧
    usp.getLane 32 2 = 0x80000000 ∧ usp.getLane 32 3 = 0x80000000 := by
  decide +kernel

/-! SVE2 saturating absolute/negate SQABS/SQNEG. -/

theorem sve_sqabs_s_encodes :
    encode (.vFp (.misc (.sveSqUnary false 32 0 (x 0) (x 1)))) = 0x4488A020 := by
  decide +kernel

theorem sve_sqneg_s_encodes :
    encode (.vFp (.misc (.sveSqUnary true 32 0 (x 0) (x 1)))) = 0x4489A020 := by
  decide +kernel

theorem sve_sqabs_b_encodes :
    encode (.vFp (.misc (.sveSqUnary false 8 1 (x 2) (x 3)))) = 0x4408A462 := by
  decide +kernel

theorem sve_sqneg_h_encodes :
    encode (.vFp (.misc (.sveSqUnary true 16 1 (x 2) (x 3)))) = 0x4449A462 := by
  decide +kernel

theorem sve_sqabs_d_encodes :
    encode (.vFp (.misc (.sveSqUnary false 64 1 (x 2) (x 3)))) = 0x44C8A462 := by
  decide +kernel

theorem sve_sqabs_z5_encodes :
    encode (.vFp (.misc (.sveSqUnary false 32 3 (x 5) (x 10)))) = 0x4488AD45 := by
  decide +kernel

theorem sve_sqabs_roundtrip :
    decode? (encode (.vFp (.misc (.sveSqUnary false 32 3 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveSqUnary false 32 3 (x 5) (x 10)))) := by
  decide +kernel

theorem sve_sqneg_roundtrip :
    decode? (encode (.vFp (.misc (.sveSqUnary true 16 1 (x 2) (x 3))))) =
      some (.vFp (.misc (.sveSqUnary true 16 1 (x 2) (x 3)))) := by
  decide +kernel

def sveSqUnaryInB : ZReg :=
  let z := ZReg.zero
  let z := (((z.setLane 8 0 0x80).setLane 8 1 0x7F).setLane 8 2 0xFF).setLane 8 3 1
  let z := (((z.setLane 8 4 0).setLane 8 5 0xFE).setLane 8 6 2).setLane 8 7 0x81
  let z := (((z.setLane 8 8 0x10).setLane 8 9 0xF0).setLane 8 10 0x55).setLane 8 11 0xAA
  let z := (((z.setLane 8 12 0x7E).setLane 8 13 0x82).setLane 8 14 0).setLane 8 15 0xFF
  z

def sveSqUnaryFillB : ZReg := sveReplicateZ 8 128 0xA5

def sveSqUnaryInS : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 0x80000000).setLane 32 1 0x7FFFFFFF)
  let z := z.setLane 32 2 0xFFFFFFFF
  z.setLane 32 3 1

def sveSqUnaryFillS : ZReg := sveReplicateZ 32 128 0xA5A5A5A5

theorem sve_sq_unary_semantics :
    let pfb := svePtrueMask 31 8 128
    let ppb := svePtrueMask 4 8 128
    let pfs := svePtrueMask 31 32 128
    let pps := svePtrueMask 2 32 128
    let ab := sveSqUnaryZ false 8 128 pfb sveSqUnaryFillB sveSqUnaryInB
    let nb := sveSqUnaryZ true 8 128 pfb sveSqUnaryFillB sveSqUnaryInB
    let abp := sveSqUnaryZ false 8 128 ppb sveSqUnaryFillB sveSqUnaryInB
    let asS := sveSqUnaryZ false 32 128 pfs sveSqUnaryFillS sveSqUnaryInS
    let nsS := sveSqUnaryZ true 32 128 pfs sveSqUnaryFillS sveSqUnaryInS
    let nsp := sveSqUnaryZ true 32 128 pps sveSqUnaryFillS sveSqUnaryInS
    ab.getLane 8 0 = 0x7F ∧ ab.getLane 8 1 = 0x7F ∧
    ab.getLane 8 2 = 1 ∧ ab.getLane 8 3 = 1 ∧
    ab.getLane 8 5 = 2 ∧ ab.getLane 8 7 = 0x7F ∧
    ab.getLane 8 11 = 0x56 ∧
    nb.getLane 8 0 = 0x7F ∧ nb.getLane 8 1 = 0x81 ∧
    nb.getLane 8 2 = 1 ∧ nb.getLane 8 3 = 0xFF ∧
    nb.getLane 8 5 = 2 ∧ nb.getLane 8 6 = 0xFE ∧
    nb.getLane 8 7 = 0x7F ∧
    abp.getLane 8 0 = 0x7F ∧ abp.getLane 8 3 = 1 ∧
    abp.getLane 8 4 = 0xA5 ∧ abp.getLane 8 15 = 0xA5 ∧
    asS.getLane 32 0 = 0x7FFFFFFF ∧ asS.getLane 32 1 = 0x7FFFFFFF ∧
    asS.getLane 32 2 = 1 ∧ asS.getLane 32 3 = 1 ∧
    nsS.getLane 32 0 = 0x7FFFFFFF ∧ nsS.getLane 32 1 = 0x80000001 ∧
    nsS.getLane 32 2 = 1 ∧ nsS.getLane 32 3 = 0xFFFFFFFF ∧
    nsp.getLane 32 0 = 0x7FFFFFFF ∧ nsp.getLane 32 1 = 0x80000001 ∧
    nsp.getLane 32 2 = 0xA5A5A5A5 ∧ nsp.getLane 32 3 = 0xA5A5A5A5 := by
  decide +kernel

/-! SVE2 halving add SHADD/UHADD/SRHADD/URHADD. -/

theorem sve_shadd_s_encodes :
    encode (.vFp (.misc (.sveHadd true false 32 0 (x 0) (x 1)))) = 0x44908020 := by
  decide +kernel

theorem sve_uhadd_s_encodes :
    encode (.vFp (.misc (.sveHadd false false 32 0 (x 0) (x 1)))) = 0x44918020 := by
  decide +kernel

theorem sve_srhadd_s_encodes :
    encode (.vFp (.misc (.sveHadd true true 32 0 (x 0) (x 1)))) = 0x44948020 := by
  decide +kernel

theorem sve_urhadd_s_encodes :
    encode (.vFp (.misc (.sveHadd false true 32 0 (x 0) (x 1)))) = 0x44958020 := by
  decide +kernel

theorem sve_shadd_b_encodes :
    encode (.vFp (.misc (.sveHadd true false 8 1 (x 2) (x 3)))) = 0x44108462 := by
  decide +kernel

theorem sve_uhadd_h_encodes :
    encode (.vFp (.misc (.sveHadd false false 16 1 (x 2) (x 3)))) = 0x44518462 := by
  decide +kernel

theorem sve_srhadd_d_encodes :
    encode (.vFp (.misc (.sveHadd true true 64 1 (x 2) (x 3)))) = 0x44D48462 := by
  decide +kernel

theorem sve_urhadd_z5_encodes :
    encode (.vFp (.misc (.sveHadd false true 32 3 (x 5) (x 10)))) = 0x44958D45 := by
  decide +kernel

theorem sve_shadd_roundtrip :
    decode? (encode (.vFp (.misc (.sveHadd true false 32 0 (x 0) (x 1))))) =
      some (.vFp (.misc (.sveHadd true false 32 0 (x 0) (x 1)))) := by
  decide +kernel

theorem sve_urhadd_roundtrip :
    decode? (encode (.vFp (.misc (.sveHadd false true 32 3 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveHadd false true 32 3 (x 5) (x 10)))) := by
  decide +kernel

def sveHaddInA : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 0x7FFFFFFF).setLane 32 1 0x80000000)
  let z := z.setLane 32 2 0xFFFFFFFF
  z.setLane 32 3 1

def sveHaddInB : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 1).setLane 32 1 0x80000000)
  let z := z.setLane 32 2 0
  z.setLane 32 3 1

theorem sve_hadd_semantics :
    let full := svePtrueMask 31 32 128
    let part := svePtrueMask 2 32 128
    let sh := sveHaddZ true false 32 128 full sveHaddInA sveHaddInB
    let uh := sveHaddZ false false 32 128 full sveHaddInA sveHaddInB
    let srh := sveHaddZ true true 32 128 full sveHaddInA sveHaddInB
    let urh := sveHaddZ false true 32 128 full sveHaddInA sveHaddInB
    let srhp := sveHaddZ true true 32 128 part sveHaddInA sveHaddInB
    sh.getLane 32 0 = 0x40000000 ∧ sh.getLane 32 1 = 0x80000000 ∧
    sh.getLane 32 2 = 0xFFFFFFFF ∧ sh.getLane 32 3 = 1 ∧
    uh.getLane 32 0 = 0x40000000 ∧ uh.getLane 32 1 = 0x80000000 ∧
    uh.getLane 32 2 = 0x7FFFFFFF ∧ uh.getLane 32 3 = 1 ∧
    srh.getLane 32 0 = 0x40000000 ∧ srh.getLane 32 1 = 0x80000000 ∧
    srh.getLane 32 2 = 0 ∧ srh.getLane 32 3 = 1 ∧
    urh.getLane 32 0 = 0x40000000 ∧ urh.getLane 32 1 = 0x80000000 ∧
    urh.getLane 32 2 = 0x80000000 ∧ urh.getLane 32 3 = 1 ∧
    srhp.getLane 32 0 = 0x40000000 ∧ srhp.getLane 32 1 = 0x80000000 ∧
    srhp.getLane 32 2 = 0xFFFFFFFF ∧ srhp.getLane 32 3 = 1 := by
  decide +kernel

/-! SVE2 halving subtract SHSUB/UHSUB/SHSUBR/UHSUBR. -/

theorem sve_shsub_s_encodes :
    encode (.vFp (.misc (.sveHsub true false 32 0 (x 0) (x 1)))) = 0x44928020 := by
  decide +kernel

theorem sve_uhsub_s_encodes :
    encode (.vFp (.misc (.sveHsub false false 32 0 (x 0) (x 1)))) = 0x44938020 := by
  decide +kernel

theorem sve_shsubr_s_encodes :
    encode (.vFp (.misc (.sveHsub true true 32 0 (x 0) (x 1)))) = 0x44968020 := by
  decide +kernel

theorem sve_uhsubr_s_encodes :
    encode (.vFp (.misc (.sveHsub false true 32 0 (x 0) (x 1)))) = 0x44978020 := by
  decide +kernel

theorem sve_shsub_b_encodes :
    encode (.vFp (.misc (.sveHsub true false 8 1 (x 2) (x 3)))) = 0x44128462 := by
  decide +kernel

theorem sve_uhsubr_h_encodes :
    encode (.vFp (.misc (.sveHsub false true 16 1 (x 2) (x 3)))) = 0x44578462 := by
  decide +kernel

theorem sve_shsubr_d_encodes :
    encode (.vFp (.misc (.sveHsub true true 64 1 (x 2) (x 3)))) = 0x44D68462 := by
  decide +kernel

theorem sve_uhsubr_z5_encodes :
    encode (.vFp (.misc (.sveHsub false true 32 3 (x 5) (x 10)))) = 0x44978D45 := by
  decide +kernel

theorem sve_shsub_roundtrip :
    decode? (encode (.vFp (.misc (.sveHsub true false 32 0 (x 0) (x 1))))) =
      some (.vFp (.misc (.sveHsub true false 32 0 (x 0) (x 1)))) := by
  decide +kernel

theorem sve_uhsubr_roundtrip :
    decode? (encode (.vFp (.misc (.sveHsub false true 32 3 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveHsub false true 32 3 (x 5) (x 10)))) := by
  decide +kernel

def sveHsubInA : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 0).setLane 32 1 0x80000000)
  let z := z.setLane 32 2 0xFFFFFFFF
  z.setLane 32 3 0x7FFFFFFF

def sveHsubInB : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 1).setLane 32 1 1)
  let z := z.setLane 32 2 1
  z.setLane 32 3 0

theorem sve_hsub_semantics :
    let full := svePtrueMask 31 32 128
    let part := svePtrueMask 2 32 128
    let sh := sveHsubZ true false 32 128 full sveHsubInA sveHsubInB
    let uh := sveHsubZ false false 32 128 full sveHsubInA sveHsubInB
    let shr := sveHsubZ true true 32 128 full sveHsubInA sveHsubInB
    let uhr := sveHsubZ false true 32 128 full sveHsubInA sveHsubInB
    let shp := sveHsubZ true false 32 128 part sveHsubInA sveHsubInB
    sh.getLane 32 0 = 0xFFFFFFFF ∧ sh.getLane 32 1 = 0xBFFFFFFF ∧
    sh.getLane 32 2 = 0xFFFFFFFF ∧ sh.getLane 32 3 = 0x3FFFFFFF ∧
    uh.getLane 32 0 = 0xFFFFFFFF ∧ uh.getLane 32 1 = 0x3FFFFFFF ∧
    uh.getLane 32 2 = 0x7FFFFFFF ∧ uh.getLane 32 3 = 0x3FFFFFFF ∧
    shr.getLane 32 0 = 0 ∧ shr.getLane 32 1 = 0x40000000 ∧
    shr.getLane 32 2 = 1 ∧ shr.getLane 32 3 = 0xC0000000 ∧
    uhr.getLane 32 0 = 0 ∧ uhr.getLane 32 1 = 0xC0000000 ∧
    uhr.getLane 32 2 = 0x80000001 ∧ uhr.getLane 32 3 = 0xC0000000 ∧
    shp.getLane 32 0 = 0xFFFFFFFF ∧ shp.getLane 32 1 = 0xBFFFFFFF ∧
    shp.getLane 32 2 = 0xFFFFFFFF ∧ shp.getLane 32 3 = 0x7FFFFFFF := by
  decide +kernel

/-! SVE2 pairwise add/min/max ADDP/SMAXP/SMINP/UMAXP/UMINP. -/

theorem sve_addp_s_encodes :
    encode (.vFp (.misc (.svePair .add 32 0 (x 0) (x 1)))) = 0x4491A020 := by
  decide +kernel

theorem sve_smaxp_s_encodes :
    encode (.vFp (.misc (.svePair .smax 32 0 (x 0) (x 1)))) = 0x4494A020 := by
  decide +kernel

theorem sve_umaxp_s_encodes :
    encode (.vFp (.misc (.svePair .umax 32 0 (x 0) (x 1)))) = 0x4495A020 := by
  decide +kernel

theorem sve_sminp_s_encodes :
    encode (.vFp (.misc (.svePair .smin 32 0 (x 0) (x 1)))) = 0x4496A020 := by
  decide +kernel

theorem sve_uminp_s_encodes :
    encode (.vFp (.misc (.svePair .umin 32 0 (x 0) (x 1)))) = 0x4497A020 := by
  decide +kernel

theorem sve_smaxp_b_encodes :
    encode (.vFp (.misc (.svePair .smax 8 1 (x 2) (x 3)))) = 0x4414A462 := by
  decide +kernel

theorem sve_sminp_h_encodes :
    encode (.vFp (.misc (.svePair .smin 16 1 (x 2) (x 3)))) = 0x4456A462 := by
  decide +kernel

theorem sve_umaxp_d_encodes :
    encode (.vFp (.misc (.svePair .umax 64 1 (x 2) (x 3)))) = 0x44D5A462 := by
  decide +kernel

theorem sve_addp_z5_encodes :
    encode (.vFp (.misc (.svePair .add 32 3 (x 5) (x 10)))) = 0x4491AD45 := by
  decide +kernel

theorem sve_addp_roundtrip :
    decode? (encode (.vFp (.misc (.svePair .add 32 0 (x 0) (x 1))))) =
      some (.vFp (.misc (.svePair .add 32 0 (x 0) (x 1)))) := by
  decide +kernel

theorem sve_uminp_roundtrip :
    decode? (encode (.vFp (.misc (.svePair .umin 32 3 (x 5) (x 10))))) =
      some (.vFp (.misc (.svePair .umin 32 3 (x 5) (x 10)))) := by
  decide +kernel

def svePairInZ : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 0xFFFFFFFF).setLane 32 1 5)
  let z := z.setLane 32 2 0x80000000
  z.setLane 32 3 0x7FFFFFFF

def svePairInM : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 0).setLane 32 1 7)
  let z := z.setLane 32 2 0x7FFFFFFF
  z.setLane 32 3 0x80000000

theorem sve_pair_semantics :
    let full := svePtrueMask 31 32 128
    let part := svePtrueMask 2 32 128
    let ap := svePairZ .add 32 128 full svePairInZ svePairInM
    let sx := svePairZ .smax 32 128 full svePairInZ svePairInM
    let sn := svePairZ .smin 32 128 full svePairInZ svePairInM
    let ux := svePairZ .umax 32 128 full svePairInZ svePairInM
    let un := svePairZ .umin 32 128 full svePairInZ svePairInM
    let sxp := svePairZ .smax 32 128 part svePairInZ svePairInM
    ap.getLane 32 0 = 4 ∧ ap.getLane 32 1 = 7 ∧
    ap.getLane 32 2 = 0xFFFFFFFF ∧ ap.getLane 32 3 = 0xFFFFFFFF ∧
    sx.getLane 32 0 = 5 ∧ sx.getLane 32 1 = 7 ∧
    sx.getLane 32 2 = 0x7FFFFFFF ∧ sx.getLane 32 3 = 0x7FFFFFFF ∧
    sn.getLane 32 0 = 0xFFFFFFFF ∧ sn.getLane 32 1 = 0 ∧
    sn.getLane 32 2 = 0x80000000 ∧ sn.getLane 32 3 = 0x80000000 ∧
    ux.getLane 32 0 = 0xFFFFFFFF ∧ ux.getLane 32 1 = 7 ∧
    ux.getLane 32 2 = 0x80000000 ∧ ux.getLane 32 3 = 0x80000000 ∧
    un.getLane 32 0 = 5 ∧ un.getLane 32 1 = 0 ∧
    un.getLane 32 2 = 0x7FFFFFFF ∧ un.getLane 32 3 = 0x7FFFFFFF ∧
    sxp.getLane 32 0 = 5 ∧ sxp.getLane 32 1 = 7 ∧
    sxp.getLane 32 2 = 0x80000000 ∧ sxp.getLane 32 3 = 0x7FFFFFFF := by
  decide +kernel

/-! SVE2 widen-and-accumulate long pairwise SADALP/UADALP. -/

theorem sve_sadalp_s_encodes :
    encode (.vFp (.misc (.sveAddLongPair false 32 0 (x 0) (x 1)))) = 0x4484A020 := by
  decide +kernel

theorem sve_uadalp_s_encodes :
    encode (.vFp (.misc (.sveAddLongPair true 32 0 (x 0) (x 1)))) = 0x4485A020 := by
  decide +kernel

theorem sve_sadalp_d_encodes :
    encode (.vFp (.misc (.sveAddLongPair false 64 0 (x 0) (x 1)))) = 0x44C4A020 := by
  decide +kernel

theorem sve_uadalp_d_encodes :
    encode (.vFp (.misc (.sveAddLongPair true 64 0 (x 0) (x 1)))) = 0x44C5A020 := by
  decide +kernel

theorem sve_sadalp_h_encodes :
    encode (.vFp (.misc (.sveAddLongPair false 16 0 (x 0) (x 1)))) = 0x4444A020 := by
  decide +kernel

theorem sve_uadalp_h_encodes :
    encode (.vFp (.misc (.sveAddLongPair true 16 0 (x 0) (x 1)))) = 0x4445A020 := by
  decide +kernel

theorem sve_uadalp_z5_encodes :
    encode (.vFp (.misc (.sveAddLongPair true 32 3 (x 5) (x 10)))) = 0x4485AD45 := by
  decide +kernel

theorem sve_sadalp_z5_encodes :
    encode (.vFp (.misc (.sveAddLongPair false 32 3 (x 5) (x 10)))) = 0x4484AD45 := by
  decide +kernel

theorem sve_sadalp_roundtrip :
    decode? (encode (.vFp (.misc (.sveAddLongPair false 32 0 (x 0) (x 1))))) =
      some (.vFp (.misc (.sveAddLongPair false 32 0 (x 0) (x 1)))) := by
  decide +kernel

theorem sve_uadalp_roundtrip :
    decode? (encode (.vFp (.misc (.sveAddLongPair true 32 3 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveAddLongPair true 32 3 (x 5) (x 10)))) := by
  decide +kernel

def sveAddLongPairDestS : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 10).setLane 32 1 20)
  let z := z.setLane 32 2 30
  z.setLane 32 3 40

def sveAddLongPairSrcH : ZReg :=
  let z := ZReg.zero
  let z := (((z.setLane 16 0 1).setLane 16 1 2).setLane 16 2 3).setLane 16 3 4
  let z := (((z.setLane 16 4 0xFFFE).setLane 16 5 5).setLane 16 6 0x8000).setLane 16 7 0x7FFF
  z

def sveAddLongPairDestD : ZReg :=
  let z := ZReg.zero
  z.setLane 64 0 0x100000000 |> fun z => z.setLane 64 1 0x200000000

def sveAddLongPairSrcS : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 0xFFFFFFFF).setLane 32 1 1)
  let z := z.setLane 32 2 0x80000000
  z.setLane 32 3 0x7FFFFFFF

theorem sve_addlongpair_semantics :
    let full := svePtrueMask 31 32 128
    let part := svePtrueMask 2 32 128
    let ss := sveAddLongPairZ false 32 128 full sveAddLongPairDestS sveAddLongPairSrcH
    let us := sveAddLongPairZ true 32 128 full sveAddLongPairDestS sveAddLongPairSrcH
    let ssp := sveAddLongPairZ false 32 128 part sveAddLongPairDestS sveAddLongPairSrcH
    let usp := sveAddLongPairZ true 32 128 part sveAddLongPairDestS sveAddLongPairSrcH
    let sd := sveAddLongPairZ false 64 128 full sveAddLongPairDestD sveAddLongPairSrcS
    let ud := sveAddLongPairZ true 64 128 full sveAddLongPairDestD sveAddLongPairSrcS
    ss.getLane 32 0 = 13 ∧ ss.getLane 32 1 = 27 ∧
    ss.getLane 32 2 = 33 ∧ ss.getLane 32 3 = 39 ∧
    us.getLane 32 0 = 13 ∧ us.getLane 32 1 = 27 ∧
    us.getLane 32 2 = 0x10021 ∧ us.getLane 32 3 = 0x10027 ∧
    ssp.getLane 32 0 = 13 ∧ ssp.getLane 32 1 = 27 ∧
    ssp.getLane 32 2 = 30 ∧ ssp.getLane 32 3 = 40 ∧
    usp.getLane 32 0 = 13 ∧ usp.getLane 32 1 = 27 ∧
    usp.getLane 32 2 = 30 ∧ usp.getLane 32 3 = 40 ∧
    sd.getLane 64 0 = 0x100000000 ∧ sd.getLane 64 1 = 0x1FFFFFFFF ∧
    ud.getLane 64 0 = 0x200000000 ∧ ud.getLane 64 1 = 0x2FFFFFFFF := by
  decide +kernel

/-! SVE2 polynomial multiply long bottom/top PMULLB/PMULLT. -/

theorem sve_pmullb_h_encodes :
    encode (.vFp (.misc (.svePmull false 16 (x 0) (x 1) (x 2)))) = 0x45426820 := by
  decide +kernel

theorem sve_pmullt_h_encodes :
    encode (.vFp (.misc (.svePmull true 16 (x 0) (x 1) (x 2)))) = 0x45426C20 := by
  decide +kernel

theorem sve_pmullb_d_encodes :
    encode (.vFp (.misc (.svePmull false 64 (x 0) (x 1) (x 2)))) = 0x45C26820 := by
  decide +kernel

theorem sve_pmullt_d_encodes :
    encode (.vFp (.misc (.svePmull true 64 (x 0) (x 1) (x 2)))) = 0x45C26C20 := by
  decide +kernel

theorem sve_pmullb_z5_encodes :
    encode (.vFp (.misc (.svePmull false 16 (x 5) (x 10) (x 20)))) = 0x45546945 := by
  decide +kernel

theorem sve_pmullt_z7_encodes :
    encode (.vFp (.misc (.svePmull true 64 (x 7) (x 11) (x 30)))) = 0x45DE6D67 := by
  decide +kernel

theorem sve_pmullb_roundtrip :
    decode? (encode (.vFp (.misc (.svePmull false 16 (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.svePmull false 16 (x 0) (x 1) (x 2)))) := by
  decide +kernel

theorem sve_pmullt_roundtrip :
    decode? (encode (.vFp (.misc (.svePmull true 64 (x 7) (x 11) (x 30))))) =
      some (.vFp (.misc (.svePmull true 64 (x 7) (x 11) (x 30)))) := by
  decide +kernel

def svePmullSrcB1 : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 0x03020100).setLane 32 1 0xFF7F8004)
  let z := z.setLane 32 2 0x0110AA55
  z.setLane 32 3 0x3C7EFE81

def svePmullSrcB2 : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 0xFF810300).setLane 32 1 0xFF020207)
  let z := z.setLane 32 2 0x80100F11
  z.setLane 32 3 0x3C050380

def svePmullSrcS1 : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 0x97).setLane 32 1 0x1234)
  let z := z.setLane 32 2 0x80000001
  z.setLane 32 3 0xFFFFFFFF

def svePmullSrcS2 : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 0x101).setLane 32 1 2)
  let z := z.setLane 32 2 0x10000000
  z.setLane 32 3 3

theorem sve_pmull_semantics :
    let pb := svePmullZ false 16 128 ZReg.zero svePmullSrcB1 svePmullSrcB2
    let pt := svePmullZ true 16 128 ZReg.zero svePmullSrcB1 svePmullSrcB2
    let pd := svePmullZ false 64 128 ZReg.zero svePmullSrcS1 svePmullSrcS2
    let pdt := svePmullZ true 64 128 ZReg.zero svePmullSrcS1 svePmullSrcS2
    pb.getLane 16 0 = 0 ∧ pb.getLane 16 1 = 0x102 ∧
    pb.getLane 16 2 = 0x1C ∧ pb.getLane 16 3 = 0xFE ∧
    pb.getLane 16 4 = 0x505 ∧ pb.getLane 16 5 = 0x100 ∧
    pb.getLane 16 6 = 0x4080 ∧ pb.getLane 16 7 = 0x186 ∧
    pt.getLane 16 0 = 3 ∧ pt.getLane 16 1 = 0x101 ∧
    pt.getLane 16 2 = 0x100 ∧ pt.getLane 16 3 = 0x5555 ∧
    pt.getLane 16 4 = 0x606 ∧ pt.getLane 16 5 = 0x80 ∧
    pt.getLane 16 6 = 0x102 ∧ pt.getLane 16 7 = 0x550 ∧
    pd.getLane 64 0 = 0x9797 ∧ pd.getLane 64 1 = 0x0800000010000000 ∧
    pdt.getLane 64 0 = 0x2468 ∧ pdt.getLane 64 1 = 0x100000001 := by
  decide +kernel

/-! SVE2 absolute-difference accumulate SABA/UABA and long SABALB/SABALT/UABALB/UABALT. -/

theorem sve_saba_s_encodes :
    encode (.vFp (.misc (.sveAba false 32 (x 0) (x 1) (x 2)))) = 0x4582F820 := by
  decide +kernel

theorem sve_uaba_s_encodes :
    encode (.vFp (.misc (.sveAba true 32 (x 0) (x 1) (x 2)))) = 0x4582FC20 := by
  decide +kernel

theorem sve_saba_b_encodes :
    encode (.vFp (.misc (.sveAba false 8 (x 0) (x 1) (x 2)))) = 0x4502F820 := by
  decide +kernel

theorem sve_saba_h_encodes :
    encode (.vFp (.misc (.sveAba false 16 (x 0) (x 1) (x 2)))) = 0x4542F820 := by
  decide +kernel

theorem sve_saba_d_encodes :
    encode (.vFp (.misc (.sveAba false 64 (x 0) (x 1) (x 2)))) = 0x45C2F820 := by
  decide +kernel

theorem sve_uaba_z5_encodes :
    encode (.vFp (.misc (.sveAba true 32 (x 5) (x 10) (x 20)))) = 0x4594FD45 := by
  decide +kernel

theorem sve_sabalb_s_encodes :
    encode (.vFp (.misc (.sveAbal false false 32 (x 0) (x 1) (x 2)))) = 0x4582C020 := by
  decide +kernel

theorem sve_sabalt_s_encodes :
    encode (.vFp (.misc (.sveAbal false true 32 (x 0) (x 1) (x 2)))) = 0x4582C420 := by
  decide +kernel

theorem sve_uabalb_s_encodes :
    encode (.vFp (.misc (.sveAbal true false 32 (x 0) (x 1) (x 2)))) = 0x4582C820 := by
  decide +kernel

theorem sve_uabalt_s_encodes :
    encode (.vFp (.misc (.sveAbal true true 32 (x 0) (x 1) (x 2)))) = 0x4582CC20 := by
  decide +kernel

theorem sve_sabalb_d_encodes :
    encode (.vFp (.misc (.sveAbal false false 64 (x 0) (x 1) (x 2)))) = 0x45C2C020 := by
  decide +kernel

theorem sve_sabalt_z5_encodes :
    encode (.vFp (.misc (.sveAbal false true 32 (x 5) (x 10) (x 20)))) = 0x4594C545 := by
  decide +kernel

theorem sve_uabalt_z5_encodes :
    encode (.vFp (.misc (.sveAbal true true 32 (x 5) (x 10) (x 20)))) = 0x4594CD45 := by
  decide +kernel

theorem sve_sabalb_z5_h_encodes :
    encode (.vFp (.misc (.sveAbal false false 16 (x 5) (x 10) (x 20)))) = 0x4554C145 := by
  decide +kernel

theorem sve_uabalb_z5_d_encodes :
    encode (.vFp (.misc (.sveAbal true false 64 (x 5) (x 10) (x 20)))) = 0x45D4C945 := by
  decide +kernel

theorem sve_saba_roundtrip :
    decode? (encode (.vFp (.misc (.sveAba false 32 (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.sveAba false 32 (x 0) (x 1) (x 2)))) := by
  decide +kernel

theorem sve_uaba_roundtrip :
    decode? (encode (.vFp (.misc (.sveAba true 32 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveAba true 32 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_sabalb_roundtrip :
    decode? (encode (.vFp (.misc (.sveAbal false false 32 (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.sveAbal false false 32 (x 0) (x 1) (x 2)))) := by
  decide +kernel

theorem sve_uabalt_roundtrip :
    decode? (encode (.vFp (.misc (.sveAbal true true 32 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveAbal true true 32 (x 5) (x 10) (x 20)))) := by
  decide +kernel

def sveAbaDestS : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 10).setLane 32 1 20)
  let z := z.setLane 32 2 0x7FFFFFFF
  z.setLane 32 3 0x80000000

def sveAbaSrcS1 : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 5).setLane 32 1 0xFFFFFFFF)
  let z := z.setLane 32 2 0x80000000
  z.setLane 32 3 0x7FFFFFFF

def sveAbaSrcS2 : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 1).setLane 32 1 1)
  let z := z.setLane 32 2 0x7FFFFFFF
  z.setLane 32 3 0x7FFFFFFF

def sveAbaDestD : ZReg :=
  let z := ZReg.zero
  let z := z.setLane 64 0 10
  z.setLane 64 1 0x8000000000000000

def sveAbaSrcD1 : ZReg :=
  let z := ZReg.zero
  let z := z.setLane 64 0 0xFFFFFFFFFFFFFFFF
  z.setLane 64 1 0x7FFFFFFFFFFFFFFF

def sveAbaSrcD2 : ZReg :=
  let z := ZReg.zero
  let z := z.setLane 64 0 1
  z.setLane 64 1 0x8000000000000000

theorem sve_aba_semantics :
    let ss := sveAbaZ false 32 128 sveAbaDestS sveAbaSrcS1 sveAbaSrcS2
    let us := sveAbaZ true 32 128 sveAbaDestS sveAbaSrcS1 sveAbaSrcS2
    let sd := sveAbaZ false 64 128 sveAbaDestD sveAbaSrcD1 sveAbaSrcD2
    let ud := sveAbaZ true 64 128 sveAbaDestD sveAbaSrcD1 sveAbaSrcD2
    ss.getLane 32 0 = 0xE ∧ ss.getLane 32 1 = 0x16 ∧
    ss.getLane 32 2 = 0x7FFFFFFE ∧ ss.getLane 32 3 = 0x80000000 ∧
    us.getLane 32 0 = 0xE ∧ us.getLane 32 1 = 0x12 ∧
    us.getLane 32 2 = 0x80000000 ∧ us.getLane 32 3 = 0x80000000 ∧
    sd.getLane 64 0 = 0xC ∧ sd.getLane 64 1 = 0x7FFFFFFFFFFFFFFF ∧
    ud.getLane 64 0 = 0x8 ∧ ud.getLane 64 1 = 0x8000000000000001 := by
  decide +kernel

def sveAbalSrcH1 : ZReg :=
  let z := ZReg.zero
  let z := (((z.setLane 16 0 0x8000).setLane 16 1 0x7FFF).setLane 16 2 0xFFFF).setLane 16 3 1
  let z := (((z.setLane 16 4 0xFFFE).setLane 16 5 2).setLane 16 6 0x100).setLane 16 7 0xFF00
  z

def sveAbalSrcH2 : ZReg :=
  let z := ZReg.zero
  let z := (((z.setLane 16 0 0).setLane 16 1 1).setLane 16 2 2).setLane 16 3 0x7FFF
  let z := (((z.setLane 16 4 0x8000).setLane 16 5 0xFFFE).setLane 16 6 0xFFFF).setLane 16 7 0x4000
  z

theorem sve_abal_semantics :
    let sb := sveAbalZ false false 32 128 sveAbaDestS sveAbalSrcH1 sveAbalSrcH2
    let st := sveAbalZ false true 32 128 sveAbaDestS sveAbalSrcH1 sveAbalSrcH2
    let ub := sveAbalZ true false 32 128 sveAbaDestS sveAbalSrcH1 sveAbalSrcH2
    let ut := sveAbalZ true true 32 128 sveAbaDestS sveAbalSrcH1 sveAbalSrcH2
    sb.getLane 32 0 = 0x800A ∧ sb.getLane 32 1 = 0x17 ∧
    sb.getLane 32 2 = 0x80007FFD ∧ sb.getLane 32 3 = 0x80000101 ∧
    st.getLane 32 0 = 0x8008 ∧ st.getLane 32 1 = 0x8012 ∧
    st.getLane 32 2 = 0x80000003 ∧ st.getLane 32 3 = 0x80004100 ∧
    ub.getLane 32 0 = 0x800A ∧ ub.getLane 32 1 = 0x10011 ∧
    ub.getLane 32 2 = 0x80007FFD ∧ ub.getLane 32 3 = 0x8000FEFF ∧
    ut.getLane 32 0 = 0x8008 ∧ ut.getLane 32 1 = 0x8012 ∧
    ut.getLane 32 2 = 0x8000FFFB ∧ ut.getLane 32 3 = 0x8000BF00 := by
  decide +kernel

/-! Saturating doubling multiply high SQDMULH/SQRDMULH and accumulate SQRDMLAH/SQRDMLSH. -/

theorem sve_sqdmulh_s_encodes :
    encode (.vFp (.misc (.sveSqdmulh false 32 (x 0) (x 1) (x 2)))) = 0x04A27020 := by
  decide +kernel

theorem sve_sqrdmulh_s_encodes :
    encode (.vFp (.misc (.sveSqdmulh true 32 (x 0) (x 1) (x 2)))) = 0x04A27420 := by
  decide +kernel

theorem sve_sqrdmlah_s_encodes :
    encode (.vFp (.misc (.sveSqrdml false 32 (x 0) (x 1) (x 2)))) = 0x44827020 := by
  decide +kernel

theorem sve_sqrdmlsh_s_encodes :
    encode (.vFp (.misc (.sveSqrdml true 32 (x 0) (x 1) (x 2)))) = 0x44827420 := by
  decide +kernel

theorem sve_sqdmulh_b_encodes :
    encode (.vFp (.misc (.sveSqdmulh false 8 (x 0) (x 1) (x 2)))) = 0x04227020 := by
  decide +kernel

theorem sve_sqdmulh_h_encodes :
    encode (.vFp (.misc (.sveSqdmulh false 16 (x 0) (x 1) (x 2)))) = 0x04627020 := by
  decide +kernel

theorem sve_sqdmulh_d_encodes :
    encode (.vFp (.misc (.sveSqdmulh false 64 (x 0) (x 1) (x 2)))) = 0x04E27020 := by
  decide +kernel

theorem sve_sqrdmulh_b_encodes :
    encode (.vFp (.misc (.sveSqdmulh true 8 (x 0) (x 1) (x 2)))) = 0x04227420 := by
  decide +kernel

theorem sve_sqrdmulh_d_encodes :
    encode (.vFp (.misc (.sveSqdmulh true 64 (x 0) (x 1) (x 2)))) = 0x04E27420 := by
  decide +kernel

theorem sve_sqrdmlah_b_encodes :
    encode (.vFp (.misc (.sveSqrdml false 8 (x 0) (x 1) (x 2)))) = 0x44027020 := by
  decide +kernel

theorem sve_sqrdmlah_h_encodes :
    encode (.vFp (.misc (.sveSqrdml false 16 (x 0) (x 1) (x 2)))) = 0x44427020 := by
  decide +kernel

theorem sve_sqrdmlah_d_encodes :
    encode (.vFp (.misc (.sveSqrdml false 64 (x 0) (x 1) (x 2)))) = 0x44C27020 := by
  decide +kernel

theorem sve_sqrdmlsh_d_encodes :
    encode (.vFp (.misc (.sveSqrdml true 64 (x 0) (x 1) (x 2)))) = 0x44C27420 := by
  decide +kernel

theorem sve_sqdmulh_z5_encodes :
    encode (.vFp (.misc (.sveSqdmulh false 32 (x 5) (x 10) (x 20)))) = 0x04B47145 := by
  decide +kernel

theorem sve_sqrdmulh_z5_encodes :
    encode (.vFp (.misc (.sveSqdmulh true 32 (x 5) (x 10) (x 20)))) = 0x04B47545 := by
  decide +kernel

theorem sve_sqrdmlah_z5_encodes :
    encode (.vFp (.misc (.sveSqrdml false 32 (x 5) (x 10) (x 20)))) = 0x44947145 := by
  decide +kernel

theorem sve_sqrdmlsh_z5_encodes :
    encode (.vFp (.misc (.sveSqrdml true 32 (x 5) (x 10) (x 20)))) = 0x44947545 := by
  decide +kernel

theorem sve_sqdmulh_roundtrip :
    decode? (encode (.vFp (.misc (.sveSqdmulh false 32 (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.sveSqdmulh false 32 (x 0) (x 1) (x 2)))) := by
  decide +kernel

theorem sve_sqrdmulh_roundtrip :
    decode? (encode (.vFp (.misc (.sveSqdmulh true 64 (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.sveSqdmulh true 64 (x 0) (x 1) (x 2)))) := by
  decide +kernel

theorem sve_sqrdmlah_roundtrip :
    decode? (encode (.vFp (.misc (.sveSqrdml false 32 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveSqrdml false 32 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_sqrdmlsh_roundtrip :
    decode? (encode (.vFp (.misc (.sveSqrdml true 32 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveSqrdml true 32 (x 5) (x 10) (x 20)))) := by
  decide +kernel

def sveSqdmDestS : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 10).setLane 32 1 20)
  let z := z.setLane 32 2 30
  z.setLane 32 3 40

def sveSqdmSet0A : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 0x7FFFFFFF).setLane 32 1 0x80000000)
  let z := z.setLane 32 2 0x40000000
  z.setLane 32 3 0xC0000000

def sveSqdmSet0B : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 0x7FFFFFFF).setLane 32 1 0x80000000)
  let z := z.setLane 32 2 3
  z.setLane 32 3 3

def sveSqdmSet1A : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 0x40000000).setLane 32 1 0x40000000)
  let z := z.setLane 32 2 0x12345678
  z.setLane 32 3 0x80000000

def sveSqdmSet1B : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 5).setLane 32 1 7)
  let z := z.setLane 32 2 0x9ABCDEF0
  z.setLane 32 3 1

theorem sve_sqdm_semantics :
    let q0 := sveSqdmulhZ false 32 128 sveSqdmSet0A sveSqdmSet0B
    let r0 := sveSqdmulhZ true 32 128 sveSqdmSet0A sveSqdmSet0B
    let a0 := sveSqrdmlZ false 32 128 sveSqdmDestS sveSqdmSet0A sveSqdmSet0B
    let s0 := sveSqrdmlZ true 32 128 sveSqdmDestS sveSqdmSet0A sveSqdmSet0B
    let q1 := sveSqdmulhZ false 32 128 sveSqdmSet1A sveSqdmSet1B
    let r1 := sveSqdmulhZ true 32 128 sveSqdmSet1A sveSqdmSet1B
    let a1 := sveSqrdmlZ false 32 128 sveSqdmDestS sveSqdmSet1A sveSqdmSet1B
    let s1 := sveSqrdmlZ true 32 128 sveSqdmDestS sveSqdmSet1A sveSqdmSet1B
    q0.getLane 32 0 = 0x7FFFFFFE ∧ q0.getLane 32 1 = 0x7FFFFFFF ∧
    q0.getLane 32 2 = 1 ∧ q0.getLane 32 3 = 0xFFFFFFFE ∧
    r0.getLane 32 0 = 0x7FFFFFFE ∧ r0.getLane 32 1 = 0x7FFFFFFF ∧
    r0.getLane 32 2 = 2 ∧ r0.getLane 32 3 = 0xFFFFFFFF ∧
    a0.getLane 32 0 = 0x7FFFFFFF ∧ a0.getLane 32 1 = 0x7FFFFFFF ∧
    a0.getLane 32 2 = 0x20 ∧ a0.getLane 32 3 = 0x27 ∧
    s0.getLane 32 0 = 0x8000000C ∧ s0.getLane 32 1 = 0x80000014 ∧
    s0.getLane 32 2 = 0x1D ∧ s0.getLane 32 3 = 0x2A ∧
    q1.getLane 32 0 = 2 ∧ q1.getLane 32 1 = 3 ∧
    q1.getLane 32 2 = 0xF19927AC ∧ q1.getLane 32 3 = 0xFFFFFFFF ∧
    r1.getLane 32 0 = 3 ∧ r1.getLane 32 1 = 4 ∧
    r1.getLane 32 2 = 0xF19927AC ∧ r1.getLane 32 3 = 0xFFFFFFFF ∧
    a1.getLane 32 0 = 0xD ∧ a1.getLane 32 1 = 0x18 ∧
    a1.getLane 32 2 = 0xF19927CA ∧ a1.getLane 32 3 = 0x27 ∧
    s1.getLane 32 0 = 0x8 ∧ s1.getLane 32 1 = 0x11 ∧
    s1.getLane 32 2 = 0xE66D872 ∧ s1.getLane 32 3 = 0x29 := by
  decide +kernel

/-! SVE2 long multiply accumulate/subtract SMLAL*/SMLSL*/UMLAL*/UMLSL*. -/

theorem sve_smlalb_s_encodes :
    encode (.vFp (.misc (.sveMlal false false false 32 (x 0) (x 1) (x 2)))) = 0x44824020 := by
  decide +kernel

theorem sve_smlalt_s_encodes :
    encode (.vFp (.misc (.sveMlal false false true 32 (x 0) (x 1) (x 2)))) = 0x44824420 := by
  decide +kernel

theorem sve_umlalb_s_encodes :
    encode (.vFp (.misc (.sveMlal true false false 32 (x 0) (x 1) (x 2)))) = 0x44824820 := by
  decide +kernel

theorem sve_umlalt_s_encodes :
    encode (.vFp (.misc (.sveMlal true false true 32 (x 0) (x 1) (x 2)))) = 0x44824C20 := by
  decide +kernel

theorem sve_smlslb_s_encodes :
    encode (.vFp (.misc (.sveMlal false true false 32 (x 0) (x 1) (x 2)))) = 0x44825020 := by
  decide +kernel

theorem sve_smlslt_s_encodes :
    encode (.vFp (.misc (.sveMlal false true true 32 (x 0) (x 1) (x 2)))) = 0x44825420 := by
  decide +kernel

theorem sve_umlslb_s_encodes :
    encode (.vFp (.misc (.sveMlal true true false 32 (x 0) (x 1) (x 2)))) = 0x44825820 := by
  decide +kernel

theorem sve_umlslt_s_encodes :
    encode (.vFp (.misc (.sveMlal true true true 32 (x 0) (x 1) (x 2)))) = 0x44825C20 := by
  decide +kernel

theorem sve_smlalb_d_encodes :
    encode (.vFp (.misc (.sveMlal false false false 64 (x 0) (x 1) (x 2)))) = 0x44C24020 := by
  decide +kernel

theorem sve_smlalb_h_encodes :
    encode (.vFp (.misc (.sveMlal false false false 16 (x 0) (x 1) (x 2)))) = 0x44424020 := by
  decide +kernel

theorem sve_smlalb_z5_encodes :
    encode (.vFp (.misc (.sveMlal false false false 32 (x 5) (x 10) (x 20)))) = 0x44944145 := by
  decide +kernel

theorem sve_umlslt_z5_encodes :
    encode (.vFp (.misc (.sveMlal true true true 64 (x 5) (x 10) (x 20)))) = 0x44D45D45 := by
  decide +kernel

theorem sve_smlalb_roundtrip :
    decode? (encode (.vFp (.misc (.sveMlal false false false 32 (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.sveMlal false false false 32 (x 0) (x 1) (x 2)))) := by
  decide +kernel

theorem sve_umlslt_roundtrip :
    decode? (encode (.vFp (.misc (.sveMlal true true true 64 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveMlal true true true 64 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_mlal_semantics_s :
    let sbl := sveMlalZ false false false 32 128 sveAbaDestS sveAbalSrcH1 sveAbalSrcH2
    let sbt := sveMlalZ false false true 32 128 sveAbaDestS sveAbalSrcH1 sveAbalSrcH2
    let ssl := sveMlalZ false true false 32 128 sveAbaDestS sveAbalSrcH1 sveAbalSrcH2
    let sst := sveMlalZ false true true 32 128 sveAbaDestS sveAbalSrcH1 sveAbalSrcH2
    let ubl := sveMlalZ true false false 32 128 sveAbaDestS sveAbalSrcH1 sveAbalSrcH2
    let ubt := sveMlalZ true false true 32 128 sveAbaDestS sveAbalSrcH1 sveAbalSrcH2
    let usl := sveMlalZ true true false 32 128 sveAbaDestS sveAbalSrcH1 sveAbalSrcH2
    let ust := sveMlalZ true true true 32 128 sveAbaDestS sveAbalSrcH1 sveAbalSrcH2
    sbl.getLane 32 0 = 0xA ∧ sbl.getLane 32 1 = 0x12 ∧
    sbl.getLane 32 2 = 0x8000FFFF ∧ sbl.getLane 32 3 = 0x7FFFFF00 ∧
    sbt.getLane 32 0 = 0x8009 ∧ sbt.getLane 32 1 = 0x8013 ∧
    sbt.getLane 32 2 = 0x7FFFFFFB ∧ sbt.getLane 32 3 = 0x7FC00000 ∧
    ssl.getLane 32 0 = 0xA ∧ ssl.getLane 32 1 = 0x16 ∧
    ssl.getLane 32 2 = 0x7FFEFFFF ∧ ssl.getLane 32 3 = 0x80000100 ∧
    sst.getLane 32 0 = 0xFFFF800B ∧ sst.getLane 32 1 = 0xFFFF8015 ∧
    sst.getLane 32 2 = 0x80000003 ∧ sst.getLane 32 3 = 0x80400000 ∧
    ubl.getLane 32 0 = 0xA ∧ ubl.getLane 32 1 = 0x20012 ∧
    ubl.getLane 32 2 = 0xFFFEFFFF ∧ ubl.getLane 32 3 = 0x80FFFF00 ∧
    ubt.getLane 32 0 = 0x8009 ∧ ubt.getLane 32 1 = 0x8013 ∧
    ubt.getLane 32 2 = 0x8001FFFB ∧ ubt.getLane 32 3 = 0xBFC00000 ∧
    usl.getLane 32 0 = 0xA ∧ usl.getLane 32 1 = 0xFFFE0016 ∧
    usl.getLane 32 2 = 0xFFFF ∧ usl.getLane 32 3 = 0x7F000100 ∧
    ust.getLane 32 0 = 0xFFFF800B ∧ ust.getLane 32 1 = 0xFFFF8015 ∧
    ust.getLane 32 2 = 0x7FFE0003 ∧ ust.getLane 32 3 = 0x40400000 := by
  decide +kernel

def sveMlalSrcS1 : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 5).setLane 32 1 0xFFFFFFFF)
  let z := z.setLane 32 2 0x80000000
  z.setLane 32 3 0x7FFFFFFF

def sveMlalSrcS2 : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 1).setLane 32 1 1)
  let z := z.setLane 32 2 0x7FFFFFFF
  z.setLane 32 3 0x7FFFFFFF

theorem sve_mlal_semantics_d :
    let sbl := sveMlalZ false false false 64 128 sveAbaDestD sveMlalSrcS1 sveMlalSrcS2
    let sbt := sveMlalZ false false true 64 128 sveAbaDestD sveMlalSrcS1 sveMlalSrcS2
    let ssl := sveMlalZ false true false 64 128 sveAbaDestD sveMlalSrcS1 sveMlalSrcS2
    let sst := sveMlalZ false true true 64 128 sveAbaDestD sveMlalSrcS1 sveMlalSrcS2
    let ubl := sveMlalZ true false false 64 128 sveAbaDestD sveMlalSrcS1 sveMlalSrcS2
    let ubt := sveMlalZ true false true 64 128 sveAbaDestD sveMlalSrcS1 sveMlalSrcS2
    let usl := sveMlalZ true true false 64 128 sveAbaDestD sveMlalSrcS1 sveMlalSrcS2
    let ust := sveMlalZ true true true 64 128 sveAbaDestD sveMlalSrcS1 sveMlalSrcS2
    sbl.getLane 64 0 = 0xF ∧ sbl.getLane 64 1 = 0x4000000080000000 ∧
    sbt.getLane 64 0 = 0x9 ∧ sbt.getLane 64 1 = 0xBFFFFFFF00000001 ∧
    ssl.getLane 64 0 = 0x5 ∧ ssl.getLane 64 1 = 0xBFFFFFFF80000000 ∧
    sst.getLane 64 0 = 0xB ∧ sst.getLane 64 1 = 0x40000000FFFFFFFF ∧
    ubl.getLane 64 0 = 0xF ∧ ubl.getLane 64 1 = 0xBFFFFFFF80000000 ∧
    ubt.getLane 64 0 = 0x100000009 ∧ ubt.getLane 64 1 = 0xBFFFFFFF00000001 ∧
    usl.getLane 64 0 = 0x5 ∧ usl.getLane 64 1 = 0x4000000080000000 ∧
    ust.getLane 64 0 = 0xFFFFFFFF0000000B ∧ ust.getLane 64 1 = 0x40000000FFFFFFFF := by
  decide +kernel

/-! SVE2 widening multiply SMULLB/SMULLT/UMULLB/UMULLT. -/

theorem sve_smullb_h_encodes :
    encode (.vFp (.misc (.sveMull false false 16 (x 0) (x 1) (x 2)))) = 0x45427020 := by
  decide +kernel

theorem sve_smullt_h_encodes :
    encode (.vFp (.misc (.sveMull false true 16 (x 0) (x 1) (x 2)))) = 0x45427420 := by
  decide +kernel

theorem sve_umullb_h_encodes :
    encode (.vFp (.misc (.sveMull true false 16 (x 0) (x 1) (x 2)))) = 0x45427820 := by
  decide +kernel

theorem sve_umullt_h_encodes :
    encode (.vFp (.misc (.sveMull true true 16 (x 0) (x 1) (x 2)))) = 0x45427C20 := by
  decide +kernel

theorem sve_smullb_s_encodes :
    encode (.vFp (.misc (.sveMull false false 32 (x 0) (x 1) (x 2)))) = 0x45827020 := by
  decide +kernel

theorem sve_smullt_s_encodes :
    encode (.vFp (.misc (.sveMull false true 32 (x 0) (x 1) (x 2)))) = 0x45827420 := by
  decide +kernel

theorem sve_umullb_s_encodes :
    encode (.vFp (.misc (.sveMull true false 32 (x 0) (x 1) (x 2)))) = 0x45827820 := by
  decide +kernel

theorem sve_umullt_s_encodes :
    encode (.vFp (.misc (.sveMull true true 32 (x 0) (x 1) (x 2)))) = 0x45827C20 := by
  decide +kernel

theorem sve_smullb_d_encodes :
    encode (.vFp (.misc (.sveMull false false 64 (x 0) (x 1) (x 2)))) = 0x45C27020 := by
  decide +kernel

theorem sve_smullb_z5_encodes :
    encode (.vFp (.misc (.sveMull false false 32 (x 5) (x 10) (x 20)))) = 0x45947145 := by
  decide +kernel

theorem sve_umullt_z5_encodes :
    encode (.vFp (.misc (.sveMull true true 64 (x 5) (x 10) (x 20)))) = 0x45D47D45 := by
  decide +kernel

theorem sve_smullb_roundtrip :
    decode? (encode (.vFp (.misc (.sveMull false false 32 (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.sveMull false false 32 (x 0) (x 1) (x 2)))) := by
  decide +kernel

theorem sve_umullt_roundtrip :
    decode? (encode (.vFp (.misc (.sveMull true true 64 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveMull true true 64 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_mull_semantics :
    let sb := sveMullZ false false 32 128 sveAbalSrcH1 sveAbalSrcH2
    let st := sveMullZ false true 32 128 sveAbalSrcH1 sveAbalSrcH2
    let ub := sveMullZ true false 32 128 sveAbalSrcH1 sveAbalSrcH2
    let ut := sveMullZ true true 32 128 sveAbalSrcH1 sveAbalSrcH2
    let db := sveMullZ false false 64 128 sveMlalSrcS1 sveMlalSrcS2
    let dt := sveMullZ false true 64 128 sveMlalSrcS1 sveMlalSrcS2
    let udb := sveMullZ true false 64 128 sveMlalSrcS1 sveMlalSrcS2
    let udt := sveMullZ true true 64 128 sveMlalSrcS1 sveMlalSrcS2
    sb.getLane 32 0 = 0 ∧ sb.getLane 32 1 = 0xFFFFFFFE ∧
    sb.getLane 32 2 = 0x10000 ∧ sb.getLane 32 3 = 0xFFFFFF00 ∧
    st.getLane 32 0 = 0x7FFF ∧ st.getLane 32 1 = 0x7FFF ∧
    st.getLane 32 2 = 0xFFFFFFFC ∧ st.getLane 32 3 = 0xFFC00000 ∧
    ub.getLane 32 0 = 0 ∧ ub.getLane 32 1 = 0x1FFFE ∧
    ub.getLane 32 2 = 0x7FFF0000 ∧ ub.getLane 32 3 = 0xFFFF00 ∧
    ut.getLane 32 0 = 0x7FFF ∧ ut.getLane 32 1 = 0x7FFF ∧
    ut.getLane 32 2 = 0x1FFFC ∧ ut.getLane 32 3 = 0x3FC00000 ∧
    db.getLane 64 0 = 5 ∧ db.getLane 64 1 = 0xC000000080000000 ∧
    dt.getLane 64 0 = 0xFFFFFFFFFFFFFFFF ∧ dt.getLane 64 1 = 0x3FFFFFFF00000001 ∧
    udb.getLane 64 0 = 5 ∧ udb.getLane 64 1 = 0x3FFFFFFF80000000 ∧
    udt.getLane 64 0 = 0xFFFFFFFF ∧ udt.getLane 64 1 = 0x3FFFFFFF00000001 := by
  decide +kernel

/-! SVE2 signed saturating doubling multiply-add/subtract long SQDMLAL*/SQDMLSL*. -/

theorem sve_sqdmlalb_s_encodes :
    encode (.vFp (.misc (.sveSqdmlal false false 32 (x 0) (x 1) (x 2)))) = 0x44826020 := by
  decide +kernel

theorem sve_sqdmlalt_s_encodes :
    encode (.vFp (.misc (.sveSqdmlal false true 32 (x 0) (x 1) (x 2)))) = 0x44826420 := by
  decide +kernel

theorem sve_sqdmlslb_s_encodes :
    encode (.vFp (.misc (.sveSqdmlal true false 32 (x 0) (x 1) (x 2)))) = 0x44826820 := by
  decide +kernel

theorem sve_sqdmlslt_s_encodes :
    encode (.vFp (.misc (.sveSqdmlal true true 32 (x 0) (x 1) (x 2)))) = 0x44826C20 := by
  decide +kernel

theorem sve_sqdmlalb_d_encodes :
    encode (.vFp (.misc (.sveSqdmlal false false 64 (x 0) (x 1) (x 2)))) = 0x44C26020 := by
  decide +kernel

theorem sve_sqdmlalb_h_encodes :
    encode (.vFp (.misc (.sveSqdmlal false false 16 (x 0) (x 1) (x 2)))) = 0x44426020 := by
  decide +kernel

theorem sve_sqdmlalb_z5_encodes :
    encode (.vFp (.misc (.sveSqdmlal false false 32 (x 5) (x 10) (x 20)))) = 0x44946145 := by
  decide +kernel

theorem sve_sqdmlslt_z5_encodes :
    encode (.vFp (.misc (.sveSqdmlal true true 64 (x 5) (x 10) (x 20)))) = 0x44D46D45 := by
  decide +kernel

theorem sve_sqdmlalb_roundtrip :
    decode? (encode (.vFp (.misc (.sveSqdmlal false false 32 (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.sveSqdmlal false false 32 (x 0) (x 1) (x 2)))) := by
  decide +kernel

theorem sve_sqdmlslt_roundtrip :
    decode? (encode (.vFp (.misc (.sveSqdmlal true true 64 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveSqdmlal true true 64 (x 5) (x 10) (x 20)))) := by
  decide +kernel

def sveSqdmlalDestS : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 0x80000000).setLane 32 1 0xFFFFFF9C)
  let z := z.setLane 32 2 0
  z.setLane 32 3 0x7FFFFFFF

def sveSqdmlalSrcH1 : ZReg :=
  let z := ZReg.zero
  let z := (((z.setLane 16 0 0x8000).setLane 16 1 0x7FFF).setLane 16 2 0xFFFF).setLane 16 3 1
  let z := (((z.setLane 16 4 0x7FFF).setLane 16 5 0x8000).setLane 16 6 0x4000).setLane 16 7 0xC000
  z

def sveSqdmlalSrcH2 : ZReg :=
  let z := ZReg.zero
  let z := (((z.setLane 16 0 0x8000).setLane 16 1 0x7FFF).setLane 16 2 1).setLane 16 3 0xFFFF
  let z := (((z.setLane 16 4 0x7FFF).setLane 16 5 0x7FFF).setLane 16 6 3).setLane 16 7 3
  z

def sveSqdmlalDestD : ZReg :=
  let z := ZReg.zero
  let z := z.setLane 64 0 0x8000000000000000
  z.setLane 64 1 0

def sveSqdmlalSrcS1 : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 0x80000000).setLane 32 1 0x7FFFFFFF)
  let z := z.setLane 32 2 0x80000000
  z.setLane 32 3 0x40000000

def sveSqdmlalSrcS2 : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 0x80000000).setLane 32 1 0x7FFFFFFF)
  let z := z.setLane 32 2 0x80000000
  z.setLane 32 3 3

theorem sve_sqdmlal_semantics :
    let ab := sveSqdmlalZ false false 32 128 sveSqdmlalDestS sveSqdmlalSrcH1 sveSqdmlalSrcH2
    let abT := sveSqdmlalZ false true 32 128 sveSqdmlalDestS sveSqdmlalSrcH1 sveSqdmlalSrcH2
    let sb := sveSqdmlalZ true false 32 128 sveSqdmlalDestS sveSqdmlalSrcH1 sveSqdmlalSrcH2
    let st := sveSqdmlalZ true true 32 128 sveSqdmlalDestS sveSqdmlalSrcH1 sveSqdmlalSrcH2
    let db := sveSqdmlalZ false false 64 128 sveSqdmlalDestD sveSqdmlalSrcS1 sveSqdmlalSrcS2
    let dt := sveSqdmlalZ false true 64 128 sveSqdmlalDestD sveSqdmlalSrcS1 sveSqdmlalSrcS2
    let udb := sveSqdmlalZ true false 64 128 sveSqdmlalDestD sveSqdmlalSrcS1 sveSqdmlalSrcS2
    let udt := sveSqdmlalZ true true 64 128 sveSqdmlalDestD sveSqdmlalSrcS1 sveSqdmlalSrcS2
    ab.getLane 32 0 = 0xFFFFFFFF ∧ ab.getLane 32 1 = 0xFFFFFF9A ∧
    ab.getLane 32 2 = 0x7FFE0002 ∧ ab.getLane 32 3 = 0x7FFFFFFF ∧
    abT.getLane 32 0 = 0xFFFE0002 ∧ abT.getLane 32 1 = 0xFFFFFF9A ∧
    abT.getLane 32 2 = 0x80010000 ∧ abT.getLane 32 3 = 0x7FFE7FFF ∧
    sb.getLane 32 0 = 0x80000000 ∧ sb.getLane 32 1 = 0xFFFFFF9E ∧
    sb.getLane 32 2 = 0x8001FFFE ∧ sb.getLane 32 3 = 0x7FFE7FFF ∧
    st.getLane 32 0 = 0x80000000 ∧ st.getLane 32 1 = 0xFFFFFF9E ∧
    st.getLane 32 2 = 0x7FFF0000 ∧ st.getLane 32 3 = 0x7FFFFFFF ∧
    db.getLane 64 0 = 0xFFFFFFFFFFFFFFFF ∧ db.getLane 64 1 = 0x7FFFFFFFFFFFFFFF ∧
    dt.getLane 64 0 = 0xFFFFFFFE00000002 ∧ dt.getLane 64 1 = 0x180000000 ∧
    udb.getLane 64 0 = 0x8000000000000000 ∧ udb.getLane 64 1 = 0x8000000000000001 ∧
    udt.getLane 64 0 = 0x8000000000000000 ∧ udt.getLane 64 1 = 0xFFFFFFFE80000000 := by
  decide +kernel

/-! SVE2 signed saturating doubling multiply long SQDMULLB/SQDMULLT. -/

theorem sve_sqdmullb_s_encodes :
    encode (.vFp (.misc (.sveSqdmull false 32 (x 0) (x 1) (x 2)))) = 0x45826020 := by
  decide +kernel

theorem sve_sqdmullt_s_encodes :
    encode (.vFp (.misc (.sveSqdmull true 32 (x 0) (x 1) (x 2)))) = 0x45826420 := by
  decide +kernel

theorem sve_sqdmullb_h_encodes :
    encode (.vFp (.misc (.sveSqdmull false 16 (x 0) (x 1) (x 2)))) = 0x45426020 := by
  decide +kernel

theorem sve_sqdmullb_d_encodes :
    encode (.vFp (.misc (.sveSqdmull false 64 (x 0) (x 1) (x 2)))) = 0x45C26020 := by
  decide +kernel

theorem sve_sqdmullb_z5_encodes :
    encode (.vFp (.misc (.sveSqdmull false 32 (x 5) (x 10) (x 20)))) = 0x45946145 := by
  decide +kernel

theorem sve_sqdmullt_z5_encodes :
    encode (.vFp (.misc (.sveSqdmull true 64 (x 5) (x 10) (x 20)))) = 0x45D46545 := by
  decide +kernel

theorem sve_sqdmullb_roundtrip :
    decode? (encode (.vFp (.misc (.sveSqdmull false 32 (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.sveSqdmull false 32 (x 0) (x 1) (x 2)))) := by
  decide +kernel

theorem sve_sqdmullt_roundtrip :
    decode? (encode (.vFp (.misc (.sveSqdmull true 64 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveSqdmull true 64 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_sqdmull_semantics :
    let sb := sveSqdmullZ false 32 128 sveSqdmlalSrcH1 sveSqdmlalSrcH2
    let st := sveSqdmullZ true 32 128 sveSqdmlalSrcH1 sveSqdmlalSrcH2
    let db := sveSqdmullZ false 64 128 sveSqdmlalSrcS1 sveSqdmlalSrcS2
    let dt := sveSqdmullZ true 64 128 sveSqdmlalSrcS1 sveSqdmlalSrcS2
    sb.getLane 32 0 = 0x7FFFFFFF ∧ sb.getLane 32 1 = 0xFFFFFFFE ∧
    sb.getLane 32 2 = 0x7FFE0002 ∧ sb.getLane 32 3 = 0x18000 ∧
    st.getLane 32 0 = 0x7FFE0002 ∧ st.getLane 32 1 = 0xFFFFFFFE ∧
    st.getLane 32 2 = 0x80010000 ∧ st.getLane 32 3 = 0xFFFE8000 ∧
    db.getLane 64 0 = 0x7FFFFFFFFFFFFFFF ∧ db.getLane 64 1 = 0x7FFFFFFFFFFFFFFF ∧
    dt.getLane 64 0 = 0x7FFFFFFE00000002 ∧ dt.getLane 64 1 = 0x180000000 := by
  decide +kernel

/-! SVE non-temporal contiguous loads/stores LDNT1*/STNT1*. -/

theorem sve_ldnt1b_encodes :
    encode (.vFp (.misc (.sveContigNt false 8 (x 0) (x 0) 0))) = 0xA400E000 := by
  decide +kernel

theorem sve_ldnt1h_encodes :
    encode (.vFp (.misc (.sveContigNt false 16 (x 0) (x 0) 0))) = 0xA480E000 := by
  decide +kernel

theorem sve_ldnt1w_encodes :
    encode (.vFp (.misc (.sveContigNt false 32 (x 0) (x 0) 0))) = 0xA500E000 := by
  decide +kernel

theorem sve_ldnt1d_encodes :
    encode (.vFp (.misc (.sveContigNt false 64 (x 0) (x 0) 0))) = 0xA580E000 := by
  decide +kernel

theorem sve_stnt1b_encodes :
    encode (.vFp (.misc (.sveContigNt true 8 (x 0) (x 0) 0))) = 0xE410E000 := by
  decide +kernel

theorem sve_stnt1h_encodes :
    encode (.vFp (.misc (.sveContigNt true 16 (x 0) (x 0) 0))) = 0xE490E000 := by
  decide +kernel

theorem sve_stnt1w_encodes :
    encode (.vFp (.misc (.sveContigNt true 32 (x 0) (x 0) 0))) = 0xE510E000 := by
  decide +kernel

theorem sve_stnt1d_encodes :
    encode (.vFp (.misc (.sveContigNt true 64 (x 0) (x 0) 0))) = 0xE590E000 := by
  decide +kernel

theorem sve_ldnt1w_z5_encodes :
    encode (.vFp (.misc (.sveContigNt false 32 (x 5) (x 10) 3))) = 0xA500ED45 := by
  decide +kernel

theorem sve_stnt1d_z5_encodes :
    encode (.vFp (.misc (.sveContigNt true 64 (x 5) (x 10) 3))) = 0xE590ED45 := by
  decide +kernel

theorem sve_ldnt1b_imm_encodes :
    encode (.vFp (.misc (.sveContigNtOff false 8 (x 0) (x 0) 0 1))) = 0xA401E000 := by
  decide +kernel

theorem sve_stnt1b_imm_encodes :
    encode (.vFp (.misc (.sveContigNtOff true 8 (x 0) (x 0) 0 1))) = 0xE411E000 := by
  decide +kernel

theorem sve_ldnt1b_scalar_encodes :
    encode (.vFp (.misc (.sveContigNtScalar false 8 (x 0) (x 0) (x 0) 0))) = 0xA400C000 := by
  decide +kernel

theorem sve_stnt1b_scalar_encodes :
    encode (.vFp (.misc (.sveContigNtScalar true 8 (x 0) (x 0) (x 0) 0))) = 0xE4006000 := by
  decide +kernel

theorem sve_ldnt1_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigNt false 32 (x 5) (x 10) 3)))) =
      some (.vFp (.misc (.sveContigNt false 32 (x 5) (x 10) 3))) := by
  decide +kernel

theorem sve_stnt1_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigNt true 64 (x 5) (x 10) 3)))) =
      some (.vFp (.misc (.sveContigNt true 64 (x 5) (x 10) 3))) := by
  decide +kernel

theorem sve_ldnt1_imm_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigNtOff false 8 (x 4) (x 7) 2 1)))) =
      some (.vFp (.misc (.sveContigNtOff false 8 (x 4) (x 7) 2 1))) := by
  decide +kernel

theorem sve_stnt1_imm_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigNtOff true 16 (x 3) (x 9) 1 15)))) =
      some (.vFp (.misc (.sveContigNtOff true 16 (x 3) (x 9) 1 15))) := by
  decide +kernel

theorem sve_ldnt1_scalar_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigNtScalar false 32 (x 5) (x 9) (x 17) 3)))) =
      some (.vFp (.misc (.sveContigNtScalar false 32 (x 5) (x 9) (x 17) 3))) := by
  decide +kernel

theorem sve_stnt1_scalar_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigNtScalar true 64 (x 7) (x 10) (x 20) 4)))) =
      some (.vFp (.misc (.sveContigNtScalar true 64 (x 7) (x 10) (x 20) 4))) := by
  decide +kernel

theorem sve_ldnt1_load_and_store_semantics :
    let mem := Memory.zero.write64 0x1000 0x1122334455667788
    let pred := svePtrueMask 31 8 128
    let part := svePtrueMask 2 8 128
    let z := sveLoadContigZ mem 0x1000 pred 8 128
    let zp := sveLoadContigZ mem 0x1000 part 8 128
    let mem2 := sveStoreContigMem z Memory.zero 0x2000 pred 8 128
    z.getLane 8 0 = 0x88 ∧ z.getLane 8 1 = 0x77 ∧
    z.getLane 8 7 = 0x11 ∧
    zp.getLane 8 0 = 0x88 ∧ zp.getLane 8 1 = 0x77 ∧
    zp.getLane 8 2 = 0 ∧
    mem2.read64 0x2000 = 0x1122334455667788 := by
  decide +kernel

/-! SVE2 table lookup extend TBX. -/

theorem sve_tbx_b_encodes :
    encode (.vFp (.misc (.sveTbx 8 (x 0) (x 1) (x 2)))) = 0x05222C20 := by
  decide +kernel

theorem sve_tbx_h_encodes :
    encode (.vFp (.misc (.sveTbx 16 (x 0) (x 1) (x 2)))) = 0x05622C20 := by
  decide +kernel

theorem sve_tbx_s_encodes :
    encode (.vFp (.misc (.sveTbx 32 (x 0) (x 1) (x 2)))) = 0x05A22C20 := by
  decide +kernel

theorem sve_tbx_d_encodes :
    encode (.vFp (.misc (.sveTbx 64 (x 0) (x 1) (x 2)))) = 0x05E22C20 := by
  decide +kernel

theorem sve_tbx_z5_encodes :
    encode (.vFp (.misc (.sveTbx 32 (x 5) (x 10) (x 20)))) = 0x05B42D45 := by
  decide +kernel

theorem sve_tbx_b_roundtrip :
    decode? (encode (.vFp (.misc (.sveTbx 8 (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.sveTbx 8 (x 0) (x 1) (x 2)))) := by
  decide +kernel

theorem sve_tbx_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveTbx 32 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveTbx 32 (x 5) (x 10) (x 20)))) := by
  decide +kernel

def sveTbxDestB : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 0xA3A2A1A0).setLane 32 1 0xA7A6A5A4)
  let z := z.setLane 32 2 0xABAAA9A8
  z.setLane 32 3 0xAFAEADAC

def sveTbxTableB : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 0x13121110).setLane 32 1 0x17161514)
  let z := z.setLane 32 2 0x1B1A1918
  z.setLane 32 3 0x1F1E1D1C

def sveTbxIdxB : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 0x100F0100).setLane 32 1 0x0280FF20)
  let z := z.setLane 32 2 0x06050403
  z.setLane 32 3 0x0A090807

def sveTbxDestH : ZReg :=
  let z := ZReg.zero
  let z := (((z.setLane 16 0 0xA000).setLane 16 1 0xA001).setLane 16 2 0xA002).setLane 16 3 0xA003
  let z := (((z.setLane 16 4 0xA004).setLane 16 5 0xA005).setLane 16 6 0xA006).setLane 16 7 0xA007
  z

def sveTbxTableH : ZReg :=
  let z := ZReg.zero
  let z := (((z.setLane 16 0 0x1110).setLane 16 1 0x1312).setLane 16 2 0x1514).setLane 16 3 0x1716
  let z := (((z.setLane 16 4 0x1918).setLane 16 5 0x1B1A).setLane 16 6 0x1D1C).setLane 16 7 0x1F1E
  z

def sveTbxIdxH : ZReg :=
  let z := ZReg.zero
  let z := (((z.setLane 16 0 0).setLane 16 1 1).setLane 16 2 7).setLane 16 3 8
  let z := (((z.setLane 16 4 16).setLane 16 5 0xFFFF).setLane 16 6 0x8000).setLane 16 7 2
  z

theorem sve_tbx_semantics :
    let rb := sveTbxZ 8 128 sveTbxDestB sveTbxTableB sveTbxIdxB
    let rh := sveTbxZ 16 128 sveTbxDestH sveTbxTableH sveTbxIdxH
    rb.getLane 8 0 = 0x10 ∧ rb.getLane 8 1 = 0x11 ∧
    rb.getLane 8 2 = 0x1F ∧ rb.getLane 8 3 = 0xA3 ∧
    rb.getLane 8 4 = 0xA4 ∧ rb.getLane 8 5 = 0xA5 ∧
    rb.getLane 8 6 = 0xA6 ∧ rb.getLane 8 7 = 0x12 ∧
    rb.getLane 8 15 = 0x1A ∧
    rh.getLane 16 0 = 0x1110 ∧ rh.getLane 16 1 = 0x1312 ∧
    rh.getLane 16 2 = 0x1F1E ∧ rh.getLane 16 3 = 0xA003 ∧
    rh.getLane 16 4 = 0xA004 ∧ rh.getLane 16 5 = 0xA005 ∧
    rh.getLane 16 6 = 0xA006 ∧ rh.getLane 16 7 = 0x1514 := by
  decide +kernel

/-! SVE2 predicated sign/zero extend SXTB/SXTH/SXTW/UXTB/UXTH/UXTW. -/

theorem sve_sxtb_h_encodes :
    encode (.vFp (.misc (.sveExtend false 8 16 0 (x 0) (x 1)))) = 0x0450A020 := by
  decide +kernel

theorem sve_sxtb_s_encodes :
    encode (.vFp (.misc (.sveExtend false 8 32 0 (x 0) (x 1)))) = 0x0490A020 := by
  decide +kernel

theorem sve_sxtb_d_encodes :
    encode (.vFp (.misc (.sveExtend false 8 64 0 (x 0) (x 1)))) = 0x04D0A020 := by
  decide +kernel

theorem sve_uxtb_h_encodes :
    encode (.vFp (.misc (.sveExtend true 8 16 0 (x 0) (x 1)))) = 0x0451A020 := by
  decide +kernel

theorem sve_uxtb_s_encodes :
    encode (.vFp (.misc (.sveExtend true 8 32 0 (x 0) (x 1)))) = 0x0491A020 := by
  decide +kernel

theorem sve_uxtb_d_encodes :
    encode (.vFp (.misc (.sveExtend true 8 64 0 (x 0) (x 1)))) = 0x04D1A020 := by
  decide +kernel

theorem sve_sxth_s_encodes :
    encode (.vFp (.misc (.sveExtend false 16 32 0 (x 0) (x 1)))) = 0x0492A020 := by
  decide +kernel

theorem sve_sxth_d_encodes :
    encode (.vFp (.misc (.sveExtend false 16 64 0 (x 0) (x 1)))) = 0x04D2A020 := by
  decide +kernel

theorem sve_uxth_s_encodes :
    encode (.vFp (.misc (.sveExtend true 16 32 0 (x 0) (x 1)))) = 0x0493A020 := by
  decide +kernel

theorem sve_uxth_d_encodes :
    encode (.vFp (.misc (.sveExtend true 16 64 0 (x 0) (x 1)))) = 0x04D3A020 := by
  decide +kernel

theorem sve_sxtw_d_encodes :
    encode (.vFp (.misc (.sveExtend false 32 64 0 (x 0) (x 1)))) = 0x04D4A020 := by
  decide +kernel

theorem sve_uxtw_d_encodes :
    encode (.vFp (.misc (.sveExtend true 32 64 0 (x 0) (x 1)))) = 0x04D5A020 := by
  decide +kernel

theorem sve_sxtb_z5_encodes :
    encode (.vFp (.misc (.sveExtend false 8 16 3 (x 5) (x 10)))) = 0x0450AD45 := by
  decide +kernel

theorem sve_uxtb_z5_encodes :
    encode (.vFp (.misc (.sveExtend true 8 32 3 (x 5) (x 10)))) = 0x0491AD45 := by
  decide +kernel

theorem sve_sxtw_z5_encodes :
    encode (.vFp (.misc (.sveExtend false 32 64 3 (x 5) (x 10)))) = 0x04D4AD45 := by
  decide +kernel

theorem sve_uxth_z5_encodes :
    encode (.vFp (.misc (.sveExtend true 16 64 3 (x 5) (x 10)))) = 0x04D3AD45 := by
  decide +kernel

theorem sve_sxtb_roundtrip :
    decode? (encode (.vFp (.misc (.sveExtend false 8 32 0 (x 0) (x 1))))) =
      some (.vFp (.misc (.sveExtend false 8 32 0 (x 0) (x 1)))) := by
  decide +kernel

theorem sve_uxtb_roundtrip :
    decode? (encode (.vFp (.misc (.sveExtend true 8 16 3 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveExtend true 8 16 3 (x 5) (x 10)))) := by
  decide +kernel

theorem sve_sxtw_roundtrip :
    decode? (encode (.vFp (.misc (.sveExtend false 32 64 3 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveExtend false 32 64 3 (x 5) (x 10)))) := by
  decide +kernel

theorem sve_uxth_roundtrip :
    decode? (encode (.vFp (.misc (.sveExtend true 16 64 0 (x 2) (x 7))))) =
      some (.vFp (.misc (.sveExtend true 16 64 0 (x 2) (x 7)))) := by
  decide +kernel

def sveExtendDestS : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 0x11223344).setLane 32 1 0x55667788)
  let z := z.setLane 32 2 0xDEADBEEF
  z.setLane 32 3 0x01020304

def sveExtendSrcS : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 0x00000080).setLane 32 1 0x1234567F)
  let z := z.setLane 32 2 0xABCDEF01
  z.setLane 32 3 0x111111FF

def sveExtendDestD : ZReg :=
  let z := ZReg.zero
  let z := z.setLane 64 0 0x1111111111111111
  z.setLane 64 1 0x2222222222222222

def sveExtendSrcD : ZReg :=
  let z := ZReg.zero
  let z := z.setLane 64 0 0x8000800080008080
  z.setLane 64 1 0x1234567800000001

theorem sve_extend_semantics :
    let fullS := svePtrueMask 31 32 128
    let partS := svePtrueMask 2 32 128
    let fullD := svePtrueMask 31 64 128
    let partD := svePtrueMask 1 64 128
    let sbS := sveExtendZ false 8 32 128 fullS sveExtendDestS sveExtendSrcS
    let ubS := sveExtendZ true 8 32 128 fullS sveExtendDestS sveExtendSrcS
    let sbpS := sveExtendZ false 8 32 128 partS sveExtendDestS sveExtendSrcS
    let shS := sveExtendZ false 16 32 128 fullS sveExtendDestS sveExtendSrcS
    let uhS := sveExtendZ true 16 32 128 fullS sveExtendDestS sveExtendSrcS
    let sbD := sveExtendZ false 8 64 128 fullD sveExtendDestD sveExtendSrcD
    let ubD := sveExtendZ true 8 64 128 fullD sveExtendDestD sveExtendSrcD
    let shD := sveExtendZ false 16 64 128 fullD sveExtendDestD sveExtendSrcD
    let uhD := sveExtendZ true 16 64 128 fullD sveExtendDestD sveExtendSrcD
    let swD := sveExtendZ false 32 64 128 fullD sveExtendDestD sveExtendSrcD
    let uwD := sveExtendZ true 32 64 128 fullD sveExtendDestD sveExtendSrcD
    let swpD := sveExtendZ false 32 64 128 partD sveExtendDestD sveExtendSrcD
    sbS.getLane 32 0 = 0xFFFFFF80 ∧ sbS.getLane 32 1 = 0x7F ∧
    sbS.getLane 32 2 = 1 ∧ sbS.getLane 32 3 = 0xFFFFFFFF ∧
    ubS.getLane 32 0 = 0x80 ∧ ubS.getLane 32 1 = 0x7F ∧
    ubS.getLane 32 2 = 1 ∧ ubS.getLane 32 3 = 0xFF ∧
    sbpS.getLane 32 0 = 0xFFFFFF80 ∧ sbpS.getLane 32 1 = 0x7F ∧
    sbpS.getLane 32 2 = 0xDEADBEEF ∧ sbpS.getLane 32 3 = 0x01020304 ∧
    shS.getLane 32 0 = 0x80 ∧ shS.getLane 32 1 = 0x567F ∧
    shS.getLane 32 2 = 0xFFFFEF01 ∧ shS.getLane 32 3 = 0x11FF ∧
    uhS.getLane 32 0 = 0x80 ∧ uhS.getLane 32 1 = 0x567F ∧
    uhS.getLane 32 2 = 0xEF01 ∧ uhS.getLane 32 3 = 0x11FF ∧
    sbD.getLane 64 0 = 0xFFFFFFFFFFFFFF80 ∧ sbD.getLane 64 1 = 1 ∧
    ubD.getLane 64 0 = 0x80 ∧ ubD.getLane 64 1 = 1 ∧
    shD.getLane 64 0 = 0xFFFFFFFFFFFF8080 ∧ shD.getLane 64 1 = 1 ∧
    uhD.getLane 64 0 = 0x8080 ∧ uhD.getLane 64 1 = 1 ∧
    swD.getLane 64 0 = 0xFFFFFFFF80008080 ∧ swD.getLane 64 1 = 1 ∧
    uwD.getLane 64 0 = 0x80008080 ∧ uwD.getLane 64 1 = 1 ∧
    swpD.getLane 64 0 = 0xFFFFFFFF80008080 ∧
    swpD.getLane 64 1 = 0x2222222222222222 := by
  decide +kernel

/-! SVE predicate break BRKA/BRKB. -/

theorem sve_brka_encodes :
    encode (.vFp (.misc (.sveBrk true 0 1 2))) = 0x25104440 := by
  decide +kernel

theorem sve_brkb_encodes :
    encode (.vFp (.misc (.sveBrk false 0 1 2))) = 0x25904440 := by
  decide +kernel

theorem sve_brka_z5_encodes :
    encode (.vFp (.misc (.sveBrk true 5 3 10))) = 0x25104D45 := by
  decide +kernel

theorem sve_brkb_z5_encodes :
    encode (.vFp (.misc (.sveBrk false 5 3 10))) = 0x25904D45 := by
  decide +kernel

theorem sve_brka_roundtrip :
    decode? (encode (.vFp (.misc (.sveBrk true 0 1 2)))) =
      some (.vFp (.misc (.sveBrk true 0 1 2))) := by
  decide +kernel

theorem sve_brkb_roundtrip :
    decode? (encode (.vFp (.misc (.sveBrk false 5 3 10)))) =
      some (.vFp (.misc (.sveBrk false 5 3 10))) := by
  decide +kernel

theorem sve_brk_semantics :
    let full := svePtrueMask 31 8 128
    let p8 := svePtrueMask 8 8 128
    let pfx3 := svePtrueMask 3 8 128
    let sfx3 := full.bitAndNot pfx3
    let pfx2 := svePtrueMask 2 8 128
    let sfx2 := full.bitAndNot pfx2
    let a1 := sveBrkMask true 128 full p8
    let b1 := sveBrkMask false 128 full p8
    let a2 := sveBrkMask true 128 full sfx3
    let b2 := sveBrkMask false 128 full sfx3
    let a3 := sveBrkMask true 128 pfx2 sfx3
    let b3 := sveBrkMask false 128 pfx2 sfx3
    let a4 := sveBrkMask true 128 sfx2 sfx3
    let b4 := sveBrkMask false 128 sfx2 sfx3
    a1.getBit 0 = true ∧ a1.getBit 1 = false ∧
    b1.getBit 0 = false ∧ b1.getBit 7 = false ∧
    a2.getBit 0 = true ∧ a2.getBit 3 = true ∧ a2.getBit 4 = false ∧
    b2.getBit 2 = true ∧ b2.getBit 3 = false ∧ b2.getBit 4 = false ∧
    a3.getBit 0 = true ∧ a3.getBit 1 = true ∧ a3.getBit 2 = false ∧
    b3.getBit 0 = true ∧ b3.getBit 1 = true ∧ b3.getBit 2 = false ∧
    a4.getBit 0 = false ∧ a4.getBit 2 = true ∧ a4.getBit 3 = true ∧
    a4.getBit 4 = false ∧
    b4.getBit 0 = false ∧ b4.getBit 2 = true ∧ b4.getBit 3 = false ∧
    b4.getBit 4 = false := by
  decide +kernel

/-! SVE2 predicated immediate shifts LSL/LSR/ASR/SQSHL/UQSHL/SQSHLU. -/

theorem sve_pred_lsl_b_encodes :
    encode (.vFp (.misc (.svePredShift .lsl 8 0 (x 0) 3))) = 0x04038160 := by
  decide +kernel

theorem sve_pred_lsr_b_encodes :
    encode (.vFp (.misc (.svePredShift .lsr 8 0 (x 0) 3))) = 0x040181A0 := by
  decide +kernel

theorem sve_pred_asr_b_encodes :
    encode (.vFp (.misc (.svePredShift .asr 8 0 (x 0) 3))) = 0x040081A0 := by
  decide +kernel

theorem sve_pred_lsl_h_encodes :
    encode (.vFp (.misc (.svePredShift .lsl 16 0 (x 0) 3))) = 0x04038260 := by
  decide +kernel

theorem sve_pred_lsl_s_encodes :
    encode (.vFp (.misc (.svePredShift .lsl 32 0 (x 0) 3))) = 0x04438060 := by
  decide +kernel

theorem sve_pred_lsl_d_encodes :
    encode (.vFp (.misc (.svePredShift .lsl 64 0 (x 0) 3))) = 0x04838060 := by
  decide +kernel

theorem sve_pred_sqshl_s_encodes :
    encode (.vFp (.misc (.svePredShift .sqshl 32 0 (x 0) 3))) = 0x04468060 := by
  decide +kernel

theorem sve_pred_uqshl_s_encodes :
    encode (.vFp (.misc (.svePredShift .uqshl 32 0 (x 0) 3))) = 0x04478060 := by
  decide +kernel

theorem sve_pred_sqshlu_s_encodes :
    encode (.vFp (.misc (.svePredShift .sqshlu 32 0 (x 0) 3))) = 0x044F8060 := by
  decide +kernel

theorem sve_pred_uqshl_h_encodes :
    encode (.vFp (.misc (.svePredShift .uqshl 16 0 (x 0) 5))) = 0x040782A0 := by
  decide +kernel

theorem sve_pred_sqshl_d62_encodes :
    encode (.vFp (.misc (.svePredShift .sqshl 64 0 (x 0) 62))) = 0x04C683C0 := by
  decide +kernel

theorem sve_pred_sqshlu_d62_encodes :
    encode (.vFp (.misc (.svePredShift .sqshlu 64 0 (x 0) 62))) = 0x04CF83C0 := by
  decide +kernel

theorem sve_pred_sqshl_z5_encodes :
    encode (.vFp (.misc (.svePredShift .sqshl 32 3 (x 5) 7))) = 0x04468CE5 := by
  decide +kernel

theorem sve_pred_uqshl_z5_encodes :
    encode (.vFp (.misc (.svePredShift .uqshl 64 3 (x 5) 63))) = 0x04C78FE5 := by
  decide +kernel

theorem sve_pred_sqshlu_z5_encodes :
    encode (.vFp (.misc (.svePredShift .sqshlu 16 3 (x 5) 7))) = 0x040F8EE5 := by
  decide +kernel

theorem sve_pred_lsl_roundtrip :
    decode? (encode (.vFp (.misc (.svePredShift .lsl 32 0 (x 0) 3)))) =
      some (.vFp (.misc (.svePredShift .lsl 32 0 (x 0) 3))) := by
  decide +kernel

theorem sve_pred_lsr_roundtrip :
    decode? (encode (.vFp (.misc (.svePredShift .lsr 8 0 (x 0) 3)))) =
      some (.vFp (.misc (.svePredShift .lsr 8 0 (x 0) 3))) := by
  decide +kernel

theorem sve_pred_sqshl_roundtrip :
    decode? (encode (.vFp (.misc (.svePredShift .sqshl 64 3 (x 5) 63)))) =
      some (.vFp (.misc (.svePredShift .sqshl 64 3 (x 5) 63))) := by
  decide +kernel

theorem sve_pred_sqshlu_roundtrip :
    decode? (encode (.vFp (.misc (.svePredShift .sqshlu 32 3 (x 5) 7)))) =
      some (.vFp (.misc (.svePredShift .sqshlu 32 3 (x 5) 7))) := by
  decide +kernel

def svePredShiftSrcB : ZReg :=
  let z := ZReg.zero
  z.setLane 32 0 0xFF807F01

def svePredShiftSrcS : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 1).setLane 32 1 0x7FFFFFFF)
  let z := z.setLane 32 2 0x80000000
  z.setLane 32 3 0xFFFFFFFF

def svePredShiftSrcD : ZReg :=
  let z := ZReg.zero
  let z := z.setLane 64 0 0x4000000000000000
  z.setLane 64 1 0x8000000000000001

theorem sve_predshift_semantics :
    let fullB := svePtrueMask 31 8 128
    let fullS := svePtrueMask 31 32 128
    let partS := svePtrueMask 2 32 128
    let fullD := svePtrueMask 31 64 128
    let lb := svePredShiftZ .lsl 8 128 fullB svePredShiftSrcB 3
    let rb := svePredShiftZ .lsr 8 128 fullB svePredShiftSrcB 3
    let ab := svePredShiftZ .asr 8 128 fullB svePredShiftSrcB 3
    let ss := svePredShiftZ .sqshl 32 128 fullS svePredShiftSrcS 7
    let us := svePredShiftZ .uqshl 32 128 fullS svePredShiftSrcS 7
    let su := svePredShiftZ .sqshlu 32 128 fullS svePredShiftSrcS 7
    let sp := svePredShiftZ .lsl 32 128 partS svePredShiftSrcS 7
    let rrd := svePredShiftZ .lsr 64 128 fullD svePredShiftSrcD 33
    let ard := svePredShiftZ .asr 64 128 fullD svePredShiftSrcD 33
    lb.getLane 8 0 = 0x08 ∧ lb.getLane 8 1 = 0xF8 ∧
    lb.getLane 8 2 = 0 ∧ lb.getLane 8 3 = 0xF8 ∧
    rb.getLane 8 0 = 0 ∧ rb.getLane 8 1 = 0x0F ∧
    rb.getLane 8 2 = 0x10 ∧ rb.getLane 8 3 = 0x1F ∧
    ab.getLane 8 0 = 0 ∧ ab.getLane 8 1 = 0x0F ∧
    ab.getLane 8 2 = 0xF0 ∧ ab.getLane 8 3 = 0xFF ∧
    ss.getLane 32 0 = 0x80 ∧ ss.getLane 32 1 = 0x7FFFFFFF ∧
    ss.getLane 32 2 = 0x80000000 ∧ ss.getLane 32 3 = 0xFFFFFF80 ∧
    us.getLane 32 0 = 0x80 ∧ us.getLane 32 1 = 0xFFFFFFFF ∧
    us.getLane 32 2 = 0xFFFFFFFF ∧ us.getLane 32 3 = 0xFFFFFFFF ∧
    su.getLane 32 0 = 0x80 ∧ su.getLane 32 1 = 0xFFFFFFFF ∧
    su.getLane 32 2 = 0 ∧ su.getLane 32 3 = 0 ∧
    sp.getLane 32 0 = 0x80 ∧ sp.getLane 32 1 = 0xFFFFFF80 ∧
    sp.getLane 32 2 = 0x80000000 ∧ sp.getLane 32 3 = 0xFFFFFFFF ∧
    rrd.getLane 64 0 = 0x20000000 ∧ rrd.getLane 64 1 = 0x40000000 ∧
    ard.getLane 64 0 = 0x20000000 ∧
    ard.getLane 64 1 = 0xFFFFFFFFC0000000 := by
  decide +kernel

/-! SVE2 predicated variable saturating shifts SQSHL/UQSHL. -/

theorem sve_sqshl_b_encodes :
    encode (.vFp (.misc (.sveQshl false 8 0 (x 0) (x 1)))) = 0x44088020 := by
  decide +kernel

theorem sve_sqshl_h_encodes :
    encode (.vFp (.misc (.sveQshl false 16 0 (x 0) (x 1)))) = 0x44488020 := by
  decide +kernel

theorem sve_sqshl_s_encodes :
    encode (.vFp (.misc (.sveQshl false 32 0 (x 0) (x 1)))) = 0x44888020 := by
  decide +kernel

theorem sve_sqshl_d_encodes :
    encode (.vFp (.misc (.sveQshl false 64 0 (x 0) (x 1)))) = 0x44C88020 := by
  decide +kernel

theorem sve_uqshl_b_encodes :
    encode (.vFp (.misc (.sveQshl true 8 0 (x 0) (x 1)))) = 0x44098020 := by
  decide +kernel

theorem sve_uqshl_h_encodes :
    encode (.vFp (.misc (.sveQshl true 16 0 (x 0) (x 1)))) = 0x44498020 := by
  decide +kernel

theorem sve_uqshl_s_encodes :
    encode (.vFp (.misc (.sveQshl true 32 0 (x 0) (x 1)))) = 0x44898020 := by
  decide +kernel

theorem sve_uqshl_d_encodes :
    encode (.vFp (.misc (.sveQshl true 64 0 (x 0) (x 1)))) = 0x44C98020 := by
  decide +kernel

theorem sve_sqshl_z5_encodes :
    encode (.vFp (.misc (.sveQshl false 32 3 (x 5) (x 10)))) = 0x44888D45 := by
  decide +kernel

theorem sve_uqshl_z5_encodes :
    encode (.vFp (.misc (.sveQshl true 64 3 (x 5) (x 10)))) = 0x44C98D45 := by
  decide +kernel

theorem sve_sqshl_roundtrip :
    decode? (encode (.vFp (.misc (.sveQshl false 32 0 (x 0) (x 1))))) =
      some (.vFp (.misc (.sveQshl false 32 0 (x 0) (x 1)))) := by
  decide +kernel

theorem sve_uqshl_roundtrip :
    decode? (encode (.vFp (.misc (.sveQshl true 64 3 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveQshl true 64 3 (x 5) (x 10)))) := by
  decide +kernel

def sveQshlSrcS : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 1).setLane 32 1 0x7FFFFFFF)
  let z := z.setLane 32 2 0x80000000
  z.setLane 32 3 0xFFFFFFFF

def sveQshlShiftS : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 3).setLane 32 1 31)
  let z := z.setLane 32 2 0xFFFFFFFF
  z.setLane 32 3 0xFFFFFFDF

def sveQshlSrcD : ZReg :=
  let z := ZReg.zero
  let z := z.setLane 64 0 0x4000000000000000
  z.setLane 64 1 0x8000000000000001

def sveQshlShiftD : ZReg :=
  let z := ZReg.zero
  let z := z.setLane 64 0 3
  z.setLane 64 1 0xFFFFFFFFFFFFFFFF

theorem sve_qshl_semantics :
    let fullS := svePtrueMask 31 32 128
    let partS := svePtrueMask 2 32 128
    let fullD := svePtrueMask 31 64 128
    let sqs := sveQshlZ false 32 128 fullS sveQshlSrcS sveQshlShiftS
    let uqs := sveQshlZ true 32 128 fullS sveQshlSrcS sveQshlShiftS
    let sqp := sveQshlZ false 32 128 partS sveQshlSrcS sveQshlShiftS
    let uqp := sveQshlZ true 32 128 partS sveQshlSrcS sveQshlShiftS
    let sqd := sveQshlZ false 64 128 fullD sveQshlSrcD sveQshlShiftD
    let uqd := sveQshlZ true 64 128 fullD sveQshlSrcD sveQshlShiftD
    sqs.getLane 32 0 = 8 ∧ sqs.getLane 32 1 = 0x7FFFFFFF ∧
    sqs.getLane 32 2 = 0xC0000000 ∧ sqs.getLane 32 3 = 0xFFFFFFFF ∧
    uqs.getLane 32 0 = 8 ∧ uqs.getLane 32 1 = 0xFFFFFFFF ∧
    uqs.getLane 32 2 = 0x40000000 ∧ uqs.getLane 32 3 = 0 ∧
    sqp.getLane 32 0 = 8 ∧ sqp.getLane 32 1 = 0x7FFFFFFF ∧
    sqp.getLane 32 2 = 0x80000000 ∧ sqp.getLane 32 3 = 0xFFFFFFFF ∧
    uqp.getLane 32 0 = 8 ∧ uqp.getLane 32 1 = 0xFFFFFFFF ∧
    uqp.getLane 32 2 = 0x80000000 ∧ uqp.getLane 32 3 = 0xFFFFFFFF ∧
    sqd.getLane 64 0 = 0x7FFFFFFFFFFFFFFF ∧
    sqd.getLane 64 1 = 0xC000000000000000 ∧
    uqd.getLane 64 0 = 0xFFFFFFFFFFFFFFFF ∧
    uqd.getLane 64 1 = 0x4000000000000000 := by
  decide +kernel

/-! SVE2 predicated variable rounding saturating shifts SQRSHL/UQRSHL. -/

theorem sve_sqrshl_b_encodes :
    encode (.vFp (.misc (.sveQrshl false 8 0 (x 0) (x 1)))) = 0x440A8020 := by
  decide +kernel

theorem sve_sqrshl_h_encodes :
    encode (.vFp (.misc (.sveQrshl false 16 0 (x 0) (x 1)))) = 0x444A8020 := by
  decide +kernel

theorem sve_sqrshl_s_encodes :
    encode (.vFp (.misc (.sveQrshl false 32 0 (x 0) (x 1)))) = 0x448A8020 := by
  decide +kernel

theorem sve_sqrshl_d_encodes :
    encode (.vFp (.misc (.sveQrshl false 64 0 (x 0) (x 1)))) = 0x44CA8020 := by
  decide +kernel

theorem sve_uqrshl_b_encodes :
    encode (.vFp (.misc (.sveQrshl true 8 0 (x 0) (x 1)))) = 0x440B8020 := by
  decide +kernel

theorem sve_uqrshl_h_encodes :
    encode (.vFp (.misc (.sveQrshl true 16 0 (x 0) (x 1)))) = 0x444B8020 := by
  decide +kernel

theorem sve_uqrshl_s_encodes :
    encode (.vFp (.misc (.sveQrshl true 32 0 (x 0) (x 1)))) = 0x448B8020 := by
  decide +kernel

theorem sve_uqrshl_d_encodes :
    encode (.vFp (.misc (.sveQrshl true 64 0 (x 0) (x 1)))) = 0x44CB8020 := by
  decide +kernel

theorem sve_sqrshl_z5_encodes :
    encode (.vFp (.misc (.sveQrshl false 32 3 (x 5) (x 10)))) = 0x448A8D45 := by
  decide +kernel

theorem sve_uqrshl_z5_encodes :
    encode (.vFp (.misc (.sveQrshl true 64 3 (x 5) (x 10)))) = 0x44CB8D45 := by
  decide +kernel

theorem sve_sqrshl_roundtrip :
    decode? (encode (.vFp (.misc (.sveQrshl false 32 0 (x 0) (x 1))))) =
      some (.vFp (.misc (.sveQrshl false 32 0 (x 0) (x 1)))) := by
  decide +kernel

theorem sve_uqrshl_roundtrip :
    decode? (encode (.vFp (.misc (.sveQrshl true 64 3 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveQrshl true 64 3 (x 5) (x 10)))) := by
  decide +kernel

theorem sve_qrshl_semantics :
    let full := svePtrueMask 31 32 128
    let part := svePtrueMask 2 32 128
    let sq := sveQrshlZ false 32 128 full sveQshlSrcS sveQshlShiftS
    let uq := sveQrshlZ true 32 128 full sveQshlSrcS sveQshlShiftS
    let sqp := sveQrshlZ false 32 128 part sveQshlSrcS sveQshlShiftS
    let uqp := sveQrshlZ true 32 128 part sveQshlSrcS sveQshlShiftS
    sq.getLane 32 0 = 8 ∧ sq.getLane 32 1 = 0x7FFFFFFF ∧
    sq.getLane 32 2 = 0xC0000000 ∧ sq.getLane 32 3 = 0 ∧
    uq.getLane 32 0 = 8 ∧ uq.getLane 32 1 = 0xFFFFFFFF ∧
    uq.getLane 32 2 = 0x40000000 ∧ uq.getLane 32 3 = 0 ∧
    sqp.getLane 32 0 = 8 ∧ sqp.getLane 32 1 = 0x7FFFFFFF ∧
    sqp.getLane 32 2 = 0x80000000 ∧ sqp.getLane 32 3 = 0xFFFFFFFF ∧
    uqp.getLane 32 0 = 8 ∧ uqp.getLane 32 1 = 0xFFFFFFFF ∧
    uqp.getLane 32 2 = 0x80000000 ∧ uqp.getLane 32 3 = 0xFFFFFFFF := by
  decide +kernel

theorem sve_qrshl_rounding_ties :
    sveQrshlLane false 32 1 0xFFFFFFFF = 1 ∧
    sveQrshlLane false 32 3 0xFFFFFFFF = 2 ∧
    sveQrshlLane false 32 0xFFFFFFFD 0xFFFFFFFF = 0xFFFFFFFF ∧
    sveQrshlLane true 32 3 0xFFFFFFFF = 2 ∧
    sveQrshlLane true 32 0xFFFFFFFF 0xFFFFFFE0 = 1 := by
  decide +kernel

/-! SVE2 saturating narrow right shifts SQSHRNB/T, SQRSHRNB/T, UQSHRNB/T, UQRSHRNB/T. -/

theorem sve_sqshrnb_b_encodes :
    encode (.vFp (.misc (.sveSatNarrowShift false false false 8 (x 0) (x 1) 3))) =
      0x452D2020 := by
  decide +kernel

theorem sve_sqshrnt_b_encodes :
    encode (.vFp (.misc (.sveSatNarrowShift false false true 8 (x 0) (x 1) 3))) =
      0x452D2420 := by
  decide +kernel

theorem sve_sqrshrnb_b_encodes :
    encode (.vFp (.misc (.sveSatNarrowShift false true false 8 (x 0) (x 1) 3))) =
      0x452D2820 := by
  decide +kernel

theorem sve_sqrshrnt_b_encodes :
    encode (.vFp (.misc (.sveSatNarrowShift false true true 8 (x 0) (x 1) 3))) =
      0x452D2C20 := by
  decide +kernel

theorem sve_uqshrnb_b_encodes :
    encode (.vFp (.misc (.sveSatNarrowShift true false false 8 (x 0) (x 1) 3))) =
      0x452D3020 := by
  decide +kernel

theorem sve_uqshrnt_b_encodes :
    encode (.vFp (.misc (.sveSatNarrowShift true false true 8 (x 0) (x 1) 3))) =
      0x452D3420 := by
  decide +kernel

theorem sve_uqrshrnb_b_encodes :
    encode (.vFp (.misc (.sveSatNarrowShift true true false 8 (x 0) (x 1) 3))) =
      0x452D3820 := by
  decide +kernel

theorem sve_uqrshrnt_b_encodes :
    encode (.vFp (.misc (.sveSatNarrowShift true true true 8 (x 0) (x 1) 3))) =
      0x452D3C20 := by
  decide +kernel

theorem sve_sqshrnb_h_encodes :
    encode (.vFp (.misc (.sveSatNarrowShift false false false 16 (x 0) (x 1) 5))) =
      0x453B2020 := by
  decide +kernel

theorem sve_sqshrnb_s_encodes :
    encode (.vFp (.misc (.sveSatNarrowShift false false false 32 (x 0) (x 1) 7))) =
      0x45792020 := by
  decide +kernel

theorem sve_sqshrnb_roundtrip :
    decode? (encode (.vFp (.misc (.sveSatNarrowShift false false false 8 (x 0) (x 1) 3)))) =
      some (.vFp (.misc (.sveSatNarrowShift false false false 8 (x 0) (x 1) 3))) := by
  decide +kernel

theorem sve_uqrshrnt_roundtrip :
    decode? (encode (.vFp (.misc (.sveSatNarrowShift true true true 16 (x 2) (x 5) 5)))) =
      some (.vFp (.misc (.sveSatNarrowShift true true true 16 (x 2) (x 5) 5))) := by
  decide +kernel

def sveSatNarrowDestB : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 0xA3A2A1A0).setLane 32 1 0xA7A6A5A4)
  let z := z.setLane 32 2 0xABAAA9A8
  z.setLane 32 3 0xAFAEADAC

def sveSatNarrowSrcH : ZReg :=
  let z := ZReg.zero
  let z := (((z.setLane 16 0 0x8000).setLane 16 1 0x7FFF).setLane 16 2 0x00FF).setLane 16 3 0xFF00
  let z := (((z.setLane 16 4 0x0100).setLane 16 5 0x7F80).setLane 16 6 0x807F).setLane 16 7 0x0001
  z

def sveSatNarrowDestS : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 0xA3A2A1A0).setLane 32 1 0xA7A6A5A4)
  let z := z.setLane 32 2 0xABAAA9A8
  z.setLane 32 3 0xAFAEADAC

def sveSatNarrowSrcD : ZReg :=
  let z := ZReg.zero
  let z := z.setLane 64 0 0x8000000000000000
  z.setLane 64 1 0x7FFFFFFFFFFFFFFF

theorem sve_satnarrow_semantics :
    let qb := sveSatNarrowShiftZ false false false 8 128 sveSatNarrowDestB sveSatNarrowSrcH 3
    let tb := sveSatNarrowShiftZ false false true 8 128 sveSatNarrowDestB sveSatNarrowSrcH 3
    let rqb := sveSatNarrowShiftZ false true false 8 128 sveSatNarrowDestB sveSatNarrowSrcH 3
    let rtb := sveSatNarrowShiftZ false true true 8 128 sveSatNarrowDestB sveSatNarrowSrcH 3
    let uqb := sveSatNarrowShiftZ true false false 8 128 sveSatNarrowDestB sveSatNarrowSrcH 3
    let utb := sveSatNarrowShiftZ true false true 8 128 sveSatNarrowDestB sveSatNarrowSrcH 3
    let urqb := sveSatNarrowShiftZ true true false 8 128 sveSatNarrowDestB sveSatNarrowSrcH 3
    let urtb := sveSatNarrowShiftZ true true true 8 128 sveSatNarrowDestB sveSatNarrowSrcH 3
    let qs := sveSatNarrowShiftZ false false false 32 128 sveSatNarrowDestS sveSatNarrowSrcD 7
    let uts := sveSatNarrowShiftZ true true true 32 128 sveSatNarrowDestS sveSatNarrowSrcD 7
    qb.getLane 8 0 = 0x80 ∧ qb.getLane 8 1 = 0 ∧
    qb.getLane 8 2 = 0x7F ∧ qb.getLane 8 4 = 0x1F ∧
    qb.getLane 8 6 = 0xE0 ∧ qb.getLane 8 12 = 0x80 ∧
    tb.getLane 8 0 = 0xA0 ∧ tb.getLane 8 1 = 0x80 ∧
    tb.getLane 8 3 = 0x7F ∧ tb.getLane 8 5 = 0x1F ∧
    rqb.getLane 8 4 = 0x20 ∧ rqb.getLane 8 2 = 0x7F ∧
    rtb.getLane 8 5 = 0x20 ∧ rtb.getLane 8 1 = 0x80 ∧
    uqb.getLane 8 0 = 0xFF ∧ uqb.getLane 8 4 = 0x1F ∧
    utb.getLane 8 0 = 0xA0 ∧ utb.getLane 8 1 = 0xFF ∧
    utb.getLane 8 5 = 0x1F ∧
    urqb.getLane 8 4 = 0x20 ∧ urqb.getLane 8 0 = 0xFF ∧
    urtb.getLane 8 5 = 0x20 ∧ urtb.getLane 8 1 = 0xFF ∧
    qs.getLane 8 3 = 0x80 ∧ qs.getLane 8 0 = 0 ∧
    qs.getLane 8 11 = 0x7F ∧ qs.getLane 8 8 = 0xFF ∧
    uts.getLane 8 0 = 0xA0 ∧ uts.getLane 8 1 = 0xA1 ∧
    uts.getLane 8 4 = 0xFF ∧ uts.getLane 8 8 = 0xA8 ∧
    uts.getLane 8 12 = 0xFF := by
  decide +kernel

/-! SVE2 non-saturating narrowing shifts SHRNB/T and RSHRNB/T for H<-S. -/

theorem sve_shrnb_h_encodes :
    encode (.vFp (.misc (.sveNarrowShift false false 16 (x 0) (x 1) 5))) =
      0x453B1020 := by
  decide +kernel

theorem sve_shrnt_h_encodes :
    encode (.vFp (.misc (.sveNarrowShift false true 16 (x 0) (x 1) 5))) =
      0x453B1420 := by
  decide +kernel

theorem sve_rshrnb_h_encodes :
    encode (.vFp (.misc (.sveNarrowShift true false 16 (x 0) (x 1) 5))) =
      0x453B1820 := by
  decide +kernel

theorem sve_rshrnt_h_encodes :
    encode (.vFp (.misc (.sveNarrowShift true true 16 (x 0) (x 1) 5))) =
      0x453B1C20 := by
  decide +kernel

theorem sve_shrnb_h16_encodes :
    encode (.vFp (.misc (.sveNarrowShift false false 16 (x 0) (x 1) 16))) =
      0x45301020 := by
  decide +kernel

theorem sve_rshrnt_z5_h_encodes :
    encode (.vFp (.misc (.sveNarrowShift true true 16 (x 5) (x 10) 7))) =
      0x45391D45 := by
  decide +kernel

theorem sve_shrnb_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveNarrowShift false false 16 (x 0) (x 1) 5)))) =
      some (.vFp (.misc (.sveNarrowShift false false 16 (x 0) (x 1) 5))) := by
  decide +kernel

theorem sve_rshrnt_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveNarrowShift true true 16 (x 5) (x 10) 7)))) =
      some (.vFp (.misc (.sveNarrowShift true true 16 (x 5) (x 10) 7))) := by
  decide +kernel

def sve60DestH : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 0xA3A2A1A0).setLane 32 1 0xA7A6A5A4)
  let z := z.setLane 32 2 0xABAAA9A8
  z.setLane 32 3 0xAFAEADAC

def sve60SrcS : ZReg :=
  let z := ZReg.zero
  let z := ((z.setLane 32 0 0x80007FFF).setLane 32 1 0x12345678)
  let z := z.setLane 32 2 0xFFFF0001
  z.setLane 32 3 0x0001FFFE

theorem sve_narrow_shift_h_semantics :
    let sb := sveNarrowShiftZ false false 16 128 sve60DestH sve60SrcS 5
    let st := sveNarrowShiftZ false true 16 128 sve60DestH sve60SrcS 5
    let rb := sveNarrowShiftZ true false 16 128 sve60DestH sve60SrcS 5
    let rt := sveNarrowShiftZ true true 16 128 sve60DestH sve60SrcS 5
    let st16 := sveNarrowShiftZ false true 16 128 sve60DestH sve60SrcS 16
    sb.getLane 8 0 = 0xFF ∧ sb.getLane 8 1 = 0x03 ∧
    sb.getLane 8 2 = 0 ∧ sb.getLane 8 4 = 0xB3 ∧ sb.getLane 8 5 = 0xA2 ∧
    sb.getLane 8 8 = 0 ∧ sb.getLane 8 9 = 0xF8 ∧
    st.getLane 8 0 = 0xA0 ∧ st.getLane 8 1 = 0xA1 ∧
    st.getLane 8 2 = 0xFF ∧ st.getLane 8 3 = 0x03 ∧
    st.getLane 8 6 = 0xB3 ∧ st.getLane 8 7 = 0xA2 ∧
    rb.getLane 8 0 = 0 ∧ rb.getLane 8 1 = 0x04 ∧
    rb.getLane 8 4 = 0xB4 ∧ rb.getLane 8 5 = 0xA2 ∧
    rb.getLane 8 12 = 0 ∧ rb.getLane 8 13 = 0x10 ∧
    rt.getLane 8 0 = 0xA0 ∧ rt.getLane 8 1 = 0xA1 ∧
    rt.getLane 8 2 = 0 ∧ rt.getLane 8 3 = 0x04 ∧
    rt.getLane 8 6 = 0xB4 ∧ rt.getLane 8 7 = 0xA2 ∧
    st16.getLane 8 0 = 0xA0 ∧ st16.getLane 8 1 = 0xA1 ∧
    st16.getLane 8 2 = 0 ∧ st16.getLane 8 3 = 0x80 ∧
    st16.getLane 8 6 = 0x34 ∧ st16.getLane 8 7 = 0x12 := by
  decide +kernel

/-! SVE2 signed-to-unsigned saturating narrow right shifts SQSHRUNB/T, SQRSHRUNB/T. -/

theorem sve_sqshrunb_b_encodes :
    encode (.vFp (.misc (.sveSqshrun false false 8 (x 0) (x 1) 3))) =
      0x452D0020 := by
  decide +kernel

theorem sve_sqshrunt_b_encodes :
    encode (.vFp (.misc (.sveSqshrun false true 8 (x 0) (x 1) 3))) =
      0x452D0420 := by
  decide +kernel

theorem sve_sqrshrunb_b_encodes :
    encode (.vFp (.misc (.sveSqshrun true false 8 (x 0) (x 1) 3))) =
      0x452D0820 := by
  decide +kernel

theorem sve_sqrshrunt_b_encodes :
    encode (.vFp (.misc (.sveSqshrun true true 8 (x 0) (x 1) 3))) =
      0x452D0C20 := by
  decide +kernel

theorem sve_sqshrunb_h_encodes :
    encode (.vFp (.misc (.sveSqshrun false false 16 (x 0) (x 1) 5))) =
      0x453B0020 := by
  decide +kernel

theorem sve_sqshrunb_s_encodes :
    encode (.vFp (.misc (.sveSqshrun false false 32 (x 0) (x 1) 7))) =
      0x45790020 := by
  decide +kernel

theorem sve_sqrshrunb_z5_encodes :
    encode (.vFp (.misc (.sveSqshrun true false 16 (x 5) (x 10) 7))) =
      0x45390945 := by
  decide +kernel

theorem sve_sqshrunb_roundtrip :
    decode? (encode (.vFp (.misc (.sveSqshrun false false 8 (x 0) (x 1) 3)))) =
      some (.vFp (.misc (.sveSqshrun false false 8 (x 0) (x 1) 3))) := by
  decide +kernel

theorem sve_sqrshrunt_roundtrip :
    decode? (encode (.vFp (.misc (.sveSqshrun true true 16 (x 2) (x 5) 5)))) =
      some (.vFp (.misc (.sveSqshrun true true 16 (x 2) (x 5) 5))) := by
  decide +kernel

theorem sve_sqshrun_semantics :
    let sb := sveSqshrunZ false false 8 128 sveSatNarrowDestB sveSatNarrowSrcH 3
    let st := sveSqshrunZ false true 8 128 sveSatNarrowDestB sveSatNarrowSrcH 3
    let rb := sveSqshrunZ true false 8 128 sveSatNarrowDestB sveSatNarrowSrcH 3
    let rt := sveSqshrunZ true true 8 128 sveSatNarrowDestB sveSatNarrowSrcH 3
    let sbs := sveSqshrunZ false false 32 128 sveSatNarrowDestS sveSatNarrowSrcD 7
    let sts := sveSqshrunZ false true 32 128 sveSatNarrowDestS sveSatNarrowSrcD 7
    sb.getLane 8 0 = 0 ∧ sb.getLane 8 2 = 0xFF ∧
    sb.getLane 8 3 = 0 ∧ sb.getLane 8 4 = 0x1F ∧
    sb.getLane 8 6 = 0 ∧ sb.getLane 8 8 = 0x20 ∧
    sb.getLane 8 10 = 0xFF ∧ sb.getLane 8 12 = 0 ∧
    st.getLane 8 0 = 0xA0 ∧ st.getLane 8 1 = 0 ∧
    st.getLane 8 2 = 0xA2 ∧ st.getLane 8 3 = 0xFF ∧
    st.getLane 8 5 = 0x1F ∧ st.getLane 8 9 = 0x20 ∧
    st.getLane 8 11 = 0xFF ∧
    rb.getLane 8 4 = 0x20 ∧ rb.getLane 8 6 = 0 ∧
    rb.getLane 8 10 = 0xFF ∧ rb.getLane 8 12 = 0 ∧
    rt.getLane 8 0 = 0xA0 ∧ rt.getLane 8 5 = 0x20 ∧
    rt.getLane 8 11 = 0xFF ∧ rt.getLane 8 12 = 0xAC ∧
    sbs.getLane 8 0 = 0 ∧ sbs.getLane 8 3 = 0 ∧
    sbs.getLane 8 8 = 0xFF ∧ sbs.getLane 8 11 = 0xFF ∧
    sts.getLane 8 0 = 0xA0 ∧ sts.getLane 8 3 = 0xA3 ∧
    sts.getLane 8 4 = 0 ∧ sts.getLane 8 7 = 0 ∧
    sts.getLane 8 8 = 0xA8 ∧ sts.getLane 8 12 = 0xFF ∧
    sts.getLane 8 15 = 0xFF := by
  decide +kernel

/-! SVE predicate permutation ZIP1/2, UZP1/2, TRN1/2 and REV. -/

theorem sve_pred_zip1_b_encodes :
    encode (.vFp (.misc (.svePredPerm .zip1 8 0 1 2))) = 0x05224020 := by
  decide +kernel

theorem sve_pred_zip2_b_encodes :
    encode (.vFp (.misc (.svePredPerm .zip2 8 0 1 2))) = 0x05224420 := by
  decide +kernel

theorem sve_pred_uzp1_h_encodes :
    encode (.vFp (.misc (.svePredPerm .uzp1 16 0 1 2))) = 0x05624820 := by
  decide +kernel

theorem sve_pred_uzp2_s_encodes :
    encode (.vFp (.misc (.svePredPerm .uzp2 32 0 1 2))) = 0x05A24C20 := by
  decide +kernel

theorem sve_pred_trn1_d_encodes :
    encode (.vFp (.misc (.svePredPerm .trn1 64 0 1 2))) = 0x05E25020 := by
  decide +kernel

theorem sve_pred_trn2_b_encodes :
    encode (.vFp (.misc (.svePredPerm .trn2 8 0 1 2))) = 0x05225420 := by
  decide +kernel

theorem sve_pred_zip1_p15_encodes :
    encode (.vFp (.misc (.svePredPerm .zip1 8 15 15 15))) = 0x052F41EF := by
  decide +kernel

theorem sve_pred_zip1_p5_p10_p12_encodes :
    encode (.vFp (.misc (.svePredPerm .zip1 8 5 10 12))) = 0x052C4145 := by
  decide +kernel

theorem sve_pred_rev_b_encodes :
    encode (.vFp (.misc (.svePredRev 8 0 1))) = 0x05344020 := by
  decide +kernel

theorem sve_pred_rev_d_encodes :
    encode (.vFp (.misc (.svePredRev 64 0 1))) = 0x05F44020 := by
  decide +kernel

theorem sve_pred_rev_p15_encodes :
    encode (.vFp (.misc (.svePredRev 64 15 15))) = 0x05F441EF := by
  decide +kernel

theorem sve_pred_rev_p5_p10_encodes :
    encode (.vFp (.misc (.svePredRev 16 5 10))) = 0x05744145 := by
  decide +kernel

theorem sve_pred_zip1_roundtrip :
    decode? (encode (.vFp (.misc (.svePredPerm .zip1 8 0 1 2)))) =
      some (.vFp (.misc (.svePredPerm .zip1 8 0 1 2))) := by
  decide +kernel

theorem sve_pred_zip2_roundtrip :
    decode? (encode (.vFp (.misc (.svePredPerm .zip2 16 5 10 12)))) =
      some (.vFp (.misc (.svePredPerm .zip2 16 5 10 12))) := by
  decide +kernel

theorem sve_pred_uzp1_roundtrip :
    decode? (encode (.vFp (.misc (.svePredPerm .uzp1 32 5 10 12)))) =
      some (.vFp (.misc (.svePredPerm .uzp1 32 5 10 12))) := by
  decide +kernel

theorem sve_pred_uzp2_roundtrip :
    decode? (encode (.vFp (.misc (.svePredPerm .uzp2 64 5 10 12)))) =
      some (.vFp (.misc (.svePredPerm .uzp2 64 5 10 12))) := by
  decide +kernel

theorem sve_pred_trn1_roundtrip :
    decode? (encode (.vFp (.misc (.svePredPerm .trn1 8 15 15 15)))) =
      some (.vFp (.misc (.svePredPerm .trn1 8 15 15 15))) := by
  decide +kernel

theorem sve_pred_trn2_roundtrip :
    decode? (encode (.vFp (.misc (.svePredPerm .trn2 16 5 10 12)))) =
      some (.vFp (.misc (.svePredPerm .trn2 16 5 10 12))) := by
  decide +kernel

theorem sve_pred_rev_roundtrip :
    decode? (encode (.vFp (.misc (.svePredRev 32 5 10)))) =
      some (.vFp (.misc (.svePredRev 32 5 10))) := by
  decide +kernel

def svePredPermP1 : PReg :=
  { PReg.zero with w0 := (0x79FF : UInt64) }

def svePredPermP2 : PReg :=
  { PReg.zero with w0 := (0x1FC0 : UInt64) }

def svePredPermWideP1 : PReg :=
  { PReg.zero with
    w0 := (0x0123456789ABCDEF : UInt64)
    w1 := (0xFEDCBA9876543210 : UInt64) }

def svePredPermWideP2 : PReg :=
  { PReg.zero with
    w0 := (0x1111222233334444 : UInt64)
    w1 := (0x5555666677778888 : UInt64) }

theorem sve_pred_perm_semantics :
    (svePredPermute .zip1 8 128 svePredPermP1 svePredPermP2).w0 = 0xF555 ∧
    (svePredPermute .zip1 16 128 svePredPermP1 svePredPermP2).w0 = 0xF333 ∧
    (svePredPermute .zip1 32 128 svePredPermP1 svePredPermP2).w0 = 0xCF0F ∧
    (svePredPermute .zip1 64 128 svePredPermP1 svePredPermP2).w0 = 0xC0FF ∧
    (svePredPermute .zip2 8 128 svePredPermP1 svePredPermP2).w0 = 0x17EB ∧
    (svePredPermute .zip2 16 128 svePredPermP1 svePredPermP2).w0 = 0x17ED ∧
    (svePredPermute .zip2 32 128 svePredPermP1 svePredPermP2).w0 = 0x17F9 ∧
    (svePredPermute .zip2 64 128 svePredPermP1 svePredPermP2).w0 = 0x1F79 ∧
    (svePredPermute .uzp1 8 128 svePredPermP1 svePredPermP2).w0 = 0x78DF ∧
    (svePredPermute .uzp1 16 128 svePredPermP1 svePredPermP2).w0 = 0x70DF ∧
    (svePredPermute .uzp1 32 128 svePredPermP1 svePredPermP2).w0 = 0xF09F ∧
    (svePredPermute .uzp1 64 128 svePredPermP1 svePredPermP2).w0 = 0xC0FF ∧
    (svePredPermute .uzp2 8 128 svePredPermP1 svePredPermP2).w0 = 0x386F ∧
    (svePredPermute .uzp2 16 128 svePredPermP1 svePredPermP2).w0 = 0x3C6F ∧
    (svePredPermute .uzp2 32 128 svePredPermP1 svePredPermP2).w0 = 0x1C7F ∧
    (svePredPermute .uzp2 64 128 svePredPermP1 svePredPermP2).w0 = 0x1F79 ∧
    (svePredPermute .trn1 8 128 svePredPermP1 svePredPermP2).w0 = 0x7BD5 ∧
    (svePredPermute .trn1 16 128 svePredPermP1 svePredPermP2).w0 = 0x7D33 ∧
    (svePredPermute .trn1 32 128 svePredPermP1 svePredPermP2).w0 = 0xF90F ∧
    (svePredPermute .trn1 64 128 svePredPermP1 svePredPermP2).w0 = 0xC0FF ∧
    (svePredPermute .trn2 8 128 svePredPermP1 svePredPermP2).w0 = 0x1ED5 ∧
    (svePredPermute .trn2 16 128 svePredPermP1 svePredPermP2).w0 = 0x1EF3 ∧
    (svePredPermute .trn2 32 128 svePredPermP1 svePredPermP2).w0 = 0x17CF ∧
    (svePredPermute .trn2 64 128 svePredPermP1 svePredPermP2).w0 = 0x1F79 ∧
    (svePredRev 8 128 svePredPermP1).w0 = 0xFF9E ∧
    (svePredRev 16 128 svePredPermP1).w0 = 0xFF6D ∧
    (svePredRev 32 128 svePredPermP1).w0 = 0xFF97 ∧
    (svePredRev 64 128 svePredPermP1).w0 = 0xFF79 ∧
    (svePredPermute .zip1 8 128 svePredPermWideP1 svePredPermWideP2).w1 = 0 ∧
    (svePredRev 16 128 svePredPermWideP1).w1 = 0 := by
  decide +kernel

theorem sve_pred_perm_vl1024_semantics :
    let z1 := svePredPermute .zip1 8 1024 svePredPermWideP1 svePredPermWideP2
    let u1 := svePredPermute .uzp1 16 1024 svePredPermWideP1 svePredPermWideP2
    let t2 := svePredPermute .trn2 32 1024 svePredPermWideP1 svePredPermWideP2
    let z2 := svePredPermute .zip2 64 1024 svePredPermWideP1 svePredPermWideP2
    let r8 := svePredRev 8 1024 svePredPermWideP1
    let r64 := svePredRev 64 1024 svePredPermWideP1
    z1.w0 = 0x4A4B4E4F70717475 ∧ z1.w1 = 0x0203060718191C1D ∧
    u1.w0 = 0xE4E4E4E41B1B1B1B ∧ u1.w1 = 0x55AAFF0055AAFF00 ∧
    t2.w0 = 0x10122426383A4C4E ∧ t2.w1 = 0x5F5D6B6977758381 ∧
    z2.w0 = 0x7776775488328810 ∧ z2.w1 = 0x55FE55DC66BA6698 ∧
    r8.w0 = 0x084C2A6E195D3B7F ∧ r8.w1 = 0xF7B3D591E6A2C480 ∧
    r64.w0 = 0x1032547698BADCFE ∧ r64.w1 = 0xEFCDAB8967452301 := by
  decide +kernel

/-! SVE2 cross-element exclusive OR EORBT/EORTB with destination half merging. -/

theorem sve_eorbt_b_encodes :
    encode (.vFp (.misc (.sveEorBT false 8 (x 0) (x 1) (x 2)))) = 0x45029020 := by
  decide +kernel

theorem sve_eortb_b_encodes :
    encode (.vFp (.misc (.sveEorBT true 8 (x 0) (x 1) (x 2)))) = 0x45029420 := by
  decide +kernel

theorem sve_eorbt_h_encodes :
    encode (.vFp (.misc (.sveEorBT false 16 (x 0) (x 1) (x 2)))) = 0x45429020 := by
  decide +kernel

theorem sve_eortb_h_encodes :
    encode (.vFp (.misc (.sveEorBT true 16 (x 0) (x 1) (x 2)))) = 0x45429420 := by
  decide +kernel

theorem sve_eorbt_s_encodes :
    encode (.vFp (.misc (.sveEorBT false 32 (x 0) (x 1) (x 2)))) = 0x45829020 := by
  decide +kernel

theorem sve_eortb_s_encodes :
    encode (.vFp (.misc (.sveEorBT true 32 (x 0) (x 1) (x 2)))) = 0x45829420 := by
  decide +kernel

theorem sve_eorbt_d_encodes :
    encode (.vFp (.misc (.sveEorBT false 64 (x 0) (x 1) (x 2)))) = 0x45C29020 := by
  decide +kernel

theorem sve_eortb_d_encodes :
    encode (.vFp (.misc (.sveEorBT true 64 (x 0) (x 1) (x 2)))) = 0x45C29420 := by
  decide +kernel

theorem sve_eorbt_z31_d_encodes :
    encode (.vFp (.misc (.sveEorBT false 64 (x 31) (x 31) (x 31)))) = 0x45DF93FF := by
  decide +kernel

theorem sve_eortb_z31_b_encodes :
    encode (.vFp (.misc (.sveEorBT true 8 (x 31) (x 31) (x 31)))) = 0x451F97FF := by
  decide +kernel

theorem sve_eorbt_z5_s_encodes :
    encode (.vFp (.misc (.sveEorBT false 32 (x 5) (x 10) (x 20)))) = 0x45949145 := by
  decide +kernel

theorem sve_eortb_z5_d_encodes :
    encode (.vFp (.misc (.sveEorBT true 64 (x 5) (x 10) (x 20)))) = 0x45D49545 := by
  decide +kernel

theorem sve_eorbt_b_roundtrip :
    decode? (encode (.vFp (.misc (.sveEorBT false 8 (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.sveEorBT false 8 (x 0) (x 1) (x 2)))) := by
  decide +kernel

theorem sve_eortb_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveEorBT true 16 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveEorBT true 16 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_eorbt_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveEorBT false 32 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveEorBT false 32 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_eortb_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveEorBT true 64 (x 31) (x 31) (x 31))))) =
      some (.vFp (.misc (.sveEorBT true 64 (x 31) (x 31) (x 31)))) := by
  decide +kernel

def sveEorBTDst : ZReg :=
  let z := ZReg.zero.setLane 64 0 0xA7A6A5A4A3A2A1A0
  z.setLane 64 1 0xAFAEADACABAAA9A8

def sveEorBTSrc1 : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x7867564534231201
  z.setLane 64 1 0xF0EFDECDBCAB9A89

def sveEorBTSrc2 : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x9887766554433221
  z.setLane 64 1 0x100FFEEDDCCBBAA9

theorem sve_eorbt_semantics :
    (sveEorBTZ false 8 128 sveEorBTDst sveEorBTSrc1 sveEorBTSrc2).getWord 0 =
      0xA7FFA533A377A133 ∧
    (sveEorBTZ false 8 128 sveEorBTDst sveEorBTSrc1 sveEorBTSrc2).getWord 1 =
      0xAFFFAD33AB77A933 ∧
    (sveEorBTZ true 8 128 sveEorBTDst sveEorBTSrc1 sveEorBTSrc2).getWord 0 =
      0xFFA633A477A233A0 ∧
    (sveEorBTZ true 8 128 sveEorBTDst sveEorBTSrc1 sveEorBTSrc2).getWord 1 =
      0xFFAE33AC77AA33A8 ∧
    (sveEorBTZ false 16 128 sveEorBTDst sveEorBTSrc1 sveEorBTSrc2).getWord 0 =
      0xA7A6CEC2A3A24642 ∧
    (sveEorBTZ false 16 128 sveEorBTDst sveEorBTSrc1 sveEorBTSrc2).getWord 1 =
      0xAFAECEC2ABAA4642 ∧
    (sveEorBTZ true 16 128 sveEorBTDst sveEorBTSrc1 sveEorBTSrc2).getWord 0 =
      0x0E02A5A40602A1A0 ∧
    (sveEorBTZ true 16 128 sveEorBTDst sveEorBTSrc1 sveEorBTSrc2).getWord 1 =
      0x0E02ADAC0602A9A8 ∧
    (sveEorBTZ false 32 128 sveEorBTDst sveEorBTSrc1 sveEorBTSrc2).getWord 0 =
      0xA7A6A5A4ACA46464 ∧
    (sveEorBTZ false 32 128 sveEorBTDst sveEorBTSrc1 sveEorBTSrc2).getWord 1 =
      0xAFAEADACACA46464 ∧
    (sveEorBTZ true 32 128 sveEorBTDst sveEorBTSrc1 sveEorBTSrc2).getWord 0 =
      0x2C246464A3A2A1A0 ∧
    (sveEorBTZ true 32 128 sveEorBTDst sveEorBTSrc1 sveEorBTSrc2).getWord 1 =
      0x2C246464ABAAA9A8 ∧
    (sveEorBTZ false 64 128 sveEorBTDst sveEorBTSrc1 sveEorBTSrc2).getWord 0 =
      0x6868A8A8E8E8A8A8 ∧
    (sveEorBTZ false 64 128 sveEorBTDst sveEorBTSrc1 sveEorBTSrc2).getWord 1 =
      0xAFAEADACABAAA9A8 ∧
    (sveEorBTZ true 64 128 sveEorBTDst sveEorBTSrc1 sveEorBTSrc2).getWord 0 =
      0xA7A6A5A4A3A2A1A0 ∧
    (sveEorBTZ true 64 128 sveEorBTDst sveEorBTSrc1 sveEorBTSrc2).getWord 1 =
      0x6868A8A8E8E8A8A8 := by
  decide +kernel

/-! SVE2 widening absolute difference SABDLB/T and UABDLB/T. -/

theorem sve_sabdlb_h_encodes :
    encode (.vFp (.misc (.sveAbdl false false 16 (x 0) (x 1) (x 2)))) = 0x45423020 := by
  decide +kernel

theorem sve_sabdlt_h_encodes :
    encode (.vFp (.misc (.sveAbdl false true 16 (x 0) (x 1) (x 2)))) = 0x45423420 := by
  decide +kernel

theorem sve_uabdlb_h_encodes :
    encode (.vFp (.misc (.sveAbdl true false 16 (x 0) (x 1) (x 2)))) = 0x45423820 := by
  decide +kernel

theorem sve_uabdlt_h_encodes :
    encode (.vFp (.misc (.sveAbdl true true 16 (x 0) (x 1) (x 2)))) = 0x45423C20 := by
  decide +kernel

theorem sve_sabdlb_s_encodes :
    encode (.vFp (.misc (.sveAbdl false false 32 (x 0) (x 1) (x 2)))) = 0x45823020 := by
  decide +kernel

theorem sve_sabdlt_s_encodes :
    encode (.vFp (.misc (.sveAbdl false true 32 (x 0) (x 1) (x 2)))) = 0x45823420 := by
  decide +kernel

theorem sve_uabdlb_s_encodes :
    encode (.vFp (.misc (.sveAbdl true false 32 (x 0) (x 1) (x 2)))) = 0x45823820 := by
  decide +kernel

theorem sve_uabdlt_s_encodes :
    encode (.vFp (.misc (.sveAbdl true true 32 (x 0) (x 1) (x 2)))) = 0x45823C20 := by
  decide +kernel

theorem sve_sabdlb_d_encodes :
    encode (.vFp (.misc (.sveAbdl false false 64 (x 0) (x 1) (x 2)))) = 0x45C23020 := by
  decide +kernel

theorem sve_sabdlt_d_encodes :
    encode (.vFp (.misc (.sveAbdl false true 64 (x 0) (x 1) (x 2)))) = 0x45C23420 := by
  decide +kernel

theorem sve_uabdlb_d_encodes :
    encode (.vFp (.misc (.sveAbdl true false 64 (x 0) (x 1) (x 2)))) = 0x45C23820 := by
  decide +kernel

theorem sve_uabdlt_d_encodes :
    encode (.vFp (.misc (.sveAbdl true true 64 (x 0) (x 1) (x 2)))) = 0x45C23C20 := by
  decide +kernel

theorem sve_sabdlb_z31_d_encodes :
    encode (.vFp (.misc (.sveAbdl false false 64 (x 31) (x 31) (x 31)))) = 0x45DF33FF := by
  decide +kernel

theorem sve_uabdlt_z31_d_encodes :
    encode (.vFp (.misc (.sveAbdl true true 64 (x 31) (x 31) (x 31)))) = 0x45DF3FFF := by
  decide +kernel

theorem sve_sabdlb_z5_s_encodes :
    encode (.vFp (.misc (.sveAbdl false false 32 (x 5) (x 10) (x 20)))) = 0x45943145 := by
  decide +kernel

theorem sve_uabdlt_z5_h_encodes :
    encode (.vFp (.misc (.sveAbdl true true 16 (x 5) (x 10) (x 20)))) = 0x45543D45 := by
  decide +kernel

theorem sve_sabdlb_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveAbdl false false 16 (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.sveAbdl false false 16 (x 0) (x 1) (x 2)))) := by
  decide +kernel

theorem sve_sabdlt_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveAbdl false true 32 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveAbdl false true 32 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_uabdlb_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveAbdl true false 16 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveAbdl true false 16 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_uabdlt_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveAbdl true true 64 (x 31) (x 31) (x 31))))) =
      some (.vFp (.misc (.sveAbdl true true 64 (x 31) (x 31) (x 31)))) := by
  decide +kernel

def sveAbdlSrc1 : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x40302010807FFE01
  z.setLane 64 1 0x8584838281706050

def sveAbdlSrc2 : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x502810187F800205
  z.setLane 64 1 0x050403020162615F

theorem sve_abdl_semantics :
    (sveAbdlZ false false 16 128 sveAbdlSrc1 sveAbdlSrc2).getWord 0 = 0x0008000800FF0004 ∧
    (sveAbdlZ false false 16 128 sveAbdlSrc1 sveAbdlSrc2).getWord 1 = 0x00800080000E000F ∧
    (sveAbdlZ false true 16 128 sveAbdlSrc1 sveAbdlSrc2).getWord 0 = 0x0010001000FF0004 ∧
    (sveAbdlZ false true 16 128 sveAbdlSrc1 sveAbdlSrc2).getWord 1 = 0x0080008000800001 ∧
    (sveAbdlZ true false 16 128 sveAbdlSrc1 sveAbdlSrc2).getWord 0 = 0x0008000800010004 ∧
    (sveAbdlZ true false 16 128 sveAbdlSrc1 sveAbdlSrc2).getWord 1 = 0x00800080000E000F ∧
    (sveAbdlZ true true 16 128 sveAbdlSrc1 sveAbdlSrc2).getWord 0 = 0x00100010000100FC ∧
    (sveAbdlZ true true 16 128 sveAbdlSrc1 sveAbdlSrc2).getWord 1 = 0x0080008000800001 ∧
    (sveAbdlZ false false 32 128 sveAbdlSrc1 sveAbdlSrc2).getWord 0 = 0x00000FF800000404 ∧
    (sveAbdlZ false false 32 128 sveAbdlSrc1 sveAbdlSrc2).getWord 1 = 0x00007F800000010F ∧
    (sveAbdlZ false true 32 128 sveAbdlSrc1 sveAbdlSrc2).getWord 0 = 0x00000FF80000FF01 ∧
    (sveAbdlZ false true 32 128 sveAbdlSrc1 sveAbdlSrc2).getWord 1 = 0x00007F8000007FF2 ∧
    (sveAbdlZ true false 32 128 sveAbdlSrc1 sveAbdlSrc2).getWord 0 = 0x00000FF80000FBFC ∧
    (sveAbdlZ true false 32 128 sveAbdlSrc1 sveAbdlSrc2).getWord 1 = 0x000080800000010F ∧
    (sveAbdlZ true true 32 128 sveAbdlSrc1 sveAbdlSrc2).getWord 0 = 0x00000FF8000000FF ∧
    (sveAbdlZ true true 32 128 sveAbdlSrc1 sveAbdlSrc2).getWord 1 = 0x000080800000800E ∧
    (sveAbdlZ false false 64 128 sveAbdlSrc1 sveAbdlSrc2).getWord 0 = 0x00000000FF000404 ∧
    (sveAbdlZ false false 64 128 sveAbdlSrc1 sveAbdlSrc2).getWord 1 = 0x000000007FF2010F ∧
    (sveAbdlZ false true 64 128 sveAbdlSrc1 sveAbdlSrc2).getWord 0 = 0x000000000FF7F008 ∧
    (sveAbdlZ false true 64 128 sveAbdlSrc1 sveAbdlSrc2).getWord 1 = 0x000000007F7F7F80 ∧
    (sveAbdlZ true false 64 128 sveAbdlSrc1 sveAbdlSrc2).getWord 0 = 0x0000000000FFFBFC ∧
    (sveAbdlZ true false 64 128 sveAbdlSrc1 sveAbdlSrc2).getWord 1 = 0x00000000800DFEF1 ∧
    (sveAbdlZ true true 64 128 sveAbdlSrc1 sveAbdlSrc2).getWord 0 = 0x000000000FF7F008 ∧
    (sveAbdlZ true true 64 128 sveAbdlSrc1 sveAbdlSrc2).getWord 1 = 0x0000000080808080 := by
  decide +kernel

/-! SVE2 widening add/sub long SADDLB/T, UADDLB/T, SSUBLB/T, USUBLB/T and SADDLBT/SSUBLBT. -/

theorem sve_saddlb_h_encodes :
    encode (.vFp (.misc (.sveAddSubLong false false false 16 (x 0) (x 1) (x 2)))) =
      0x45420020 := by
  decide +kernel

theorem sve_saddlt_h_encodes :
    encode (.vFp (.misc (.sveAddSubLong false false true 16 (x 0) (x 1) (x 2)))) =
      0x45420420 := by
  decide +kernel

theorem sve_uaddlb_h_encodes :
    encode (.vFp (.misc (.sveAddSubLong true false false 16 (x 0) (x 1) (x 2)))) =
      0x45420820 := by
  decide +kernel

theorem sve_uaddlt_h_encodes :
    encode (.vFp (.misc (.sveAddSubLong true false true 16 (x 0) (x 1) (x 2)))) =
      0x45420C20 := by
  decide +kernel

theorem sve_ssublb_h_encodes :
    encode (.vFp (.misc (.sveAddSubLong false true false 16 (x 0) (x 1) (x 2)))) =
      0x45421020 := by
  decide +kernel

theorem sve_ssublt_h_encodes :
    encode (.vFp (.misc (.sveAddSubLong false true true 16 (x 0) (x 1) (x 2)))) =
      0x45421420 := by
  decide +kernel

theorem sve_usublb_h_encodes :
    encode (.vFp (.misc (.sveAddSubLong true true false 16 (x 0) (x 1) (x 2)))) =
      0x45421820 := by
  decide +kernel

theorem sve_usublt_h_encodes :
    encode (.vFp (.misc (.sveAddSubLong true true true 16 (x 0) (x 1) (x 2)))) =
      0x45421C20 := by
  decide +kernel

theorem sve_saddlbt_h_encodes :
    encode (.vFp (.misc (.sveAddSubLongBT false 16 (x 0) (x 1) (x 2)))) =
      0x45428020 := by
  decide +kernel

theorem sve_ssublbt_h_encodes :
    encode (.vFp (.misc (.sveAddSubLongBT true 16 (x 0) (x 1) (x 2)))) =
      0x45428820 := by
  decide +kernel

theorem sve_saddlb_s_encodes :
    encode (.vFp (.misc (.sveAddSubLong false false false 32 (x 0) (x 1) (x 2)))) =
      0x45820020 := by
  decide +kernel

theorem sve_saddlt_s_encodes :
    encode (.vFp (.misc (.sveAddSubLong false false true 32 (x 0) (x 1) (x 2)))) =
      0x45820420 := by
  decide +kernel

theorem sve_uaddlb_s_encodes :
    encode (.vFp (.misc (.sveAddSubLong true false false 32 (x 0) (x 1) (x 2)))) =
      0x45820820 := by
  decide +kernel

theorem sve_uaddlt_s_encodes :
    encode (.vFp (.misc (.sveAddSubLong true false true 32 (x 0) (x 1) (x 2)))) =
      0x45820C20 := by
  decide +kernel

theorem sve_ssublb_s_encodes :
    encode (.vFp (.misc (.sveAddSubLong false true false 32 (x 0) (x 1) (x 2)))) =
      0x45821020 := by
  decide +kernel

theorem sve_ssublt_s_encodes :
    encode (.vFp (.misc (.sveAddSubLong false true true 32 (x 0) (x 1) (x 2)))) =
      0x45821420 := by
  decide +kernel

theorem sve_usublb_s_encodes :
    encode (.vFp (.misc (.sveAddSubLong true true false 32 (x 0) (x 1) (x 2)))) =
      0x45821820 := by
  decide +kernel

theorem sve_usublt_s_encodes :
    encode (.vFp (.misc (.sveAddSubLong true true true 32 (x 0) (x 1) (x 2)))) =
      0x45821C20 := by
  decide +kernel

theorem sve_saddlbt_s_encodes :
    encode (.vFp (.misc (.sveAddSubLongBT false 32 (x 0) (x 1) (x 2)))) =
      0x45828020 := by
  decide +kernel

theorem sve_ssublbt_s_encodes :
    encode (.vFp (.misc (.sveAddSubLongBT true 32 (x 0) (x 1) (x 2)))) =
      0x45828820 := by
  decide +kernel

theorem sve_saddlb_d_encodes :
    encode (.vFp (.misc (.sveAddSubLong false false false 64 (x 0) (x 1) (x 2)))) =
      0x45C20020 := by
  decide +kernel

theorem sve_saddlt_d_encodes :
    encode (.vFp (.misc (.sveAddSubLong false false true 64 (x 0) (x 1) (x 2)))) =
      0x45C20420 := by
  decide +kernel

theorem sve_uaddlb_d_encodes :
    encode (.vFp (.misc (.sveAddSubLong true false false 64 (x 0) (x 1) (x 2)))) =
      0x45C20820 := by
  decide +kernel

theorem sve_uaddlt_d_encodes :
    encode (.vFp (.misc (.sveAddSubLong true false true 64 (x 0) (x 1) (x 2)))) =
      0x45C20C20 := by
  decide +kernel

theorem sve_ssublb_d_encodes :
    encode (.vFp (.misc (.sveAddSubLong false true false 64 (x 0) (x 1) (x 2)))) =
      0x45C21020 := by
  decide +kernel

theorem sve_ssublt_d_encodes :
    encode (.vFp (.misc (.sveAddSubLong false true true 64 (x 0) (x 1) (x 2)))) =
      0x45C21420 := by
  decide +kernel

theorem sve_usublb_d_encodes :
    encode (.vFp (.misc (.sveAddSubLong true true false 64 (x 0) (x 1) (x 2)))) =
      0x45C21820 := by
  decide +kernel

theorem sve_usublt_d_encodes :
    encode (.vFp (.misc (.sveAddSubLong true true true 64 (x 0) (x 1) (x 2)))) =
      0x45C21C20 := by
  decide +kernel

theorem sve_saddlbt_d_encodes :
    encode (.vFp (.misc (.sveAddSubLongBT false 64 (x 0) (x 1) (x 2)))) =
      0x45C28020 := by
  decide +kernel

theorem sve_ssublbt_d_encodes :
    encode (.vFp (.misc (.sveAddSubLongBT true 64 (x 0) (x 1) (x 2)))) =
      0x45C28820 := by
  decide +kernel

theorem sve_saddlb_z31_d_encodes :
    encode (.vFp (.misc (.sveAddSubLong false false false 64 (x 31) (x 31) (x 31)))) =
      0x45DF03FF := by
  decide +kernel

theorem sve_usublt_z31_d_encodes :
    encode (.vFp (.misc (.sveAddSubLong true true true 64 (x 31) (x 31) (x 31)))) =
      0x45DF1FFF := by
  decide +kernel

theorem sve_saddlbt_z31_d_encodes :
    encode (.vFp (.misc (.sveAddSubLongBT false 64 (x 31) (x 31) (x 31)))) =
      0x45DF83FF := by
  decide +kernel

theorem sve_ssublbt_z31_d_encodes :
    encode (.vFp (.misc (.sveAddSubLongBT true 64 (x 31) (x 31) (x 31)))) =
      0x45DF8BFF := by
  decide +kernel

theorem sve_saddlb_roundtrip :
    decode? (encode (.vFp (.misc (.sveAddSubLong false false false 16 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveAddSubLong false false false 16 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_saddlt_roundtrip :
    decode? (encode (.vFp (.misc (.sveAddSubLong false false true 16 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveAddSubLong false false true 16 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_uaddlb_roundtrip :
    decode? (encode (.vFp (.misc (.sveAddSubLong true false false 16 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveAddSubLong true false false 16 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_uaddlt_roundtrip :
    decode? (encode (.vFp (.misc (.sveAddSubLong true false true 16 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveAddSubLong true false true 16 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_ssublb_roundtrip :
    decode? (encode (.vFp (.misc (.sveAddSubLong false true false 16 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveAddSubLong false true false 16 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_ssublt_roundtrip :
    decode? (encode (.vFp (.misc (.sveAddSubLong false true true 16 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveAddSubLong false true true 16 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_usublb_roundtrip :
    decode? (encode (.vFp (.misc (.sveAddSubLong true true false 16 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveAddSubLong true true false 16 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_usublt_roundtrip :
    decode? (encode (.vFp (.misc (.sveAddSubLong true true true 16 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveAddSubLong true true true 16 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_saddlbt_roundtrip :
    decode? (encode (.vFp (.misc (.sveAddSubLongBT false 16 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveAddSubLongBT false 16 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_ssublbt_roundtrip :
    decode? (encode (.vFp (.misc (.sveAddSubLongBT true 16 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveAddSubLongBT true 16 (x 5) (x 10) (x 20)))) := by
  decide +kernel

def sveAddSubLongSrc1 : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x7E00FE10FF7F8001
  z.setLane 64 1 0x0FF055AA027D8190

def sveAddSubLongSrc2 : ZReg :=
  let z := ZReg.zero.setLane 64 0 0xFF7F20F07F8001FF
  z.setLane 64 1 0xEE11AB56FE838170

theorem sve_addsub_long_semantics :

    (sveAddSubLongZ false false false 16 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 0 = 0x007F0000FFFF0000 ∧
    (sveAddSubLongZ false false false 16 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 1 = 0x0001000000000000 ∧
    (sveAddSubLongZ false false true 16 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 0 = 0x007D001E007EFF81 ∧
    (sveAddSubLongZ false false true 16 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 1 = 0xFFFD00000000FF02 ∧
    (sveAddSubLongZ true false false 16 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 0 = 0x007F010000FF0100 ∧
    (sveAddSubLongZ true false false 16 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 1 = 0x0101010001000100 ∧
    (sveAddSubLongZ true false true 16 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 0 = 0x017D011E017E0081 ∧
    (sveAddSubLongZ true false true 16 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 1 = 0x00FD010001000102 ∧
    (sveAddSubLongZ false true false 16 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 0 = 0xFF81002000FF0002 ∧
    (sveAddSubLongZ false true false 16 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 1 = 0xFFDFFF5400FAFF20 ∧
    (sveAddSubLongZ false true true 16 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 0 = 0x007FFFDEFF80FF7F ∧
    (sveAddSubLongZ false true true 16 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 1 = 0x002100AA00040000 ∧
    (sveAddSubLongZ true true false 16 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 0 = 0xFF81FF20FFFFFF02 ∧
    (sveAddSubLongZ true true false 16 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 1 = 0x00DF0054FFFA0020 ∧
    (sveAddSubLongZ true true true 16 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 0 = 0xFF7F00DE0080007F ∧
    (sveAddSubLongZ true true true 16 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 1 = 0xFF21FFAAFF040000 ∧
    (sveAddSubLongBTZ false 16 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 0 = 0xFFFF003000FE0002 ∧
    (sveAddSubLongBTZ false 16 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 1 = 0xFFDEFF55007BFF11 ∧
    (sveAddSubLongBTZ true 16 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 0 = 0x0001FFF000000000 ∧
    (sveAddSubLongBTZ true 16 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 1 = 0x0002FFFF007F000F ∧
    (sveAddSubLongZ false false false 32 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 0 = 0x00001F00FFFF8200 ∧
    (sveAddSubLongZ false false false 32 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 1 = 0x00000100FFFF0300 ∧
    (sveAddSubLongZ false false true 32 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 0 = 0x00007D7F00007EFF ∧
    (sveAddSubLongZ false false true 32 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 1 = 0xFFFFFE0100000100 ∧
    (sveAddSubLongZ true false false 32 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 0 = 0x00011F0000008200 ∧
    (sveAddSubLongZ true false false 32 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 1 = 0x0001010000010300 ∧
    (sveAddSubLongZ true false true 32 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 0 = 0x00017D7F00017EFF ∧
    (sveAddSubLongZ true false true 32 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 1 = 0x0000FE0100010100 ∧
    (sveAddSubLongZ false true false 32 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 0 = 0xFFFFDD20FFFF7E02 ∧
    (sveAddSubLongZ false true false 32 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 1 = 0x0000AA5400000020 ∧
    (sveAddSubLongZ false true true 32 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 0 = 0x00007E81FFFF7FFF ∧
    (sveAddSubLongZ false true true 32 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 1 = 0x000021DF000003FA ∧
    (sveAddSubLongZ true true false 32 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 0 = 0x0000DD2000007E02 ∧
    (sveAddSubLongZ true true false 32 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 1 = 0xFFFFAA5400000020 ∧
    (sveAddSubLongZ true true true 32 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 0 = 0xFFFF7E8100007FFF ∧
    (sveAddSubLongZ true true true 32 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 1 = 0xFFFF21DFFFFF03FA ∧
    (sveAddSubLongBTZ false 32 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 0 = 0xFFFFFD8FFFFFFF81 ∧
    (sveAddSubLongBTZ false 32 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 1 = 0x000043BBFFFF8013 ∧
    (sveAddSubLongBTZ true 32 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 0 = 0xFFFFFE91FFFF0081 ∧
    (sveAddSubLongBTZ true 32 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 1 = 0x00006799FFFF830D ∧
    (sveAddSubLongZ false false false 64 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 0 = 0x000000007EFF8200 ∧
    (sveAddSubLongZ false false false 64 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 1 = 0x0000000001010300 ∧
    (sveAddSubLongZ false false true 64 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 0 = 0x000000007D801F00 ∧
    (sveAddSubLongZ false false true 64 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 1 = 0xFFFFFFFFFE020100 ∧
    (sveAddSubLongZ true false false 64 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 0 = 0x000000017EFF8200 ∧
    (sveAddSubLongZ true false false 64 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 1 = 0x0000000101010300 ∧
    (sveAddSubLongZ true false true 64 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 0 = 0x000000017D801F00 ∧
    (sveAddSubLongZ true false true 64 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 1 = 0x00000000FE020100 ∧
    (sveAddSubLongZ false true false 64 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 0 = 0xFFFFFFFF7FFF7E02 ∧
    (sveAddSubLongZ false true false 64 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 1 = 0x0000000003FA0020 ∧
    (sveAddSubLongZ false true true 64 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 0 = 0x000000007E81DD20 ∧
    (sveAddSubLongZ false true true 64 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 1 = 0x0000000021DEAA54 ∧
    (sveAddSubLongZ true true false 64 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 0 = 0x000000007FFF7E02 ∧
    (sveAddSubLongZ true true false 64 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 1 = 0xFFFFFFFF03FA0020 ∧
    (sveAddSubLongZ true true true 64 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 0 = 0xFFFFFFFF7E81DD20 ∧
    (sveAddSubLongZ true true true 64 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 1 = 0xFFFFFFFF21DEAA54 ∧
    (sveAddSubLongBTZ false 64 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 0 = 0xFFFFFFFFFEFEA0F1 ∧
    (sveAddSubLongBTZ false 64 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 1 = 0xFFFFFFFFF08F2CE6 ∧
    (sveAddSubLongBTZ true 64 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 0 = 0x0000000000005F11 ∧
    (sveAddSubLongBTZ true 64 128 sveAddSubLongSrc1 sveAddSubLongSrc2).getWord 1 = 0x00000000146BD63A
 := by
  decide +kernel

/-! SVE2 HISTCNT/HISTSEG histogram instructions. -/

theorem sve_histcnt_s_encodes :
    encode (.vFp (.misc (.sveHistcnt 32 0 (x 0) (x 1) (x 2)))) = 0x45A2C020 := by
  decide +kernel

theorem sve_histcnt_d_encodes :
    encode (.vFp (.misc (.sveHistcnt 64 0 (x 0) (x 1) (x 2)))) = 0x45E2C020 := by
  decide +kernel

theorem sve_histcnt_p3_encodes :
    encode (.vFp (.misc (.sveHistcnt 64 3 (x 5) (x 10) (x 20)))) = 0x45F4CD45 := by
  decide +kernel

theorem sve_histseg_encodes :
    encode (.vFp (.misc (.sveHistseg (x 0) (x 1) (x 2)))) = 0x4522A020 := by
  decide +kernel

theorem sve_histseg_z5_encodes :
    encode (.vFp (.misc (.sveHistseg (x 5) (x 10) (x 20)))) = 0x4534A145 := by
  decide +kernel

theorem sve_histseg_z31_encodes :
    encode (.vFp (.misc (.sveHistseg (x 31) (x 31) (x 31)))) = 0x453FA3FF := by
  decide +kernel

theorem sve_histcnt_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveHistcnt 32 3 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveHistcnt 32 3 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_histcnt_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveHistcnt 64 7 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveHistcnt 64 7 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_histseg_roundtrip :
    decode? (encode (.vFp (.misc (.sveHistseg (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveHistseg (x 5) (x 10) (x 20)))) := by
  decide +kernel

def sveHistcntSrcA : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x0000000200000001
  z.setLane 64 1 0x0000000400000003

def sveHistcntSrcB : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x0000000200000001
  z.setLane 64 1 0x0000000100000001

def sveHistcntAll5S : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x0000000500000005
  z.setLane 64 1 0x0000000500000005

def sveHistcntSrcD1 : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x1122334455667788
  z.setLane 64 1 0x99AABBCCDDEEFF00

def sveHistcntSrcD2 : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x1122334455667788
  z.setLane 64 1 0x1122334455667788

def sveHistsegAltA : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x0201020102010201
  z.setLane 64 1 0x0201020102010201

def sveHistsegAltB : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x0101000001010000
  z.setLane 64 1 0x0101000001010000

def sveHistsegPermA : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x0706050403020100
  z.setLane 64 1 0x0F0E0D0C0B0A0908

def sveHistsegPermB : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x0706050403020100
  z.setLane 64 1 0x0F0E0D0C0B0A0908

def sveHistsegRunA : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x0202020201010101
  z.setLane 64 1 0x0202020201010101

def sveHistsegRunB : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x0302010003020100
  z.setLane 64 1 0x0302010003020100

def sveHistsegVl256A : ZReg :=
  (((ZReg.zero.setWord 0 0x0101010101010101).setWord 1 0x0101010101010101).setWord 2 0x0202020202020202).setWord 3 0x0202020202020202

def sveHistsegVl256B : ZReg :=
  (((ZReg.zero.setWord 0 0x0101010101010101).setWord 1 0x0101010101010101).setWord 2 0x0202020202020202).setWord 3 0x0303030303030202

def sveHistcntVl256Src : ZReg :=
  (((ZReg.zero.setWord 0 0x0000000500000005).setWord 1 0x0000000500000005).setWord 2 0x0000000500000005).setWord 3 0x0000000500000005

def sveHistcntPredFullS : PReg := { PReg.zero with w0 := (0x1111 : UInt64) }
def sveHistcntPredAltS : PReg := { PReg.zero with w0 := (0x0101 : UInt64) }
def sveHistcntPredFullD : PReg := { PReg.zero with w0 := (0x0101 : UInt64) }
def sveHistcntPredVl256 : PReg := { PReg.zero with w0 := (0x11111111 : UInt64) }

theorem sve_hist_semantics :
    (sveHistcntZ 32 128 sveHistcntPredFullS sveHistcntSrcA sveHistcntSrcB).getWord 0 = 0x0000000100000001 ∧
    (sveHistcntZ 32 128 sveHistcntPredFullS sveHistcntSrcA sveHistcntSrcB).getWord 1 = 0x0000000000000000 ∧
    (sveHistcntZ 32 128 sveHistcntPredAltS sveHistcntAll5S sveHistcntAll5S).getWord 0 = 0x0000000000000001 ∧
    (sveHistcntZ 32 128 sveHistcntPredAltS sveHistcntAll5S sveHistcntAll5S).getWord 1 = 0x0000000000000002 ∧
    (sveHistcntZ 64 128 sveHistcntPredFullD sveHistcntSrcD1 sveHistcntSrcD2).getWord 0 = 0x0000000000000001 ∧
    (sveHistcntZ 64 128 sveHistcntPredFullD sveHistcntSrcD1 sveHistcntSrcD2).getWord 1 = 0x0000000000000000 ∧
    (sveHistcntZ 64 128 sveHistcntPredFullD sveHistcntSrcD2 sveHistcntSrcD2).getWord 0 = 0x0000000000000001 ∧
    (sveHistcntZ 64 128 sveHistcntPredFullD sveHistcntSrcD2 sveHistcntSrcD2).getWord 1 = 0x0000000000000002 ∧
    (sveHistsegZ 128 sveHistsegAltA sveHistsegAltB).getWord 0 = 0x0008000800080008 ∧
    (sveHistsegZ 128 sveHistsegAltA sveHistsegAltB).getWord 1 = 0x0008000800080008 ∧
    (sveHistsegZ 128 sveHistsegPermA sveHistsegPermB).getWord 0 = 0x0101010101010101 ∧
    (sveHistsegZ 128 sveHistsegPermA sveHistsegPermB).getWord 1 = 0x0101010101010101 ∧
    (sveHistsegZ 128 sveHistsegRunA sveHistsegRunB).getWord 0 = 0x0404040404040404 ∧
    (sveHistsegZ 128 sveHistsegRunA sveHistsegRunB).getWord 1 = 0x0404040404040404 ∧
    (sveHistcntZ 32 256 sveHistcntPredVl256 sveHistcntVl256Src sveHistcntVl256Src).getWord 0 = 0x0000000200000001 ∧
    (sveHistcntZ 32 256 sveHistcntPredVl256 sveHistcntVl256Src sveHistcntVl256Src).getWord 1 = 0x0000000400000003 := by
  decide +kernel

theorem sve_histseg_vl256_semantics :
    (sveHistsegZ 256 sveHistsegVl256A sveHistsegVl256B).getWord 0 = 0x1010101010101010 ∧
    (sveHistsegZ 256 sveHistsegVl256A sveHistsegVl256B).getWord 1 = 0x1010101010101010 ∧
    (sveHistsegZ 256 sveHistsegVl256A sveHistsegVl256B).getWord 2 = 0x0A0A0A0A0A0A0A0A ∧
    (sveHistsegZ 256 sveHistsegVl256A sveHistsegVl256B).getWord 3 = 0x0A0A0A0A0A0A0A0A := by
  decide +kernel

/-! SVE2 SRSRA/URSRA rounding-shift accumulate and SLI/SRI shift insert. -/

theorem sve_srsra_b_encodes :
    encode (.vFp (.misc (.sveShiftAcc false 8 (x 0) (x 1) 3))) =
      0x450DE820 := by
  decide +kernel

theorem sve_ursra_b_encodes :
    encode (.vFp (.misc (.sveShiftAcc true 8 (x 0) (x 1) 3))) =
      0x450DEC20 := by
  decide +kernel

theorem sve_sli_b_encodes :
    encode (.vFp (.misc (.sveShiftInsert true 8 (x 0) (x 1) 4))) =
      0x450CF420 := by
  decide +kernel

theorem sve_sri_b_encodes :
    encode (.vFp (.misc (.sveShiftInsert false 8 (x 0) (x 1) 4))) =
      0x450CF020 := by
  decide +kernel

theorem sve_srsra_h_encodes :
    encode (.vFp (.misc (.sveShiftAcc false 16 (x 0) (x 1) 9))) =
      0x4517E820 := by
  decide +kernel

theorem sve_ursra_h_encodes :
    encode (.vFp (.misc (.sveShiftAcc true 16 (x 0) (x 1) 9))) =
      0x4517EC20 := by
  decide +kernel

theorem sve_sli_h_encodes :
    encode (.vFp (.misc (.sveShiftInsert true 16 (x 0) (x 1) 8))) =
      0x4518F420 := by
  decide +kernel

theorem sve_sri_h_encodes :
    encode (.vFp (.misc (.sveShiftInsert false 16 (x 0) (x 1) 8))) =
      0x4518F020 := by
  decide +kernel

theorem sve_srsra_s_encodes :
    encode (.vFp (.misc (.sveShiftAcc false 32 (x 0) (x 1) 17))) =
      0x454FE820 := by
  decide +kernel

theorem sve_ursra_s_encodes :
    encode (.vFp (.misc (.sveShiftAcc true 32 (x 0) (x 1) 17))) =
      0x454FEC20 := by
  decide +kernel

theorem sve_sli_s_encodes :
    encode (.vFp (.misc (.sveShiftInsert true 32 (x 0) (x 1) 12))) =
      0x454CF420 := by
  decide +kernel

theorem sve_sri_s_encodes :
    encode (.vFp (.misc (.sveShiftInsert false 32 (x 0) (x 1) 12))) =
      0x4554F020 := by
  decide +kernel

theorem sve_srsra_d_encodes :
    encode (.vFp (.misc (.sveShiftAcc false 64 (x 0) (x 1) 33))) =
      0x459FE820 := by
  decide +kernel

theorem sve_ursra_d_encodes :
    encode (.vFp (.misc (.sveShiftAcc true 64 (x 0) (x 1) 33))) =
      0x459FEC20 := by
  decide +kernel

theorem sve_sli_d_encodes :
    encode (.vFp (.misc (.sveShiftInsert true 64 (x 0) (x 1) 31))) =
      0x459FF420 := by
  decide +kernel

theorem sve_sri_d_encodes :
    encode (.vFp (.misc (.sveShiftInsert false 64 (x 0) (x 1) 31))) =
      0x45C1F020 := by
  decide +kernel

theorem sve_srsra_z31_s_1_encodes :
    encode (.vFp (.misc (.sveShiftAcc false 32 (x 31) (x 31) 1))) =
      0x455FEBFF := by
  decide +kernel

theorem sve_ursra_z31_s_1_encodes :
    encode (.vFp (.misc (.sveShiftAcc true 32 (x 31) (x 31) 1))) =
      0x455FEFFF := by
  decide +kernel

theorem sve_sli_z31_s_1_encodes :
    encode (.vFp (.misc (.sveShiftInsert true 32 (x 31) (x 31) 1))) =
      0x4541F7FF := by
  decide +kernel

theorem sve_sri_z31_s_1_encodes :
    encode (.vFp (.misc (.sveShiftInsert false 32 (x 31) (x 31) 1))) =
      0x455FF3FF := by
  decide +kernel

theorem sve_sli_d_0_encodes :
    encode (.vFp (.misc (.sveShiftInsert true 64 (x 0) (x 0) 0))) =
      0x4580F400 := by
  decide +kernel

theorem sve_sri_d_64_encodes :
    encode (.vFp (.misc (.sveShiftInsert false 64 (x 0) (x 0) 64))) =
      0x4580F000 := by
  decide +kernel

theorem sve_srsra_roundtrip :
    decode? (encode (.vFp (.misc (.sveShiftAcc false 8 (x 5) (x 10) 3)))) =
      some (.vFp (.misc (.sveShiftAcc false 8 (x 5) (x 10) 3))) := by
  decide +kernel

theorem sve_ursra_roundtrip :
    decode? (encode (.vFp (.misc (.sveShiftAcc true 16 (x 5) (x 10) 9)))) =
      some (.vFp (.misc (.sveShiftAcc true 16 (x 5) (x 10) 9))) := by
  decide +kernel

theorem sve_sli_roundtrip :
    decode? (encode (.vFp (.misc (.sveShiftInsert true 32 (x 5) (x 10) 12)))) =
      some (.vFp (.misc (.sveShiftInsert true 32 (x 5) (x 10) 12))) := by
  decide +kernel

theorem sve_sri_roundtrip :
    decode? (encode (.vFp (.misc (.sveShiftInsert false 64 (x 5) (x 10) 31)))) =
      some (.vFp (.misc (.sveShiftInsert false 64 (x 5) (x 10) 31))) := by
  decide +kernel

def sveShiftAccDest : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x8000000112345678
  z.setLane 64 1 0x00000000FFFFFFFF

def sveShiftAccSrc : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x7FFFFFFF89ABCDEF
  z.setLane 64 1 0xF000000F00000011

theorem sve_shift_acc_insert_semantics :
    (sveRoundShiftAccZ false 8 128 sveShiftAccDest sveShiftAccSrc 3).getWord 0 = 0x9000000103295076 ∧
    (sveRoundShiftAccZ false 8 128 sveShiftAccDest sveShiftAccSrc 3).getWord 1 = 0xFE000002FFFFFF01 ∧
    (sveRoundShiftAccZ true 8 128 sveShiftAccDest sveShiftAccSrc 3).getWord 0 = 0x9020202123497096 ∧
    (sveRoundShiftAccZ true 8 128 sveShiftAccDest sveShiftAccSrc 3).getWord 1 = 0x1E000002FFFFFF01 ∧
    (sveShiftInsertZ true 8 128 sveShiftAccDest sveShiftAccSrc 4).getWord 0 = 0xF0F0F0F192B4D6F8 ∧
    (sveShiftInsertZ true 8 128 sveShiftAccDest sveShiftAccSrc 4).getWord 1 = 0x000000F00F0F0F1F ∧
    (sveShiftInsertZ false 8 128 sveShiftAccDest sveShiftAccSrc 4).getWord 0 = 0x870F0F0F183A5C7E ∧
    (sveShiftInsertZ false 8 128 sveShiftAccDest sveShiftAccSrc 4).getWord 1 = 0x0F000000F0F0F0F1 ∧
    (sveRoundShiftAccZ false 16 128 sveShiftAccDest sveShiftAccSrc 9).getWord 0 = 0x8040000111F9565F ∧
    (sveRoundShiftAccZ false 16 128 sveShiftAccDest sveShiftAccSrc 9).getWord 1 = 0xFFF80000FFFFFFFF ∧
    (sveRoundShiftAccZ true 16 128 sveShiftAccDest sveShiftAccSrc 9).getWord 0 = 0x80400081127956DF ∧
    (sveRoundShiftAccZ true 16 128 sveShiftAccDest sveShiftAccSrc 9).getWord 1 = 0x00780000FFFFFFFF ∧
    (sveShiftInsertZ true 16 128 sveShiftAccDest sveShiftAccSrc 8).getWord 0 = 0xFF00FF01AB34EF78 ∧
    (sveShiftInsertZ true 16 128 sveShiftAccDest sveShiftAccSrc 8).getWord 1 = 0x00000F0000FF11FF ∧
    (sveShiftInsertZ false 16 128 sveShiftAccDest sveShiftAccSrc 8).getWord 0 = 0x807F00FF128956CD ∧
    (sveShiftInsertZ false 16 128 sveShiftAccDest sveShiftAccSrc 8).getWord 1 = 0x00F00000FF00FF00 ∧
    (sveRoundShiftAccZ false 32 128 sveShiftAccDest sveShiftAccSrc 17).getWord 0 = 0x8000400112341B4E ∧
    (sveRoundShiftAccZ false 32 128 sveShiftAccDest sveShiftAccSrc 17).getWord 1 = 0xFFFFF800FFFFFFFF ∧
    (sveRoundShiftAccZ true 32 128 sveShiftAccDest sveShiftAccSrc 17).getWord 0 = 0x8000400112349B4E ∧
    (sveRoundShiftAccZ true 32 128 sveShiftAccDest sveShiftAccSrc 17).getWord 1 = 0x00007800FFFFFFFF ∧
    (sveShiftInsertZ true 32 128 sveShiftAccDest sveShiftAccSrc 12).getWord 0 = 0xFFFFF001BCDEF678 ∧
    (sveShiftInsertZ true 32 128 sveShiftAccDest sveShiftAccSrc 12).getWord 1 = 0x0000F00000011FFF ∧
    (sveShiftInsertZ false 32 128 sveShiftAccDest sveShiftAccSrc 12).getWord 0 = 0x8007FFFF12389ABC ∧
    (sveShiftInsertZ false 32 128 sveShiftAccDest sveShiftAccSrc 12).getWord 1 = 0x000F0000FFF00000 ∧
    (sveRoundShiftAccZ false 64 128 sveShiftAccDest sveShiftAccSrc 33).getWord 0 = 0x8000000152345678 ∧
    (sveRoundShiftAccZ false 64 128 sveShiftAccDest sveShiftAccSrc 33).getWord 1 = 0x00000000F8000007 ∧
    (sveRoundShiftAccZ true 64 128 sveShiftAccDest sveShiftAccSrc 33).getWord 0 = 0x8000000152345678 ∧
    (sveRoundShiftAccZ true 64 128 sveShiftAccDest sveShiftAccSrc 33).getWord 1 = 0x0000000178000007 ∧
    (sveShiftInsertZ true 64 128 sveShiftAccDest sveShiftAccSrc 31).getWord 0 = 0xC4D5E6F792345678 ∧
    (sveShiftInsertZ true 64 128 sveShiftAccDest sveShiftAccSrc 31).getWord 1 = 0x80000008FFFFFFFF ∧
    (sveShiftInsertZ false 64 128 sveShiftAccDest sveShiftAccSrc 31).getWord 0 = 0x80000000FFFFFFFF ∧
    (sveShiftInsertZ false 64 128 sveShiftAccDest sveShiftAccSrc 31).getWord 1 = 0x00000001E000001E ∧
    (sveRoundShiftAccZ false 8 128 sveShiftAccDest sveShiftAccSrc 8).getWord 0 = 0x8000000112345678 ∧
    (sveRoundShiftAccZ false 8 128 sveShiftAccDest sveShiftAccSrc 8).getWord 1 = 0x00000000FFFFFFFF ∧
    (sveRoundShiftAccZ true 8 128 sveShiftAccDest sveShiftAccSrc 8).getWord 0 = 0x8001010213355779 ∧
    (sveRoundShiftAccZ true 8 128 sveShiftAccDest sveShiftAccSrc 8).getWord 1 = 0x01000000FFFFFFFF ∧
    (sveShiftInsertZ false 8 128 sveShiftAccDest sveShiftAccSrc 8).getWord 0 = 0x8000000112345678 ∧
    (sveShiftInsertZ false 8 128 sveShiftAccDest sveShiftAccSrc 8).getWord 1 = 0x00000000FFFFFFFF ∧
    (sveShiftInsertZ true 8 128 sveShiftAccDest sveShiftAccSrc 0).getWord 0 = 0x7FFFFFFF89ABCDEF ∧
    (sveShiftInsertZ true 8 128 sveShiftAccDest sveShiftAccSrc 0).getWord 1 = 0xF000000F00000011 ∧
    (sveShiftInsertZ true 64 128 sveShiftAccDest sveShiftAccSrc 63).getWord 0 = 0x8000000112345678 ∧
    (sveShiftInsertZ true 64 128 sveShiftAccDest sveShiftAccSrc 63).getWord 1 = 0x80000000FFFFFFFF ∧
    (sveShiftInsertZ false 64 128 sveShiftAccDest sveShiftAccSrc 32).getWord 0 = 0x800000017FFFFFFF ∧
    (sveShiftInsertZ false 64 128 sveShiftAccDest sveShiftAccSrc 32).getWord 1 = 0x00000000F000000F := by
  decide +kernel

/-! SVE2 COMPACT/SPLICE/CLASTA/CLASTB predicate-driven vector selection. -/

theorem sve_compact_s_encodes :
    encode (.vFp (.misc (.sveCompact 32 0 (x 0) (x 1)))) =
      0x05A18020 := by
  decide +kernel

theorem sve_compact_d_encodes :
    encode (.vFp (.misc (.sveCompact 64 0 (x 0) (x 1)))) =
      0x05E18020 := by
  decide +kernel

theorem sve_splice_b_encodes :
    encode (.vFp (.misc (.sveSplice 8 0 (x 0) (x 1)))) =
      0x052C8020 := by
  decide +kernel

theorem sve_clasta_b_encodes :
    encode (.vFp (.misc (.sveClast true 8 0 (x 0) (x 1)))) =
      0x05288020 := by
  decide +kernel

theorem sve_clastb_b_encodes :
    encode (.vFp (.misc (.sveClast false 8 0 (x 0) (x 1)))) =
      0x05298020 := by
  decide +kernel

theorem sve_splice_h_encodes :
    encode (.vFp (.misc (.sveSplice 16 0 (x 0) (x 1)))) =
      0x056C8020 := by
  decide +kernel

theorem sve_clasta_h_encodes :
    encode (.vFp (.misc (.sveClast true 16 0 (x 0) (x 1)))) =
      0x05688020 := by
  decide +kernel

theorem sve_clastb_h_encodes :
    encode (.vFp (.misc (.sveClast false 16 0 (x 0) (x 1)))) =
      0x05698020 := by
  decide +kernel

theorem sve_splice_s_encodes :
    encode (.vFp (.misc (.sveSplice 32 0 (x 0) (x 1)))) =
      0x05AC8020 := by
  decide +kernel

theorem sve_clasta_s_encodes :
    encode (.vFp (.misc (.sveClast true 32 0 (x 0) (x 1)))) =
      0x05A88020 := by
  decide +kernel

theorem sve_clastb_s_encodes :
    encode (.vFp (.misc (.sveClast false 32 0 (x 0) (x 1)))) =
      0x05A98020 := by
  decide +kernel

theorem sve_splice_d_encodes :
    encode (.vFp (.misc (.sveSplice 64 0 (x 0) (x 1)))) =
      0x05EC8020 := by
  decide +kernel

theorem sve_clasta_d_encodes :
    encode (.vFp (.misc (.sveClast true 64 0 (x 0) (x 1)))) =
      0x05E88020 := by
  decide +kernel

theorem sve_clastb_d_encodes :
    encode (.vFp (.misc (.sveClast false 64 0 (x 0) (x 1)))) =
      0x05E98020 := by
  decide +kernel

theorem sve_compact_z31_d_encodes :
    encode (.vFp (.misc (.sveCompact 64 7 (x 31) (x 31)))) =
      0x05E19FFF := by
  decide +kernel

theorem sve_compact_z5_d_encodes :
    encode (.vFp (.misc (.sveCompact 64 3 (x 5) (x 10)))) =
      0x05E18D45 := by
  decide +kernel

theorem sve_splice_z5_h_encodes :
    encode (.vFp (.misc (.sveSplice 16 3 (x 5) (x 10)))) =
      0x056C8D45 := by
  decide +kernel

theorem sve_clasta_z31_d_encodes :
    encode (.vFp (.misc (.sveClast true 64 7 (x 31) (x 31)))) =
      0x05E89FFF := by
  decide +kernel

theorem sve_clastb_z31_d_encodes :
    encode (.vFp (.misc (.sveClast false 64 7 (x 31) (x 31)))) =
      0x05E99FFF := by
  decide +kernel

theorem sve_compact_roundtrip :
    decode? (encode (.vFp (.misc (.sveCompact 32 3 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveCompact 32 3 (x 5) (x 10)))) := by
  decide +kernel

theorem sve_splice_roundtrip :
    decode? (encode (.vFp (.misc (.sveSplice 16 3 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveSplice 16 3 (x 5) (x 10)))) := by
  decide +kernel

theorem sve_clasta_roundtrip :
    decode? (encode (.vFp (.misc (.sveClast true 64 7 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveClast true 64 7 (x 5) (x 10)))) := by
  decide +kernel

theorem sve_clastb_roundtrip :
    decode? (encode (.vFp (.misc (.sveClast false 8 3 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveClast false 8 3 (x 5) (x 10)))) := by
  decide +kernel

def svePredSelectDest : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x000000140000000A
  z.setLane 64 1 0x000000280000001E

def svePredSelectSrc : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x000000C800000064
  z.setLane 64 1 0x000001900000012C

def svePredAltP : PReg := { PReg.zero with w0 := (0x0101 : UInt64) }

def svePredLane0 : PReg := { PReg.zero with w0 := (0x0001 : UInt64) }

theorem sve_pred_select_semantics :
    (sveCompactZ 32 128 (svePtrueMask 31 8 128) svePredSelectSrc).getWord 0 = 0x000000C800000064 ∧
    (sveCompactZ 32 128 (svePtrueMask 31 8 128) svePredSelectSrc).getWord 1 = 0x000001900000012C ∧
    (sveCompactZ 32 128 svePredAltP svePredSelectSrc).getWord 0 = 0x0000012C00000064 ∧
    (sveCompactZ 32 128 svePredAltP svePredSelectSrc).getWord 1 = 0x0000000000000000 ∧
    (sveCompactZ 64 128 (svePtrueMask 31 8 128) svePredSelectSrc).getWord 0 = 0x000000C800000064 ∧
    (sveCompactZ 64 128 (svePtrueMask 31 8 128) svePredSelectSrc).getWord 1 = 0x000001900000012C ∧
    (sveCompactZ 64 128 svePredLane0 svePredSelectSrc).getWord 0 = 0x000000C800000064 ∧
    (sveCompactZ 64 128 svePredLane0 svePredSelectSrc).getWord 1 = 0x0000000000000000 ∧
    (sveCompactZ 32 128 PReg.zero svePredSelectSrc).getWord 0 = 0x0000000000000000 ∧
    (sveCompactZ 32 128 PReg.zero svePredSelectSrc).getWord 1 = 0x0000000000000000 ∧
    (sveSpliceZ 8 128 (svePtrueMask 31 8 128) svePredSelectDest svePredSelectSrc).getWord 0 = 0x000000140000000A ∧
    (sveSpliceZ 8 128 (svePtrueMask 31 8 128) svePredSelectDest svePredSelectSrc).getWord 1 = 0x000000280000001E ∧
    (sveSpliceZ 8 128 svePredAltP svePredSelectDest svePredSelectSrc).getWord 0 = 0x000000140000000A ∧
    (sveSpliceZ 8 128 svePredAltP svePredSelectDest svePredSelectSrc).getWord 1 = 0x0000C8000000641E ∧
    (sveSpliceZ 16 128 (svePtrueMask 31 8 128) svePredSelectDest svePredSelectSrc).getWord 0 = 0x000000140000000A ∧
    (sveSpliceZ 16 128 (svePtrueMask 31 8 128) svePredSelectDest svePredSelectSrc).getWord 1 = 0x000000280000001E ∧
    (sveSpliceZ 16 128 svePredAltP svePredSelectDest svePredSelectSrc).getWord 0 = 0x000000140000000A ∧
    (sveSpliceZ 16 128 svePredAltP svePredSelectDest svePredSelectSrc).getWord 1 = 0x00C800000064001E ∧
    (sveSpliceZ 32 128 (svePtrueMask 31 8 128) svePredSelectDest svePredSelectSrc).getWord 0 = 0x000000140000000A ∧
    (sveSpliceZ 32 128 (svePtrueMask 31 8 128) svePredSelectDest svePredSelectSrc).getWord 1 = 0x000000280000001E ∧
    (sveSpliceZ 32 128 svePredAltP svePredSelectDest svePredSelectSrc).getWord 0 = 0x000000140000000A ∧
    (sveSpliceZ 32 128 svePredAltP svePredSelectDest svePredSelectSrc).getWord 1 = 0x000000640000001E ∧
    (sveSpliceZ 64 128 (svePtrueMask 31 8 128) svePredSelectDest svePredSelectSrc).getWord 0 = 0x000000140000000A ∧
    (sveSpliceZ 64 128 (svePtrueMask 31 8 128) svePredSelectDest svePredSelectSrc).getWord 1 = 0x000000280000001E ∧
    (sveSpliceZ 64 128 svePredAltP svePredSelectDest svePredSelectSrc).getWord 0 = 0x000000140000000A ∧
    (sveSpliceZ 64 128 svePredAltP svePredSelectDest svePredSelectSrc).getWord 1 = 0x000000280000001E ∧
    (sveSpliceZ 32 128 PReg.zero svePredSelectDest svePredSelectSrc).getWord 0 = 0x000000C800000064 ∧
    (sveSpliceZ 32 128 PReg.zero svePredSelectDest svePredSelectSrc).getWord 1 = 0x000001900000012C ∧
    (sveClastZ true 8 128 svePredAltP svePredSelectDest svePredSelectSrc).getWord 0 = 0x0101010101010101 ∧
    (sveClastZ true 8 128 svePredAltP svePredSelectDest svePredSelectSrc).getWord 1 = 0x0101010101010101 ∧
    (sveClastZ false 8 128 svePredAltP svePredSelectDest svePredSelectSrc).getWord 0 = 0x2C2C2C2C2C2C2C2C ∧
    (sveClastZ false 8 128 svePredAltP svePredSelectDest svePredSelectSrc).getWord 1 = 0x2C2C2C2C2C2C2C2C ∧
    (sveClastZ true 16 128 svePredAltP svePredSelectDest svePredSelectSrc).getWord 0 = 0x0000000000000000 ∧
    (sveClastZ true 16 128 svePredAltP svePredSelectDest svePredSelectSrc).getWord 1 = 0x0000000000000000 ∧
    (sveClastZ false 16 128 svePredAltP svePredSelectDest svePredSelectSrc).getWord 0 = 0x012C012C012C012C ∧
    (sveClastZ false 16 128 svePredAltP svePredSelectDest svePredSelectSrc).getWord 1 = 0x012C012C012C012C ∧
    (sveClastZ true 32 128 svePredAltP svePredSelectDest svePredSelectSrc).getWord 0 = 0x0000019000000190 ∧
    (sveClastZ true 32 128 svePredAltP svePredSelectDest svePredSelectSrc).getWord 1 = 0x0000019000000190 ∧
    (sveClastZ false 32 128 svePredAltP svePredSelectDest svePredSelectSrc).getWord 0 = 0x0000012C0000012C ∧
    (sveClastZ false 32 128 svePredAltP svePredSelectDest svePredSelectSrc).getWord 1 = 0x0000012C0000012C ∧
    (sveClastZ true 64 128 svePredAltP svePredSelectDest svePredSelectSrc).getWord 0 = 0x000000C800000064 ∧
    (sveClastZ true 64 128 svePredAltP svePredSelectDest svePredSelectSrc).getWord 1 = 0x000000C800000064 ∧
    (sveClastZ false 64 128 svePredAltP svePredSelectDest svePredSelectSrc).getWord 0 = 0x000001900000012C ∧
    (sveClastZ false 64 128 svePredAltP svePredSelectDest svePredSelectSrc).getWord 1 = 0x000001900000012C ∧
    (sveClastZ true 32 128 (svePtrueMask 31 8 128) svePredSelectDest svePredSelectSrc).getWord 0 = 0x0000006400000064 ∧
    (sveClastZ true 32 128 (svePtrueMask 31 8 128) svePredSelectDest svePredSelectSrc).getWord 1 = 0x0000006400000064 ∧
    (sveClastZ true 32 128 PReg.zero svePredSelectDest svePredSelectSrc).getWord 0 = 0x000000140000000A ∧
    (sveClastZ true 32 128 PReg.zero svePredSelectDest svePredSelectSrc).getWord 1 = 0x000000280000001E ∧
    (sveClastZ false 32 128 (svePtrueMask 31 8 128) svePredSelectDest svePredSelectSrc).getWord 0 = 0x0000019000000190 ∧
    (sveClastZ false 32 128 (svePtrueMask 31 8 128) svePredSelectDest svePredSelectSrc).getWord 1 = 0x0000019000000190 ∧
    (sveClastZ false 32 128 PReg.zero svePredSelectDest svePredSelectSrc).getWord 0 = 0x000000140000000A ∧
    (sveClastZ false 32 128 PReg.zero svePredSelectDest svePredSelectSrc).getWord 1 = 0x000000280000001E := by
  decide +kernel

/-! SVE INCP/DECP scalar predicate-active-element count increments. -/

theorem sve_incp_b_encodes :
    encode (.vFp (.misc (.sveIncDecP false 8 (x 0) 0))) = 0x252C8800 := by
  decide +kernel

theorem sve_decp_b_encodes :
    encode (.vFp (.misc (.sveIncDecP true 8 (x 0) 0))) = 0x252D8800 := by
  decide +kernel

theorem sve_incp_h_encodes :
    encode (.vFp (.misc (.sveIncDecP false 16 (x 0) 0))) = 0x256C8800 := by
  decide +kernel

theorem sve_decp_h_encodes :
    encode (.vFp (.misc (.sveIncDecP true 16 (x 0) 0))) = 0x256D8800 := by
  decide +kernel

theorem sve_incp_s_encodes :
    encode (.vFp (.misc (.sveIncDecP false 32 (x 0) 0))) = 0x25AC8800 := by
  decide +kernel

theorem sve_decp_s_encodes :
    encode (.vFp (.misc (.sveIncDecP true 32 (x 0) 0))) = 0x25AD8800 := by
  decide +kernel

theorem sve_incp_d_encodes :
    encode (.vFp (.misc (.sveIncDecP false 64 (x 0) 0))) = 0x25EC8800 := by
  decide +kernel

theorem sve_decp_d_encodes :
    encode (.vFp (.misc (.sveIncDecP true 64 (x 0) 0))) = 0x25ED8800 := by
  decide +kernel

theorem sve_incp_z5_p3_d_encodes :
    encode (.vFp (.misc (.sveIncDecP false 64 (x 5) 3))) = 0x25EC8865 := by
  decide +kernel

theorem sve_decp_z5_p3_d_encodes :
    encode (.vFp (.misc (.sveIncDecP true 64 (x 5) 3))) = 0x25ED8865 := by
  decide +kernel

theorem sve_incp_z31_p7_b_encodes :
    encode (.vFp (.misc (.sveIncDecP false 8 (x 31) 7))) = 0x252C88FF := by
  decide +kernel

theorem sve_decp_z31_p7_b_encodes :
    encode (.vFp (.misc (.sveIncDecP true 8 (x 31) 7))) = 0x252D88FF := by
  decide +kernel

theorem sve_incp_roundtrip :
    decode? (encode (.vFp (.misc (.sveIncDecP false 32 (x 5) 3)))) =
      some (.vFp (.misc (.sveIncDecP false 32 (x 5) 3))) := by
  decide +kernel

theorem sve_decp_roundtrip :
    decode? (encode (.vFp (.misc (.sveIncDecP true 64 (x 31) 7)))) =
      some (.vFp (.misc (.sveIncDecP true 64 (x 31) 7))) := by
  decide +kernel

theorem sve_inc_dec_semantics :
    svePredCount 8 128 (svePtrueMask 31 8 128) = 16 ∧
    svePredCount 16 128 (svePtrueMask 31 8 128) = 8 ∧
    svePredCount 32 128 (svePtrueMask 31 8 128) = 4 ∧
    svePredCount 64 128 (svePtrueMask 31 8 128) = 2 ∧
    svePredCount 8 128 (svePtrueMask 8 8 128) = 8 ∧
    svePredCount 16 128 (svePtrueMask 8 8 128) = 4 ∧
    svePredCount 32 128 (svePtrueMask 8 8 128) = 2 ∧
    svePredCount 64 128 (svePtrueMask 8 8 128) = 1 ∧
    sveIncDecPVal false 100 4 = 104 ∧
    sveIncDecPVal true 100 4 = 96 ∧
    sveIncDecPVal true 0 4 = 0xFFFFFFFFFFFFFFFC ∧
    sveIncDecPVal false 0xFFFFFFFFFFFFFFFF 4 = 3 := by
  decide +kernel

/-! SVE FEXPA floating-point exponential accelerator table lookup for S/D. -/

theorem sve_fexpa_s_encodes :
    encode (.vFp (.misc (.sveFexpa 32 (x 0) (x 1)))) = 0x04A0B820 := by
  decide +kernel

theorem sve_fexpa_d_encodes :
    encode (.vFp (.misc (.sveFexpa 64 (x 0) (x 1)))) = 0x04E0B820 := by
  decide +kernel

theorem sve_fexpa_z5_s_encodes :
    encode (.vFp (.misc (.sveFexpa 32 (x 5) (x 10)))) = 0x04A0B945 := by
  decide +kernel

theorem sve_fexpa_z31_d_encodes :
    encode (.vFp (.misc (.sveFexpa 64 (x 31) (x 31)))) = 0x04E0BBFF := by
  decide +kernel

theorem sve_fexpa_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveFexpa 32 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveFexpa 32 (x 5) (x 10)))) := by
  decide +kernel

theorem sve_fexpa_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveFexpa 64 (x 31) (x 31))))) =
      some (.vFp (.misc (.sveFexpa 64 (x 31) (x 31)))) := by
  decide +kernel

def sveFexpaSrcS0 : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x0000000100000000
  z.setLane 64 1 0x0000000300000002

def sveFexpaSrcS1 : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x000000200000001F
  z.setLane 64 1 0x0000003F00000021

def sveFexpaSrcS2 : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x0000004100000040
  z.setLane 64 1 0x00003FC000000060

def sveFexpaSrcS3 : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x00007FC000004000
  z.setLane 64 1 0x00003FC100003FBF

def sveFexpaSrcS4 : ZReg :=
  let z := ZReg.zero.setLane 64 0 0xFFFFFFFF12345600
  z.setLane 64 1 0x00000040FFFFC000

def sveFexpaSrcD0 : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x0000000000000000
  z.setLane 64 1 0x0000000000000001

def sveFexpaSrcD1 : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x000000000000001F
  z.setLane 64 1 0x0000000000000020

def sveFexpaSrcD2 : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x0000000000000021
  z.setLane 64 1 0x000000000000003F

def sveFexpaSrcD3 : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x0000000000000040
  z.setLane 64 1 0x0000000000000041

def sveFexpaSrcD4 : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x0000000000000060
  z.setLane 64 1 0x000000000001FFC0

def sveFexpaSrcD5 : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x0000000000020000
  z.setLane 64 1 0x000000000001FFC1

def sveFexpaSrcD6 : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x000000000001FFBF
  z.setLane 64 1 0x000000000003FFC0

def sveFexpaSrcD7 : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x0000000012345600
  z.setLane 64 1 0xFFFFFFFFFFFFFFFF

theorem sve_fexpa_semantics :
    (sveFexpaZ 32 128 sveFexpaSrcS0).getWord 0 = 0x000164D200000000 ∧
    (sveFexpaZ 32 128 sveFexpaSrcS0).getWord 1 = 0x00043A290002CD87 ∧
    (sveFexpaZ 32 128 sveFexpaSrcS1).getWord 0 = 0x003504F3003311C4 ∧
    (sveFexpaZ 32 128 sveFexpaSrcS1).getWord 1 = 0x007D3E0C0036FD92 ∧
    (sveFexpaZ 32 128 sveFexpaSrcS2).getWord 0 = 0x008164D200800000 ∧
    (sveFexpaZ 32 128 sveFexpaSrcS2).getWord 1 = 0x7F80000000B504F3 ∧
    (sveFexpaZ 32 128 sveFexpaSrcS3).getWord 0 = 0x7F80000000000000 ∧
    (sveFexpaZ 32 128 sveFexpaSrcS3).getWord 1 = 0x7F8164D27F7D3E0C ∧
    (sveFexpaZ 32 128 sveFexpaSrcS4).getWord 0 = 0x7FFD3E0C2C000000 ∧
    (sveFexpaZ 32 128 sveFexpaSrcS4).getWord 1 = 0x0080000000000000 ∧
    (sveFexpaZ 64 128 sveFexpaSrcD0).getWord 0 = 0x0000000000000000 ∧
    (sveFexpaZ 64 128 sveFexpaSrcD0).getWord 1 = 0x00002C9A3E778061 ∧
    (sveFexpaZ 64 128 sveFexpaSrcD1).getWord 0 = 0x0006623882552225 ∧
    (sveFexpaZ 64 128 sveFexpaSrcD1).getWord 1 = 0x0006A09E667F3BCD ∧
    (sveFexpaZ 64 128 sveFexpaSrcD2).getWord 0 = 0x0006DFB23C651A2F ∧
    (sveFexpaZ 64 128 sveFexpaSrcD2).getWord 1 = 0x000FA7C1819E90D8 ∧
    (sveFexpaZ 64 128 sveFexpaSrcD3).getWord 0 = 0x0010000000000000 ∧
    (sveFexpaZ 64 128 sveFexpaSrcD3).getWord 1 = 0x00102C9A3E778061 ∧
    (sveFexpaZ 64 128 sveFexpaSrcD4).getWord 0 = 0x0016A09E667F3BCD ∧
    (sveFexpaZ 64 128 sveFexpaSrcD4).getWord 1 = 0x7FF0000000000000 ∧
    (sveFexpaZ 64 128 sveFexpaSrcD5).getWord 0 = 0x0000000000000000 ∧
    (sveFexpaZ 64 128 sveFexpaSrcD5).getWord 1 = 0x7FF02C9A3E778061 ∧
    (sveFexpaZ 64 128 sveFexpaSrcD6).getWord 0 = 0x7FEFA7C1819E90D8 ∧
    (sveFexpaZ 64 128 sveFexpaSrcD6).getWord 1 = 0x7FF0000000000000 ∧
    (sveFexpaZ 64 128 sveFexpaSrcD7).getWord 0 = 0x1580000000000000 ∧
    (sveFexpaZ 64 128 sveFexpaSrcD7).getWord 1 = 0x7FFFA7C1819E90D8 := by
  decide +kernel

/-! SVE AES round and mix instructions AESE/AESD/AESMC/AESIMC. -/

theorem sve_aese_encodes :
    encode (.vFp (.misc (.sveAesRound false (x 0) (x 1)))) = 0x4522E020 := by
  decide +kernel

theorem sve_aesd_encodes :
    encode (.vFp (.misc (.sveAesRound true (x 0) (x 1)))) = 0x4522E420 := by
  decide +kernel

theorem sve_aesmc_encodes :
    encode (.vFp (.misc (.sveAesMix false (x 0)))) = 0x4520E000 := by
  decide +kernel

theorem sve_aesimc_encodes :
    encode (.vFp (.misc (.sveAesMix true (x 0)))) = 0x4520E400 := by
  decide +kernel

theorem sve_aese_z5_encodes :
    encode (.vFp (.misc (.sveAesRound false (x 5) (x 10)))) = 0x4522E145 := by
  decide +kernel

theorem sve_aesd_z5_encodes :
    encode (.vFp (.misc (.sveAesRound true (x 5) (x 10)))) = 0x4522E545 := by
  decide +kernel

theorem sve_aesmc_z5_encodes :
    encode (.vFp (.misc (.sveAesMix false (x 5)))) = 0x4520E005 := by
  decide +kernel

theorem sve_aesimc_z5_encodes :
    encode (.vFp (.misc (.sveAesMix true (x 5)))) = 0x4520E405 := by
  decide +kernel

theorem sve_aese_z31_encodes :
    encode (.vFp (.misc (.sveAesRound false (x 31) (x 31)))) = 0x4522E3FF := by
  decide +kernel

theorem sve_aesmc_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveAesRound false (x 5) (x 10))))) =
      some (.vFp (.misc (.sveAesRound false (x 5) (x 10)))) := by
  decide +kernel

theorem sve_aesd_roundtrip :
    decode? (encode (.vFp (.misc (.sveAesRound true (x 31) (x 31))))) =
      some (.vFp (.misc (.sveAesRound true (x 31) (x 31)))) := by
  decide +kernel

theorem sve_aesmc_roundtrip :
    decode? (encode (.vFp (.misc (.sveAesMix false (x 5))))) =
      some (.vFp (.misc (.sveAesMix false (x 5)))) := by
  decide +kernel

theorem sve_aesimc_roundtrip :
    decode? (encode (.vFp (.misc (.sveAesMix true (x 31))))) =
      some (.vFp (.misc (.sveAesMix true (x 31)))) := by
  decide +kernel

def sveAesSt0 : ZReg :=
  (ZReg.zero.setWord 0 0x0706050403020100).setWord 1 0x0F0E0D0C0B0A0908

def sveAesKey0 : ZReg :=
  (ZReg.zero.setWord 0 0x0000000000000000).setWord 1 0x0000000000000000

def sveAesSt1 : ZReg :=
  (ZReg.zero.setWord 0 0x7766554433221100).setWord 1 0xFFEEDDCCBBAA9988

def sveAesKey1 : ZReg :=
  (ZReg.zero.setWord 0 0x1716151413121110).setWord 1 0x1F1E1D1C1B1A1918

def sveAesSt2 : ZReg :=
  (ZReg.zero.setWord 0 0x67452301EFBEADDE).setWord 1 0x98BADCFEEFCDAB89

def sveAesKey2 : ZReg :=
  (ZReg.zero.setWord 0 0xA6D2AE2816157E2B).setWord 1 0x3C4FCF098815F7AB

def sveAesSt256 : ZReg :=
  (((ZReg.zero.setWord 0 0x0706050403020100).setWord 1 0x0F0E0D0C0B0A0908).setWord 2 0x7766554433221100).setWord 3 0xFFEEDDCCBBAA9988

def sveAesKey256 : ZReg :=
  (((ZReg.zero.setWord 0 0x0000000000000000).setWord 1 0x0000000000000000).setWord 2 0x1716151413121110).setWord 3 0x1F1E1D1C1B1A1918

theorem sve_aes_semantics :
    (sveAesRoundZ false 128 sveAesSt0 sveAesKey0).getWord 0 = 0x7BAB01F276676B63 ∧
    (sveAesRoundZ false 128 sveAesSt0 sveAesKey0).getWord 1 = 0x2B6F7CFEC577D730 ∧
    (sveAesRoundZ true 128 sveAesSt0 sveAesKey0).getWord 0 = 0x9ED7093038A3F352 ∧
    (sveAesRoundZ true 128 sveAesSt0 sveAesKey0).getWord 1 = 0xD5A54081FB6A36BF ∧
    (sveAesMixZ false 128 sveAesSt0).getWord 0 = 0x0104030605000702 ∧
    (sveAesMixZ false 128 sveAesSt0).getWord 1 = 0x090C0B0E0D080F0A ∧
    (sveAesMixZ true 128 sveAesSt0).getWord 0 = 0x090C0B0E0D080F0A ∧
    (sveAesMixZ true 128 sveAesSt0).getWord 1 = 0x0104030605000702 ∧
    (sveAesRoundZ false 128 sveAesSt1 sveAesKey1).getWord 0 = 0xB78CCD53E1E709CA ∧
    (sveAesRoundZ false 128 sveAesSt1 sveAesKey1).getWord 1 = 0xE0516370D004BA60 ∧
    (sveAesRoundZ true 128 sveAesSt1 sveAesKey1).getWord 0 = 0x4717526C90FC1F7C ∧
    (sveAesRoundZ true 128 sveAesSt1 sveAesKey1).getWord 1 = 0x54D03A60A0087296 ∧
    (sveAesMixZ false 128 sveAesSt1).getWord 0 = 0x1144336655007722 ∧
    (sveAesMixZ false 128 sveAesSt1).getWord 1 = 0x99CCBBEEDD88FFAA ∧
    (sveAesMixZ true 128 sveAesSt1).getWord 0 = 0x99CCBBEEDD88FFAA ∧
    (sveAesMixZ true 128 sveAesSt1).getWord 1 = 0x1144336655007722 ∧
    (sveAesRoundZ false 128 sveAesSt2 sveAesKey2).getWord 0 = 0x99E64AA549615DE6 ∧
    (sveAesRoundZ false 128 sveAesSt2 sveAesKey2).getWord 1 = 0x8588666878627D93 ∧
    (sveAesRoundZ true 128 sveAesSt2 sveAesKey2).getWord 0 = 0x0A77A94CDD2D8277 ∧
    (sveAesRoundZ true 128 sveAesSt2 sveAesKey2).getWord 1 = 0x6985A7261D0EB494 ∧
    (sveAesMixZ false 128 sveAesSt2).getWord 0 = 0xAB01EF45AF3EA91A ∧
    (sveAesMixZ false 128 sveAesSt2).getWord 1 = 0x54FE10BA238967CD ∧
    (sveAesMixZ true 128 sveAesSt2).getWord 0 = 0xA00AE44EB7AEB18A ∧
    (sveAesMixZ true 128 sveAesSt2).getWord 1 = 0x5FF51BB128826CC6 ∧
    (sveAesRoundZ false 256 sveAesSt256 sveAesKey256).getWord 0 = 0x7BAB01F276676B63 ∧
    (sveAesRoundZ false 256 sveAesSt256 sveAesKey256).getWord 1 = 0x2B6F7CFEC577D730 ∧
    (sveAesRoundZ false 256 sveAesSt256 sveAesKey256).getWord 2 = 0xB78CCD53E1E709CA ∧
    (sveAesRoundZ false 256 sveAesSt256 sveAesKey256).getWord 3 = 0xE0516370D004BA60 ∧
    (sveAesRoundZ true 256 sveAesSt256 sveAesKey256).getWord 0 = 0x9ED7093038A3F352 ∧
    (sveAesRoundZ true 256 sveAesSt256 sveAesKey256).getWord 1 = 0xD5A54081FB6A36BF ∧
    (sveAesRoundZ true 256 sveAesSt256 sveAesKey256).getWord 2 = 0x4717526C90FC1F7C ∧
    (sveAesRoundZ true 256 sveAesSt256 sveAesKey256).getWord 3 = 0x54D03A60A0087296 ∧
    (sveAesMixZ false 256 sveAesSt256).getWord 0 = 0x0104030605000702 ∧
    (sveAesMixZ false 256 sveAesSt256).getWord 1 = 0x090C0B0E0D080F0A ∧
    (sveAesMixZ false 256 sveAesSt256).getWord 2 = 0x1144336655007722 ∧
    (sveAesMixZ false 256 sveAesSt256).getWord 3 = 0x99CCBBEEDD88FFAA ∧
    (sveAesMixZ true 256 sveAesSt256).getWord 0 = 0x090C0B0E0D080F0A ∧
    (sveAesMixZ true 256 sveAesSt256).getWord 1 = 0x0104030605000702 ∧
    (sveAesMixZ true 256 sveAesSt256).getWord 2 = 0x99CCBBEEDD88FFAA ∧
    (sveAesMixZ true 256 sveAesSt256).getWord 3 = 0x1144336655007722 := by
  decide +kernel

/-! SVE SM4E/SM4EKEY four-round transforms. -/

theorem sve_sm4e_encodes :
    encode (.vFp (.misc (.sveSm4e (x 0) (x 1)))) = 0x4523E020 := by
  decide +kernel

theorem sve_sm4e_z5_encodes :
    encode (.vFp (.misc (.sveSm4e (x 5) (x 10)))) = 0x4523E145 := by
  decide +kernel

theorem sve_sm4e_z31_encodes :
    encode (.vFp (.misc (.sveSm4e (x 31) (x 31)))) = 0x4523E3FF := by
  decide +kernel

theorem sve_sm4ekey_encodes :
    encode (.vFp (.misc (.sveSm4ekey (x 0) (x 0) (x 1)))) = 0x4521F000 := by
  decide +kernel

theorem sve_sm4ekey_z5_z10_z20_encodes :
    encode (.vFp (.misc (.sveSm4ekey (x 5) (x 10) (x 20)))) = 0x4534F145 := by
  decide +kernel

theorem sve_sm4ekey_z31_encodes :
    encode (.vFp (.misc (.sveSm4ekey (x 31) (x 31) (x 31)))) = 0x453FF3FF := by
  decide +kernel

theorem sve_sm4ekey_z0_z1_z2_encodes :
    encode (.vFp (.misc (.sveSm4ekey (x 0) (x 1) (x 2)))) = 0x4522F020 := by
  decide +kernel

theorem sve_sm4e_roundtrip :
    decode? (encode (.vFp (.misc (.sveSm4e (x 5) (x 10))))) =
      some (.vFp (.misc (.sveSm4e (x 5) (x 10)))) := by
  decide +kernel

theorem sve_sm4ekey_roundtrip :
    decode? (encode (.vFp (.misc (.sveSm4ekey (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveSm4ekey (x 5) (x 10) (x 20)))) := by
  decide +kernel

def sveSm4St0 : ZReg :=
  (ZReg.zero.setWord 0 0x0000000000000000).setWord 1 0x0000000000000000

def sveSm4Key0 : ZReg :=
  (ZReg.zero.setWord 0 0x0000000000000000).setWord 1 0x0000000000000000

def sveSm4St1 : ZReg :=
  (ZReg.zero.setWord 0 0x0000000000000000).setWord 1 0x0000000000000000

def sveSm4Key1 : ZReg :=
  (ZReg.zero.setWord 0 0x0000000000000000).setWord 1 0x0000000000000000

def sveSm4St2 : ZReg :=
  (ZReg.zero.setWord 0 0x0000000200000001).setWord 1 0x0000000400000003

def sveSm4Key2 : ZReg :=
  (ZReg.zero.setWord 0 0x0000000000000000).setWord 1 0x0000000000000000

def sveSm4St3 : ZReg :=
  (ZReg.zero.setWord 0 0x0000000200000001).setWord 1 0x0000000400000003

def sveSm4Key3 : ZReg :=
  (ZReg.zero.setWord 0 0x0000000000000000).setWord 1 0x0000000000000000

def sveSm4St4 : ZReg :=
  (ZReg.zero.setWord 0 0x0000000200000001).setWord 1 0x0000000400000003

def sveSm4Key4 : ZReg :=
  (ZReg.zero.setWord 0 0x0000000600000005).setWord 1 0x0000000800000007

def sveSm4St5 : ZReg :=
  (ZReg.zero.setWord 0 0x0000000200000001).setWord 1 0x0000000400000003

def sveSm4Key5 : ZReg :=
  (ZReg.zero.setWord 0 0x0000000600000005).setWord 1 0x0000000800000007

def sveSm4St6 : ZReg :=
  (ZReg.zero.setWord 0 0x89ABCDEF01234567).setWord 1 0x76543210FEDCBA98

def sveSm4Key6 : ZReg :=
  (ZReg.zero.setWord 0 0x0000000000000000).setWord 1 0x0000000000000000

def sveSm4St7 : ZReg :=
  (ZReg.zero.setWord 0 0x89ABCDEF01234567).setWord 1 0x76543210FEDCBA98

def sveSm4Key7 : ZReg :=
  (ZReg.zero.setWord 0 0x0000000000000000).setWord 1 0x0000000000000000

theorem sve_sm4_semantics :
    (sveSm4RoundsZ false 128 sveSm4St0 sveSm4Key0).getWord 0 = 0x2D2D2D2D5B5B5B5B ∧
    (sveSm4RoundsZ false 128 sveSm4St0 sveSm4Key0).getWord 1 = 0xC7C7C7C79C9C9C9C ∧
    (sveSm4RoundsZ true 128 sveSm4St1 sveSm4Key1).getWord 0 = 0xA7A7A7A767676767 ∧
    (sveSm4RoundsZ true 128 sveSm4St1 sveSm4Key1).getWord 1 = 0x4C4C4C4CFAFAFAFA ∧
    (sveSm4RoundsZ false 128 sveSm4St2 sveSm4Key2).getWord 0 = 0x898CE8D16C8787B1 ∧
    (sveSm4RoundsZ false 128 sveSm4St2 sveSm4Key2).getWord 1 = 0xE78057BAB9CD8D38 ∧
    (sveSm4RoundsZ true 128 sveSm4St3 sveSm4Key3).getWord 0 = 0x7B82D50F7CE18751 ∧
    (sveSm4RoundsZ true 128 sveSm4St3 sveSm4Key3).getWord 1 = 0xF71D02DCE0A4D8A7 ∧
    (sveSm4RoundsZ false 128 sveSm4St4 sveSm4Key4).getWord 0 = 0x2D2D2D2F5B5B5B5A ∧
    (sveSm4RoundsZ false 128 sveSm4St4 sveSm4Key4).getWord 1 = 0xA05E5E3D9C9C9C9F ∧
    (sveSm4RoundsZ true 128 sveSm4St5 sveSm4Key5).getWord 0 = 0xA7A7A7A567676766 ∧
    (sveSm4RoundsZ true 128 sveSm4St5 sveSm4Key5).getWord 1 = 0x085D4CC0FAFAFAF9 ∧
    (sveSm4RoundsZ false 128 sveSm4St6 sveSm4Key6).getWord 0 = 0xBF93C8556FD2C5AE ∧
    (sveSm4RoundsZ false 128 sveSm4St6 sveSm4Key6).getWord 1 = 0x17B3893975ED37C0 ∧
    (sveSm4RoundsZ true 128 sveSm4St7 sveSm4Key7).getWord 0 = 0x63B1FA75CEEB1EE2 ∧
    (sveSm4RoundsZ true 128 sveSm4St7 sveSm4Key7).getWord 1 = 0x9E704BA4B90F7555 := by
  decide +kernel

def sveSm4St256_0 : ZReg :=
  (((ZReg.zero.setWord 0 0x0000000000000000).setWord 1 0x0000000000000000).setWord 2 0x0000000200000001).setWord 3 0x0000000400000003

def sveSm4Key256_0 : ZReg :=
  (((ZReg.zero.setWord 0 0x0000000000000000).setWord 1 0x0000000000000000).setWord 2 0x0000000000000000).setWord 3 0x0000000000000000

def sveSm4St256_1 : ZReg :=
  (((ZReg.zero.setWord 0 0x0000000000000000).setWord 1 0x0000000000000000).setWord 2 0x0000000200000001).setWord 3 0x0000000400000003

def sveSm4Key256_1 : ZReg :=
  (((ZReg.zero.setWord 0 0x0000000000000000).setWord 1 0x0000000000000000).setWord 2 0x0000000000000000).setWord 3 0x0000000000000000

theorem sve_sm4_vl256_semantics :
    (sveSm4RoundsZ false 256 sveSm4St256_0 sveSm4Key256_0).getWord 0 = 0x2D2D2D2D5B5B5B5B ∧
    (sveSm4RoundsZ false 256 sveSm4St256_0 sveSm4Key256_0).getWord 1 = 0xC7C7C7C79C9C9C9C ∧
    (sveSm4RoundsZ false 256 sveSm4St256_0 sveSm4Key256_0).getWord 2 = 0x898CE8D16C8787B1 ∧
    (sveSm4RoundsZ false 256 sveSm4St256_0 sveSm4Key256_0).getWord 3 = 0xE78057BAB9CD8D38 ∧
    (sveSm4RoundsZ true 256 sveSm4St256_1 sveSm4Key256_1).getWord 0 = 0xA7A7A7A767676767 ∧
    (sveSm4RoundsZ true 256 sveSm4St256_1 sveSm4Key256_1).getWord 1 = 0x4C4C4C4CFAFAFAFA ∧
    (sveSm4RoundsZ true 256 sveSm4St256_1 sveSm4Key256_1).getWord 2 = 0x7B82D50F7CE18751 ∧
    (sveSm4RoundsZ true 256 sveSm4St256_1 sveSm4Key256_1).getWord 3 = 0xF71D02DCE0A4D8A7 := by
  decide +kernel

/-! SVE2 SHA3 RAX1 rotate-and-XOR for 64-bit lanes. -/

theorem sve_rax1_encodes :
    encode (.vFp (.misc (.sveRax1 (x 0) (x 1) (x 2)))) = 0x4522F420 := by
  decide +kernel

theorem sve_rax1_z5_encodes :
    encode (.vFp (.misc (.sveRax1 (x 5) (x 5) (x 10)))) = 0x452AF4A5 := by
  decide +kernel

theorem sve_rax1_z31_encodes :
    encode (.vFp (.misc (.sveRax1 (x 31) (x 31) (x 31)))) = 0x453FF7FF := by
  decide +kernel

theorem sve_rax1_roundtrip :
    decode? (encode (.vFp (.misc (.sveRax1 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveRax1 (x 5) (x 10) (x 20)))) := by
  decide +kernel

def sveRax1A0 : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x0123456789ABCDEF
  z.setLane 64 1 0xFEDCBA9876543210

def sveRax1B0 : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x1111111111111111
  z.setLane 64 1 0x8000000000000000

def sveRax1A1 : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x0000000000000000
  z.setLane 64 1 0x0000000000000000

def sveRax1B1 : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x0000000000000000
  z.setLane 64 1 0x0000000000000000

def sveRax1A2 : ZReg :=
  let z := ZReg.zero.setLane 64 0 0xFFFFFFFFFFFFFFFF
  z.setLane 64 1 0x8000000000000000

def sveRax1B2 : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x0000000000000001
  z.setLane 64 1 0x4000000000000000

def sveRax1A3 : ZReg :=
  let z := ZReg.zero.setLane 64 0 0xDEADBEEFCAFEBABE
  z.setLane 64 1 0x0011223344556677

def sveRax1B3 : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x8000000000000001
  z.setLane 64 1 0xFEDCBA9876543210

theorem sve_rax1_semantics :
    (sveRax1Z 128 sveRax1A0 sveRax1B0).getWord 0 = 0x23016745AB89EFCD ∧
    (sveRax1Z 128 sveRax1A0 sveRax1B0).getWord 1 = 0xFEDCBA9876543211 ∧
    (sveRax1Z 128 sveRax1A1 sveRax1B1).getWord 0 = 0x0000000000000000 ∧
    (sveRax1Z 128 sveRax1A1 sveRax1B1).getWord 1 = 0x0000000000000000 ∧
    (sveRax1Z 128 sveRax1A2 sveRax1B2).getWord 0 = 0xFFFFFFFFFFFFFFFD ∧
    (sveRax1Z 128 sveRax1A2 sveRax1B2).getWord 1 = 0x0000000000000000 ∧
    (sveRax1Z 128 sveRax1A3 sveRax1B3).getWord 0 = 0xDEADBEEFCAFEBABD ∧
    (sveRax1Z 128 sveRax1A3 sveRax1B3).getWord 1 = 0xFDA85703A8FD0256 := by
  decide +kernel

/-! SVE2 i8mm matrix multiply-accumulate SMMLA/UMMLA/USMMLA. -/

theorem sve_smmla_encodes :
    encode (.vFp (.misc (.sveMmla .smmla (x 0) (x 1) (x 2)))) = 0x45029820 := by
  decide +kernel

theorem sve_ummla_encodes :
    encode (.vFp (.misc (.sveMmla .ummla (x 0) (x 1) (x 2)))) = 0x45C29820 := by
  decide +kernel

theorem sve_usmmla_encodes :
    encode (.vFp (.misc (.sveMmla .usmmla (x 0) (x 1) (x 2)))) = 0x45829820 := by
  decide +kernel

theorem sve_smmla_z5_encodes :
    encode (.vFp (.misc (.sveMmla .smmla (x 5) (x 10) (x 20)))) = 0x45149945 := by
  decide +kernel

theorem sve_ummla_z5_encodes :
    encode (.vFp (.misc (.sveMmla .ummla (x 5) (x 10) (x 20)))) = 0x45D49945 := by
  decide +kernel

theorem sve_usmmla_z5_encodes :
    encode (.vFp (.misc (.sveMmla .usmmla (x 5) (x 10) (x 20)))) = 0x45949945 := by
  decide +kernel

theorem sve_smmla_z31_encodes :
    encode (.vFp (.misc (.sveMmla .smmla (x 31) (x 31) (x 31)))) = 0x451F9BFF := by
  decide +kernel

theorem sve_smmla_roundtrip :
    decode? (encode (.vFp (.misc (.sveMmla .smmla (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveMmla .smmla (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_ummla_roundtrip :
    decode? (encode (.vFp (.misc (.sveMmla .ummla (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveMmla .ummla (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_usmmla_roundtrip :
    decode? (encode (.vFp (.misc (.sveMmla .usmmla (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveMmla .usmmla (x 5) (x 10) (x 20)))) := by
  decide +kernel

def sveMmlaA0 : ZReg :=
  (ZReg.zero.setWord 0 0x2C3447727D8C0C39).setWord 1 0x650D776F2F0F10D8

def sveMmlaB0 : ZReg :=
  (ZReg.zero.setWord 0 0xAED851038EE570D6).setWord 1 0x31C22F34AC6E4F8E

def sveMmlaAcc0 : ZReg :=
  (ZReg.zero.setWord 0 0x11CE5DD2EC1B8CA1).setWord 1 0xC5E7CE8AA9488D99

def sveMmlaA1 : ZReg :=
  (ZReg.zero.setWord 0 0x53BAE88EC2337728).setWord 1 0x537D5724886BB5BD

def sveMmlaB1 : ZReg :=
  (ZReg.zero.setWord 0 0x10751CA6708AC2EC).setWord 1 0xFF6CA16C2189CDA1

def sveMmlaAcc1 : ZReg :=
  (ZReg.zero.setWord 0 0x43CF2FDE757750A9).setWord 1 0x663F1C9795A76D79

def sveMmlaA2 : ZReg :=
  (ZReg.zero.setWord 0 0x514E38182EFC4670).setWord 1 0x3A0580EFC3C520D8

def sveMmlaB2 : ZReg :=
  (ZReg.zero.setWord 0 0x01E850DE9639AE88).setWord 1 0x52BF4E6598365B86

def sveMmlaAcc2 : ZReg :=
  (ZReg.zero.setWord 0 0x04FC6D8252FBE43B).setWord 1 0x4EB93EFFEDD96831

def sveMmlaA3 : ZReg :=
  (ZReg.zero.setWord 0 0x414023F82B287B1D).setWord 1 0xCC9F666CD88754F3

def sveMmlaB3 : ZReg :=
  (ZReg.zero.setWord 0 0xAD20737E3DE7E0BF).setWord 1 0x22751E240370750A

def sveMmlaAcc3 : ZReg :=
  (ZReg.zero.setWord 0 0xDC1110C1E7C99B26).setWord 1 0xAB4220A73CEDDF2D

def sveMmlaA4 : ZReg :=
  (ZReg.zero.setWord 0 0x3061D0F27CF2436D).setWord 1 0x321BEFD2D8B5DC31

def sveMmlaB4 : ZReg :=
  (ZReg.zero.setWord 0 0xE561627F37ADCE1F).setWord 1 0xE2267FEC8E5DD847

def sveMmlaAcc4 : ZReg :=
  (ZReg.zero.setWord 0 0x3C835DC019108BE5).setWord 1 0x7B3A4E3E680AC07A

def sveMmlaA5 : ZReg :=
  (ZReg.zero.setWord 0 0xE887C701C2541ECD).setWord 1 0x1D6F97614FF9D892

def sveMmlaB5 : ZReg :=
  (ZReg.zero.setWord 0 0x291D50F4191DA01F).setWord 1 0x147E3DCE7822235F

def sveMmlaAcc5 : ZReg :=
  (ZReg.zero.setWord 0 0x85D516959E8FC965).setWord 1 0xB758588DEF48E8D5

def sveMmlaA6 : ZReg :=
  (ZReg.zero.setWord 0 0x25A1EA9943CA877A).setWord 1 0xB243876D2533EA04

def sveMmlaB6 : ZReg :=
  (ZReg.zero.setWord 0 0x049AE05091BD7D23).setWord 1 0x8B4F363B87443599

def sveMmlaAcc6 : ZReg :=
  (ZReg.zero.setWord 0 0xDA587E8A57C700AA).setWord 1 0x0D01280F81627CF1

def sveMmlaA7 : ZReg :=
  (ZReg.zero.setWord 0 0x528642AA01168DD8).setWord 1 0xBD124C263904DAE2

def sveMmlaB7 : ZReg :=
  (ZReg.zero.setWord 0 0xB714BA9D1541DC4B).setWord 1 0x53794FD0B5347F6B

def sveMmlaAcc7 : ZReg :=
  (ZReg.zero.setWord 0 0xE1A47E10CF8EBC5A).setWord 1 0xEE49F3290658663A

def sveMmlaA8 : ZReg :=
  (ZReg.zero.setWord 0 0x71F013C33751887F).setWord 1 0x620C72749CB3EB66

def sveMmlaB8 : ZReg :=
  (ZReg.zero.setWord 0 0xA9CCB38E238EA8CC).setWord 1 0xDE3713875B853B0E

def sveMmlaAcc8 : ZReg :=
  (ZReg.zero.setWord 0 0x1D9AF659C9535B63).setWord 1 0x6FA1773530A900AD

theorem sve_mmla_semantics :
    (sveMmlaZ .smmla 128 sveMmlaAcc0 sveMmlaA0 sveMmlaB0).getWord 0 = 0x11CE0D4DEC1B5EAE ∧
    (sveMmlaZ .smmla 128 sveMmlaAcc0 sveMmlaA0 sveMmlaB0).getWord 1 = 0xC5E818E4A9488938 ∧
    (sveMmlaZ .smmla 128 sveMmlaAcc1 sveMmlaA1 sveMmlaB1).getWord 0 = 0x43CEA493757708BB ∧
    (sveMmlaZ .smmla 128 sveMmlaAcc1 sveMmlaA1 sveMmlaB1).getWord 1 = 0x663F268095A75A3A ∧
    (sveMmlaZ .smmla 128 sveMmlaAcc2 sveMmlaA2 sveMmlaB2).getWord 0 = 0x04FC5E2852FB8CB0 ∧
    (sveMmlaZ .smmla 128 sveMmlaAcc2 sveMmlaA2 sveMmlaB2).getWord 1 = 0x4EB94D5FEDD956D4 ∧
    (sveMmlaZ .ummla 128 sveMmlaAcc3 sveMmlaA3 sveMmlaB3).getWord 0 = 0xDC11A8F7E7CB0876 ∧
    (sveMmlaZ .ummla 128 sveMmlaAcc3 sveMmlaA3 sveMmlaB3).getWord 1 = 0xAB430D083CF08BF9 ∧
    (sveMmlaZ .ummla 128 sveMmlaAcc4 sveMmlaA4 sveMmlaB4).getWord 0 = 0x3C85D0431912A48F ∧
    (sveMmlaZ .ummla 128 sveMmlaAcc4 sveMmlaA4 sveMmlaB4).getWord 1 = 0x7B3D3755680D1ACB ∧
    (sveMmlaZ .ummla 128 sveMmlaAcc5 sveMmlaA5 sveMmlaB5).getWord 0 = 0x85D651A59E908505 ∧
    (sveMmlaZ .ummla 128 sveMmlaAcc5 sveMmlaA5 sveMmlaB5).getWord 1 = 0xB7599D4CEF4A424B ∧
    (sveMmlaZ .usmmla 128 sveMmlaAcc6 sveMmlaA6 sveMmlaB6).getWord 0 = 0xDA58F4C957C6D456 ∧
    (sveMmlaZ .usmmla 128 sveMmlaAcc6 sveMmlaA6 sveMmlaB6).getWord 1 = 0x0D014BE08162CBA1 ∧
    (sveMmlaZ .usmmla 128 sveMmlaAcc7 sveMmlaA7 sveMmlaB7).getWord 0 = 0xE1A570E2CF8E8CC5 ∧
    (sveMmlaZ .usmmla 128 sveMmlaAcc7 sveMmlaA7 sveMmlaB7).getWord 1 = 0xEE4B03FF06583782 ∧
    (sveMmlaZ .usmmla 128 sveMmlaAcc8 sveMmlaA8 sveMmlaB8).getWord 0 = 0x1D9AD311C9524296 ∧
    (sveMmlaZ .usmmla 128 sveMmlaAcc8 sveMmlaA8 sveMmlaB8).getWord 1 = 0x6FA15B9730A7E71B := by
  decide +kernel

def sveMmlaA256_0 : ZReg :=
  (((ZReg.zero.setWord 0 0x993FA0A923DCBA64).setWord 1 0xD7624197CEA7D19E).setWord 2 0x6B929B00CF9A59C2).setWord 3 0x56F26DE2E2EEA4DC

def sveMmlaB256_0 : ZReg :=
  (((ZReg.zero.setWord 0 0x65739E782FAB912B).setWord 1 0xD4E925F37D170C4B).setWord 2 0x36024B7CCCFDC463).setWord 3 0xE93E7F19ED5A70D9

def sveMmlaAcc256_0 : ZReg :=
  (((ZReg.zero.setWord 0 0x7337C599DC8AEE30).setWord 1 0x3D3F3799C074718E).setWord 2 0xB6AAE05B709B7D97).setWord 3 0x55FA1AB83C07C574

def sveMmlaA256_1 : ZReg :=
  (((ZReg.zero.setWord 0 0x206D4EC4764D4629).setWord 1 0xD7691FD4EEA9D0D4).setWord 2 0xC798B403F4C20AC7).setWord 3 0x0EF8DF8B70F970D6

def sveMmlaB256_1 : ZReg :=
  (((ZReg.zero.setWord 0 0xC90D41EF54CFACC7).setWord 1 0x85195DEC45DB2A0D).setWord 2 0x8EC2ACA7E86CA7C2).setWord 3 0x72B31A09F02981D7

def sveMmlaAcc256_1 : ZReg :=
  (((ZReg.zero.setWord 0 0xA6D964A3A66FD7F7).setWord 1 0xF319C125C1156D6D).setWord 2 0x205004942702878B).setWord 3 0x37CC863BAB61A7B1

def sveMmlaA256_2 : ZReg :=
  (((ZReg.zero.setWord 0 0x0D379F533A55BC83).setWord 1 0x9A347C2665CBC09F).setWord 2 0x06AE23BDDBB1153D).setWord 3 0xDE4EEBB9DD36FAD7

def sveMmlaB256_2 : ZReg :=
  (((ZReg.zero.setWord 0 0x7DA589DFEEF78A5A).setWord 1 0x0EACC2ED7CE68E2C).setWord 2 0xAE84B56CF95DA6FD).setWord 3 0xFAD07B2B61058D8F

def sveMmlaAcc256_2 : ZReg :=
  (((ZReg.zero.setWord 0 0x046A0DF5B63B4DC3).setWord 1 0x3E493F434B5305E5).setWord 2 0x58007C025E781FD7).setWord 3 0x7428A6568CE6424D

theorem sve_mmla_vl256_semantics :
    (sveMmlaZ .smmla 256 sveMmlaAcc256_0 sveMmlaA256_0 sveMmlaB256_0).getWord 0 = 0x7337F00EDC8B1F59 ∧
    (sveMmlaZ .smmla 256 sveMmlaAcc256_0 sveMmlaA256_0 sveMmlaB256_0).getWord 1 = 0x3D3F053EC0745B97 ∧
    (sveMmlaZ .smmla 256 sveMmlaAcc256_0 sveMmlaA256_0 sveMmlaB256_0).getWord 2 = 0xB6AA9A28709B5406 ∧
    (sveMmlaZ .smmla 256 sveMmlaAcc256_0 sveMmlaA256_0 sveMmlaB256_0).getWord 3 = 0x55FA1BE13C07F6D5 ∧
    (sveMmlaZ .ummla 256 sveMmlaAcc256_1 sveMmlaA256_1 sveMmlaB256_1).getWord 0 = 0xA6DAC02CA671754C ∧
    (sveMmlaZ .ummla 256 sveMmlaAcc256_1 sveMmlaA256_1 sveMmlaB256_1).getWord 1 = 0xF31C0769C118F0A7 ∧
    (sveMmlaZ .ummla 256 sveMmlaAcc256_1 sveMmlaA256_1 sveMmlaB256_1).getWord 2 = 0x205289DA2705B04E ∧
    (sveMmlaZ .ummla 256 sveMmlaAcc256_1 sveMmlaA256_1 sveMmlaB256_1).getWord 3 = 0x37CED273AB6515AE ∧
    (sveMmlaZ .usmmla 256 sveMmlaAcc256_2 sveMmlaA256_2 sveMmlaB256_2).getWord 0 = 0x0469A636B63ABC48 ∧
    (sveMmlaZ .usmmla 256 sveMmlaAcc256_2 sveMmlaA256_2 sveMmlaB256_2).getWord 1 = 0x3E48F7E74B52D13A ∧
    (sveMmlaZ .usmmla 256 sveMmlaAcc256_2 sveMmlaA256_2 sveMmlaB256_2).getWord 2 = 0x5800BDE25E784155 ∧
    (sveMmlaZ .usmmla 256 sveMmlaAcc256_2 sveMmlaA256_2 sveMmlaB256_2).getWord 3 = 0x7428A8148CE591C6 := by
  decide +kernel

/-! SVE2 bitperm BEXT/BDEP/BGRP bit extraction, deposit and grouping. -/

theorem sve_bext_b_encodes :
    encode (.vFp (.misc (.sveBitperm .bext 8 (x 0) (x 1) (x 2)))) =
      0x4502B020 := by
  decide +kernel

theorem sve_bdep_b_encodes :
    encode (.vFp (.misc (.sveBitperm .bdep 8 (x 0) (x 1) (x 2)))) =
      0x4502B420 := by
  decide +kernel

theorem sve_bgrp_b_encodes :
    encode (.vFp (.misc (.sveBitperm .bgrp 8 (x 0) (x 1) (x 2)))) =
      0x4502B820 := by
  decide +kernel

theorem sve_bext_h_encodes :
    encode (.vFp (.misc (.sveBitperm .bext 16 (x 0) (x 1) (x 2)))) =
      0x4542B020 := by
  decide +kernel

theorem sve_bdep_h_encodes :
    encode (.vFp (.misc (.sveBitperm .bdep 16 (x 0) (x 1) (x 2)))) =
      0x4542B420 := by
  decide +kernel

theorem sve_bgrp_h_encodes :
    encode (.vFp (.misc (.sveBitperm .bgrp 16 (x 0) (x 1) (x 2)))) =
      0x4542B820 := by
  decide +kernel

theorem sve_bext_s_encodes :
    encode (.vFp (.misc (.sveBitperm .bext 32 (x 0) (x 1) (x 2)))) =
      0x4582B020 := by
  decide +kernel

theorem sve_bdep_s_encodes :
    encode (.vFp (.misc (.sveBitperm .bdep 32 (x 0) (x 1) (x 2)))) =
      0x4582B420 := by
  decide +kernel

theorem sve_bgrp_s_encodes :
    encode (.vFp (.misc (.sveBitperm .bgrp 32 (x 0) (x 1) (x 2)))) =
      0x4582B820 := by
  decide +kernel

theorem sve_bext_d_encodes :
    encode (.vFp (.misc (.sveBitperm .bext 64 (x 0) (x 1) (x 2)))) =
      0x45C2B020 := by
  decide +kernel

theorem sve_bdep_d_encodes :
    encode (.vFp (.misc (.sveBitperm .bdep 64 (x 0) (x 1) (x 2)))) =
      0x45C2B420 := by
  decide +kernel

theorem sve_bgrp_d_encodes :
    encode (.vFp (.misc (.sveBitperm .bgrp 64 (x 0) (x 1) (x 2)))) =
      0x45C2B820 := by
  decide +kernel

theorem sve_bext_z5_d_encodes :
    encode (.vFp (.misc (.sveBitperm .bext 64 (x 5) (x 10) (x 20)))) =
      0x45D4B145 := by
  decide +kernel

theorem sve_bdep_z5_d_encodes :
    encode (.vFp (.misc (.sveBitperm .bdep 64 (x 5) (x 10) (x 20)))) =
      0x45D4B545 := by
  decide +kernel

theorem sve_bgrp_z5_d_encodes :
    encode (.vFp (.misc (.sveBitperm .bgrp 64 (x 5) (x 10) (x 20)))) =
      0x45D4B945 := by
  decide +kernel

theorem sve_bext_z31_d_encodes :
    encode (.vFp (.misc (.sveBitperm .bext 64 (x 31) (x 31) (x 31)))) =
      0x45DFB3FF := by
  decide +kernel

theorem sve_bdep_z31_d_encodes :
    encode (.vFp (.misc (.sveBitperm .bdep 64 (x 31) (x 31) (x 31)))) =
      0x45DFB7FF := by
  decide +kernel

theorem sve_bgrp_z31_d_encodes :
    encode (.vFp (.misc (.sveBitperm .bgrp 64 (x 31) (x 31) (x 31)))) =
      0x45DFBBFF := by
  decide +kernel

theorem sve_bext_roundtrip :
    decode? (encode (.vFp (.misc (.sveBitperm .bext 32 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveBitperm .bext 32 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_bdep_roundtrip :
    decode? (encode (.vFp (.misc (.sveBitperm .bdep 32 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveBitperm .bdep 32 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_bgrp_roundtrip :
    decode? (encode (.vFp (.misc (.sveBitperm .bgrp 32 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveBitperm .bgrp 32 (x 5) (x 10) (x 20)))) := by
  decide +kernel

def sveBitpermZn : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x8133CC55F00F96AA
  z.setLane 64 1 0x9124BD42DBE7187E

def sveBitpermZm : ZReg :=
  let z := ZReg.zero.setLane 64 0 0x7E8155AAF00FCC5A
  z.setLane 64 1 0x785634126699C33C

theorem sve_bitperm_semantics :
    (sveBitpermZ .bext 8 128 sveBitpermZn sveBitpermZm).getWord 0 = 0x00010A000F0F0903 ∧
    (sveBitpermZ .bext 8 128 sveBitpermZn sveBitpermZm).getWord 1 = 0x020207010909000F ∧
    (sveBitpermZ .bdep 8 128 sveBitpermZn sveBitpermZm).getWord 0 = 0x02815022000F4848 ∧
    (sveBitpermZ .bdep 8 128 sveBitpermZn sveBitpermZm).getWord 1 = 0x0810241046198038 ∧
    (sveBitpermZ .bgrp 8 128 sveBitpermZn sveBitpermZm).getWord 0 = 0xC065AAF00F0F69C3 ∧
    (sveBitpermZ .bgrp 8 128 sveBitpermZn sveBitpermZm).getWord 1 = 0x9242AF41F9F9606F ∧
    (sveBitpermZ .bext 16 128 sveBitpermZn sveBitpermZm).getWord 0 = 0x000100A000FF0093 ∧
    (sveBitpermZ .bext 16 128 sveBitpermZn sveBitpermZm).getWord 1 = 0x0022001D0099000F ∧
    (sveBitpermZ .bdep 16 128 sveBitpermZn sveBitpermZm).getWord 0 = 0x18811122000F8848 ∧
    (sveBitpermZ .bdep 16 128 sveBitpermZn sveBitpermZm).getWord 1 = 0x1010001064194338 ∧
    (sveBitpermZ .bgrp 16 128 sveBitpermZn sveBitpermZm).getWord 0 = 0xD901AFA000FF6C93 ∧
    (sveBitpermZ .bgrp 16 128 sveBitpermZn sveBitpermZm).getWord 1 = 0x9422AA1DFF99660F ∧
    (sveBitpermZ .bext 32 128 sveBitpermZn sveBitpermZm).getWord 0 = 0x000001A00000FF93 ∧
    (sveBitpermZ .bext 32 128 sveBitpermZn sveBitpermZm).getWord 1 = 0x0000045D0000990F ∧
    (sveBitpermZ .bdep 32 128 sveBitpermZn sveBitpermZm).getWord 0 = 0x6600112290068848 ∧
    (sveBitpermZ .bdep 32 128 sveBitpermZn sveBitpermZm).getWord 1 = 0x7044001002804338 ∧
    (sveBitpermZ .bgrp 32 128 sveBitpermZn sveBitpermZm).getWord 0 = 0xD9AF01A0006CFF93 ∧
    (sveBitpermZ .bgrp 32 128 sveBitpermZn sveBitpermZm).getWord 1 = 0x94AA045DFF66990F ∧
    (sveBitpermZ .bext 64 128 sveBitpermZn sveBitpermZm).getWord 0 = 0x0000000001A0FF93 ∧
    (sveBitpermZ .bext 64 128 sveBitpermZn sveBitpermZm).getWord 1 = 0x00000000045D990F ∧
    (sveBitpermZ .bdep 64 128 sveBitpermZn sveBitpermZm).getWord 0 = 0x780000AA90068848 ∧
    (sveBitpermZ .bdep 64 128 sveBitpermZn sveBitpermZm).getWord 1 = 0x6856041202804338 ∧
    (sveBitpermZ .bgrp 64 128 sveBitpermZn sveBitpermZm).getWord 0 = 0xD9AF006C01A0FF93 ∧
    (sveBitpermZ .bgrp 64 128 sveBitpermZn sveBitpermZm).getWord 1 = 0x94AA1FECC45D990F := by
  decide +kernel

/-! SVE2 complex add CADD/SQCADD complex addition with 90/270 rotation. -/

theorem sve_cadd_b_90_encodes :
    encode (.vFp (.misc (.sveComplexAdd false false 8 (x 0) (x 2)))) =
      0x4500D840 := by
  decide +kernel

theorem sve_cadd_b_270_encodes :
    encode (.vFp (.misc (.sveComplexAdd false true 8 (x 0) (x 2)))) =
      0x4500DC40 := by
  decide +kernel

theorem sve_sqcadd_b_90_encodes :
    encode (.vFp (.misc (.sveComplexAdd true false 8 (x 0) (x 2)))) =
      0x4501D840 := by
  decide +kernel

theorem sve_sqcadd_b_270_encodes :
    encode (.vFp (.misc (.sveComplexAdd true true 8 (x 0) (x 2)))) =
      0x4501DC40 := by
  decide +kernel

theorem sve_cadd_h_90_encodes :
    encode (.vFp (.misc (.sveComplexAdd false false 16 (x 0) (x 2)))) =
      0x4540D840 := by
  decide +kernel

theorem sve_cadd_h_270_encodes :
    encode (.vFp (.misc (.sveComplexAdd false true 16 (x 0) (x 2)))) =
      0x4540DC40 := by
  decide +kernel

theorem sve_sqcadd_h_90_encodes :
    encode (.vFp (.misc (.sveComplexAdd true false 16 (x 0) (x 2)))) =
      0x4541D840 := by
  decide +kernel

theorem sve_sqcadd_h_270_encodes :
    encode (.vFp (.misc (.sveComplexAdd true true 16 (x 0) (x 2)))) =
      0x4541DC40 := by
  decide +kernel

theorem sve_cadd_s_90_encodes :
    encode (.vFp (.misc (.sveComplexAdd false false 32 (x 0) (x 2)))) =
      0x4580D840 := by
  decide +kernel

theorem sve_cadd_s_270_encodes :
    encode (.vFp (.misc (.sveComplexAdd false true 32 (x 0) (x 2)))) =
      0x4580DC40 := by
  decide +kernel

theorem sve_sqcadd_s_90_encodes :
    encode (.vFp (.misc (.sveComplexAdd true false 32 (x 0) (x 2)))) =
      0x4581D840 := by
  decide +kernel

theorem sve_sqcadd_s_270_encodes :
    encode (.vFp (.misc (.sveComplexAdd true true 32 (x 0) (x 2)))) =
      0x4581DC40 := by
  decide +kernel

theorem sve_cadd_d_90_encodes :
    encode (.vFp (.misc (.sveComplexAdd false false 64 (x 0) (x 2)))) =
      0x45C0D840 := by
  decide +kernel

theorem sve_cadd_d_270_encodes :
    encode (.vFp (.misc (.sveComplexAdd false true 64 (x 0) (x 2)))) =
      0x45C0DC40 := by
  decide +kernel

theorem sve_sqcadd_d_90_encodes :
    encode (.vFp (.misc (.sveComplexAdd true false 64 (x 0) (x 2)))) =
      0x45C1D840 := by
  decide +kernel

theorem sve_sqcadd_d_270_encodes :
    encode (.vFp (.misc (.sveComplexAdd true true 64 (x 0) (x 2)))) =
      0x45C1DC40 := by
  decide +kernel

theorem sve_cadd_z5_d_270_encodes :
    encode (.vFp (.misc (.sveComplexAdd false true 64 (x 5) (x 20)))) =
      0x45C0DE85 := by
  decide +kernel

theorem sve_sqcadd_z5_d_270_encodes :
    encode (.vFp (.misc (.sveComplexAdd true true 64 (x 5) (x 20)))) =
      0x45C1DE85 := by
  decide +kernel

theorem sve_cadd_z31_b_270_encodes :
    encode (.vFp (.misc (.sveComplexAdd false true 8 (x 31) (x 31)))) =
      0x4500DFFF := by
  decide +kernel

theorem sve_sqcadd_z31_d_90_encodes :
    encode (.vFp (.misc (.sveComplexAdd true false 64 (x 31) (x 31)))) =
      0x45C1DBFF := by
  decide +kernel

theorem sve_cadd_b_90_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexAdd false false 8 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveComplexAdd false false 8 (x 5) (x 10)))) := by
  decide +kernel

theorem sve_cadd_b_270_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexAdd false true 8 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveComplexAdd false true 8 (x 5) (x 10)))) := by
  decide +kernel

theorem sve_sqcadd_b_90_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexAdd true false 8 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveComplexAdd true false 8 (x 5) (x 10)))) := by
  decide +kernel

theorem sve_sqcadd_b_270_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexAdd true true 8 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveComplexAdd true true 8 (x 5) (x 10)))) := by
  decide +kernel

theorem sve_cadd_h_90_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexAdd false false 16 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveComplexAdd false false 16 (x 5) (x 10)))) := by
  decide +kernel

theorem sve_cadd_h_270_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexAdd false true 16 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveComplexAdd false true 16 (x 5) (x 10)))) := by
  decide +kernel

theorem sve_sqcadd_h_90_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexAdd true false 16 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveComplexAdd true false 16 (x 5) (x 10)))) := by
  decide +kernel

theorem sve_sqcadd_h_270_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexAdd true true 16 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveComplexAdd true true 16 (x 5) (x 10)))) := by
  decide +kernel

theorem sve_cadd_s_90_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexAdd false false 32 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveComplexAdd false false 32 (x 5) (x 10)))) := by
  decide +kernel

theorem sve_cadd_s_270_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexAdd false true 32 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveComplexAdd false true 32 (x 5) (x 10)))) := by
  decide +kernel

theorem sve_sqcadd_s_90_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexAdd true false 32 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveComplexAdd true false 32 (x 5) (x 10)))) := by
  decide +kernel

theorem sve_sqcadd_s_270_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexAdd true true 32 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveComplexAdd true true 32 (x 5) (x 10)))) := by
  decide +kernel

theorem sve_cadd_d_90_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexAdd false false 64 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveComplexAdd false false 64 (x 5) (x 10)))) := by
  decide +kernel

theorem sve_cadd_d_270_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexAdd false true 64 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveComplexAdd false true 64 (x 5) (x 10)))) := by
  decide +kernel

theorem sve_sqcadd_d_90_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexAdd true false 64 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveComplexAdd true false 64 (x 5) (x 10)))) := by
  decide +kernel

theorem sve_sqcadd_d_270_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexAdd true true 64 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveComplexAdd true true 64 (x 5) (x 10)))) := by
  decide +kernel

def sveComplexDstB : ZReg :=
  (ZReg.zero.setWord 0 0xCE329C64807FFE01).setWord 1 0x807F14ECF60AFF00

def sveComplexSrcB : ZReg :=
  (ZReg.zero.setWord 0 0x7F8078789C64140A).setWord 1 0xFF0128E29C640000

def sveComplexDstH : ZReg :=
  (ZReg.zero.setWord 0 0x80007FFFFFFE0001).setWord 1 0x00C8FF9C8AD07530

def sveComplexSrcH : ZReg :=
  (ZReg.zero.setWord 0 0xFF9C00640014000A).setWord 1 0x80007FFF4E204E20

def sveComplexDstS : ZReg :=
  (ZReg.zero.setWord 0 0xFFFFFFFE00000001).setWord 1 0x800000007FFFFFFF

def sveComplexSrcS : ZReg :=
  (ZReg.zero.setWord 0 0x000000140000000A).setWord 1 0xFFFFFF9C00000064

def sveComplexDstD : ZReg :=
  (ZReg.zero.setWord 0 0x7FFFFFFFFFFFFFFF).setWord 1 0x8000000000000000

def sveComplexSrcD : ZReg :=
  (ZReg.zero.setWord 0 0x0000000000000064).setWord 1 0xFFFFFFFFFFFFFF9C

theorem sve_complex_add_semantics :
    (sveComplexAddZ false false 8 128 sveComplexDstB sveComplexSrcB).getWord 0 = 0x4EB314ECE4E308ED ∧
    (sveComplexAddZ false false 8 128 sveComplexDstB sveComplexSrcB).getWord 1 = 0x8180F6C45A6EFF00 ∧
    (sveComplexAddZ false true 8 128 sveComplexDstB sveComplexSrcB).getWord 0 = 0x4EB124DC1C1BF415 ∧
    (sveComplexAddZ false true 8 128 sveComplexDstB sveComplexSrcB).getWord 1 = 0x7F7E321492A6FF00 ∧
    (sveComplexAddZ true false 8 128 sveComplexDstB sveComplexSrcB).getWord 0 = 0x80B314ECE47F08ED ∧
    (sveComplexAddZ true false 8 128 sveComplexDstB sveComplexSrcB).getWord 1 = 0x817FF6C45A6EFF00 ∧
    (sveComplexAddZ true true 8 128 sveComplexDstB sveComplexSrcB).getWord 0 = 0x4E7F807F801BF415 ∧
    (sveComplexAddZ true true 8 128 sveComplexDstB sveComplexSrcB).getWord 1 = 0x807E321492A6FF00 ∧
    (sveComplexAddZ false false 16 128 sveComplexDstH sveComplexSrcH).getWord 0 = 0x806480630008FFED ∧
    (sveComplexAddZ false false 16 128 sveComplexDstH sveComplexSrcH).getWord 1 = 0x80C77F9CD8F02710 ∧
    (sveComplexAddZ false true 16 128 sveComplexDstH sveComplexSrcH).getWord 0 = 0x7F9C7F9BFFF40015 ∧
    (sveComplexAddZ false true 16 128 sveComplexDstH sveComplexSrcH).getWord 1 = 0x80C97F9C3CB0C350 ∧
    (sveComplexAddZ true false 16 128 sveComplexDstH sveComplexSrcH).getWord 0 = 0x80647FFF0008FFED ∧
    (sveComplexAddZ true false 16 128 sveComplexDstH sveComplexSrcH).getWord 1 = 0x7FFF7F9CD8F02710 ∧
    (sveComplexAddZ true true 16 128 sveComplexDstH sveComplexSrcH).getWord 0 = 0x80007F9BFFF40015 ∧
    (sveComplexAddZ true true 16 128 sveComplexDstH sveComplexSrcH).getWord 1 = 0x80C9800080007FFF ∧
    (sveComplexAddZ false false 32 128 sveComplexDstS sveComplexSrcS).getWord 0 = 0x00000008FFFFFFED ∧
    (sveComplexAddZ false false 32 128 sveComplexDstS sveComplexSrcS).getWord 1 = 0x8000006480000063 ∧
    (sveComplexAddZ false true 32 128 sveComplexDstS sveComplexSrcS).getWord 0 = 0xFFFFFFF400000015 ∧
    (sveComplexAddZ false true 32 128 sveComplexDstS sveComplexSrcS).getWord 1 = 0x7FFFFF9C7FFFFF9B ∧
    (sveComplexAddZ true false 32 128 sveComplexDstS sveComplexSrcS).getWord 0 = 0x00000008FFFFFFED ∧
    (sveComplexAddZ true false 32 128 sveComplexDstS sveComplexSrcS).getWord 1 = 0x800000647FFFFFFF ∧
    (sveComplexAddZ true true 32 128 sveComplexDstS sveComplexSrcS).getWord 0 = 0xFFFFFFF400000015 ∧
    (sveComplexAddZ true true 32 128 sveComplexDstS sveComplexSrcS).getWord 1 = 0x800000007FFFFF9B ∧
    (sveComplexAddZ false false 64 128 sveComplexDstD sveComplexSrcD).getWord 0 = 0x8000000000000063 ∧
    (sveComplexAddZ false false 64 128 sveComplexDstD sveComplexSrcD).getWord 1 = 0x8000000000000064 ∧
    (sveComplexAddZ false true 64 128 sveComplexDstD sveComplexSrcD).getWord 0 = 0x7FFFFFFFFFFFFF9B ∧
    (sveComplexAddZ false true 64 128 sveComplexDstD sveComplexSrcD).getWord 1 = 0x7FFFFFFFFFFFFF9C ∧
    (sveComplexAddZ true false 64 128 sveComplexDstD sveComplexSrcD).getWord 0 = 0x7FFFFFFFFFFFFFFF ∧
    (sveComplexAddZ true false 64 128 sveComplexDstD sveComplexSrcD).getWord 1 = 0x8000000000000064 ∧
    (sveComplexAddZ true true 64 128 sveComplexDstD sveComplexSrcD).getWord 0 = 0x7FFFFFFFFFFFFF9B ∧
    (sveComplexAddZ true true 64 128 sveComplexDstD sveComplexSrcD).getWord 1 = 0x8000000000000000 := by
  decide +kernel

/-! SVE2 FP16/BF16 widening multiply-add FMLALB/FMLALT and BFMLALB/BFMLALT. -/

theorem fp16_bf16_cvt_cases :
    fp16ToFloat32Bits 0x3C00 = 0x3F800000 ∧
    fp16ToFloat32Bits 0xBC00 = 0xBF800000 ∧
    fp16ToFloat32Bits 0x0000 = 0x00000000 ∧
    fp16ToFloat32Bits 0x8000 = 0x80000000 ∧
    fp16ToFloat32Bits 0x0001 = 0x33800000 ∧
    fp16ToFloat32Bits 0x8001 = 0xB3800000 ∧
    fp16ToFloat32Bits 0x7C00 = 0x7F800000 ∧
    fp16ToFloat32Bits 0xFC00 = 0xFF800000 ∧
    fp16ToFloat32Bits 0x7E00 = 0x7FC00000 ∧
    bf16ToFloat32Bits 0x3F80 = 0x3F800000 ∧
    bf16ToFloat32Bits 0xBF80 = 0xBF800000 ∧
    bf16ToFloat32Bits 0x0001 = 0x00010000 := by
  decide +kernel

theorem sve_fmlalb_z0_encodes :
    encode (.vFp (.misc (.sveFpWideningFma false false (x 0) (x 2) (x 3)))) =
      0x64A38040 := by
  decide +kernel

theorem sve_fmlalt_z0_encodes :
    encode (.vFp (.misc (.sveFpWideningFma false true (x 0) (x 2) (x 3)))) =
      0x64A38440 := by
  decide +kernel

theorem sve_bfmlalb_z0_encodes :
    encode (.vFp (.misc (.sveFpWideningFma true false (x 0) (x 2) (x 3)))) =
      0x64E38040 := by
  decide +kernel

theorem sve_bfmlalt_z0_encodes :
    encode (.vFp (.misc (.sveFpWideningFma true true (x 0) (x 2) (x 3)))) =
      0x64E38440 := by
  decide +kernel

theorem sve_fmlalb_z5_encodes :
    encode (.vFp (.misc (.sveFpWideningFma false false (x 5) (x 10) (x 20)))) =
      0x64B48145 := by
  decide +kernel

theorem sve_bfmlalt_z5_encodes :
    encode (.vFp (.misc (.sveFpWideningFma true true (x 5) (x 10) (x 20)))) =
      0x64F48545 := by
  decide +kernel

theorem sve_fmlalb_z31_encodes :
    encode (.vFp (.misc (.sveFpWideningFma false false (x 31) (x 31) (x 31)))) =
      0x64BF83FF := by
  decide +kernel

theorem sve_bfmlalt_z31_encodes :
    encode (.vFp (.misc (.sveFpWideningFma true true (x 31) (x 31) (x 31)))) =
      0x64FF87FF := by
  decide +kernel

theorem sve_fmlalb_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpWideningFma false false (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveFpWideningFma false false (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_fmlalt_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpWideningFma false true (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveFpWideningFma false true (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_bfmlalb_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpWideningFma true false (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveFpWideningFma true false (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_bfmlalt_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpWideningFma true true (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveFpWideningFma true true (x 5) (x 10) (x 20)))) := by
  decide +kernel

def sveWidenFp16Zn : ZReg :=
  (ZReg.zero.setWord 0 0xBE00380040003C00).setWord 1 0xC000340042000000

def sveWidenFp16Zm : ZReg :=
  (ZReg.zero.setWord 0 0x380040003C004000).setWord 1 0x400040003C003C00

def sveWidenBf16Zn : ZReg :=
  (ZReg.zero.setWord 0 0xBFC03F0040003F80).setWord 1 0xC0003E8040400000

def sveWidenBf16Zm : ZReg :=
  (ZReg.zero.setWord 0 0x3F0040003F804000).setWord 1 0x400040003F803F80

def sveWidenAcc : ZReg :=
  (ZReg.zero.setWord 0 0x400000003F800000).setWord 1 0x4080000040400000

theorem sve_fp_widening_fma_semantics :
    (sveFpWideningFmaZ false false 128 sveWidenAcc sveWidenFp16Zn sveWidenFp16Zm).getWord 0 = 0x4040000040400000 ∧
    (sveFpWideningFmaZ false false 128 sveWidenAcc sveWidenFp16Zn sveWidenFp16Zm).getWord 1 = 0x4090000040400000 ∧
    (sveFpWideningFmaZ false true 128 sveWidenAcc sveWidenFp16Zn sveWidenFp16Zm).getWord 0 = 0x3FA0000040400000 ∧
    (sveFpWideningFmaZ false true 128 sveWidenAcc sveWidenFp16Zn sveWidenFp16Zm).getWord 1 = 0x0000000040C00000 ∧
    (sveFpWideningFmaZ true false 128 sveWidenAcc sveWidenBf16Zn sveWidenBf16Zm).getWord 0 = 0x4040000040400000 ∧
    (sveFpWideningFmaZ true false 128 sveWidenAcc sveWidenBf16Zn sveWidenBf16Zm).getWord 1 = 0x4090000040400000 ∧
    (sveFpWideningFmaZ true true 128 sveWidenAcc sveWidenBf16Zn sveWidenBf16Zm).getWord 0 = 0x3FA0000040400000 ∧
    (sveFpWideningFmaZ true true 128 sveWidenAcc sveWidenBf16Zn sveWidenBf16Zm).getWord 1 = 0x0000000040C00000 := by
  decide +kernel

/-! SVE2 BF16 dot product BFDOT and matrix multiply-accumulate BFMMLA. -/

theorem sve_bfdot_z0_encodes :
    encode (.vFp (.misc (.sveBfDot .vectors (x 0) (x 2) (x 3)))) =
      0x64638040 := by
  decide +kernel

theorem sve_bfdot_z5_encodes :
    encode (.vFp (.misc (.sveBfDot .vectors (x 5) (x 10) (x 20)))) =
      0x64748145 := by
  decide +kernel

theorem sve_bfdot_z31_encodes :
    encode (.vFp (.misc (.sveBfDot .vectors (x 31) (x 31) (x 31)))) =
      0x647F83FF := by
  decide +kernel

theorem sve_bfmmla_z0_encodes :
    encode (.vFp (.misc (.sveBfMmla (x 0) (x 2) (x 3)))) =
      0x6463E440 := by
  decide +kernel

theorem sve_bfmmla_z5_encodes :
    encode (.vFp (.misc (.sveBfMmla (x 5) (x 10) (x 20)))) =
      0x6474E545 := by
  decide +kernel

theorem sve_bfmmla_z31_encodes :
    encode (.vFp (.misc (.sveBfMmla (x 31) (x 31) (x 31)))) =
      0x647FE7FF := by
  decide +kernel

theorem sve_bfdot_roundtrip :
    decode? (encode (.vFp (.misc (.sveBfDot .vectors (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveBfDot .vectors (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_bfmmla_roundtrip :
    decode? (encode (.vFp (.misc (.sveBfMmla (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveBfMmla (x 5) (x 10) (x 20)))) := by
  decide +kernel

def sveBfDotZn : ZReg :=
  (ZReg.zero.setWord 0 0xBFC03F0040003F80).setWord 1 0xC0003E8040400000

def sveBfDotZm : ZReg :=
  (ZReg.zero.setWord 0 0x3F0040003F804000).setWord 1 0x400040003F803F80

def sveBfDotAcc : ZReg :=
  (ZReg.zero.setWord 0 0x400000003F800000).setWord 1 0x4080000040400000

def sveBfMmlaZn : ZReg :=
  (ZReg.zero.setWord 0 0x4080404040003F80).setWord 1 0x410040E040C040A0

def sveBfMmlaZm : ZReg :=
  (ZReg.zero.setWord 0 0x40A040C040E04100).setWord 1 0x3F80400040404080

def sveBfMmlaAcc : ZReg :=
  (ZReg.zero.setWord 0 0x41A0000041200000).setWord 1 0x4220000041F00000

theorem sve_bfdot_semantics :
    (sveBfDotZ 128 sveBfDotAcc sveBfDotZn sveBfDotZm).getWord 0 = 0x4010000040A00000 ∧
    (sveBfDotZ 128 sveBfDotAcc sveBfDotZn sveBfDotZm).getWord 1 = 0x3F00000040C00000 := by
  native_decide

theorem sve_bfmmla_semantics :
    (sveBfMmlaZ 128 sveBfMmlaAcc sveBfMmlaZn sveBfMmlaZm).getWord 0 = 0x42200000428C0000 ∧
    (sveBfMmlaZ 128 sveBfMmlaAcc sveBfMmlaZn sveBfMmlaZm).getWord 1 = 0x42C8000043420000 := by
  native_decide

/-! SVE2 BFCVT/BFCVTNT FP32-to-BF16 conversion with merge predicates. -/

theorem f32_to_bf16_cvt_cases :
    f32ToBf16Bits 0x3F800000 = 0x3F80 ∧
    f32ToBf16Bits 0x3F808000 = 0x3F80 ∧
    f32ToBf16Bits 0x3F818000 = 0x3F82 ∧
    f32ToBf16Bits 0xC0200000 = 0xC020 ∧
    f32ToBf16Bits 0x7F7F8000 = 0x7F80 ∧
    f32ToBf16Bits 0x7FC00000 = 0x7FC0 ∧
    f32ToBf16Bits 0x7F800001 = 0x7FC0 ∧
    f32ToBf16Bits 0x00000001 = 0x0000 ∧
    f32ToBf16Bits 0x80000000 = 0x8000 := by
  decide +kernel

theorem sve_bfcvt_z0_p1_encodes :
    encode (.vFp (.misc (.sveBfCvt false 1 (x 0) (x 2)))) =
      0x658AA440 := by
  decide +kernel

theorem sve_bfcvtnt_z0_p1_encodes :
    encode (.vFp (.misc (.sveBfCvt true 1 (x 0) (x 2)))) =
      0x648AA440 := by
  decide +kernel

theorem sve_bfcvt_z5_p6_encodes :
    encode (.vFp (.misc (.sveBfCvt false 6 (x 5) (x 20)))) =
      0x658ABA85 := by
  decide +kernel

theorem sve_bfcvtnt_z5_p6_encodes :
    encode (.vFp (.misc (.sveBfCvt true 6 (x 5) (x 20)))) =
      0x648ABA85 := by
  decide +kernel

theorem sve_bfcvt_z31_p7_encodes :
    encode (.vFp (.misc (.sveBfCvt false 7 (x 31) (x 31)))) =
      0x658ABFFF := by
  decide +kernel

theorem sve_bfcvtnt_z31_p7_encodes :
    encode (.vFp (.misc (.sveBfCvt true 7 (x 31) (x 31)))) =
      0x648ABFFF := by
  decide +kernel

theorem sve_bfcvt_roundtrip :
    decode? (encode (.vFp (.misc (.sveBfCvt false 5 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveBfCvt false 5 (x 5) (x 10)))) := by
  decide +kernel

theorem sve_bfcvtnt_roundtrip :
    decode? (encode (.vFp (.misc (.sveBfCvt true 5 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveBfCvt true 5 (x 5) (x 10)))) := by
  decide +kernel

def sveBfCvtSrc : ZReg :=
  (ZReg.zero.setWord 0 0x3F8180003F808000).setWord 1 0x3F810000C0200000

def sveBfCvtInit : ZReg :=
  (ZReg.zero.setWord 0 0xBBBBAAAABBBBAAAA).setWord 1 0xBBBBAAAABBBBAAAA

def sveBfCvtPredAll4 : PReg :=
  (((PReg.zero.setBit 0).setBit 4).setBit 8).setBit 12

def sveBfCvtPred2 : PReg :=
  (PReg.zero.setBit 0).setBit 4

theorem sve_bfcvt_semantics :
    (sveBfCvtZ false 128 sveBfCvtPredAll4 sveBfCvtInit sveBfCvtSrc).getWord 0 = 0x00003F8200003F80 ∧
    (sveBfCvtZ false 128 sveBfCvtPredAll4 sveBfCvtInit sveBfCvtSrc).getWord 1 = 0x00003F810000C020 ∧
    (sveBfCvtZ true 128 sveBfCvtPredAll4 sveBfCvtInit sveBfCvtSrc).getWord 0 = 0x3F82AAAA3F80AAAA ∧
    (sveBfCvtZ true 128 sveBfCvtPredAll4 sveBfCvtInit sveBfCvtSrc).getWord 1 = 0x3F81AAAAC020AAAA ∧
    (sveBfCvtZ false 128 sveBfCvtPred2 sveBfCvtInit sveBfCvtSrc).getWord 0 = 0x00003F8200003F80 ∧
    (sveBfCvtZ false 128 sveBfCvtPred2 sveBfCvtInit sveBfCvtSrc).getWord 1 = 0xBBBBAAAABBBBAAAA ∧
    (sveBfCvtZ true 128 sveBfCvtPred2 sveBfCvtInit sveBfCvtSrc).getWord 0 = 0x3F82AAAA3F80AAAA ∧
    (sveBfCvtZ true 128 sveBfCvtPred2 sveBfCvtInit sveBfCvtSrc).getWord 1 = 0xBBBBAAAABBBBAAAA := by
  decide +kernel

/-! SVE2 complex integer multiply-add CMLA/SQRDCMLAH. -/

theorem sve_cmla_b_0_encodes :
    encode (.vFp (.misc (.sveComplexMla false 8 0 (x 0) (x 2) (x 3)))) =
      0x44032040 := by
  decide +kernel

theorem sve_cmla_b_90_encodes :
    encode (.vFp (.misc (.sveComplexMla false 8 1 (x 0) (x 2) (x 3)))) =
      0x44032440 := by
  decide +kernel

theorem sve_cmla_b_180_encodes :
    encode (.vFp (.misc (.sveComplexMla false 8 2 (x 0) (x 2) (x 3)))) =
      0x44032840 := by
  decide +kernel

theorem sve_cmla_b_270_encodes :
    encode (.vFp (.misc (.sveComplexMla false 8 3 (x 0) (x 2) (x 3)))) =
      0x44032C40 := by
  decide +kernel

theorem sve_sqrdcmlah_b_0_encodes :
    encode (.vFp (.misc (.sveComplexMla true 8 0 (x 0) (x 2) (x 3)))) =
      0x44033040 := by
  decide +kernel

theorem sve_sqrdcmlah_b_90_encodes :
    encode (.vFp (.misc (.sveComplexMla true 8 1 (x 0) (x 2) (x 3)))) =
      0x44033440 := by
  decide +kernel

theorem sve_sqrdcmlah_b_180_encodes :
    encode (.vFp (.misc (.sveComplexMla true 8 2 (x 0) (x 2) (x 3)))) =
      0x44033840 := by
  decide +kernel

theorem sve_sqrdcmlah_b_270_encodes :
    encode (.vFp (.misc (.sveComplexMla true 8 3 (x 0) (x 2) (x 3)))) =
      0x44033C40 := by
  decide +kernel

theorem sve_cmla_h_0_encodes :
    encode (.vFp (.misc (.sveComplexMla false 16 0 (x 0) (x 2) (x 3)))) =
      0x44432040 := by
  decide +kernel

theorem sve_cmla_h_90_encodes :
    encode (.vFp (.misc (.sveComplexMla false 16 1 (x 0) (x 2) (x 3)))) =
      0x44432440 := by
  decide +kernel

theorem sve_cmla_h_180_encodes :
    encode (.vFp (.misc (.sveComplexMla false 16 2 (x 0) (x 2) (x 3)))) =
      0x44432840 := by
  decide +kernel

theorem sve_cmla_h_270_encodes :
    encode (.vFp (.misc (.sveComplexMla false 16 3 (x 0) (x 2) (x 3)))) =
      0x44432C40 := by
  decide +kernel

theorem sve_sqrdcmlah_h_0_encodes :
    encode (.vFp (.misc (.sveComplexMla true 16 0 (x 0) (x 2) (x 3)))) =
      0x44433040 := by
  decide +kernel

theorem sve_sqrdcmlah_h_90_encodes :
    encode (.vFp (.misc (.sveComplexMla true 16 1 (x 0) (x 2) (x 3)))) =
      0x44433440 := by
  decide +kernel

theorem sve_sqrdcmlah_h_180_encodes :
    encode (.vFp (.misc (.sveComplexMla true 16 2 (x 0) (x 2) (x 3)))) =
      0x44433840 := by
  decide +kernel

theorem sve_sqrdcmlah_h_270_encodes :
    encode (.vFp (.misc (.sveComplexMla true 16 3 (x 0) (x 2) (x 3)))) =
      0x44433C40 := by
  decide +kernel

theorem sve_cmla_s_0_encodes :
    encode (.vFp (.misc (.sveComplexMla false 32 0 (x 0) (x 2) (x 3)))) =
      0x44832040 := by
  decide +kernel

theorem sve_cmla_s_90_encodes :
    encode (.vFp (.misc (.sveComplexMla false 32 1 (x 0) (x 2) (x 3)))) =
      0x44832440 := by
  decide +kernel

theorem sve_cmla_s_180_encodes :
    encode (.vFp (.misc (.sveComplexMla false 32 2 (x 0) (x 2) (x 3)))) =
      0x44832840 := by
  decide +kernel

theorem sve_cmla_s_270_encodes :
    encode (.vFp (.misc (.sveComplexMla false 32 3 (x 0) (x 2) (x 3)))) =
      0x44832C40 := by
  decide +kernel

theorem sve_sqrdcmlah_s_0_encodes :
    encode (.vFp (.misc (.sveComplexMla true 32 0 (x 0) (x 2) (x 3)))) =
      0x44833040 := by
  decide +kernel

theorem sve_sqrdcmlah_s_90_encodes :
    encode (.vFp (.misc (.sveComplexMla true 32 1 (x 0) (x 2) (x 3)))) =
      0x44833440 := by
  decide +kernel

theorem sve_sqrdcmlah_s_180_encodes :
    encode (.vFp (.misc (.sveComplexMla true 32 2 (x 0) (x 2) (x 3)))) =
      0x44833840 := by
  decide +kernel

theorem sve_sqrdcmlah_s_270_encodes :
    encode (.vFp (.misc (.sveComplexMla true 32 3 (x 0) (x 2) (x 3)))) =
      0x44833C40 := by
  decide +kernel

theorem sve_cmla_d_0_encodes :
    encode (.vFp (.misc (.sveComplexMla false 64 0 (x 0) (x 2) (x 3)))) =
      0x44C32040 := by
  decide +kernel

theorem sve_cmla_d_90_encodes :
    encode (.vFp (.misc (.sveComplexMla false 64 1 (x 0) (x 2) (x 3)))) =
      0x44C32440 := by
  decide +kernel

theorem sve_cmla_d_180_encodes :
    encode (.vFp (.misc (.sveComplexMla false 64 2 (x 0) (x 2) (x 3)))) =
      0x44C32840 := by
  decide +kernel

theorem sve_cmla_d_270_encodes :
    encode (.vFp (.misc (.sveComplexMla false 64 3 (x 0) (x 2) (x 3)))) =
      0x44C32C40 := by
  decide +kernel

theorem sve_sqrdcmlah_d_0_encodes :
    encode (.vFp (.misc (.sveComplexMla true 64 0 (x 0) (x 2) (x 3)))) =
      0x44C33040 := by
  decide +kernel

theorem sve_sqrdcmlah_d_90_encodes :
    encode (.vFp (.misc (.sveComplexMla true 64 1 (x 0) (x 2) (x 3)))) =
      0x44C33440 := by
  decide +kernel

theorem sve_sqrdcmlah_d_180_encodes :
    encode (.vFp (.misc (.sveComplexMla true 64 2 (x 0) (x 2) (x 3)))) =
      0x44C33840 := by
  decide +kernel

theorem sve_sqrdcmlah_d_270_encodes :
    encode (.vFp (.misc (.sveComplexMla true 64 3 (x 0) (x 2) (x 3)))) =
      0x44C33C40 := by
  decide +kernel

theorem sve_cmla_z31_b_270_encodes :
    encode (.vFp (.misc (.sveComplexMla false 8 3 (x 31) (x 31) (x 31)))) =
      0x441F2FFF := by
  decide +kernel

theorem sve_sqrdcmlah_z31_d_270_encodes :
    encode (.vFp (.misc (.sveComplexMla true 64 3 (x 31) (x 31) (x 31)))) =
      0x44DF3FFF := by
  decide +kernel

theorem sve_cmla_z5_h_180_encodes :
    encode (.vFp (.misc (.sveComplexMla false 16 2 (x 5) (x 10) (x 20)))) =
      0x44542945 := by
  decide +kernel

theorem sve_sqrdcmlah_z5_s_90_encodes :
    encode (.vFp (.misc (.sveComplexMla true 32 1 (x 5) (x 10) (x 20)))) =
      0x44943545 := by
  decide +kernel

theorem sve_cmla_b_0_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexMla false 8 0 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveComplexMla false 8 0 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_cmla_b_90_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexMla false 8 1 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveComplexMla false 8 1 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_cmla_b_180_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexMla false 8 2 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveComplexMla false 8 2 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_cmla_b_270_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexMla false 8 3 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveComplexMla false 8 3 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_sqrdcmlah_b_0_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexMla true 8 0 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveComplexMla true 8 0 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_sqrdcmlah_b_90_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexMla true 8 1 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveComplexMla true 8 1 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_sqrdcmlah_b_180_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexMla true 8 2 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveComplexMla true 8 2 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_sqrdcmlah_b_270_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexMla true 8 3 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveComplexMla true 8 3 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_cmla_h_0_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexMla false 16 0 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveComplexMla false 16 0 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_cmla_h_90_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexMla false 16 1 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveComplexMla false 16 1 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_cmla_h_180_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexMla false 16 2 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveComplexMla false 16 2 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_cmla_h_270_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexMla false 16 3 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveComplexMla false 16 3 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_sqrdcmlah_h_0_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexMla true 16 0 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveComplexMla true 16 0 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_sqrdcmlah_h_90_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexMla true 16 1 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveComplexMla true 16 1 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_sqrdcmlah_h_180_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexMla true 16 2 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveComplexMla true 16 2 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_sqrdcmlah_h_270_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexMla true 16 3 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveComplexMla true 16 3 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_cmla_s_0_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexMla false 32 0 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveComplexMla false 32 0 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_cmla_s_90_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexMla false 32 1 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveComplexMla false 32 1 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_cmla_s_180_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexMla false 32 2 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveComplexMla false 32 2 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_cmla_s_270_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexMla false 32 3 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveComplexMla false 32 3 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_sqrdcmlah_s_0_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexMla true 32 0 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveComplexMla true 32 0 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_sqrdcmlah_s_90_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexMla true 32 1 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveComplexMla true 32 1 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_sqrdcmlah_s_180_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexMla true 32 2 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveComplexMla true 32 2 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_sqrdcmlah_s_270_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexMla true 32 3 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveComplexMla true 32 3 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_cmla_d_0_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexMla false 64 0 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveComplexMla false 64 0 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_cmla_d_90_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexMla false 64 1 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveComplexMla false 64 1 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_cmla_d_180_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexMla false 64 2 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveComplexMla false 64 2 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_cmla_d_270_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexMla false 64 3 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveComplexMla false 64 3 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_sqrdcmlah_d_0_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexMla true 64 0 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveComplexMla true 64 0 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_sqrdcmlah_d_90_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexMla true 64 1 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveComplexMla true 64 1 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_sqrdcmlah_d_180_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexMla true 64 2 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveComplexMla true 64 2 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_sqrdcmlah_d_270_roundtrip :
    decode? (encode (.vFp (.misc (.sveComplexMla true 64 3 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveComplexMla true 64 3 (x 5) (x 10) (x 20)))) := by
  decide +kernel

def sveComplexMlaZnB : ZReg :=
  (ZReg.zero.setWord 0 0x7F809C6407FB140A).setWord 1 0xC04080807F7FFF01

def sveComplexMlaZmB : ZReg :=
  (ZReg.zero.setWord 0 0x7F809C640504FD02).setWord 1 0x40C00202649C807F

def sveComplexMlaZdB : ZReg :=
  (ZReg.zero.setWord 0 0x7F80807FD81EFE01).setWord 1 0x02FF7F7F64880605

def sveComplexMlaZnH : ZReg :=
  (ZReg.zero.setWord 0 0x4E208AD007D003E8).setWord 1 0x162EFB2E80007FFF

def sveComplexMlaZmH : ZReg :=
  (ZReg.zero.setWord 0 0xB1E02710FE70012C).setWord 1 0x223DEF1F7FFF7FFF

def sveComplexMlaZdH : ZReg :=
  (ZReg.zero.setWord 0 0xF83003E80014000A).setWord 1 0x7FFF800080007FFF

def sveComplexMlaZnS : ZReg :=
  (ZReg.zero.setWord 0 0x00030D40000186A0).setWord 1 0x800000007FFFFFFF

def sveComplexMlaZmS : ZReg :=
  (ZReg.zero.setWord 0 0xFFFFF06000000BB8).setWord 1 0xFFFE7960000186A0

def sveComplexMlaZdS : ZReg :=
  (ZReg.zero.setWord 0 0x000000140000000A).setWord 1 0xC521974F075BCD15

def sveComplexMlaZnD : ZReg :=
  (ZReg.zero.setWord 0 0x0004000000000000).setWord 1 0x0002000000000000

def sveComplexMlaZmD : ZReg :=
  (ZReg.zero.setWord 0 0x0000000040000000).setWord 1 0xFFFFFFFFC0000000

def sveComplexMlaZdD : ZReg :=
  (ZReg.zero.setWord 0 0x0000010000000000).setWord 1 0xFFFFFF0000000000

theorem sve_complex_mla_semantics :
    (sveComplexMlaZ false 0 8 128 sveComplexMlaZdB sveComplexMlaZnB sveComplexMlaZmB).getWord 0 = 0x7F7F607FDBE70851 ∧
    (sveComplexMlaZ false 0 8 128 sveComplexMlaZdB sveComplexMlaZnB sveComplexMlaZmB).getWord 1 = 0x02FF7F7F64500704 ∧
    (sveComplexMlaZ false 1 8 128 sveComplexMlaZdB sveComplexMlaZnB sveComplexMlaZmB).getWord 0 = 0x7E80809FA11B4EF7 ∧
    (sveComplexMlaZ false 1 8 128 sveComplexMlaZdB sveComplexMlaZnB sveComplexMlaZmB).getWord 1 = 0x02FF7F7F2C880504 ∧
    (sveComplexMlaZ false 2 8 128 sveComplexMlaZdB sveComplexMlaZnB sveComplexMlaZmB).getWord 0 = 0x7F81A07FD555F4B1 ∧
    (sveComplexMlaZ false 2 8 128 sveComplexMlaZdB sveComplexMlaZnB sveComplexMlaZmB).getWord 1 = 0x02FF7F7F64C00506 ∧
    (sveComplexMlaZ false 3 8 128 sveComplexMlaZdB sveComplexMlaZnB sveComplexMlaZmB).getWord 0 = 0x8080805F0F21AE0B ∧
    (sveComplexMlaZ false 3 8 128 sveComplexMlaZdB sveComplexMlaZnB sveComplexMlaZmB).getWord 1 = 0x02FF7F7F9C880706 ∧
    (sveComplexMlaZ true 0 8 128 sveComplexMlaZdB sveComplexMlaZnB sveComplexMlaZmB).getWord 0 = 0x8182807FD81EFE02 ∧
    (sveComplexMlaZ true 0 8 128 sveComplexMlaZdB sveComplexMlaZnB sveComplexMlaZmB).getWord 1 = 0x42FF7B7F64800405 ∧
    (sveComplexMlaZ true 1 8 128 sveComplexMlaZdB sveComplexMlaZnB sveComplexMlaZmB).getWord 0 = 0x7F7E807FD81EFF01 ∧
    (sveComplexMlaZ true 1 8 128 sveComplexMlaZdB sveComplexMlaZnB sveComplexMlaZmB).getWord 1 = 0x02BF7F7F9E880607 ∧
    (sveComplexMlaZ true 2 8 128 sveComplexMlaZdB sveComplexMlaZnB sveComplexMlaZmB).getWord 0 = 0x7F801C7FD81EFE00 ∧
    (sveComplexMlaZ true 2 8 128 sveComplexMlaZdB sveComplexMlaZnB sveComplexMlaZmB).getWord 1 = 0xC2FF7F7F644E0805 ∧
    (sveComplexMlaZ true 3 8 128 sveComplexMlaZdB sveComplexMlaZnB sveComplexMlaZmB).getWord 0 = 0x7D8080E3D81EFD01 ∧
    (sveComplexMlaZ true 3 8 128 sveComplexMlaZdB sveComplexMlaZnB sveComplexMlaZmB).getWord 1 = 0x023F7F7B7F880603 ∧
    (sveComplexMlaZ false 0 16 128 sveComplexMlaZdH sveComplexMlaZnH sveComplexMlaZmH).getWord 0 = 0x0030E4E80D54C8EA ∧
    (sveComplexMlaZ false 0 16 128 sveComplexMlaZdH sveComplexMlaZnH sveComplexMlaZmH).getWord 1 = 0x1787779C00010000 ∧
    (sveComplexMlaZ false 1 16 128 sveComplexMlaZdH sveComplexMlaZnH sveComplexMlaZmH).getWord 0 = 0xD930FBE8C8F4F2CA ∧
    (sveComplexMlaZ false 1 16 128 sveComplexMlaZdH sveComplexMlaZnH sveComplexMlaZmH).getWord 1 = 0x779BE8780001FFFE ∧
    (sveComplexMlaZ false 2 16 128 sveComplexMlaZdH sveComplexMlaZnH sveComplexMlaZmH).getWord 0 = 0xF03022E8F2D4372A ∧
    (sveComplexMlaZ false 2 16 128 sveComplexMlaZdH sveComplexMlaZnH sveComplexMlaZmH).getWord 1 = 0xE8778864FFFFFFFE ∧
    (sveComplexMlaZ false 3 16 128 sveComplexMlaZdH sveComplexMlaZnH sveComplexMlaZmH).getWord 0 = 0x17300BE837340D4A ∧
    (sveComplexMlaZ false 3 16 128 sveComplexMlaZdH sveComplexMlaZnH sveComplexMlaZmH).getWord 1 = 0x88631788FFFF0000 ∧
    (sveComplexMlaZ true 0 16 128 sveComplexMlaZdH sveComplexMlaZnH sveComplexMlaZmH).getWord 0 = 0x578E0FD4001A002C ∧
    (sveComplexMlaZ true 0 16 128 sveComplexMlaZdH sveComplexMlaZnH sveComplexMlaZmH).getWord 1 = 0x7BC8800080007FFF ∧
    (sveComplexMlaZ true 1 16 128 sveComplexMlaZdH sveComplexMlaZnH sveComplexMlaZmH).getWord 0 = 0x041CA48A00360004 ∧
    (sveComplexMlaZ true 1 16 128 sveComplexMlaZdH sveComplexMlaZnH sveComplexMlaZmH).getWord 1 = 0x7AB384377FFD7FFF ∧
    (sveComplexMlaZ true 2 16 128 sveComplexMlaZdH sveComplexMlaZnH sveComplexMlaZmH).getWord 0 = 0x98D2F7FC000EFFE8 ∧
    (sveComplexMlaZ true 2 16 128 sveComplexMlaZdH sveComplexMlaZnH sveComplexMlaZmH).getWord 1 = 0x7FFF854C80018002 ∧
    (sveComplexMlaZ true 3 16 128 sveComplexMlaZdH sveComplexMlaZnH sveComplexMlaZmH).getWord 0 = 0xEC446346FFF20010 ∧
    (sveComplexMlaZ true 3 16 128 sveComplexMlaZdH sveComplexMlaZnH sveComplexMlaZmH).getWord 1 = 0x7FFF800080007FFE ∧
    (sveComplexMlaZ false 0 32 128 sveComplexMlaZdS sveComplexMlaZnS sveComplexMlaZmS).getWord 0 = 0x0BEBC2144190AB0A ∧
    (sveComplexMlaZ false 0 32 128 sveComplexMlaZdS sveComplexMlaZnS sveComplexMlaZmS).getWord 1 = 0xC5231DEF075A4675 ∧
    (sveComplexMlaZ false 1 32 128 sveComplexMlaZdS sveComplexMlaZnS sveComplexMlaZmS).getWord 0 = 0x4190AB14F4143E0A ∧
    (sveComplexMlaZ false 1 32 128 sveComplexMlaZdS sveComplexMlaZnS sveComplexMlaZmS).getWord 1 = 0xC52010AF075A4675 ∧
    (sveComplexMlaZ false 2 32 128 sveComplexMlaZdS sveComplexMlaZnS sveComplexMlaZmS).getWord 0 = 0xF4143E14BE6F550A ∧
    (sveComplexMlaZ false 2 32 128 sveComplexMlaZdS sveComplexMlaZnS sveComplexMlaZmS).getWord 1 = 0xC52010AF075D53B5 ∧
    (sveComplexMlaZ false 3 32 128 sveComplexMlaZdS sveComplexMlaZnS sveComplexMlaZmS).getWord 0 = 0xBE6F55140BEBC20A ∧
    (sveComplexMlaZ false 3 32 128 sveComplexMlaZdS sveComplexMlaZnS sveComplexMlaZmS).getWord 1 = 0xC5231DEF075D53B5 ∧
    (sveComplexMlaZ true 0 32 128 sveComplexMlaZdS sveComplexMlaZnS sveComplexMlaZmS).getWord 0 = 0x000000140000000B ∧
    (sveComplexMlaZ true 0 32 128 sveComplexMlaZdS sveComplexMlaZnS sveComplexMlaZmS).getWord 1 = 0xC51E8A0F075BCD15 ∧
    (sveComplexMlaZ true 1 32 128 sveComplexMlaZdS sveComplexMlaZnS sveComplexMlaZmS).getWord 0 = 0x000000150000000A ∧
    (sveComplexMlaZ true 1 32 128 sveComplexMlaZdS sveComplexMlaZnS sveComplexMlaZmS).getWord 1 = 0xC521974F075EDA55 ∧
    (sveComplexMlaZ true 2 32 128 sveComplexMlaZdS sveComplexMlaZnS sveComplexMlaZmS).getWord 0 = 0x0000001400000009 ∧
    (sveComplexMlaZ true 2 32 128 sveComplexMlaZdS sveComplexMlaZnS sveComplexMlaZmS).getWord 1 = 0xC524A48F075BCD15 ∧
    (sveComplexMlaZ true 3 32 128 sveComplexMlaZdS sveComplexMlaZnS sveComplexMlaZmS).getWord 0 = 0x000000130000000A ∧
    (sveComplexMlaZ true 3 32 128 sveComplexMlaZdS sveComplexMlaZnS sveComplexMlaZmS).getWord 1 = 0xC521974F0758BFD5 ∧
    (sveComplexMlaZ false 0 64 128 sveComplexMlaZdD sveComplexMlaZnD sveComplexMlaZmD).getWord 0 = 0x0000010000000000 ∧
    (sveComplexMlaZ false 0 64 128 sveComplexMlaZdD sveComplexMlaZnD sveComplexMlaZmD).getWord 1 = 0xFFFFFF0000000000 ∧
    (sveComplexMlaZ false 1 64 128 sveComplexMlaZdD sveComplexMlaZnD sveComplexMlaZmD).getWord 0 = 0x0000010000000000 ∧
    (sveComplexMlaZ false 1 64 128 sveComplexMlaZdD sveComplexMlaZnD sveComplexMlaZmD).getWord 1 = 0xFFFFFF0000000000 ∧
    (sveComplexMlaZ false 2 64 128 sveComplexMlaZdD sveComplexMlaZnD sveComplexMlaZmD).getWord 0 = 0x0000010000000000 ∧
    (sveComplexMlaZ false 2 64 128 sveComplexMlaZdD sveComplexMlaZnD sveComplexMlaZmD).getWord 1 = 0xFFFFFF0000000000 ∧
    (sveComplexMlaZ false 3 64 128 sveComplexMlaZdD sveComplexMlaZnD sveComplexMlaZmD).getWord 0 = 0x0000010000000000 ∧
    (sveComplexMlaZ false 3 64 128 sveComplexMlaZdD sveComplexMlaZnD sveComplexMlaZmD).getWord 1 = 0xFFFFFF0000000000 ∧
    (sveComplexMlaZ true 0 64 128 sveComplexMlaZdD sveComplexMlaZnD sveComplexMlaZmD).getWord 0 = 0x0000010000030000 ∧
    (sveComplexMlaZ true 0 64 128 sveComplexMlaZdD sveComplexMlaZnD sveComplexMlaZmD).getWord 1 = 0xFFFFFEFFFFFF0000 ∧
    (sveComplexMlaZ true 1 64 128 sveComplexMlaZdD sveComplexMlaZnD sveComplexMlaZmD).getWord 0 = 0x0000010000010000 ∧
    (sveComplexMlaZ true 1 64 128 sveComplexMlaZdD sveComplexMlaZnD sveComplexMlaZmD).getWord 1 = 0xFFFFFF0000030000 ∧
    (sveComplexMlaZ true 2 64 128 sveComplexMlaZdD sveComplexMlaZnD sveComplexMlaZmD).getWord 0 = 0x000000FFFFFD0000 ∧
    (sveComplexMlaZ true 2 64 128 sveComplexMlaZdD sveComplexMlaZnD sveComplexMlaZmD).getWord 1 = 0xFFFFFF0000010000 ∧
    (sveComplexMlaZ true 3 64 128 sveComplexMlaZdD sveComplexMlaZnD sveComplexMlaZmD).getWord 0 = 0x000000FFFFFF0000 ∧
    (sveComplexMlaZ true 3 64 128 sveComplexMlaZdD sveComplexMlaZnD sveComplexMlaZmD).getWord 1 = 0xFFFFFEFFFFFD0000 := by
  decide +kernel

/-! SVE2p1/SME2 widening multiply-subtract FMLSLB/FMLSLT and BFMLSLB/BFMLSLT. -/

theorem sve_fmlslb_z0_encodes :
    encode (.vFp (.misc (.sveFpWideningFms false false (x 0) (x 2) (x 3)))) =
      0x64A3A040 := by
  decide +kernel

theorem sve_fmlslt_z0_encodes :
    encode (.vFp (.misc (.sveFpWideningFms false true (x 0) (x 2) (x 3)))) =
      0x64A3A440 := by
  decide +kernel

theorem sve_bfmlslb_z0_encodes :
    encode (.vFp (.misc (.sveFpWideningFms true false (x 0) (x 2) (x 3)))) =
      0x64E3A040 := by
  decide +kernel

theorem sve_bfmlslt_z0_encodes :
    encode (.vFp (.misc (.sveFpWideningFms true true (x 0) (x 2) (x 3)))) =
      0x64E3A440 := by
  decide +kernel

theorem sve_fmlslb_z5_encodes :
    encode (.vFp (.misc (.sveFpWideningFms false false (x 5) (x 10) (x 20)))) =
      0x64B4A145 := by
  decide +kernel

theorem sve_bfmlslt_z5_encodes :
    encode (.vFp (.misc (.sveFpWideningFms true true (x 5) (x 10) (x 20)))) =
      0x64F4A545 := by
  decide +kernel

theorem sve_fmlslt_z31_encodes :
    encode (.vFp (.misc (.sveFpWideningFms false true (x 31) (x 31) (x 31)))) =
      0x64BFA7FF := by
  decide +kernel

theorem sve_bfmlslt_z31_encodes :
    encode (.vFp (.misc (.sveFpWideningFms true true (x 31) (x 31) (x 31)))) =
      0x64FFA7FF := by
  decide +kernel

theorem sve_fmlslb_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpWideningFms false false (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveFpWideningFms false false (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_fmlslt_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpWideningFms false true (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveFpWideningFms false true (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_bfmlslb_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpWideningFms true false (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveFpWideningFms true false (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_bfmlslt_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpWideningFms true true (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveFpWideningFms true true (x 5) (x 10) (x 20)))) := by
  decide +kernel

def sveWidenSubFp16Zn : ZReg :=
  (ZReg.zero.setWord 0 0xBE00380040003C00).setWord 1 0xC000340042000000

def sveWidenSubFp16Zm : ZReg :=
  (ZReg.zero.setWord 0 0x380040003C004000).setWord 1 0x400040003C003C00

def sveWidenSubBf16Zn : ZReg :=
  (ZReg.zero.setWord 0 0xBFC03F0040003F80).setWord 1 0xC0003E8040400000

def sveWidenSubBf16Zm : ZReg :=
  (ZReg.zero.setWord 0 0x3F0040003F804000).setWord 1 0x400040003F803F80

def sveWidenSubAcc : ZReg :=
  (ZReg.zero.setWord 0 0x400000003F800000).setWord 1 0x4080000040400000

theorem sve_fp_widening_fms_semantics :
    (sveFpWideningFmsZ false false 128 sveWidenSubAcc sveWidenSubFp16Zn sveWidenSubFp16Zm).getWord 0 = 0x3F800000BF800000 ∧
    (sveFpWideningFmsZ false false 128 sveWidenSubAcc sveWidenSubFp16Zn sveWidenSubFp16Zm).getWord 1 = 0x4060000040400000 ∧
    (sveFpWideningFmsZ false true 128 sveWidenSubAcc sveWidenSubFp16Zn sveWidenSubFp16Zm).getWord 0 = 0x40300000BF800000 ∧
    (sveFpWideningFmsZ false true 128 sveWidenSubAcc sveWidenSubFp16Zn sveWidenSubFp16Zm).getWord 1 = 0x4100000000000000 ∧
    (sveFpWideningFmsZ true false 128 sveWidenSubAcc sveWidenSubBf16Zn sveWidenSubBf16Zm).getWord 0 = 0x3F800000BF800000 ∧
    (sveFpWideningFmsZ true false 128 sveWidenSubAcc sveWidenSubBf16Zn sveWidenSubBf16Zm).getWord 1 = 0x4060000040400000 ∧
    (sveFpWideningFmsZ true true 128 sveWidenSubAcc sveWidenSubBf16Zn sveWidenSubBf16Zm).getWord 0 = 0x40300000BF800000 ∧
    (sveFpWideningFmsZ true true 128 sveWidenSubAcc sveWidenSubBf16Zn sveWidenSubBf16Zm).getWord 1 = 0x4100000000000000 := by
  native_decide

/-! SVE2 LD1RQB/H/W/D 128-bit load-and-replicate quadword. -/

theorem sve_ld1rqb_base_encodes :
    encode (.vFp (.misc (.sveLoadReplicateQuad 8 (x 0) (x 1) 0 false (x 0) 0))) =
      0xA4002020 := by
  decide +kernel

theorem sve_ld1rqh_base_encodes :
    encode (.vFp (.misc (.sveLoadReplicateQuad 16 (x 0) (x 1) 0 false (x 0) 0))) =
      0xA4802020 := by
  decide +kernel

theorem sve_ld1rqw_base_encodes :
    encode (.vFp (.misc (.sveLoadReplicateQuad 32 (x 0) (x 1) 0 false (x 0) 0))) =
      0xA5002020 := by
  decide +kernel

theorem sve_ld1rqd_base_encodes :
    encode (.vFp (.misc (.sveLoadReplicateQuad 64 (x 0) (x 1) 0 false (x 0) 0))) =
      0xA5802020 := by
  decide +kernel

theorem sve_ld1rqb_imm_encodes :
    encode (.vFp (.misc (.sveLoadReplicateQuad 8 (x 0) (x 1) 0 false (x 0) 1))) =
      0xA4012020 := by
  decide +kernel

theorem sve_ld1rqh_imm_encodes :
    encode (.vFp (.misc (.sveLoadReplicateQuad 16 (x 0) (x 1) 0 false (x 0) 2))) =
      0xA4822020 := by
  decide +kernel

theorem sve_ld1rqw_imm_encodes :
    encode (.vFp (.misc (.sveLoadReplicateQuad 32 (x 0) (x 1) 0 false (x 0) 3))) =
      0xA5032020 := by
  decide +kernel

theorem sve_ld1rqd_imm_encodes :
    encode (.vFp (.misc (.sveLoadReplicateQuad 64 (x 0) (x 1) 0 false (x 0) 4))) =
      0xA5842020 := by
  decide +kernel

theorem sve_ld1rqb_reg_encodes :
    encode (.vFp (.misc (.sveLoadReplicateQuad 8 (x 5) (x 10) 6 true (x 20) 0))) =
      0xA4141945 := by
  decide +kernel

theorem sve_ld1rqh_reg_encodes :
    encode (.vFp (.misc (.sveLoadReplicateQuad 16 (x 5) (x 10) 6 true (x 20) 0))) =
      0xA4941945 := by
  decide +kernel

theorem sve_ld1rqw_reg_encodes :
    encode (.vFp (.misc (.sveLoadReplicateQuad 32 (x 5) (x 10) 6 true (x 20) 0))) =
      0xA5141945 := by
  decide +kernel

theorem sve_ld1rqd_reg_encodes :
    encode (.vFp (.misc (.sveLoadReplicateQuad 64 (x 5) (x 10) 6 true (x 20) 0))) =
      0xA5941945 := by
  decide +kernel

theorem sve_ld1rqb_z31_p7_encodes :
    encode (.vFp (.misc (.sveLoadReplicateQuad 8 (x 31) (x 1) 7 false (x 0) 0))) =
      0xA4003C3F := by
  decide +kernel

theorem sve_ld1rqd_z31_p7_encodes :
    encode (.vFp (.misc (.sveLoadReplicateQuad 64 (x 31) (x 1) 7 false (x 0) 0))) =
      0xA5803C3F := by
  decide +kernel

theorem sve_ld1rqb_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadReplicateQuad 8 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveLoadReplicateQuad 8 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_ld1rqh_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadReplicateQuad 16 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveLoadReplicateQuad 16 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_ld1rqw_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadReplicateQuad 32 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveLoadReplicateQuad 32 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_ld1rqd_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadReplicateQuad 64 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveLoadReplicateQuad 64 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_ld1rqb_reg_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadReplicateQuad 8 (x 5) (x 10) 6 true (x 20) 0)))) =
      some (.vFp (.misc (.sveLoadReplicateQuad 8 (x 5) (x 10) 6 true (x 20) 0))) := by
  decide +kernel

theorem sve_ld1rqd_reg_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadReplicateQuad 64 (x 5) (x 10) 6 true (x 20) 0)))) =
      some (.vFp (.misc (.sveLoadReplicateQuad 64 (x 5) (x 10) 6 true (x 20) 0))) := by
  decide +kernel

def sveLd1rqMem : Memory :=
  let m := Memory.zero.write64 0x1000 0x0706050403020100
  let m := m.write64 0x1008 0x0F0E0D0C0B0A0908
  let m := m.write64 0x1010 0x1716151413121110
  m.write64 0x1018 0x1F1E1D1C1B1A1918

def sveLd1rqPredAll : PReg := PReg.zero.setWord 0 0xFFFF
def sveLd1rqPredB5 : PReg := PReg.zero.setWord 0 0x1F
def sveLd1rqPredH3 : PReg := PReg.zero.setWord 0 0x15
def sveLd1rqPredW3 : PReg := PReg.zero.setWord 0 0x111
def sveLd1rqPredD1 : PReg := PReg.zero.setWord 0 0x1
def sveLd1rqPredP7 : PReg := PReg.zero.setWord 0 0xF

theorem sve_ld1rqb_semantics :
    (sveLoadReplicateQuadZ sveLd1rqMem 0x1010 sveLd1rqPredB5 8 128).getWord 0 = 0x0000001413121110 ∧
    (sveLoadReplicateQuadZ sveLd1rqMem 0x1010 sveLd1rqPredB5 8 128).getWord 1 = 0x0000000000000000 := by
  decide +kernel

theorem sve_ld1rqh_semantics :
    (sveLoadReplicateQuadZ sveLd1rqMem 0x1010 sveLd1rqPredH3 16 128).getWord 0 = 0x0000151413121110 ∧
    (sveLoadReplicateQuadZ sveLd1rqMem 0x1010 sveLd1rqPredH3 16 128).getWord 1 = 0x0000000000000000 := by
  decide +kernel

theorem sve_ld1rqw_semantics :
    (sveLoadReplicateQuadZ sveLd1rqMem 0x1010 sveLd1rqPredW3 32 128).getWord 0 = 0x1716151413121110 ∧
    (sveLoadReplicateQuadZ sveLd1rqMem 0x1010 sveLd1rqPredW3 32 128).getWord 1 = 0x000000001B1A1918 := by
  decide +kernel

theorem sve_ld1rqd_semantics :
    (sveLoadReplicateQuadZ sveLd1rqMem 0x1010 sveLd1rqPredD1 64 128).getWord 0 = 0x1716151413121110 ∧
    (sveLoadReplicateQuadZ sveLd1rqMem 0x1010 sveLd1rqPredD1 64 128).getWord 1 = 0x0000000000000000 := by
  decide +kernel

theorem sve_ld1rqb_full_semantics :
    (sveLoadReplicateQuadZ sveLd1rqMem 0x1000 sveLd1rqPredAll 8 128).getWord 0 = 0x0706050403020100 ∧
    (sveLoadReplicateQuadZ sveLd1rqMem 0x1000 sveLd1rqPredAll 8 128).getWord 1 = 0x0F0E0D0C0B0A0908 := by
  decide +kernel

theorem sve_ld1rqb_vl256_semantics :
    (sveLoadReplicateQuadZ sveLd1rqMem 0x1010 sveLd1rqPredB5 8 256).getWord 0 = 0x0000001413121110 ∧
    (sveLoadReplicateQuadZ sveLd1rqMem 0x1010 sveLd1rqPredB5 8 256).getWord 1 = 0x0000000000000000 ∧
    (sveLoadReplicateQuadZ sveLd1rqMem 0x1010 sveLd1rqPredB5 8 256).getWord 2 = 0x0000001413121110 ∧
    (sveLoadReplicateQuadZ sveLd1rqMem 0x1010 sveLd1rqPredB5 8 256).getWord 3 = 0x0000000000000000 := by
  decide +kernel

theorem sve_ld1rqh_vl256_semantics :
    (sveLoadReplicateQuadZ sveLd1rqMem 0x1010 sveLd1rqPredH3 16 256).getWord 0 = 0x0000151413121110 ∧
    (sveLoadReplicateQuadZ sveLd1rqMem 0x1010 sveLd1rqPredH3 16 256).getWord 1 = 0x0000000000000000 ∧
    (sveLoadReplicateQuadZ sveLd1rqMem 0x1010 sveLd1rqPredH3 16 256).getWord 2 = 0x0000151413121110 ∧
    (sveLoadReplicateQuadZ sveLd1rqMem 0x1010 sveLd1rqPredH3 16 256).getWord 3 = 0x0000000000000000 := by
  decide +kernel

/-! SVE extending contiguous loads LD1B/H/W and LD1SB/SH/SW. -/

theorem sve_ld1_u8_32_encodes :
    encode (.vFp (.misc (.sveLoadExtend false 8 32 (x 0) (x 1) 0 false (x 0) 0))) =
      0xA440A020 := by
  decide +kernel

theorem sve_ld1_u8_64_encodes :
    encode (.vFp (.misc (.sveLoadExtend false 8 64 (x 0) (x 1) 0 false (x 0) 0))) =
      0xA460A020 := by
  decide +kernel

theorem sve_ld1_u16_32_encodes :
    encode (.vFp (.misc (.sveLoadExtend false 16 32 (x 0) (x 1) 0 false (x 0) 0))) =
      0xA4C0A020 := by
  decide +kernel

theorem sve_ld1_u16_64_encodes :
    encode (.vFp (.misc (.sveLoadExtend false 16 64 (x 0) (x 1) 0 false (x 0) 0))) =
      0xA4E0A020 := by
  decide +kernel

theorem sve_ld1_u32_64_encodes :
    encode (.vFp (.misc (.sveLoadExtend false 32 64 (x 0) (x 1) 0 false (x 0) 0))) =
      0xA560A020 := by
  decide +kernel

theorem sve_ld1_s8_32_encodes :
    encode (.vFp (.misc (.sveLoadExtend true 8 32 (x 0) (x 1) 0 false (x 0) 0))) =
      0xA5A0A020 := by
  decide +kernel

theorem sve_ld1_s8_64_encodes :
    encode (.vFp (.misc (.sveLoadExtend true 8 64 (x 0) (x 1) 0 false (x 0) 0))) =
      0xA580A020 := by
  decide +kernel

theorem sve_ld1_s16_32_encodes :
    encode (.vFp (.misc (.sveLoadExtend true 16 32 (x 0) (x 1) 0 false (x 0) 0))) =
      0xA520A020 := by
  decide +kernel

theorem sve_ld1_s16_64_encodes :
    encode (.vFp (.misc (.sveLoadExtend true 16 64 (x 0) (x 1) 0 false (x 0) 0))) =
      0xA500A020 := by
  decide +kernel

theorem sve_ld1_s32_64_encodes :
    encode (.vFp (.misc (.sveLoadExtend true 32 64 (x 0) (x 1) 0 false (x 0) 0))) =
      0xA480A020 := by
  decide +kernel

theorem sve_ld1_s8_32_imm_encodes :
    encode (.vFp (.misc (.sveLoadExtend true 8 32 (x 0) (x 1) 0 false (x 0) 1))) =
      0xA5A1A020 := by
  decide +kernel

theorem sve_ld1_s8_32_reg_encodes :
    encode (.vFp (.misc (.sveLoadExtend true 8 32 (x 0) (x 1) 0 true (x 2) 0))) =
      0xA5A24020 := by
  decide +kernel

theorem sve_ld1_s8_32_z31_p7_encodes :
    encode (.vFp (.misc (.sveLoadExtend true 8 32 (x 31) (x 1) 7 false (x 0) 0))) =
      0xA5A0BC3F := by
  decide +kernel

theorem sve_ld1_s32_64_z31_p7_encodes :
    encode (.vFp (.misc (.sveLoadExtend true 32 64 (x 31) (x 1) 7 false (x 0) 0))) =
      0xA480BC3F := by
  decide +kernel

theorem sve_ld1_u8_32_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadExtend false 8 32 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveLoadExtend false 8 32 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_ld1_u8_64_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadExtend false 8 64 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveLoadExtend false 8 64 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_ld1_u16_32_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadExtend false 16 32 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveLoadExtend false 16 32 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_ld1_u16_64_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadExtend false 16 64 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveLoadExtend false 16 64 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_ld1_u32_64_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadExtend false 32 64 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveLoadExtend false 32 64 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_ld1_s8_32_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadExtend true 8 32 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveLoadExtend true 8 32 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_ld1_s8_64_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadExtend true 8 64 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveLoadExtend true 8 64 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_ld1_s16_32_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadExtend true 16 32 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveLoadExtend true 16 32 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_ld1_s16_64_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadExtend true 16 64 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveLoadExtend true 16 64 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_ld1_s32_64_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadExtend true 32 64 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveLoadExtend true 32 64 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_ld1_s8_32_reg_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadExtend true 8 32 (x 5) (x 10) 6 true (x 20) 0)))) =
      some (.vFp (.misc (.sveLoadExtend true 8 32 (x 5) (x 10) 6 true (x 20) 0))) := by
  decide +kernel

theorem sve_ld1_u16_64_imm_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadExtend false 16 64 (x 5) (x 10) 6 false (x 0) 7)))) =
      some (.vFp (.misc (.sveLoadExtend false 16 64 (x 5) (x 10) 6 false (x 0) 7))) := by
  decide +kernel

def sveLoadExtMem : Memory :=
  let m := Memory.zero.write64 0x1000 0x8786858483828180
  let m := m.write64 0x1008 0x8F8E8D8C8B8A8988
  let m := m.write64 0x1010 0x9796959493929190
  m.write64 0x1018 0x9F9E9D9C9B9A9998

def sveLoadExtPredAll : PReg := PReg.zero.setWord 0 0x11111111
def sveLoadExtPredS2 : PReg := PReg.zero.setWord 0 0x11

theorem sve_ld1_u8_32_semantics :
    (sveLoadExtendZ sveLoadExtMem 0x1000 sveLoadExtPredAll 8 32 128 false).getWord 0 = 0x0000008100000080 ∧
    (sveLoadExtendZ sveLoadExtMem 0x1000 sveLoadExtPredAll 8 32 128 false).getWord 1 = 0x0000008300000082 := by
  decide +kernel

theorem sve_ld1_u8_64_semantics :
    (sveLoadExtendZ sveLoadExtMem 0x1000 sveLoadExtPredAll 8 64 128 false).getWord 0 = 0x0000000000000080 ∧
    (sveLoadExtendZ sveLoadExtMem 0x1000 sveLoadExtPredAll 8 64 128 false).getWord 1 = 0x0000000000000081 := by
  decide +kernel

theorem sve_ld1_u16_32_semantics :
    (sveLoadExtendZ sveLoadExtMem 0x1000 sveLoadExtPredAll 16 32 128 false).getWord 0 = 0x0000838200008180 ∧
    (sveLoadExtendZ sveLoadExtMem 0x1000 sveLoadExtPredAll 16 32 128 false).getWord 1 = 0x0000878600008584 := by
  decide +kernel

theorem sve_ld1_u16_64_semantics :
    (sveLoadExtendZ sveLoadExtMem 0x1000 sveLoadExtPredAll 16 64 128 false).getWord 0 = 0x0000000000008180 ∧
    (sveLoadExtendZ sveLoadExtMem 0x1000 sveLoadExtPredAll 16 64 128 false).getWord 1 = 0x0000000000008382 := by
  decide +kernel

theorem sve_ld1_u32_64_semantics :
    (sveLoadExtendZ sveLoadExtMem 0x1000 sveLoadExtPredAll 32 64 128 false).getWord 0 = 0x0000000083828180 ∧
    (sveLoadExtendZ sveLoadExtMem 0x1000 sveLoadExtPredAll 32 64 128 false).getWord 1 = 0x0000000087868584 := by
  decide +kernel

theorem sve_ld1_s8_32_semantics :
    (sveLoadExtendZ sveLoadExtMem 0x1000 sveLoadExtPredAll 8 32 128 true).getWord 0 = 0xFFFFFF81FFFFFF80 ∧
    (sveLoadExtendZ sveLoadExtMem 0x1000 sveLoadExtPredAll 8 32 128 true).getWord 1 = 0xFFFFFF83FFFFFF82 := by
  decide +kernel

theorem sve_ld1_s8_64_semantics :
    (sveLoadExtendZ sveLoadExtMem 0x1000 sveLoadExtPredAll 8 64 128 true).getWord 0 = 0xFFFFFFFFFFFFFF80 ∧
    (sveLoadExtendZ sveLoadExtMem 0x1000 sveLoadExtPredAll 8 64 128 true).getWord 1 = 0xFFFFFFFFFFFFFF81 := by
  decide +kernel

theorem sve_ld1_s16_32_semantics :
    (sveLoadExtendZ sveLoadExtMem 0x1000 sveLoadExtPredAll 16 32 128 true).getWord 0 = 0xFFFF8382FFFF8180 ∧
    (sveLoadExtendZ sveLoadExtMem 0x1000 sveLoadExtPredAll 16 32 128 true).getWord 1 = 0xFFFF8786FFFF8584 := by
  decide +kernel

theorem sve_ld1_s16_64_semantics :
    (sveLoadExtendZ sveLoadExtMem 0x1000 sveLoadExtPredAll 16 64 128 true).getWord 0 = 0xFFFFFFFFFFFF8180 ∧
    (sveLoadExtendZ sveLoadExtMem 0x1000 sveLoadExtPredAll 16 64 128 true).getWord 1 = 0xFFFFFFFFFFFF8382 := by
  decide +kernel

theorem sve_ld1_s32_64_semantics :
    (sveLoadExtendZ sveLoadExtMem 0x1000 sveLoadExtPredAll 32 64 128 true).getWord 0 = 0xFFFFFFFF83828180 ∧
    (sveLoadExtendZ sveLoadExtMem 0x1000 sveLoadExtPredAll 32 64 128 true).getWord 1 = 0xFFFFFFFF87868584 := by
  decide +kernel

theorem sve_ld1_s8_32_partial_semantics :
    (sveLoadExtendZ sveLoadExtMem 0x1000 sveLoadExtPredS2 8 32 128 true).getWord 0 = 0xFFFFFF81FFFFFF80 ∧
    (sveLoadExtendZ sveLoadExtMem 0x1000 sveLoadExtPredS2 8 32 128 true).getWord 1 = 0x0000000000000000 := by
  decide +kernel

theorem sve_ld1_s8_32_vl256_semantics :
    (sveLoadExtendZ sveLoadExtMem 0x1000 sveLoadExtPredAll 8 32 256 true).getWord 0 = 0xFFFFFF81FFFFFF80 ∧
    (sveLoadExtendZ sveLoadExtMem 0x1000 sveLoadExtPredAll 8 32 256 true).getWord 1 = 0xFFFFFF83FFFFFF82 ∧
    (sveLoadExtendZ sveLoadExtMem 0x1000 sveLoadExtPredAll 8 32 256 true).getWord 2 = 0xFFFFFF85FFFFFF84 ∧
    (sveLoadExtendZ sveLoadExtMem 0x1000 sveLoadExtPredAll 8 32 256 true).getWord 3 = 0xFFFFFF87FFFFFF86 := by
  decide +kernel

/-! SVE narrowing contiguous stores ST1B/ST1H/ST1W. -/

theorem sve_st1b_s_encodes :
    encode (.vFp (.misc (.sveStoreExtend 8 32 (x 0) (x 1) 0 false (x 0) 0))) =
      0xE440E020 := by
  decide +kernel

theorem sve_st1b_d_encodes :
    encode (.vFp (.misc (.sveStoreExtend 8 64 (x 0) (x 1) 0 false (x 0) 0))) =
      0xE460E020 := by
  decide +kernel

theorem sve_st1h_s_encodes :
    encode (.vFp (.misc (.sveStoreExtend 16 32 (x 0) (x 1) 0 false (x 0) 0))) =
      0xE4C0E020 := by
  decide +kernel

theorem sve_st1h_d_encodes :
    encode (.vFp (.misc (.sveStoreExtend 16 64 (x 0) (x 1) 0 false (x 0) 0))) =
      0xE4E0E020 := by
  decide +kernel

theorem sve_st1w_d_encodes :
    encode (.vFp (.misc (.sveStoreExtend 32 64 (x 0) (x 1) 0 false (x 0) 0))) =
      0xE560E020 := by
  decide +kernel

theorem sve_st1b_s_imm_encodes :
    encode (.vFp (.misc (.sveStoreExtend 8 32 (x 0) (x 1) 0 false (x 0) 1))) =
      0xE441E020 := by
  decide +kernel

theorem sve_st1b_s_reg_encodes :
    encode (.vFp (.misc (.sveStoreExtend 8 32 (x 0) (x 1) 0 true (x 2) 0))) =
      0xE4424020 := by
  decide +kernel

theorem sve_st1b_z31_p7_encodes :
    encode (.vFp (.misc (.sveStoreExtend 8 32 (x 31) (x 1) 7 false (x 0) 0))) =
      0xE440FC3F := by
  decide +kernel

theorem sve_st1w_z31_p7_encodes :
    encode (.vFp (.misc (.sveStoreExtend 32 64 (x 31) (x 1) 7 false (x 0) 0))) =
      0xE560FC3F := by
  decide +kernel

theorem sve_st1_u8_32_roundtrip :
    decode? (encode (.vFp (.misc (.sveStoreExtend 8 32 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveStoreExtend 8 32 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_st1_u8_64_roundtrip :
    decode? (encode (.vFp (.misc (.sveStoreExtend 8 64 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveStoreExtend 8 64 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_st1_u16_32_roundtrip :
    decode? (encode (.vFp (.misc (.sveStoreExtend 16 32 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveStoreExtend 16 32 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_st1_u16_64_roundtrip :
    decode? (encode (.vFp (.misc (.sveStoreExtend 16 64 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveStoreExtend 16 64 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_st1_u32_64_roundtrip :
    decode? (encode (.vFp (.misc (.sveStoreExtend 32 64 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveStoreExtend 32 64 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_st1b_s_reg_roundtrip :
    decode? (encode (.vFp (.misc (.sveStoreExtend 8 32 (x 5) (x 10) 6 true (x 20) 0)))) =
      some (.vFp (.misc (.sveStoreExtend 8 32 (x 5) (x 10) 6 true (x 20) 0))) := by
  decide +kernel

theorem sve_st1h_d_imm_roundtrip :
    decode? (encode (.vFp (.misc (.sveStoreExtend 16 64 (x 5) (x 10) 6 false (x 0) 7)))) =
      some (.vFp (.misc (.sveStoreExtend 16 64 (x 5) (x 10) 6 false (x 0) 7))) := by
  decide +kernel

def sveStoreExtZ : ZReg :=
  let z := ZReg.zero.setWord 0 0x5566778811223344
  let z := z.setWord 1 0xDDEEFF1199AABBCC
  let z := z.setWord 2 0x0506070801020304
  z.setWord 3 0x0D0E0F10090A0B0C

def sveStoreExtPredAll : PReg := PReg.zero.setWord 0 0x11111111
def sveStoreExtPredS2 : PReg := PReg.zero.setWord 0 0x11

theorem sve_store_ext_st1b_s_semantics :
    (sveStoreExtendMem sveStoreExtZ Memory.zero 0x1000 sveStoreExtPredAll 8 32 128).read64 0x1000 = 0x0000000011CC8844 := by
  decide

theorem sve_store_ext_st1b_d_semantics :
    (sveStoreExtendMem sveStoreExtZ Memory.zero 0x1000 sveStoreExtPredAll 8 64 128).read64 0x1000 = 0x000000000000CC44 := by
  decide

theorem sve_store_ext_st1h_s_semantics :
    (sveStoreExtendMem sveStoreExtZ Memory.zero 0x1000 sveStoreExtPredAll 16 32 128).read64 0x1000 = 0xFF11BBCC77883344 := by
  decide

theorem sve_store_ext_st1h_d_semantics :
    (sveStoreExtendMem sveStoreExtZ Memory.zero 0x1000 sveStoreExtPredAll 16 64 128).read64 0x1000 = 0x00000000BBCC3344 := by
  decide

theorem sve_store_ext_st1w_d_semantics :
    (sveStoreExtendMem sveStoreExtZ Memory.zero 0x1000 sveStoreExtPredAll 32 64 128).read64 0x1000 = 0x99AABBCC11223344 := by
  decide

theorem sve_store_ext_st1b_s_imm_semantics :
    (sveStoreExtendMem sveStoreExtZ Memory.zero 0x1004 sveStoreExtPredAll 8 32 128).read64 0x1000 = 0x11CC884400000000 := by
  decide

theorem sve_store_ext_st1b_s_partial_semantics :
    (sveStoreExtendMem sveStoreExtZ Memory.zero 0x1000 sveStoreExtPredS2 8 32 128).read64 0x1000 = 0x0000000000008844 := by
  decide

theorem sve_store_ext_st1b_s_vl256_semantics :
    (sveStoreExtendMem sveStoreExtZ Memory.zero 0x1000 sveStoreExtPredAll 8 32 256).read64 0x1000 = 0x100C080411CC8844 := by
  decide

/-! SVE floating-point complex add FCADD with 90/270-degree rotations. -/

theorem sve_fcadd_h_90_encodes :
    encode (.vFp (.misc (.sveFcadd false 16 1 (x 0) (x 2)))) =
      0x64408440 := by
  decide +kernel

theorem sve_fcadd_h_270_encodes :
    encode (.vFp (.misc (.sveFcadd true 16 1 (x 0) (x 2)))) =
      0x64418440 := by
  decide +kernel

theorem sve_fcadd_s_90_encodes :
    encode (.vFp (.misc (.sveFcadd false 32 1 (x 0) (x 2)))) =
      0x64808440 := by
  decide +kernel

theorem sve_fcadd_s_270_encodes :
    encode (.vFp (.misc (.sveFcadd true 32 1 (x 0) (x 2)))) =
      0x64818440 := by
  decide +kernel

theorem sve_fcadd_d_90_encodes :
    encode (.vFp (.misc (.sveFcadd false 64 1 (x 0) (x 2)))) =
      0x64C08440 := by
  decide +kernel

theorem sve_fcadd_d_270_encodes :
    encode (.vFp (.misc (.sveFcadd true 64 1 (x 0) (x 2)))) =
      0x64C18440 := by
  decide +kernel

theorem sve_fcadd_z5_h_encodes :
    encode (.vFp (.misc (.sveFcadd false 16 6 (x 5) (x 20)))) =
      0x64409A85 := by
  decide +kernel

theorem sve_fcadd_z31_d_270_encodes :
    encode (.vFp (.misc (.sveFcadd true 64 7 (x 31) (x 20)))) =
      0x64C19E9F := by
  decide +kernel

theorem sve_fcadd_h_90_roundtrip :
    decode? (encode (.vFp (.misc (.sveFcadd false 16 5 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveFcadd false 16 5 (x 5) (x 10)))) := by
  decide +kernel

theorem sve_fcadd_h_270_roundtrip :
    decode? (encode (.vFp (.misc (.sveFcadd true 16 5 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveFcadd true 16 5 (x 5) (x 10)))) := by
  decide +kernel

theorem sve_fcadd_s_90_roundtrip :
    decode? (encode (.vFp (.misc (.sveFcadd false 32 5 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveFcadd false 32 5 (x 5) (x 10)))) := by
  decide +kernel

theorem sve_fcadd_s_270_roundtrip :
    decode? (encode (.vFp (.misc (.sveFcadd true 32 5 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveFcadd true 32 5 (x 5) (x 10)))) := by
  decide +kernel

theorem sve_fcadd_d_90_roundtrip :
    decode? (encode (.vFp (.misc (.sveFcadd false 64 5 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveFcadd false 64 5 (x 5) (x 10)))) := by
  decide +kernel

theorem sve_fcadd_d_270_roundtrip :
    decode? (encode (.vFp (.misc (.sveFcadd true 64 5 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveFcadd true 64 5 (x 5) (x 10)))) := by
  decide +kernel

theorem f32_to_fp16_cvt_cases :
    f32ToFp16Bits 0x3F800000 = 0x3C00 ∧
    f32ToFp16Bits 0xC0000000 = 0xC000 ∧
    f32ToFp16Bits 0x3E000000 = 0x3000 ∧
    f32ToFp16Bits 0x00000000 = 0x0000 ∧
    f32ToFp16Bits 0x80000000 = 0x8000 ∧
    f32ToFp16Bits 0x7F800000 = 0x7C00 ∧
    f32ToFp16Bits 0xFF800000 = 0xFC00 ∧
    f32ToFp16Bits 0x7FC00000 = 0x7E00 ∧
    f32ToFp16Bits 0x33800000 = 0x0001 ∧
    f32ToFp16Bits 0x33000000 = 0x0000 ∧
    f32ToFp16Bits 0x33400000 = 0x0001 := by
  decide +kernel

def sveFcaddHa : ZReg :=
  (ZReg.zero.setWord 0 0x4400420040003C00).setWord 1 0x4800470046004500

def sveFcaddHb : ZReg :=
  (ZReg.zero.setWord 0 0x51004F804D004900).setWord 1 0x5500546053805240

def sveFcaddSa : ZReg :=
  (ZReg.zero.setWord 0 0x400000003F800000).setWord 1 0x4080000040400000

def sveFcaddSb : ZReg :=
  (ZReg.zero.setWord 0 0x41A0000041200000).setWord 1 0x4220000041F00000

def sveFcaddDa : ZReg :=
  (ZReg.zero.setWord 0 0x3FF0000000000000).setWord 1 0x4000000000000000

def sveFcaddDb : ZReg :=
  (ZReg.zero.setWord 0 0x4024000000000000).setWord 1 0x4034000000000000

def sveFcaddPredH : PReg := PReg.zero.setWord 0 0x5555
def sveFcaddPredS : PReg := PReg.zero.setWord 0 0x1111
def sveFcaddPredD : PReg := PReg.zero.setWord 0 0x0101
def sveFcaddPredH2 : PReg := PReg.zero.setWord 0 0x0011

theorem sve_fcadd_h_90_semantics :
    (sveFcaddZ false 16 128 sveFcaddPredH sveFcaddHa sveFcaddHb).getWord 0 = 0x5040D0A04A00CCC0 ∧
    (sveFcaddZ false 16 128 sveFcaddPredH sveFcaddHa sveFcaddHb).getWord 1 = 0x54E0D4905300D2E0 := by
  native_decide

theorem sve_fcadd_h_270_semantics :
    (sveFcaddZ true 16 128 sveFcaddPredH sveFcaddHa sveFcaddHb).getWord 0 = 0xCE805160C8004D40 ∧
    (sveFcaddZ true 16 128 sveFcaddPredH sveFcaddHa sveFcaddHb).getWord 1 = 0xD3C05570D1805410 := by
  native_decide

theorem sve_fcadd_s_90_semantics :
    (sveFcaddZ false 32 128 sveFcaddPredS sveFcaddSa sveFcaddSb).getWord 0 = 0x41400000C1980000 ∧
    (sveFcaddZ false 32 128 sveFcaddPredS sveFcaddSa sveFcaddSb).getWord 1 = 0x42080000C2140000 := by
  native_decide

theorem sve_fcadd_s_270_semantics :
    (sveFcaddZ true 32 128 sveFcaddPredS sveFcaddSa sveFcaddSb).getWord 0 = 0xC100000041A80000 ∧
    (sveFcaddZ true 32 128 sveFcaddPredS sveFcaddSa sveFcaddSb).getWord 1 = 0xC1D00000422C0000 := by
  native_decide

theorem sve_fcadd_d_90_semantics :
    (sveFcaddZ false 64 128 sveFcaddPredD sveFcaddDa sveFcaddDb).getWord 0 = 0xC033000000000000 ∧
    (sveFcaddZ false 64 128 sveFcaddPredD sveFcaddDa sveFcaddDb).getWord 1 = 0x4028000000000000 := by
  native_decide

theorem sve_fcadd_d_270_semantics :
    (sveFcaddZ true 64 128 sveFcaddPredD sveFcaddDa sveFcaddDb).getWord 0 = 0x4035000000000000 ∧
    (sveFcaddZ true 64 128 sveFcaddPredD sveFcaddDa sveFcaddDb).getWord 1 = 0xC020000000000000 := by
  native_decide

theorem sve_fcadd_h_90_partial_semantics :
    (sveFcaddZ false 16 128 sveFcaddPredH2 sveFcaddHa sveFcaddHb).getWord 0 = 0x4400D0A04000CCC0 ∧
    (sveFcaddZ false 16 128 sveFcaddPredH2 sveFcaddHa sveFcaddHb).getWord 1 = 0x4800470046004500 := by
  native_decide

/-! SVE F64MM LD1ROB/H/W/D 256-bit load-and-replicate. -/

theorem sve_ld1rob_encodes :
    encode (.vFp (.misc (.sveLoadReplicateOcta 8 (x 0) (x 1) 0 false (x 0) 0))) =
      0xA4202020 := by
  decide +kernel

theorem sve_ld1roh_encodes :
    encode (.vFp (.misc (.sveLoadReplicateOcta 16 (x 0) (x 1) 0 false (x 0) 0))) =
      0xA4A02020 := by
  decide +kernel

theorem sve_ld1row_encodes :
    encode (.vFp (.misc (.sveLoadReplicateOcta 32 (x 0) (x 1) 0 false (x 0) 0))) =
      0xA5202020 := by
  decide +kernel

theorem sve_ld1rod_encodes :
    encode (.vFp (.misc (.sveLoadReplicateOcta 64 (x 0) (x 1) 0 false (x 0) 0))) =
      0xA5A02020 := by
  decide +kernel

theorem sve_ld1rob_imm32_encodes :
    encode (.vFp (.misc (.sveLoadReplicateOcta 8 (x 0) (x 1) 0 false (x 0) 1))) =
      0xA4212020 := by
  decide +kernel

theorem sve_ld1rob_immneg32_encodes :
    encode (.vFp (.misc (.sveLoadReplicateOcta 8 (x 0) (x 1) 0 false (x 0) 15))) =
      0xA42F2020 := by
  decide +kernel

theorem sve_ld1rob_immneg256_encodes :
    encode (.vFp (.misc (.sveLoadReplicateOcta 8 (x 0) (x 1) 0 false (x 0) 8))) =
      0xA4282020 := by
  decide +kernel

theorem sve_ld1rob_reg_encodes :
    encode (.vFp (.misc (.sveLoadReplicateOcta 8 (x 0) (x 1) 0 true (x 2) 0))) =
      0xA4220020 := by
  decide +kernel

theorem sve_ld1roh_reg_encodes :
    encode (.vFp (.misc (.sveLoadReplicateOcta 16 (x 0) (x 1) 0 true (x 2) 0))) =
      0xA4A20020 := by
  decide +kernel

theorem sve_ld1row_reg_encodes :
    encode (.vFp (.misc (.sveLoadReplicateOcta 32 (x 0) (x 1) 0 true (x 2) 0))) =
      0xA5220020 := by
  decide +kernel

theorem sve_ld1rod_reg_encodes :
    encode (.vFp (.misc (.sveLoadReplicateOcta 64 (x 0) (x 1) 0 true (x 2) 0))) =
      0xA5A20020 := by
  decide +kernel

theorem sve_ld1rob_z31_p7_encodes :
    encode (.vFp (.misc (.sveLoadReplicateOcta 8 (x 31) (x 1) 7 false (x 0) 0))) =
      0xA4203C3F := by
  decide +kernel

theorem sve_ld1ro_b_imm_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadReplicateOcta 8 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveLoadReplicateOcta 8 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_ld1ro_b_reg_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadReplicateOcta 8 (x 5) (x 10) 6 true (x 20) 0)))) =
      some (.vFp (.misc (.sveLoadReplicateOcta 8 (x 5) (x 10) 6 true (x 20) 0))) := by
  decide +kernel

theorem sve_ld1ro_h_imm_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadReplicateOcta 16 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveLoadReplicateOcta 16 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_ld1ro_h_reg_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadReplicateOcta 16 (x 5) (x 10) 6 true (x 20) 0)))) =
      some (.vFp (.misc (.sveLoadReplicateOcta 16 (x 5) (x 10) 6 true (x 20) 0))) := by
  decide +kernel

theorem sve_ld1ro_w_imm_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadReplicateOcta 32 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveLoadReplicateOcta 32 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_ld1ro_w_reg_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadReplicateOcta 32 (x 5) (x 10) 6 true (x 20) 0)))) =
      some (.vFp (.misc (.sveLoadReplicateOcta 32 (x 5) (x 10) 6 true (x 20) 0))) := by
  decide +kernel

theorem sve_ld1ro_d_imm_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadReplicateOcta 64 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveLoadReplicateOcta 64 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_ld1ro_d_reg_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadReplicateOcta 64 (x 5) (x 10) 6 true (x 20) 0)))) =
      some (.vFp (.misc (.sveLoadReplicateOcta 64 (x 5) (x 10) 6 true (x 20) 0))) := by
  decide +kernel

theorem sve_ld1ro_neg_imm_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadReplicateOcta 16 (x 5) (x 10) 6 false (x 0) 8)))) =
      some (.vFp (.misc (.sveLoadReplicateOcta 16 (x 5) (x 10) 6 false (x 0) 8))) := by
  decide +kernel

theorem sve_ld1ro_reg_x31_invalid :
    decode? (encode (.vFp (.misc (.sveLoadReplicateOcta 8 (x 5) (x 10) 6 true (x 31) 0)))) = none := by
  decide +kernel

def sveOctaMem : Memory :=
  let m := Memory.zero.write64 0x1000 0x0706050403020100
  let m := m.write64 0x1008 0x0F0E0D0C0B0A0908
  let m := m.write64 0x1010 0x1716151413121110
  m.write64 0x1018 0x1F1E1D1C1B1A1918

def sveOctaPredAll : PReg := PReg.zero.setWord 0 0xFFFFFFFF
def sveOctaPredFirst16 : PReg := PReg.zero.setWord 0 0x0000FFFF
def sveOctaPredH4 : PReg := PReg.zero.setWord 0 0x00000055
def sveOctaPredW4 : PReg := PReg.zero.setWord 0 0x00001111
def sveOctaPredD2 : PReg := PReg.zero.setWord 0 0x00000101

theorem sve_ld1ro_b_vl256_semantics :
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredAll 8 256).getWord 0 = 0x0706050403020100 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredAll 8 256).getWord 1 = 0x0F0E0D0C0B0A0908 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredAll 8 256).getWord 2 = 0x1716151413121110 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredAll 8 256).getWord 3 = 0x1F1E1D1C1B1A1918 := by
  native_decide

theorem sve_ld1ro_h_vl256_semantics :
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredAll 16 256).getWord 0 = 0x0706050403020100 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredAll 16 256).getWord 1 = 0x0F0E0D0C0B0A0908 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredAll 16 256).getWord 2 = 0x1716151413121110 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredAll 16 256).getWord 3 = 0x1F1E1D1C1B1A1918 := by
  native_decide

theorem sve_ld1ro_w_vl256_semantics :
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredAll 32 256).getWord 0 = 0x0706050403020100 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredAll 32 256).getWord 1 = 0x0F0E0D0C0B0A0908 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredAll 32 256).getWord 2 = 0x1716151413121110 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredAll 32 256).getWord 3 = 0x1F1E1D1C1B1A1918 := by
  native_decide

theorem sve_ld1ro_d_vl256_semantics :
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredAll 64 256).getWord 0 = 0x0706050403020100 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredAll 64 256).getWord 1 = 0x0F0E0D0C0B0A0908 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredAll 64 256).getWord 2 = 0x1716151413121110 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredAll 64 256).getWord 3 = 0x1F1E1D1C1B1A1918 := by
  native_decide

theorem sve_ld1ro_b_first16_semantics :
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredFirst16 8 256).getWord 0 = 0x0706050403020100 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredFirst16 8 256).getWord 1 = 0x0F0E0D0C0B0A0908 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredFirst16 8 256).getWord 2 = 0x0000000000000000 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredFirst16 8 256).getWord 3 = 0x0000000000000000 := by
  native_decide

theorem sve_ld1ro_h_first4_semantics :
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredH4 16 256).getWord 0 = 0x0706050403020100 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredH4 16 256).getWord 1 = 0x0000000000000000 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredH4 16 256).getWord 2 = 0x0000000000000000 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredH4 16 256).getWord 3 = 0x0000000000000000 := by
  native_decide

theorem sve_ld1ro_w_first4_semantics :
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredW4 32 256).getWord 0 = 0x0706050403020100 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredW4 32 256).getWord 1 = 0x0F0E0D0C0B0A0908 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredW4 32 256).getWord 2 = 0x0000000000000000 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredW4 32 256).getWord 3 = 0x0000000000000000 := by
  native_decide

theorem sve_ld1ro_d_first2_semantics :
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredD2 64 256).getWord 0 = 0x0706050403020100 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredD2 64 256).getWord 1 = 0x0F0E0D0C0B0A0908 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredD2 64 256).getWord 2 = 0x0000000000000000 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredD2 64 256).getWord 3 = 0x0000000000000000 := by
  native_decide

theorem sve_ld1ro_b_vl512_semantics :
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredAll 8 512).getWord 0 = 0x0706050403020100 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredAll 8 512).getWord 1 = 0x0F0E0D0C0B0A0908 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredAll 8 512).getWord 2 = 0x1716151413121110 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredAll 8 512).getWord 3 = 0x1F1E1D1C1B1A1918 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredAll 8 512).getWord 4 = 0x0706050403020100 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredAll 8 512).getWord 5 = 0x0F0E0D0C0B0A0908 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredAll 8 512).getWord 6 = 0x1716151413121110 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredAll 8 512).getWord 7 = 0x1F1E1D1C1B1A1918 := by
  native_decide

theorem sve_ld1ro_w_vl512_partial_semantics :
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredW4 32 512).getWord 0 = 0x0706050403020100 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredW4 32 512).getWord 1 = 0x0F0E0D0C0B0A0908 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredW4 32 512).getWord 2 = 0x0000000000000000 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredW4 32 512).getWord 3 = 0x0000000000000000 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredW4 32 512).getWord 4 = 0x0706050403020100 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredW4 32 512).getWord 5 = 0x0F0E0D0C0B0A0908 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredW4 32 512).getWord 6 = 0x0000000000000000 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredW4 32 512).getWord 7 = 0x0000000000000000 := by
  native_decide

theorem sve_ld1ro_d_vl384_semantics :
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredAll 64 384).getWord 0 = 0x0706050403020100 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredAll 64 384).getWord 1 = 0x0F0E0D0C0B0A0908 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredAll 64 384).getWord 2 = 0x1716151413121110 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredAll 64 384).getWord 3 = 0x1F1E1D1C1B1A1918 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredAll 64 384).getWord 4 = 0x0000000000000000 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredAll 64 384).getWord 5 = 0x0000000000000000 := by
  native_decide

theorem sve_ld1ro_b_vl128_undefined_zero :
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredAll 8 128).getWord 0 = 0x0000000000000000 ∧
    (sveLoadReplicateOctaZ sveOctaMem 0x1000 sveOctaPredAll 8 128).getWord 1 = 0x0000000000000000 := by
  native_decide

/-! SVE2 ADCLB/ADCLT/SBCLB/SBCLT carry-long arithmetic. -/

theorem sve_adclb_s_encodes :
    encode (.vFp (.misc (.sveAdcl false false 32 (x 0) (x 2) (x 3)))) =
      0x4503D040 := by
  decide +kernel

theorem sve_adclt_s_encodes :
    encode (.vFp (.misc (.sveAdcl false true 32 (x 0) (x 2) (x 3)))) =
      0x4503D440 := by
  decide +kernel

theorem sve_adclb_d_encodes :
    encode (.vFp (.misc (.sveAdcl false false 64 (x 0) (x 2) (x 3)))) =
      0x4543D040 := by
  decide +kernel

theorem sve_adclt_d_encodes :
    encode (.vFp (.misc (.sveAdcl false true 64 (x 0) (x 2) (x 3)))) =
      0x4543D440 := by
  decide +kernel

theorem sve_sbclb_s_encodes :
    encode (.vFp (.misc (.sveAdcl true false 32 (x 0) (x 2) (x 3)))) =
      0x4583D040 := by
  decide +kernel

theorem sve_sbclt_s_encodes :
    encode (.vFp (.misc (.sveAdcl true true 32 (x 0) (x 2) (x 3)))) =
      0x4583D440 := by
  decide +kernel

theorem sve_sbclb_d_encodes :
    encode (.vFp (.misc (.sveAdcl true false 64 (x 0) (x 2) (x 3)))) =
      0x45C3D040 := by
  decide +kernel

theorem sve_sbclt_d_encodes :
    encode (.vFp (.misc (.sveAdcl true true 64 (x 0) (x 2) (x 3)))) =
      0x45C3D440 := by
  decide +kernel

theorem sve_adclb_s_z31_encodes :
    encode (.vFp (.misc (.sveAdcl false false 32 (x 31) (x 31) (x 31)))) =
      0x451FD3FF := by
  decide +kernel

theorem sve_adclb_d_z5_encodes :
    encode (.vFp (.misc (.sveAdcl false false 64 (x 5) (x 10) (x 20)))) =
      0x4554D145 := by
  decide +kernel

theorem sve_adcl_32_ad_b_roundtrip :
    decode? (encode (.vFp (.misc (.sveAdcl false false 32 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveAdcl false false 32 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_adcl_32_ad_t_roundtrip :
    decode? (encode (.vFp (.misc (.sveAdcl false true 32 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveAdcl false true 32 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_adcl_32_sb_b_roundtrip :
    decode? (encode (.vFp (.misc (.sveAdcl true false 32 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveAdcl true false 32 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_adcl_32_sb_t_roundtrip :
    decode? (encode (.vFp (.misc (.sveAdcl true true 32 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveAdcl true true 32 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_adcl_64_ad_b_roundtrip :
    decode? (encode (.vFp (.misc (.sveAdcl false false 64 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveAdcl false false 64 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_adcl_64_ad_t_roundtrip :
    decode? (encode (.vFp (.misc (.sveAdcl false true 64 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveAdcl false true 64 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_adcl_64_sb_b_roundtrip :
    decode? (encode (.vFp (.misc (.sveAdcl true false 64 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveAdcl true false 64 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_adcl_64_sb_t_roundtrip :
    decode? (encode (.vFp (.misc (.sveAdcl true true 64 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveAdcl true true 64 (x 5) (x 10) (x 20)))) := by
  decide +kernel

def sveAdclSda : ZReg :=
  (ZReg.zero.setWord 0 0x11111111FFFFFFF0).setWord 1 0x3333333300000020
def sveAdclSzn : ZReg :=
  (ZReg.zero.setWord 0 0x0000000700000030).setWord 1 0x00000009FFFFFFFF
def sveAdclSzm : ZReg :=
  (ZReg.zero.setWord 0 0x0000000112345678).setWord 1 0x00000000ABCDEF01
def sveAdclDda : ZReg :=
  (ZReg.zero.setWord 0 0xFFFFFFFFFFFFFFF0).setWord 1 0x1111111111111111
def sveAdclDzn : ZReg :=
  (ZReg.zero.setWord 0 0x0000000000000020).setWord 1 0x0000000000000007
def sveAdclDzm : ZReg :=
  (ZReg.zero.setWord 0 0x123456789ABCDEF0).setWord 1 0x0000000000000001
theorem sve_adcl_ad_b_s_semantics :
    (sveAdclZ false false 32 128 sveAdclSda sveAdclSzn sveAdclSzm).getWord 0 = 0x0000000100000021
 := by
  native_decide

theorem sve_adcl_ad_b_d_semantics :
    (sveAdclZ false false 64 128 sveAdclDda sveAdclDzn sveAdclDzm).getWord 0 = 0x0000000000000011
 := by
  native_decide

theorem sve_adcl_ad_t_s_semantics :
    (sveAdclZ false true 32 128 sveAdclSda sveAdclSzn sveAdclSzm).getWord 0 = 0x00000000FFFFFFF8
 := by
  native_decide

theorem sve_adcl_ad_t_d_semantics :
    (sveAdclZ false true 64 128 sveAdclDda sveAdclDzn sveAdclDzm).getWord 0 = 0xFFFFFFFFFFFFFFF8
 := by
  native_decide

theorem sve_adcl_sb_b_s_semantics :
    (sveAdclZ true false 32 128 sveAdclSda sveAdclSzn sveAdclSzm).getWord 0 = 0x00000001FFFFFFC0
 := by
  native_decide

theorem sve_adcl_sb_b_d_semantics :
    (sveAdclZ true false 64 128 sveAdclDda sveAdclDzn sveAdclDzm).getWord 0 = 0xFFFFFFFFFFFFFFD0
 := by
  native_decide

theorem sve_adcl_sb_t_s_semantics :
    (sveAdclZ true true 32 128 sveAdclSda sveAdclSzn sveAdclSzm).getWord 0 = 0x00000001FFFFFFE9
 := by
  native_decide

theorem sve_adcl_sb_t_d_semantics :
    (sveAdclZ true true 64 128 sveAdclDda sveAdclDzn sveAdclDzm).getWord 0 = 0xFFFFFFFFFFFFFFE9
 := by
  native_decide

def sveAdclSda256 : ZReg :=
  let z := ZReg.zero.setWord 0 0x11111111FFFFFFF0
  let z := z.setWord 1 0x3333333300000020
  let z := z.setWord 2 0x4444444400000010
  let z := z.setWord 3 0x55555555FFFFFF80
  z
def sveAdclSzn256 : ZReg :=
  let z := ZReg.zero.setWord 0 0x0000000700000030
  let z := z.setWord 1 0x00000009FFFFFFFF
  let z := z.setWord 2 0x0000000200000001
  let z := z.setWord 3 0x0000000300000080
  z
def sveAdclSzm256 : ZReg :=
  let z := ZReg.zero.setWord 0 0x0000000112345678
  let z := z.setWord 1 0x00000000ABCDEF01
  let z := z.setWord 2 0x0000000111111111
  let z := z.setWord 3 0x0000000122222222
  z
def sveAdclDda256 : ZReg :=
  let z := ZReg.zero.setWord 0 0xFFFFFFFFFFFFFFF0
  let z := z.setWord 1 0x1111111111111111
  let z := z.setWord 2 0x0000000000000010
  let z := z.setWord 3 0x2222222222222222
  z
def sveAdclDzn256 : ZReg :=
  let z := ZReg.zero.setWord 0 0x0000000000000020
  let z := z.setWord 1 0x0000000000000007
  let z := z.setWord 2 0x0000000000000001
  let z := z.setWord 3 0x0000000000000002
  z
def sveAdclDzm256 : ZReg :=
  let z := ZReg.zero.setWord 0 0x123456789ABCDEF0
  let z := z.setWord 1 0x0000000000000001
  let z := z.setWord 2 0x1111111111111111
  let z := z.setWord 3 0x0000000000000001
  z
theorem sve_adclb_s_vl256_semantics :
    (sveAdclZ false false 32 256 sveAdclSda256 sveAdclSzn256 sveAdclSzm256).getWord 0 = 0x0000000100000021 ∧
    (sveAdclZ false false 32 256 sveAdclSda256 sveAdclSzn256 sveAdclSzm256).getWord 1 = 0x000000010000001F ∧
    (sveAdclZ false false 32 256 sveAdclSda256 sveAdclSzn256 sveAdclSzm256).getWord 2 = 0x0000000000000012
 := by
  native_decide

theorem sve_sbclt_d_vl256_semantics :
    (sveAdclZ true true 64 256 sveAdclDda256 sveAdclDzn256 sveAdclDzm256).getWord 0 = 0xFFFFFFFFFFFFFFE9 ∧
    (sveAdclZ true true 64 256 sveAdclDda256 sveAdclDzn256 sveAdclDzm256).getWord 1 = 0x0000000000000001 ∧
    (sveAdclZ true true 64 256 sveAdclDda256 sveAdclDzn256 sveAdclDzm256).getWord 2 = 0x000000000000000E
 := by
  native_decide

/-! SVE FCPY/FDUP floating-point immediate instructions. -/

theorem sve_fcpy_h_encodes :
    encode (.vFp (.misc (.sveFpDupImm true 16 0 (x 0) 0x70))) =
      0x0550CE00 := by
  decide +kernel

theorem sve_fcpy_s_encodes :
    encode (.vFp (.misc (.sveFpDupImm true 32 0 (x 0) 0x70))) =
      0x0590CE00 := by
  decide +kernel

theorem sve_fcpy_d_encodes :
    encode (.vFp (.misc (.sveFpDupImm true 64 0 (x 0) 0x70))) =
      0x05D0CE00 := by
  decide +kernel

theorem sve_fdup_h_encodes :
    encode (.vFp (.misc (.sveFpDupImm false 16 0 (x 0) 0x70))) =
      0x2579CE00 := by
  decide +kernel

theorem sve_fdup_s_encodes :
    encode (.vFp (.misc (.sveFpDupImm false 32 0 (x 0) 0x70))) =
      0x25B9CE00 := by
  decide +kernel

theorem sve_fdup_d_encodes :
    encode (.vFp (.misc (.sveFpDupImm false 64 0 (x 0) 0x70))) =
      0x25F9CE00 := by
  decide +kernel

theorem sve_fcpy_h_z31_p7_neg1_encodes :
    encode (.vFp (.misc (.sveFpDupImm true 16 7 (x 31) 0xF0))) =
      0x0557DE1F := by
  decide +kernel

theorem sve_fcpy_s_z5_p6_encodes :
    encode (.vFp (.misc (.sveFpDupImm true 32 6 (x 5) 0x70))) =
      0x0596CE05 := by
  decide +kernel

theorem sve_fdup_d_z5_neg0p25_encodes :
    encode (.vFp (.misc (.sveFpDupImm false 64 0 (x 5) 0xD0))) =
      0x25F9DA05 := by
  decide +kernel

theorem sve_fcpy_16_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpDupImm true 16 6 (x 5) 0x5A)))) =
      some (.vFp (.misc (.sveFpDupImm true 16 6 (x 5) 0x5A))) := by
  decide +kernel

theorem sve_fcpy_32_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpDupImm true 32 6 (x 5) 0x5A)))) =
      some (.vFp (.misc (.sveFpDupImm true 32 6 (x 5) 0x5A))) := by
  decide +kernel

theorem sve_fcpy_64_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpDupImm true 64 6 (x 5) 0x5A)))) =
      some (.vFp (.misc (.sveFpDupImm true 64 6 (x 5) 0x5A))) := by
  decide +kernel

theorem sve_fdup_16_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpDupImm false 16 0 (x 5) 0x5A)))) =
      some (.vFp (.misc (.sveFpDupImm false 16 0 (x 5) 0x5A))) := by
  decide +kernel

theorem sve_fdup_32_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpDupImm false 32 0 (x 5) 0x5A)))) =
      some (.vFp (.misc (.sveFpDupImm false 32 0 (x 5) 0x5A))) := by
  decide +kernel

theorem sve_fdup_64_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpDupImm false 64 0 (x 5) 0x5A)))) =
      some (.vFp (.misc (.sveFpDupImm false 64 0 (x 5) 0x5A))) := by
  decide +kernel

theorem fp_imm16_bits_cases :
    fpImmBits16 0x70 = 0x3C00 ∧
    fpImmBits16 0xF0 = 0xBC00 ∧
    fpImmBits16 0x60 = 0x3800 ∧
    fpImmBits16 0x00 = 0x4000 ∧
    fpImmBits16 0x50 = 0x3400 ∧
    fpImmBits16 0x78 = 0x3E00 ∧
    fpImmBits16 0x08 = 0x4200 ∧
    fpImmBits16 0xD0 = 0xB400 ∧
    fpImmBits16 0x71 = 0x3C40 := by
  decide +kernel

def sveFpDupInit : ZReg :=
  let z := ZReg.zero.setWord 0 0x1122334455667788
  let z := z.setWord 1 0x99AABBCCDDEEFF00
  let z := z.setWord 2 0x0123456789ABCDEF
  z.setWord 3 0xFEDCBA9876543210

def sveFpDupPredAll : PReg := PReg.zero.setWord 0 0xFFFFFFFF
def sveFpDupPredFirst9 : PReg := PReg.zero.setWord 0 0x1FF
def sveFpDupPredFirst4 : PReg := PReg.zero.setWord 0 0xF

theorem sve_fcpy_h_1p0_vl128_semantics :
    (sveFpDupImmZ true 16 128 sveFpDupPredAll sveFpDupInit 0x70).getWord 0 = 0x3C003C003C003C00
 := by
  native_decide

theorem sve_fcpy_s_1p5_vl128_semantics :
    (sveFpDupImmZ true 32 128 sveFpDupPredAll sveFpDupInit 0x78).getWord 0 = 0x3FC000003FC00000
 := by
  native_decide

theorem sve_fcpy_d_0p5_vl128_semantics :
    (sveFpDupImmZ true 64 128 sveFpDupPredAll sveFpDupInit 0x60).getWord 0 = 0x3FE0000000000000
 := by
  native_decide

theorem sve_fdup_h_neg1_vl128_semantics :
    (sveFpDupImmZ false 16 128 sveFpDupPredAll sveFpDupInit 0xF0).getWord 0 = 0xBC00BC00BC00BC00
 := by
  native_decide

theorem sve_fdup_s_1p0625_vl128_semantics :
    (sveFpDupImmZ false 32 128 sveFpDupPredAll sveFpDupInit 0x71).getWord 0 = 0x3F8800003F880000
 := by
  native_decide

theorem sve_fdup_d_3p0_vl128_semantics :
    (sveFpDupImmZ false 64 128 sveFpDupPredAll sveFpDupInit 0x08).getWord 0 = 0x4008000000000000
 := by
  native_decide

theorem sve_fcpy_h_partial_neg0p25_vl128_semantics :
    (sveFpDupImmZ true 16 128 sveFpDupPredFirst9 sveFpDupInit 0xD0).getWord 0 = 0xB400B400B400B400
 := by
  native_decide

theorem sve_fcpy_s_partial_2p0_vl128_semantics :
    (sveFpDupImmZ true 32 128 sveFpDupPredFirst9 sveFpDupInit 0x00).getWord 0 = 0x4000000040000000
 := by
  native_decide

theorem sve_fcpy_d_partial_0p5_vl128_semantics :
    (sveFpDupImmZ true 64 128 sveFpDupPredFirst4 sveFpDupInit 0x60).getWord 0 = 0x3FE0000000000000
 := by
  native_decide

theorem sve_fcpy_h_partial_neg0p25_vl256_semantics :
    (sveFpDupImmZ true 16 256 sveFpDupPredFirst9 sveFpDupInit 0xD0).getWord 0 = 0xB400B400B400B400 ∧
    (sveFpDupImmZ true 16 256 sveFpDupPredFirst9 sveFpDupInit 0xD0).getWord 1 = 0x99AABBCCDDEEB400 ∧
    (sveFpDupImmZ true 16 256 sveFpDupPredFirst9 sveFpDupInit 0xD0).getWord 2 = 0x0123456789ABCDEF
 := by
  native_decide

theorem sve_fcpy_s_partial_2p0_vl256_semantics :
    (sveFpDupImmZ true 32 256 sveFpDupPredFirst9 sveFpDupInit 0x00).getWord 0 = 0x4000000040000000 ∧
    (sveFpDupImmZ true 32 256 sveFpDupPredFirst9 sveFpDupInit 0x00).getWord 1 = 0x99AABBCC40000000 ∧
    (sveFpDupImmZ true 32 256 sveFpDupPredFirst9 sveFpDupInit 0x00).getWord 2 = 0x0123456789ABCDEF
 := by
  native_decide

theorem sve_fcpy_d_partial_0p5_vl256_semantics :
    (sveFpDupImmZ true 64 256 sveFpDupPredFirst9 sveFpDupInit 0x60).getWord 0 = 0x3FE0000000000000 ∧
    (sveFpDupImmZ true 64 256 sveFpDupPredFirst9 sveFpDupInit 0x60).getWord 1 = 0x3FE0000000000000 ∧
    (sveFpDupImmZ true 64 256 sveFpDupPredFirst9 sveFpDupInit 0x60).getWord 2 = 0x0123456789ABCDEF
 := by
  native_decide

theorem sve_fdup_d_0p25_vl256_semantics :
    (sveFpDupImmZ false 64 256 sveFpDupPredAll sveFpDupInit 0x50).getWord 0 = 0x3FD0000000000000 ∧
    (sveFpDupImmZ false 64 256 sveFpDupPredAll sveFpDupInit 0x50).getWord 1 = 0x3FD0000000000000 ∧
    (sveFpDupImmZ false 64 256 sveFpDupPredAll sveFpDupInit 0x50).getWord 2 = 0x3FD0000000000000
 := by
  native_decide

/-! SVE structured contiguous loads/stores LD2/3/4 and ST2/3/4. -/

theorem sve_ld2b_encodes :
    encode (.vFp (.misc (.sveContigMulti 0 2 8 (x 0) (x 2) 0 false (x 0) 0))) =
      0xA420E040 := by
  decide +kernel

theorem sve_ld2b_imm_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 0 2 8 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveContigMulti 0 2 8 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_ld2h_encodes :
    encode (.vFp (.misc (.sveContigMulti 0 2 16 (x 0) (x 2) 0 false (x 0) 0))) =
      0xA4A0E040 := by
  decide +kernel

theorem sve_ld2h_imm_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 0 2 16 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveContigMulti 0 2 16 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_ld2w_encodes :
    encode (.vFp (.misc (.sveContigMulti 0 2 32 (x 0) (x 2) 0 false (x 0) 0))) =
      0xA520E040 := by
  decide +kernel

theorem sve_ld2w_imm_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 0 2 32 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveContigMulti 0 2 32 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_ld2d_encodes :
    encode (.vFp (.misc (.sveContigMulti 0 2 64 (x 0) (x 2) 0 false (x 0) 0))) =
      0xA5A0E040 := by
  decide +kernel

theorem sve_ld2d_imm_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 0 2 64 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveContigMulti 0 2 64 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_ld3b_encodes :
    encode (.vFp (.misc (.sveContigMulti 0 3 8 (x 0) (x 2) 0 false (x 0) 0))) =
      0xA440E040 := by
  decide +kernel

theorem sve_ld3b_imm_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 0 3 8 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveContigMulti 0 3 8 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_ld3h_encodes :
    encode (.vFp (.misc (.sveContigMulti 0 3 16 (x 0) (x 2) 0 false (x 0) 0))) =
      0xA4C0E040 := by
  decide +kernel

theorem sve_ld3h_imm_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 0 3 16 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveContigMulti 0 3 16 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_ld3w_encodes :
    encode (.vFp (.misc (.sveContigMulti 0 3 32 (x 0) (x 2) 0 false (x 0) 0))) =
      0xA540E040 := by
  decide +kernel

theorem sve_ld3w_imm_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 0 3 32 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveContigMulti 0 3 32 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_ld3d_encodes :
    encode (.vFp (.misc (.sveContigMulti 0 3 64 (x 0) (x 2) 0 false (x 0) 0))) =
      0xA5C0E040 := by
  decide +kernel

theorem sve_ld3d_imm_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 0 3 64 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveContigMulti 0 3 64 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_ld4b_encodes :
    encode (.vFp (.misc (.sveContigMulti 0 4 8 (x 0) (x 2) 0 false (x 0) 0))) =
      0xA460E040 := by
  decide +kernel

theorem sve_ld4b_imm_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 0 4 8 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveContigMulti 0 4 8 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_ld4h_encodes :
    encode (.vFp (.misc (.sveContigMulti 0 4 16 (x 0) (x 2) 0 false (x 0) 0))) =
      0xA4E0E040 := by
  decide +kernel

theorem sve_ld4h_imm_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 0 4 16 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveContigMulti 0 4 16 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_ld4w_encodes :
    encode (.vFp (.misc (.sveContigMulti 0 4 32 (x 0) (x 2) 0 false (x 0) 0))) =
      0xA560E040 := by
  decide +kernel

theorem sve_ld4w_imm_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 0 4 32 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveContigMulti 0 4 32 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_ld4d_encodes :
    encode (.vFp (.misc (.sveContigMulti 0 4 64 (x 0) (x 2) 0 false (x 0) 0))) =
      0xA5E0E040 := by
  decide +kernel

theorem sve_ld4d_imm_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 0 4 64 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveContigMulti 0 4 64 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_st2b_encodes :
    encode (.vFp (.misc (.sveContigMulti 1 2 8 (x 0) (x 2) 0 false (x 0) 0))) =
      0xE430E040 := by
  decide +kernel

theorem sve_st2b_imm_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 1 2 8 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveContigMulti 1 2 8 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_st2h_encodes :
    encode (.vFp (.misc (.sveContigMulti 1 2 16 (x 0) (x 2) 0 false (x 0) 0))) =
      0xE4B0E040 := by
  decide +kernel

theorem sve_st2h_imm_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 1 2 16 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveContigMulti 1 2 16 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_st2w_encodes :
    encode (.vFp (.misc (.sveContigMulti 1 2 32 (x 0) (x 2) 0 false (x 0) 0))) =
      0xE530E040 := by
  decide +kernel

theorem sve_st2w_imm_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 1 2 32 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveContigMulti 1 2 32 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_st2d_encodes :
    encode (.vFp (.misc (.sveContigMulti 1 2 64 (x 0) (x 2) 0 false (x 0) 0))) =
      0xE5B0E040 := by
  decide +kernel

theorem sve_st2d_imm_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 1 2 64 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveContigMulti 1 2 64 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_st3b_encodes :
    encode (.vFp (.misc (.sveContigMulti 1 3 8 (x 0) (x 2) 0 false (x 0) 0))) =
      0xE450E040 := by
  decide +kernel

theorem sve_st3b_imm_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 1 3 8 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveContigMulti 1 3 8 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_st3h_encodes :
    encode (.vFp (.misc (.sveContigMulti 1 3 16 (x 0) (x 2) 0 false (x 0) 0))) =
      0xE4D0E040 := by
  decide +kernel

theorem sve_st3h_imm_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 1 3 16 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveContigMulti 1 3 16 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_st3w_encodes :
    encode (.vFp (.misc (.sveContigMulti 1 3 32 (x 0) (x 2) 0 false (x 0) 0))) =
      0xE550E040 := by
  decide +kernel

theorem sve_st3w_imm_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 1 3 32 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveContigMulti 1 3 32 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_st3d_encodes :
    encode (.vFp (.misc (.sveContigMulti 1 3 64 (x 0) (x 2) 0 false (x 0) 0))) =
      0xE5D0E040 := by
  decide +kernel

theorem sve_st3d_imm_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 1 3 64 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveContigMulti 1 3 64 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_st4b_encodes :
    encode (.vFp (.misc (.sveContigMulti 1 4 8 (x 0) (x 2) 0 false (x 0) 0))) =
      0xE470E040 := by
  decide +kernel

theorem sve_st4b_imm_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 1 4 8 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveContigMulti 1 4 8 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_st4h_encodes :
    encode (.vFp (.misc (.sveContigMulti 1 4 16 (x 0) (x 2) 0 false (x 0) 0))) =
      0xE4F0E040 := by
  decide +kernel

theorem sve_st4h_imm_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 1 4 16 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveContigMulti 1 4 16 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_st4w_encodes :
    encode (.vFp (.misc (.sveContigMulti 1 4 32 (x 0) (x 2) 0 false (x 0) 0))) =
      0xE570E040 := by
  decide +kernel

theorem sve_st4w_imm_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 1 4 32 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveContigMulti 1 4 32 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_st4d_encodes :
    encode (.vFp (.misc (.sveContigMulti 1 4 64 (x 0) (x 2) 0 false (x 0) 0))) =
      0xE5F0E040 := by
  decide +kernel

theorem sve_st4d_imm_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 1 4 64 (x 5) (x 10) 6 false (x 0) 3)))) =
      some (.vFp (.misc (.sveContigMulti 1 4 64 (x 5) (x 10) 6 false (x 0) 3))) := by
  decide +kernel

theorem sve_ld2b_imm_encodes :
    encode (.vFp (.misc (.sveContigMulti 0 2 8 (x 0) (x 2) 0 false (x 0) 1))) =
      0xA421E040 := by
  decide +kernel

theorem sve_ld4w_reg_encodes :
    encode (.vFp (.misc (.sveContigMulti 0 4 32 (x 0) (x 2) 0 true (x 3) 0))) =
      0xA563C040 := by
  decide +kernel

theorem sve_st3h_negimm_encodes :
    encode (.vFp (.misc (.sveContigMulti 1 3 16 (x 0) (x 2) 0 false (x 0) 15))) =
      0xE4DFE040 := by
  decide +kernel

theorem sve_st4w_reg_encodes :
    encode (.vFp (.misc (.sveContigMulti 1 4 32 (x 0) (x 2) 0 true (x 3) 0))) =
      0xE5636040 := by
  decide +kernel

theorem sve_ld4w_wrap_encodes :
    encode (.vFp (.misc (.sveContigMulti 0 4 32 (x 30) (x 1) 7 false (x 0) 0))) =
      0xA560FC3E := by
  decide +kernel

theorem sve_ld2b_reg_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 0 2 8 (x 5) (x 10) 6 true (x 20) 0)))) =
      some (.vFp (.misc (.sveContigMulti 0 2 8 (x 5) (x 10) 6 true (x 20) 0))) := by
  decide +kernel

theorem sve_ld2h_reg_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 0 2 16 (x 5) (x 10) 6 true (x 20) 0)))) =
      some (.vFp (.misc (.sveContigMulti 0 2 16 (x 5) (x 10) 6 true (x 20) 0))) := by
  decide +kernel

theorem sve_ld2w_reg_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 0 2 32 (x 5) (x 10) 6 true (x 20) 0)))) =
      some (.vFp (.misc (.sveContigMulti 0 2 32 (x 5) (x 10) 6 true (x 20) 0))) := by
  decide +kernel

theorem sve_ld2d_reg_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 0 2 64 (x 5) (x 10) 6 true (x 20) 0)))) =
      some (.vFp (.misc (.sveContigMulti 0 2 64 (x 5) (x 10) 6 true (x 20) 0))) := by
  decide +kernel

theorem sve_ld3b_reg_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 0 3 8 (x 5) (x 10) 6 true (x 20) 0)))) =
      some (.vFp (.misc (.sveContigMulti 0 3 8 (x 5) (x 10) 6 true (x 20) 0))) := by
  decide +kernel

theorem sve_ld3h_reg_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 0 3 16 (x 5) (x 10) 6 true (x 20) 0)))) =
      some (.vFp (.misc (.sveContigMulti 0 3 16 (x 5) (x 10) 6 true (x 20) 0))) := by
  decide +kernel

theorem sve_ld3w_reg_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 0 3 32 (x 5) (x 10) 6 true (x 20) 0)))) =
      some (.vFp (.misc (.sveContigMulti 0 3 32 (x 5) (x 10) 6 true (x 20) 0))) := by
  decide +kernel

theorem sve_ld3d_reg_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 0 3 64 (x 5) (x 10) 6 true (x 20) 0)))) =
      some (.vFp (.misc (.sveContigMulti 0 3 64 (x 5) (x 10) 6 true (x 20) 0))) := by
  decide +kernel

theorem sve_ld4b_reg_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 0 4 8 (x 5) (x 10) 6 true (x 20) 0)))) =
      some (.vFp (.misc (.sveContigMulti 0 4 8 (x 5) (x 10) 6 true (x 20) 0))) := by
  decide +kernel

theorem sve_ld4h_reg_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 0 4 16 (x 5) (x 10) 6 true (x 20) 0)))) =
      some (.vFp (.misc (.sveContigMulti 0 4 16 (x 5) (x 10) 6 true (x 20) 0))) := by
  decide +kernel

theorem sve_ld4w_reg_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 0 4 32 (x 5) (x 10) 6 true (x 20) 0)))) =
      some (.vFp (.misc (.sveContigMulti 0 4 32 (x 5) (x 10) 6 true (x 20) 0))) := by
  decide +kernel

theorem sve_ld4d_reg_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 0 4 64 (x 5) (x 10) 6 true (x 20) 0)))) =
      some (.vFp (.misc (.sveContigMulti 0 4 64 (x 5) (x 10) 6 true (x 20) 0))) := by
  decide +kernel

theorem sve_st2b_reg_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 1 2 8 (x 5) (x 10) 6 true (x 20) 0)))) =
      some (.vFp (.misc (.sveContigMulti 1 2 8 (x 5) (x 10) 6 true (x 20) 0))) := by
  decide +kernel

theorem sve_st2h_reg_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 1 2 16 (x 5) (x 10) 6 true (x 20) 0)))) =
      some (.vFp (.misc (.sveContigMulti 1 2 16 (x 5) (x 10) 6 true (x 20) 0))) := by
  decide +kernel

theorem sve_st2w_reg_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 1 2 32 (x 5) (x 10) 6 true (x 20) 0)))) =
      some (.vFp (.misc (.sveContigMulti 1 2 32 (x 5) (x 10) 6 true (x 20) 0))) := by
  decide +kernel

theorem sve_st2d_reg_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 1 2 64 (x 5) (x 10) 6 true (x 20) 0)))) =
      some (.vFp (.misc (.sveContigMulti 1 2 64 (x 5) (x 10) 6 true (x 20) 0))) := by
  decide +kernel

theorem sve_st3b_reg_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 1 3 8 (x 5) (x 10) 6 true (x 20) 0)))) =
      some (.vFp (.misc (.sveContigMulti 1 3 8 (x 5) (x 10) 6 true (x 20) 0))) := by
  decide +kernel

theorem sve_st3h_reg_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 1 3 16 (x 5) (x 10) 6 true (x 20) 0)))) =
      some (.vFp (.misc (.sveContigMulti 1 3 16 (x 5) (x 10) 6 true (x 20) 0))) := by
  decide +kernel

theorem sve_st3w_reg_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 1 3 32 (x 5) (x 10) 6 true (x 20) 0)))) =
      some (.vFp (.misc (.sveContigMulti 1 3 32 (x 5) (x 10) 6 true (x 20) 0))) := by
  decide +kernel

theorem sve_st3d_reg_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 1 3 64 (x 5) (x 10) 6 true (x 20) 0)))) =
      some (.vFp (.misc (.sveContigMulti 1 3 64 (x 5) (x 10) 6 true (x 20) 0))) := by
  decide +kernel

theorem sve_st4b_reg_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 1 4 8 (x 5) (x 10) 6 true (x 20) 0)))) =
      some (.vFp (.misc (.sveContigMulti 1 4 8 (x 5) (x 10) 6 true (x 20) 0))) := by
  decide +kernel

theorem sve_st4h_reg_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 1 4 16 (x 5) (x 10) 6 true (x 20) 0)))) =
      some (.vFp (.misc (.sveContigMulti 1 4 16 (x 5) (x 10) 6 true (x 20) 0))) := by
  decide +kernel

theorem sve_st4w_reg_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 1 4 32 (x 5) (x 10) 6 true (x 20) 0)))) =
      some (.vFp (.misc (.sveContigMulti 1 4 32 (x 5) (x 10) 6 true (x 20) 0))) := by
  decide +kernel

theorem sve_st4d_reg_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigMulti 1 4 64 (x 5) (x 10) 6 true (x 20) 0)))) =
      some (.vFp (.misc (.sveContigMulti 1 4 64 (x 5) (x 10) 6 true (x 20) 0))) := by
  decide +kernel

def sveMultiMem : Memory :=
  let m := Memory.zero.write64 0x1000 0x0706050403020100
  let m := m.write64 0x1008 0x0F0E0D0C0B0A0908
  let m := m.write64 0x1010 0x1716151413121110
  let m := m.write64 0x1018 0x1F1E1D1C1B1A1918
  let m := m.write64 0x1020 0x2726252423222120
  let m := m.write64 0x1028 0x2F2E2D2C2B2A2928
  let m := m.write64 0x1030 0x3736353433323130
  let m := m.write64 0x1038 0x3F3E3D3C3B3A3938
  let m := m.write64 0x1040 0x4746454443424140
  let m := m.write64 0x1048 0x4F4E4D4C4B4A4948
  let m := m.write64 0x1050 0x5756555453525150
  let m := m.write64 0x1058 0x5F5E5D5C5B5A5958
  let m := m.write64 0x1060 0x6766656463626160
  let m := m.write64 0x1068 0x6F6E6D6C6B6A6968
  let m := m.write64 0x1070 0x7776757473727170
  let m := m.write64 0x1078 0x7F7E7D7C7B7A7978
  m

def sveMultiPredAll : PReg := PReg.zero.setWord 0 0xFFFFFFFF
def sveMultiPredFirst9 : PReg := PReg.zero.setWord 0 0x1FF
def sveMultiPredFirst4 : PReg := PReg.zero.setWord 0 0xF

theorem sve_ld2b_semantics :
    (sveContigMultiLoadRegZ sveMultiMem 0x1000 sveMultiPredAll 8 2 128 0).getWord 0 = 0x0E0C0A0806040200 ∧
    (sveContigMultiLoadRegZ sveMultiMem 0x1000 sveMultiPredAll 8 2 128 0).getWord 1 = 0x1E1C1A1816141210 := by
  native_decide

theorem sve_ld2b_r1_semantics :
    (sveContigMultiLoadRegZ sveMultiMem 0x1000 sveMultiPredAll 8 2 128 1).getWord 0 = 0x0F0D0B0907050301 ∧
    (sveContigMultiLoadRegZ sveMultiMem 0x1000 sveMultiPredAll 8 2 128 1).getWord 1 = 0x1F1D1B1917151311 := by
  native_decide

theorem sve_ld3h_partial_semantics :
    (sveContigMultiLoadRegZ sveMultiMem 0x1000 sveMultiPredFirst9 16 3 128 0).getWord 0 = 0x13120D0C07060100 ∧
    (sveContigMultiLoadRegZ sveMultiMem 0x1000 sveMultiPredFirst9 16 3 128 0).getWord 1 = 0x0000000000001918 := by
  native_decide

theorem sve_ld4w_semantics :
    (sveContigMultiLoadRegZ sveMultiMem 0x1000 sveMultiPredAll 32 4 128 2).getWord 0 = 0x1B1A19180B0A0908 ∧
    (sveContigMultiLoadRegZ sveMultiMem 0x1000 sveMultiPredAll 32 4 128 2).getWord 1 = 0x3B3A39382B2A2928 := by
  native_decide

theorem sve_ld4d_vl256_semantics :
    (sveContigMultiLoadRegZ sveMultiMem 0x1000 sveMultiPredAll 64 4 256 0).getWord 0 = 0x0706050403020100 ∧
    (sveContigMultiLoadRegZ sveMultiMem 0x1000 sveMultiPredAll 64 4 256 0).getWord 1 = 0x2726252423222120 ∧
    (sveContigMultiLoadRegZ sveMultiMem 0x1000 sveMultiPredAll 64 4 256 0).getWord 2 = 0x4746454443424140 ∧
    (sveContigMultiLoadRegZ sveMultiMem 0x1000 sveMultiPredAll 64 4 256 0).getWord 3 = 0x6766656463626160 := by
  native_decide

theorem sve_ld2b_wrap_state_semantics :
    ((sveContigMultiLoadState sveMultiMem 0x1000 sveMultiPredAll 8 2 128 31 (({ vl := 128 } : SveState))).getZ (x 31)).getWord 0 = 0x0E0C0A0806040200 ∧
    ((sveContigMultiLoadState sveMultiMem 0x1000 sveMultiPredAll 8 2 128 31 (({ vl := 128 } : SveState))).getZ (x 31)).getWord 1 = 0x1E1C1A1816141210 ∧
    ((sveContigMultiLoadState sveMultiMem 0x1000 sveMultiPredAll 8 2 128 31 (({ vl := 128 } : SveState))).getZ (x 0)).getWord 0 = 0x0F0D0B0907050301 ∧
    ((sveContigMultiLoadState sveMultiMem 0x1000 sveMultiPredAll 8 2 128 31 (({ vl := 128 } : SveState))).getZ (x 0)).getWord 1 = 0x1F1D1B1917151311 := by
  native_decide

def sveMultiZ8 : ZReg :=
  let z := ZReg.zero.setWord 0 0xA7A6A5A4A3A2A1A0
  let z := z.setWord 1 0xAFAEADACABAAA9A8
  let z := z.setWord 2 0xB7B6B5B4B3B2B1B0
  let z := z.setWord 3 0xBFBEBDBCBBBAB9B8
  z

def sveMultiZ16 : ZReg :=
  let z := ZReg.zero.setWord 0 0x1103110211011100
  let z := z.setWord 1 0x1107110611051104
  let z := z.setWord 2 0x110B110A11091108
  let z := z.setWord 3 0x110F110E110D110C
  z

def sveMultiZ64 : ZReg :=
  let z := ZReg.zero.setWord 0 0x1111111111111111
  let z := z.setWord 1 0x2222222222222222
  let z := z.setWord 2 0x3333333333333333
  let z := z.setWord 3 0x4444444444444444
  z

theorem sve_st2b_r0_semantics :
    (sveContigMultiStoreMem sveMultiZ8 Memory.zero 0x2000 sveMultiPredAll 8 2 128 0).read64 0x2000 = 0x00A300A200A100A0 ∧
    (sveContigMultiStoreMem sveMultiZ8 Memory.zero 0x2000 sveMultiPredAll 8 2 128 0).read64 0x2008 = 0x00A700A600A500A4 := by
  native_decide

theorem sve_st2b_r1_semantics :
    (sveContigMultiStoreMem sveMultiZ8 Memory.zero 0x2000 sveMultiPredAll 8 2 128 1).read64 0x2000 = 0xA300A200A100A000 ∧
    (sveContigMultiStoreMem sveMultiZ8 Memory.zero 0x2000 sveMultiPredAll 8 2 128 1).read64 0x2008 = 0xA700A600A500A400 := by
  native_decide

theorem sve_st2b_partial_semantics :
    (sveContigMultiStoreMem sveMultiZ8 Memory.zero 0x2000 sveMultiPredFirst9 8 2 128 1).read64 0x2000 = 0xA300A200A100A000 ∧
    (sveContigMultiStoreMem sveMultiZ8 Memory.zero 0x2000 sveMultiPredFirst9 8 2 128 1).read64 0x2008 = 0xA700A600A500A400 := by
  native_decide

theorem sve_st3h_semantics :
    (sveContigMultiStoreMem sveMultiZ16 Memory.zero 0x2000 sveMultiPredAll 16 3 128 2).read64 0x2000 = 0x0000110000000000 ∧
    (sveContigMultiStoreMem sveMultiZ16 Memory.zero 0x2000 sveMultiPredAll 16 3 128 2).read64 0x2008 = 0x0000000011010000 ∧
    (sveContigMultiStoreMem sveMultiZ16 Memory.zero 0x2000 sveMultiPredAll 16 3 128 2).read64 0x2010 = 0x1103000000001102 ∧
    (sveContigMultiStoreMem sveMultiZ16 Memory.zero 0x2000 sveMultiPredAll 16 3 128 2).read64 0x2018 = 0x0000110400000000 ∧
    (sveContigMultiStoreMem sveMultiZ16 Memory.zero 0x2000 sveMultiPredAll 16 3 128 2).read64 0x2020 = 0x0000000011050000 ∧
    (sveContigMultiStoreMem sveMultiZ16 Memory.zero 0x2000 sveMultiPredAll 16 3 128 2).read64 0x2028 = 0x1107000000001106 ∧
    (sveContigMultiStoreMem sveMultiZ16 Memory.zero 0x2000 sveMultiPredAll 16 3 128 2).read64 0x2030 = 0x0000000000000000 ∧
    (sveContigMultiStoreMem sveMultiZ16 Memory.zero 0x2000 sveMultiPredAll 16 3 128 2).read64 0x2038 = 0x0000000000000000 := by
  native_decide

theorem sve_st4d_vl256_semantics :
    (sveContigMultiStoreMem sveMultiZ64 Memory.zero 0x2000 sveMultiPredAll 64 4 256 3).read64 0x2018 = 0x1111111111111111 ∧
    (sveContigMultiStoreMem sveMultiZ64 Memory.zero 0x2000 sveMultiPredAll 64 4 256 3).read64 0x2038 = 0x2222222222222222 ∧
    (sveContigMultiStoreMem sveMultiZ64 Memory.zero 0x2000 sveMultiPredAll 64 4 256 3).read64 0x2058 = 0x3333333333333333 ∧
    (sveContigMultiStoreMem sveMultiZ64 Memory.zero 0x2000 sveMultiPredAll 64 4 256 3).read64 0x2078 = 0x4444444444444444 := by
  native_decide

def sveMultiWrapState : SveState :=
  let s := ({ vl := 128 } : SveState)
  let s := s.setZ (x 30) (ZReg.zero.setWord 0 0x1111111111111111)
  let s := s.setZ (x 31) (ZReg.zero.setWord 0 0x2222222222222222)
  let s := s.setZ (x 0) (ZReg.zero.setWord 0 0x3333333333333333)
  s.setZ (x 1) (ZReg.zero.setWord 0 0x4444444444444444)

theorem sve_st4b_wrap_state_semantics :
    (sveContigMultiStoreState sveMultiWrapState Memory.zero 0x2000 sveMultiPredAll
      8 4 128 30).read64 0x2000 = 0x4433221144332211 ∧
    (sveContigMultiStoreState sveMultiWrapState Memory.zero 0x2000 sveMultiPredAll
      8 4 128 30).read64 0x2008 = 0x4433221144332211 := by
  native_decide

/-! SVE F32MM/F64MM FMMLA matrix multiply-accumulate. -/

theorem sve_fmmla_s_encodes :
    encode (.vFp (.misc (.sveFmmla .f32 (x 0) (x 2) (x 3)))) =
      0x64A3E440 := by
  decide +kernel

theorem sve_fmmla_d_encodes :
    encode (.vFp (.misc (.sveFmmla .f64 (x 0) (x 2) (x 3)))) =
      0x64E3E440 := by
  decide +kernel

theorem sve_fmmla_d_z31_encodes :
    encode (.vFp (.misc (.sveFmmla .f64 (x 31) (x 10) (x 20)))) =
      0x64F4E55F := by
  decide +kernel

theorem sve_fmmla_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveFmmla .f32 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveFmmla .f32 (x 5) (x 10) (x 20)))) := by
  decide +kernel

theorem sve_fmmla_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveFmmla .f64 (x 5) (x 10) (x 20))))) =
      some (.vFp (.misc (.sveFmmla .f64 (x 5) (x 10) (x 20)))) := by
  decide +kernel

def sveFmmlaSa : ZReg :=
  let z := ZReg.zero.setWord 0 0x400000003F800000
  let z := z.setWord 1 0x4080000040400000
  z

def sveFmmlaSn : ZReg :=
  let z := ZReg.zero.setWord 0 0x400000003F800000
  let z := z.setWord 1 0x4080000040400000
  z

def sveFmmlaSm : ZReg :=
  let z := ZReg.zero.setWord 0 0x4040000040000000
  let z := z.setWord 1 0x40A0000040800000
  z

def sveFmmlaSa1 : ZReg :=
  let z := ZReg.zero.setWord 0 0xC01000003FC00000
  let z := z.setWord 1 0x408000003F000000
  z

def sveFmmlaSn1 : ZReg :=
  let z := ZReg.zero.setWord 0 0x400000003E800000
  let z := z.setWord 1 0x40400000BFC00000
  z

def sveFmmlaSm1 : ZReg :=
  let z := ZReg.zero.setWord 0 0x3F800000C0000000
  let z := z.setWord 1 0x402000003F000000
  z

def sveFmmlaSa256 : ZReg :=
  let z := ZReg.zero.setWord 0 0x400000003F800000
  let z := z.setWord 1 0x4080000040400000
  let z := z.setWord 2 0x40C0000040A00000
  let z := z.setWord 3 0x4100000040E00000
  z

def sveFmmlaSn256 : ZReg :=
  let z := ZReg.zero.setWord 0 0x3F8000003F000000
  let z := z.setWord 1 0x400000003FC00000
  let z := z.setWord 2 0x4040000040200000
  let z := z.setWord 3 0x4080000040600000
  z

def sveFmmlaSm256 : ZReg :=
  let z := ZReg.zero.setWord 0 0x3F80000040000000
  let z := z.setWord 1 0x3E8000003F000000
  let z := z.setWord 2 0x4000000040800000
  let z := z.setWord 3 0x3F0000003F800000
  z

def sveFmmlaDa : ZReg :=
  let z := ZReg.zero.setWord 0 0x3FF0000000000000
  let z := z.setWord 1 0x4000000000000000
  let z := z.setWord 2 0x4008000000000000
  let z := z.setWord 3 0x4010000000000000
  z

def sveFmmlaDn : ZReg :=
  let z := ZReg.zero.setWord 0 0x3FF0000000000000
  let z := z.setWord 1 0x4000000000000000
  let z := z.setWord 2 0x4008000000000000
  let z := z.setWord 3 0x4010000000000000
  z

def sveFmmlaDm : ZReg :=
  let z := ZReg.zero.setWord 0 0x4000000000000000
  let z := z.setWord 1 0x4008000000000000
  let z := z.setWord 2 0x4010000000000000
  let z := z.setWord 3 0x4014000000000000
  z

def sveFmmlaDa1 : ZReg :=
  let z := ZReg.zero.setWord 0 0x3FF8000000000000
  let z := z.setWord 1 0xC002000000000000
  let z := z.setWord 2 0x3FE0000000000000
  let z := z.setWord 3 0x4010000000000000
  z

def sveFmmlaDn1 : ZReg :=
  let z := ZReg.zero.setWord 0 0x3FD0000000000000
  let z := z.setWord 1 0x4000000000000000
  let z := z.setWord 2 0xBFF8000000000000
  let z := z.setWord 3 0x4008000000000000
  z

def sveFmmlaDm1 : ZReg :=
  let z := ZReg.zero.setWord 0 0xC000000000000000
  let z := z.setWord 1 0x3FF0000000000000
  let z := z.setWord 2 0x3FE0000000000000
  let z := z.setWord 3 0x4004000000000000
  z

def sveFmmlaD2a : ZReg :=
  let z := ZReg.zero.setWord 0 0x3FF4000000000000
  let z := z.setWord 1 0xC004000000000000
  z

def sveFmmlaD2n : ZReg :=
  let z := ZReg.zero.setWord 0 0x4008000000000000
  let z := z.setWord 1 0x4010000000000000
  z

def sveFmmlaD2m : ZReg :=
  let z := ZReg.zero.setWord 0 0x3FE0000000000000
  let z := z.setWord 1 0x4000000000000000
  z

theorem sve_fmmla_s_semantics :
    (sveFmmlaZ false 128 sveFmmlaSa sveFmmlaSn sveFmmlaSm).getWord 0 = 0x4180000041100000 ∧
    (sveFmmlaZ false 128 sveFmmlaSa sveFmmlaSn sveFmmlaSm).getWord 1 = 0x4210000041A80000 := by
  native_decide

theorem sve_fmmla_s_frac_semantics :
    (sveFmmlaZ false 128 sveFmmlaSa1 sveFmmlaSn1 sveFmmlaSm1).getWord 0 = 0x4038000040400000 ∧
    (sveFmmlaZ false 128 sveFmmlaSa1 sveFmmlaSn1 sveFmmlaSm1).getWord 1 = 0x412C000040D00000 := by
  native_decide

theorem sve_fmmla_s_vl256_semantics :
    (sveFmmlaZ false 256 sveFmmlaSa256 sveFmmlaSn256 sveFmmlaSm256).getWord 0 = 0x4020000040400000 ∧
    (sveFmmlaZ false 256 sveFmmlaSa256 sveFmmlaSn256 sveFmmlaSm256).getWord 1 = 0x40A8000041000000 ∧
    (sveFmmlaZ false 256 sveFmmlaSa256 sveFmmlaSn256 sveFmmlaSm256).getWord 2 = 0x4120000041A80000 ∧
    (sveFmmlaZ false 256 sveFmmlaSa256 sveFmmlaSn256 sveFmmlaSm256).getWord 3 = 0x4158000041E80000 := by
  native_decide

theorem sve_fmmla_d_vl256_semantics :
    (sveFmmlaZ true 256 sveFmmlaDa sveFmmlaDn sveFmmlaDm).getWord 0 = 0x4022000000000000 ∧
    (sveFmmlaZ true 256 sveFmmlaDa sveFmmlaDn sveFmmlaDm).getWord 1 = 0x4030000000000000 ∧
    (sveFmmlaZ true 256 sveFmmlaDa sveFmmlaDn sveFmmlaDm).getWord 2 = 0x4035000000000000 ∧
    (sveFmmlaZ true 256 sveFmmlaDa sveFmmlaDn sveFmmlaDm).getWord 3 = 0x4042000000000000 := by
  native_decide

theorem sve_fmmla_d_frac_semantics :
    (sveFmmlaZ true 256 sveFmmlaDa1 sveFmmlaDn1 sveFmmlaDm1).getWord 0 = 0x4008000000000000 ∧
    (sveFmmlaZ true 256 sveFmmlaDa1 sveFmmlaDn1 sveFmmlaDm1).getWord 1 = 0x4007000000000000 ∧
    (sveFmmlaZ true 256 sveFmmlaDa1 sveFmmlaDn1 sveFmmlaDm1).getWord 2 = 0x401A000000000000 ∧
    (sveFmmlaZ true 256 sveFmmlaDa1 sveFmmlaDn1 sveFmmlaDm1).getWord 3 = 0x4025800000000000 := by
  native_decide

theorem sve_fmmla_d_vl128_noop_semantics :
    (sveFmmlaZ true 128 sveFmmlaD2a sveFmmlaD2n sveFmmlaD2m).getWord 0 = 0x3FF4000000000000 ∧
    (sveFmmlaZ true 128 sveFmmlaD2a sveFmmlaD2n sveFmmlaD2m).getWord 1 = 0xC004000000000000 := by
  native_decide

def sveFmmlaDa512 : ZReg :=
  let z := ZReg.zero.setWord 0 0x3FF0000000000000
  let z := z.setWord 1 0x4000000000000000
  let z := z.setWord 2 0x4008000000000000
  let z := z.setWord 3 0x4010000000000000
  let z := z.setWord 4 0x4014000000000000
  let z := z.setWord 5 0x4018000000000000
  let z := z.setWord 6 0x401C000000000000
  let z := z.setWord 7 0x4020000000000000
  z

def sveFmmlaDn512 : ZReg :=
  let z := ZReg.zero.setWord 0 0x3FE0000000000000
  let z := z.setWord 1 0x3FF0000000000000
  let z := z.setWord 2 0x3FF8000000000000
  let z := z.setWord 3 0x4000000000000000
  let z := z.setWord 4 0x4004000000000000
  let z := z.setWord 5 0x4008000000000000
  let z := z.setWord 6 0x400C000000000000
  let z := z.setWord 7 0x4010000000000000
  z

def sveFmmlaDm512 : ZReg :=
  let z := ZReg.zero.setWord 0 0x4000000000000000
  let z := z.setWord 1 0x3FF0000000000000
  let z := z.setWord 2 0x3FE0000000000000
  let z := z.setWord 3 0x3FD0000000000000
  let z := z.setWord 4 0x3FF0000000000000
  let z := z.setWord 5 0x3FE0000000000000
  let z := z.setWord 6 0x4000000000000000
  let z := z.setWord 7 0x3FF8000000000000
  z

theorem sve_fmmla_d_vl512_semantics :
    (sveFmmlaZ true 512 sveFmmlaDa512 sveFmmlaDn512 sveFmmlaDm512).getWord 0 = 0x4008000000000000 ∧
    (sveFmmlaZ true 512 sveFmmlaDa512 sveFmmlaDn512 sveFmmlaDm512).getWord 1 = 0x4004000000000000 ∧
    (sveFmmlaZ true 512 sveFmmlaDa512 sveFmmlaDn512 sveFmmlaDm512).getWord 2 = 0x4020000000000000 ∧
    (sveFmmlaZ true 512 sveFmmlaDa512 sveFmmlaDn512 sveFmmlaDm512).getWord 3 = 0x4015000000000000 ∧
    (sveFmmlaZ true 512 sveFmmlaDa512 sveFmmlaDn512 sveFmmlaDm512).getWord 4 = 0x4022000000000000 ∧
    (sveFmmlaZ true 512 sveFmmlaDa512 sveFmmlaDn512 sveFmmlaDm512).getWord 5 = 0x402F000000000000 ∧
    (sveFmmlaZ true 512 sveFmmlaDa512 sveFmmlaDn512 sveFmmlaDm512).getWord 6 = 0x4029000000000000 ∧
    (sveFmmlaZ true 512 sveFmmlaDa512 sveFmmlaDn512 sveFmmlaDm512).getWord 7 = 0x4035000000000000 := by
  native_decide

/-! SVE integer compare immediate with signed/unsigned immediates. -/

theorem sve_cmpimm_cmpeq_s_encodes :
    encode (.vFp (.misc (.sveCmpImm .eq false 32 0 1 (x 2) 0))) =
      0x25808440 := by
  decide +kernel

theorem sve_cmpimm_cmpgt_s_encodes :
    encode (.vFp (.misc (.sveCmpImm .gt false 32 0 1 (x 2) 5))) =
      0x25850450 := by
  decide +kernel

theorem sve_cmpimm_cmplt_b_encodes :
    encode (.vFp (.misc (.sveCmpImm .lt false 8 0 1 (x 2) 15))) =
      0x250F2440 := by
  decide +kernel

theorem sve_cmpimm_cmple_b_encodes :
    encode (.vFp (.misc (.sveCmpImm .le false 8 0 1 (x 2) 16))) =
      0x25102450 := by
  decide +kernel

theorem sve_cmpimm_cmpne_s_neg_encodes :
    encode (.vFp (.misc (.sveCmpImm .ne false 32 0 1 (x 2) 31))) =
      0x259F8450 := by
  decide +kernel

theorem sve_cmpimm_cmphi_b_encodes :
    encode (.vFp (.misc (.sveCmpImm .hi true 8 0 1 (x 2) 5))) =
      0x24214450 := by
  decide +kernel

theorem sve_cmpimm_cmphs_b_encodes :
    encode (.vFp (.misc (.sveCmpImm .hs true 8 0 1 (x 2) 127))) =
      0x243FC440 := by
  decide +kernel

theorem sve_cmpimm_cmplo_b_encodes :
    encode (.vFp (.misc (.sveCmpImm .lo true 8 0 1 (x 2) 1))) =
      0x24206440 := by
  decide +kernel

theorem sve_cmpimm_cmpls_b_encodes :
    encode (.vFp (.misc (.sveCmpImm .ls true 8 0 1 (x 2) 31))) =
      0x2427E450 := by
  decide +kernel

theorem sve_cmplt_alias_encodes :
    encode (.vFp (.misc (.sveCmp .lt 32 0 1 (x 2) (x 3)))) =
      0x24828470 := by
  decide +kernel

theorem sve_cmple_alias_encodes :
    encode (.vFp (.misc (.sveCmp .le 32 0 1 (x 2) (x 3)))) =
      0x24828460 := by
  decide +kernel

theorem sve_cmplo_alias_encodes :
    encode (.vFp (.misc (.sveCmp .lo 32 0 1 (x 2) (x 3)))) =
      0x24820470 := by
  decide +kernel

theorem sve_cmpls_alias_encodes :
    encode (.vFp (.misc (.sveCmp .ls 32 0 1 (x 2) (x 3)))) =
      0x24820460 := by
  decide +kernel

theorem sve_cmpimm_gt_roundtrip :
    decode? (encode (.vFp (.misc (.sveCmpImm .gt false 32 3 6 (x 5) 31)))) =
      some (.vFp (.misc (.sveCmpImm .gt false 32 3 6 (x 5) 31))) := by
  decide +kernel

theorem sve_cmpimm_ge_roundtrip :
    decode? (encode (.vFp (.misc (.sveCmpImm .ge false 32 3 6 (x 5) 16)))) =
      some (.vFp (.misc (.sveCmpImm .ge false 32 3 6 (x 5) 16))) := by
  decide +kernel

theorem sve_cmpimm_lt_roundtrip :
    decode? (encode (.vFp (.misc (.sveCmpImm .lt false 32 3 6 (x 5) 16)))) =
      some (.vFp (.misc (.sveCmpImm .lt false 32 3 6 (x 5) 16))) := by
  decide +kernel

theorem sve_cmpimm_le_roundtrip :
    decode? (encode (.vFp (.misc (.sveCmpImm .le false 32 3 6 (x 5) 16)))) =
      some (.vFp (.misc (.sveCmpImm .le false 32 3 6 (x 5) 16))) := by
  decide +kernel

theorem sve_cmpimm_eq_roundtrip :
    decode? (encode (.vFp (.misc (.sveCmpImm .eq false 32 3 6 (x 5) 16)))) =
      some (.vFp (.misc (.sveCmpImm .eq false 32 3 6 (x 5) 16))) := by
  decide +kernel

theorem sve_cmpimm_ne_roundtrip :
    decode? (encode (.vFp (.misc (.sveCmpImm .ne false 32 3 6 (x 5) 31)))) =
      some (.vFp (.misc (.sveCmpImm .ne false 32 3 6 (x 5) 31))) := by
  decide +kernel

theorem sve_cmpimm_hi_roundtrip :
    decode? (encode (.vFp (.misc (.sveCmpImm .hi true 64 3 6 (x 5) 127)))) =
      some (.vFp (.misc (.sveCmpImm .hi true 64 3 6 (x 5) 127))) := by
  decide +kernel

theorem sve_cmpimm_hs_roundtrip :
    decode? (encode (.vFp (.misc (.sveCmpImm .hs true 64 3 6 (x 5) 5)))) =
      some (.vFp (.misc (.sveCmpImm .hs true 64 3 6 (x 5) 5))) := by
  decide +kernel

theorem sve_cmpimm_lo_roundtrip :
    decode? (encode (.vFp (.misc (.sveCmpImm .lo true 64 3 6 (x 5) 5)))) =
      some (.vFp (.misc (.sveCmpImm .lo true 64 3 6 (x 5) 5))) := by
  decide +kernel

theorem sve_cmpimm_ls_roundtrip :
    decode? (encode (.vFp (.misc (.sveCmpImm .ls true 64 3 6 (x 5) 127)))) =
      some (.vFp (.misc (.sveCmpImm .ls true 64 3 6 (x 5) 127))) := by
  decide +kernel

def sveCmpImmZb : ZReg :=
  let z := ZReg.zero.setWord 0 0x03807F0002FF0100
  let z := z.setWord 1 0x81060005FF04FE00
  z

def sveCmpImmZh : ZReg :=
  let z := ZReg.zero.setWord 0 0xFFF0000FFFFF0000
  let z := z.setWord 1 0x00020001FF80007F
  z

def sveCmpImmZs : ZReg :=
  let z := ZReg.zero.setWord 0 0xFFFFFFFF00000000
  let z := z.setWord 1 0xFFFFFFF00000000F
  z

def sveCmpImmZd : ZReg :=
  let z := ZReg.zero.setWord 0 0xFFFFFFFFFFFFFFFF
  let z := z.setWord 1 0x0000000000000000
  z

def sveCmpImmZb256 : ZReg :=
  let z := ZReg.zero.setWord 0 0x03807F0002FF0100
  let z := z.setWord 1 0x81060005FF04FE00
  let z := z.setWord 2 0x03807F0002FF0100
  let z := z.setWord 3 0x81060005FF04FE00
  z

def sveCmpImmPredAll : PReg := PReg.zero.setWord 0 0xFFFFFFFF
def sveCmpImmPredPartial : PReg := PReg.zero.setWord 0 0x11

theorem sve_cmpimm_signed_eq_b_semantics :
    (sveCmpImmMask .eq false 8 128 sveCmpImmPredAll sveCmpImmZb 0).getWord 0 = 0x0000000000002111 := by
  native_decide

theorem sve_cmpimm_signed_ne_b_neg16_semantics :
    (sveCmpImmMask .ne false 8 128 sveCmpImmPredAll sveCmpImmZb 16).getWord 0 = 0x000000000000FFFF := by
  native_decide

theorem sve_cmpimm_signed_gt_s_semantics :
    (sveCmpImmMask .gt false 32 128 sveCmpImmPredAll sveCmpImmZs 31).getWord 0 = 0x0000000000000101 := by
  native_decide

theorem sve_cmpimm_signed_ge_h_semantics :
    (sveCmpImmMask .ge false 16 128 sveCmpImmPredAll sveCmpImmZh 15).getWord 0 = 0x0000000000000110 := by
  native_decide

theorem sve_cmpimm_signed_lt_h_semantics :
    (sveCmpImmMask .lt false 16 128 sveCmpImmPredAll sveCmpImmZh 0).getWord 0 = 0x0000000000000444 := by
  native_decide

theorem sve_cmpimm_signed_le_d_semantics :
    (sveCmpImmMask .le false 64 128 sveCmpImmPredAll sveCmpImmZd 0).getWord 0 = 0x0000000000000101 := by
  native_decide

theorem sve_cmpimm_unsigned_hi_b_semantics :
    (sveCmpImmMask .hi true 8 128 sveCmpImmPredAll sveCmpImmZb 100).getWord 0 = 0x0000000000008A64 := by
  native_decide

theorem sve_cmpimm_unsigned_hs_h_semantics :
    (sveCmpImmMask .hs true 16 128 sveCmpImmPredAll sveCmpImmZh 15).getWord 0 = 0x0000000000000554 := by
  native_decide

theorem sve_cmpimm_unsigned_lo_s_semantics :
    (sveCmpImmMask .lo true 32 128 sveCmpImmPredAll sveCmpImmZs 16).getWord 0 = 0x0000000000000101 := by
  native_decide

theorem sve_cmpimm_unsigned_ls_d_semantics :
    (sveCmpImmMask .ls true 64 128 sveCmpImmPredAll sveCmpImmZd 127).getWord 0 = 0x0000000000000100 := by
  native_decide

theorem sve_cmpimm_partial_pred_b_semantics :
    (sveCmpImmMask .eq false 8 128 sveCmpImmPredPartial sveCmpImmZb 0).getWord 0 = 0x0000000000000011 := by
  native_decide

theorem sve_cmpimm_signed_eq_b_vl256_semantics :
    (sveCmpImmMask .eq false 8 256 sveCmpImmPredAll sveCmpImmZb256 0).getWord 0 = 0x0000000021112111 := by
  native_decide

/-! SVE integer compare with wide (64-bit) elements. -/

theorem sve_cmpwide_eq_8_encodes :
    encode (.vFp (.misc (.sveCmpWide .eq 8 0 1 (x 2) (x 3)))) =
      0x24032440 := by
  decide +kernel

theorem sve_cmpwide_ne_16_encodes :
    encode (.vFp (.misc (.sveCmpWide .ne 16 0 1 (x 2) (x 3)))) =
      0x24432450 := by
  decide +kernel

theorem sve_cmpwide_ge_32_encodes :
    encode (.vFp (.misc (.sveCmpWide .ge 32 0 1 (x 2) (x 3)))) =
      0x24834440 := by
  decide +kernel

theorem sve_cmpwide_gt_8_encodes :
    encode (.vFp (.misc (.sveCmpWide .gt 8 0 1 (x 2) (x 3)))) =
      0x24034450 := by
  decide +kernel

theorem sve_cmpwide_lt_16_encodes :
    encode (.vFp (.misc (.sveCmpWide .lt 16 0 1 (x 2) (x 3)))) =
      0x24436440 := by
  decide +kernel

theorem sve_cmpwide_le_32_encodes :
    encode (.vFp (.misc (.sveCmpWide .le 32 0 1 (x 2) (x 3)))) =
      0x24836450 := by
  decide +kernel

theorem sve_cmpwide_hs_8_encodes :
    encode (.vFp (.misc (.sveCmpWide .hs 8 0 1 (x 2) (x 3)))) =
      0x2403C440 := by
  decide +kernel

theorem sve_cmpwide_hi_16_encodes :
    encode (.vFp (.misc (.sveCmpWide .hi 16 0 1 (x 2) (x 3)))) =
      0x2443C450 := by
  decide +kernel

theorem sve_cmpwide_lo_32_encodes :
    encode (.vFp (.misc (.sveCmpWide .lo 32 0 1 (x 2) (x 3)))) =
      0x2483E440 := by
  decide +kernel

theorem sve_cmpwide_ls_8_encodes :
    encode (.vFp (.misc (.sveCmpWide .ls 8 0 1 (x 2) (x 3)))) =
      0x2403E450 := by
  decide +kernel

theorem sve_cmpwide_eq_boundary_encodes :
    encode (.vFp (.misc (.sveCmpWide .eq 8 5 7 (x 10) (x 20)))) =
      0x24143D45 := by
  decide +kernel

theorem sve_cmpwide_ls_boundary_encodes :
    encode (.vFp (.misc (.sveCmpWide .ls 32 5 7 (x 10) (x 20)))) =
      0x2494FD55 := by
  decide +kernel

theorem sve_cmpwide_eq_roundtrip :
    decode? (encode (.vFp (.misc (.sveCmpWide .eq 8 3 6 (x 5) (x 20))))) =
      some (.vFp (.misc (.sveCmpWide .eq 8 3 6 (x 5) (x 20)))) := by
  decide +kernel

theorem sve_cmpwide_ne_roundtrip :
    decode? (encode (.vFp (.misc (.sveCmpWide .ne 16 3 6 (x 5) (x 20))))) =
      some (.vFp (.misc (.sveCmpWide .ne 16 3 6 (x 5) (x 20)))) := by
  decide +kernel

theorem sve_cmpwide_gt_roundtrip :
    decode? (encode (.vFp (.misc (.sveCmpWide .gt 32 3 6 (x 5) (x 20))))) =
      some (.vFp (.misc (.sveCmpWide .gt 32 3 6 (x 5) (x 20)))) := by
  decide +kernel

theorem sve_cmpwide_ge_roundtrip :
    decode? (encode (.vFp (.misc (.sveCmpWide .ge 32 3 6 (x 5) (x 20))))) =
      some (.vFp (.misc (.sveCmpWide .ge 32 3 6 (x 5) (x 20)))) := by
  decide +kernel

theorem sve_cmpwide_lt_roundtrip :
    decode? (encode (.vFp (.misc (.sveCmpWide .lt 32 3 6 (x 5) (x 20))))) =
      some (.vFp (.misc (.sveCmpWide .lt 32 3 6 (x 5) (x 20)))) := by
  decide +kernel

theorem sve_cmpwide_le_roundtrip :
    decode? (encode (.vFp (.misc (.sveCmpWide .le 16 3 6 (x 5) (x 20))))) =
      some (.vFp (.misc (.sveCmpWide .le 16 3 6 (x 5) (x 20)))) := by
  decide +kernel

theorem sve_cmpwide_hi_roundtrip :
    decode? (encode (.vFp (.misc (.sveCmpWide .hi 8 3 6 (x 5) (x 20))))) =
      some (.vFp (.misc (.sveCmpWide .hi 8 3 6 (x 5) (x 20)))) := by
  decide +kernel

theorem sve_cmpwide_hs_roundtrip :
    decode? (encode (.vFp (.misc (.sveCmpWide .hs 32 3 6 (x 5) (x 20))))) =
      some (.vFp (.misc (.sveCmpWide .hs 32 3 6 (x 5) (x 20)))) := by
  decide +kernel

theorem sve_cmpwide_lo_roundtrip :
    decode? (encode (.vFp (.misc (.sveCmpWide .lo 32 3 6 (x 5) (x 20))))) =
      some (.vFp (.misc (.sveCmpWide .lo 32 3 6 (x 5) (x 20)))) := by
  decide +kernel

theorem sve_cmpwide_ls_roundtrip :
    decode? (encode (.vFp (.misc (.sveCmpWide .ls 32 3 6 (x 5) (x 20))))) =
      some (.vFp (.misc (.sveCmpWide .ls 32 3 6 (x 5) (x 20)))) := by
  decide +kernel

def sveCmpWideZb : ZReg :=
  let z := ZReg.zero.setWord 0 0x05FE0280FF7F0100
  let z := z.setWord 1 0xF907D62AC040F60A
  z

def sveCmpWideZh : ZReg :=
  let z := ZReg.zero.setWord 0 0xFFFF7FFF00010000
  let z := z.setWord 1 0x0005FFFE00028000
  z

def sveCmpWideZs : ZReg :=
  let z := ZReg.zero.setWord 0 0x0000000100000000
  let z := z.setWord 1 0xFFFFFFFF7FFFFFFF
  z

def sveCmpWideWd1 : ZReg :=
  let z := ZReg.zero.setWord 0 0xFFFFFFFFFFFFFFFF
  let z := z.setWord 1 0x000000000000000A
  z

def sveCmpWideWd2 : ZReg :=
  let z := ZReg.zero.setWord 0 0x0000000000000000
  let z := z.setWord 1 0xFFFFFFFFFFFFFFFF
  z

def sveCmpWideWd3 : ZReg :=
  let z := ZReg.zero.setWord 0 0x0000000000000001
  let z := z.setWord 1 0xFFFFFFFFFFFFFFFF
  z

def sveCmpWidePredAll : PReg := PReg.zero.setWord 0 0xFFFFFFFF
def sveCmpWidePredPartial : PReg := PReg.zero.setWord 0 0xFF

theorem sve_cmpwide_signed_eq_b_semantics :
    (sveCmpWideMask .eq 8 128 sveCmpWidePredAll sveCmpWideZb sveCmpWideWd1).getWord 0 = 0x0000000000000108 := by
  native_decide

theorem sve_cmpwide_signed_ne_b_semantics :
    (sveCmpWideMask .ne 8 128 sveCmpWidePredAll sveCmpWideZb sveCmpWideWd1).getWord 0 = 0x000000000000FEF7 := by
  native_decide

theorem sve_cmpwide_signed_gt_h_semantics :
    (sveCmpWideMask .gt 16 128 sveCmpWidePredAll sveCmpWideZh sveCmpWideWd2).getWord 0 = 0x0000000000004414 := by
  native_decide

theorem sve_cmpwide_signed_ge_h_semantics :
    (sveCmpWideMask .ge 16 128 sveCmpWidePredAll sveCmpWideZh sveCmpWideWd2).getWord 0 = 0x0000000000004415 := by
  native_decide

theorem sve_cmpwide_signed_lt_s_semantics :
    (sveCmpWideMask .lt 32 128 sveCmpWidePredAll sveCmpWideZs sveCmpWideWd3).getWord 0 = 0x0000000000000001 := by
  native_decide

theorem sve_cmpwide_signed_le_s_semantics :
    (sveCmpWideMask .le 32 128 sveCmpWidePredAll sveCmpWideZs sveCmpWideWd3).getWord 0 = 0x0000000000001011 := by
  native_decide

theorem sve_cmpwide_unsigned_hi_b_semantics :
    (sveCmpWideMask .hi 8 128 sveCmpWidePredAll sveCmpWideZb sveCmpWideWd1).getWord 0 = 0x000000000000BE00 := by
  native_decide

theorem sve_cmpwide_unsigned_hs_h_semantics :
    (sveCmpWideMask .hs 16 128 sveCmpWidePredAll sveCmpWideZh sveCmpWideWd2).getWord 0 = 0x0000000000000055 := by
  native_decide

theorem sve_cmpwide_unsigned_lo_s_semantics :
    (sveCmpWideMask .lo 32 128 sveCmpWidePredAll sveCmpWideZs sveCmpWideWd3).getWord 0 = 0x0000000000001101 := by
  native_decide

theorem sve_cmpwide_unsigned_ls_b_semantics :
    (sveCmpWideMask .ls 8 128 sveCmpWidePredAll sveCmpWideZb sveCmpWideWd1).getWord 0 = 0x00000000000041FF := by
  native_decide

theorem sve_cmpwide_partial_pred_h_semantics :
    (sveCmpWideMask .eq 16 128 sveCmpWidePredPartial sveCmpWideZh sveCmpWideWd2).getWord 0 = 0x0000000000000001 := by
  native_decide

def sveCmpWideZb256 : ZReg :=
  let z := ZReg.zero.setWord 0 0x05FE0280FF7F0100
  let z := z.setWord 1 0xF907D62AC040F60A
  let z := z.setWord 2 0x05FE0280FF7F0100
  let z := z.setWord 3 0xF907D62AC040F60A
  z

def sveCmpWideWd256 : ZReg :=
  let z := ZReg.zero.setWord 0 0xFFFFFFFFFFFFFFFF
  let z := z.setWord 1 0x000000000000000A
  let z := z.setWord 2 0x000000000000000A
  let z := z.setWord 3 0xFFFFFFFFFFFFFF80
  z

theorem sve_cmpwide_eq_b_vl256_semantics :
    (sveCmpWideMask .eq 8 256 sveCmpWidePredAll sveCmpWideZb256 sveCmpWideWd256).getWord 0 = 0x0000000000000108 := by
  native_decide

/-! SVE floating-point compare with zero immediate and FCMUO/LT/LE. -/

theorem sve_fpcmpeqzero_eq_16_encodes :
    encode (.vFp (.misc (.sveFpCmpZero .eq 16 0 1 (x 2)))) =
      0x65522440 := by
  decide +kernel

theorem sve_fpcmpeqzero_eq_32_encodes :
    encode (.vFp (.misc (.sveFpCmpZero .eq 32 0 1 (x 2)))) =
      0x65922440 := by
  decide +kernel

theorem sve_fpcmpeqzero_eq_64_encodes :
    encode (.vFp (.misc (.sveFpCmpZero .eq 64 0 1 (x 2)))) =
      0x65D22440 := by
  decide +kernel

theorem sve_fpcmpeqzero_ne_32_encodes :
    encode (.vFp (.misc (.sveFpCmpZero .ne 32 0 1 (x 2)))) =
      0x65932440 := by
  decide +kernel

theorem sve_fpcmpeqzero_ge_16_encodes :
    encode (.vFp (.misc (.sveFpCmpZero .ge 16 0 1 (x 2)))) =
      0x65502440 := by
  decide +kernel

theorem sve_fpcmpeqzero_gt_32_encodes :
    encode (.vFp (.misc (.sveFpCmpZero .gt 32 0 1 (x 2)))) =
      0x65902450 := by
  decide +kernel

theorem sve_fpcmpeqzero_lt_16_encodes :
    encode (.vFp (.misc (.sveFpCmpZero .lt 16 0 1 (x 2)))) =
      0x65512440 := by
  decide +kernel

theorem sve_fpcmpeqzero_le_64_encodes :
    encode (.vFp (.misc (.sveFpCmpZero .le 64 0 1 (x 2)))) =
      0x65D12450 := by
  decide +kernel

theorem sve_fpcmpeqzero_eq_64_boundary_encodes :
    encode (.vFp (.misc (.sveFpCmpZero .eq 64 5 7 (x 31)))) =
      0x65D23FE5 := by
  decide +kernel

theorem sve_fpcmpeqzero_eq_16_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpCmpZero .eq 16 3 6 (x 5))))) =
      some (.vFp (.misc (.sveFpCmpZero .eq 16 3 6 (x 5)))) := by
  decide +kernel

theorem sve_fpcmpeqzero_ne_32_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpCmpZero .ne 32 3 6 (x 5))))) =
      some (.vFp (.misc (.sveFpCmpZero .ne 32 3 6 (x 5)))) := by
  decide +kernel

theorem sve_fpcmpeqzero_ge_16_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpCmpZero .ge 16 3 6 (x 5))))) =
      some (.vFp (.misc (.sveFpCmpZero .ge 16 3 6 (x 5)))) := by
  decide +kernel

theorem sve_fpcmpeqzero_gt_32_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpCmpZero .gt 32 3 6 (x 5))))) =
      some (.vFp (.misc (.sveFpCmpZero .gt 32 3 6 (x 5)))) := by
  decide +kernel

theorem sve_fpcmpeqzero_lt_16_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpCmpZero .lt 16 3 6 (x 5))))) =
      some (.vFp (.misc (.sveFpCmpZero .lt 16 3 6 (x 5)))) := by
  decide +kernel

theorem sve_fpcmpeqzero_le_64_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpCmpZero .le 64 3 6 (x 5))))) =
      some (.vFp (.misc (.sveFpCmpZero .le 64 3 6 (x 5)))) := by
  decide +kernel

theorem sve_fcmuo_s_encodes :
    encode (.vFp (.misc (.sveFpCmp .uo 32 0 1 (x 2) (x 3)))) =
      0x6583C440 := by
  decide +kernel

theorem sve_fcmlt_s_alias_encodes :
    encode (.vFp (.misc (.sveFpCmp .lt 32 0 1 (x 2) (x 3)))) =
      0x65824470 := by
  decide +kernel

theorem sve_fcmle_s_alias_encodes :
    encode (.vFp (.misc (.sveFpCmp .le 32 0 1 (x 2) (x 3)))) =
      0x65824460 := by
  decide +kernel

theorem sve_fcmuo_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpCmp .uo 32 3 6 (x 5) (x 20))))) =
      some (.vFp (.misc (.sveFpCmp .uo 32 3 6 (x 5) (x 20)))) := by
  decide +kernel

def sveFpZeroZh : ZReg :=
  let z := ZReg.zero.setWord 0 0xBC003C0080000000
  let z := z.setWord 1 0x4000FC007C007E00
  z

def sveFpZeroZs : ZReg :=
  let z := ZReg.zero.setWord 0 0x8000000000000000
  let z := z.setWord 1 0xBF8000007FC00000
  z

def sveFpZeroZd : ZReg :=
  let z := ZReg.zero.setWord 0 0x7FF8000000000000
  let z := z.setWord 1 0xBFF0000000000000
  z

def sveFpZeroPredAll : PReg := PReg.zero.setWord 0 0xFFFFFFFF
def sveFpZeroPredFirst2S : PReg := PReg.zero.setWord 0 0x11

theorem sve_fpcmpeqzero_eq_h_semantics :
    (sveFpCmpZeroMask .eq 16 128 sveFpZeroPredAll sveFpZeroZh).getWord 0 = 0x0000000000000005 := by
  native_decide

theorem sve_fpcmpeqzero_ne_h_semantics :
    (sveFpCmpZeroMask .ne 16 128 sveFpZeroPredAll sveFpZeroZh).getWord 0 = 0x0000000000005550 := by
  native_decide

theorem sve_fpcmpeqzero_ge_h_semantics :
    (sveFpCmpZeroMask .ge 16 128 sveFpZeroPredAll sveFpZeroZh).getWord 0 = 0x0000000000004415 := by
  native_decide

theorem sve_fpcmpeqzero_eq_s_semantics :
    (sveFpCmpZeroMask .eq 32 128 sveFpZeroPredAll sveFpZeroZs).getWord 0 = 0x0000000000000011 := by
  native_decide

theorem sve_fpcmpeqzero_gt_s_semantics :
    (sveFpCmpZeroMask .gt 32 128 sveFpZeroPredAll sveFpZeroZs).getWord 0 = 0x0000000000000000 := by
  native_decide

theorem sve_fpcmpeqzero_lt_s_semantics :
    (sveFpCmpZeroMask .lt 32 128 sveFpZeroPredAll sveFpZeroZs).getWord 0 = 0x0000000000001000 := by
  native_decide

theorem sve_fpcmpeqzero_le_s_semantics :
    (sveFpCmpZeroMask .le 32 128 sveFpZeroPredAll sveFpZeroZs).getWord 0 = 0x0000000000001011 := by
  native_decide

theorem sve_fpcmpeqzero_ne_d_semantics :
    (sveFpCmpZeroMask .ne 64 128 sveFpZeroPredAll sveFpZeroZd).getWord 0 = 0x0000000000000101 := by
  native_decide

theorem sve_fpcmpeqzero_lt_d_semantics :
    (sveFpCmpZeroMask .lt 64 128 sveFpZeroPredAll sveFpZeroZd).getWord 0 = 0x0000000000000100 := by
  native_decide

theorem sve_fpcmpeqzero_le_d_semantics :
    (sveFpCmpZeroMask .le 64 128 sveFpZeroPredAll sveFpZeroZd).getWord 0 = 0x0000000000000100 := by
  native_decide

theorem sve_fpcmpeqzero_partial_eq_s_semantics :
    (sveFpCmpZeroMask .eq 32 128 sveFpZeroPredFirst2S sveFpZeroZs).getWord 0 = 0x0000000000000011 := by
  native_decide

def sveFpUoZ : ZReg :=
  let z := ZReg.zero.setWord 0 0x8000000000000000
  let z := z.setWord 1 0xBF8000007FC00000
  z

def sveFpUoZeroZ : ZReg :=
  let z := ZReg.zero.setWord 0 0x8000000000000000
  let z := z.setWord 1 0xBF8000003F800000
  z

theorem sve_fcmuo_s_semantics :
    (sveFpCmpMask .uo 32 128 sveFpZeroPredAll sveFpUoZ sveFpUoZeroZ).getWord 0 = 0x100 := by
  native_decide

def sveFpZeroZs256 : ZReg :=
  let z := ZReg.zero.setWord 0 0x8000000000000000
  let z := z.setWord 1 0xBF8000007FC00000
  let z := z.setWord 2 0x8000000000000000
  let z := z.setWord 3 0xBF8000007FC00000
  z

theorem sve_fpcmpeqzero_eq_s_vl256_semantics :
    (sveFpCmpZeroMask .eq 32 256 sveFpZeroPredAll sveFpZeroZs256).getWord 0 = 0x0000000000110011 := by
  native_decide

/-! SVE INSR scalar insert and FABD floating-point absolute difference. -/

theorem sve_insr_b_encodes :
    encode (.vFp (.misc (.sveInsr 8 (x 0) (x 1)))) =
      0x05243820 := by
  decide +kernel

theorem sve_insr_h_encodes :
    encode (.vFp (.misc (.sveInsr 16 (x 0) (x 1)))) =
      0x05643820 := by
  decide +kernel

theorem sve_insr_s_encodes :
    encode (.vFp (.misc (.sveInsr 32 (x 0) (x 1)))) =
      0x05A43820 := by
  decide +kernel

theorem sve_insr_d_encodes :
    encode (.vFp (.misc (.sveInsr 64 (x 0) (x 1)))) =
      0x05E43820 := by
  decide +kernel

theorem sve_insr_z5_w10_encodes :
    encode (.vFp (.misc (.sveInsr 32 (x 5) (x 10)))) =
      0x05A43945 := by
  decide +kernel

theorem sve_insr_z31_x30_encodes :
    encode (.vFp (.misc (.sveInsr 64 (x 31) (x 30)))) =
      0x05E43BDF := by
  decide +kernel

theorem sve_fabd_h_encodes :
    encode (.vFp (.misc (.sveFabd 16 0 (x 0) (x 1)))) =
      0x65488020 := by
  decide +kernel

theorem sve_fabd_s_encodes :
    encode (.vFp (.misc (.sveFabd 32 0 (x 0) (x 1)))) =
      0x65888020 := by
  decide +kernel

theorem sve_fabd_d_encodes :
    encode (.vFp (.misc (.sveFabd 64 0 (x 0) (x 1)))) =
      0x65C88020 := by
  decide +kernel

theorem sve_fabd_z5_z10_p6_encodes :
    encode (.vFp (.misc (.sveFabd 32 6 (x 5) (x 10)))) =
      0x65889945 := by
  decide +kernel

theorem sve_insr_b_roundtrip :
    decode? (encode (.vFp (.misc (.sveInsr 8 (x 5) (x 20))))) =
      some (.vFp (.misc (.sveInsr 8 (x 5) (x 20)))) := by
  decide +kernel

theorem sve_insr_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveInsr 16 (x 5) (x 20))))) =
      some (.vFp (.misc (.sveInsr 16 (x 5) (x 20)))) := by
  decide +kernel

theorem sve_insr_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveInsr 32 (x 5) (x 20))))) =
      some (.vFp (.misc (.sveInsr 32 (x 5) (x 20)))) := by
  decide +kernel

theorem sve_insr_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveInsr 64 (x 5) (x 20))))) =
      some (.vFp (.misc (.sveInsr 64 (x 5) (x 20)))) := by
  decide +kernel

theorem sve_fabd_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFabd 16 6 (x 5) (x 20))))) =
      some (.vFp (.misc (.sveFabd 16 6 (x 5) (x 20)))) := by
  decide +kernel

theorem sve_fabd_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveFabd 32 6 (x 5) (x 20))))) =
      some (.vFp (.misc (.sveFabd 32 6 (x 5) (x 20)))) := by
  decide +kernel

theorem sve_fabd_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveFabd 64 6 (x 5) (x 20))))) =
      some (.vFp (.misc (.sveFabd 64 6 (x 5) (x 20)))) := by
  decide +kernel

def sveInsrZb : ZReg :=
  let z := ZReg.zero.setWord 0 0x1716151413121110
  let z := z.setWord 1 0x1F1E1D1C1B1A1918
  z

def sveInsrZh : ZReg :=
  let z := ZReg.zero.setWord 0 0x1003100210011000
  let z := z.setWord 1 0x1007100610051004
  z

def sveInsrZs : ZReg :=
  let z := ZReg.zero.setWord 0 0x5566778811223344
  let z := z.setWord 1 0xDDEEFF0099AABBCC
  z

def sveInsrZd : ZReg :=
  let z := ZReg.zero.setWord 0 0x0123456789ABCDEF
  let z := z.setWord 1 0xFEDCBA9876543210
  z

theorem sve_insr_b_semantics :
    (sveInsrZ 8 128 sveInsrZb 0x1AB).getWord 0 = 0x16151413121110AB ∧
    (sveInsrZ 8 128 sveInsrZb 0x1AB).getWord 1 = 0x1E1D1C1B1A191817 := by
  native_decide

theorem sve_insr_h_semantics :
    (sveInsrZ 16 128 sveInsrZh 0x2CDEF).getWord 0 = 0x100210011000CDEF ∧
    (sveInsrZ 16 128 sveInsrZh 0x2CDEF).getWord 1 = 0x1006100510041003 := by
  native_decide

theorem sve_insr_s_semantics :
    (sveInsrZ 32 128 sveInsrZs 0x89ABCDEF).getWord 0 = 0x1122334489ABCDEF ∧
    (sveInsrZ 32 128 sveInsrZs 0x89ABCDEF).getWord 1 = 0x99AABBCC55667788 := by
  native_decide

theorem sve_insr_d_semantics :
    (sveInsrZ 64 128 sveInsrZd 0xFEDCBA9876543210).getWord 0 = 0xFEDCBA9876543210 ∧
    (sveInsrZ 64 128 sveInsrZd 0xFEDCBA9876543210).getWord 1 = 0x0123456789ABCDEF := by
  native_decide

def sveFabdA16 : ZReg :=
  let z := ZReg.zero.setWord 0 0xB8000000C0803E00
  let z := z.setWord 1 0x3400C40040004200
  z

def sveFabdB16 : ZReg :=
  let z := ZReg.zero.setWord 0 0x4080C2003800BC00
  let z := z.setWord 1 0xC1003C003A00BE00
  z

theorem sve_fabd_h_semantics :
    (sveFabdZ 16 128 sveFpZeroPredAll sveFabdA16 sveFabdB16).getWord 0 = 0x4180420041804100 ∧
    (sveFabdZ 16 128 sveFpZeroPredAll sveFabdA16 sveFabdB16).getWord 1 = 0x418045003D004480 := by
  native_decide

def sveFabdA32 : ZReg :=
  let z := ZReg.zero.setWord 0 0xC01000003FC00000
  let z := z.setWord 1 0xBF00000000000000
  z

def sveFabdB32 : ZReg :=
  let z := ZReg.zero.setWord 0 0x3F000000BF800000
  let z := z.setWord 1 0x40100000C0400000
  z

theorem sve_fabd_s_semantics :
    (sveFabdZ 32 128 sveFpZeroPredAll sveFabdA32 sveFabdB32).getWord 0 = 0x4030000040200000 ∧
    (sveFabdZ 32 128 sveFpZeroPredAll sveFabdA32 sveFabdB32).getWord 1 = 0x4030000040400000 := by
  native_decide

def sveFabdA64 : ZReg :=
  let z := ZReg.zero.setWord 0 0x3FF8000000000000
  let z := z.setWord 1 0xC002000000000000
  z

def sveFabdB64 : ZReg :=
  let z := ZReg.zero.setWord 0 0xBFF0000000000000
  let z := z.setWord 1 0x3FE0000000000000
  z

theorem sve_fabd_d_semantics :
    (sveFabdZ 64 128 sveFpZeroPredAll sveFabdA64 sveFabdB64).getWord 0 = 0x4004000000000000 ∧
    (sveFabdZ 64 128 sveFpZeroPredAll sveFabdA64 sveFabdB64).getWord 1 = 0x4006000000000000 := by
  native_decide

theorem sve_fabd_s_partial_semantics :
    (sveFabdZ 32 128 sveFpZeroPredFirst2S sveFabdA32 sveFabdB32).getWord 0 = 0x4030000040200000 ∧
    (sveFabdZ 32 128 sveFpZeroPredFirst2S sveFabdA32 sveFabdB32).getWord 1 = 0xBF00000000000000 := by
  native_decide

def sveFabdA32_256 : ZReg :=
  let z := ZReg.zero.setWord 0 0xC01000003FC00000
  let z := z.setWord 1 0xBF00000000000000
  let z := z.setWord 2 0x4000000040400000
  let z := z.setWord 3 0x3E800000C0800000
  z

def sveFabdB32_256 : ZReg :=
  let z := ZReg.zero.setWord 0 0x3F000000BF800000
  let z := z.setWord 1 0x40100000C0400000
  let z := z.setWord 2 0x3F400000BFC00000
  let z := z.setWord 3 0xC02000003F800000
  z

theorem sve_fabd_s_vl256_semantics :
    (sveFabdZ 32 256 sveFpZeroPredAll sveFabdA32_256 sveFabdB32_256).getWord 0 = 0x4030000040200000 ∧
    (sveFabdZ 32 256 sveFpZeroPredAll sveFabdA32_256 sveFabdB32_256).getWord 1 = 0x4030000040400000 ∧
    (sveFabdZ 32 256 sveFpZeroPredAll sveFabdA32_256 sveFabdB32_256).getWord 2 = 0x3FA0000040900000 ∧
    (sveFabdZ 32 256 sveFpZeroPredAll sveFabdA32_256 sveFabdB32_256).getWord 3 = 0x4030000040A00000 := by
  native_decide

/-! SVE2 XAR XOR-and-rotate. -/

theorem sve_xar_b_3_encodes :
    encode (.vFp (.misc (.sveXar 8 (x 0) (x 1) 3))) =
      0x042D3420 := by
  decide +kernel

theorem sve_xar_h_5_encodes :
    encode (.vFp (.misc (.sveXar 16 (x 0) (x 1) 5))) =
      0x043B3420 := by
  decide +kernel

theorem sve_xar_s_9_encodes :
    encode (.vFp (.misc (.sveXar 32 (x 0) (x 1) 9))) =
      0x04773420 := by
  decide +kernel

theorem sve_xar_d_17_encodes :
    encode (.vFp (.misc (.sveXar 64 (x 0) (x 1) 17))) =
      0x04EF3420 := by
  decide +kernel

theorem sve_xar_b_7_z5_encodes :
    encode (.vFp (.misc (.sveXar 8 (x 5) (x 10) 7))) =
      0x04293545 := by
  decide +kernel

theorem sve_xar_d_63_z31_encodes :
    encode (.vFp (.misc (.sveXar 64 (x 31) (x 20) 63))) =
      0x04A1369F := by
  decide +kernel

theorem sve_xar_b_8_encodes :
    encode (.vFp (.misc (.sveXar 8 (x 0) (x 1) 8))) =
      0x04283420 := by
  decide +kernel

theorem sve_xar_b_3_roundtrip :
    decode? (encode (.vFp (.misc (.sveXar 8 (x 5) (x 20) 3)))) =
      some (.vFp (.misc (.sveXar 8 (x 5) (x 20) 3))) := by
  decide +kernel

theorem sve_xar_h_5_roundtrip :
    decode? (encode (.vFp (.misc (.sveXar 16 (x 5) (x 20) 5)))) =
      some (.vFp (.misc (.sveXar 16 (x 5) (x 20) 5))) := by
  decide +kernel

theorem sve_xar_s_9_roundtrip :
    decode? (encode (.vFp (.misc (.sveXar 32 (x 5) (x 20) 9)))) =
      some (.vFp (.misc (.sveXar 32 (x 5) (x 20) 9))) := by
  decide +kernel

theorem sve_xar_d_17_roundtrip :
    decode? (encode (.vFp (.misc (.sveXar 64 (x 5) (x 20) 17)))) =
      some (.vFp (.misc (.sveXar 64 (x 5) (x 20) 17))) := by
  decide +kernel

theorem sve_xar_b_8_roundtrip :
    decode? (encode (.vFp (.misc (.sveXar 8 (x 5) (x 20) 8)))) =
      some (.vFp (.misc (.sveXar 8 (x 5) (x 20) 8))) := by
  decide +kernel

theorem sve_xar_d_64_roundtrip :
    decode? (encode (.vFp (.misc (.sveXar 64 (x 5) (x 20) 64)))) =
      some (.vFp (.misc (.sveXar 64 (x 5) (x 20) 64))) := by
  decide +kernel

def sveXarBa : ZReg :=
  let z := ZReg.zero.setWord 0 0xF0DEBC9A78563412
  let z := z.setWord 1 0xF0DEBC9A78563412
  z

def sveXarBb : ZReg :=
  let z := ZReg.zero.setWord 0 0xEECCAA884422110F
  let z := z.setWord 1 0xEECCAA884422110F
  z

theorem sve_xar_b_1_semantics :
    (sveXarZ 8 128 sveXarBa sveXarBb 1).getWord 0 = 0x0F090B091E3A928E ∧
    (sveXarZ 8 128 sveXarBa sveXarBb 1).getWord 1 = 0x0F090B091E3A928E := by
  native_decide

theorem sve_xar_b_3_semantics :
    (sveXarZ 8 128 sveXarBa sveXarBb 3).getWord 0 = 0xC342C242878EA4A3 ∧
    (sveXarZ 8 128 sveXarBa sveXarBb 3).getWord 1 = 0xC342C242878EA4A3 := by
  native_decide

theorem sve_xar_b_7_semantics :
    (sveXarZ 8 128 sveXarBa sveXarBb 7).getWord 0 = 0x3C242C2478E84A3A ∧
    (sveXarZ 8 128 sveXarBa sveXarBb 7).getWord 1 = 0x3C242C2478E84A3A := by
  native_decide

theorem sve_xar_b_8_semantics :
    (sveXarZ 8 128 sveXarBa sveXarBb 8).getWord 0 = 0x1E1216123C74251D ∧
    (sveXarZ 8 128 sveXarBa sveXarBb 8).getWord 1 = 0x1E1216123C74251D := by
  native_decide

def sveXarHa : ZReg :=
  let z := ZReg.zero.setWord 0 0xDEF09ABC56781234
  let z := z.setWord 1 0x69784B5A2D3C0F1E
  z

def sveXarHb : ZReg :=
  let z := ZReg.zero.setWord 0 0x44442222111100FF
  let z := z.setWord 1 0xEEEECCCCAAAA8888
  z

theorem sve_xar_h_5_semantics :
    (sveXarZ 16 128 sveXarHa sveXarHb 5).getWord 0 = 0xA4D5F5C44A3B5896 ∧
    (sveXarZ 16 128 sveXarHa sveXarHb 5).getWord 1 = 0xB43CB43CB43CB43C := by
  native_decide

def sveXarSa : ZReg :=
  let z := ZReg.zero.setWord 0 0x9ABCDEF012345678
  let z := z.setWord 1 0x4B5A69780F1E2D3C
  z

def sveXarSb : ZReg :=
  let z := ZReg.zero.setWord 0 0xF0F0F0F00F0F0F0F
  let z := z.setWord 1 0x55555555AAAAAAAA
  z

theorem sve_xar_s_9_semantics :
    (sveXarZ 32 128 sveXarSa sveXarSb 9).getWord 0 = 0x00352617BB8E9DAC ∧
    (sveXarZ 32 128 sveXarSa sveXarSb 9).getWord 1 = 0x168F079ECB52DA43 := by
  native_decide

def sveXarDa : ZReg :=
  let z := ZReg.zero.setWord 0 0x0123456789ABCDEF
  let z := z.setWord 1 0xFEDCBA9876543210
  z

def sveXarDb : ZReg :=
  let z := ZReg.zero.setWord 0 0x1111111111111111
  let z := z.setWord 1 0xAAAAAAAAAAAAAAAA
  z

theorem sve_xar_d_17_semantics :
    (sveXarZ 64 128 sveXarDa sveXarDb 17).getWord 0 = 0x6E7F08192A3B4C5D ∧
    (sveXarZ 64 128 sveXarDa sveXarDb 17).getWord 1 = 0x4C5D2A3B08196E7F := by
  native_decide

theorem sve_xar_d_64_xor_semantics :
    (sveXarZ 64 128 sveXarDa sveXarDb 64).getWord 0 = 0x1032547698BADCFE ∧
    (sveXarZ 64 128 sveXarDa sveXarDb 64).getWord 1 = 0x54761032DCFE98BA := by
  native_decide

/-! SVE FMULX floating-point multiply with 0*Inf handling. -/

theorem sve_fmulx_h_encodes :
    encode (.vFp (.misc (.sveFmulx 16 0 (x 0) (x 1)))) =
      0x654A8020 := by
  decide +kernel

theorem sve_fmulx_s_encodes :
    encode (.vFp (.misc (.sveFmulx 32 0 (x 0) (x 1)))) =
      0x658A8020 := by
  decide +kernel

theorem sve_fmulx_d_encodes :
    encode (.vFp (.misc (.sveFmulx 64 0 (x 0) (x 1)))) =
      0x65CA8020 := by
  decide +kernel

theorem sve_fmulx_z5_p6_z20_encodes :
    encode (.vFp (.misc (.sveFmulx 32 6 (x 5) (x 20)))) =
      0x658A9A85 := by
  decide +kernel

theorem sve_fmulx_z31_p7_z20_encodes :
    encode (.vFp (.misc (.sveFmulx 64 7 (x 31) (x 20)))) =
      0x65CA9E9F := by
  decide +kernel

theorem sve_fmulx_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFmulx 16 6 (x 5) (x 20))))) =
      some (.vFp (.misc (.sveFmulx 16 6 (x 5) (x 20)))) := by
  decide +kernel

theorem sve_fmulx_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveFmulx 32 6 (x 5) (x 20))))) =
      some (.vFp (.misc (.sveFmulx 32 6 (x 5) (x 20)))) := by
  decide +kernel

theorem sve_fmulx_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveFmulx 64 6 (x 5) (x 20))))) =
      some (.vFp (.misc (.sveFmulx 64 6 (x 5) (x 20)))) := by
  decide +kernel

def sveFmulxA16 : ZReg :=
  let z := ZReg.zero.setWord 0 0xFC007C0080000000
  let z := z.setWord 1 0xB8004200C0803E00
  z

def sveFmulxB16 : ZReg :=
  let z := ZReg.zero.setWord 0 0x000080007C007C00
  let z := z.setWord 1 0x400044003800BC00
  z

theorem sve_fmulx_h_semantics :
    (sveFmulxZ 16 128 sveFpZeroPredAll sveFmulxA16 sveFmulxB16).getWord 0 = 0xC000C000C0004000 ∧
    (sveFmulxZ 16 128 sveFpZeroPredAll sveFmulxA16 sveFmulxB16).getWord 1 = 0xBC004A00BC80BE00 := by
  native_decide

def sveFmulxA32 : ZReg :=
  let z := ZReg.zero.setWord 0 0x8000000000000000
  let z := z.setWord 1 0xFF8000007F800000
  z

def sveFmulxB32 : ZReg :=
  let z := ZReg.zero.setWord 0 0x7F8000007F800000
  let z := z.setWord 1 0x0000000080000000
  z

theorem sve_fmulx_s_semantics :
    (sveFmulxZ 32 128 sveFpZeroPredAll sveFmulxA32 sveFmulxB32).getWord 0 = 0xC000000040000000 ∧
    (sveFmulxZ 32 128 sveFpZeroPredAll sveFmulxA32 sveFmulxB32).getWord 1 = 0xC0000000C0000000 := by
  native_decide

def sveFmulxA64 : ZReg :=
  let z := ZReg.zero.setWord 0 0x0000000000000000
  let z := z.setWord 1 0x8000000000000000
  z

def sveFmulxB64 : ZReg :=
  let z := ZReg.zero.setWord 0 0x7FF0000000000000
  let z := z.setWord 1 0x7FF0000000000000
  z

theorem sve_fmulx_d_semantics :
    (sveFmulxZ 64 128 sveFpZeroPredAll sveFmulxA64 sveFmulxB64).getWord 0 = 0x4000000000000000 ∧
    (sveFmulxZ 64 128 sveFpZeroPredAll sveFmulxA64 sveFmulxB64).getWord 1 = 0xC000000000000000 := by
  native_decide

theorem sve_fmulx_s_partial_semantics :
    (sveFmulxZ 32 128 sveFpZeroPredFirst2S sveFmulxA32 sveFmulxB32).getWord 0 = 0xC000000040000000 ∧
    (sveFmulxZ 32 128 sveFpZeroPredFirst2S sveFmulxA32 sveFmulxB32).getWord 1 = 0xFF8000007F800000 := by
  native_decide

def sveFmulxA32_256 : ZReg :=
  let z := ZReg.zero.setWord 0 0x8000000000000000
  let z := z.setWord 1 0xFF8000007F800000
  let z := z.setWord 2 0xC01000003FC00000
  let z := z.setWord 3 0xBF00000040400000
  z

def sveFmulxB32_256 : ZReg :=
  let z := ZReg.zero.setWord 0 0x7F8000007F800000
  let z := z.setWord 1 0x0000000080000000
  let z := z.setWord 2 0x3F000000BF800000
  let z := z.setWord 3 0x4000000040800000
  z

theorem sve_fmulx_s_vl256_semantics :
    (sveFmulxZ 32 256 sveFpZeroPredAll sveFmulxA32_256 sveFmulxB32_256).getWord 0 = 0xC000000040000000 ∧
    (sveFmulxZ 32 256 sveFpZeroPredAll sveFmulxA32_256 sveFmulxB32_256).getWord 1 = 0xC0000000C0000000 ∧
    (sveFmulxZ 32 256 sveFpZeroPredAll sveFmulxA32_256 sveFmulxB32_256).getWord 2 = 0xBF900000BFC00000 ∧
    (sveFmulxZ 32 256 sveFpZeroPredAll sveFmulxA32_256 sveFmulxB32_256).getWord 3 = 0xBF80000041400000 := by
  native_decide

/-! SVE FDIVR floating-point reverse divide. -/

theorem sve_fdivr_h_encodes :
    encode (.vFp (.misc (.sveFdivr 16 0 (x 0) (x 1)))) =
      0x654C8020 := by
  decide +kernel

theorem sve_fdivr_s_encodes :
    encode (.vFp (.misc (.sveFdivr 32 0 (x 0) (x 1)))) =
      0x658C8020 := by
  decide +kernel

theorem sve_fdivr_d_encodes :
    encode (.vFp (.misc (.sveFdivr 64 0 (x 0) (x 1)))) =
      0x65CC8020 := by
  decide +kernel

theorem sve_fdivr_z5_p6_z20_encodes :
    encode (.vFp (.misc (.sveFdivr 32 6 (x 5) (x 20)))) =
      0x658C9A85 := by
  decide +kernel

theorem sve_fdivr_z31_p7_z20_encodes :
    encode (.vFp (.misc (.sveFdivr 64 7 (x 31) (x 20)))) =
      0x65CC9E9F := by
  decide +kernel

theorem sve_fdivr_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFdivr 16 6 (x 5) (x 20))))) =
      some (.vFp (.misc (.sveFdivr 16 6 (x 5) (x 20)))) := by
  decide +kernel

theorem sve_fdivr_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveFdivr 32 6 (x 5) (x 20))))) =
      some (.vFp (.misc (.sveFdivr 32 6 (x 5) (x 20)))) := by
  decide +kernel

theorem sve_fdivr_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveFdivr 64 6 (x 5) (x 20))))) =
      some (.vFp (.misc (.sveFdivr 64 6 (x 5) (x 20)))) := by
  decide +kernel

def sveFdivrA16 : ZReg :=
  let z := ZReg.zero.setWord 0 0x4500440042004000
  let z := z.setWord 1 0x3E004600BC003C00
  z

def sveFdivrB16 : ZReg :=
  let z := ZReg.zero.setWord 0 0x4000420046004800
  let z := z.setWord 1 0xC10000003C003C00
  z

theorem sve_fdivr_h_semantics :
    (sveFdivrZ 16 128 sveFpZeroPredAll sveFdivrA16 sveFdivrB16).getWord 0 = 0x36663A0040004400 ∧
    (sveFdivrZ 16 128 sveFpZeroPredAll sveFdivrA16 sveFdivrB16).getWord 1 = 0xBEAB0000BC003C00 := by
  native_decide

def sveFdivrA32 : ZReg :=
  let z := ZReg.zero.setWord 0 0x4040000040000000
  let z := z.setWord 1 0x40A0000040800000
  z

def sveFdivrB32 : ZReg :=
  let z := ZReg.zero.setWord 0 0x40C0000041000000
  let z := z.setWord 1 0x4000000040400000
  z

theorem sve_fdivr_s_semantics :
    (sveFdivrZ 32 128 sveFpZeroPredAll sveFdivrA32 sveFdivrB32).getWord 0 = 0x4000000040800000 ∧
    (sveFdivrZ 32 128 sveFpZeroPredAll sveFdivrA32 sveFdivrB32).getWord 1 = 0x3ECCCCCD3F400000 := by
  native_decide

def sveFdivrA64 : ZReg :=
  let z := ZReg.zero.setWord 0 0x4000000000000000
  let z := z.setWord 1 0x4008000000000000
  z

def sveFdivrB64 : ZReg :=
  let z := ZReg.zero.setWord 0 0x4020000000000000
  let z := z.setWord 1 0x4018000000000000
  z

theorem sve_fdivr_d_semantics :
    (sveFdivrZ 64 128 sveFpZeroPredAll sveFdivrA64 sveFdivrB64).getWord 0 = 0x4010000000000000 ∧
    (sveFdivrZ 64 128 sveFpZeroPredAll sveFdivrA64 sveFdivrB64).getWord 1 = 0x4000000000000000 := by
  native_decide

theorem sve_fdivr_s_partial_semantics :
    (sveFdivrZ 32 128 sveFpZeroPredFirst2S sveFdivrA32 sveFdivrB32).getWord 0 = 0x4000000040800000 ∧
    (sveFdivrZ 32 128 sveFpZeroPredFirst2S sveFdivrA32 sveFdivrB32).getWord 1 = 0x40A0000040800000 := by
  native_decide

def sveFdivrA32_256 : ZReg :=
  let z := ZReg.zero.setWord 0 0x4040000040000000
  let z := z.setWord 1 0x40A0000040800000
  let z := z.setWord 2 0xBF8000003F800000
  let z := z.setWord 3 0x3FC0000040C00000
  z

def sveFdivrB32_256 : ZReg :=
  let z := ZReg.zero.setWord 0 0x40C0000041000000
  let z := z.setWord 1 0x4000000040400000
  let z := z.setWord 2 0x3F8000003F800000
  let z := z.setWord 3 0xC020000000000000
  z

theorem sve_fdivr_s_vl256_semantics :
    (sveFdivrZ 32 256 sveFpZeroPredAll sveFdivrA32_256 sveFdivrB32_256).getWord 0 = 0x4000000040800000 ∧
    (sveFdivrZ 32 256 sveFpZeroPredAll sveFdivrA32_256 sveFdivrB32_256).getWord 1 = 0x3ECCCCCD3F400000 ∧
    (sveFdivrZ 32 256 sveFpZeroPredAll sveFdivrA32_256 sveFdivrB32_256).getWord 2 = 0xBF8000003F800000 ∧
    (sveFdivrZ 32 256 sveFpZeroPredAll sveFdivrA32_256 sveFdivrB32_256).getWord 3 = 0xBFD5555500000000 := by
  native_decide

/-! SVE mixed-width and sign-extending LD1R replicate loads. -/

theorem sve_ld1r_uext_8_16_encodes :
    encode (.vFp (.misc (.sveLoadReplicateExt false 8 16 (x 0) (x 1) 0 0))) =
      0x8440A020 := by
  decide +kernel

theorem sve_ld1r_uext_8_32_encodes :
    encode (.vFp (.misc (.sveLoadReplicateExt false 8 32 (x 0) (x 1) 0 0))) =
      0x8440C020 := by
  decide +kernel

theorem sve_ld1r_uext_8_64_encodes :
    encode (.vFp (.misc (.sveLoadReplicateExt false 8 64 (x 0) (x 1) 0 0))) =
      0x8440E020 := by
  decide +kernel

theorem sve_ld1r_uext_16_32_encodes :
    encode (.vFp (.misc (.sveLoadReplicateExt false 16 32 (x 0) (x 1) 0 0))) =
      0x84C0C020 := by
  decide +kernel

theorem sve_ld1r_uext_16_64_encodes :
    encode (.vFp (.misc (.sveLoadReplicateExt false 16 64 (x 0) (x 1) 0 0))) =
      0x84C0E020 := by
  decide +kernel

theorem sve_ld1r_uext_32_64_encodes :
    encode (.vFp (.misc (.sveLoadReplicateExt false 32 64 (x 0) (x 1) 0 0))) =
      0x8540E020 := by
  decide +kernel

theorem sve_ld1r_sext_8_16_encodes :
    encode (.vFp (.misc (.sveLoadReplicateExt true 8 16 (x 0) (x 1) 0 0))) =
      0x85C0C020 := by
  decide +kernel

theorem sve_ld1r_sext_8_32_encodes :
    encode (.vFp (.misc (.sveLoadReplicateExt true 8 32 (x 0) (x 1) 0 0))) =
      0x85C0A020 := by
  decide +kernel

theorem sve_ld1r_sext_8_64_encodes :
    encode (.vFp (.misc (.sveLoadReplicateExt true 8 64 (x 0) (x 1) 0 0))) =
      0x85C08020 := by
  decide +kernel

theorem sve_ld1r_sext_16_32_encodes :
    encode (.vFp (.misc (.sveLoadReplicateExt true 16 32 (x 0) (x 1) 0 0))) =
      0x8540A020 := by
  decide +kernel

theorem sve_ld1r_sext_16_64_encodes :
    encode (.vFp (.misc (.sveLoadReplicateExt true 16 64 (x 0) (x 1) 0 0))) =
      0x85408020 := by
  decide +kernel

theorem sve_ld1r_sext_32_64_encodes :
    encode (.vFp (.misc (.sveLoadReplicateExt true 32 64 (x 0) (x 1) 0 0))) =
      0x84C08020 := by
  decide +kernel

theorem sve_ld1rsb_8_32_boundary_encodes :
    encode (.vFp (.misc (.sveLoadReplicateExt true 8 32 (x 5) (x 10) 2 2))) =
      0x85C2A945 := by
  decide +kernel

theorem sve_ld1r_uext_8_16_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadReplicateExt false 8 16 (x 5) (x 10) 2 3)))) =
      some (.vFp (.misc (.sveLoadReplicateExt false 8 16 (x 5) (x 10) 2 3))) := by
  decide +kernel

theorem sve_ld1r_uext_8_32_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadReplicateExt false 8 32 (x 5) (x 10) 2 3)))) =
      some (.vFp (.misc (.sveLoadReplicateExt false 8 32 (x 5) (x 10) 2 3))) := by
  decide +kernel

theorem sve_ld1r_uext_8_64_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadReplicateExt false 8 64 (x 5) (x 10) 2 3)))) =
      some (.vFp (.misc (.sveLoadReplicateExt false 8 64 (x 5) (x 10) 2 3))) := by
  decide +kernel

theorem sve_ld1r_uext_16_32_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadReplicateExt false 16 32 (x 5) (x 10) 2 3)))) =
      some (.vFp (.misc (.sveLoadReplicateExt false 16 32 (x 5) (x 10) 2 3))) := by
  decide +kernel

theorem sve_ld1r_uext_16_64_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadReplicateExt false 16 64 (x 5) (x 10) 2 3)))) =
      some (.vFp (.misc (.sveLoadReplicateExt false 16 64 (x 5) (x 10) 2 3))) := by
  decide +kernel

theorem sve_ld1r_uext_32_64_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadReplicateExt false 32 64 (x 5) (x 10) 2 3)))) =
      some (.vFp (.misc (.sveLoadReplicateExt false 32 64 (x 5) (x 10) 2 3))) := by
  decide +kernel

theorem sve_ld1r_sext_8_16_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadReplicateExt true 8 16 (x 5) (x 10) 2 3)))) =
      some (.vFp (.misc (.sveLoadReplicateExt true 8 16 (x 5) (x 10) 2 3))) := by
  decide +kernel

theorem sve_ld1r_sext_8_32_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadReplicateExt true 8 32 (x 5) (x 10) 2 3)))) =
      some (.vFp (.misc (.sveLoadReplicateExt true 8 32 (x 5) (x 10) 2 3))) := by
  decide +kernel

theorem sve_ld1r_sext_8_64_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadReplicateExt true 8 64 (x 5) (x 10) 2 3)))) =
      some (.vFp (.misc (.sveLoadReplicateExt true 8 64 (x 5) (x 10) 2 3))) := by
  decide +kernel

theorem sve_ld1r_sext_16_32_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadReplicateExt true 16 32 (x 5) (x 10) 2 3)))) =
      some (.vFp (.misc (.sveLoadReplicateExt true 16 32 (x 5) (x 10) 2 3))) := by
  decide +kernel

theorem sve_ld1r_sext_16_64_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadReplicateExt true 16 64 (x 5) (x 10) 2 3)))) =
      some (.vFp (.misc (.sveLoadReplicateExt true 16 64 (x 5) (x 10) 2 3))) := by
  decide +kernel

theorem sve_ld1r_sext_32_64_roundtrip :
    decode? (encode (.vFp (.misc (.sveLoadReplicateExt true 32 64 (x 5) (x 10) 2 3)))) =
      some (.vFp (.misc (.sveLoadReplicateExt true 32 64 (x 5) (x 10) 2 3))) := by
  decide +kernel

def sveLdReplMem : Memory :=
  let m := Memory.zero.write64 0x1000 0xCD
  let m := m.write64 0x1008 0xABCD
  let m := m.write64 0x1010 0x89ABCDEF
  m.write64 0x1018 0xFEDCBA9876543210

def sveLdReplPredAll : PReg := PReg.zero.setWord 0 0xFFFFFFFF
def sveLdReplPredFirst2S : PReg := PReg.zero.setWord 0 0x11

theorem sve_ld1r_uext_8_16_semantics :
    (sveLoadReplicateExtZ sveLdReplMem 0x1000 sveLdReplPredAll 8 16 128 false).getWord 0 = 0x00CD00CD00CD00CD ∧
    (sveLoadReplicateExtZ sveLdReplMem 0x1000 sveLdReplPredAll 8 16 128 false).getWord 1 = 0x00CD00CD00CD00CD := by
  native_decide

theorem sve_ld1r_uext_8_32_semantics :
    (sveLoadReplicateExtZ sveLdReplMem 0x1000 sveLdReplPredAll 8 32 128 false).getWord 0 = 0x000000CD000000CD ∧
    (sveLoadReplicateExtZ sveLdReplMem 0x1000 sveLdReplPredAll 8 32 128 false).getWord 1 = 0x000000CD000000CD := by
  native_decide

theorem sve_ld1r_uext_8_64_semantics :
    (sveLoadReplicateExtZ sveLdReplMem 0x1000 sveLdReplPredAll 8 64 128 false).getWord 0 = 0x00000000000000CD ∧
    (sveLoadReplicateExtZ sveLdReplMem 0x1000 sveLdReplPredAll 8 64 128 false).getWord 1 = 0x00000000000000CD := by
  native_decide

theorem sve_ld1r_uext_16_32_semantics :
    (sveLoadReplicateExtZ sveLdReplMem 0x1008 sveLdReplPredAll 16 32 128 false).getWord 0 = 0x0000ABCD0000ABCD ∧
    (sveLoadReplicateExtZ sveLdReplMem 0x1008 sveLdReplPredAll 16 32 128 false).getWord 1 = 0x0000ABCD0000ABCD := by
  native_decide

theorem sve_ld1r_uext_16_64_semantics :
    (sveLoadReplicateExtZ sveLdReplMem 0x1008 sveLdReplPredAll 16 64 128 false).getWord 0 = 0x000000000000ABCD ∧
    (sveLoadReplicateExtZ sveLdReplMem 0x1008 sveLdReplPredAll 16 64 128 false).getWord 1 = 0x000000000000ABCD := by
  native_decide

theorem sve_ld1r_uext_32_64_semantics :
    (sveLoadReplicateExtZ sveLdReplMem 0x1010 sveLdReplPredAll 32 64 128 false).getWord 0 = 0x0000000089ABCDEF ∧
    (sveLoadReplicateExtZ sveLdReplMem 0x1010 sveLdReplPredAll 32 64 128 false).getWord 1 = 0x0000000089ABCDEF := by
  native_decide

theorem sve_ld1r_sext_8_16_semantics :
    (sveLoadReplicateExtZ sveLdReplMem 0x1000 sveLdReplPredAll 8 16 128 true).getWord 0 = 0xFFCDFFCDFFCDFFCD ∧
    (sveLoadReplicateExtZ sveLdReplMem 0x1000 sveLdReplPredAll 8 16 128 true).getWord 1 = 0xFFCDFFCDFFCDFFCD := by
  native_decide

theorem sve_ld1r_sext_8_32_semantics :
    (sveLoadReplicateExtZ sveLdReplMem 0x1000 sveLdReplPredAll 8 32 128 true).getWord 0 = 0xFFFFFFCDFFFFFFCD ∧
    (sveLoadReplicateExtZ sveLdReplMem 0x1000 sveLdReplPredAll 8 32 128 true).getWord 1 = 0xFFFFFFCDFFFFFFCD := by
  native_decide

theorem sve_ld1r_sext_8_64_semantics :
    (sveLoadReplicateExtZ sveLdReplMem 0x1000 sveLdReplPredAll 8 64 128 true).getWord 0 = 0xFFFFFFFFFFFFFFCD ∧
    (sveLoadReplicateExtZ sveLdReplMem 0x1000 sveLdReplPredAll 8 64 128 true).getWord 1 = 0xFFFFFFFFFFFFFFCD := by
  native_decide

theorem sve_ld1r_sext_16_32_semantics :
    (sveLoadReplicateExtZ sveLdReplMem 0x1008 sveLdReplPredAll 16 32 128 true).getWord 0 = 0xFFFFABCDFFFFABCD ∧
    (sveLoadReplicateExtZ sveLdReplMem 0x1008 sveLdReplPredAll 16 32 128 true).getWord 1 = 0xFFFFABCDFFFFABCD := by
  native_decide

theorem sve_ld1r_sext_16_64_semantics :
    (sveLoadReplicateExtZ sveLdReplMem 0x1008 sveLdReplPredAll 16 64 128 true).getWord 0 = 0xFFFFFFFFFFFFABCD ∧
    (sveLoadReplicateExtZ sveLdReplMem 0x1008 sveLdReplPredAll 16 64 128 true).getWord 1 = 0xFFFFFFFFFFFFABCD := by
  native_decide

theorem sve_ld1r_sext_32_64_semantics :
    (sveLoadReplicateExtZ sveLdReplMem 0x1010 sveLdReplPredAll 32 64 128 true).getWord 0 = 0xFFFFFFFF89ABCDEF ∧
    (sveLoadReplicateExtZ sveLdReplMem 0x1010 sveLdReplPredAll 32 64 128 true).getWord 1 = 0xFFFFFFFF89ABCDEF := by
  native_decide

theorem sve_ld1r_sext_8_32_partial_semantics :
    (sveLoadReplicateExtZ sveLdReplMem 0x1000 sveLdReplPredFirst2S 8 32 128 true).getWord 0 = 0xFFFFFFCDFFFFFFCD ∧
    (sveLoadReplicateExtZ sveLdReplMem 0x1000 sveLdReplPredFirst2S 8 32 128 true).getWord 1 = 0x0000000000000000 := by
  native_decide

theorem sve_ld1r_uext_8_16_vl256_semantics :
    (sveLoadReplicateExtZ sveLdReplMem 0x1000 sveLdReplPredAll 8 16 256 false).getWord 0 = 0x00CD00CD00CD00CD ∧
    (sveLoadReplicateExtZ sveLdReplMem 0x1000 sveLdReplPredAll 8 16 256 false).getWord 1 = 0x00CD00CD00CD00CD ∧
    (sveLoadReplicateExtZ sveLdReplMem 0x1000 sveLdReplPredAll 8 16 256 false).getWord 2 = 0x00CD00CD00CD00CD ∧
    (sveLoadReplicateExtZ sveLdReplMem 0x1000 sveLdReplPredAll 8 16 256 false).getWord 3 = 0x00CD00CD00CD00CD := by
  native_decide

/-! SVE FP16 predicated floating-point unary FABS/FNEG/FSQRT. -/

theorem sve_fabs_h_encodes :
    encode (.vFp (.misc (.sveFpUnary .fabs .h8 0 (x 0) (x 1)))) = 0x045CA020 := by
  decide +kernel

theorem sve_fneg_h_encodes :
    encode (.vFp (.misc (.sveFpUnary .fneg .h8 0 (x 0) (x 1)))) = 0x045DA020 := by
  decide +kernel

theorem sve_fsqrt_h_encodes :
    encode (.vFp (.misc (.sveFpUnary .fsqrt .h8 0 (x 0) (x 1)))) = 0x654DA020 := by
  decide +kernel

theorem sve_fabs_h_partial_encodes :
    encode (.vFp (.misc (.sveFpUnary .fabs .h8 3 (x 5) (x 10)))) = 0x045CAD45 := by
  decide +kernel

theorem sve_fsqrt_h_partial_encodes :
    encode (.vFp (.misc (.sveFpUnary .fsqrt .h8 3 (x 5) (x 10)))) = 0x654DAD45 := by
  decide +kernel

theorem sve_fneg_h_z31_encodes :
    encode (.vFp (.misc (.sveFpUnary .fneg .h8 7 (x 31) (x 31)))) = 0x045DBFFF := by
  decide +kernel

theorem sve_fabs_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpUnary .fabs .h8 2 (x 4) (x 9))))) =
      some (.vFp (.misc (.sveFpUnary .fabs .h8 2 (x 4) (x 9)))) := by
  decide +kernel

theorem sve_fneg_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpUnary .fneg .h8 5 (x 7) (x 9))))) =
      some (.vFp (.misc (.sveFpUnary .fneg .h8 5 (x 7) (x 9)))) := by
  decide +kernel

theorem sve_fsqrt_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpUnary .fsqrt .h8 3 (x 2) (x 11))))) =
      some (.vFp (.misc (.sveFpUnary .fsqrt .h8 3 (x 2) (x 11)))) := by
  decide +kernel

theorem sve_fp_unary_h_semantics :
    let src := (((((((ZReg.zero.setLane 16 0 0xBC00).setLane 16 1 0x3C00)
      |>.setLane 16 2 0x8000).setLane 16 3 0x0000)
      |>.setLane 16 4 0x4400).setLane 16 5 0x4C00)
      |>.setLane 16 6 0x4880).setLane 16 7 0x7C00
    let sq := (((((((ZReg.zero.setLane 16 0 0x0000).setLane 16 1 0x3400)
      |>.setLane 16 2 0x3C00).setLane 16 3 0x4400)
      |>.setLane 16 4 0x4C00).setLane 16 5 0x4880)
      |>.setLane 16 6 0x4000).setLane 16 7 0x5000
    let pred := svePtrueMask 31 16 128
    let a := sveFpUnaryZ 16 128 .fabs pred ZReg.zero src
    let n := sveFpUnaryZ 16 128 .fneg pred ZReg.zero src
    let s := sveFpUnaryZ 16 128 .fsqrt pred ZReg.zero sq
    a.getLane 16 0 = 0x3C00 ∧ a.getLane 16 2 = 0x0000 ∧
    a.getLane 16 5 = 0x4C00 ∧ a.getLane 16 7 = 0x7C00 ∧
    n.getLane 16 0 = 0x3C00 ∧ n.getLane 16 1 = 0xBC00 ∧
    n.getLane 16 2 = 0x0000 ∧ n.getLane 16 3 = 0x8000 ∧
    n.getLane 16 5 = 0xCC00 ∧ n.getLane 16 7 = 0xFC00 ∧
    s.getLane 16 0 = 0x0000 ∧ s.getLane 16 1 = 0x3800 ∧
    s.getLane 16 2 = 0x3C00 ∧ s.getLane 16 3 = 0x4000 ∧
    s.getLane 16 4 = 0x4400 ∧ s.getLane 16 5 = 0x4200 ∧
    s.getLane 16 6 = 0x3DA8 ∧ s.getLane 16 7 = 0x45A8 := by
  decide +kernel

theorem sve_fp_unary_h_partial_semantics :
    let src := (((((((ZReg.zero.setLane 16 0 0x4400).setLane 16 1 0x4C00)
      |>.setLane 16 2 0x4880).setLane 16 3 0x5000)
      |>.setLane 16 4 0x6400).setLane 16 5 0x3C00)
      |>.setLane 16 6 0x3400).setLane 16 7 0x0000
    let dst := (((((((ZReg.zero.setLane 16 0 0x1111).setLane 16 1 0x2222)
      |>.setLane 16 2 0x3333).setLane 16 3 0x4444)
      |>.setLane 16 4 0x5555).setLane 16 5 0x6666)
      |>.setLane 16 6 0x7777).setLane 16 7 0x8888
    let pred := svePtrueMask 3 16 128
    let s := sveFpUnaryZ 16 128 .fsqrt pred dst src
    let a := sveFpUnaryZ 16 128 .fabs pred dst src
    let n := sveFpUnaryZ 16 128 .fneg pred dst src
    s.getLane 16 0 = 0x4000 ∧ s.getLane 16 1 = 0x4400 ∧
    s.getLane 16 2 = 0x4200 ∧ s.getLane 16 3 = 0x4444 ∧
    s.getLane 16 7 = 0x8888 ∧
    a.getLane 16 0 = 0x4400 ∧ a.getLane 16 1 = 0x4C00 ∧
    a.getLane 16 2 = 0x4880 ∧ a.getLane 16 3 = 0x4444 ∧
    a.getLane 16 4 = 0x5555 ∧ a.getLane 16 7 = 0x8888 ∧
    n.getLane 16 0 = 0xC400 ∧ n.getLane 16 1 = 0xCC00 ∧
    n.getLane 16 2 = 0xC880 ∧ n.getLane 16 3 = 0x4444 ∧
    n.getLane 16 7 = 0x8888 := by
  decide +kernel

theorem sve_fp_unary_h_vl256_semantics :
    let src := (((ZReg.zero.setLane 16 8 0x4400).setLane 16 9 0x4880)
      |>.setLane 16 10 0x4C00).setLane 16 15 0x3400
    let pred := svePtrueMask 31 16 256
    let s := sveFpUnaryZ 16 256 .fsqrt pred ZReg.zero src
    let a := sveFpUnaryZ 16 256 .fabs pred ZReg.zero
      ((ZReg.zero.setLane 16 8 0xBC00).setLane 16 9 0xFC00)
    s.getLane 16 8 = 0x4000 ∧ s.getLane 16 9 = 0x4200 ∧
    s.getLane 16 10 = 0x4400 ∧ s.getLane 16 15 = 0x3800 ∧
    a.getLane 16 8 = 0x3C00 ∧ a.getLane 16 9 = 0x7C00 ∧
    a.getLane 16 0 = 0x0000 ∧ a.getLane 16 15 = 0x0000 := by
  decide +kernel

/-! SVE FP16 predicated floating-point rounding FRINTN/P/M/Z/A/X/I. -/

theorem sve_frintn_h_encodes :
    encode (.vFp (.misc (.sveFpRint .n .h8 0 (x 0) (x 1)))) = 0x6540A020 := by
  decide +kernel

theorem sve_frintp_h_encodes :
    encode (.vFp (.misc (.sveFpRint .p .h8 0 (x 0) (x 1)))) = 0x6541A020 := by
  decide +kernel

theorem sve_frintm_h_encodes :
    encode (.vFp (.misc (.sveFpRint .m .h8 0 (x 0) (x 1)))) = 0x6542A020 := by
  decide +kernel

theorem sve_frintz_h_encodes :
    encode (.vFp (.misc (.sveFpRint .z .h8 0 (x 0) (x 1)))) = 0x6543A020 := by
  decide +kernel

theorem sve_frinta_h_encodes :
    encode (.vFp (.misc (.sveFpRint .a .h8 0 (x 0) (x 1)))) = 0x6544A020 := by
  decide +kernel

theorem sve_frintx_h_encodes :
    encode (.vFp (.misc (.sveFpRint .x .h8 0 (x 0) (x 1)))) = 0x6546A020 := by
  decide +kernel

theorem sve_frinti_h_encodes :
    encode (.vFp (.misc (.sveFpRint .i .h8 0 (x 0) (x 1)))) = 0x6547A020 := by
  decide +kernel

theorem sve_frintn_h_partial_encodes :
    encode (.vFp (.misc (.sveFpRint .n .h8 3 (x 5) (x 10)))) = 0x6540AD45 := by
  decide +kernel

theorem sve_frintm_h_z31_encodes :
    encode (.vFp (.misc (.sveFpRint .m .h8 7 (x 31) (x 31)))) = 0x6542BFFF := by
  decide +kernel

theorem sve_frintn_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpRint .n .h8 2 (x 4) (x 9))))) =
      some (.vFp (.misc (.sveFpRint .n .h8 2 (x 4) (x 9)))) := by
  decide +kernel

theorem sve_frintp_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpRint .p .h8 5 (x 7) (x 9))))) =
      some (.vFp (.misc (.sveFpRint .p .h8 5 (x 7) (x 9)))) := by
  decide +kernel

theorem sve_frintm_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpRint .m .h8 2 (x 4) (x 9))))) =
      some (.vFp (.misc (.sveFpRint .m .h8 2 (x 4) (x 9)))) := by
  decide +kernel

theorem sve_frintz_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpRint .z .h8 3 (x 2) (x 11))))) =
      some (.vFp (.misc (.sveFpRint .z .h8 3 (x 2) (x 11)))) := by
  decide +kernel

theorem sve_frinta_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpRint .a .h8 4 (x 6) (x 12))))) =
      some (.vFp (.misc (.sveFpRint .a .h8 4 (x 6) (x 12)))) := by
  decide +kernel

theorem sve_frintx_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpRint .x .h8 6 (x 8) (x 10))))) =
      some (.vFp (.misc (.sveFpRint .x .h8 6 (x 8) (x 10)))) := by
  decide +kernel

theorem sve_frinti_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpRint .i .h8 7 (x 31) (x 31))))) =
      some (.vFp (.misc (.sveFpRint .i .h8 7 (x 31) (x 31)))) := by
  decide +kernel

theorem sve_fp_rint_h_semantics :
    let full := svePtrueMask 31 16 128
    let src := (((((((ZReg.zero.setLane 16 0 0x3E00).setLane 16 1 0xBE00)
      |>.setLane 16 2 0x3800).setLane 16 3 0xB800)
      |>.setLane 16 4 0x4100).setLane 16 5 0xC100)
      |>.setLane 16 6 0x4080).setLane 16 7 0xC180
    let n := sveFpRintZ 16 128 .n full ZReg.zero src
    let p := sveFpRintZ 16 128 .p full ZReg.zero src
    let m := sveFpRintZ 16 128 .m full ZReg.zero src
    let z := sveFpRintZ 16 128 .z full ZReg.zero src
    let a := sveFpRintZ 16 128 .a full ZReg.zero src
    let x := sveFpRintZ 16 128 .x full ZReg.zero src
    let i := sveFpRintZ 16 128 .i full ZReg.zero src
    n.getLane 16 0 = 0x4000 ∧ n.getLane 16 1 = 0xC000 ∧
    n.getLane 16 2 = 0x0000 ∧ n.getLane 16 3 = 0x8000 ∧
    n.getLane 16 4 = 0x4000 ∧ n.getLane 16 5 = 0xC000 ∧
    n.getLane 16 6 = 0x4000 ∧ n.getLane 16 7 = 0xC200 ∧
    p.getLane 16 0 = 0x4000 ∧ p.getLane 16 1 = 0xBC00 ∧
    p.getLane 16 2 = 0x3C00 ∧ p.getLane 16 3 = 0x8000 ∧
    p.getLane 16 4 = 0x4200 ∧ p.getLane 16 5 = 0xC000 ∧
    p.getLane 16 6 = 0x4200 ∧ p.getLane 16 7 = 0xC000 ∧
    m.getLane 16 0 = 0x3C00 ∧ m.getLane 16 1 = 0xC000 ∧
    m.getLane 16 2 = 0x0000 ∧ m.getLane 16 3 = 0xBC00 ∧
    m.getLane 16 4 = 0x4000 ∧ m.getLane 16 5 = 0xC200 ∧
    m.getLane 16 6 = 0x4000 ∧ m.getLane 16 7 = 0xC200 ∧
    z.getLane 16 0 = 0x3C00 ∧ z.getLane 16 1 = 0xBC00 ∧
    z.getLane 16 2 = 0x0000 ∧ z.getLane 16 3 = 0x8000 ∧
    z.getLane 16 4 = 0x4000 ∧ z.getLane 16 5 = 0xC000 ∧
    z.getLane 16 6 = 0x4000 ∧ z.getLane 16 7 = 0xC000 ∧
    a.getLane 16 0 = 0x4000 ∧ a.getLane 16 1 = 0xC000 ∧
    a.getLane 16 2 = 0x3C00 ∧ a.getLane 16 3 = 0xBC00 ∧
    a.getLane 16 4 = 0x4200 ∧ a.getLane 16 5 = 0xC200 ∧
    a.getLane 16 6 = 0x4000 ∧ a.getLane 16 7 = 0xC200 ∧
    x.getLane 16 0 = 0x4000 ∧ x.getLane 16 1 = 0xC000 ∧
    x.getLane 16 2 = 0x0000 ∧ x.getLane 16 3 = 0x8000 ∧
    x.getLane 16 4 = 0x4000 ∧ x.getLane 16 5 = 0xC000 ∧
    x.getLane 16 6 = 0x4000 ∧ x.getLane 16 7 = 0xC200 ∧
    i.getLane 16 0 = 0x4000 ∧ i.getLane 16 1 = 0xC000 ∧
    i.getLane 16 2 = 0x0000 ∧ i.getLane 16 3 = 0x8000 ∧
    i.getLane 16 4 = 0x4000 ∧ i.getLane 16 5 = 0xC000 ∧
    i.getLane 16 6 = 0x4000 ∧ i.getLane 16 7 = 0xC200 := by
  native_decide

theorem sve_fp_rint_h_partial_semantics :
    let part := svePtrueMask 3 16 128
    let src := (((((((ZReg.zero.setLane 16 0 0x3E00).setLane 16 1 0xBE00)
      |>.setLane 16 2 0x3800).setLane 16 3 0xB800)
      |>.setLane 16 4 0x4000).setLane 16 5 0xBC00)
      |>.setLane 16 6 0x3C00).setLane 16 7 0x0000
    let dst := (((((((ZReg.zero.setLane 16 0 0x1111).setLane 16 1 0x2222)
      |>.setLane 16 2 0x3333).setLane 16 3 0x4444)
      |>.setLane 16 4 0x5555).setLane 16 5 0x6666)
      |>.setLane 16 6 0x7777).setLane 16 7 0x8888
    let n := sveFpRintZ 16 128 .n part dst src
    let z := sveFpRintZ 16 128 .z part dst src
    let a := sveFpRintZ 16 128 .a part dst src
    n.getLane 16 0 = 0x4000 ∧ n.getLane 16 1 = 0xC000 ∧
    n.getLane 16 2 = 0x0000 ∧ n.getLane 16 3 = 0x4444 ∧
    n.getLane 16 7 = 0x8888 ∧
    z.getLane 16 0 = 0x3C00 ∧ z.getLane 16 1 = 0xBC00 ∧
    z.getLane 16 2 = 0x0000 ∧ z.getLane 16 3 = 0x4444 ∧
    z.getLane 16 4 = 0x5555 ∧ z.getLane 16 7 = 0x8888 ∧
    a.getLane 16 0 = 0x4000 ∧ a.getLane 16 1 = 0xC000 ∧
    a.getLane 16 2 = 0x3C00 ∧ a.getLane 16 3 = 0x4444 ∧
    a.getLane 16 6 = 0x7777 ∧ a.getLane 16 7 = 0x8888 := by
  native_decide

theorem sve_fp_rint_h_vl256_semantics :
    let full := svePtrueMask 31 16 256
    let src := (((ZReg.zero.setLane 16 8 0x3E00).setLane 16 9 0xBE00)
      |>.setLane 16 10 0x3E80).setLane 16 15 0xBE80
    let n := sveFpRintZ 16 256 .n full ZReg.zero src
    let a := sveFpRintZ 16 256 .a full ZReg.zero
      ((ZReg.zero.setLane 16 8 0x3800).setLane 16 15 0xB800)
    n.getLane 16 8 = 0x4000 ∧ n.getLane 16 9 = 0xC000 ∧
    n.getLane 16 10 = 0x4000 ∧ n.getLane 16 15 = 0xC000 ∧
    a.getLane 16 8 = 0x3C00 ∧ a.getLane 16 15 = 0xBC00 ∧
    a.getLane 16 0 = 0x0000 := by
  native_decide

/-! SVE FP16 predicated integer<->FP conversions SCVTF/UCVTF/FCVTZS/FCVTZU. -/

theorem sve_scvtf_h_encodes :
    encode (.vFp (.misc (.sveFpCvt .scvtf .h8 0 (x 0) (x 1)))) = 0x6552A020 := by
  decide +kernel

theorem sve_ucvtf_h_encodes :
    encode (.vFp (.misc (.sveFpCvt .ucvtf .h8 0 (x 0) (x 1)))) = 0x6553A020 := by
  decide +kernel

theorem sve_fcvtzs_h_encodes :
    encode (.vFp (.misc (.sveFpCvt .fcvtzs .h8 0 (x 0) (x 1)))) = 0x655AA020 := by
  decide +kernel

theorem sve_fcvtzu_h_encodes :
    encode (.vFp (.misc (.sveFpCvt .fcvtzu .h8 0 (x 0) (x 1)))) = 0x655BA020 := by
  decide +kernel

theorem sve_scvtf_h_partial_encodes :
    encode (.vFp (.misc (.sveFpCvt .scvtf .h8 3 (x 5) (x 10)))) = 0x6552AD45 := by
  decide +kernel

theorem sve_ucvtf_h_partial_encodes :
    encode (.vFp (.misc (.sveFpCvt .ucvtf .h8 3 (x 5) (x 10)))) = 0x6553AD45 := by
  decide +kernel

theorem sve_fcvtzs_h_partial_encodes :
    encode (.vFp (.misc (.sveFpCvt .fcvtzs .h8 3 (x 5) (x 10)))) = 0x655AAD45 := by
  decide +kernel

theorem sve_fcvtzu_h_partial_encodes :
    encode (.vFp (.misc (.sveFpCvt .fcvtzu .h8 3 (x 5) (x 10)))) = 0x655BAD45 := by
  decide +kernel

theorem sve_fcvtzu_h_z31_encodes :
    encode (.vFp (.misc (.sveFpCvt .fcvtzu .h8 7 (x 31) (x 31)))) = 0x655BBFFF := by
  decide +kernel

theorem sve_scvtf_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpCvt .scvtf .h8 2 (x 4) (x 9))))) =
      some (.vFp (.misc (.sveFpCvt .scvtf .h8 2 (x 4) (x 9)))) := by
  decide +kernel

theorem sve_ucvtf_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpCvt .ucvtf .h8 5 (x 7) (x 9))))) =
      some (.vFp (.misc (.sveFpCvt .ucvtf .h8 5 (x 7) (x 9)))) := by
  decide +kernel

theorem sve_fcvtzs_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpCvt .fcvtzs .h8 3 (x 2) (x 11))))) =
      some (.vFp (.misc (.sveFpCvt .fcvtzs .h8 3 (x 2) (x 11)))) := by
  decide +kernel

theorem sve_fcvtzu_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpCvt .fcvtzu .h8 6 (x 8) (x 10))))) =
      some (.vFp (.misc (.sveFpCvt .fcvtzu .h8 6 (x 8) (x 10)))) := by
  decide +kernel

theorem sve_fp_cvt_h_int_semantics :
    let full := svePtrueMask 31 16 128
    let ints := (((((((ZReg.zero.setLane 16 0 0x0000).setLane 16 1 0x0001)
      |>.setLane 16 2 0xFFFF).setLane 16 3 0x7FFF)
      |>.setLane 16 4 0x8000).setLane 16 5 0x0801)
      |>.setLane 16 6 0x7BFF).setLane 16 7 0x8001
    let sc := sveFpCvtZ 16 128 .scvtf full ZReg.zero ints
    let uc := sveFpCvtZ 16 128 .ucvtf full ZReg.zero ints
    sc.getLane 16 0 = 0x0000 ∧ sc.getLane 16 1 = 0x3C00 ∧
    sc.getLane 16 2 = 0xBC00 ∧ sc.getLane 16 3 = 0x7800 ∧
    sc.getLane 16 4 = 0xF800 ∧ sc.getLane 16 5 = 0x6800 ∧
    sc.getLane 16 6 = 0x77C0 ∧ sc.getLane 16 7 = 0xF800 ∧
    uc.getLane 16 0 = 0x0000 ∧ uc.getLane 16 1 = 0x3C00 ∧
    uc.getLane 16 2 = 0x7C00 ∧ uc.getLane 16 3 = 0x7800 ∧
    uc.getLane 16 4 = 0x7800 ∧ uc.getLane 16 5 = 0x6800 ∧
    uc.getLane 16 6 = 0x77C0 ∧ uc.getLane 16 7 = 0x7800 := by
  native_decide

theorem sve_fp_cvt_h_float_semantics :
    let full := svePtrueMask 31 16 128
    let floats := (((((((ZReg.zero.setLane 16 0 0x3E00).setLane 16 1 0xBE00)
      |>.setLane 16 2 0x3C00).setLane 16 3 0x7BFF)
      |>.setLane 16 4 0xFBFF).setLane 16 5 0x7C00)
      |>.setLane 16 6 0xFC00).setLane 16 7 0x7E00
    let sz := sveFpCvtZ 16 128 .fcvtzs full ZReg.zero floats
    let uz := sveFpCvtZ 16 128 .fcvtzu full ZReg.zero floats
    sz.getLane 16 0 = 0x0001 ∧ sz.getLane 16 1 = 0xFFFF ∧
    sz.getLane 16 2 = 0x0001 ∧ sz.getLane 16 3 = 0x7FFF ∧
    sz.getLane 16 4 = 0x8000 ∧ sz.getLane 16 5 = 0x7FFF ∧
    sz.getLane 16 6 = 0x8000 ∧ sz.getLane 16 7 = 0x0000 ∧
    uz.getLane 16 0 = 0x0001 ∧ uz.getLane 16 1 = 0x0000 ∧
    uz.getLane 16 2 = 0x0001 ∧ uz.getLane 16 3 = 0xFFE0 ∧
    uz.getLane 16 4 = 0x0000 ∧ uz.getLane 16 5 = 0xFFFF ∧
    uz.getLane 16 6 = 0x0000 ∧ uz.getLane 16 7 = 0x0000 := by
  native_decide

theorem sve_fp_cvt_h_partial_semantics :
    let part := svePtrueMask 3 16 128
    let ints := (((((((ZReg.zero.setLane 16 0 0x0001).setLane 16 1 0xFFFF)
      |>.setLane 16 2 0x7FFF).setLane 16 3 0x8000)
      |>.setLane 16 4 0x0000).setLane 16 5 0x0801)
      |>.setLane 16 6 0x7BFF).setLane 16 7 0x8001
    let floats := (((((((ZReg.zero.setLane 16 0 0x3E00).setLane 16 1 0xBE00)
      |>.setLane 16 2 0x3C00).setLane 16 3 0x7BFF)
      |>.setLane 16 4 0xFBFF).setLane 16 5 0x7C00)
      |>.setLane 16 6 0xFC00).setLane 16 7 0x7E00
    let dst := (((((((ZReg.zero.setLane 16 0 0x1111).setLane 16 1 0x2222)
      |>.setLane 16 2 0x3333).setLane 16 3 0x4444)
      |>.setLane 16 4 0x5555).setLane 16 5 0x6666)
      |>.setLane 16 6 0x7777).setLane 16 7 0x8888
    let sc := sveFpCvtZ 16 128 .scvtf part dst ints
    let uc := sveFpCvtZ 16 128 .ucvtf part dst ints
    let sz := sveFpCvtZ 16 128 .fcvtzs part dst floats
    let uz := sveFpCvtZ 16 128 .fcvtzu part dst floats
    sc.getLane 16 0 = 0x3C00 ∧ sc.getLane 16 1 = 0xBC00 ∧
    sc.getLane 16 2 = 0x7800 ∧ sc.getLane 16 3 = 0x4444 ∧
    sc.getLane 16 7 = 0x8888 ∧
    uc.getLane 16 0 = 0x3C00 ∧ uc.getLane 16 1 = 0x7C00 ∧
    uc.getLane 16 2 = 0x7800 ∧ uc.getLane 16 3 = 0x4444 ∧
    uc.getLane 16 4 = 0x5555 ∧ uc.getLane 16 7 = 0x8888 ∧
    sz.getLane 16 0 = 0x0001 ∧ sz.getLane 16 1 = 0xFFFF ∧
    sz.getLane 16 2 = 0x0001 ∧ sz.getLane 16 3 = 0x4444 ∧
    sz.getLane 16 7 = 0x8888 ∧
    uz.getLane 16 0 = 0x0001 ∧ uz.getLane 16 1 = 0x0000 ∧
    uz.getLane 16 2 = 0x0001 ∧ uz.getLane 16 3 = 0x4444 ∧
    uz.getLane 16 6 = 0x7777 ∧ uz.getLane 16 7 = 0x8888 := by
  native_decide

theorem sve_fp_cvt_h_vl256_semantics :
    let full := svePtrueMask 31 16 256
    let floats := (((ZReg.zero.setLane 16 8 0x7800).setLane 16 9 0xF800)
      |>.setLane 16 10 0xC000).setLane 16 15 0x8000
    let ints := (((ZReg.zero.setLane 16 8 0xFFFF).setLane 16 9 0x8000)
      |>.setLane 16 10 0x7FFF).setLane 16 15 0xFE00
    let sz := sveFpCvtZ 16 256 .fcvtzs full ZReg.zero floats
    let uz := sveFpCvtZ 16 256 .fcvtzu full ZReg.zero floats
    let sc := sveFpCvtZ 16 256 .scvtf full ZReg.zero ints
    let uc := sveFpCvtZ 16 256 .ucvtf full ZReg.zero ints
    sz.getLane 16 8 = 0x7FFF ∧ sz.getLane 16 9 = 0x8000 ∧
    sz.getLane 16 10 = 0xFFFE ∧ sz.getLane 16 15 = 0x0000 ∧
    uz.getLane 16 8 = 0x8000 ∧ uz.getLane 16 9 = 0x0000 ∧
    uz.getLane 16 10 = 0x0000 ∧ uz.getLane 16 15 = 0x0000 ∧
    sc.getLane 16 8 = 0xBC00 ∧ sc.getLane 16 9 = 0xF800 ∧
    sc.getLane 16 10 = 0x7800 ∧ sc.getLane 16 15 = 0xE000 ∧
    uc.getLane 16 8 = 0x7C00 ∧ uc.getLane 16 9 = 0x7800 ∧
    uc.getLane 16 15 = 0x7BF0 ∧ sc.getLane 16 0 = 0x0000 := by
  native_decide

/-! SVE FP16 binary FADD/FSUB/FMUL/FDIV/FMAX/FMIN/FMAXNM/FMINNM. -/

theorem sve_fadd_h_unpred_encodes :
    encode (.vFp (.misc (.sveFpBin .h8 .fadd (x 0) (x 1) (x 2)))) = 0x65420020 := by
  decide +kernel

theorem sve_fsub_h_unpred_encodes :
    encode (.vFp (.misc (.sveFpBin .h8 .fsub (x 0) (x 1) (x 2)))) = 0x65420420 := by
  decide +kernel

theorem sve_fmul_h_unpred_encodes :
    encode (.vFp (.misc (.sveFpBin .h8 .fmul (x 0) (x 1) (x 2)))) = 0x65420820 := by
  decide +kernel

theorem sve_fadd_h_pred_encodes :
    encode (.vFp (.misc (.sveFpPredBin .h8 .fadd 0 (x 0) (x 1)))) = 0x65408020 := by
  decide +kernel

theorem sve_fsub_h_pred_encodes :
    encode (.vFp (.misc (.sveFpPredBin .h8 .fsub 0 (x 0) (x 1)))) = 0x65418020 := by
  decide +kernel

theorem sve_fmul_h_pred_encodes :
    encode (.vFp (.misc (.sveFpPredBin .h8 .fmul 0 (x 0) (x 1)))) = 0x65428020 := by
  decide +kernel

theorem sve_fdiv_h_pred_encodes :
    encode (.vFp (.misc (.sveFpPredBin .h8 .fdiv 0 (x 0) (x 1)))) = 0x654D8020 := by
  decide +kernel

theorem sve_fmax_h_pred_encodes :
    encode (.vFp (.misc (.sveFpPredBin .h8 .fmax 0 (x 0) (x 1)))) = 0x65468020 := by
  decide +kernel

theorem sve_fmin_h_pred_encodes :
    encode (.vFp (.misc (.sveFpPredBin .h8 .fmin 0 (x 0) (x 1)))) = 0x65478020 := by
  decide +kernel

theorem sve_fmaxnm_h_pred_encodes :
    encode (.vFp (.misc (.sveFpPredBin .h8 .fmaxnm 0 (x 0) (x 1)))) = 0x65448020 := by
  decide +kernel

theorem sve_fminnm_h_pred_encodes :
    encode (.vFp (.misc (.sveFpPredBin .h8 .fminnm 0 (x 0) (x 1)))) = 0x65458020 := by
  decide +kernel

theorem sve_fdiv_h_partial_encodes :
    encode (.vFp (.misc (.sveFpPredBin .h8 .fdiv 3 (x 5) (x 10)))) = 0x654D8D45 := by
  decide +kernel

theorem sve_fmaxnm_h_z31_encodes :
    encode (.vFp (.misc (.sveFpPredBin .h8 .fmaxnm 7 (x 31) (x 31)))) = 0x65449FFF := by
  decide +kernel

theorem sve_fadd_h_unpred_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpBin .h8 .fadd (x 5) (x 10) (x 16))))) =
      some (.vFp (.misc (.sveFpBin .h8 .fadd (x 5) (x 10) (x 16)))) := by
  decide +kernel

theorem sve_fsub_h_unpred_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpBin .h8 .fsub (x 3) (x 7) (x 11))))) =
      some (.vFp (.misc (.sveFpBin .h8 .fsub (x 3) (x 7) (x 11)))) := by
  decide +kernel

theorem sve_fmul_h_unpred_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpBin .h8 .fmul (x 9) (x 2) (x 20))))) =
      some (.vFp (.misc (.sveFpBin .h8 .fmul (x 9) (x 2) (x 20)))) := by
  decide +kernel

theorem sve_fadd_h_pred_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpPredBin .h8 .fadd 2 (x 4) (x 9))))) =
      some (.vFp (.misc (.sveFpPredBin .h8 .fadd 2 (x 4) (x 9)))) := by
  decide +kernel

theorem sve_fsub_h_pred_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpPredBin .h8 .fsub 5 (x 7) (x 9))))) =
      some (.vFp (.misc (.sveFpPredBin .h8 .fsub 5 (x 7) (x 9)))) := by
  decide +kernel

theorem sve_fmul_h_pred_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpPredBin .h8 .fmul 3 (x 2) (x 11))))) =
      some (.vFp (.misc (.sveFpPredBin .h8 .fmul 3 (x 2) (x 11)))) := by
  decide +kernel

theorem sve_fdiv_h_pred_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpPredBin .h8 .fdiv 0 (x 0) (x 1))))) =
      some (.vFp (.misc (.sveFpPredBin .h8 .fdiv 0 (x 0) (x 1)))) := by
  decide +kernel

theorem sve_fmax_h_pred_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpPredBin .h8 .fmax 3 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveFpPredBin .h8 .fmax 3 (x 5) (x 10)))) := by
  decide +kernel

theorem sve_fmin_h_pred_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpPredBin .h8 .fmin 2 (x 4) (x 9))))) =
      some (.vFp (.misc (.sveFpPredBin .h8 .fmin 2 (x 4) (x 9)))) := by
  decide +kernel

theorem sve_fmaxnm_h_pred_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpPredBin .h8 .fmaxnm 4 (x 6) (x 12))))) =
      some (.vFp (.misc (.sveFpPredBin .h8 .fmaxnm 4 (x 6) (x 12)))) := by
  decide +kernel

theorem sve_fminnm_h_pred_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpPredBin .h8 .fminnm 6 (x 8) (x 10))))) =
      some (.vFp (.misc (.sveFpPredBin .h8 .fminnm 6 (x 8) (x 10)))) := by
  decide +kernel

def sveFpBinHLeft : ZReg :=
  (((((((ZReg.zero.setLane 16 0 0x3E00).setLane 16 1 0xC000)
    |>.setLane 16 2 0x3800).setLane 16 3 0xB400)
    |>.setLane 16 4 0x4400).setLane 16 5 0xC600)
    |>.setLane 16 6 0x0000).setLane 16 7 0x7E00

def sveFpBinHRight : ZReg :=
  (((((((ZReg.zero.setLane 16 0 0x4000).setLane 16 1 0xC400)
    |>.setLane 16 2 0x3800).setLane 16 3 0x3400)
    |>.setLane 16 4 0x4400).setLane 16 5 0xC000)
    |>.setLane 16 6 0x3C00).setLane 16 7 0x4000

theorem sve_fp_bin_h_semantics :
    let full := svePtrueMask 31 16 128
    let a := sveFpPredBinZ 16 128 .fadd full sveFpBinHLeft sveFpBinHRight
    let s := sveFpPredBinZ 16 128 .fsub full sveFpBinHLeft sveFpBinHRight
    let m := sveFpPredBinZ 16 128 .fmul full sveFpBinHLeft sveFpBinHRight
    let d := sveFpPredBinZ 16 128 .fdiv full sveFpBinHLeft sveFpBinHRight
    let mx := sveFpPredBinZ 16 128 .fmax full sveFpBinHLeft sveFpBinHRight
    let mn := sveFpPredBinZ 16 128 .fmin full sveFpBinHLeft sveFpBinHRight
    let mxn := sveFpPredBinZ 16 128 .fmaxnm full sveFpBinHLeft sveFpBinHRight
    let mnn := sveFpPredBinZ 16 128 .fminnm full sveFpBinHLeft sveFpBinHRight
    a.getLane 16 0 = 0x4300 ∧ a.getLane 16 1 = 0xC600 ∧
    a.getLane 16 2 = 0x3C00 ∧ a.getLane 16 7 = 0x7E00 ∧
    s.getLane 16 0 = 0xB800 ∧ s.getLane 16 1 = 0x4000 ∧
    s.getLane 16 2 = 0x0000 ∧
    m.getLane 16 0 = 0x4200 ∧ m.getLane 16 1 = 0x4800 ∧
    m.getLane 16 2 = 0x3400 ∧
    d.getLane 16 0 = 0x3A00 ∧ d.getLane 16 1 = 0x3800 ∧
    d.getLane 16 2 = 0x3C00 ∧ d.getLane 16 3 = 0xBC00 ∧
    mx.getLane 16 0 = 0x4000 ∧ mx.getLane 16 1 = 0xC000 ∧
    mx.getLane 16 7 = 0x7E00 ∧
    mn.getLane 16 0 = 0x3E00 ∧ mn.getLane 16 1 = 0xC400 ∧
    mn.getLane 16 7 = 0x7E00 ∧
    mxn.getLane 16 0 = 0x4000 ∧ mxn.getLane 16 1 = 0xC000 ∧
    mxn.getLane 16 7 = 0x4000 ∧
    mnn.getLane 16 0 = 0x3E00 ∧ mnn.getLane 16 1 = 0xC400 ∧
    mnn.getLane 16 7 = 0x4000 := by
  native_decide

theorem sve_fp_bin_h_partial_semantics :
    let part := svePtrueMask 3 16 128
    let a := sveFpPredBinZ 16 128 .fadd part sveFpBinHLeft sveFpBinHRight
    let d := sveFpPredBinZ 16 128 .fdiv part sveFpBinHLeft sveFpBinHRight
    a.getLane 16 0 = 0x4300 ∧ a.getLane 16 1 = 0xC600 ∧
    a.getLane 16 2 = 0x3C00 ∧ a.getLane 16 3 = 0xB400 ∧
    a.getLane 16 7 = 0x7E00 ∧
    d.getLane 16 0 = 0x3A00 ∧ d.getLane 16 1 = 0x3800 ∧
    d.getLane 16 2 = 0x3C00 ∧ d.getLane 16 3 = 0xB400 ∧
    d.getLane 16 5 = 0xC600 := by
  native_decide

theorem sve_fp_bin_h_unpred_semantics :
    let a := sveFpBinZ 16 128 .fadd sveFpBinHLeft sveFpBinHRight
    let s := sveFpBinZ 16 128 .fsub sveFpBinHLeft sveFpBinHRight
    let m := sveFpBinZ 16 128 .fmul sveFpBinHLeft sveFpBinHRight
    a.getLane 16 0 = 0x4300 ∧ a.getLane 16 1 = 0xC600 ∧
    a.getLane 16 7 = 0x7E00 ∧
    s.getLane 16 0 = 0xB800 ∧ s.getLane 16 1 = 0x4000 ∧
    m.getLane 16 0 = 0x4200 ∧ m.getLane 16 1 = 0x4800 := by
  native_decide

theorem sve_fp_bin_h_vl256_semantics :
    let full := svePtrueMask 31 16 256
    let lhs := (((ZReg.zero.setLane 16 8 0x4100).setLane 16 9 0xBD00)
      |>.setLane 16 10 0x4800).setLane 16 15 0xFC00
    let rhs := (((ZReg.zero.setLane 16 8 0x4100).setLane 16 9 0xC100)
      |>.setLane 16 10 0x4000).setLane 16 15 0x4000
    let a := sveFpPredBinZ 16 256 .fadd full lhs rhs
    let s := sveFpPredBinZ 16 256 .fsub full lhs rhs
    let m := sveFpPredBinZ 16 256 .fmul full lhs rhs
    let d := sveFpPredBinZ 16 256 .fdiv full lhs rhs
    let mx := sveFpPredBinZ 16 256 .fmax full lhs rhs
    let mn := sveFpPredBinZ 16 256 .fmin full lhs rhs
    let ua := sveFpBinZ 16 256 .fadd lhs rhs
    a.getLane 16 8 = 0x4500 ∧ a.getLane 16 9 = 0xC380 ∧
    a.getLane 16 10 = 0x4900 ∧ a.getLane 16 15 = 0xFC00 ∧
    s.getLane 16 8 = 0x0000 ∧ s.getLane 16 9 = 0x3D00 ∧
    s.getLane 16 10 = 0x4600 ∧ s.getLane 16 15 = 0xFC00 ∧
    m.getLane 16 8 = 0x4640 ∧ m.getLane 16 9 = 0x4240 ∧
    m.getLane 16 10 = 0x4C00 ∧
    d.getLane 16 8 = 0x3C00 ∧ d.getLane 16 9 = 0x3800 ∧
    d.getLane 16 10 = 0x4400 ∧
    mx.getLane 16 8 = 0x4100 ∧ mx.getLane 16 9 = 0xBD00 ∧
    mn.getLane 16 8 = 0x4100 ∧ mn.getLane 16 15 = 0xFC00 ∧
    ua.getLane 16 8 = 0x4500 ∧ ua.getLane 16 9 = 0xC380 ∧
    a.getLane 16 0 = 0x0000 := by
  native_decide

/-! SVE FP16 FMLA/FMLS/FMAD/FMSB. -/

theorem sve_fmla_h_encodes :
    encode (.vFp (.misc (.sveFpFma .fmla 16 0 (x 0) (x 1) (x 2)))) = 0x65620020 := by
  decide +kernel

theorem sve_fmls_h_encodes :
    encode (.vFp (.misc (.sveFpFma .fmls 16 0 (x 0) (x 1) (x 2)))) = 0x65622020 := by
  decide +kernel

theorem sve_fmad_h_encodes :
    encode (.vFp (.misc (.sveFpFma .fmad 16 0 (x 0) (x 1) (x 2)))) = 0x65628020 := by
  decide +kernel

theorem sve_fmsb_h_encodes :
    encode (.vFp (.misc (.sveFpFma .fmsb 16 0 (x 0) (x 1) (x 2)))) = 0x6562A020 := by
  decide +kernel

theorem sve_fmad_h_partial_encodes :
    encode (.vFp (.misc (.sveFpFma .fmad 16 3 (x 5) (x 10) (x 20)))) = 0x65748D45 := by
  decide +kernel

theorem sve_fmsb_h_z31_encodes :
    encode (.vFp (.misc (.sveFpFma .fmsb 16 7 (x 31) (x 31) (x 31)))) = 0x657FBFFF := by
  decide +kernel

theorem sve_fmla_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpFma .fmla 16 2 (x 4) (x 9) (x 12))))) =
      some (.vFp (.misc (.sveFpFma .fmla 16 2 (x 4) (x 9) (x 12)))) := by
  decide +kernel

theorem sve_fmls_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpFma .fmls 16 5 (x 7) (x 9) (x 15))))) =
      some (.vFp (.misc (.sveFpFma .fmls 16 5 (x 7) (x 9) (x 15)))) := by
  decide +kernel

theorem sve_fmad_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpFma .fmad 16 3 (x 2) (x 11) (x 20))))) =
      some (.vFp (.misc (.sveFpFma .fmad 16 3 (x 2) (x 11) (x 20)))) := by
  decide +kernel

theorem sve_fmsb_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpFma .fmsb 16 7 (x 31) (x 31) (x 31))))) =
      some (.vFp (.misc (.sveFpFma .fmsb 16 7 (x 31) (x 31) (x 31)))) := by
  decide +kernel

def sveFpFmaHD : ZReg :=
  (((((((ZReg.zero.setLane 16 0 0x3C00).setLane 16 1 0x4000)
    |>.setLane 16 2 0x0000).setLane 16 3 0x4400)
    |>.setLane 16 4 0xBE00).setLane 16 5 0x3800)
    |>.setLane 16 6 0x4800).setLane 16 7 0x3E00

def sveFpFmaHA : ZReg :=
  (((((((ZReg.zero.setLane 16 0 0x4000).setLane 16 1 0x4200)
    |>.setLane 16 2 0x3800).setLane 16 3 0xBC00)
    |>.setLane 16 4 0x4000).setLane 16 5 0x4400)
    |>.setLane 16 6 0x3C00).setLane 16 7 0xC000

def sveFpFmaHB : ZReg :=
  (((((((ZReg.zero.setLane 16 0 0x3800).setLane 16 1 0x3C00)
    |>.setLane 16 2 0x4000).setLane 16 3 0x3400)
    |>.setLane 16 4 0x3C00).setLane 16 5 0x3800)
    |>.setLane 16 6 0x4200).setLane 16 7 0x3800

theorem sve_fp_fma_h_semantics :
    let full := svePtrueMask 31 16 128
    let fmla := sveFpFmaZ .fmla 16 128 full sveFpFmaHD sveFpFmaHA sveFpFmaHB
    let fmls := sveFpFmaZ .fmls 16 128 full sveFpFmaHD sveFpFmaHA sveFpFmaHB
    let fmad := sveFpFmaZ .fmad 16 128 full sveFpFmaHD sveFpFmaHA sveFpFmaHB
    let fmsb := sveFpFmaZ .fmsb 16 128 full sveFpFmaHD sveFpFmaHA sveFpFmaHB
    fmla.getLane 16 0 = 0x4000 ∧ fmla.getLane 16 1 = 0x4500 ∧
    fmla.getLane 16 2 = 0x3C00 ∧ fmla.getLane 16 3 = 0x4380 ∧
    fmla.getLane 16 6 = 0x4980 ∧ fmla.getLane 16 7 = 0x3800 ∧
    fmls.getLane 16 0 = 0x0000 ∧ fmls.getLane 16 1 = 0xBC00 ∧
    fmls.getLane 16 2 = 0xBC00 ∧ fmls.getLane 16 3 = 0x4440 ∧
    fmls.getLane 16 4 = 0xC300 ∧ fmls.getLane 16 6 = 0x4500 ∧
    fmad.getLane 16 0 = 0x4100 ∧ fmad.getLane 16 1 = 0x4700 ∧
    fmad.getLane 16 2 = 0x4000 ∧ fmad.getLane 16 3 = 0xC380 ∧
    fmad.getLane 16 6 = 0x4980 ∧ fmad.getLane 16 7 = 0xC100 ∧
    fmsb.getLane 16 0 = 0xBE00 ∧ fmsb.getLane 16 1 = 0xC500 ∧
    fmsb.getLane 16 2 = 0x4000 ∧ fmsb.getLane 16 3 = 0x4440 ∧
    fmsb.getLane 16 4 = 0x4400 ∧ fmsb.getLane 16 6 = 0xC500 ∧
    fmsb.getLane 16 7 = 0x4300 := by
  native_decide

theorem sve_fp_fma_h_partial_semantics :
    let part := svePtrueMask 3 16 128
    let fmla := sveFpFmaZ .fmla 16 128 part sveFpFmaHD sveFpFmaHA sveFpFmaHB
    let fmad := sveFpFmaZ .fmad 16 128 part sveFpFmaHD sveFpFmaHA sveFpFmaHB
    fmla.getLane 16 0 = 0x4000 ∧ fmla.getLane 16 1 = 0x4500 ∧
    fmla.getLane 16 2 = 0x3C00 ∧ fmla.getLane 16 3 = 0x4400 ∧
    fmla.getLane 16 7 = 0x3E00 ∧
    fmad.getLane 16 0 = 0x4100 ∧ fmad.getLane 16 1 = 0x4700 ∧
    fmad.getLane 16 2 = 0x4000 ∧ fmad.getLane 16 3 = 0x4400 ∧
    fmad.getLane 16 6 = 0x4800 := by
  native_decide

theorem sve_fp_fma_h_vl256_semantics :
    let full := svePtrueMask 31 16 256
    let d := (((ZReg.zero.setLane 16 8 0xC000).setLane 16 9 0x4100)
      |>.setLane 16 15 0xC400)
    let a := (((ZReg.zero.setLane 16 8 0x3C00).setLane 16 9 0x4000)
      |>.setLane 16 15 0x3E00)
    let b := (((ZReg.zero.setLane 16 8 0x3C00).setLane 16 9 0x3800)
      |>.setLane 16 15 0x3C00)
    let fmla := sveFpFmaZ .fmla 16 256 full d a b
    let fmls := sveFpFmaZ .fmls 16 256 full d a b
    let fmad := sveFpFmaZ .fmad 16 256 full d a b
    let fmsb := sveFpFmaZ .fmsb 16 256 full d a b
    fmla.getLane 16 8 = 0xBC00 ∧ fmla.getLane 16 9 = 0x4300 ∧
    fmls.getLane 16 8 = 0xC200 ∧ fmsb.getLane 16 15 = 0x4700 ∧
    fmad.getLane 16 8 = 0xBC00 ∧ fmla.getLane 16 0 = 0x0000 := by
  native_decide

/-! SVE FP16 FNMLA/FNMLS/FNMAD/FNMSB. -/

theorem sve_fnmla_h_encodes :
    encode (.vFp (.misc (.sveFpFma .fnmla 16 0 (x 0) (x 1) (x 2)))) = 0x65624020 := by
  decide +kernel

theorem sve_fnmls_h_encodes :
    encode (.vFp (.misc (.sveFpFma .fnmls 16 0 (x 0) (x 1) (x 2)))) = 0x65626020 := by
  decide +kernel

theorem sve_fnmad_h_encodes :
    encode (.vFp (.misc (.sveFpFma .fnmad 16 0 (x 0) (x 1) (x 2)))) = 0x6562C020 := by
  decide +kernel

theorem sve_fnmsb_h_encodes :
    encode (.vFp (.misc (.sveFpFma .fnmsb 16 0 (x 0) (x 1) (x 2)))) = 0x6562E020 := by
  decide +kernel

theorem sve_fnmla_s_encodes :
    encode (.vFp (.misc (.sveFpFma .fnmla 32 0 (x 0) (x 1) (x 2)))) = 0x65A24020 := by
  decide +kernel

theorem sve_fnmls_s_encodes :
    encode (.vFp (.misc (.sveFpFma .fnmls 32 0 (x 0) (x 1) (x 2)))) = 0x65A26020 := by
  decide +kernel

theorem sve_fnmad_d_encodes :
    encode (.vFp (.misc (.sveFpFma .fnmad 64 0 (x 0) (x 1) (x 2)))) = 0x65E2C020 := by
  decide +kernel

theorem sve_fnmsb_d_encodes :
    encode (.vFp (.misc (.sveFpFma .fnmsb 64 0 (x 0) (x 1) (x 2)))) = 0x65E2E020 := by
  decide +kernel

theorem sve_fnmad_h_partial_encodes :
    encode (.vFp (.misc (.sveFpFma .fnmad 16 3 (x 5) (x 10) (x 20)))) = 0x6574CD45 := by
  decide +kernel

theorem sve_fnmsb_h_z31_encodes :
    encode (.vFp (.misc (.sveFpFma .fnmsb 16 7 (x 31) (x 31) (x 31)))) = 0x657FFFFF := by
  decide +kernel

theorem sve_fnmla_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpFma .fnmla 16 2 (x 4) (x 9) (x 12))))) =
      some (.vFp (.misc (.sveFpFma .fnmla 16 2 (x 4) (x 9) (x 12)))) := by
  decide +kernel

theorem sve_fnmls_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpFma .fnmls 16 5 (x 7) (x 9) (x 15))))) =
      some (.vFp (.misc (.sveFpFma .fnmls 16 5 (x 7) (x 9) (x 15)))) := by
  decide +kernel

theorem sve_fnmad_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpFma .fnmad 16 3 (x 2) (x 11) (x 20))))) =
      some (.vFp (.misc (.sveFpFma .fnmad 16 3 (x 2) (x 11) (x 20)))) := by
  decide +kernel

theorem sve_fnmsb_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpFma .fnmsb 16 7 (x 31) (x 31) (x 31))))) =
      some (.vFp (.misc (.sveFpFma .fnmsb 16 7 (x 31) (x 31) (x 31)))) := by
  decide +kernel

def sveFpFmaNegHD : ZReg :=
  (((((((ZReg.zero.setLane 16 0 0x3E00).setLane 16 1 0x4000)
    |>.setLane 16 2 0x3800).setLane 16 3 0x4400)
    |>.setLane 16 4 0xBE00).setLane 16 5 0x3800)
    |>.setLane 16 6 0x4800).setLane 16 7 0x3E00

theorem sve_fp_fma_neg_h_semantics :
    let full := svePtrueMask 31 16 128
    let fnmla := sveFpFmaZ .fnmla 16 128 full sveFpFmaNegHD sveFpFmaHA sveFpFmaHB
    let fnmls := sveFpFmaZ .fnmls 16 128 full sveFpFmaNegHD sveFpFmaHA sveFpFmaHB
    let fnmad := sveFpFmaZ .fnmad 16 128 full sveFpFmaNegHD sveFpFmaHA sveFpFmaHB
    let fnmsb := sveFpFmaZ .fnmsb 16 128 full sveFpFmaNegHD sveFpFmaHA sveFpFmaHB
    fnmla.getLane 16 0 = 0xC100 ∧ fnmla.getLane 16 1 = 0xC500 ∧
    fnmla.getLane 16 2 = 0xBE00 ∧ fnmla.getLane 16 3 = 0xC380 ∧
    fnmla.getLane 16 4 = 0xB800 ∧ fnmla.getLane 16 7 = 0xB800 ∧
    fnmls.getLane 16 0 = 0xB800 ∧ fnmls.getLane 16 1 = 0x3C00 ∧
    fnmls.getLane 16 2 = 0x3800 ∧ fnmls.getLane 16 3 = 0xC440 ∧
    fnmls.getLane 16 4 = 0x4300 ∧ fnmls.getLane 16 7 = 0xC100 ∧
    fnmad.getLane 16 0 = 0xC300 ∧ fnmad.getLane 16 1 = 0xC700 ∧
    fnmad.getLane 16 2 = 0xC080 ∧ fnmad.getLane 16 3 = 0x4380 ∧
    fnmad.getLane 16 4 = 0x4000 ∧ fnmad.getLane 16 7 = 0x4100 ∧
    fnmsb.getLane 16 0 = 0x4100 ∧ fnmsb.getLane 16 1 = 0x4500 ∧
    fnmsb.getLane 16 2 = 0xBF00 ∧ fnmsb.getLane 16 3 = 0xC440 ∧
    fnmsb.getLane 16 4 = 0xC400 ∧ fnmsb.getLane 16 7 = 0xC300 := by
  native_decide

theorem sve_fp_fma_neg_h_partial_semantics :
    let part := svePtrueMask 3 16 128
    let fnmla := sveFpFmaZ .fnmla 16 128 part sveFpFmaNegHD sveFpFmaHA sveFpFmaHB
    let fnmsb := sveFpFmaZ .fnmsb 16 128 part sveFpFmaNegHD sveFpFmaHA sveFpFmaHB
    fnmla.getLane 16 0 = 0xC100 ∧ fnmla.getLane 16 1 = 0xC500 ∧
    fnmla.getLane 16 2 = 0xBE00 ∧ fnmla.getLane 16 3 = 0x4400 ∧
    fnmla.getLane 16 7 = 0x3E00 ∧
    fnmsb.getLane 16 0 = 0x4100 ∧ fnmsb.getLane 16 1 = 0x4500 ∧
    fnmsb.getLane 16 2 = 0xBF00 ∧ fnmsb.getLane 16 3 = 0x4400 ∧
    fnmsb.getLane 16 6 = 0x4800 := by
  native_decide

theorem sve_fp_fma_neg_h_vl256_semantics :
    let full := svePtrueMask 31 16 256
    let d := (((ZReg.zero.setLane 16 8 0xC000).setLane 16 9 0x4100)
      |>.setLane 16 13 0x3D00).setLane 16 15 0xC400
    let a := (((ZReg.zero.setLane 16 8 0x3C00).setLane 16 9 0x4000)
      |>.setLane 16 13 0xC000).setLane 16 15 0x3E00
    let b := (((ZReg.zero.setLane 16 8 0x3C00).setLane 16 9 0x3800)
      |>.setLane 16 13 0x3800).setLane 16 15 0x3C00
    let fnmla := sveFpFmaZ .fnmla 16 256 full d a b
    let fnmls := sveFpFmaZ .fnmls 16 256 full d a b
    let fnmad := sveFpFmaZ .fnmad 16 256 full d a b
    let fnmsb := sveFpFmaZ .fnmsb 16 256 full d a b
    fnmla.getLane 16 8 = 0x3C00 ∧ fnmla.getLane 16 15 = 0x4100 ∧
    fnmls.getLane 16 8 = 0x4200 ∧ fnmad.getLane 16 8 = 0x3C00 ∧
    fnmsb.getLane 16 8 = 0xC200 ∧ fnmla.getLane 16 0 = 0x8000 := by
  native_decide

/-! FP16 scalar FMOV and SVE FP16 reductions FADDV/FADDA/FMAXV/FMINV/FMAXNMV/FMINNMV. -/

theorem fmov_h_encodings :
    encode (.vFp (.misc (.fmovHToGpr false (x 0) (x 0)))) = 0x1EE60000 ∧
    encode (.vFp (.misc (.fmovGprToH false (x 0) (x 0)))) = 0x1EE70000 ∧
    encode (.vFp (.misc (.fmovHToGpr true (x 0) (x 0)))) = 0x9EE60000 ∧
    encode (.vFp (.misc (.fmovGprToH true (x 0) (x 0)))) = 0x9EE70000 ∧
    encode (.vFp (.misc (.fmovHToGpr false (x 5) (x 9)))) = 0x1EE60125 ∧
    encode (.vFp (.misc (.fmovGprToH false (x 9) (x 5)))) = 0x1EE700A9 := by
  decide +kernel

theorem fmov_h_roundtrips :
    decode? (encode (.vFp (.misc (.fmovHToGpr false (x 5) (x 9))))) =
      some (.vFp (.misc (.fmovHToGpr false (x 5) (x 9)))) ∧
    decode? (encode (.vFp (.misc (.fmovGprToH true (x 9) (x 5))))) =
      some (.vFp (.misc (.fmovGprToH true (x 9) (x 5)))) := by
  decide +kernel

def fmovHOutcomeState (o : Outcome) : State :=
  match o with
  | .running s => s
  | _ => {}

theorem fmov_h_semantics :
    let s : State := { regs := RegFile.zero.set (x 5) 0x1234BCDA }
    let s1 := fmovHOutcomeState (exec s (.vFp (.misc (.fmovGprToH true (x 9) (x 5)))))
    let s2 := fmovHOutcomeState (exec s1 (.vFp (.misc (.fmovHToGpr true (x 6) (x 9)))))
    let s3 := fmovHOutcomeState (exec s (.vFp (.misc (.fmovGprToH false (x 7) (x 5)))))
    let s4 := fmovHOutcomeState (exec s3 (.vFp (.misc (.fmovHToGpr false (x 8) (x 7)))))
    s1.fp.getH (x 9) = 0xBCDA ∧
    s1.fp.getS (x 9) = 0x0000BCDA ∧
    s2.getReg (x 6) = 0xBCDA ∧
    s4.getReg (x 8) = 0xBCDA := by
  native_decide

theorem sve_faddv_h_encodes :
    encode (.vFp (.misc (.sveFpReduce .fadd .h8 (x 0) 0 (x 1)))) = 0x65402020 := by
  decide +kernel

theorem sve_fmaxv_h_encodes :
    encode (.vFp (.misc (.sveFpReduce .fmax .h8 (x 0) 0 (x 1)))) = 0x65462020 := by
  decide +kernel

theorem sve_fminv_h_encodes :
    encode (.vFp (.misc (.sveFpReduce .fmin .h8 (x 0) 0 (x 1)))) = 0x65472020 := by
  decide +kernel

theorem sve_fmaxnmv_h_encodes :
    encode (.vFp (.misc (.sveFpReduce .fmaxnm .h8 (x 0) 0 (x 1)))) = 0x65442020 := by
  decide +kernel

theorem sve_fminnmv_h_encodes :
    encode (.vFp (.misc (.sveFpReduce .fminnm .h8 (x 0) 0 (x 1)))) = 0x65452020 := by
  decide +kernel

theorem sve_fadda_h_encodes :
    encode (.vFp (.misc (.sveFpAddAcc .h8 (x 0) 0 (x 1)))) = 0x65582020 := by
  decide +kernel

theorem sve_faddv_h_partial_encodes :
    encode (.vFp (.misc (.sveFpReduce .fadd .h8 (x 5) 3 (x 10)))) = 0x65402D45 := by
  decide +kernel

theorem sve_fadda_h_partial_encodes :
    encode (.vFp (.misc (.sveFpAddAcc .h8 (x 5) 3 (x 10)))) = 0x65582D45 := by
  decide +kernel

theorem sve_faddv_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpReduce .fadd .h8 (x 5) 3 (x 10))))) =
      some (.vFp (.misc (.sveFpReduce .fadd .h8 (x 5) 3 (x 10)))) := by
  decide +kernel

theorem sve_fmaxv_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpReduce .fmax .h8 (x 3) 2 (x 7))))) =
      some (.vFp (.misc (.sveFpReduce .fmax .h8 (x 3) 2 (x 7)))) := by
  decide +kernel

theorem sve_fminv_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpReduce .fmin .h8 (x 4) 5 (x 9))))) =
      some (.vFp (.misc (.sveFpReduce .fmin .h8 (x 4) 5 (x 9)))) := by
  decide +kernel

theorem sve_fmaxnmv_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpReduce .fmaxnm .h8 (x 6) 6 (x 11))))) =
      some (.vFp (.misc (.sveFpReduce .fmaxnm .h8 (x 6) 6 (x 11)))) := by
  decide +kernel

theorem sve_fminnmv_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpReduce .fminnm .h8 (x 7) 7 (x 12))))) =
      some (.vFp (.misc (.sveFpReduce .fminnm .h8 (x 7) 7 (x 12)))) := by
  decide +kernel

theorem sve_fadda_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpAddAcc .h8 (x 5) 3 (x 10))))) =
      some (.vFp (.misc (.sveFpAddAcc .h8 (x 5) 3 (x 10)))) := by
  decide +kernel

def sveFpReduceHSrc : ZReg :=
  (((((((ZReg.zero.setLane 16 0 0x3C00).setLane 16 1 0x4100)
    |>.setLane 16 2 0xC400).setLane 16 3 0x4800)
    |>.setLane 16 4 0x3800).setLane 16 5 0xBC00)
    |>.setLane 16 6 0x4000).setLane 16 7 0x4200

theorem sve_fp_reduce_h_semantics :
    let full := svePtrueMask 31 16 128
    let part := svePtrueMask 2 16 128
    sveFpReduce .fadd 16 128 full sveFpReduceHSrc = 0x4A00 ∧
    sveFpReduce .fmax 16 128 full sveFpReduceHSrc = 0x4800 ∧
    sveFpReduce .fmin 16 128 full sveFpReduceHSrc = 0xC400 ∧
    sveFpReduce .fmaxnm 16 128 full sveFpReduceHSrc = 0x4800 ∧
    sveFpReduce .fminnm 16 128 full sveFpReduceHSrc = 0xC400 ∧
    sveFpReduce .fadd 16 128 part sveFpReduceHSrc = 0x4300 ∧
    sveFpReduce .fmax 16 128 part sveFpReduceHSrc = 0x4100 ∧
    sveFpReduce .fmin 16 128 part sveFpReduceHSrc = 0x3C00 ∧
    sveFpReduce .fadd 16 128 PReg.zero sveFpReduceHSrc = 0 := by
  native_decide

theorem sve_fp_add_acc_h_semantics :
    let full := svePtrueMask 31 16 128
    let part := svePtrueMask 2 16 128
    sveFpAddAcc 16 128 0x3C00 full sveFpReduceHSrc = 0x4A80 ∧
    sveFpAddAcc 16 128 0x3C00 part sveFpReduceHSrc = 0x4480 ∧
    sveFpAddAcc 16 128 0x3C00 PReg.zero sveFpReduceHSrc = 0x3C00 := by
  native_decide

theorem sve_fp_reduce_h_vl256_semantics :
    let full := svePtrueMask 31 16 256
    let src := (ZReg.zero.setLane 16 8 0x3C00).setLane 16 15 0x4000
    sveFpReduce .fadd 16 256 full src = 0x4200 ∧
    sveFpReduce .fmax 16 256 full src = 0x4000 ∧
    sveFpReduce .fmin 16 256 full src = 0x0000 := by
  native_decide

/-! SVE FP16 pairwise FADDP/FMAXP/FMINP/FMAXNMP/FMINNMP. -/

theorem sve_faddp_h_encodes :
    encode (.vFp (.misc (.sveFpPair .fadd .h8 0 (x 0) (x 1)))) = 0x64508020 := by
  decide +kernel

theorem sve_fmaxp_h_encodes :
    encode (.vFp (.misc (.sveFpPair .fmax .h8 0 (x 0) (x 1)))) = 0x64568020 := by
  decide +kernel

theorem sve_fminp_h_encodes :
    encode (.vFp (.misc (.sveFpPair .fmin .h8 0 (x 0) (x 1)))) = 0x64578020 := by
  decide +kernel

theorem sve_fmaxnmp_h_encodes :
    encode (.vFp (.misc (.sveFpPair .fmaxnm .h8 0 (x 0) (x 1)))) = 0x64548020 := by
  decide +kernel

theorem sve_fminnmp_h_encodes :
    encode (.vFp (.misc (.sveFpPair .fminnm .h8 0 (x 0) (x 1)))) = 0x64558020 := by
  decide +kernel

theorem sve_faddp_s_encodes :
    encode (.vFp (.misc (.sveFpPair .fadd .s4 0 (x 0) (x 1)))) = 0x64908020 := by
  decide +kernel

theorem sve_faddp_d_encodes :
    encode (.vFp (.misc (.sveFpPair .fadd .d2 0 (x 0) (x 1)))) = 0x64D08020 := by
  decide +kernel

theorem sve_fmaxp_h_partial_encodes :
    encode (.vFp (.misc (.sveFpPair .fmax .h8 3 (x 5) (x 10)))) = 0x64568D45 := by
  decide +kernel

theorem sve_fminnmp_h_z31_encodes :
    encode (.vFp (.misc (.sveFpPair .fminnm .h8 7 (x 31) (x 31)))) = 0x64559FFF := by
  decide +kernel

theorem sve_faddp_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpPair .fadd .h8 2 (x 4) (x 9))))) =
      some (.vFp (.misc (.sveFpPair .fadd .h8 2 (x 4) (x 9)))) := by
  decide +kernel

theorem sve_fmaxp_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpPair .fmax .h8 3 (x 5) (x 10))))) =
      some (.vFp (.misc (.sveFpPair .fmax .h8 3 (x 5) (x 10)))) := by
  decide +kernel

theorem sve_fminp_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpPair .fmin .h8 4 (x 6) (x 12))))) =
      some (.vFp (.misc (.sveFpPair .fmin .h8 4 (x 6) (x 12)))) := by
  decide +kernel

theorem sve_fmaxnmp_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpPair .fmaxnm .h8 5 (x 7) (x 9))))) =
      some (.vFp (.misc (.sveFpPair .fmaxnm .h8 5 (x 7) (x 9)))) := by
  decide +kernel

theorem sve_fminnmp_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpPair .fminnm .h8 6 (x 8) (x 10))))) =
      some (.vFp (.misc (.sveFpPair .fminnm .h8 6 (x 8) (x 10)))) := by
  decide +kernel

def sveFpPairA : ZReg :=
  (((((((ZReg.zero.setLane 16 0 0x3C00).setLane 16 1 0x4000)
    |>.setLane 16 2 0x4200).setLane 16 3 0x4400)
    |>.setLane 16 4 0x4500).setLane 16 5 0x4600)
    |>.setLane 16 6 0x4700).setLane 16 7 0x4800

def sveFpPairB : ZReg :=
  (((((((ZReg.zero.setLane 16 0 0x4900).setLane 16 1 0x4A00)
    |>.setLane 16 2 0x4B00).setLane 16 3 0x4C00)
    |>.setLane 16 4 0x4D00).setLane 16 5 0x4E00)
    |>.setLane 16 6 0x4F00).setLane 16 7 0x5000

theorem sve_fp_pair_h_semantics :
    let full := svePtrueMask 31 16 128
    let a := sveFpPairZ 16 128 .fadd full sveFpPairA sveFpPairB
    let mx := sveFpPairZ 16 128 .fmax full sveFpPairA sveFpPairB
    let mn := sveFpPairZ 16 128 .fmin full sveFpPairA sveFpPairB
    let mxn := sveFpPairZ 16 128 .fmaxnm full sveFpPairA sveFpPairB
    let mnn := sveFpPairZ 16 128 .fminnm full sveFpPairA sveFpPairB
    a.getLane 16 0 = 0x4200 ∧ a.getLane 16 1 = 0x4D80 ∧
    a.getLane 16 2 = 0x4700 ∧ a.getLane 16 3 = 0x4F80 ∧
    a.getLane 16 6 = 0x4B80 ∧ a.getLane 16 7 = 0x5380 ∧
    mx.getLane 16 0 = 0x4000 ∧ mx.getLane 16 1 = 0x4A00 ∧
    mx.getLane 16 2 = 0x4400 ∧ mx.getLane 16 6 = 0x4800 ∧
    mx.getLane 16 7 = 0x5000 ∧
    mn.getLane 16 0 = 0x3C00 ∧ mn.getLane 16 1 = 0x4900 ∧
    mn.getLane 16 2 = 0x4200 ∧
    mxn.getLane 16 0 = 0x4000 ∧ mxn.getLane 16 1 = 0x4A00 ∧
    mnn.getLane 16 0 = 0x3C00 ∧ mnn.getLane 16 1 = 0x4900 := by
  native_decide

theorem sve_fp_pair_h_partial_semantics :
    let part := svePtrueMask 3 16 128
    let a := sveFpPairZ 16 128 .fadd part sveFpPairA sveFpPairB
    let mx := sveFpPairZ 16 128 .fmax part sveFpPairA sveFpPairB
    a.getLane 16 0 = 0x4200 ∧ a.getLane 16 1 = 0x4D80 ∧
    a.getLane 16 2 = 0x4700 ∧ a.getLane 16 3 = 0x4400 ∧
    a.getLane 16 7 = 0x4800 ∧
    mx.getLane 16 0 = 0x4000 ∧ mx.getLane 16 1 = 0x4A00 ∧
    mx.getLane 16 2 = 0x4400 ∧ mx.getLane 16 3 = 0x4400 := by
  native_decide

theorem sve_fp_pair_h_vl256_semantics :
    let full := svePtrueMask 31 16 256
    let a := (((ZReg.zero.setLane 16 8 0x3C00).setLane 16 9 0x4000)
      |>.setLane 16 10 0x4200).setLane 16 11 0x4400
    let b := (((ZReg.zero.setLane 16 8 0x4900).setLane 16 9 0x4A00)
      |>.setLane 16 10 0x4B00).setLane 16 11 0x4C00
    let r := sveFpPairZ 16 256 .fadd full a b
    r.getLane 16 8 = 0x4200 ∧ r.getLane 16 9 = 0x4D80 ∧
    r.getLane 16 10 = 0x4700 ∧ r.getLane 16 11 = 0x4F80 ∧
    r.getLane 16 0 = 0x0000 := by
  native_decide

/-! SVE2 saturating predicate-count increments/decrements SQINCP/UQINCP/SQDECP/UQDECP. -/

theorem sve_sqincp_scalar_encodes :
    encode (.vFp (.misc (.sveIncDecPSat false false 16 (x 5) 3))) = 0x25688C65 := by
  decide +kernel

theorem sve_uqincp_scalar_encodes :
    encode (.vFp (.misc (.sveIncDecPSat true false 16 (x 5) 3))) = 0x25698C65 := by
  decide +kernel

theorem sve_sqdecp_scalar_encodes :
    encode (.vFp (.misc (.sveIncDecPSat false true 16 (x 5) 3))) = 0x256A8C65 := by
  decide +kernel

theorem sve_uqdecp_scalar_encodes :
    encode (.vFp (.misc (.sveIncDecPSat true true 16 (x 5) 3))) = 0x256B8C65 := by
  decide +kernel

theorem sve_sqincp_scalar_b_encodes :
    encode (.vFp (.misc (.sveIncDecPSat false false 8 (x 0) 0))) = 0x25288C00 := by
  decide +kernel

theorem sve_sqincp_scalar_d_encodes :
    encode (.vFp (.misc (.sveIncDecPSat false false 64 (x 0) 0))) = 0x25E88C00 := by
  decide +kernel

theorem sve_sqincp_vec_encodes :
    encode (.vFp (.misc (.sveIncDecPVecSat false false 16 (x 5) 3))) = 0x25688065 := by
  decide +kernel

theorem sve_uqincp_vec_encodes :
    encode (.vFp (.misc (.sveIncDecPVecSat true false 16 (x 5) 3))) = 0x25698065 := by
  decide +kernel

theorem sve_sqdecp_vec_encodes :
    encode (.vFp (.misc (.sveIncDecPVecSat false true 16 (x 5) 3))) = 0x256A8065 := by
  decide +kernel

theorem sve_uqdecp_vec_encodes :
    encode (.vFp (.misc (.sveIncDecPVecSat true true 16 (x 5) 3))) = 0x256B8065 := by
  decide +kernel

theorem sve_sqincp_vec_s_encodes :
    encode (.vFp (.misc (.sveIncDecPVecSat false false 32 (x 0) 0))) = 0x25A88000 := by
  decide +kernel

theorem sve_uqdecp_vec_d_encodes :
    encode (.vFp (.misc (.sveIncDecPVecSat true true 64 (x 0) 0))) = 0x25EB8000 := by
  decide +kernel

theorem sve_sat_scalar_roundtrip :
    decode? (encode (.vFp (.misc (.sveIncDecPSat false false 16 (x 5) 3)))) =
      some (.vFp (.misc (.sveIncDecPSat false false 16 (x 5) 3))) ∧
    decode? (encode (.vFp (.misc (.sveIncDecPSat true true 32 (x 7) 5)))) =
      some (.vFp (.misc (.sveIncDecPSat true true 32 (x 7) 5))) := by
  decide +kernel

theorem sve_sat_vec_roundtrip :
    decode? (encode (.vFp (.misc (.sveIncDecPVecSat false false 16 (x 5) 3)))) =
      some (.vFp (.misc (.sveIncDecPVecSat false false 16 (x 5) 3))) ∧
    decode? (encode (.vFp (.misc (.sveIncDecPVecSat true true 64 (x 9) 7)))) =
      some (.vFp (.misc (.sveIncDecPVecSat true true 64 (x 9) 7))) := by
  decide +kernel

theorem sve_inc_dec_p_sat_scalar_semantics :
    sveIncDecPSatVal false false 100 3 = 103 ∧
    sveIncDecPSatVal false true 100 3 = 97 ∧
    sveIncDecPSatVal false false 0x7FFFFFFFFFFFFFFF 3 = 0x7FFFFFFFFFFFFFFF ∧
    sveIncDecPSatVal false true 0x8000000000000000 3 = 0x8000000000000000 ∧
    sveIncDecPSatVal true false 100 3 = 103 ∧
    sveIncDecPSatVal true true 100 3 = 97 ∧
    sveIncDecPSatVal true false 0xFFFFFFFFFFFFFFFF 3 = 0xFFFFFFFFFFFFFFFF ∧
    sveIncDecPSatVal true true 0 3 = 0 := by
  decide +kernel

def sveIncDecPSrc : ZReg :=
  (((((((ZReg.zero.setLane 16 0 0x7FF8).setLane 16 1 0x7FFF)
    |>.setLane 16 2 0x8000).setLane 16 3 0x8001)
    |>.setLane 16 4 0xFFFA).setLane 16 5 0xFFFF)
    |>.setLane 16 6 0x0000).setLane 16 7 0x000A

theorem sve_inc_dec_p_vec_sat_semantics :
    let pred3 := svePtrueMask 3 16 128
    let si := sveIncDecPVecSatZ false false 16 128 pred3 sveIncDecPSrc
    let ui := sveIncDecPVecSatZ true false 16 128 pred3 sveIncDecPSrc
    let sd := sveIncDecPVecSatZ false true 16 128 pred3 sveIncDecPSrc
    let ud := sveIncDecPVecSatZ true true 16 128 pred3 sveIncDecPSrc
    si.getLane 16 0 = 0x7FFB ∧ si.getLane 16 1 = 0x7FFF ∧
    si.getLane 16 2 = 0x8003 ∧ si.getLane 16 3 = 0x8004 ∧
    si.getLane 16 4 = 0xFFFD ∧ si.getLane 16 5 = 0x0002 ∧
    si.getLane 16 6 = 0x0003 ∧ si.getLane 16 7 = 0x000D ∧
    ui.getLane 16 0 = 0x7FFB ∧ ui.getLane 16 1 = 0x8002 ∧
    ui.getLane 16 4 = 0xFFFD ∧ ui.getLane 16 5 = 0xFFFF ∧
    ui.getLane 16 7 = 0x000D ∧
    sd.getLane 16 0 = 0x7FF5 ∧ sd.getLane 16 1 = 0x7FFC ∧
    sd.getLane 16 2 = 0x8000 ∧ sd.getLane 16 3 = 0x8000 ∧
    sd.getLane 16 4 = 0xFFF7 ∧ sd.getLane 16 5 = 0xFFFC ∧
    sd.getLane 16 6 = 0xFFFD ∧ sd.getLane 16 7 = 0x0007 ∧
    ud.getLane 16 0 = 0x7FF5 ∧ ud.getLane 16 1 = 0x7FFC ∧
    ud.getLane 16 2 = 0x7FFD ∧ ud.getLane 16 3 = 0x7FFE ∧
    ud.getLane 16 4 = 0xFFF7 ∧
    ud.getLane 16 5 = 0xFFFC ∧ ud.getLane 16 6 = 0x0000 ∧
    ud.getLane 16 7 = 0x0007 := by
  native_decide

theorem sve_inc_dec_p_vec_sat_vl256_semantics :
    let src := (((ZReg.zero.setLane 16 8 0x7FFF).setLane 16 9 0x8000)
      |>.setLane 16 15 0xFFFE).setLane 16 0 0xFFFF
    let r := sveIncDecPVecSatZ false false 16 256
      (svePtrueMask 3 16 256) src
    r.getLane 16 0 = 0x0002 ∧ r.getLane 16 8 = 0x7FFF ∧
    r.getLane 16 9 = 0x8003 ∧ r.getLane 16 15 = 0x0001 ∧
    r.getLane 16 1 = 0x0003 := by
  native_decide

/-! SVE2 narrowing/widening FP conversions FCVTNT/FCVTLT/FCVTX. -/

theorem sve_fcvtnt_h_encodes :
    encode (.vFp (.misc (.sveFpCvtNt 16 0 (x 0) (x 1)))) = 0x6488A020 ∧
    encode (.vFp (.misc (.sveFpCvtNt 16 3 (x 5) (x 7)))) = 0x6488ACE5 ∧
    encode (.vFp (.misc (.sveFpCvtNt 16 7 (x 31) (x 30)))) = 0x6488BFDF := by
  decide +kernel

theorem sve_fcvtnt_s_encodes :
    encode (.vFp (.misc (.sveFpCvtNt 32 0 (x 0) (x 1)))) = 0x64CAA020 ∧
    encode (.vFp (.misc (.sveFpCvtNt 32 3 (x 5) (x 7)))) = 0x64CAACE5 ∧
    encode (.vFp (.misc (.sveFpCvtNt 32 7 (x 31) (x 30)))) = 0x64CABFDF := by
  decide +kernel

theorem sve_fcvtlt_s_encodes :
    encode (.vFp (.misc (.sveFpCvtLt 32 0 (x 0) (x 1)))) = 0x6489A020 ∧
    encode (.vFp (.misc (.sveFpCvtLt 32 3 (x 5) (x 7)))) = 0x6489ACE5 ∧
    encode (.vFp (.misc (.sveFpCvtLt 32 7 (x 31) (x 30)))) = 0x6489BFDF := by
  decide +kernel

theorem sve_fcvtlt_d_encodes :
    encode (.vFp (.misc (.sveFpCvtLt 64 0 (x 0) (x 1)))) = 0x64CBA020 ∧
    encode (.vFp (.misc (.sveFpCvtLt 64 3 (x 5) (x 7)))) = 0x64CBACE5 ∧
    encode (.vFp (.misc (.sveFpCvtLt 64 7 (x 31) (x 30)))) = 0x64CBBFDF := by
  decide +kernel

theorem sve_fcvtx_encodes :
    encode (.vFp (.misc (.sveFpCvtX 0 (x 0) (x 1)))) = 0x650AA020 ∧
    encode (.vFp (.misc (.sveFpCvtX 3 (x 5) (x 7)))) = 0x650AACE5 ∧
    encode (.vFp (.misc (.sveFpCvtX 7 (x 31) (x 30)))) = 0x650ABFDF := by
  decide +kernel

theorem sve_fp_cvt_top_roundtrip :
    decode? (encode (.vFp (.misc (.sveFpCvtNt 16 3 (x 5) (x 7))))) =
      some (.vFp (.misc (.sveFpCvtNt 16 3 (x 5) (x 7)))) ∧
    decode? (encode (.vFp (.misc (.sveFpCvtNt 32 7 (x 31) (x 30))))) =
      some (.vFp (.misc (.sveFpCvtNt 32 7 (x 31) (x 30)))) ∧
    decode? (encode (.vFp (.misc (.sveFpCvtLt 32 3 (x 5) (x 7))))) =
      some (.vFp (.misc (.sveFpCvtLt 32 3 (x 5) (x 7)))) ∧
    decode? (encode (.vFp (.misc (.sveFpCvtLt 64 7 (x 31) (x 30))))) =
      some (.vFp (.misc (.sveFpCvtLt 64 7 (x 31) (x 30)))) ∧
    decode? (encode (.vFp (.misc (.sveFpCvtX 3 (x 5) (x 7))))) =
      some (.vFp (.misc (.sveFpCvtX 3 (x 5) (x 7)))) := by
  decide +kernel

theorem sve_fcvtx_round_odd_semantics :
    f64ToF32RoundOddBits 0x3FF0000000000000 = 0x3F800000 ∧
    f64ToF32RoundOddBits 0x3FF0000008000000 = 0x3F800001 ∧
    f64ToF32RoundOddBits 0x3FF0000004000000 = 0x3F800001 ∧
    f64ToF32RoundOddBits 0x3FF0000010000000 = 0x3F800001 ∧
    f64ToF32RoundOddBits 0xBFEFFFFFFFFFFFFF = 0xBF7FFFFF ∧
    f64ToF32RoundOddBits 0x7FEFFFFFFFFFFFFF = 0x7F7FFFFF ∧
    f64ToF32RoundOddBits 0x7FF0000000000000 = 0x7F800000 ∧
    f64ToF32RoundOddBits 0x7FF8000000000000 = 0x7FC00000 ∧
    f64ToF32RoundOddBits 0x0000000000000001 = 0x00000001 ∧
    f64ToF32RoundOddBits 0x8000000000000000 = 0x80000000 ∧
    f64ToF32RoundOddBits 0x0000000000000000 = 0x00000000 ∧
    f64ToF32RoundOddBits 0x3FF0000000000001 = 0x3F800001 ∧
    f64ToF32RoundOddBits 0x3FE0000000000001 = 0x3F000001 := by
  decide +kernel

def sveFpCvtSrcS : ZReg :=
  (((ZReg.zero.setLane 32 0 0x3F800000).setLane 32 1 0x40000000)
    |>.setLane 32 2 0xBF800000).setLane 32 3 0x3F000000

def sveFpCvtDstH : ZReg :=
  (((((((ZReg.zero.setLane 16 0 0x1111).setLane 16 1 0x2222)
    |>.setLane 16 2 0x3333).setLane 16 3 0x4444)
    |>.setLane 16 4 0x5555).setLane 16 5 0x6666)
    |>.setLane 16 6 0x7777).setLane 16 7 0x8888

def sveFpCvtDstS : ZReg :=
  (((ZReg.zero.setLane 32 0 0x11111111).setLane 32 1 0x22222222)
    |>.setLane 32 2 0x33333333).setLane 32 3 0x44444444

def sveFpCvtSrcH : ZReg :=
  (((((((ZReg.zero.setLane 16 0 0x3C00).setLane 16 1 0x4000)
    |>.setLane 16 2 0xBC00).setLane 16 3 0x3800)
    |>.setLane 16 4 0x4200).setLane 16 5 0xC100)
    |>.setLane 16 6 0x3E00).setLane 16 7 0x3400

def sveFpCvtSrcD : ZReg :=
  (ZReg.zero.setLane 64 0 0x3FF8000000000000).setLane 64 1 0xC004000000000000

def sveFpCvtDstD : ZReg :=
  (ZReg.zero.setLane 64 0 0x1111111122222222).setLane 64 1 0x3333333344444444

theorem sve_fp_cvt_nt_semantics :
    let p := svePtrueMask 31 8 128
    let r := sveFpCvtNtZ 16 128 p sveFpCvtDstH sveFpCvtSrcS
    let q := svePtrueMask 2 32 128
    let rp := sveFpCvtNtZ 16 128 q sveFpCvtDstH sveFpCvtSrcS
    r.getLane 16 0 = 0x1111 ∧ r.getLane 16 1 = 0x3C00 ∧
    r.getLane 16 2 = 0x3333 ∧ r.getLane 16 3 = 0x4000 ∧
    r.getLane 16 4 = 0x5555 ∧ r.getLane 16 5 = 0xBC00 ∧
    r.getLane 16 6 = 0x7777 ∧ r.getLane 16 7 = 0x3800 ∧
    rp.getLane 16 1 = 0x3C00 ∧ rp.getLane 16 3 = 0x4000 ∧
    rp.getLane 16 5 = 0x6666 ∧ rp.getLane 16 7 = 0x8888 := by
  native_decide

theorem sve_fp_cvt_nt_d_semantics :
    let p := svePtrueMask 31 8 128
    let r := sveFpCvtNtZ 32 128 p sveFpCvtDstS sveFpCvtSrcD
    r.getLane 32 0 = 0x11111111 ∧ r.getLane 32 1 = 0x3FC00000 ∧
    r.getLane 32 2 = 0x33333333 ∧ r.getLane 32 3 = 0xC0200000 := by
  native_decide

theorem sve_fp_cvt_lt_semantics :
    let p := svePtrueMask 31 8 128
    let r := sveFpCvtLtZ 32 128 p sveFpCvtDstS sveFpCvtSrcH
    let q := svePtrueMask 2 32 128
    let rp := sveFpCvtLtZ 32 128 q sveFpCvtDstS sveFpCvtSrcH
    r.getLane 32 0 = 0x40000000 ∧ r.getLane 32 1 = 0x3F000000 ∧
    r.getLane 32 2 = 0xC0200000 ∧ r.getLane 32 3 = 0x3E800000 ∧
    rp.getLane 32 0 = 0x40000000 ∧ rp.getLane 32 1 = 0x3F000000 ∧
    rp.getLane 32 2 = 0x33333333 ∧ rp.getLane 32 3 = 0x44444444 := by
  native_decide

theorem sve_fp_cvt_lt_d_semantics :
    let p := svePtrueMask 31 8 128
    let r := sveFpCvtLtZ 64 128 p sveFpCvtDstD sveFpCvtSrcS
    r.getLane 64 0 = 0x4000000000000000 ∧
    r.getLane 64 1 = 0x3FE0000000000000 := by
  native_decide

theorem sve_fp_cvt_x_semantics :
    let p := svePtrueMask 31 8 128
    let src := (ZReg.zero.setLane 64 0 0x3FF0000000000000)
      |>.setLane 64 1 0x3FF0000008000000
    let r := sveFpCvtXZ 128 p sveFpCvtDstS src
    let q := svePtrueMask 1 64 128
    let rp := sveFpCvtXZ 128 q sveFpCvtDstS src
    r.getLane 32 0 = 0x3F800000 ∧ r.getLane 32 1 = 0x00000000 ∧
    r.getLane 32 2 = 0x3F800001 ∧ r.getLane 32 3 = 0x00000000 ∧
    rp.getLane 32 0 = 0x3F800000 ∧ rp.getLane 32 1 = 0x00000000 ∧
    rp.getLane 32 2 = 0x33333333 ∧ rp.getLane 32 3 = 0x44444444 := by
  native_decide

/-! SVE2 FRECPX reciprocal-exponent instruction. -/

theorem sve_frecpx_encodes :
    encode (.vFp (.misc (.sveFrecpx .frecpx .h8 0 (x 0) (x 1)))) = 0x654CA020 ∧
    encode (.vFp (.misc (.sveFrecpx .frecpx .s4 0 (x 0) (x 1)))) = 0x658CA020 ∧
    encode (.vFp (.misc (.sveFrecpx .frecpx .d2 0 (x 0) (x 1)))) = 0x65CCA020 ∧
    encode (.vFp (.misc (.sveFrecpx .frecpx .h8 3 (x 5) (x 7)))) = 0x654CACE5 ∧
    encode (.vFp (.misc (.sveFrecpx .frecpx .s4 7 (x 31) (x 30)))) = 0x658CBFDF ∧
    encode (.vFp (.misc (.sveFrecpx .frecpx .d2 7 (x 31) (x 30)))) = 0x65CCBFDF := by
  decide +kernel

theorem sve_frecpx_roundtrip :
    decode? (encode (.vFp (.misc (.sveFrecpx .frecpx .h8 3 (x 5) (x 7))))) =
      some (.vFp (.misc (.sveFrecpx .frecpx .h8 3 (x 5) (x 7)))) ∧
    decode? (encode (.vFp (.misc (.sveFrecpx .frecpx .s4 7 (x 31) (x 30))))) =
      some (.vFp (.misc (.sveFrecpx .frecpx .s4 7 (x 31) (x 30)))) ∧
    decode? (encode (.vFp (.misc (.sveFrecpx .frecpx .d2 5 (x 7) (x 9))))) =
      some (.vFp (.misc (.sveFrecpx .frecpx .d2 5 (x 7) (x 9)))) := by
  decide +kernel

theorem sve_frecpx_scalar_semantics :
    frecpxBits 16 0x3C00 = 0x4000 ∧
    frecpxBits 16 0x4000 = 0x3C00 ∧
    frecpxBits 16 0x3800 = 0x4400 ∧
    frecpxBits 16 0xBC00 = 0xC000 ∧
    frecpxBits 16 0x4400 = 0x3800 ∧
    frecpxBits 16 0x0000 = 0x7800 ∧
    frecpxBits 16 0x8000 = 0xF800 ∧
    frecpxBits 16 0x7C00 = 0x0000 ∧
    frecpxBits 16 0xFC00 = 0x8000 ∧
    frecpxBits 16 0x7E00 = 0x7E00 ∧
    frecpxBits 16 0x7C01 = 0x7E01 ∧
    frecpxBits 16 0x0400 = 0x7800 ∧
    frecpxBits 16 0x0001 = 0x7800 ∧
    frecpxBits 32 0x3F800000 = 0x40000000 ∧
    frecpxBits 32 0x40000000 = 0x3F800000 ∧
    frecpxBits 32 0x3F000000 = 0x40800000 ∧
    frecpxBits 32 0x40400000 = 0x3F800000 ∧
    frecpxBits 32 0xBF800000 = 0xC0000000 ∧
    frecpxBits 32 0x40800000 = 0x3F000000 ∧
    frecpxBits 32 0x3FC00000 = 0x40000000 ∧
    frecpxBits 32 0x3E800000 = 0x41000000 ∧
    frecpxBits 32 0x00000000 = 0x7F000000 ∧
    frecpxBits 32 0x80000000 = 0xFF000000 ∧
    frecpxBits 32 0x7F800000 = 0x00000000 ∧
    frecpxBits 32 0xFF800000 = 0x80000000 ∧
    frecpxBits 32 0x7FC00000 = 0x7FC00000 ∧
    frecpxBits 32 0x7F800001 = 0x7FC00001 ∧
    frecpxBits 32 0x00800000 = 0x7F000000 ∧
    frecpxBits 32 0x00400000 = 0x7F000000 ∧
    frecpxBits 64 0x3FF0000000000000 = 0x4000000000000000 ∧
    frecpxBits 64 0x4000000000000000 = 0x3FF0000000000000 ∧
    frecpxBits 64 0x3FE0000000000000 = 0x4010000000000000 ∧
    frecpxBits 64 0x3FD0000000000000 = 0x4020000000000000 ∧
    frecpxBits 64 0x7FF8000000000000 = 0x7FF8000000000000 ∧
    frecpxBits 64 0x0010000000000000 = 0x7FE0000000000000 := by
  decide +kernel

def sveFrecpxSrcS : ZReg :=
  (((ZReg.zero.setLane 32 0 0x3F800000).setLane 32 1 0x40000000)
    |>.setLane 32 2 0x3F000000).setLane 32 3 0x40400000

def sveFrecpxDstS : ZReg :=
  (((ZReg.zero.setLane 32 0 0x11111111).setLane 32 1 0x22222222)
    |>.setLane 32 2 0x33333333).setLane 32 3 0x44444444

theorem sve_frecpx_vector_semantics :
    let p := svePtrueMask 31 8 128
    let r := sveFrecpxZ 32 128 p sveFrecpxDstS sveFrecpxSrcS
    let q := svePtrueMask 2 32 128
    let rp := sveFrecpxZ 32 128 q sveFrecpxDstS sveFrecpxSrcS
    r.getLane 32 0 = 0x40000000 ∧ r.getLane 32 1 = 0x3F800000 ∧
    r.getLane 32 2 = 0x40800000 ∧ r.getLane 32 3 = 0x3F800000 ∧
    rp.getLane 32 0 = 0x40000000 ∧ rp.getLane 32 1 = 0x3F800000 ∧
    rp.getLane 32 2 = 0x33333333 ∧ rp.getLane 32 3 = 0x44444444 := by
  native_decide

theorem sve_frecpx_vector_vl256_semantics :
    let src := ((ZReg.zero.setLane 32 0 0x3F800000)
      |>.setLane 32 7 0x40800000)
    let r := sveFrecpxZ 32 256 (svePtrueMask 31 8 256) ZReg.zero src
    r.getLane 32 0 = 0x40000000 ∧ r.getLane 32 1 = 0x7F000000 ∧
    r.getLane 32 7 = 0x3F000000 := by
  native_decide
