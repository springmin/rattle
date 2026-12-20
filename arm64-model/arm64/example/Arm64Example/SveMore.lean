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
    encode (.vFp (.misc (.smeZaMem true 32 false 0 (x 12) 0 0 (x 0)))) = 0xE09F0000 := by
  decide +kernel

theorem sme_st1w_za_encodes :
    encode (.vFp (.misc (.smeZaMem false 32 false 0 (x 12) 0 0 (x 0)))) = 0xE0BF0000 := by
  decide +kernel

theorem sme_ld1b_za_encodes :
    encode (.vFp (.misc (.smeZaMem true 8 false 0 (x 12) 0 0 (x 0)))) = 0xE01F0000 := by
  decide +kernel

theorem sme_ld1d_za_encodes :
    encode (.vFp (.misc (.smeZaMem true 64 false 0 (x 12) 0 0 (x 0)))) = 0xE0DF0000 := by
  decide +kernel

theorem sme_ld1w_za_full_encodes :
    encode (.vFp (.misc (.smeZaMem true 32 true 3 (x 13) 3 5 (x 7)))) = 0xE09FB4EF := by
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
    decode? (encode (.vFp (.misc (.smeZaMem true 32 true 3 (x 13) 3 5 (x 7))))) =
      some (.vFp (.misc (.smeZaMem true 32 true 3 (x 13) 3 5 (x 7)))) := by
  decide +kernel

theorem sme_st1d_za_roundtrip :
    decode? (encode (.vFp (.misc (.smeZaMem false 64 false 7 (x 15) 1 2 (x 3))))) =
      some (.vFp (.misc (.smeZaMem false 64 false 7 (x 15) 1 2 (x 3)))) := by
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
    encode (.vFp (.misc (.smeZtMem true (x 0)))) = 0xE11F8000 := by
  decide +kernel

theorem sme_zt0_store_encodes :
    encode (.vFp (.misc (.smeZtMem false (x 7)))) = 0xE13F80E0 := by
  decide +kernel

theorem sme_movaz_roundtrip :
    decode? (encode (.vFp (.misc (.smeMovaz 32 true 1 (x 15) 1 (x 1))))) =
      some (.vFp (.misc (.smeMovaz 32 true 1 (x 15) 1 (x 1)))) := by
  decide +kernel

theorem sme_zt0_load_roundtrip :
    decode? (encode (.vFp (.misc (.smeZtMem true (x 7))))) =
      some (.vFp (.misc (.smeZtMem true (x 7)))) := by
  decide +kernel

theorem sme_zt0_store_roundtrip :
    decode? (encode (.vFp (.misc (.smeZtMem false (x 5))))) =
      some (.vFp (.misc (.smeZtMem false (x 5)))) := by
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
    encode (.vFp (.misc (.smeMopa true true 8 0 0 0 (x 0) (x 0)))) = 0xA0800000 := by
  decide +kernel

theorem sme_umopa_encodes :
    encode (.vFp (.misc (.smeMopa false false 8 0 0 0 (x 0) (x 0)))) = 0xA1A00000 := by
  decide +kernel

theorem sme_sumopa_encodes :
    encode (.vFp (.misc (.smeMopa true false 8 0 0 0 (x 0) (x 0)))) = 0xA0A00000 := by
  decide +kernel

theorem sme_usmopa_encodes :
    encode (.vFp (.misc (.smeMopa false true 8 0 0 0 (x 0) (x 0)))) = 0xA1800000 := by
  decide +kernel

theorem sme_smopa_full_encodes :
    encode (.vFp (.misc (.smeMopa true true 8 1 2 3 (x 4) (x 5)))) = 0xA0856881 := by
  decide +kernel

theorem sme_smopa_h_encodes :
    encode (.vFp (.misc (.smeMopa true true 16 0 2 2 (x 6) (x 7)))) = 0xA08748C8 := by
  decide +kernel

theorem sme_smopa_roundtrip :
    decode? (encode (.vFp (.misc (.smeMopa true true 8 1 2 3 (x 4) (x 5))))) =
      some (.vFp (.misc (.smeMopa true true 8 1 2 3 (x 4) (x 5)))) := by
  decide +kernel

theorem sme_umopa_roundtrip :
    decode? (encode (.vFp (.misc (.smeMopa false false 16 0 1 2 (x 7) (x 8))))) =
      some (.vFp (.misc (.smeMopa false false 16 0 1 2 (x 7) (x 8)))) := by
  decide +kernel

theorem sme_sumopa_roundtrip :
    decode? (encode (.vFp (.misc (.smeMopa true false 8 3 4 5 (x 6) (x 7))))) =
      some (.vFp (.misc (.smeMopa true false 8 3 4 5 (x 6) (x 7)))) := by
  decide +kernel

theorem sme_usmopa_roundtrip :
    decode? (encode (.vFp (.misc (.smeMopa false true 8 2 1 0 (x 3) (x 4))))) =
      some (.vFp (.misc (.smeMopa false true 8 2 1 0 (x 3) (x 4)))) := by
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
    encode (.vFp (.misc (.memRegOffset 32 true (x 8) (x 20) (x 8) 6 true))) =
      0xB868DA88 := by
  decide +kernel

theorem ldrb_w_uxtw_encodes :
    encode (.vFp (.misc (.memRegOffset 8 true (x 12) (x 21) (x 9) 2 false))) =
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
    decode? (encode (.vFp (.misc (.memRegOffset 32 true (x 8) (x 20) (x 8) 6 true)))) =
      some (.vFp (.misc (.memRegOffset 32 true (x 8) (x 20) (x 8) 6 true))) := by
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
    encode (.vFp (.misc (.sveSel 32 3 (x 5) (x 10) (x 20)))) = 0x05B4CD45 := by
  decide +kernel

theorem sve_cntp_b_encodes :
    encode (.vFp (.misc (.sveCntp 8 (x 5) 3 10))) = 0x25208D45 := by
  decide +kernel

theorem sve_cntp_s_encodes :
    encode (.vFp (.misc (.sveCntp 32 (x 5) 3 10))) = 0x25A08D45 := by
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
    decode? (encode (.vFp (.misc (.sveSel 8 5 (x 1) (x 2) (x 3))))) =
      some (.vFp (.misc (.sveSel 8 5 (x 1) (x 2) (x 3)))) := by
  decide +kernel

theorem sve_cntp_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveCntp 64 (x 7) 4 9)))) =
      some (.vFp (.misc (.sveCntp 64 (x 7) 4 9))) := by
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
  let s1 := match exec s0 (.vFp (.misc (.svePtrue 8 31 3))) with | .running s => s | _ => s0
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
