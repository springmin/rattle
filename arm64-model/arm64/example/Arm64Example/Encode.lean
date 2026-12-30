-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-- Encoding checks against llvm-mc output for the Phase 1/3 A64 subset. -/
theorem adr_encodes : encode (.adr (x 0) 8) = 0x10000040 := by decide +kernel
theorem adrp_encodes : encode (.adrp (x 1) 1) = 0xB0000001 := by decide +kernel
theorem ldr_lit_encodes : encode (.ldrLiteral64 (x 2) 4) = 0x58000082 := by decide +kernel
theorem movn_encodes : encode (.movn (x 0) 5 1) = 0x92A000A0 := by decide +kernel
theorem stp_encodes :
    encode (.stp64 .offset (x 29) (x 30) sp 0x7E) = 0xA93F7BFD := by decide +kernel
theorem stp_pre_encodes :
    encode (.stp64Pre (x 29) (x 30) sp 0x7E) = 0xA9BF7BFD := by decide +kernel
theorem ldp_post_encodes :
    encode (.ldp64Post (x 29) (x 30) sp 2) = 0xA8C17BFD := by decide +kernel
theorem ldp_encodes :
    encode (.ldp64 .offset (x 29) (x 30) sp 2) = 0xA9417BFD := by decide +kernel
theorem ldur_encodes : encode (.ldur64 (x 0) (x 1) 0x1F8) = 0xF85F8020 := by decide +kernel
theorem stur_encodes : encode (.stur64 (x 0) (x 1) 0x1F8) = 0xF81F8020 := by decide +kernel
theorem ldrb_encodes : encode (.ldrb (x 0) (x 1) 3) = 0x39400C20 := by decide +kernel
theorem strb_encodes : encode (.strb (x 0) (x 1) 3) = 0x39000C20 := by decide +kernel
theorem br_encodes : encode (.br (x 2)) = 0xD61F0040 := by decide +kernel
theorem blr_encodes : encode (.blr (x 3)) = 0xD63F0060 := by decide +kernel
theorem and_encodes :
    encode (.andReg (x 0) (x 1) (x 2) .lsl 0) = 0x8A020020 := by decide +kernel
theorem orr_encodes :
    encode (.orrReg (x 0) (x 1) (x 2) .lsl 0) = 0xAA020020 := by decide +kernel
theorem eor_encodes :
    encode (.eorReg (x 0) (x 1) (x 2) .lsl 0) = 0xCA020020 := by decide +kernel
theorem ands_encodes :
    encode (.andsReg (x 0) (x 1) (x 2) .lsl 0) = 0xEA020020 := by decide +kernel
theorem madd_encodes :
    encode (.madd (x 0) (x 1) (x 2) (x 3)) = 0x9B020C20 := by decide +kernel
theorem mul_encodes :
    encode (.madd (x 0) (x 1) (x 2) (xzr)) = 0x9B027C20 := by decide +kernel
theorem csel_encodes :
    encode (.csel (x 0) (x 1) (x 2) .eq) = 0x9A820020 := by decide +kernel
theorem csinc_encodes :
    encode (.csinc (x 0) (x 1) (x 2) .ne) = 0x9A821420 := by decide +kernel
theorem csinv_encodes :
    encode (.csinv (x 0) (x 1) (x 2) .lt) = 0xDA82B020 := by decide +kernel
theorem csneg_encodes :
    encode (.csneg (x 0) (x 1) (x 2) .gt) = 0xDA82C420 := by decide +kernel
theorem cset_encodes :
    encode (.csinc (x 0) xzr xzr .eq) = 0x9A9F07E0 := by decide +kernel
theorem adds_imm_encodes :
    encode (.addsImm (x 0) (x 1) 3 false) = 0xB1000C20 := by decide +kernel
theorem subs_imm_encodes :
    encode (.subsImm (x 0) (x 1) 3 false) = 0xF1000C20 := by decide +kernel
theorem adds_reg_encodes :
    encode (.addsReg (x 0) (x 1) (x 2) 0) = 0xAB020020 := by decide +kernel
theorem subs_reg_encodes :
    encode (.subsReg (x 0) (x 1) (x 2) 0) = 0xEB020020 := by decide +kernel

theorem adr_roundtrip : decode? (encode (.adr (x 0) 8)) = some (.adr (x 0) 8) := by
  decide +kernel
theorem adrp_roundtrip : decode? (encode (.adrp (x 1) 1)) = some (.adrp (x 1) 1) := by
  decide +kernel
theorem stp_roundtrip :
    decode? (encode (.stp64 .offset (x 29) (x 30) sp 0x7E)) = some (.stp64 .offset (x 29) (x 30) sp 0x7E) := by
  decide +kernel
theorem ldp_roundtrip :
    decode? (encode (.ldp64 .offset (x 29) (x 30) sp 2)) = some (.ldp64 .offset (x 29) (x 30) sp 2) := by
  decide +kernel
theorem csel_roundtrip :
    decode? (encode (.csel (x 0) (x 1) (x 2) .eq)) = some (.csel (x 0) (x 1) (x 2) .eq) := by
  decide +kernel
theorem csinv_roundtrip :
    decode? (encode (.csinv (x 0) (x 1) (x 2) .lt)) = some (.csinv (x 0) (x 1) (x 2) .lt) := by
  decide +kernel
theorem and_roundtrip :
    decode? (encode (.andReg (x 0) (x 1) (x 2) .lsl 0)) =
      some (.andReg (x 0) (x 1) (x 2) .lsl 0) := by decide +kernel
theorem madd_roundtrip :
    decode? (encode (.madd (x 0) (x 1) (x 2) (x 3))) =
      some (.madd (x 0) (x 1) (x 2) (x 3)) := by decide +kernel

theorem lsl_imm_encodes : encode (.ubfm (x 0) (x 1) 61 60) = 0xD37DF020 := by decide +kernel
theorem lsr_imm_encodes : encode (.ubfm (x 0) (x 1) 3 63) = 0xD343FC20 := by decide +kernel
theorem asr_imm_encodes : encode (.sbfm (x 0) (x 1) 3 63) = 0x9343FC20 := by decide +kernel
theorem ubfx_encodes : encode (.ubfm (x 0) (x 1) 4 11) = 0xD3442C20 := by decide +kernel
theorem sbfx_encodes : encode (.sbfm (x 0) (x 1) 4 11) = 0x93442C20 := by decide +kernel
theorem udiv_encodes : encode (.udiv (x 0) (x 1) (x 2)) = 0x9AC20820 := by decide +kernel
theorem sdiv_encodes : encode (.sdiv (x 0) (x 1) (x 2)) = 0x9AC20C20 := by decide +kernel
theorem lslv_encodes : encode (.lslv (x 0) (x 1) (x 2)) = 0x9AC22020 := by decide +kernel
theorem lsrv_encodes : encode (.lsrv (x 0) (x 1) (x 2)) = 0x9AC22420 := by decide +kernel
theorem asrv_encodes : encode (.asrv (x 0) (x 1) (x 2)) = 0x9AC22820 := by decide +kernel
theorem rorv_encodes : encode (.rorv (x 0) (x 1) (x 2)) = 0x9AC22C20 := by decide +kernel
theorem clz_encodes : encode (.clz (x 0) (x 1)) = 0xDAC01020 := by decide +kernel
theorem rbit_encodes : encode (.rbit (x 0) (x 1)) = 0xDAC00020 := by decide +kernel
theorem rev16_encodes : encode (.rev16 (x 0) (x 1)) = 0xDAC00420 := by decide +kernel
theorem rev32_encodes : encode (.rev32 (x 0) (x 1)) = 0xDAC00820 := by decide +kernel
theorem rev_encodes : encode (.rev (x 0) (x 1)) = 0xDAC00C20 := by decide +kernel
theorem eret_encodes : encode .eret = 0xD69F03E0 := by decide +kernel
theorem and_imm_encodes : encode (.andImm (x 0) (x 1) 1 0 7) = 0x92401C20 := by decide +kernel
theorem orr_imm_encodes : encode (.orrImm (x 0) (x 1) 0 8 39) = 0xB2089C20 := by decide +kernel
theorem eor_imm_encodes : encode (.eorImm (x 0) (x 1) 0 0 51) = 0xD200CC20 := by decide +kernel
theorem ands_imm_encodes : encode (.andsImm (x 0) (x 1) 1 60 59) = 0xF27CEC20 := by decide +kernel
theorem lsl_imm_roundtrip : decode? (encode (.ubfm (x 0) (x 1) 61 60)) = some (.ubfm (x 0) (x 1) 61 60) := by decide +kernel
theorem udiv_roundtrip : decode? (encode (.udiv (x 0) (x 1) (x 2))) = some (.udiv (x 0) (x 1) (x 2)) := by decide +kernel
theorem clz_roundtrip : decode? (encode (.clz (x 0) (x 1))) = some (.clz (x 0) (x 1)) := by decide +kernel
theorem and_imm_roundtrip : decode? (encode (.andImm (x 0) (x 1) 1 0 7)) = some (.andImm (x 0) (x 1) 1 0 7) := by decide +kernel

theorem fadd_encodes : encode (.fadd (x 0) (x 1) (x 2)) = 0x1E622820 := by decide +kernel
theorem fsub_encodes : encode (.fsub (x 0) (x 1) (x 2)) = 0x1E623820 := by decide +kernel
theorem fmul_encodes : encode (.fmul (x 0) (x 1) (x 2)) = 0x1E620820 := by decide +kernel
theorem fdiv_encodes : encode (.fdiv (x 0) (x 1) (x 2)) = 0x1E621820 := by decide +kernel
theorem fcmp_encodes : encode (.fcmp (x 1) (x 2)) = 0x1E622020 := by decide +kernel
theorem fcmp_zero_encodes : encode (.fcmpZero (x 1)) = 0x1E602028 := by decide +kernel
theorem fmov_gpr_fp_encodes : encode (.fmovGprToFp (x 0) (x 1)) = 0x9E670020 := by decide +kernel
theorem fmov_fp_gpr_encodes : encode (.fmovFpToGpr (x 1) (x 0)) = 0x9E660001 := by decide +kernel
theorem scvtf_encodes : encode (.scvtf (x 0) (x 1)) = 0x9E620020 := by decide +kernel
theorem fcvtzs_encodes : encode (.fcvtzs (x 0) (x 1)) = 0x9E780020 := by decide +kernel
theorem vadd16b_encodes : encode (.vadd16b (x 0) (x 1) (x 2)) = 0x4E228420 := by decide +kernel
theorem veor_encodes : encode (.veor (x 0) (x 1) (x 2)) = 0x6E221C20 := by decide +kernel
theorem vorr_encodes : encode (.vorr (x 0) (x 1) (x 2)) = 0x4EA21C20 := by decide +kernel

theorem fabs_encodes : encode (.fabs (x 0) (x 1)) = 0x1E60C020 := by decide +kernel
theorem fneg_encodes : encode (.fneg (x 0) (x 1)) = 0x1E614020 := by decide +kernel
theorem fsqrt_encodes : encode (.fsqrt (x 0) (x 1)) = 0x1E61C020 := by decide +kernel
theorem fmax_encodes : encode (.fmax (x 0) (x 1) (x 2)) = 0x1E624820 := by decide +kernel
theorem fmin_encodes : encode (.fmin (x 0) (x 1) (x 2)) = 0x1E625820 := by decide +kernel
theorem fmaxnm_encodes : encode (.fmaxnm (x 0) (x 1) (x 2)) = 0x1E626820 := by decide +kernel
theorem fminnm_encodes : encode (.fminnm (x 0) (x 1) (x 2)) = 0x1E627820 := by decide +kernel
theorem fmadd_encodes : encode (.fmadd (x 0) (x 1) (x 2) (x 3)) = 0x1F420C20 := by decide +kernel
theorem fmsub_encodes : encode (.fmsub (x 0) (x 1) (x 2) (x 3)) = 0x1F428C20 := by decide +kernel
theorem vsub16b_encodes : encode (.vsub16b (x 0) (x 1) (x 2)) = 0x6E228420 := by decide +kernel
theorem vand16b_encodes : encode (.vand16b (x 0) (x 1) (x 2)) = 0x4E221C20 := by decide +kernel
theorem vbic16b_encodes : encode (.vbic16b (x 0) (x 1) (x 2)) = 0x4E621C20 := by decide +kernel
theorem bic_encodes : encode (.bicReg (x 0) (x 1) (x 2) .lsl 0) = 0x8A220020 := by decide +kernel
theorem orn_encodes : encode (.ornReg (x 0) (x 1) (x 2) .lsl 0) = 0xAA220020 := by decide +kernel
theorem eon_encodes : encode (.eonReg (x 0) (x 1) (x 2) .lsl 0) = 0xCA220020 := by decide +kernel
theorem bics_encodes : encode (.bicsReg (x 0) (x 1) (x 2) .lsl 0) = 0xEA220020 := by decide +kernel

theorem umulh_encodes : encode (.umulh (x 0) (x 0) (x 0)) = 0x9BC07C00 := by decide +kernel
theorem smulh_encodes : encode (.smulh (x 0) (x 0) (x 0)) = 0x9B407C00 := by decide +kernel
theorem madd32_encodes : encode (.madd32 (x 0) (x 0) (x 0) (x 0)) = 0x1B000000 := by decide +kernel
theorem msub32_encodes : encode (.msub32 (x 0) (x 0) (x 0) (x 0)) = 0x1B008000 := by decide +kernel
theorem msub_encodes : encode (.msub (x 0) (x 0) (x 0) (x 0)) = 0x9B008000 := by decide +kernel
theorem extr_encodes : encode (.extr (x 8) (x 8) (x 10) 1) = 0x93CA0508 := by decide +kernel
theorem ldrsw_encodes : encode (.ldrsw (x 0) (x 1) 0) = 0xB9800020 := by decide +kernel
theorem ldrsh64_encodes : encode (.ldrsh64 (x 0) (x 1) 0) = 0x79800020 := by decide +kernel
theorem ldrsb64_encodes : encode (.ldrsb64 (x 0) (x 1) 0) = 0x39800020 := by decide +kernel

theorem movzW_encodes : encode (.movzW (x 0) 98 0) = 0x52800C40 := by decide +kernel
theorem movkW_encodes : encode (.movkW (x 0) 98 1) = 0x72A00C40 := by decide +kernel
theorem movnW_encodes : encode (.movnW (x 0) 0 0) = 0x12800000 := by decide +kernel
theorem ldrQ_encodes : encode (.ldrQ (x 0) (x 1) 0) = 0x3DC00020 := by decide +kernel
theorem strQ_encodes : encode (.strQ (x 0) (x 1) 1) = 0x3D800420 := by decide +kernel

theorem mrs_ttbr0_encodes : encode (.mrs (x 0) .ttbr0El1) = 0xD5382000 := by decide +kernel
theorem mrs_ttbr0_x1_encodes : encode (.mrs (x 1) .ttbr0El1) = 0xD5382001 := by decide +kernel
theorem msr_ttbr0_encodes : encode (.msr .ttbr0El1 (x 0)) = 0xD5182000 := by decide +kernel
theorem msr_sctlr_x5_encodes : encode (.msr .sctlrEl1 (x 5)) = 0xD5181005 := by decide +kernel
theorem mrs_cntpct_encodes : encode (.mrs (x 0) .cntpctEl0) = 0xD53BE020 := by decide +kernel

theorem faddS_encodes : encode (.faddS (x 0) (x 1) (x 2)) = 0x1E222820 := by decide +kernel
theorem fsubS_encodes : encode (.fsubS (x 0) (x 1) (x 2)) = 0x1E223820 := by decide +kernel
theorem fmulS_encodes : encode (.fmulS (x 0) (x 1) (x 2)) = 0x1E220820 := by decide +kernel
theorem fdivS_encodes : encode (.fdivS (x 0) (x 1) (x 2)) = 0x1E221820 := by decide +kernel
theorem fabsS_encodes : encode (.fabsS (x 0) (x 1)) = 0x1E20C020 := by decide +kernel
theorem fnegS_encodes : encode (.fnegS (x 0) (x 1)) = 0x1E214020 := by decide +kernel
theorem fsqrtS_encodes : encode (.fsqrtS (x 0) (x 1)) = 0x1E21C020 := by decide +kernel
theorem scvtfS_encodes : encode (.scvtfS (x 0) (x 1)) = 0x9E220020 := by decide +kernel
theorem fcvtzsS_encodes : encode (.fcvtzsS (x 0) (x 1)) = 0x9E380020 := by decide +kernel
theorem fcvtsd_encodes : encode (.fcvtsd (x 0) (x 1)) = 0x1E22C020 := by decide +kernel
theorem fcvtds_encodes : encode (.fcvtds (x 0) (x 1)) = 0x1E624020 := by decide +kernel
theorem fnmsubS_encodes : encode (.fnmsubS (x 0) (x 2) (x 0) (x 1)) = 0x1F208440 := by decide +kernel

theorem frintn_encodes : encode (.frintN (x 0) (x 1)) = 0x1E644020 := by decide +kernel
theorem frintp_encodes : encode (.frintP (x 0) (x 1)) = 0x1E64C020 := by decide +kernel
theorem frintm_encodes : encode (.frintM (x 0) (x 1)) = 0x1E654020 := by decide +kernel
theorem frintz_encodes : encode (.frintZ (x 0) (x 1)) = 0x1E65C020 := by decide +kernel
theorem frinta_encodes : encode (.frintA (x 0) (x 1)) = 0x1E664020 := by decide +kernel
theorem frintx_encodes : encode (.frintX (x 0) (x 1)) = 0x1E674020 := by decide +kernel
theorem frinti_encodes : encode (.frintI (x 0) (x 1)) = 0x1E67C020 := by decide +kernel
theorem fcvtns_encodes : encode (.fcvtns (x 0) (x 1)) = 0x9E600020 := by decide +kernel
theorem fcvtps_encodes : encode (.fcvtps (x 0) (x 1)) = 0x9E680020 := by decide +kernel
theorem fcvtms_encodes : encode (.fcvtms (x 0) (x 1)) = 0x9E700020 := by decide +kernel
theorem fcvtas_encodes : encode (.fcvtas (x 0) (x 1)) = 0x9E640020 := by decide +kernel

theorem vadd8b_encodes : encode (.vadd8b (x 0) (x 1) (x 2)) = 0x0E228420 := by decide +kernel
theorem vsub8b_encodes : encode (.vsub8b (x 0) (x 1) (x 2)) = 0x2E228420 := by decide +kernel
theorem vadd4s_encodes : encode (.vadd4s (x 0) (x 1) (x 2)) = 0x4EA28420 := by decide +kernel
theorem vsub4s_encodes : encode (.vsub4s (x 0) (x 1) (x 2)) = 0x6EA28420 := by decide +kernel
theorem vmul4s_encodes : encode (.vmul4s (x 0) (x 1) (x 2)) = 0x4EA29C20 := by decide +kernel
theorem vadd2d_encodes : encode (.vadd2d (x 0) (x 1) (x 2)) = 0x4EE28420 := by decide +kernel
theorem vsub2d_encodes : encode (.vsub2d (x 0) (x 1) (x 2)) = 0x6EE28420 := by decide +kernel
theorem vdup16b_encodes : encode (.vdup16b (x 0) (x 1)) = 0x4E010C20 := by decide +kernel
theorem vdup4s_encodes : encode (.vdup4s (x 0) (x 1)) = 0x4E040C20 := by decide +kernel
theorem ldrD_encodes : encode (.ldrD (x 0) (x 1) 0) = 0xFD400020 := by decide +kernel
theorem strD_encodes : encode (.strD (x 0) (x 1) 1) = 0xFD000420 := by decide +kernel
theorem ldrS_encodes : encode (.ldrS (x 0) (x 1) 0) = 0xBD400020 := by decide +kernel
theorem strS_encodes : encode (.strS (x 0) (x 1) 1) = 0xBD000420 := by decide +kernel

theorem ldpQ_encodes : encode (.ldpQ (x 0) (x 1) (x 2) 0x7F) = 0xAD7F8440 := by decide +kernel
theorem stpQ_encodes : encode (.stpQ (x 0) (x 1) (x 2) 0x7F) = 0xAD3F8440 := by decide +kernel
theorem vzero16b_encodes : encode (.vzero16b (x 0)) = 0x4F00E400 := by decide +kernel
theorem vzero2d_encodes : encode (.vzero2d (x 0)) = 0x6F00E400 := by decide +kernel

theorem addWReg_encodes : encode (.addWReg (x 0) (x 1) (x 2) 0) = 0x0B020020 := by decide +kernel
theorem subWReg_encodes : encode (.subWReg (x 0) (x 1) (x 2) 0) = 0x4B020020 := by decide +kernel
theorem movWReg_encodes : encode (.movWReg (x 0) (x 1)) = 0x2A0103E0 := by decide +kernel
theorem cmpWImm_encodes : encode (.cmpWImm (x 1) 1 false) = 0x7100043F := by decide +kernel
theorem andWReg_encodes : encode (.andWReg (x 0) (x 1) (x 2) .lsl 0) = 0x0A020020 := by decide +kernel
theorem orrWReg_encodes : encode (.orrWReg (x 0) (x 1) (x 2) .lsl 0) = 0x2A020020 := by decide +kernel
theorem eorWReg_encodes : encode (.eorWReg (x 0) (x 1) (x 2) .lsl 0) = 0x4A020020 := by decide +kernel
theorem andsWReg_encodes : encode (.andsWReg (x 0) (x 1) (x 2) .lsl 0) = 0x6A020020 := by decide +kernel

theorem ldr64Post_encodes : encode (.ldr64Post (x 0) (x 1) 8) = 0xF8408420 := by decide +kernel
theorem ldr64Pre_encodes : encode (.ldr64Pre (x 0) (x 1) 8) = 0xF8408C20 := by decide +kernel
theorem str64Post_encodes : encode (.str64Post (x 0) (x 1) 8) = 0xF8008420 := by decide +kernel
theorem str64Pre_encodes : encode (.str64Pre (x 0) (x 1) 8) = 0xF8008C20 := by decide +kernel
theorem ldr32Post_encodes : encode (.ldr32Post (x 0) (x 1) 4) = 0xB8404420 := by decide +kernel
theorem str32Post_encodes : encode (.str32Post (x 0) (x 1) 4) = 0xB8004420 := by decide +kernel
theorem ldr64Reg_encodes : encode (.ldr64Reg (x 0) (x 1) (x 2)) = 0xF8626820 := by decide +kernel
theorem str64Reg_encodes : encode (.str64Reg (x 0) (x 1) (x 2)) = 0xF8226820 := by decide +kernel

theorem ldar64_encodes : encode (.ldar64 (x 0) (x 0)) = 0xC8DFFC00 := by decide +kernel
theorem stlr64_encodes : encode (.stlr64 (x 0) (x 0)) = 0xC89FFC00 := by decide +kernel
theorem ldxr64_encodes : encode (.ldxr64 (x 0) (x 0)) = 0xC85F7C00 := by decide +kernel
theorem stxr64_encodes : encode (.stxr64 (x 1) (x 2) (x 3)) = 0xC8017C62 := by decide +kernel
theorem ldadd64_encodes : encode (.ldadd64 (x 1) (x 2) (x 3)) = 0xF8210062 := by decide +kernel
theorem cas64_encodes : encode (.cas64 (x 1) (x 2) (x 3)) = 0xC8A17C62 := by decide +kernel
theorem ldar32_encodes : encode (.ldar32 (x 0) (x 0)) = 0x88DFFC00 := by decide +kernel
theorem ldadd32_encodes : encode (.ldadd32 (x 1) (x 2) (x 3)) = 0xB8210062 := by decide +kernel

theorem addpD_encodes : encode (.addpD (x 0) (x 0)) = 0x5EF1B800 := by decide +kernel
theorem saddw2d_encodes : encode (.saddw2d (x 0) (x 0) (x 4)) = 0x0EA41000 := by decide +kernel
theorem saddw2dHigh_encodes : encode (.saddw2dHigh (x 1) (x 1) (x 4)) = 0x4EA41021 := by decide +kernel
theorem ldrswPost_encodes : encode (.ldrswPost (x 10) (x 12) 4) = 0xB880458A := by decide +kernel

theorem lslW_encodes : encode (.ubfmW (x 0) (x 1) 29 28) = 0x531D7020 := by decide +kernel
theorem lsrW_encodes : encode (.ubfmW (x 0) (x 1) 3 31) = 0x53037C20 := by decide +kernel
theorem asrW_encodes : encode (.sbfmW (x 0) (x 1) 3 31) = 0x13037C20 := by decide +kernel
theorem ubfxW_encodes : encode (.ubfmW (x 0) (x 1) 4 11) = 0x53042C20 := by decide +kernel
theorem extrW_encodes : encode (.extrW (x 0) (x 1) (x 2) 5) = 0x13821420 := by decide +kernel
theorem bicW_encodes : encode (.bicWReg (x 0) (x 1) (x 2) .lsl 0) = 0x0A220020 := by decide +kernel
theorem ornW_encodes : encode (.ornWReg (x 0) (x 1) (x 2) .lsl 0) = 0x2A220020 := by decide +kernel
theorem eonW_encodes : encode (.eonWReg (x 0) (x 1) (x 2) .lsl 0) = 0x4A220020 := by decide +kernel
theorem bicsW_encodes : encode (.bicsWReg (x 0) (x 1) (x 2) .lsl 0) = 0x6A220020 := by decide +kernel

theorem fmaxS_encodes : encode (.fminmaxS .fmax (x 0) (x 1) (x 2)) = 0x1E224820 := by decide +kernel
theorem fminS_encodes : encode (.fminmaxS .fmin (x 0) (x 1) (x 2)) = 0x1E225820 := by decide +kernel
theorem fmaxnmS_encodes : encode (.fminmaxS .fmaxnm (x 0) (x 1) (x 2)) = 0x1E226820 := by decide +kernel
theorem fminnmS_encodes : encode (.fminmaxS .fminnm (x 0) (x 1) (x 2)) = 0x1E227820 := by decide +kernel
theorem fmovGprToS_encodes : encode (.fmovGprToS (x 0) (x 1)) = 0x1E270020 := by decide +kernel
theorem fmovSToGpr_encodes : encode (.fmovSToGpr (x 0) (x 1)) = 0x1E260020 := by decide +kernel
theorem frintNS_encodes : encode (.frintS .n (x 0) (x 1)) = 0x1E244020 := by decide +kernel
theorem frintPS_encodes : encode (.frintS .p (x 0) (x 1)) = 0x1E24C020 := by decide +kernel
theorem frintMS_encodes : encode (.frintS .m (x 0) (x 1)) = 0x1E254020 := by decide +kernel
theorem frintZS_encodes : encode (.frintS .z (x 0) (x 1)) = 0x1E25C020 := by decide +kernel
theorem frintAS_encodes : encode (.frintS .a (x 0) (x 1)) = 0x1E264020 := by decide +kernel
theorem fcvtnsS_encodes : encode (.fcvtIntS .ns (x 0) (x 1)) = 0x9E200020 := by decide +kernel
theorem fcvtpsS_encodes : encode (.fcvtIntS .ps (x 0) (x 1)) = 0x9E280020 := by decide +kernel
theorem fcvtmsS_encodes : encode (.fcvtIntS .ms (x 0) (x 1)) = 0x9E300020 := by decide +kernel
theorem fcvtasS_encodes : encode (.fcvtIntS .as (x 0) (x 1)) = 0x9E240020 := by decide +kernel

theorem smax4s_encodes : encode (.vMinMax .s4 .smax (x 0) (x 1) (x 2)) = 0x4EA26420 := by decide +kernel
theorem umin4s_encodes : encode (.vMinMax .s4 .umin (x 0) (x 1) (x 2)) = 0x6EA26C20 := by decide +kernel
theorem cmeq4s_encodes : encode (.vCmp .s4 .cmeq (x 0) (x 1) (x 2)) = 0x6EA28C20 := by decide +kernel
theorem cmhi4s_encodes : encode (.vCmp .s4 .cmhi (x 0) (x 1) (x 2)) = 0x6EA23420 := by decide +kernel
theorem cmeq16b_encodes : encode (.vCmp .b16 .cmeq (x 0) (x 1) (x 2)) = 0x6E228C20 := by decide +kernel
theorem mla4s_encodes : encode (.vMla .s4 false (x 0) (x 1) (x 2)) = 0x4EA29420 := by decide +kernel
theorem mls4s_encodes : encode (.vMla .s4 true (x 0) (x 1) (x 2)) = 0x6EA29420 := by decide +kernel
theorem shl4s3_encodes : encode (.vShiftImm .s4 .shl 3 (x 0) (x 1)) = 0x4F235420 := by decide +kernel
theorem ushr4s3_encodes : encode (.vShiftImm .s4 .ushr 3 (x 0) (x 1)) = 0x6F3D0420 := by decide +kernel
theorem sshr4s3_encodes : encode (.vShiftImm .s4 .sshr 3 (x 0) (x 1)) = 0x4F3D0420 := by decide +kernel
theorem shl16b2_encodes : encode (.vShiftImm .b16 .shl 2 (x 0) (x 1)) = 0x4F0A5420 := by decide +kernel
theorem ushr16b2_encodes : encode (.vShiftImm .b16 .ushr 2 (x 0) (x 1)) = 0x6F0E0420 := by decide +kernel
theorem not16b_encodes : encode (.vUnary .b16 .not (x 0) (x 1)) = 0x6E205820 := by decide +kernel
theorem abs4s_encodes : encode (.vUnary .s4 .abs (x 0) (x 1)) = 0x4EA0B820 := by decide +kernel
theorem neg4s_encodes : encode (.vUnary .s4 .neg (x 0) (x 1)) = 0x6EA0B820 := by decide +kernel
theorem add8h_encodes : encode (.vAddSize .h8 (x 0) (x 1) (x 2)) = 0x4E628420 := by decide +kernel
theorem mul8h_encodes : encode (.vMulSize .h8 (x 0) (x 1) (x 2)) = 0x4E629C20 := by decide +kernel

theorem smax4s_roundtrip :
    decode? (encode (.vMinMax .s4 .smax (x 0) (x 1) (x 2))) =
      some (.vMinMax .s4 .smax (x 0) (x 1) (x 2)) := by decide +kernel
theorem cmeq4s_roundtrip :
    decode? (encode (.vCmp .s4 .cmeq (x 0) (x 1) (x 2))) =
      some (.vCmp .s4 .cmeq (x 0) (x 1) (x 2)) := by decide +kernel
theorem mla4s_roundtrip :
    decode? (encode (.vMla .s4 false (x 0) (x 1) (x 2))) =
      some (.vMla .s4 false (x 0) (x 1) (x 2)) := by decide +kernel
theorem shl4s3_roundtrip :
    decode? (encode (.vShiftImm .s4 .shl 3 (x 0) (x 1))) =
      some (.vShiftImm .s4 .shl 3 (x 0) (x 1)) := by decide +kernel
theorem ushr4s3_roundtrip :
    decode? (encode (.vShiftImm .s4 .ushr 3 (x 0) (x 1))) =
      some (.vShiftImm .s4 .ushr 3 (x 0) (x 1)) := by decide +kernel
theorem sshr4s3_roundtrip :
    decode? (encode (.vShiftImm .s4 .sshr 3 (x 0) (x 1))) =
      some (.vShiftImm .s4 .sshr 3 (x 0) (x 1)) := by decide +kernel
theorem abs4s_roundtrip :
    decode? (encode (.vUnary .s4 .abs (x 0) (x 1))) =
      some (.vUnary .s4 .abs (x 0) (x 1)) := by decide +kernel
theorem not16b_roundtrip :
    decode? (encode (.vUnary .b16 .not (x 0) (x 1))) =
      some (.vUnary .b16 .not (x 0) (x 1)) := by decide +kernel
theorem add8h_roundtrip :
    decode? (encode (.vAddSize .h8 (x 0) (x 1) (x 2))) =
      some (.vAddSize .h8 (x 0) (x 1) (x 2)) := by decide +kernel

theorem movi4s3_encodes : encode (.vMovi .s4 3 0 (x 0)) = 0x4F000460 := by decide +kernel
theorem movi16bAB_encodes : encode (.vMovi .b16 0xAB 0 (x 0)) = 0x4F05E560 := by decide +kernel
theorem movi8h12_encodes : encode (.vMovi .h8 0x12 0 (x 0)) = 0x4F008640 := by decide +kernel
theorem movi8h_hi_encodes : encode (.vMovi .h8 0xAB 8 (x 0)) = 0x4F05A560 := by decide +kernel
theorem movi2d_encodes : encode (.vMovi .d2 0x55 0 (x 0)) = 0x6F02E6A0 := by decide +kernel
theorem ssra4s2_encodes : encode (.vShiftImm .s4 .ssra 2 (x 4) (x 2)) = 0x4F3E1444 := by decide +kernel
theorem usra4s2_encodes : encode (.vShiftImm .s4 .usra 2 (x 4) (x 2)) = 0x6F3E1444 := by decide +kernel
theorem srsra4s2_encodes : encode (.vShiftImm .s4 .srsra 2 (x 4) (x 2)) = 0x4F3E3444 := by decide +kernel
theorem ursra4s2_encodes : encode (.vShiftImm .s4 .ursra 2 (x 4) (x 2)) = 0x6F3E3444 := by decide +kernel
theorem movi4s3_roundtrip :
    decode? (encode (.vMovi .s4 3 0 (x 0))) = some (.vMovi .s4 3 0 (x 0)) := by decide +kernel
theorem movi16bAB_roundtrip :
    decode? (encode (.vMovi .b16 0xAB 0 (x 0))) = some (.vMovi .b16 0xAB 0 (x 0)) := by decide +kernel
theorem movi8h_hi_roundtrip :
    decode? (encode (.vMovi .h8 0xAB 8 (x 0))) = some (.vMovi .h8 0xAB 8 (x 0)) := by decide +kernel
theorem movi2d_roundtrip :
    decode? (encode (.vMovi .d2 0x55 0 (x 0))) = some (.vMovi .d2 0x55 0 (x 0)) := by decide +kernel
theorem ssra4s2_roundtrip :
    decode? (encode (.vShiftImm .s4 .ssra 2 (x 4) (x 2))) =
      some (.vShiftImm .s4 .ssra 2 (x 4) (x 2)) := by decide +kernel
theorem ursra4s2_roundtrip :
    decode? (encode (.vShiftImm .s4 .ursra 2 (x 4) (x 2))) =
      some (.vShiftImm .s4 .ursra 2 (x 4) (x 2)) := by decide +kernel

theorem fadd4s_encodes : encode (.vFp (.bin .s4 .fadd (x 0) (x 1) (x 2))) = 0x4E22D420 := by decide +kernel
theorem fsub4s_encodes : encode (.vFp (.bin .s4 .fsub (x 0) (x 1) (x 2))) = 0x4EA2D420 := by decide +kernel
theorem fmul4s_encodes : encode (.vFp (.bin .s4 .fmul (x 0) (x 1) (x 2))) = 0x6E22DC20 := by decide +kernel
theorem fdiv4s_encodes : encode (.vFp (.bin .s4 .fdiv (x 0) (x 1) (x 2))) = 0x6E22FC20 := by decide +kernel
theorem fmax4s_encodes : encode (.vFp (.bin .s4 .fmax (x 0) (x 1) (x 2))) = 0x4E22F420 := by decide +kernel
theorem fmin4s_encodes : encode (.vFp (.bin .s4 .fmin (x 0) (x 1) (x 2))) = 0x4EA2F420 := by decide +kernel
theorem fmaxnm4s_encodes : encode (.vFp (.bin .s4 .fmaxnm (x 0) (x 1) (x 2))) = 0x4E22C420 := by decide +kernel
theorem fminnm4s_encodes : encode (.vFp (.bin .s4 .fminnm (x 0) (x 1) (x 2))) = 0x4EA2C420 := by decide +kernel
theorem fadd2d_encodes : encode (.vFp (.bin .d2 .fadd (x 0) (x 1) (x 2))) = 0x4E62D420 := by decide +kernel
theorem fabs4s_encodes : encode (.vFp (.unary .s4 .fabs (x 0) (x 1))) = 0x4EA0F820 := by decide +kernel
theorem fneg4s_encodes : encode (.vFp (.unary .s4 .fneg (x 0) (x 1))) = 0x6EA0F820 := by decide +kernel
theorem fsqrt4s_encodes : encode (.vFp (.unary .s4 .fsqrt (x 0) (x 1))) = 0x6EA1F820 := by decide +kernel
theorem fmla4s_encodes : encode (.vFp (.mla .s4 false (x 0) (x 1) (x 2))) = 0x4E22CC20 := by decide +kernel
theorem fmls4s_encodes : encode (.vFp (.mla .s4 true (x 0) (x 1) (x 2))) = 0x4EA2CC20 := by decide +kernel
theorem scvtf4s_encodes : encode (.vFp (.cvt .s4 .scvtf (x 0) (x 1))) = 0x4E21D820 := by decide +kernel
theorem ucvtf4s_encodes : encode (.vFp (.cvt .s4 .ucvtf (x 0) (x 1))) = 0x6E21D820 := by decide +kernel
theorem fcvtzs4s_encodes : encode (.vFp (.cvt .s4 .fcvtzs (x 0) (x 1))) = 0x4EA1B820 := by decide +kernel
theorem fcvtzu4s_encodes : encode (.vFp (.cvt .s4 .fcvtzu (x 0) (x 1))) = 0x6EA1B820 := by decide +kernel
theorem frintn4s_encodes : encode (.vFp (.rint .s4 .n (x 0) (x 1))) = 0x4E218820 := by decide +kernel
theorem frintp4s_encodes : encode (.vFp (.rint .s4 .p (x 0) (x 1))) = 0x4EA18820 := by decide +kernel
theorem frinta2d_encodes : encode (.vFp (.rint .d2 .a (x 0) (x 1))) = 0x6E618820 := by decide +kernel
theorem fcvtns4s_encodes : encode (.vFp (.cvtInt .s4 .ns (x 0) (x 1))) = 0x4E21A820 := by decide +kernel
theorem fcvtps4s_encodes : encode (.vFp (.cvtInt .s4 .ps (x 0) (x 1))) = 0x4EA1A820 := by decide +kernel
theorem fcvtms4s_encodes : encode (.vFp (.cvtInt .s4 .ms (x 0) (x 1))) = 0x4E21B820 := by decide +kernel
theorem fcvtas4s_encodes : encode (.vFp (.cvtInt .s4 .as (x 0) (x 1))) = 0x4E21C820 := by decide +kernel
theorem fcvtns2d_encodes : encode (.vFp (.cvtInt .d2 .ns (x 0) (x 1))) = 0x4E61A820 := by decide +kernel
theorem fcmeq4s_encodes : encode (.vFp (.cmp .s4 .fcmeq (x 0) (x 1) (x 2))) = 0x4E22E420 := by decide +kernel
theorem fcmgt4s_encodes : encode (.vFp (.cmp .s4 .fcmgt (x 0) (x 1) (x 2))) = 0x6EA2E420 := by decide +kernel
theorem fcmge4s_encodes : encode (.vFp (.cmp .s4 .fcmge (x 0) (x 1) (x 2))) = 0x6E22E420 := by decide +kernel
theorem facgt4s_encodes : encode (.vFp (.cmp .s4 .facgt (x 0) (x 1) (x 2))) = 0x6EA2EC20 := by decide +kernel
theorem fcmeq2d_encodes : encode (.vFp (.cmp .d2 .fcmeq (x 0) (x 1) (x 2))) = 0x4E62E420 := by decide +kernel

theorem fadd4s_roundtrip :
    decode? (encode (.vFp (.bin .s4 .fadd (x 0) (x 1) (x 2)))) =
      some (.vFp (.bin .s4 .fadd (x 0) (x 1) (x 2))) := by decide +kernel
theorem fsub2d_roundtrip :
    decode? (encode (.vFp (.bin .d2 .fsub (x 0) (x 1) (x 2)))) =
      some (.vFp (.bin .d2 .fsub (x 0) (x 1) (x 2))) := by decide +kernel
theorem fmla4s_roundtrip :
    decode? (encode (.vFp (.mla .s4 false (x 0) (x 1) (x 2)))) =
      some (.vFp (.mla .s4 false (x 0) (x 1) (x 2))) := by decide +kernel
theorem fabs2d_roundtrip :
    decode? (encode (.vFp (.unary .d2 .fabs (x 0) (x 1)))) =
      some (.vFp (.unary .d2 .fabs (x 0) (x 1))) := by decide +kernel
theorem fsqrt4s_roundtrip :
    decode? (encode (.vFp (.unary .s4 .fsqrt (x 0) (x 1)))) =
      some (.vFp (.unary .s4 .fsqrt (x 0) (x 1))) := by decide +kernel
theorem scvtf2d_roundtrip :
    decode? (encode (.vFp (.cvt .d2 .scvtf (x 0) (x 1)))) =
      some (.vFp (.cvt .d2 .scvtf (x 0) (x 1))) := by decide +kernel
theorem fcvtzs4s_roundtrip :
    decode? (encode (.vFp (.cvt .s4 .fcvtzs (x 0) (x 1)))) =
      some (.vFp (.cvt .s4 .fcvtzs (x 0) (x 1))) := by decide +kernel
theorem frintp4s_roundtrip :
    decode? (encode (.vFp (.rint .s4 .p (x 0) (x 1)))) =
      some (.vFp (.rint .s4 .p (x 0) (x 1))) := by decide +kernel
theorem fcvtas2d_roundtrip :
    decode? (encode (.vFp (.cvtInt .d2 .as (x 0) (x 1)))) =
      some (.vFp (.cvtInt .d2 .as (x 0) (x 1))) := by decide +kernel
theorem fcmgt4s_roundtrip :
    decode? (encode (.vFp (.cmp .s4 .fcmgt (x 0) (x 1) (x 2)))) =
      some (.vFp (.cmp .s4 .fcmgt (x 0) (x 1) (x 2))) := by decide +kernel

theorem bsl_encodes : encode (.vFp (.misc (.bitSelect .bsl (x 0) (x 1) (x 2)))) = 0x6E621C20 := by decide +kernel
theorem bit_encodes : encode (.vFp (.misc (.bitSelect .bit (x 0) (x 1) (x 2)))) = 0x6EA21C20 := by decide +kernel
theorem bif_encodes : encode (.vFp (.misc (.bitSelect .bif (x 0) (x 1) (x 2)))) = 0x6EE21C20 := by decide +kernel
theorem dupLane_s0_encodes : encode (.vFp (.misc (.dupLane .s4 0 (x 0) (x 1)))) = 0x4E040420 := by decide +kernel
theorem dupLane_s1_encodes : encode (.vFp (.misc (.dupLane .s4 1 (x 0) (x 1)))) = 0x4E0C0420 := by decide +kernel
theorem dupLane_d0_encodes : encode (.vFp (.misc (.dupLane .d2 0 (x 0) (x 1)))) = 0x4E080420 := by decide +kernel
theorem dupLane_b5_encodes : encode (.vFp (.misc (.dupLane .b16 5 (x 0) (x 1)))) = 0x4E0B0420 := by decide +kernel
theorem fmovVecImm_s4_encodes : encode (.vFp (.misc (.fmovVecImm .s4 0x78 (x 0)))) = 0x4F03F700 := by decide +kernel
theorem fmovVecImm_d2_encodes : encode (.vFp (.misc (.fmovVecImm .d2 0x78 (x 0)))) = 0x6F03F700 := by decide +kernel
theorem fmovVecImm_s2_encodes : encode (.vFp (.misc (.fmovVecImm .s2 0x50 (x 0)))) = 0x0F02F600 := by decide +kernel
theorem fmovScalarImm_s_encodes : encode (.vFp (.misc (.fmovScalarImm false 0x78 (x 0)))) = 0x1E2F1000 := by decide +kernel
theorem fmovScalarImm_d_encodes : encode (.vFp (.misc (.fmovScalarImm true 0x78 (x 0)))) = 0x1E6F1000 := by decide +kernel
theorem fcsel_s_encodes : encode (.vFp (.misc (.fcsel false (x 0) (x 1) (x 2) .mi))) = 0x1E224C20 := by decide +kernel
theorem fcsel_d_encodes : encode (.vFp (.misc (.fcsel true (x 0) (x 1) (x 2) .gt))) = 0x1E62CC20 := by decide +kernel
theorem fcvtIntW_zs_s_encodes : encode (.vFp (.misc (.fcvtIntW .zs false (x 0) (x 1)))) = 0x1E380020 := by decide +kernel
theorem fcvtIntW_zs_d_encodes : encode (.vFp (.misc (.fcvtIntW .zs true (x 0) (x 1)))) = 0x1E780020 := by decide +kernel
theorem fcvtIntW_ns_s_encodes : encode (.vFp (.misc (.fcvtIntW .ns false (x 0) (x 1)))) = 0x1E200020 := by decide +kernel
theorem fcvtIntW_ns_d_encodes : encode (.vFp (.misc (.fcvtIntW .ns true (x 0) (x 1)))) = 0x1E600020 := by decide +kernel
theorem fcvtIntW_zu_s_encodes : encode (.vFp (.misc (.fcvtIntW .zu false (x 0) (x 1)))) = 0x1E390020 := by decide +kernel
theorem fcvtIntW_as_s_encodes : encode (.vFp (.misc (.fcvtIntW .as false (x 0) (x 1)))) = 0x1E240020 := by decide +kernel

theorem bsl_roundtrip :
    decode? (encode (.vFp (.misc (.bitSelect .bsl (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.bitSelect .bsl (x 0) (x 1) (x 2)))) := by decide +kernel
theorem bit_roundtrip :
    decode? (encode (.vFp (.misc (.bitSelect .bit (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.bitSelect .bit (x 0) (x 1) (x 2)))) := by decide +kernel
theorem dupLane_s1_roundtrip :
    decode? (encode (.vFp (.misc (.dupLane .s4 1 (x 0) (x 1))))) =
      some (.vFp (.misc (.dupLane .s4 1 (x 0) (x 1)))) := by decide +kernel
theorem fmovVecImm_s4_roundtrip :
    decode? (encode (.vFp (.misc (.fmovVecImm .s4 0x78 (x 0))))) =
      some (.vFp (.misc (.fmovVecImm .s4 0x78 (x 0)))) := by decide +kernel
theorem fmovVecImm_d2_roundtrip :
    decode? (encode (.vFp (.misc (.fmovVecImm .d2 0x78 (x 0))))) =
      some (.vFp (.misc (.fmovVecImm .d2 0x78 (x 0)))) := by decide +kernel
theorem fmovScalarImm_s_roundtrip :
    decode? (encode (.vFp (.misc (.fmovScalarImm false 0x78 (x 0))))) =
      some (.vFp (.misc (.fmovScalarImm false 0x78 (x 0)))) := by decide +kernel
theorem fmovScalarImm_d_roundtrip :
    decode? (encode (.vFp (.misc (.fmovScalarImm true 0x78 (x 0))))) =
      some (.vFp (.misc (.fmovScalarImm true 0x78 (x 0)))) := by decide +kernel
theorem fcsel_s_roundtrip :
    decode? (encode (.vFp (.misc (.fcsel false (x 0) (x 1) (x 2) .mi)))) =
      some (.vFp (.misc (.fcsel false (x 0) (x 1) (x 2) .mi))) := by decide +kernel
theorem fcvtIntW_zs_s_roundtrip :
    decode? (encode (.vFp (.misc (.fcvtIntW .zs false (x 0) (x 1))))) =
      some (.vFp (.misc (.fcvtIntW .zs false (x 0) (x 1)))) := by decide +kernel
theorem fcvtIntW_ns_d_roundtrip :
    decode? (encode (.vFp (.misc (.fcvtIntW .ns true (x 0) (x 1))))) =
      some (.vFp (.misc (.fcvtIntW .ns true (x 0) (x 1)))) := by decide +kernel

theorem addv_s4_encodes : encode (.vFp (.misc (.reduce .addv .s4 (x 0) (x 1)))) = 0x4EB1B820 := by decide +kernel
theorem addv_h8_encodes : encode (.vFp (.misc (.reduce .addv .h8 (x 0) (x 1)))) = 0x4E71B820 := by decide +kernel
theorem addv_b16_encodes : encode (.vFp (.misc (.reduce .addv .b16 (x 0) (x 1)))) = 0x4E31B820 := by decide +kernel
theorem addv_h4_encodes : encode (.vFp (.misc (.reduce .addv .h4 (x 0) (x 1)))) = 0x0E71B820 := by decide +kernel
theorem addv_b8_encodes : encode (.vFp (.misc (.reduce .addv .b8 (x 0) (x 1)))) = 0x0E31B820 := by decide +kernel
theorem smaxv_s4_encodes : encode (.vFp (.misc (.reduce .smaxv .s4 (x 0) (x 1)))) = 0x4EB0A820 := by decide +kernel
theorem sminv_s4_encodes : encode (.vFp (.misc (.reduce .sminv .s4 (x 0) (x 1)))) = 0x4EB1A820 := by decide +kernel
theorem umaxv_s4_encodes : encode (.vFp (.misc (.reduce .umaxv .s4 (x 0) (x 1)))) = 0x6EB0A820 := by decide +kernel
theorem uminv_s4_encodes : encode (.vFp (.misc (.reduce .uminv .s4 (x 0) (x 1)))) = 0x6EB1A820 := by decide +kernel
theorem fmaxv_s4_encodes : encode (.vFp (.misc (.reduce .fmaxv .s4 (x 0) (x 1)))) = 0x6E30F820 := by decide +kernel
theorem fminv_s4_encodes : encode (.vFp (.misc (.reduce .fminv .s4 (x 0) (x 1)))) = 0x6EB0F820 := by decide +kernel
theorem fmaxnmv_s4_encodes : encode (.vFp (.misc (.reduce .fmaxnmv .s4 (x 0) (x 1)))) = 0x6E30C820 := by decide +kernel
theorem fminnmv_s4_encodes : encode (.vFp (.misc (.reduce .fminnmv .s4 (x 0) (x 1)))) = 0x6EB0C820 := by decide +kernel

theorem addv_s4_roundtrip :
    decode? (encode (.vFp (.misc (.reduce .addv .s4 (x 0) (x 1))))) =
      some (.vFp (.misc (.reduce .addv .s4 (x 0) (x 1)))) := by decide +kernel
theorem addv_h8_roundtrip :
    decode? (encode (.vFp (.misc (.reduce .addv .h8 (x 0) (x 1))))) =
      some (.vFp (.misc (.reduce .addv .h8 (x 0) (x 1)))) := by decide +kernel
theorem addv_b8_roundtrip :
    decode? (encode (.vFp (.misc (.reduce .addv .b8 (x 0) (x 1))))) =
      some (.vFp (.misc (.reduce .addv .b8 (x 0) (x 1)))) := by decide +kernel
theorem smaxv_s4_roundtrip :
    decode? (encode (.vFp (.misc (.reduce .smaxv .s4 (x 0) (x 1))))) =
      some (.vFp (.misc (.reduce .smaxv .s4 (x 0) (x 1)))) := by decide +kernel
theorem uminv_s4_roundtrip :
    decode? (encode (.vFp (.misc (.reduce .uminv .s4 (x 0) (x 1))))) =
      some (.vFp (.misc (.reduce .uminv .s4 (x 0) (x 1)))) := by decide +kernel
theorem fmaxv_s4_roundtrip :
    decode? (encode (.vFp (.misc (.reduce .fmaxv .s4 (x 0) (x 1))))) =
      some (.vFp (.misc (.reduce .fmaxv .s4 (x 0) (x 1)))) := by decide +kernel
theorem fminnmv_s4_roundtrip :
    decode? (encode (.vFp (.misc (.reduce .fminnmv .s4 (x 0) (x 1))))) =
      some (.vFp (.misc (.reduce .fminnmv .s4 (x 0) (x 1)))) := by decide +kernel

theorem cselW_encodes : encode (.vFp (.misc (.condSelW .csel (x 0) (x 1) (x 2) .gt))) = 0x1A82C020 := by decide +kernel
theorem csincW_encodes : encode (.vFp (.misc (.condSelW .csinc (x 0) (x 1) (x 2) .eq))) = 0x1A820420 := by decide +kernel
theorem csinvW_encodes : encode (.vFp (.misc (.condSelW .csinv (x 0) (x 1) (x 2) .lt))) = 0x5A82B020 := by decide +kernel
theorem csnegW_encodes : encode (.vFp (.misc (.condSelW .csneg (x 0) (x 1) (x 2) .ne))) = 0x5A821420 := by decide +kernel
theorem moviScalarD_zero_encodes : encode (.vFp (.misc (.moviScalarD 0 (x 0)))) = 0x2F00E400 := by decide +kernel
theorem moviScalarD_pattern_encodes : encode (.vFp (.misc (.moviScalarD 0x55 (x 0)))) = 0x2F02E6A0 := by decide +kernel
theorem ldurS_encodes : encode (.vFp (.misc (.fpLoad false .unscaled (x 0) (x 1) 0x1FC))) = 0xBC5FC020 := by decide +kernel
theorem sturS_encodes : encode (.vFp (.misc (.fpStore false .unscaled (x 0) (x 1) 0x1FC))) = 0xBC1FC020 := by decide +kernel
theorem ldurD_encodes : encode (.vFp (.misc (.fpLoad true .unscaled (x 0) (x 1) 0x1FC))) = 0xFC5FC020 := by decide +kernel
theorem sturD_encodes : encode (.vFp (.misc (.fpStore true .unscaled (x 0) (x 1) 0x1FC))) = 0xFC1FC020 := by decide +kernel
theorem ldrS_post_encodes : encode (.vFp (.misc (.fpLoad false .post (x 0) (x 1) 8))) = 0xBC408420 := by decide +kernel
theorem strS_post_encodes : encode (.vFp (.misc (.fpStore false .post (x 0) (x 1) 8))) = 0xBC008420 := by decide +kernel
theorem ldrD_post_encodes : encode (.vFp (.misc (.fpLoad true .post (x 0) (x 1) 8))) = 0xFC408420 := by decide +kernel
theorem strD_post_encodes : encode (.vFp (.misc (.fpStore true .post (x 0) (x 1) 8))) = 0xFC008420 := by decide +kernel
theorem ldrS_pre_encodes : encode (.vFp (.misc (.fpLoad false .pre (x 0) (x 1) 8))) = 0xBC408C20 := by decide +kernel
theorem strS_pre_encodes : encode (.vFp (.misc (.fpStore false .pre (x 0) (x 1) 8))) = 0xBC008C20 := by decide +kernel
theorem ldrD_pre_encodes : encode (.vFp (.misc (.fpLoad true .pre (x 0) (x 1) 8))) = 0xFC408C20 := by decide +kernel
theorem strD_pre_encodes : encode (.vFp (.misc (.fpStore true .pre (x 0) (x 1) 8))) = 0xFC008C20 := by decide +kernel

theorem cselW_roundtrip :
    decode? (encode (.vFp (.misc (.condSelW .csel (x 0) (x 1) (x 2) .gt)))) =
      some (.vFp (.misc (.condSelW .csel (x 0) (x 1) (x 2) .gt))) := by decide +kernel
theorem csinvW_roundtrip :
    decode? (encode (.vFp (.misc (.condSelW .csinv (x 0) (x 1) (x 2) .lt)))) =
      some (.vFp (.misc (.condSelW .csinv (x 0) (x 1) (x 2) .lt))) := by decide +kernel
theorem moviScalarD_roundtrip :
    decode? (encode (.vFp (.misc (.moviScalarD 0x55 (x 0))))) =
      some (.vFp (.misc (.moviScalarD 0x55 (x 0)))) := by decide +kernel
theorem ldurS_roundtrip :
    decode? (encode (.vFp (.misc (.fpLoad false .unscaled (x 0) (x 1) 0x1FC)))) =
      some (.vFp (.misc (.fpLoad false .unscaled (x 0) (x 1) 0x1FC))) := by decide +kernel
theorem ldurD_roundtrip :
    decode? (encode (.vFp (.misc (.fpLoad true .unscaled (x 0) (x 1) 0x1FC)))) =
      some (.vFp (.misc (.fpLoad true .unscaled (x 0) (x 1) 0x1FC))) := by decide +kernel
theorem ldrS_post_roundtrip :
    decode? (encode (.vFp (.misc (.fpLoad false .post (x 0) (x 1) 8)))) =
      some (.vFp (.misc (.fpLoad false .post (x 0) (x 1) 8))) := by decide +kernel
theorem strD_pre_roundtrip :
    decode? (encode (.vFp (.misc (.fpStore true .pre (x 0) (x 1) 8)))) =
      some (.vFp (.misc (.fpStore true .pre (x 0) (x 1) 8))) := by decide +kernel

theorem addp_b16_encodes : encode (.vFp (.misc (.addp .b16 (x 0) (x 1) (x 2)))) = 0x4E22BC20 := by decide +kernel
theorem addp_b8_encodes : encode (.vFp (.misc (.addp .b8 (x 0) (x 1) (x 2)))) = 0x0E22BC20 := by decide +kernel
theorem addp_h8_encodes : encode (.vFp (.misc (.addp .h8 (x 0) (x 1) (x 2)))) = 0x4E62BC20 := by decide +kernel
theorem addp_h4_encodes : encode (.vFp (.misc (.addp .h4 (x 0) (x 1) (x 2)))) = 0x0E62BC20 := by decide +kernel
theorem addp_s4_encodes : encode (.vFp (.misc (.addp .s4 (x 0) (x 1) (x 2)))) = 0x4EA2BC20 := by decide +kernel
theorem addp_s2_encodes : encode (.vFp (.misc (.addp .s2 (x 0) (x 1) (x 2)))) = 0x0EA2BC20 := by decide +kernel
theorem addp_d2_encodes : encode (.vFp (.misc (.addp .d2 (x 0) (x 1) (x 2)))) = 0x4EE2BC20 := by decide +kernel
theorem faddp_s4_encodes : encode (.vFp (.misc (.faddp .s4 (x 0) (x 1) (x 2)))) = 0x6E22D420 := by decide +kernel
theorem faddp_s2_encodes : encode (.vFp (.misc (.faddp .s2 (x 0) (x 1) (x 2)))) = 0x2E22D420 := by decide +kernel
theorem faddp_d2_encodes : encode (.vFp (.misc (.faddp .d2 (x 0) (x 1) (x 2)))) = 0x6E62D420 := by decide +kernel
theorem ext_b16_encodes : encode (.vFp (.misc (.ext .b16 5 (x 0) (x 1) (x 2)))) = 0x6E022820 := by decide +kernel
theorem ext_b8_encodes : encode (.vFp (.misc (.ext .b8 3 (x 0) (x 1) (x 2)))) = 0x2E021820 := by decide +kernel

theorem addp_s4_roundtrip :
    decode? (encode (.vFp (.misc (.addp .s4 (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.addp .s4 (x 0) (x 1) (x 2)))) := by decide +kernel
theorem addp_b8_roundtrip :
    decode? (encode (.vFp (.misc (.addp .b8 (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.addp .b8 (x 0) (x 1) (x 2)))) := by decide +kernel
theorem addp_d2_roundtrip :
    decode? (encode (.vFp (.misc (.addp .d2 (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.addp .d2 (x 0) (x 1) (x 2)))) := by decide +kernel
theorem faddp_s4_roundtrip :
    decode? (encode (.vFp (.misc (.faddp .s4 (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.faddp .s4 (x 0) (x 1) (x 2)))) := by decide +kernel
theorem faddp_d2_roundtrip :
    decode? (encode (.vFp (.misc (.faddp .d2 (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.faddp .d2 (x 0) (x 1) (x 2)))) := by decide +kernel
theorem faddp_s2_roundtrip :
    decode? (encode (.vFp (.misc (.faddp .s2 (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.faddp .s2 (x 0) (x 1) (x 2)))) := by decide +kernel
theorem ext_b16_roundtrip :
    decode? (encode (.vFp (.misc (.ext .b16 5 (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.ext .b16 5 (x 0) (x 1) (x 2)))) := by decide +kernel
theorem ext_b8_roundtrip :
    decode? (encode (.vFp (.misc (.ext .b8 3 (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.ext .b8 3 (x 0) (x 1) (x 2)))) := by decide +kernel

theorem umov_b_encodes : encode (.vFp (.misc (.readLane false .b16 5 false (x 0) (x 1)))) = 0x0E0B3C20 := by decide +kernel
theorem umov_h_encodes : encode (.vFp (.misc (.readLane false .h8 3 false (x 0) (x 1)))) = 0x0E0E3C20 := by decide +kernel
theorem umov_s_encodes : encode (.vFp (.misc (.readLane false .s4 2 false (x 0) (x 1)))) = 0x0E143C20 := by decide +kernel
theorem umov_d_encodes : encode (.vFp (.misc (.readLane false .d2 1 true (x 0) (x 1)))) = 0x4E183C20 := by decide +kernel
theorem smov_w_b_encodes : encode (.vFp (.misc (.readLane true .b16 5 false (x 0) (x 1)))) = 0x0E0B2C20 := by decide +kernel
theorem smov_w_h_encodes : encode (.vFp (.misc (.readLane true .h8 3 false (x 0) (x 1)))) = 0x0E0E2C20 := by decide +kernel
theorem smov_x_b_encodes : encode (.vFp (.misc (.readLane true .b16 5 true (x 0) (x 1)))) = 0x4E0B2C20 := by decide +kernel
theorem smov_x_s_encodes : encode (.vFp (.misc (.readLane true .s4 2 true (x 0) (x 1)))) = 0x4E142C20 := by decide +kernel
theorem ins_gpr_b_encodes : encode (.vFp (.misc (.insLaneGpr .b16 5 (x 0) (x 1)))) = 0x4E0B1C20 := by decide +kernel
theorem ins_gpr_h_encodes : encode (.vFp (.misc (.insLaneGpr .h8 3 (x 0) (x 1)))) = 0x4E0E1C20 := by decide +kernel
theorem ins_gpr_s_encodes : encode (.vFp (.misc (.insLaneGpr .s4 2 (x 0) (x 1)))) = 0x4E141C20 := by decide +kernel
theorem ins_gpr_d_encodes : encode (.vFp (.misc (.insLaneGpr .d2 1 (x 0) (x 1)))) = 0x4E181C20 := by decide +kernel
theorem ins_vec_b_encodes : encode (.vFp (.misc (.insLaneVec .b16 5 2 (x 0) (x 1)))) = 0x6E0B1420 := by decide +kernel
theorem ins_vec_h_encodes : encode (.vFp (.misc (.insLaneVec .h8 3 1 (x 0) (x 1)))) = 0x6E0E1420 := by decide +kernel
theorem ins_vec_s_encodes : encode (.vFp (.misc (.insLaneVec .s4 2 3 (x 0) (x 1)))) = 0x6E146420 := by decide +kernel
theorem ins_vec_d_encodes : encode (.vFp (.misc (.insLaneVec .d2 0 1 (x 0) (x 1)))) = 0x6E084420 := by decide +kernel

theorem umov_b_roundtrip :
    decode? (encode (.vFp (.misc (.readLane false .b16 5 false (x 0) (x 1))))) =
      some (.vFp (.misc (.readLane false .b16 5 false (x 0) (x 1)))) := by decide +kernel
theorem umov_d_roundtrip :
    decode? (encode (.vFp (.misc (.readLane false .d2 1 true (x 0) (x 1))))) =
      some (.vFp (.misc (.readLane false .d2 1 true (x 0) (x 1)))) := by decide +kernel
theorem smov_x_s_roundtrip :
    decode? (encode (.vFp (.misc (.readLane true .s4 2 true (x 0) (x 1))))) =
      some (.vFp (.misc (.readLane true .s4 2 true (x 0) (x 1)))) := by decide +kernel
theorem ins_gpr_s_roundtrip :
    decode? (encode (.vFp (.misc (.insLaneGpr .s4 2 (x 0) (x 1))))) =
      some (.vFp (.misc (.insLaneGpr .s4 2 (x 0) (x 1)))) := by decide +kernel
theorem ins_vec_b_roundtrip :
    decode? (encode (.vFp (.misc (.insLaneVec .b16 5 2 (x 0) (x 1))))) =
      some (.vFp (.misc (.insLaneVec .b16 5 2 (x 0) (x 1)))) := by decide +kernel
theorem ins_vec_s_roundtrip :
    decode? (encode (.vFp (.misc (.insLaneVec .s4 2 3 (x 0) (x 1))))) =
      some (.vFp (.misc (.insLaneVec .s4 2 3 (x 0) (x 1)))) := by decide +kernel
theorem ins_vec_d_roundtrip :
    decode? (encode (.vFp (.misc (.insLaneVec .d2 0 1 (x 0) (x 1))))) =
      some (.vFp (.misc (.insLaneVec .d2 0 1 (x 0) (x 1)))) := by decide +kernel

theorem uzp1_s4_encodes : encode (.vFp (.misc (.perm .uzp1 .s4 (x 0) (x 1) (x 2)))) = 0x4E821820 := by decide +kernel
theorem uzp2_s4_encodes : encode (.vFp (.misc (.perm .uzp2 .s4 (x 0) (x 1) (x 2)))) = 0x4E825820 := by decide +kernel
theorem zip1_s4_encodes : encode (.vFp (.misc (.perm .zip1 .s4 (x 0) (x 1) (x 2)))) = 0x4E823820 := by decide +kernel
theorem zip2_s4_encodes : encode (.vFp (.misc (.perm .zip2 .s4 (x 0) (x 1) (x 2)))) = 0x4E827820 := by decide +kernel
theorem trn1_s4_encodes : encode (.vFp (.misc (.perm .trn1 .s4 (x 0) (x 1) (x 2)))) = 0x4E822820 := by decide +kernel
theorem trn2_s4_encodes : encode (.vFp (.misc (.perm .trn2 .s4 (x 0) (x 1) (x 2)))) = 0x4E826820 := by decide +kernel
theorem uzp1_b16_encodes : encode (.vFp (.misc (.perm .uzp1 .b16 (x 0) (x 1) (x 2)))) = 0x4E021820 := by decide +kernel
theorem fcvtl_encodes : encode (.vFp (.misc (.fcvtl false (x 0) (x 1)))) = 0x0E617820 := by decide +kernel
theorem fcvtl2_encodes : encode (.vFp (.misc (.fcvtl true (x 0) (x 1)))) = 0x4E617820 := by decide +kernel
theorem fcvtn_encodes : encode (.vFp (.misc (.fcvtn false (x 0) (x 1)))) = 0x0E616820 := by decide +kernel
theorem fcvtn2_encodes : encode (.vFp (.misc (.fcvtn true (x 0) (x 1)))) = 0x4E616820 := by decide +kernel
theorem sshll_encodes : encode (.vFp (.misc (.widenShift false false 32 0 (x 0) (x 1)))) = 0x0F20A420 := by decide +kernel
theorem sshll2_encodes : encode (.vFp (.misc (.widenShift false true 32 0 (x 0) (x 1)))) = 0x4F20A420 := by decide +kernel
theorem ushll_encodes : encode (.vFp (.misc (.widenShift true false 32 0 (x 0) (x 1)))) = 0x2F20A420 := by decide +kernel
theorem ushll2_encodes : encode (.vFp (.misc (.widenShift true true 32 0 (x 0) (x 1)))) = 0x6F20A420 := by decide +kernel
theorem simd_scvtf_s_encodes : encode (.vFp (.misc (.simdScalarCvt .scvtf false (x 0) (x 1)))) = 0x5E21D820 := by decide +kernel
theorem simd_ucvtf_s_encodes : encode (.vFp (.misc (.simdScalarCvt .ucvtf false (x 0) (x 1)))) = 0x7E21D820 := by decide +kernel
theorem simd_fcvtzs_s_encodes : encode (.vFp (.misc (.simdScalarCvt .fcvtzs false (x 0) (x 1)))) = 0x5EA1B820 := by decide +kernel
theorem simd_fcvtzu_s_encodes : encode (.vFp (.misc (.simdScalarCvt .fcvtzu false (x 0) (x 1)))) = 0x7EA1B820 := by decide +kernel
theorem simd_scvtf_d_encodes : encode (.vFp (.misc (.simdScalarCvt .scvtf true (x 0) (x 1)))) = 0x5E61D820 := by decide +kernel
theorem simd_fcvtzs_d_encodes : encode (.vFp (.misc (.simdScalarCvt .fcvtzs true (x 0) (x 1)))) = 0x5EE1B820 := by decide +kernel
theorem ldpQPost_encodes : encode (.vFp (.misc (.pairQLoad 128 .post (x 0) (x 1) (x 2) 2))) = 0xACC10440 := by decide +kernel
theorem stpQPost_encodes : encode (.vFp (.misc (.pairQStore 128 .post (x 0) (x 1) (x 2) 2))) = 0xAC810440 := by decide +kernel
theorem ldpQPre_encodes : encode (.vFp (.misc (.pairQLoad 128 .pre (x 0) (x 1) (x 2) 2))) = 0xADC10440 := by decide +kernel
theorem stpQPre_encodes : encode (.vFp (.misc (.pairQStore 128 .pre (x 0) (x 1) (x 2) 2))) = 0xAD810440 := by decide +kernel

theorem uzp1_s4_roundtrip :
    decode? (encode (.vFp (.misc (.perm .uzp1 .s4 (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.perm .uzp1 .s4 (x 0) (x 1) (x 2)))) := by decide +kernel
theorem trn2_s4_roundtrip :
    decode? (encode (.vFp (.misc (.perm .trn2 .s4 (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.perm .trn2 .s4 (x 0) (x 1) (x 2)))) := by decide +kernel
theorem fcvtl2_roundtrip :
    decode? (encode (.vFp (.misc (.fcvtl true (x 0) (x 1))))) =
      some (.vFp (.misc (.fcvtl true (x 0) (x 1)))) := by decide +kernel
theorem fcvtn2_roundtrip :
    decode? (encode (.vFp (.misc (.fcvtn true (x 0) (x 1))))) =
      some (.vFp (.misc (.fcvtn true (x 0) (x 1)))) := by decide +kernel
theorem sshll2_roundtrip :
    decode? (encode (.vFp (.misc (.widenShift false true 32 0 (x 0) (x 1))))) =
      some (.vFp (.misc (.widenShift false true 32 0 (x 0) (x 1)))) := by decide +kernel
theorem ushll_roundtrip :
    decode? (encode (.vFp (.misc (.widenShift true false 32 0 (x 0) (x 1))))) =
      some (.vFp (.misc (.widenShift true false 32 0 (x 0) (x 1)))) := by decide +kernel
theorem simd_scvtf_d_roundtrip :
    decode? (encode (.vFp (.misc (.simdScalarCvt .scvtf true (x 0) (x 1))))) =
      some (.vFp (.misc (.simdScalarCvt .scvtf true (x 0) (x 1)))) := by decide +kernel
theorem ldpQPost_roundtrip :
    decode? (encode (.vFp (.misc (.pairQLoad 128 .post (x 0) (x 1) (x 2) 2)))) =
      some (.vFp (.misc (.pairQLoad 128 .post (x 0) (x 1) (x 2) 2))) := by decide +kernel
theorem stpQPre_roundtrip :
    decode? (encode (.vFp (.misc (.pairQStore 128 .pre (x 0) (x 1) (x 2) 2)))) =
      some (.vFp (.misc (.pairQStore 128 .pre (x 0) (x 1) (x 2) 2))) := by decide +kernel

theorem scalarCvtW_scvtf_s_encodes : encode (.vFp (.misc (.scalarCvtW false false (x 0) (x 1)))) = 0x1E220020 := by decide +kernel
theorem scalarCvtW_ucvtf_s_encodes : encode (.vFp (.misc (.scalarCvtW true false (x 0) (x 1)))) = 0x1E230020 := by decide +kernel
theorem scalarCvtW_scvtf_d_encodes : encode (.vFp (.misc (.scalarCvtW false true (x 0) (x 1)))) = 0x1E620020 := by decide +kernel
theorem scalarCvtW_ucvtf_d_encodes : encode (.vFp (.misc (.scalarCvtW true true (x 0) (x 1)))) = 0x1E630020 := by decide +kernel
theorem scalarCvtW_scvtf_s_roundtrip :
    decode? (encode (.vFp (.misc (.scalarCvtW false false (x 0) (x 1))))) =
      some (.vFp (.misc (.scalarCvtW false false (x 0) (x 1)))) := by decide +kernel
theorem scalarCvtW_ucvtf_d_roundtrip :
    decode? (encode (.vFp (.misc (.scalarCvtW true true (x 0) (x 1))))) =
      some (.vFp (.misc (.scalarCvtW true true (x 0) (x 1)))) := by decide +kernel

theorem mrs_cntv_ctl_encodes : encode (.mrs (x 0) .cntvCtlEl0) = 0xD53BE320 := by decide +kernel
theorem msr_cntv_cval_encodes : encode (.msr .cntvCvalEl0 (x 0)) = 0xD51BE340 := by decide +kernel
theorem mrs_cntvct_encodes : encode (.mrs (x 0) .cntvctEl0) = 0xD53BE040 := by decide +kernel
theorem mrs_hcr_el2_encodes : encode (.mrs (x 0) .hcrEl2) = 0xD53C1100 := by decide +kernel
theorem msr_vttbr_el2_encodes : encode (.msr .vttbrEl2 (x 0)) = 0xD51C2100 := by decide +kernel
theorem msr_far_el2_encodes : encode (.msr .farEl2 (x 0)) = 0xD51C6000 := by decide +kernel
theorem mrs_vtimer_roundtrip :
    decode? (encode (.mrs (x 0) .cntvCtlEl0)) = some (.mrs (x 0) .cntvCtlEl0) := by
  decide +kernel
theorem msr_vttbr_roundtrip :
    decode? (encode (.msr .vttbrEl2 (x 0))) = some (.msr .vttbrEl2 (x 0)) := by
  decide +kernel
theorem msr_far_roundtrip :
    decode? (encode (.msr .farEl2 (x 0))) = some (.msr .farEl2 (x 0)) := by
  decide +kernel

theorem mrs_icc_iar1_encodes : encode (.mrs (x 0) .iccIar1El1) = 0xD538CC00 := by decide +kernel
theorem msr_icc_eoir1_encodes : encode (.msr .iccEoir1El1 (x 0)) = 0xD518CC20 := by decide +kernel
theorem mrs_icc_pmr_encodes : encode (.mrs (x 0) .iccPmrEl1) = 0xD5384600 := by decide +kernel
theorem mrs_icc_sre_encodes : encode (.mrs (x 0) .iccSreEl1) = 0xD538CCA0 := by decide +kernel
theorem mrs_icc_igrpen1_encodes : encode (.mrs (x 0) .iccIgrpen1El1) = 0xD538CCE0 := by decide +kernel
theorem mrs_tpidr_el0_encodes : encode (.mrs (x 0) .tpidrEl0) = 0xD53BD040 := by decide +kernel
theorem msr_tpidr_el1_encodes : encode (.msr .tpidrEl1 (x 0)) = 0xD518D080 := by decide +kernel
theorem mrs_cntkctl_encodes : encode (.mrs (x 0) .cntkctlEl1) = 0xD538E100 := by decide +kernel
theorem mrs_icc_iar1_roundtrip :
    decode? (encode (.mrs (x 0) .iccIar1El1)) = some (.mrs (x 0) .iccIar1El1) := by decide +kernel
theorem msr_icc_eoir1_roundtrip :
    decode? (encode (.msr .iccEoir1El1 (x 0))) = some (.msr .iccEoir1El1 (x 0)) := by decide +kernel
theorem msr_tpidr_el0_roundtrip :
    decode? (encode (.msr .tpidrEl0 (x 0))) = some (.msr .tpidrEl0 (x 0)) := by decide +kernel
theorem mrs_cntkctl_roundtrip :
    decode? (encode (.mrs (x 0) .cntkctlEl1)) = some (.mrs (x 0) .cntkctlEl1) := by decide +kernel

theorem tbz_encodes : encode (.vFp (.misc (.tbz false (x 0) 5 4))) = 0x36280080 := by decide +kernel
theorem tbnz_x40_encodes : encode (.vFp (.misc (.tbz true (x 0) 40 4))) = 0xB7400080 := by decide +kernel
theorem tbnz_x63_encodes : encode (.vFp (.misc (.tbz true (x 0) 63 4))) = 0xB7F80080 := by decide +kernel
theorem adc_x_encodes : encode (.vFp (.misc (.addCarry false false true (x 0) (x 1) (x 2)))) = 0x9A020020 := by decide +kernel
theorem adcs_x_encodes : encode (.vFp (.misc (.addCarry false true true (x 0) (x 1) (x 2)))) = 0xBA020020 := by decide +kernel
theorem sbc_x_encodes : encode (.vFp (.misc (.addCarry true false true (x 0) (x 1) (x 2)))) = 0xDA020020 := by decide +kernel
theorem sbcs_x_encodes : encode (.vFp (.misc (.addCarry true true true (x 0) (x 1) (x 2)))) = 0xFA020020 := by decide +kernel
theorem adc_w_encodes : encode (.vFp (.misc (.addCarry false false false (x 0) (x 1) (x 2)))) = 0x1A020020 := by decide +kernel
theorem sbcs_w_encodes : encode (.vFp (.misc (.addCarry true true false (x 0) (x 1) (x 2)))) = 0x7A020020 := by decide +kernel
theorem tbz_roundtrip :
    decode? (encode (.vFp (.misc (.tbz false (x 0) 5 4)))) =
      some (.vFp (.misc (.tbz false (x 0) 5 4))) := by decide +kernel
theorem tbnz_x63_roundtrip :
    decode? (encode (.vFp (.misc (.tbz true (x 0) 63 4)))) =
      some (.vFp (.misc (.tbz true (x 0) 63 4))) := by decide +kernel
theorem adcs_x_roundtrip :
    decode? (encode (.vFp (.misc (.addCarry false true true (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.addCarry false true true (x 0) (x 1) (x 2)))) := by decide +kernel
theorem sbcs_w_roundtrip :
    decode? (encode (.vFp (.misc (.addCarry true true false (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.addCarry true true false (x 0) (x 1) (x 2)))) := by decide +kernel

theorem clz_w_encodes : encode (.vFp (.misc (.bitsOp false .clz (x 0) (x 1)))) = 0x5AC01020 := by decide +kernel
theorem cls_w_encodes : encode (.vFp (.misc (.bitsOp false .cls (x 0) (x 1)))) = 0x5AC01420 := by decide +kernel
theorem cls_x_encodes : encode (.vFp (.misc (.bitsOp true .cls (x 0) (x 1)))) = 0xDAC01420 := by decide +kernel
theorem rbit_w_encodes : encode (.vFp (.misc (.bitsOp false .rbit (x 0) (x 1)))) = 0x5AC00020 := by decide +kernel
theorem rev16_w_encodes : encode (.vFp (.misc (.bitsOp false .rev16 (x 0) (x 1)))) = 0x5AC00420 := by decide +kernel
theorem rev_w_encodes : encode (.vFp (.misc (.bitsOp false .rev (x 0) (x 1)))) = 0x5AC00820 := by decide +kernel
theorem ldp32_offset_encodes : encode (.vFp (.misc (.ldp32 .offset (x 0) (x 1) (x 2) 2))) = 0x29410440 := by decide +kernel
theorem stp32_offset_encodes : encode (.vFp (.misc (.stp32 .offset (x 0) (x 1) (x 2) 2))) = 0x29010440 := by decide +kernel
theorem stp32_pre_neg_encodes : encode (.vFp (.misc (.stp32 .pre (x 0) (x 1) (x 2) 0x7F))) = 0x29BF8440 := by decide +kernel
theorem ldp32_post_encodes : encode (.vFp (.misc (.ldp32 .post (x 0) (x 1) (x 2) 2))) = 0x28C10440 := by decide +kernel
theorem ldursb_encodes : encode (.vFp (.misc (.ldurSigned 8 (x 0) (x 1) 0x1FF))) = 0x389FF020 := by decide +kernel
theorem ldursh_encodes : encode (.vFp (.misc (.ldurSigned 16 (x 0) (x 1) 0x1FE))) = 0x789FE020 := by decide +kernel
theorem ldursw_encodes : encode (.vFp (.misc (.ldurSigned 32 (x 0) (x 1) 0x1FC))) = 0xB89FC020 := by decide +kernel
theorem sturb_encodes : encode (.vFp (.misc (.sturSized 8 (x 0) (x 1) 0x1FF))) = 0x381FF020 := by decide +kernel
theorem sturh_encodes : encode (.vFp (.misc (.sturSized 16 (x 0) (x 1) 0x1FE))) = 0x781FE020 := by decide +kernel

theorem clz_w_roundtrip :
    decode? (encode (.vFp (.misc (.bitsOp false .clz (x 0) (x 1))))) =
      some (.vFp (.misc (.bitsOp false .clz (x 0) (x 1)))) := by decide +kernel
theorem cls_x_roundtrip :
    decode? (encode (.vFp (.misc (.bitsOp true .cls (x 0) (x 1))))) =
      some (.vFp (.misc (.bitsOp true .cls (x 0) (x 1)))) := by decide +kernel
theorem ldp32_offset_roundtrip :
    decode? (encode (.vFp (.misc (.ldp32 .offset (x 0) (x 1) (x 2) 2)))) =
      some (.vFp (.misc (.ldp32 .offset (x 0) (x 1) (x 2) 2))) := by decide +kernel
theorem stp32_pre_roundtrip :
    decode? (encode (.vFp (.misc (.stp32 .pre (x 0) (x 1) (x 2) 0x7F)))) =
      some (.vFp (.misc (.stp32 .pre (x 0) (x 1) (x 2) 0x7F))) := by decide +kernel
theorem ldursb_roundtrip :
    decode? (encode (.vFp (.misc (.ldurSigned 8 (x 0) (x 1) 0x1FF)))) =
      some (.vFp (.misc (.ldurSigned 8 (x 0) (x 1) 0x1FF))) := by decide +kernel
theorem sturh_roundtrip :
    decode? (encode (.vFp (.misc (.sturSized 16 (x 0) (x 1) 0x1FE)))) =
      some (.vFp (.misc (.sturSized 16 (x 0) (x 1) 0x1FE))) := by decide +kernel

theorem ccmp_x_reg_encodes :
    encode (.vFp (.misc (.ccmpReg true false (x 1) (x 2) 5 .eq))) = 0xFA420025 := by decide +kernel
theorem ccmp_w_reg_encodes :
    encode (.vFp (.misc (.ccmpReg false false (x 1) (x 2) 5 .ne))) = 0x7A421025 := by decide +kernel
theorem ccmn_x_reg_encodes :
    encode (.vFp (.misc (.ccmpReg true true (x 1) (x 2) 10 .lt))) = 0xBA42B02A := by decide +kernel
theorem ccmp_x_imm_encodes :
    encode (.vFp (.misc (.ccmpImm true false (x 1) 7 3 .gt))) = 0xFA47C823 := by decide +kernel
theorem ccmn_w_imm_encodes :
    encode (.vFp (.misc (.ccmpImm false true (x 1) 31 0 .le))) = 0x3A5FD820 := by decide +kernel

theorem ccmp_x_reg_roundtrip :
    decode? (encode (.vFp (.misc (.ccmpReg true false (x 1) (x 2) 5 .eq)))) =
      some (.vFp (.misc (.ccmpReg true false (x 1) (x 2) 5 .eq))) := by decide +kernel
theorem ccmp_w_reg_roundtrip :
    decode? (encode (.vFp (.misc (.ccmpReg false false (x 1) (x 2) 5 .ne)))) =
      some (.vFp (.misc (.ccmpReg false false (x 1) (x 2) 5 .ne))) := by decide +kernel
theorem ccmn_x_reg_roundtrip :
    decode? (encode (.vFp (.misc (.ccmpReg true true (x 1) (x 2) 10 .lt)))) =
      some (.vFp (.misc (.ccmpReg true true (x 1) (x 2) 10 .lt))) := by decide +kernel
theorem ccmp_x_imm_roundtrip :
    decode? (encode (.vFp (.misc (.ccmpImm true false (x 1) 7 3 .gt)))) =
      some (.vFp (.misc (.ccmpImm true false (x 1) 7 3 .gt))) := by decide +kernel
theorem ccmn_w_imm_roundtrip :
    decode? (encode (.vFp (.misc (.ccmpImm false true (x 1) 31 0 .le)))) =
      some (.vFp (.misc (.ccmpImm false true (x 1) 31 0 .le))) := by decide +kernel

theorem add_ext_sp_x_encodes :
    encode (.vFp (.misc (.addExt true false false (x 0) (x 31) (x 1) 3 0))) = 0x8B2163E0 := by decide +kernel
theorem add_ext_sp_dst_encodes :
    encode (.vFp (.misc (.addExt true false false (x 31) (x 31) (x 0) 3 0))) = 0x8B2063FF := by decide +kernel
theorem sub_ext_sp_dst_encodes :
    encode (.vFp (.misc (.addExt true true false (x 31) (x 31) (x 1) 3 0))) = 0xCB2163FF := by decide +kernel
theorem cmp_ext_sp_encodes :
    encode (.vFp (.misc (.addExt true true true (x 31) (x 31) (x 9) 3 3))) = 0xEB296FFF := by decide +kernel
theorem add_ext_uxtb_encodes :
    encode (.vFp (.misc (.addExt true false false (x 0) (x 1) (x 2) 0 1))) = 0x8B220420 := by decide +kernel
theorem add_ext_uxtx_encodes :
    encode (.vFp (.misc (.addExt true false false (x 0) (x 1) (x 2) 3 4))) = 0x8B227020 := by decide +kernel
theorem add_ext_sxtb_encodes :
    encode (.vFp (.misc (.addExt true false false (x 0) (x 1) (x 2) 4 1))) = 0x8B228420 := by decide +kernel
theorem subs_ext_w_sxtb_encodes :
    encode (.vFp (.misc (.addExt false true true (x 0) (x 1) (x 2) 4 1))) = 0x6B228420 := by decide +kernel
theorem adds_ext_w_uxtb_encodes :
    encode (.vFp (.misc (.addExt false false true (x 0) (x 1) (x 2) 0 1))) = 0x2B220420 := by decide +kernel
theorem cmp_ext_w_sxtw_encodes :
    encode (.vFp (.misc (.addExt false true true (x 31) (x 1) (x 2) 6 3))) = 0x6B22CC3F := by decide +kernel

theorem add_ext_sp_x_roundtrip :
    decode? (encode (.vFp (.misc (.addExt true false false (x 0) (x 31) (x 1) 3 0)))) =
      some (.vFp (.misc (.addExt true false false (x 0) (x 31) (x 1) 3 0))) := by decide +kernel
theorem cmp_ext_sp_roundtrip :
    decode? (encode (.vFp (.misc (.addExt true true true (x 31) (x 31) (x 9) 3 3)))) =
      some (.vFp (.misc (.addExt true true true (x 31) (x 31) (x 9) 3 3))) := by decide +kernel
theorem add_ext_uxtb_roundtrip :
    decode? (encode (.vFp (.misc (.addExt true false false (x 0) (x 1) (x 2) 0 1)))) =
      some (.vFp (.misc (.addExt true false false (x 0) (x 1) (x 2) 0 1))) := by decide +kernel
theorem subs_ext_w_sxtb_roundtrip :
    decode? (encode (.vFp (.misc (.addExt false true true (x 0) (x 1) (x 2) 4 1)))) =
      some (.vFp (.misc (.addExt false true true (x 0) (x 1) (x 2) 4 1))) := by decide +kernel
theorem cmp_ext_w_sxtw_roundtrip :
    decode? (encode (.vFp (.misc (.addExt false true true (x 31) (x 1) (x 2) 6 3)))) =
      some (.vFp (.misc (.addExt false true true (x 31) (x 1) (x 2) 6 3))) := by decide +kernel

theorem smaddl_encodes :
    encode (.vFp (.misc (.mulLong true false (x 0) (x 1) (x 2) (x 3)))) = 0x9B220C20 := by decide +kernel
theorem smsubl_encodes :
    encode (.vFp (.misc (.mulLong true true (x 0) (x 1) (x 2) (x 3)))) = 0x9B228C20 := by decide +kernel
theorem umaddl_encodes :
    encode (.vFp (.misc (.mulLong false false (x 0) (x 1) (x 2) (x 3)))) = 0x9BA20C20 := by decide +kernel
theorem umsubl_encodes :
    encode (.vFp (.misc (.mulLong false true (x 0) (x 1) (x 2) (x 3)))) = 0x9BA28C20 := by decide +kernel
theorem smull_encodes :
    encode (.vFp (.misc (.mulLong true false (x 0) (x 1) (x 2) (x 31)))) = 0x9B227C20 := by decide +kernel
theorem umull_encodes :
    encode (.vFp (.misc (.mulLong false false (x 0) (x 1) (x 2) (x 31)))) = 0x9BA27C20 := by decide +kernel
theorem ldpsw_offset_encodes :
    encode (.vFp (.misc (.ldpsw .offset (x 0) (x 1) (x 2) 2))) = 0x69410440 := by decide +kernel
theorem ldpsw_pre_encodes :
    encode (.vFp (.misc (.ldpsw .pre (x 0) (x 1) (x 2) 0x7E))) = 0x69FF0440 := by decide +kernel
theorem ldpsw_post_encodes :
    encode (.vFp (.misc (.ldpsw .post (x 0) (x 1) (x 2) 2))) = 0x68C10440 := by decide +kernel
theorem dmb_ish_encodes :
    encode (.vFp (.misc (.barrierOp .dmb 0xB))) = 0xD5033BBF := by decide +kernel
theorem dsb_sy_encodes :
    encode (.vFp (.misc (.barrierOp .dsb 0xF))) = 0xD5033F9F := by decide +kernel
theorem isb_encodes :
    encode (.vFp (.misc (.barrierOp .isb 0xF))) = 0xD5033FDF := by decide +kernel
theorem clrex_encodes :
    encode (.vFp (.misc (.clrex 0xF))) = 0xD5033F5F := by decide +kernel
theorem clrex_imm1_encodes :
    encode (.vFp (.misc (.clrex 1))) = 0xD503315F := by decide +kernel
theorem yield_encodes :
    encode (.vFp (.misc (.hint 1))) = 0xD503203F := by decide +kernel
theorem wfi_encodes :
    encode (.vFp (.misc (.hint 3))) = 0xD503207F := by decide +kernel

theorem smaddl_roundtrip :
    decode? (encode (.vFp (.misc (.mulLong true false (x 0) (x 1) (x 2) (x 3))))) =
      some (.vFp (.misc (.mulLong true false (x 0) (x 1) (x 2) (x 3)))) := by decide +kernel
theorem smsubl_roundtrip :
    decode? (encode (.vFp (.misc (.mulLong true true (x 0) (x 1) (x 2) (x 3))))) =
      some (.vFp (.misc (.mulLong true true (x 0) (x 1) (x 2) (x 3)))) := by decide +kernel
theorem umaddl_roundtrip :
    decode? (encode (.vFp (.misc (.mulLong false false (x 0) (x 1) (x 2) (x 3))))) =
      some (.vFp (.misc (.mulLong false false (x 0) (x 1) (x 2) (x 3)))) := by decide +kernel
theorem umsubl_roundtrip :
    decode? (encode (.vFp (.misc (.mulLong false true (x 0) (x 1) (x 2) (x 3))))) =
      some (.vFp (.misc (.mulLong false true (x 0) (x 1) (x 2) (x 3)))) := by decide +kernel
theorem smull_roundtrip :
    decode? (encode (.vFp (.misc (.mulLong true false (x 0) (x 1) (x 2) (x 31))))) =
      some (.vFp (.misc (.mulLong true false (x 0) (x 1) (x 2) (x 31)))) := by decide +kernel
theorem ldpsw_offset_roundtrip :
    decode? (encode (.vFp (.misc (.ldpsw .offset (x 0) (x 1) (x 2) 2)))) =
      some (.vFp (.misc (.ldpsw .offset (x 0) (x 1) (x 2) 2))) := by decide +kernel
theorem ldpsw_pre_roundtrip :
    decode? (encode (.vFp (.misc (.ldpsw .pre (x 0) (x 1) (x 2) 0x7E)))) =
      some (.vFp (.misc (.ldpsw .pre (x 0) (x 1) (x 2) 0x7E))) := by decide +kernel
theorem ldpsw_post_roundtrip :
    decode? (encode (.vFp (.misc (.ldpsw .post (x 0) (x 1) (x 2) 2)))) =
      some (.vFp (.misc (.ldpsw .post (x 0) (x 1) (x 2) 2))) := by decide +kernel
theorem dmb_ish_roundtrip :
    decode? (encode (.vFp (.misc (.barrierOp .dmb 0xB)))) =
      some (.vFp (.misc (.barrierOp .dmb 0xB))) := by decide +kernel
theorem dsb_sy_roundtrip :
    decode? (encode (.vFp (.misc (.barrierOp .dsb 0xF)))) =
      some (.vFp (.misc (.barrierOp .dsb 0xF))) := by decide +kernel
theorem isb_roundtrip :
    decode? (encode (.vFp (.misc (.barrierOp .isb 0xF)))) =
      some (.vFp (.misc (.barrierOp .isb 0xF))) := by decide +kernel
theorem clrex_roundtrip :
    decode? (encode (.vFp (.misc (.clrex 0xF)))) =
      some (.vFp (.misc (.clrex 0xF))) := by decide +kernel
theorem clrex_imm1_roundtrip :
    decode? (encode (.vFp (.misc (.clrex 1)))) =
      some (.vFp (.misc (.clrex 1))) := by decide +kernel
theorem yield_roundtrip :
    decode? (encode (.vFp (.misc (.hint 1)))) =
      some (.vFp (.misc (.hint 1))) := by decide +kernel
theorem wfi_roundtrip :
    decode? (encode (.vFp (.misc (.hint 3)))) =
      some (.vFp (.misc (.hint 3))) := by decide +kernel

theorem and_w_imm_encodes :
    encode (.vFp (.misc (.logicImmW .and (x 2) (x 3) 0 0 7))) = 0x12001C62 := by decide +kernel
theorem orr_w_imm_encodes :
    encode (.vFp (.misc (.logicImmW .orr (x 2) (x 3) 0 0 7))) = 0x32001C62 := by decide +kernel
theorem eor_w_imm_encodes :
    encode (.vFp (.misc (.logicImmW .eor (x 2) (x 3) 0 0 7))) = 0x52001C62 := by decide +kernel
theorem ands_w_imm_sign_encodes :
    encode (.vFp (.misc (.logicImmW .ands (x 2) (x 3) 0 1 0))) = 0x72010062 := by decide +kernel
theorem mov_w_imm_encodes :
    encode (.vFp (.misc (.logicImmW .orr (x 2) (x 31) 0 0 7))) = 0x32001FE2 := by decide +kernel
theorem mov_w_hi_imm_encodes :
    encode (.vFp (.misc (.logicImmW .orr (x 1) (x 31) 0 1 1))) = 0x320107E1 := by decide +kernel

theorem and_w_imm_roundtrip :
    decode? (encode (.vFp (.misc (.logicImmW .and (x 2) (x 3) 0 0 7)))) =
      some (.vFp (.misc (.logicImmW .and (x 2) (x 3) 0 0 7))) := by decide +kernel
theorem orr_w_imm_roundtrip :
    decode? (encode (.vFp (.misc (.logicImmW .orr (x 2) (x 3) 0 0 7)))) =
      some (.vFp (.misc (.logicImmW .orr (x 2) (x 3) 0 0 7))) := by decide +kernel
theorem eor_w_imm_roundtrip :
    decode? (encode (.vFp (.misc (.logicImmW .eor (x 2) (x 3) 0 0 7)))) =
      some (.vFp (.misc (.logicImmW .eor (x 2) (x 3) 0 0 7))) := by decide +kernel
theorem ands_w_imm_sign_roundtrip :
    decode? (encode (.vFp (.misc (.logicImmW .ands (x 2) (x 3) 0 1 0)))) =
      some (.vFp (.misc (.logicImmW .ands (x 2) (x 3) 0 1 0))) := by decide +kernel
theorem mov_w_hi_imm_roundtrip :
    decode? (encode (.vFp (.misc (.logicImmW .orr (x 1) (x 31) 0 1 1)))) =
      some (.vFp (.misc (.logicImmW .orr (x 1) (x 31) 0 1 1))) := by decide +kernel

theorem sqadd_8b_encodes :
    encode (.vFp (.misc (.satBin .b8 .sqadd (x 0) (x 1) (x 2)))) = 0x0E220C20 := by decide +kernel
theorem sqadd_16b_encodes :
    encode (.vFp (.misc (.satBin .b16 .sqadd (x 0) (x 1) (x 2)))) = 0x4E220C20 := by decide +kernel
theorem sqadd_4h_encodes :
    encode (.vFp (.misc (.satBin .h4 .sqadd (x 0) (x 1) (x 2)))) = 0x0E620C20 := by decide +kernel
theorem sqadd_8h_encodes :
    encode (.vFp (.misc (.satBin .h8 .sqadd (x 0) (x 1) (x 2)))) = 0x4E620C20 := by decide +kernel
theorem sqadd_2s_encodes :
    encode (.vFp (.misc (.satBin .s2 .sqadd (x 0) (x 1) (x 2)))) = 0x0EA20C20 := by decide +kernel
theorem sqadd_4s_encodes :
    encode (.vFp (.misc (.satBin .s4 .sqadd (x 0) (x 1) (x 2)))) = 0x4EA20C20 := by decide +kernel
theorem sqadd_2d_encodes :
    encode (.vFp (.misc (.satBin .d2 .sqadd (x 0) (x 1) (x 2)))) = 0x4EE20C20 := by decide +kernel
theorem uqadd_8b_encodes :
    encode (.vFp (.misc (.satBin .b8 .uqadd (x 0) (x 1) (x 2)))) = 0x2E220C20 := by decide +kernel
theorem sqsub_16b_encodes :
    encode (.vFp (.misc (.satBin .b16 .sqsub (x 0) (x 1) (x 2)))) = 0x4E222C20 := by decide +kernel
theorem uqsub_16b_encodes :
    encode (.vFp (.misc (.satBin .b16 .uqsub (x 0) (x 1) (x 2)))) = 0x6E222C20 := by decide +kernel
theorem sabd_8b_encodes :
    encode (.vFp (.misc (.satBin .b8 .sabd (x 0) (x 1) (x 2)))) = 0x0E227420 := by decide +kernel
theorem uabd_16b_encodes :
    encode (.vFp (.misc (.satBin .b16 .uabd (x 0) (x 1) (x 2)))) = 0x6E227420 := by decide +kernel

theorem sqadd_8b_roundtrip :
    decode? (encode (.vFp (.misc (.satBin .b8 .sqadd (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.satBin .b8 .sqadd (x 0) (x 1) (x 2)))) := by decide +kernel
theorem sqadd_16b_roundtrip :
    decode? (encode (.vFp (.misc (.satBin .b16 .sqadd (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.satBin .b16 .sqadd (x 0) (x 1) (x 2)))) := by decide +kernel
theorem sqadd_2d_roundtrip :
    decode? (encode (.vFp (.misc (.satBin .d2 .sqadd (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.satBin .d2 .sqadd (x 0) (x 1) (x 2)))) := by decide +kernel
theorem uqadd_8b_roundtrip :
    decode? (encode (.vFp (.misc (.satBin .b8 .uqadd (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.satBin .b8 .uqadd (x 0) (x 1) (x 2)))) := by decide +kernel
theorem sqsub_16b_roundtrip :
    decode? (encode (.vFp (.misc (.satBin .b16 .sqsub (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.satBin .b16 .sqsub (x 0) (x 1) (x 2)))) := by decide +kernel
theorem uqsub_16b_roundtrip :
    decode? (encode (.vFp (.misc (.satBin .b16 .uqsub (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.satBin .b16 .uqsub (x 0) (x 1) (x 2)))) := by decide +kernel
theorem sabd_8b_roundtrip :
    decode? (encode (.vFp (.misc (.satBin .b8 .sabd (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.satBin .b8 .sabd (x 0) (x 1) (x 2)))) := by decide +kernel
theorem uabd_16b_roundtrip :
    decode? (encode (.vFp (.misc (.satBin .b16 .uabd (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.satBin .b16 .uabd (x 0) (x 1) (x 2)))) := by decide +kernel

theorem saddlp_8b_encodes :
    encode (.vFp (.misc (.pairwiseLong false false 8 false (x 0) (x 1)))) = 0x0E202820 := by decide +kernel
theorem saddlp_16b_encodes :
    encode (.vFp (.misc (.pairwiseLong false false 8 true (x 0) (x 1)))) = 0x4E202820 := by decide +kernel
theorem uaddlp_16b_encodes :
    encode (.vFp (.misc (.pairwiseLong true false 8 true (x 0) (x 1)))) = 0x6E202820 := by decide +kernel
theorem sadalp_16b_encodes :
    encode (.vFp (.misc (.pairwiseLong false true 8 true (x 0) (x 1)))) = 0x4E206820 := by decide +kernel
theorem uadalp_8b_encodes :
    encode (.vFp (.misc (.pairwiseLong true true 8 false (x 0) (x 1)))) = 0x2E206820 := by decide +kernel
theorem saddlp_4s_to_2d_encodes :
    encode (.vFp (.misc (.pairwiseLong false false 32 true (x 0) (x 1)))) = 0x4EA02820 := by decide +kernel
theorem saddlp_2s_to_1d_encodes :
    encode (.vFp (.misc (.pairwiseLong false false 32 false (x 0) (x 1)))) = 0x0EA02820 := by decide +kernel
theorem cnt_8b_encodes :
    encode (.vFp (.misc (.cnt .b8 (x 0) (x 1)))) = 0x0E205820 := by decide +kernel
theorem cnt_16b_encodes :
    encode (.vFp (.misc (.cnt .b16 (x 0) (x 1)))) = 0x4E205820 := by decide +kernel
theorem rev64_8b_encodes :
    encode (.vFp (.misc (.revBlock 64 .b8 (x 0) (x 1)))) = 0x0E200820 := by decide +kernel
theorem rev64_16b_encodes :
    encode (.vFp (.misc (.revBlock 64 .b16 (x 0) (x 1)))) = 0x4E200820 := by decide +kernel
theorem rev64_4h_encodes :
    encode (.vFp (.misc (.revBlock 64 .h4 (x 0) (x 1)))) = 0x0E600820 := by decide +kernel
theorem rev64_8h_encodes :
    encode (.vFp (.misc (.revBlock 64 .h8 (x 0) (x 1)))) = 0x4E600820 := by decide +kernel
theorem rev64_2s_encodes :
    encode (.vFp (.misc (.revBlock 64 .s2 (x 0) (x 1)))) = 0x0EA00820 := by decide +kernel
theorem rev64_4s_encodes :
    encode (.vFp (.misc (.revBlock 64 .s4 (x 0) (x 1)))) = 0x4EA00820 := by decide +kernel
theorem rev32_8b_encodes :
    encode (.vFp (.misc (.revBlock 32 .b8 (x 0) (x 1)))) = 0x2E200820 := by decide +kernel
theorem rev32_16b_encodes :
    encode (.vFp (.misc (.revBlock 32 .b16 (x 0) (x 1)))) = 0x6E200820 := by decide +kernel
theorem rev32_4h_encodes :
    encode (.vFp (.misc (.revBlock 32 .h4 (x 0) (x 1)))) = 0x2E600820 := by decide +kernel
theorem rev32_8h_encodes :
    encode (.vFp (.misc (.revBlock 32 .h8 (x 0) (x 1)))) = 0x6E600820 := by decide +kernel
theorem rev16_8b_encodes :
    encode (.vFp (.misc (.revBlock 16 .b8 (x 0) (x 1)))) = 0x0E201820 := by decide +kernel
theorem rev16_16b_encodes :
    encode (.vFp (.misc (.revBlock 16 .b16 (x 0) (x 1)))) = 0x4E201820 := by decide +kernel

theorem saddlp_8b_roundtrip :
    decode? (encode (.vFp (.misc (.pairwiseLong false false 8 false (x 0) (x 1))))) =
      some (.vFp (.misc (.pairwiseLong false false 8 false (x 0) (x 1)))) := by decide +kernel
theorem uaddlp_16b_roundtrip :
    decode? (encode (.vFp (.misc (.pairwiseLong true false 8 true (x 0) (x 1))))) =
      some (.vFp (.misc (.pairwiseLong true false 8 true (x 0) (x 1)))) := by decide +kernel
theorem sadalp_16b_roundtrip :
    decode? (encode (.vFp (.misc (.pairwiseLong false true 8 true (x 0) (x 1))))) =
      some (.vFp (.misc (.pairwiseLong false true 8 true (x 0) (x 1)))) := by decide +kernel
theorem uadalp_8b_roundtrip :
    decode? (encode (.vFp (.misc (.pairwiseLong true true 8 false (x 0) (x 1))))) =
      some (.vFp (.misc (.pairwiseLong true true 8 false (x 0) (x 1)))) := by decide +kernel
theorem saddlp_1d_roundtrip :
    decode? (encode (.vFp (.misc (.pairwiseLong false false 32 false (x 0) (x 1))))) =
      some (.vFp (.misc (.pairwiseLong false false 32 false (x 0) (x 1)))) := by decide +kernel
theorem cnt_16b_roundtrip :
    decode? (encode (.vFp (.misc (.cnt .b16 (x 0) (x 1))))) =
      some (.vFp (.misc (.cnt .b16 (x 0) (x 1)))) := by decide +kernel
theorem rev64_16b_roundtrip :
    decode? (encode (.vFp (.misc (.revBlock 64 .b16 (x 0) (x 1))))) =
      some (.vFp (.misc (.revBlock 64 .b16 (x 0) (x 1)))) := by decide +kernel
theorem rev64_8h_roundtrip :
    decode? (encode (.vFp (.misc (.revBlock 64 .h8 (x 0) (x 1))))) =
      some (.vFp (.misc (.revBlock 64 .h8 (x 0) (x 1)))) := by decide +kernel
theorem rev32_8h_roundtrip :
    decode? (encode (.vFp (.misc (.revBlock 32 .h8 (x 0) (x 1))))) =
      some (.vFp (.misc (.revBlock 32 .h8 (x 0) (x 1)))) := by decide +kernel
theorem rev16_16b_roundtrip :
    decode? (encode (.vFp (.misc (.revBlock 16 .b16 (x 0) (x 1))))) =
      some (.vFp (.misc (.revBlock 16 .b16 (x 0) (x 1)))) := by decide +kernel

theorem ld1_16b_encodes :
    encode (.vFp (.misc (.structSingle true 1 false 0 .b16 false (x 0) (x 0) (x 1)))) = 0x4C407020 := by decide +kernel
theorem st1_16b_encodes :
    encode (.vFp (.misc (.structSingle false 1 false 0 .b16 false (x 0) (x 0) (x 1)))) = 0x4C007020 := by decide +kernel
theorem ld1_8b_encodes :
    encode (.vFp (.misc (.structSingle true 1 false 0 .b8 false (x 0) (x 0) (x 1)))) = 0x0C407020 := by decide +kernel
theorem st1_8b_encodes :
    encode (.vFp (.misc (.structSingle false 1 false 0 .b8 false (x 0) (x 0) (x 1)))) = 0x0C007020 := by decide +kernel
theorem ld1_4h_encodes :
    encode (.vFp (.misc (.structSingle true 1 false 0 .h4 false (x 0) (x 0) (x 1)))) = 0x0C407420 := by decide +kernel
theorem st1_8h_encodes :
    encode (.vFp (.misc (.structSingle false 1 false 0 .h8 false (x 0) (x 0) (x 1)))) = 0x4C007420 := by decide +kernel
theorem ld1_2s_encodes :
    encode (.vFp (.misc (.structSingle true 1 false 0 .s2 false (x 0) (x 0) (x 1)))) = 0x0C407820 := by decide +kernel
theorem st1_4s_encodes :
    encode (.vFp (.misc (.structSingle false 1 false 0 .s4 false (x 0) (x 0) (x 1)))) = 0x4C007820 := by decide +kernel
theorem ld1_2d_encodes :
    encode (.vFp (.misc (.structSingle true 1 false 0 .d2 false (x 0) (x 0) (x 1)))) = 0x4C407C20 := by decide +kernel
theorem st1_2d_encodes :
    encode (.vFp (.misc (.structSingle false 1 false 0 .d2 false (x 0) (x 0) (x 1)))) = 0x4C007C20 := by decide +kernel
theorem ld1_2regs_encodes :
    encode (.vFp (.misc (.structSingle true 2 false 0 .b16 false (x 0) (x 0) (x 1)))) = 0x4C40A020 := by decide +kernel
theorem st1_2regs_encodes :
    encode (.vFp (.misc (.structSingle false 2 false 0 .b16 false (x 0) (x 0) (x 1)))) = 0x4C00A020 := by decide +kernel
theorem ld1_3regs_encodes :
    encode (.vFp (.misc (.structSingle true 3 false 0 .b16 false (x 0) (x 0) (x 1)))) = 0x4C406020 := by decide +kernel
theorem ld1_4regs_encodes :
    encode (.vFp (.misc (.structSingle true 4 false 0 .b16 false (x 0) (x 0) (x 1)))) = 0x4C402020 := by decide +kernel
theorem ld1_post16_encodes :
    encode (.vFp (.misc (.structSingle true 1 false 0 .b16 true (x 31) (x 0) (x 1)))) = 0x4CDF7020 := by decide +kernel
theorem st1_post16_encodes :
    encode (.vFp (.misc (.structSingle false 1 false 0 .b16 true (x 31) (x 0) (x 1)))) = 0x4C9F7020 := by decide +kernel
theorem ld1_2regs_post32_encodes :
    encode (.vFp (.misc (.structSingle true 2 false 0 .b16 true (x 31) (x 0) (x 1)))) = 0x4CDFA020 := by decide +kernel
theorem ld1_reg_post_encodes :
    encode (.vFp (.misc (.structSingle true 1 false 0 .b16 true (x 2) (x 0) (x 1)))) = 0x4CC27020 := by decide +kernel
theorem st1_reg_post_encodes :
    encode (.vFp (.misc (.structSingle false 1 false 0 .b16 true (x 2) (x 0) (x 1)))) = 0x4C827020 := by decide +kernel
theorem ld2_16b_encodes :
    encode (.vFp (.misc (.structPair true .b16 false (x 0) (x 0) (x 1)))) = 0x4C408020 := by decide +kernel
theorem st2_16b_encodes :
    encode (.vFp (.misc (.structPair false .b16 false (x 0) (x 0) (x 1)))) = 0x4C008020 := by decide +kernel
theorem ld2_8b_encodes :
    encode (.vFp (.misc (.structPair true .b8 false (x 0) (x 0) (x 1)))) = 0x0C408020 := by decide +kernel
theorem st2_4h_encodes :
    encode (.vFp (.misc (.structPair false .h4 false (x 0) (x 0) (x 1)))) = 0x0C008420 := by decide +kernel
theorem ld2_2d_encodes :
    encode (.vFp (.misc (.structPair true .d2 false (x 0) (x 0) (x 1)))) = 0x4C408C20 := by decide +kernel
theorem ld2_post32_encodes :
    encode (.vFp (.misc (.structPair true .b16 true (x 31) (x 0) (x 1)))) = 0x4CDF8020 := by decide +kernel
theorem st2_post32_encodes :
    encode (.vFp (.misc (.structPair false .b16 true (x 31) (x 0) (x 1)))) = 0x4C9F8020 := by decide +kernel

theorem ld1_16b_roundtrip :
    decode? (encode (.vFp (.misc (.structSingle true 1 false 0 .b16 false (x 0) (x 0) (x 1))))) =
      some (.vFp (.misc (.structSingle true 1 false 0 .b16 false (x 0) (x 0) (x 1)))) := by decide +kernel
theorem st1_8h_roundtrip :
    decode? (encode (.vFp (.misc (.structSingle false 1 false 0 .h8 false (x 0) (x 0) (x 1))))) =
      some (.vFp (.misc (.structSingle false 1 false 0 .h8 false (x 0) (x 0) (x 1)))) := by decide +kernel
theorem ld1_2regs_roundtrip :
    decode? (encode (.vFp (.misc (.structSingle true 2 false 0 .b16 false (x 0) (x 0) (x 1))))) =
      some (.vFp (.misc (.structSingle true 2 false 0 .b16 false (x 0) (x 0) (x 1)))) := by decide +kernel
theorem ld1_4regs_roundtrip :
    decode? (encode (.vFp (.misc (.structSingle true 4 false 0 .b16 false (x 0) (x 0) (x 1))))) =
      some (.vFp (.misc (.structSingle true 4 false 0 .b16 false (x 0) (x 0) (x 1)))) := by decide +kernel
theorem ld1_post16_roundtrip :
    decode? (encode (.vFp (.misc (.structSingle true 1 false 0 .b16 true (x 31) (x 0) (x 1))))) =
      some (.vFp (.misc (.structSingle true 1 false 0 .b16 true (x 31) (x 0) (x 1)))) := by decide +kernel
theorem st1_post16_roundtrip :
    decode? (encode (.vFp (.misc (.structSingle false 1 false 0 .b16 true (x 31) (x 0) (x 1))))) =
      some (.vFp (.misc (.structSingle false 1 false 0 .b16 true (x 31) (x 0) (x 1)))) := by decide +kernel
theorem ld1_reg_post_roundtrip :
    decode? (encode (.vFp (.misc (.structSingle true 1 false 0 .b16 true (x 2) (x 0) (x 1))))) =
      some (.vFp (.misc (.structSingle true 1 false 0 .b16 true (x 2) (x 0) (x 1)))) := by decide +kernel
theorem ld2_16b_roundtrip :
    decode? (encode (.vFp (.misc (.structPair true .b16 false (x 0) (x 0) (x 1))))) =
      some (.vFp (.misc (.structPair true .b16 false (x 0) (x 0) (x 1)))) := by decide +kernel
theorem st2_4h_roundtrip :
    decode? (encode (.vFp (.misc (.structPair false .h4 false (x 0) (x 0) (x 1))))) =
      some (.vFp (.misc (.structPair false .h4 false (x 0) (x 0) (x 1)))) := by decide +kernel
theorem ld2_2d_roundtrip :
    decode? (encode (.vFp (.misc (.structPair true .d2 false (x 0) (x 0) (x 1))))) =
      some (.vFp (.misc (.structPair true .d2 false (x 0) (x 0) (x 1)))) := by decide +kernel
theorem ld2_post32_roundtrip :
    decode? (encode (.vFp (.misc (.structPair true .b16 true (x 31) (x 0) (x 1))))) =
      some (.vFp (.misc (.structPair true .b16 true (x 31) (x 0) (x 1)))) := by decide +kernel

theorem ld3_16b_encodes :
    encode (.vFp (.misc (.structGroup true 3 .b16 false (x 0) (x 0) (x 1)))) = 0x4C404020 := by decide +kernel
theorem st3_16b_encodes :
    encode (.vFp (.misc (.structGroup false 3 .b16 false (x 0) (x 0) (x 1)))) = 0x4C004020 := by decide +kernel
theorem ld4_16b_encodes :
    encode (.vFp (.misc (.structGroup true 4 .b16 false (x 0) (x 0) (x 1)))) = 0x4C400020 := by decide +kernel
theorem st4_16b_encodes :
    encode (.vFp (.misc (.structGroup false 4 .b16 false (x 0) (x 0) (x 1)))) = 0x4C000020 := by decide +kernel
theorem ld3_8b_encodes :
    encode (.vFp (.misc (.structGroup true 3 .b8 false (x 0) (x 0) (x 1)))) = 0x0C404020 := by decide +kernel
theorem st3_4h_encodes :
    encode (.vFp (.misc (.structGroup false 3 .h4 false (x 0) (x 0) (x 1)))) = 0x0C004420 := by decide +kernel
theorem ld4_2d_encodes :
    encode (.vFp (.misc (.structGroup true 4 .d2 false (x 0) (x 0) (x 1)))) = 0x4C400C20 := by decide +kernel
theorem ld3_post48_encodes :
    encode (.vFp (.misc (.structGroup true 3 .b16 true (x 31) (x 0) (x 1)))) = 0x4CDF4020 := by decide +kernel
theorem st3_post48_encodes :
    encode (.vFp (.misc (.structGroup false 3 .b16 true (x 31) (x 0) (x 1)))) = 0x4C9F4020 := by decide +kernel
theorem ld4_post64_encodes :
    encode (.vFp (.misc (.structGroup true 4 .b16 true (x 31) (x 0) (x 1)))) = 0x4CDF0020 := by decide +kernel
theorem st4_post64_encodes :
    encode (.vFp (.misc (.structGroup false 4 .b16 true (x 31) (x 0) (x 1)))) = 0x4C9F0020 := by decide +kernel
theorem ld3_reg_post_encodes :
    encode (.vFp (.misc (.structGroup true 3 .b16 true (x 2) (x 0) (x 1)))) = 0x4CC24020 := by decide +kernel
theorem ld4_reg_post_encodes :
    encode (.vFp (.misc (.structGroup true 4 .b16 true (x 2) (x 0) (x 1)))) = 0x4CC20020 := by decide +kernel
theorem ld1r_16b_encodes :
    encode (.vFp (.misc (.structReplicate 1 .b16 false (x 0) (x 0) (x 1)))) = 0x4D40C020 := by decide +kernel
theorem ld1r_8b_encodes :
    encode (.vFp (.misc (.structReplicate 1 .b8 false (x 0) (x 0) (x 1)))) = 0x0D40C020 := by decide +kernel
theorem ld1r_4h_encodes :
    encode (.vFp (.misc (.structReplicate 1 .h4 false (x 0) (x 0) (x 1)))) = 0x0D40C420 := by decide +kernel
theorem ld1r_8h_encodes :
    encode (.vFp (.misc (.structReplicate 1 .h8 false (x 0) (x 0) (x 1)))) = 0x4D40C420 := by decide +kernel
theorem ld1r_2s_encodes :
    encode (.vFp (.misc (.structReplicate 1 .s2 false (x 0) (x 0) (x 1)))) = 0x0D40C820 := by decide +kernel
theorem ld1r_4s_encodes :
    encode (.vFp (.misc (.structReplicate 1 .s4 false (x 0) (x 0) (x 1)))) = 0x4D40C820 := by decide +kernel
theorem ld1r_2d_encodes :
    encode (.vFp (.misc (.structReplicate 1 .d2 false (x 0) (x 0) (x 1)))) = 0x4D40CC20 := by decide +kernel
theorem ld1r_post1_encodes :
    encode (.vFp (.misc (.structReplicate 1 .b16 true (x 31) (x 0) (x 1)))) = 0x4DDFC020 := by decide +kernel
theorem ld2r_16b_encodes :
    encode (.vFp (.misc (.structReplicate 2 .b16 false (x 0) (x 0) (x 1)))) = 0x4D60C020 := by decide +kernel
theorem ld3r_16b_encodes :
    encode (.vFp (.misc (.structReplicate 3 .b16 false (x 0) (x 0) (x 1)))) = 0x4D40E020 := by decide +kernel
theorem ld4r_16b_encodes :
    encode (.vFp (.misc (.structReplicate 4 .b16 false (x 0) (x 0) (x 1)))) = 0x4D60E020 := by decide +kernel
theorem ld2r_4h_encodes :
    encode (.vFp (.misc (.structReplicate 2 .h4 false (x 0) (x 0) (x 1)))) = 0x0D60C420 := by decide +kernel
theorem ld3r_8h_encodes :
    encode (.vFp (.misc (.structReplicate 3 .h8 false (x 0) (x 0) (x 1)))) = 0x4D40E420 := by decide +kernel
theorem ld2r_post2_encodes :
    encode (.vFp (.misc (.structReplicate 2 .b16 true (x 31) (x 0) (x 1)))) = 0x4DFFC020 := by decide +kernel
theorem ld3r_post3_encodes :
    encode (.vFp (.misc (.structReplicate 3 .b16 true (x 31) (x 0) (x 1)))) = 0x4DDFE020 := by decide +kernel
theorem ld4r_post4_encodes :
    encode (.vFp (.misc (.structReplicate 4 .b16 true (x 31) (x 0) (x 1)))) = 0x4DFFE020 := by decide +kernel
theorem ld1r_reg_post_encodes :
    encode (.vFp (.misc (.structReplicate 1 .b16 true (x 2) (x 0) (x 1)))) = 0x4DC2C020 := by decide +kernel

theorem ld3_16b_roundtrip :
    decode? (encode (.vFp (.misc (.structGroup true 3 .b16 false (x 0) (x 0) (x 1))))) =
      some (.vFp (.misc (.structGroup true 3 .b16 false (x 0) (x 0) (x 1)))) := by decide +kernel
theorem st3_16b_roundtrip :
    decode? (encode (.vFp (.misc (.structGroup false 3 .b16 false (x 0) (x 0) (x 1))))) =
      some (.vFp (.misc (.structGroup false 3 .b16 false (x 0) (x 0) (x 1)))) := by decide +kernel
theorem ld4_16b_roundtrip :
    decode? (encode (.vFp (.misc (.structGroup true 4 .b16 false (x 0) (x 0) (x 1))))) =
      some (.vFp (.misc (.structGroup true 4 .b16 false (x 0) (x 0) (x 1)))) := by decide +kernel
theorem st4_16b_roundtrip :
    decode? (encode (.vFp (.misc (.structGroup false 4 .b16 false (x 0) (x 0) (x 1))))) =
      some (.vFp (.misc (.structGroup false 4 .b16 false (x 0) (x 0) (x 1)))) := by decide +kernel
theorem ld3_post48_roundtrip :
    decode? (encode (.vFp (.misc (.structGroup true 3 .b16 true (x 31) (x 0) (x 1))))) =
      some (.vFp (.misc (.structGroup true 3 .b16 true (x 31) (x 0) (x 1)))) := by decide +kernel
theorem st4_post64_roundtrip :
    decode? (encode (.vFp (.misc (.structGroup false 4 .b16 true (x 31) (x 0) (x 1))))) =
      some (.vFp (.misc (.structGroup false 4 .b16 true (x 31) (x 0) (x 1)))) := by decide +kernel
theorem ld3_reg_post_roundtrip :
    decode? (encode (.vFp (.misc (.structGroup true 3 .b16 true (x 2) (x 0) (x 1))))) =
      some (.vFp (.misc (.structGroup true 3 .b16 true (x 2) (x 0) (x 1)))) := by decide +kernel
theorem ld1r_16b_roundtrip :
    decode? (encode (.vFp (.misc (.structReplicate 1 .b16 false (x 0) (x 0) (x 1))))) =
      some (.vFp (.misc (.structReplicate 1 .b16 false (x 0) (x 0) (x 1)))) := by decide +kernel
theorem ld2r_16b_roundtrip :
    decode? (encode (.vFp (.misc (.structReplicate 2 .b16 false (x 0) (x 0) (x 1))))) =
      some (.vFp (.misc (.structReplicate 2 .b16 false (x 0) (x 0) (x 1)))) := by decide +kernel
theorem ld3r_16b_roundtrip :
    decode? (encode (.vFp (.misc (.structReplicate 3 .b16 false (x 0) (x 0) (x 1))))) =
      some (.vFp (.misc (.structReplicate 3 .b16 false (x 0) (x 0) (x 1)))) := by decide +kernel
theorem ld4r_16b_roundtrip :
    decode? (encode (.vFp (.misc (.structReplicate 4 .b16 false (x 0) (x 0) (x 1))))) =
      some (.vFp (.misc (.structReplicate 4 .b16 false (x 0) (x 0) (x 1)))) := by decide +kernel
theorem ld1r_post1_roundtrip :
    decode? (encode (.vFp (.misc (.structReplicate 1 .b16 true (x 31) (x 0) (x 1))))) =
      some (.vFp (.misc (.structReplicate 1 .b16 true (x 31) (x 0) (x 1)))) := by decide +kernel
theorem ld4r_post4_roundtrip :
    decode? (encode (.vFp (.misc (.structReplicate 4 .b16 true (x 31) (x 0) (x 1))))) =
      some (.vFp (.misc (.structReplicate 4 .b16 true (x 31) (x 0) (x 1)))) := by decide +kernel
theorem ld1r_reg_post_roundtrip :
    decode? (encode (.vFp (.misc (.structReplicate 1 .b16 true (x 2) (x 0) (x 1))))) =
      some (.vFp (.misc (.structReplicate 1 .b16 true (x 2) (x 0) (x 1)))) := by decide +kernel

theorem ldaddb_encodes :
    encode (.vFp (.misc (.atomicOp 8 .ldadd false false (x 1) (x 2) (x 3)))) = 0x38210062 := by decide +kernel
theorem ldaddh_encodes :
    encode (.vFp (.misc (.atomicOp 16 .ldadd false false (x 1) (x 2) (x 3)))) = 0x78210062 := by decide +kernel
theorem ldadd_w_atomic_encodes :
    encode (.vFp (.misc (.atomicOp 32 .ldadd false false (x 1) (x 2) (x 3)))) = 0xB8210062 := by decide +kernel
theorem ldadd_x_atomic_encodes :
    encode (.vFp (.misc (.atomicOp 64 .ldadd false false (x 1) (x 2) (x 3)))) = 0xF8210062 := by decide +kernel
theorem swpb_encodes :
    encode (.vFp (.misc (.atomicOp 8 .swp false false (x 1) (x 2) (x 3)))) = 0x38218062 := by decide +kernel
theorem ldclr_w_encodes :
    encode (.vFp (.misc (.atomicOp 32 .ldclr false false (x 1) (x 2) (x 3)))) = 0xB8211062 := by decide +kernel
theorem ldeor_x_encodes :
    encode (.vFp (.misc (.atomicOp 64 .ldeor false false (x 1) (x 2) (x 3)))) = 0xF8212062 := by decide +kernel
theorem ldset_x_encodes :
    encode (.vFp (.misc (.atomicOp 64 .ldset false false (x 1) (x 2) (x 3)))) = 0xF8213062 := by decide +kernel
theorem ldsmaxb_encodes :
    encode (.vFp (.misc (.atomicOp 8 .ldsmax false false (x 1) (x 2) (x 3)))) = 0x38214062 := by decide +kernel
theorem ldsminh_encodes :
    encode (.vFp (.misc (.atomicOp 16 .ldsmin false false (x 1) (x 2) (x 3)))) = 0x78215062 := by decide +kernel
theorem ldumax_w_encodes :
    encode (.vFp (.misc (.atomicOp 32 .ldumax false false (x 1) (x 2) (x 3)))) = 0xB8216062 := by decide +kernel
theorem ldumin_x_encodes :
    encode (.vFp (.misc (.atomicOp 64 .ldumin false false (x 1) (x 2) (x 3)))) = 0xF8217062 := by decide +kernel
theorem ldaddal_x_encodes :
    encode (.vFp (.misc (.atomicOp 64 .ldadd true true (x 1) (x 2) (x 3)))) = 0xF8E10062 := by decide +kernel
theorem ldaddl_x_encodes :
    encode (.vFp (.misc (.atomicOp 64 .ldadd false true (x 1) (x 2) (x 3)))) = 0xF8610062 := by decide +kernel
theorem ldadda_x_encodes :
    encode (.vFp (.misc (.atomicOp 64 .ldadd true false (x 1) (x 2) (x 3)))) = 0xF8A10062 := by decide +kernel
theorem swpal_x_encodes :
    encode (.vFp (.misc (.atomicOp 64 .swp true true (x 1) (x 2) (x 3)))) = 0xF8E18062 := by decide +kernel
theorem casb_encodes :
    encode (.vFp (.misc (.atomicCas 8 false false (x 1) (x 2) (x 3)))) = 0x08A17C62 := by decide +kernel
theorem cash_encodes :
    encode (.vFp (.misc (.atomicCas 16 false false (x 1) (x 2) (x 3)))) = 0x48A17C62 := by decide +kernel
theorem cas32_encodes :
    encode (.vFp (.misc (.atomicCas 32 false false (x 1) (x 2) (x 3)))) = 0x88A17C62 := by decide +kernel
theorem cas64_new_encodes :
    encode (.vFp (.misc (.atomicCas 64 false false (x 1) (x 2) (x 3)))) = 0xC8A17C62 := by decide +kernel
theorem casa_w_encodes :
    encode (.vFp (.misc (.atomicCas 32 true false (x 1) (x 2) (x 3)))) = 0x88E17C62 := by decide +kernel
theorem casl_w_encodes :
    encode (.vFp (.misc (.atomicCas 32 false true (x 1) (x 2) (x 3)))) = 0x88A1FC62 := by decide +kernel
theorem casal_x_encodes :
    encode (.vFp (.misc (.atomicCas 64 true true (x 1) (x 2) (x 3)))) = 0xC8E1FC62 := by decide +kernel
theorem casab_encodes :
    encode (.vFp (.misc (.atomicCas 8 true false (x 1) (x 2) (x 3)))) = 0x08E17C62 := by decide +kernel
theorem caslb_encodes :
    encode (.vFp (.misc (.atomicCas 8 false true (x 1) (x 2) (x 3)))) = 0x08A1FC62 := by decide +kernel
theorem casalb_encodes :
    encode (.vFp (.misc (.atomicCas 8 true true (x 1) (x 2) (x 3)))) = 0x08E1FC62 := by decide +kernel

theorem ldaddb_roundtrip :
    decode? (encode (.vFp (.misc (.atomicOp 8 .ldadd false false (x 1) (x 2) (x 3))))) =
      some (.vFp (.misc (.atomicOp 8 .ldadd false false (x 1) (x 2) (x 3)))) := by decide +kernel
theorem ldaddh_roundtrip :
    decode? (encode (.vFp (.misc (.atomicOp 16 .ldadd false false (x 1) (x 2) (x 3))))) =
      some (.vFp (.misc (.atomicOp 16 .ldadd false false (x 1) (x 2) (x 3)))) := by decide +kernel
theorem swp_w_roundtrip :
    decode? (encode (.vFp (.misc (.atomicOp 32 .swp false false (x 1) (x 2) (x 3))))) =
      some (.vFp (.misc (.atomicOp 32 .swp false false (x 1) (x 2) (x 3)))) := by decide +kernel
theorem ldclr_x_roundtrip :
    decode? (encode (.vFp (.misc (.atomicOp 64 .ldclr false false (x 1) (x 2) (x 3))))) =
      some (.vFp (.misc (.atomicOp 64 .ldclr false false (x 1) (x 2) (x 3)))) := by decide +kernel
theorem ldeor_x_roundtrip :
    decode? (encode (.vFp (.misc (.atomicOp 64 .ldeor false false (x 1) (x 2) (x 3))))) =
      some (.vFp (.misc (.atomicOp 64 .ldeor false false (x 1) (x 2) (x 3)))) := by decide +kernel
theorem ldset_x_roundtrip :
    decode? (encode (.vFp (.misc (.atomicOp 64 .ldset false false (x 1) (x 2) (x 3))))) =
      some (.vFp (.misc (.atomicOp 64 .ldset false false (x 1) (x 2) (x 3)))) := by decide +kernel
theorem ldsmaxb_roundtrip :
    decode? (encode (.vFp (.misc (.atomicOp 8 .ldsmax false false (x 1) (x 2) (x 3))))) =
      some (.vFp (.misc (.atomicOp 8 .ldsmax false false (x 1) (x 2) (x 3)))) := by decide +kernel
theorem ldsminh_roundtrip :
    decode? (encode (.vFp (.misc (.atomicOp 16 .ldsmin false false (x 1) (x 2) (x 3))))) =
      some (.vFp (.misc (.atomicOp 16 .ldsmin false false (x 1) (x 2) (x 3)))) := by decide +kernel
theorem ldumax_w_roundtrip :
    decode? (encode (.vFp (.misc (.atomicOp 32 .ldumax false false (x 1) (x 2) (x 3))))) =
      some (.vFp (.misc (.atomicOp 32 .ldumax false false (x 1) (x 2) (x 3)))) := by decide +kernel
theorem ldumin_x_roundtrip :
    decode? (encode (.vFp (.misc (.atomicOp 64 .ldumin false false (x 1) (x 2) (x 3))))) =
      some (.vFp (.misc (.atomicOp 64 .ldumin false false (x 1) (x 2) (x 3)))) := by decide +kernel
theorem ldaddal_x_roundtrip :
    decode? (encode (.vFp (.misc (.atomicOp 64 .ldadd true true (x 1) (x 2) (x 3))))) =
      some (.vFp (.misc (.atomicOp 64 .ldadd true true (x 1) (x 2) (x 3)))) := by decide +kernel
theorem ldaddl_x_roundtrip :
    decode? (encode (.vFp (.misc (.atomicOp 64 .ldadd false true (x 1) (x 2) (x 3))))) =
      some (.vFp (.misc (.atomicOp 64 .ldadd false true (x 1) (x 2) (x 3)))) := by decide +kernel
theorem casb_roundtrip :
    decode? (encode (.vFp (.misc (.atomicCas 8 false false (x 1) (x 2) (x 3))))) =
      some (.vFp (.misc (.atomicCas 8 false false (x 1) (x 2) (x 3)))) := by decide +kernel
theorem cash_roundtrip :
    decode? (encode (.vFp (.misc (.atomicCas 16 false false (x 1) (x 2) (x 3))))) =
      some (.vFp (.misc (.atomicCas 16 false false (x 1) (x 2) (x 3)))) := by decide +kernel
theorem casa_w_roundtrip :
    decode? (encode (.vFp (.misc (.atomicCas 32 true false (x 1) (x 2) (x 3))))) =
      some (.vFp (.misc (.atomicCas 32 true false (x 1) (x 2) (x 3)))) := by decide +kernel
theorem casl_w_roundtrip :
    decode? (encode (.vFp (.misc (.atomicCas 32 false true (x 1) (x 2) (x 3))))) =
      some (.vFp (.misc (.atomicCas 32 false true (x 1) (x 2) (x 3)))) := by decide +kernel
theorem casal_x_roundtrip :
    decode? (encode (.vFp (.misc (.atomicCas 64 true true (x 1) (x 2) (x 3))))) =
      some (.vFp (.misc (.atomicCas 64 true true (x 1) (x 2) (x 3)))) := by decide +kernel

theorem sve_ptrue_s_all_encodes :
    encode (.vFp (.misc (.svePtrue false 32 31 0))) = 0x2598E3E0 := by decide +kernel
theorem sve_ptrue_b_all_encodes :
    encode (.vFp (.misc (.svePtrue false 8 31 0))) = 0x2518E3E0 := by decide +kernel
theorem sve_ptrue_p1_s_encodes :
    encode (.vFp (.misc (.svePtrue false 32 31 1))) = 0x2598E3E1 := by decide +kernel
theorem sve_ptrue_s_vl2_encodes :
    encode (.vFp (.misc (.svePtrue false 32 2 0))) = 0x2598E040 := by decide +kernel
theorem sve_mov_z0_s_w1_encodes :
    encode (.vFp (.misc (.sveMovGpr 32 (x 0) (x 1)))) = 0x05A03820 := by decide +kernel
theorem sve_mov_z1_d_x2_encodes :
    encode (.vFp (.misc (.sveMovGpr 64 (x 1) (x 2)))) = 0x05E03841 := by decide +kernel
theorem sve_mov_z3_b_w4_encodes :
    encode (.vFp (.misc (.sveMovGpr 8 (x 3) (x 4)))) = 0x05203883 := by decide +kernel
theorem sve_add_z0_s_z0_z1_encodes :
    encode (.vFp (.misc (.sveArith false 32 (x 0) (x 0) (x 1)))) = 0x04A10000 := by decide +kernel
theorem sve_add_z2_s_z0_z1_encodes :
    encode (.vFp (.misc (.sveArith false 32 (x 2) (x 0) (x 1)))) = 0x04A10002 := by decide +kernel
theorem sve_sub_z0_s_z0_z1_encodes :
    encode (.vFp (.misc (.sveArith true 32 (x 0) (x 0) (x 1)))) = 0x04A10400 := by decide +kernel
theorem sve_add_z0_b_encodes :
    encode (.vFp (.misc (.sveArith false 8 (x 0) (x 0) (x 1)))) = 0x04210000 := by decide +kernel
theorem sve_add_z0_h_encodes :
    encode (.vFp (.misc (.sveArith false 16 (x 0) (x 0) (x 1)))) = 0x04610000 := by decide +kernel
theorem sve_add_z2_d_z2_z3_encodes :
    encode (.vFp (.misc (.sveArith false 64 (x 2) (x 2) (x 3)))) = 0x04E30042 := by decide +kernel
theorem sve_and_z0_d_z2_z3_encodes :
    encode (.vFp (.misc (.sveLogic .and (x 0) (x 2) (x 3)))) = 0x04233040 := by decide +kernel
theorem sve_orr_z1_d_z1_z2_encodes :
    encode (.vFp (.misc (.sveLogic .orr (x 1) (x 1) (x 2)))) = 0x04623021 := by decide +kernel
theorem sve_eor_z3_d_z3_z4_encodes :
    encode (.vFp (.misc (.sveLogic .eor (x 3) (x 3) (x 4)))) = 0x04A43063 := by decide +kernel
theorem sve_ld1b_encodes :
    encode (.vFp (.misc (.sveContig false 8 (x 0) (x 1) 0))) = 0xA400A020 := by decide +kernel
theorem sve_ld1h_encodes :
    encode (.vFp (.misc (.sveContig false 16 (x 0) (x 1) 0))) = 0xA4A0A020 := by decide +kernel
theorem sve_ld1w_encodes :
    encode (.vFp (.misc (.sveContig false 32 (x 0) (x 1) 0))) = 0xA540A020 := by decide +kernel
theorem sve_ld1d_encodes :
    encode (.vFp (.misc (.sveContig false 64 (x 0) (x 1) 0))) = 0xA5E0A020 := by decide +kernel
theorem sve_st1b_encodes :
    encode (.vFp (.misc (.sveContig true 8 (x 0) (x 1) 0))) = 0xE400E020 := by decide +kernel
theorem sve_st1h_encodes :
    encode (.vFp (.misc (.sveContig true 16 (x 0) (x 1) 0))) = 0xE4A0E020 := by decide +kernel
theorem sve_st1w_encodes :
    encode (.vFp (.misc (.sveContig true 32 (x 0) (x 1) 0))) = 0xE540E020 := by decide +kernel
theorem sve_st1d_encodes :
    encode (.vFp (.misc (.sveContig true 64 (x 0) (x 1) 0))) = 0xE5E0E020 := by decide +kernel
theorem sve_ld1w_z1_p1_x2_encodes :
    encode (.vFp (.misc (.sveContig false 32 (x 1) (x 2) 1))) = 0xA540A441 := by decide +kernel

theorem sve_ptrue_s_all_roundtrip :
    decode? (encode (.vFp (.misc (.svePtrue false 32 31 0)))) =
      some (.vFp (.misc (.svePtrue false 32 31 0))) := by decide +kernel
theorem sve_ptrue_s_vl2_roundtrip :
    decode? (encode (.vFp (.misc (.svePtrue false 32 2 1)))) =
      some (.vFp (.misc (.svePtrue false 32 2 1))) := by decide +kernel
theorem sve_mov_z0_s_w1_roundtrip :
    decode? (encode (.vFp (.misc (.sveMovGpr 32 (x 0) (x 1))))) =
      some (.vFp (.misc (.sveMovGpr 32 (x 0) (x 1)))) := by decide +kernel
theorem sve_mov_z1_d_x2_roundtrip :
    decode? (encode (.vFp (.misc (.sveMovGpr 64 (x 1) (x 2))))) =
      some (.vFp (.misc (.sveMovGpr 64 (x 1) (x 2)))) := by decide +kernel
theorem sve_add_z2_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveArith false 32 (x 2) (x 0) (x 1))))) =
      some (.vFp (.misc (.sveArith false 32 (x 2) (x 0) (x 1)))) := by decide +kernel
theorem sve_sub_z0_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveArith true 32 (x 0) (x 0) (x 1))))) =
      some (.vFp (.misc (.sveArith true 32 (x 0) (x 0) (x 1)))) := by decide +kernel
theorem sve_add_z2_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveArith false 64 (x 2) (x 2) (x 3))))) =
      some (.vFp (.misc (.sveArith false 64 (x 2) (x 2) (x 3)))) := by decide +kernel
theorem sve_and_z0_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveLogic .and (x 0) (x 2) (x 3))))) =
      some (.vFp (.misc (.sveLogic .and (x 0) (x 2) (x 3)))) := by decide +kernel
theorem sve_orr_z1_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveLogic .orr (x 1) (x 1) (x 2))))) =
      some (.vFp (.misc (.sveLogic .orr (x 1) (x 1) (x 2)))) := by decide +kernel
theorem sve_eor_z3_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveLogic .eor (x 3) (x 3) (x 4))))) =
      some (.vFp (.misc (.sveLogic .eor (x 3) (x 3) (x 4)))) := by decide +kernel
theorem sve_ld1b_roundtrip :
    decode? (encode (.vFp (.misc (.sveContig false 8 (x 0) (x 1) 0)))) =
      some (.vFp (.misc (.sveContig false 8 (x 0) (x 1) 0))) := by decide +kernel
theorem sve_ld1h_roundtrip :
    decode? (encode (.vFp (.misc (.sveContig false 16 (x 0) (x 1) 0)))) =
      some (.vFp (.misc (.sveContig false 16 (x 0) (x 1) 0))) := by decide +kernel
theorem sve_ld1w_roundtrip :
    decode? (encode (.vFp (.misc (.sveContig false 32 (x 0) (x 1) 0)))) =
      some (.vFp (.misc (.sveContig false 32 (x 0) (x 1) 0))) := by decide +kernel
theorem sve_ld1d_roundtrip :
    decode? (encode (.vFp (.misc (.sveContig false 64 (x 0) (x 1) 0)))) =
      some (.vFp (.misc (.sveContig false 64 (x 0) (x 1) 0))) := by decide +kernel
theorem sve_st1b_roundtrip :
    decode? (encode (.vFp (.misc (.sveContig true 8 (x 0) (x 1) 0)))) =
      some (.vFp (.misc (.sveContig true 8 (x 0) (x 1) 0))) := by decide +kernel
theorem sve_st1h_roundtrip :
    decode? (encode (.vFp (.misc (.sveContig true 16 (x 0) (x 1) 0)))) =
      some (.vFp (.misc (.sveContig true 16 (x 0) (x 1) 0))) := by decide +kernel
theorem sve_st1w_roundtrip :
    decode? (encode (.vFp (.misc (.sveContig true 32 (x 0) (x 1) 0)))) =
      some (.vFp (.misc (.sveContig true 32 (x 0) (x 1) 0))) := by decide +kernel
theorem sve_st1d_roundtrip :
    decode? (encode (.vFp (.misc (.sveContig true 64 (x 0) (x 1) 0)))) =
      some (.vFp (.misc (.sveContig true 64 (x 0) (x 1) 0))) := by decide +kernel
theorem sve_ld1w_z1_p1_x2_roundtrip :
    decode? (encode (.vFp (.misc (.sveContig false 32 (x 1) (x 2) 1)))) =
      some (.vFp (.misc (.sveContig false 32 (x 1) (x 2) 1))) := by decide +kernel

theorem ldarb_encodes :
    encode (.vFp (.misc (.atomicLoad 8 false (x 1) (x 2)))) = 0x08DFFC41 := by decide +kernel
theorem ldarh_encodes :
    encode (.vFp (.misc (.atomicLoad 16 false (x 1) (x 2)))) = 0x48DFFC41 := by decide +kernel
theorem stlrb_encodes :
    encode (.vFp (.misc (.atomicStore 8 false (x 1) (x 2)))) = 0x089FFC41 := by decide +kernel
theorem stlrh_encodes :
    encode (.vFp (.misc (.atomicStore 16 false (x 1) (x 2)))) = 0x489FFC41 := by decide +kernel
theorem ldxrb_encodes :
    encode (.vFp (.misc (.atomicExclLoad 8 false (x 1) (x 2)))) = 0x085F7C41 := by decide +kernel
theorem ldaxrb_encodes :
    encode (.vFp (.misc (.atomicExclLoad 8 true (x 1) (x 2)))) = 0x085FFC41 := by decide +kernel
theorem ldxrh_encodes :
    encode (.vFp (.misc (.atomicExclLoad 16 false (x 1) (x 2)))) = 0x485F7C41 := by decide +kernel
theorem ldaxrh_encodes :
    encode (.vFp (.misc (.atomicExclLoad 16 true (x 1) (x 2)))) = 0x485FFC41 := by decide +kernel
theorem stxrb_encodes :
    encode (.vFp (.misc (.atomicExclStore 8 false (x 3) (x 1) (x 2)))) = 0x08037C41 := by decide +kernel
theorem stlxrb_encodes :
    encode (.vFp (.misc (.atomicExclStore 8 true (x 3) (x 1) (x 2)))) = 0x0803FC41 := by decide +kernel
theorem stxrh_encodes :
    encode (.vFp (.misc (.atomicExclStore 16 false (x 3) (x 1) (x 2)))) = 0x48037C41 := by decide +kernel
theorem stlxrh_encodes :
    encode (.vFp (.misc (.atomicExclStore 16 true (x 3) (x 1) (x 2)))) = 0x4803FC41 := by decide +kernel
theorem ldaxr_w_encodes :
    encode (.vFp (.misc (.atomicExclLoad 32 true (x 1) (x 2)))) = 0x885FFC41 := by decide +kernel
theorem stlxr_w_encodes :
    encode (.vFp (.misc (.atomicExclStore 32 true (x 3) (x 1) (x 2)))) = 0x8803FC41 := by decide +kernel
theorem ldaxr_x_encodes :
    encode (.vFp (.misc (.atomicExclLoad 64 true (x 1) (x 2)))) = 0xC85FFC41 := by decide +kernel
theorem stlxr_x_encodes :
    encode (.vFp (.misc (.atomicExclStore 64 true (x 3) (x 1) (x 2)))) = 0xC803FC41 := by decide +kernel

theorem ldarb_roundtrip :
    decode? (encode (.vFp (.misc (.atomicLoad 8 false (x 1) (x 2))))) =
      some (.vFp (.misc (.atomicLoad 8 false (x 1) (x 2)))) := by decide +kernel
theorem ldarh_roundtrip :
    decode? (encode (.vFp (.misc (.atomicLoad 16 false (x 1) (x 2))))) =
      some (.vFp (.misc (.atomicLoad 16 false (x 1) (x 2)))) := by decide +kernel
theorem stlrb_roundtrip :
    decode? (encode (.vFp (.misc (.atomicStore 8 false (x 1) (x 2))))) =
      some (.vFp (.misc (.atomicStore 8 false (x 1) (x 2)))) := by decide +kernel
theorem stlrh_roundtrip :
    decode? (encode (.vFp (.misc (.atomicStore 16 false (x 1) (x 2))))) =
      some (.vFp (.misc (.atomicStore 16 false (x 1) (x 2)))) := by decide +kernel
theorem ldxrb_roundtrip :
    decode? (encode (.vFp (.misc (.atomicExclLoad 8 false (x 1) (x 2))))) =
      some (.vFp (.misc (.atomicExclLoad 8 false (x 1) (x 2)))) := by decide +kernel
theorem ldaxrb_roundtrip :
    decode? (encode (.vFp (.misc (.atomicExclLoad 8 true (x 1) (x 2))))) =
      some (.vFp (.misc (.atomicExclLoad 8 true (x 1) (x 2)))) := by decide +kernel
theorem ldxrh_roundtrip :
    decode? (encode (.vFp (.misc (.atomicExclLoad 16 false (x 1) (x 2))))) =
      some (.vFp (.misc (.atomicExclLoad 16 false (x 1) (x 2)))) := by decide +kernel
theorem ldaxrh_roundtrip :
    decode? (encode (.vFp (.misc (.atomicExclLoad 16 true (x 1) (x 2))))) =
      some (.vFp (.misc (.atomicExclLoad 16 true (x 1) (x 2)))) := by decide +kernel
theorem stxrb_roundtrip :
    decode? (encode (.vFp (.misc (.atomicExclStore 8 false (x 3) (x 1) (x 2))))) =
      some (.vFp (.misc (.atomicExclStore 8 false (x 3) (x 1) (x 2)))) := by decide +kernel
theorem stlxrb_roundtrip :
    decode? (encode (.vFp (.misc (.atomicExclStore 8 true (x 3) (x 1) (x 2))))) =
      some (.vFp (.misc (.atomicExclStore 8 true (x 3) (x 1) (x 2)))) := by decide +kernel
theorem stxrh_roundtrip :
    decode? (encode (.vFp (.misc (.atomicExclStore 16 false (x 3) (x 1) (x 2))))) =
      some (.vFp (.misc (.atomicExclStore 16 false (x 3) (x 1) (x 2)))) := by decide +kernel
theorem stlxrh_roundtrip :
    decode? (encode (.vFp (.misc (.atomicExclStore 16 true (x 3) (x 1) (x 2))))) =
      some (.vFp (.misc (.atomicExclStore 16 true (x 3) (x 1) (x 2)))) := by decide +kernel
theorem ldaxr_w_roundtrip :
    decode? (encode (.vFp (.misc (.atomicExclLoad 32 true (x 1) (x 2))))) =
      some (.vFp (.misc (.atomicExclLoad 32 true (x 1) (x 2)))) := by decide +kernel
theorem stlxr_w_roundtrip :
    decode? (encode (.vFp (.misc (.atomicExclStore 32 true (x 3) (x 1) (x 2))))) =
      some (.vFp (.misc (.atomicExclStore 32 true (x 3) (x 1) (x 2)))) := by decide +kernel
theorem ldaxr_x_roundtrip :
    decode? (encode (.vFp (.misc (.atomicExclLoad 64 true (x 1) (x 2))))) =
      some (.vFp (.misc (.atomicExclLoad 64 true (x 1) (x 2)))) := by decide +kernel
theorem stlxr_x_roundtrip :
    decode? (encode (.vFp (.misc (.atomicExclStore 64 true (x 3) (x 1) (x 2))))) =
      some (.vFp (.misc (.atomicExclStore 64 true (x 3) (x 1) (x 2)))) := by decide +kernel

theorem sve_ld1w_off1_encodes :
    encode (.vFp (.misc (.sveContigOff false 32 (x 0) (x 1) 0 1))) = 0xA541A020 := by decide +kernel
theorem sve_ld1w_offneg1_encodes :
    encode (.vFp (.misc (.sveContigOff false 32 (x 0) (x 1) 0 0xF))) = 0xA54FA020 := by decide +kernel
theorem sve_st1w_off2_encodes :
    encode (.vFp (.misc (.sveContigOff true 32 (x 0) (x 1) 0 2))) = 0xE542E020 := by decide +kernel
theorem sve_ptest_p0_p1_encodes :
    encode (.vFp (.misc (.svePtest 0 1))) = 0x2550C020 := by decide +kernel
theorem sve_ptest_p1_p0_encodes :
    encode (.vFp (.misc (.svePtest 1 0))) = 0x2550C400 := by decide +kernel
theorem sve_ptest_p8_p1_encodes :
    encode (.vFp (.misc (.svePtest 8 1))) = 0x2550E020 := by decide +kernel
theorem sve_ptest_p0_p8_encodes :
    encode (.vFp (.misc (.svePtest 0 8))) = 0x2550C100 := by decide +kernel
theorem sve_whilelt_s_encodes :
    encode (.vFp (.misc (.sveWhile true false 32 0 (x 1) (x 2)))) = 0x25A21420 := by decide +kernel
theorem sve_whilele_s_encodes :
    encode (.vFp (.misc (.sveWhile true true 32 0 (x 1) (x 2)))) = 0x25A21430 := by decide +kernel
theorem sve_whilelo_s_encodes :
    encode (.vFp (.misc (.sveWhile false false 32 0 (x 1) (x 2)))) = 0x25A21C20 := by decide +kernel
theorem sve_whilels_s_encodes :
    encode (.vFp (.misc (.sveWhile false true 32 0 (x 1) (x 2)))) = 0x25A21C30 := by decide +kernel
theorem sve_whilelt_d_p1_encodes :
    encode (.vFp (.misc (.sveWhile true false 64 1 (x 3) (x 4)))) = 0x25E41461 := by decide +kernel
theorem sve_whilelt_b_p3_encodes :
    encode (.vFp (.misc (.sveWhile true false 8 3 (x 7) (x 8)))) = 0x252814E3 := by decide +kernel
theorem sve_whilele_h_p3_encodes :
    encode (.vFp (.misc (.sveWhile true true 16 3 (x 7) (x 8)))) = 0x256814F3 := by decide +kernel
theorem sve_index_z0_s_encodes :
    encode (.vFp (.misc (.sveIndex 32 (x 0) (x 1) (x 2)))) = 0x04A24C20 := by decide +kernel
theorem sve_index_z0_d_encodes :
    encode (.vFp (.misc (.sveIndex 64 (x 0) (x 1) (x 2)))) = 0x04E24C20 := by decide +kernel
theorem sve_index_z0_b_encodes :
    encode (.vFp (.misc (.sveIndex 8 (x 0) (x 1) (x 2)))) = 0x04224C20 := by decide +kernel
theorem sve_index_z0_h_encodes :
    encode (.vFp (.misc (.sveIndex 16 (x 0) (x 1) (x 2)))) = 0x04624C20 := by decide +kernel

theorem sve_ld1w_off1_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigOff false 32 (x 0) (x 1) 0 1)))) =
      some (.vFp (.misc (.sveContigOff false 32 (x 0) (x 1) 0 1))) := by decide +kernel
theorem sve_ld1w_offneg1_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigOff false 32 (x 0) (x 1) 0 0xF)))) =
      some (.vFp (.misc (.sveContigOff false 32 (x 0) (x 1) 0 0xF))) := by decide +kernel
theorem sve_st1w_off2_roundtrip :
    decode? (encode (.vFp (.misc (.sveContigOff true 32 (x 0) (x 1) 0 2)))) =
      some (.vFp (.misc (.sveContigOff true 32 (x 0) (x 1) 0 2))) := by decide +kernel
theorem sve_ptest_roundtrip :
    decode? (encode (.vFp (.misc (.svePtest 8 1)))) =
      some (.vFp (.misc (.svePtest 8 1))) := by decide +kernel
theorem sve_whilelt_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveWhile true false 32 0 (x 1) (x 2))))) =
      some (.vFp (.misc (.sveWhile true false 32 0 (x 1) (x 2)))) := by decide +kernel
theorem sve_whilele_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveWhile true true 32 0 (x 1) (x 2))))) =
      some (.vFp (.misc (.sveWhile true true 32 0 (x 1) (x 2)))) := by decide +kernel
theorem sve_whilelo_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveWhile false false 32 0 (x 1) (x 2))))) =
      some (.vFp (.misc (.sveWhile false false 32 0 (x 1) (x 2)))) := by decide +kernel
theorem sve_whilels_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveWhile false true 32 0 (x 1) (x 2))))) =
      some (.vFp (.misc (.sveWhile false true 32 0 (x 1) (x 2)))) := by decide +kernel
theorem sve_index_z0_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveIndex 32 (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.sveIndex 32 (x 0) (x 1) (x 2)))) := by decide +kernel
theorem sve_index_z0_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveIndex 64 (x 0) (x 1) (x 2))))) =
      some (.vFp (.misc (.sveIndex 64 (x 0) (x 1) (x 2)))) := by decide +kernel

theorem sve_pred_add_s_encodes :
    encode (.vFp (.misc (.svePredBin 0 32 .add (x 0) (x 1)))) = 0x04800020 := by decide +kernel
theorem sve_pred_add_s_z2_encodes :
    encode (.vFp (.misc (.svePredBin 1 32 .add (x 2) (x 3)))) = 0x04800462 := by decide +kernel
theorem sve_pred_add_d_encodes :
    encode (.vFp (.misc (.svePredBin 1 64 .add (x 0) (x 2)))) = 0x04C00440 := by decide +kernel
theorem sve_pred_sub_s_encodes :
    encode (.vFp (.misc (.svePredBin 0 32 .sub (x 0) (x 1)))) = 0x04810020 := by decide +kernel
theorem sve_pred_and_d_encodes :
    encode (.vFp (.misc (.svePredBin 0 64 .and (x 0) (x 1)))) = 0x04DA0020 := by decide +kernel
theorem sve_pred_orr_d_encodes :
    encode (.vFp (.misc (.svePredBin 0 64 .orr (x 0) (x 1)))) = 0x04D80020 := by decide +kernel
theorem sve_pred_eor_d_encodes :
    encode (.vFp (.misc (.svePredBin 0 64 .eor (x 0) (x 1)))) = 0x04D90020 := by decide +kernel
theorem sve_pred_add_s_p2_encodes :
    encode (.vFp (.misc (.svePredBin 2 32 .add (x 1) (x 2)))) = 0x04800841 := by decide +kernel
theorem sve_add_imm_b_encodes :
    encode (.vFp (.misc (.sveImmArith false false 8 (x 0) 5))) = 0x2520C0A0 := by decide +kernel
theorem sve_add_imm_h_encodes :
    encode (.vFp (.misc (.sveImmArith false false 16 (x 0) 5))) = 0x2560C0A0 := by decide +kernel
theorem sve_add_imm_s_encodes :
    encode (.vFp (.misc (.sveImmArith false false 32 (x 0) 5))) = 0x25A0C0A0 := by decide +kernel
theorem sve_add_imm_d_encodes :
    encode (.vFp (.misc (.sveImmArith false false 64 (x 0) 5))) = 0x25E0C0A0 := by decide +kernel
theorem sve_add_imm_255_encodes :
    encode (.vFp (.misc (.sveImmArith false false 32 (x 1) 255))) = 0x25A0DFE1 := by decide +kernel
theorem sve_add_imm_h_171_encodes :
    encode (.vFp (.misc (.sveImmArith false false 16 (x 2) 171))) = 0x2560D562 := by decide +kernel
theorem sve_add_imm_shift_s_encodes :
    encode (.vFp (.misc (.sveImmArith false true 32 (x 0) 1))) = 0x25A0E020 := by decide +kernel
theorem sve_add_imm_shift512_encodes :
    encode (.vFp (.misc (.sveImmArith false true 32 (x 0) 2))) = 0x25A0E040 := by decide +kernel
theorem sve_add_imm_shift_d_encodes :
    encode (.vFp (.misc (.sveImmArith false true 64 (x 0) 255))) = 0x25E0FFE0 := by decide +kernel
theorem sve_sub_imm_s_encodes :
    encode (.vFp (.misc (.sveImmArith true false 32 (x 0) 7))) = 0x25A1C0E0 := by decide +kernel

theorem sve_pred_add_s_roundtrip :
    decode? (encode (.vFp (.misc (.svePredBin 0 32 .add (x 0) (x 1))))) =
      some (.vFp (.misc (.svePredBin 0 32 .add (x 0) (x 1)))) := by decide +kernel
theorem sve_pred_add_d_roundtrip :
    decode? (encode (.vFp (.misc (.svePredBin 1 64 .add (x 0) (x 2))))) =
      some (.vFp (.misc (.svePredBin 1 64 .add (x 0) (x 2)))) := by decide +kernel
theorem sve_pred_sub_s_roundtrip :
    decode? (encode (.vFp (.misc (.svePredBin 0 32 .sub (x 0) (x 1))))) =
      some (.vFp (.misc (.svePredBin 0 32 .sub (x 0) (x 1)))) := by decide +kernel
theorem sve_pred_and_d_roundtrip :
    decode? (encode (.vFp (.misc (.svePredBin 0 64 .and (x 0) (x 1))))) =
      some (.vFp (.misc (.svePredBin 0 64 .and (x 0) (x 1)))) := by decide +kernel
theorem sve_pred_orr_d_roundtrip :
    decode? (encode (.vFp (.misc (.svePredBin 0 64 .orr (x 0) (x 1))))) =
      some (.vFp (.misc (.svePredBin 0 64 .orr (x 0) (x 1)))) := by decide +kernel
theorem sve_pred_eor_d_roundtrip :
    decode? (encode (.vFp (.misc (.svePredBin 0 64 .eor (x 0) (x 1))))) =
      some (.vFp (.misc (.svePredBin 0 64 .eor (x 0) (x 1)))) := by decide +kernel
theorem sve_pred_add_s_p2_roundtrip :
    decode? (encode (.vFp (.misc (.svePredBin 2 32 .add (x 1) (x 2))))) =
      some (.vFp (.misc (.svePredBin 2 32 .add (x 1) (x 2)))) := by decide +kernel
theorem sve_add_imm_b_roundtrip :
    decode? (encode (.vFp (.misc (.sveImmArith false false 8 (x 0) 5)))) =
      some (.vFp (.misc (.sveImmArith false false 8 (x 0) 5))) := by decide +kernel
theorem sve_add_imm_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveImmArith false false 16 (x 0) 5)))) =
      some (.vFp (.misc (.sveImmArith false false 16 (x 0) 5))) := by decide +kernel
theorem sve_add_imm_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveImmArith false false 32 (x 0) 5)))) =
      some (.vFp (.misc (.sveImmArith false false 32 (x 0) 5))) := by decide +kernel
theorem sve_add_imm_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveImmArith false false 64 (x 0) 5)))) =
      some (.vFp (.misc (.sveImmArith false false 64 (x 0) 5))) := by decide +kernel
theorem sve_add_imm_shift_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveImmArith false true 32 (x 0) 1)))) =
      some (.vFp (.misc (.sveImmArith false true 32 (x 0) 1))) := by decide +kernel
theorem sve_add_imm_shift_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveImmArith false true 64 (x 0) 255)))) =
      some (.vFp (.misc (.sveImmArith false true 64 (x 0) 255))) := by decide +kernel
theorem sve_sub_imm_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveImmArith true false 32 (x 0) 7)))) =
      some (.vFp (.misc (.sveImmArith true false 32 (x 0) 7))) := by decide +kernel

theorem mrs_sp_el0_encodes : encode (.mrs (x 0) .spEl0) = 0xD5384100 := by decide +kernel
theorem msr_sp_el0_encodes : encode (.msr .spEl0 (x 0)) = 0xD5184100 := by decide +kernel
theorem mrs_sp_el1_encodes : encode (.mrs (x 0) .spEl1) = 0xD53C4100 := by decide +kernel
theorem msr_sp_el1_encodes : encode (.msr .spEl1 (x 0)) = 0xD51C4100 := by decide +kernel
theorem mrs_nzcv_encodes : encode (.mrs (x 0) .nzcv) = 0xD53B4200 := by decide +kernel
theorem msr_nzcv_encodes : encode (.msr .nzcv (x 0)) = 0xD51B4200 := by decide +kernel
theorem mrs_daif_encodes : encode (.mrs (x 0) .daif) = 0xD53B4220 := by decide +kernel
theorem msr_daif_encodes : encode (.msr .daif (x 0)) = 0xD51B4220 := by decide +kernel
theorem mrs_currentel_encodes : encode (.mrs (x 0) .currentEl) = 0xD5384240 := by decide +kernel
theorem mrs_spsel_encodes : encode (.mrs (x 0) .spsel) = 0xD5384200 := by decide +kernel
theorem msr_spsel_encodes : encode (.msr .spsel (x 0)) = 0xD5184200 := by decide +kernel
theorem mrs_cntvoff_el2_encodes : encode (.mrs (x 0) .cntvoffEl2) = 0xD53CE060 := by decide +kernel
theorem msr_cntvoff_el2_encodes : encode (.msr .cntvoffEl2 (x 0)) = 0xD51CE060 := by decide +kernel
theorem mrs_cnthctl_el2_encodes : encode (.mrs (x 0) .cnthctlEl2) = 0xD53CE100 := by decide +kernel
theorem msr_cnthctl_el2_encodes : encode (.msr .cnthctlEl2 (x 0)) = 0xD51CE100 := by decide +kernel
theorem mrs_sctlr_el2_encodes : encode (.mrs (x 0) .sctlrEl2) = 0xD53C1000 := by decide +kernel
theorem msr_sctlr_el2_encodes : encode (.msr .sctlrEl2 (x 0)) = 0xD51C1000 := by decide +kernel
theorem mrs_ttbr0_el2_encodes : encode (.mrs (x 0) .ttbr0El2) = 0xD53C2000 := by decide +kernel
theorem msr_ttbr0_el2_encodes : encode (.msr .ttbr0El2 (x 0)) = 0xD51C2000 := by decide +kernel
theorem mrs_tcr_el2_encodes : encode (.mrs (x 0) .tcrEl2) = 0xD53C2040 := by decide +kernel
theorem msr_tcr_el2_encodes : encode (.msr .tcrEl2 (x 0)) = 0xD51C2040 := by decide +kernel
theorem mrs_mair_el2_encodes : encode (.mrs (x 0) .mairEl2) = 0xD53CA200 := by decide +kernel
theorem msr_mair_el2_encodes : encode (.msr .mairEl2 (x 0)) = 0xD51CA200 := by decide +kernel
theorem mrs_vpidr_el2_encodes : encode (.mrs (x 0) .vpidrEl2) = 0xD53C0000 := by decide +kernel
theorem msr_vpidr_el2_encodes : encode (.msr .vpidrEl2 (x 0)) = 0xD51C0000 := by decide +kernel
theorem mrs_ich_hcr_el2_encodes : encode (.mrs (x 0) .ichHcrEl2) = 0xD53CCB00 := by decide +kernel
theorem msr_ich_hcr_el2_encodes : encode (.msr .ichHcrEl2 (x 0)) = 0xD51CCB00 := by decide +kernel
theorem mrs_ich_vmcr_el2_encodes : encode (.mrs (x 0) .ichVmcrEl2) = 0xD53CCBE0 := by decide +kernel
theorem msr_ich_vmcr_el2_encodes : encode (.msr .ichVmcrEl2 (x 0)) = 0xD51CCBE0 := by decide +kernel
theorem mrs_ich_lr0_el2_encodes : encode (.mrs (x 0) .ichLr0El2) = 0xD53CCC00 := by decide +kernel
theorem msr_ich_lr0_el2_encodes : encode (.msr .ichLr0El2 (x 0)) = 0xD51CCC00 := by decide +kernel
theorem mrs_ich_lr1_el2_encodes : encode (.mrs (x 0) .ichLr1El2) = 0xD53CCC20 := by decide +kernel
theorem msr_ich_lr1_el2_encodes : encode (.msr .ichLr1El2 (x 0)) = 0xD51CCC20 := by decide +kernel
theorem mrs_ich_lr2_el2_encodes : encode (.mrs (x 0) .ichLr2El2) = 0xD53CCC40 := by decide +kernel
theorem msr_ich_lr2_el2_encodes : encode (.msr .ichLr2El2 (x 0)) = 0xD51CCC40 := by decide +kernel
theorem mrs_ich_lr3_el2_encodes : encode (.mrs (x 0) .ichLr3El2) = 0xD53CCC60 := by decide +kernel
theorem msr_ich_lr3_el2_encodes : encode (.msr .ichLr3El2 (x 0)) = 0xD51CCC60 := by decide +kernel

theorem mrs_sp_el0_roundtrip :
    decode? (encode (.mrs (x 0) .spEl0)) = some (.mrs (x 0) .spEl0) := by decide +kernel
theorem msr_sp_el0_roundtrip :
    decode? (encode (.msr .spEl0 (x 0))) = some (.msr .spEl0 (x 0)) := by decide +kernel
theorem mrs_nzcv_roundtrip :
    decode? (encode (.mrs (x 0) .nzcv)) = some (.mrs (x 0) .nzcv) := by decide +kernel
theorem mrs_daif_roundtrip :
    decode? (encode (.mrs (x 0) .daif)) = some (.mrs (x 0) .daif) := by decide +kernel
theorem mrs_currentel_roundtrip :
    decode? (encode (.mrs (x 0) .currentEl)) = some (.mrs (x 0) .currentEl) := by decide +kernel
theorem msr_spsel_roundtrip :
    decode? (encode (.msr .spsel (x 0))) = some (.msr .spsel (x 0)) := by decide +kernel
theorem mrs_cntvoff_el2_roundtrip :
    decode? (encode (.mrs (x 0) .cntvoffEl2)) = some (.mrs (x 0) .cntvoffEl2) := by decide +kernel
theorem msr_cnthctl_el2_roundtrip :
    decode? (encode (.msr .cnthctlEl2 (x 0))) = some (.msr .cnthctlEl2 (x 0)) := by decide +kernel
theorem mrs_sctlr_el2_roundtrip :
    decode? (encode (.mrs (x 0) .sctlrEl2)) = some (.mrs (x 0) .sctlrEl2) := by decide +kernel
theorem mrs_ttbr0_el2_roundtrip :
    decode? (encode (.mrs (x 0) .ttbr0El2)) = some (.mrs (x 0) .ttbr0El2) := by decide +kernel
theorem mrs_tcr_el2_roundtrip :
    decode? (encode (.mrs (x 0) .tcrEl2)) = some (.mrs (x 0) .tcrEl2) := by decide +kernel
theorem mrs_mair_el2_roundtrip :
    decode? (encode (.mrs (x 0) .mairEl2)) = some (.mrs (x 0) .mairEl2) := by decide +kernel
theorem mrs_vpidr_el2_roundtrip :
    decode? (encode (.mrs (x 0) .vpidrEl2)) = some (.mrs (x 0) .vpidrEl2) := by decide +kernel
theorem msr_ich_hcr_el2_roundtrip :
    decode? (encode (.msr .ichHcrEl2 (x 0))) = some (.msr .ichHcrEl2 (x 0)) := by decide +kernel
theorem msr_ich_vmcr_el2_roundtrip :
    decode? (encode (.msr .ichVmcrEl2 (x 0))) = some (.msr .ichVmcrEl2 (x 0)) := by decide +kernel
theorem mrs_ich_lr0_el2_roundtrip :
    decode? (encode (.mrs (x 0) .ichLr0El2)) = some (.mrs (x 0) .ichLr0El2) := by decide +kernel
theorem msr_ich_lr3_el2_roundtrip :
    decode? (encode (.msr .ichLr3El2 (x 0))) = some (.msr .ichLr3El2 (x 0)) := by decide +kernel

theorem sve_pred_and_encodes :
    encode (.vFp (.misc (.svePredLogic .and 0 1 2 3))) = 0x25034440 := by decide +kernel
theorem sve_pred_and_p4_encodes :
    encode (.vFp (.misc (.svePredLogic .and 4 5 6 7))) = 0x250754C4 := by decide +kernel
theorem sve_pred_orr_encodes :
    encode (.vFp (.misc (.svePredLogic .orr 0 1 2 3))) = 0x25834440 := by decide +kernel
theorem sve_pred_eor_encodes :
    encode (.vFp (.misc (.svePredLogic .eor 0 1 2 3))) = 0x25034640 := by decide +kernel
theorem sve_pred_bic_encodes :
    encode (.vFp (.misc (.svePredLogic .bic 0 1 2 3))) = 0x25034450 := by decide +kernel
theorem sve_pred_not_alias_encodes :
    encode (.vFp (.misc (.svePredLogic .eor 0 1 2 1))) = 0x25014640 := by decide +kernel
theorem sve_uaddv_s_encodes :
    encode (.vFp (.misc (.sveReduceAdd true 32 (x 0) 0 (x 1)))) = 0x04812020 := by decide +kernel
theorem sve_uaddv_b_encodes :
    encode (.vFp (.misc (.sveReduceAdd true 8 (x 0) 0 (x 1)))) = 0x04012020 := by decide +kernel
theorem sve_uaddv_h_encodes :
    encode (.vFp (.misc (.sveReduceAdd true 16 (x 0) 0 (x 1)))) = 0x04412020 := by decide +kernel
theorem sve_uaddv_d_encodes :
    encode (.vFp (.misc (.sveReduceAdd true 64 (x 0) 0 (x 1)))) = 0x04C12020 := by decide +kernel
theorem sve_saddv_b_encodes :
    encode (.vFp (.misc (.sveReduceAdd false 8 (x 0) 0 (x 1)))) = 0x04002020 := by decide +kernel
theorem sve_saddv_h_encodes :
    encode (.vFp (.misc (.sveReduceAdd false 16 (x 0) 0 (x 1)))) = 0x04402020 := by decide +kernel
theorem sve_saddv_s_encodes :
    encode (.vFp (.misc (.sveReduceAdd false 32 (x 0) 0 (x 1)))) = 0x04802020 := by decide +kernel
theorem sve_uaddv_d3_p2_z4_encodes :
    encode (.vFp (.misc (.sveReduceAdd true 32 (x 3) 2 (x 4)))) = 0x04812883 := by decide +kernel
theorem sve_saddv_d2_p3_z5_encodes :
    encode (.vFp (.misc (.sveReduceAdd false 16 (x 2) 3 (x 5)))) = 0x04402CA2 := by decide +kernel
theorem sve_uaddv_d7_p7_z15_encodes :
    encode (.vFp (.misc (.sveReduceAdd true 64 (x 7) 7 (x 15)))) = 0x04C13DE7 := by decide +kernel

theorem sve_pred_and_roundtrip :
    decode? (encode (.vFp (.misc (.svePredLogic .and 0 1 2 3)))) =
      some (.vFp (.misc (.svePredLogic .and 0 1 2 3))) := by decide +kernel
theorem sve_pred_orr_roundtrip :
    decode? (encode (.vFp (.misc (.svePredLogic .orr 0 1 2 3)))) =
      some (.vFp (.misc (.svePredLogic .orr 0 1 2 3))) := by decide +kernel
theorem sve_pred_eor_roundtrip :
    decode? (encode (.vFp (.misc (.svePredLogic .eor 0 1 2 3)))) =
      some (.vFp (.misc (.svePredLogic .eor 0 1 2 3))) := by decide +kernel
theorem sve_pred_bic_roundtrip :
    decode? (encode (.vFp (.misc (.svePredLogic .bic 0 1 2 3)))) =
      some (.vFp (.misc (.svePredLogic .bic 0 1 2 3))) := by decide +kernel
theorem sve_uaddv_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveReduceAdd true 32 (x 0) 0 (x 1))))) =
      some (.vFp (.misc (.sveReduceAdd true 32 (x 0) 0 (x 1)))) := by decide +kernel
theorem sve_uaddv_d_roundtrip :
    decode? (encode (.vFp (.misc (.sveReduceAdd true 64 (x 0) 0 (x 1))))) =
      some (.vFp (.misc (.sveReduceAdd true 64 (x 0) 0 (x 1)))) := by decide +kernel
theorem sve_saddv_b_roundtrip :
    decode? (encode (.vFp (.misc (.sveReduceAdd false 8 (x 0) 0 (x 1))))) =
      some (.vFp (.misc (.sveReduceAdd false 8 (x 0) 0 (x 1)))) := by decide +kernel
theorem sve_saddv_h_roundtrip :
    decode? (encode (.vFp (.misc (.sveReduceAdd false 16 (x 0) 0 (x 1))))) =
      some (.vFp (.misc (.sveReduceAdd false 16 (x 0) 0 (x 1)))) := by decide +kernel
theorem sve_saddv_s_roundtrip :
    decode? (encode (.vFp (.misc (.sveReduceAdd false 32 (x 0) 0 (x 1))))) =
      some (.vFp (.misc (.sveReduceAdd false 32 (x 0) 0 (x 1)))) := by decide +kernel
