-- SPDX-License-Identifier: Apache-2.0
namespace Arm64

/-- AArch64 register index. `31` is `XZR` or `SP` depending on the instruction context. -/
abbrev Reg := Fin 32

def xzr : Reg := ⟨31, by decide⟩
def sp : Reg := ⟨31, by decide⟩

def x (n : Nat) : Reg := ⟨n % 32, Nat.mod_lt _ (by decide)⟩

inductive Cond where
  | eq | ne | cs | cc | mi | pl | vs | vc
  | hi | ls | ge | lt | gt | le | al
deriving DecidableEq, Repr, Inhabited

inductive FMinMaxSKind where
  | fmax | fmin | fmaxnm | fminnm
deriving DecidableEq, Repr, Inhabited

inductive FRintSKind where
  | n | p | m | z | a | x | i
deriving DecidableEq, Repr, Inhabited

inductive FCvtIntSKind where
  | ns | nu | ps | pu | ms | mu | as | au
deriving DecidableEq, Repr, Inhabited

inductive VecSize where
  | b16 | b8 | h8 | h4 | s4 | s2 | d2
deriving DecidableEq, Repr, Inhabited

inductive VMinMaxKind where
  | smax | smin | umax | umin
deriving DecidableEq, Repr, Inhabited

inductive VHAddSubKind where
  | shadd | uhadd | srhadd | urhadd | shsub | uhsub
deriving DecidableEq, Repr, Inhabited

inductive VModImmKind where
  | mvni | mvniMsl | orr | bic
deriving DecidableEq, Repr, Inhabited

inductive VSatKind where
  | sqadd | uqadd | sqsub | uqsub | sabd | uabd
deriving DecidableEq, Repr, Inhabited

inductive VSqxtnKind where
  | sqxtn | uqxtn | sqxtun
deriving DecidableEq, Repr, Inhabited

inductive VSatUnaryKind where
  | sqabs | sqneg | suqadd | usqadd | clz | cls
deriving DecidableEq, Repr, Inhabited

inductive VCmpKind where
  | cmeq | cmgt | cmge | cmhi | cmhs | cmtst
deriving DecidableEq, Repr, Inhabited

inductive VShiftKind where
  | shl | sshr | ushr | ssra | usra | srsra | ursra
  | srshr | urshr | sqshl | uqshl | sqshlu | sri | sli
deriving DecidableEq, Repr, Inhabited

inductive VNarrowShiftKind where
  | sqshrn | uqshrn | sqrshrn | uqrshrn | sqshrun | sqrshrun | shrn | rshrn
deriving DecidableEq, Repr, Inhabited

inductive VUnaryKind where
  | not | neg | abs | rbit
deriving DecidableEq, Repr, Inhabited

inductive VecFpBinKind where
  | fadd | fsub | fmul | fdiv | fmax | fmin | fmaxnm | fminnm
deriving DecidableEq, Repr, Inhabited

inductive SveFpImmOp where
  | fadd | fsub | fsubr | fmul | fmaxnm | fminnm | fmax | fmin
deriving DecidableEq, Repr, Inhabited

inductive VecFpUnaryKind where
  | fabs | fneg | fsqrt
deriving DecidableEq, Repr, Inhabited

/-- SVE reciprocal-estimate instruction kind: predicated FRECPX, or
    unpredicated FRECPE/FRSQRTE. -/
inductive SveFrecpKind where
  | frecpx | frecpe | frsqrte
deriving DecidableEq, Repr, Inhabited

inductive VecFpCvtKind where
  | scvtf | ucvtf | fcvtzs | fcvtzu
deriving DecidableEq, Repr, Inhabited

inductive VCmpZeroKind where
  | cmeq | cmge | cmgt | cmle | cmlt
deriving DecidableEq, Repr, Inhabited

inductive VecFpCmpKind where
  | fcmeq | fcmgt | fcmge | facge | facgt | fcmle | fcmlt
deriving DecidableEq, Repr, Inhabited

inductive VBitSelectKind where
  | bsl | bit | bif
deriving DecidableEq, Repr, Inhabited

inductive ScalarIntCvtKind where
  | ns | nu | ps | pu | ms | mu | as | au | zs | zu
deriving DecidableEq, Repr, Inhabited

inductive FpMemMode where
  | unscaled | post | pre | offset | noAlloc
deriving DecidableEq, Repr, Inhabited

inductive PairMode where
  | offset | pre | post | noAlloc
deriving DecidableEq, Repr, Inhabited

inductive BitOpKind where
  | clz | cls | rbit | rev16 | rev32 | rev
  | cnt | ctz | abs
deriving DecidableEq, Repr, Inhabited

inductive BarrierKind where
  | dmb | dsb | isb | sb
  | wfet | wfit
  | brb
deriving DecidableEq, Repr, Inhabited

inductive LogicImmKind where
  | and | orr | eor | ands
deriving DecidableEq, Repr, Inhabited

inductive AtomicOp where
  | swp | ldadd | ldclr | ldeor | ldset | ldsmax | ldsmin | ldumax | ldumin
deriving DecidableEq, Repr, Inhabited

inductive SveLogicKind where
  | and | orr | eor
deriving DecidableEq, Repr, Inhabited

inductive SvePredBinKind where
  | add | sub | and | orr | eor
  | smax | smin | umax | umin
deriving DecidableEq, Repr, Inhabited

inductive SvePredLogicKind where
  | and | orr | eor | bic
  | nand | nor | orn
deriving DecidableEq, Repr, Inhabited

inductive SvePredBreakKind where
  | brkas | brkbs | brkn | brkns
  | brkpa | brkpb | brkpas | brkpbs
deriving DecidableEq, Repr, Inhabited

inductive SveShiftKind where
  | lsl | lsr | asr
deriving DecidableEq, Repr, Inhabited

inductive SveImmShiftKind where
  | lsl | lsr | asr | sqshl | uqshl | sqshlu
deriving DecidableEq, Repr, Inhabited

inductive SveCmpKind where
  | eq | ne | gt | ge | hi | hs | lt | le | lo | ls
deriving DecidableEq, Repr, Inhabited

inductive SveUnaryKind where
  | sabs | sneg | scls | sclz | scnt | snot | srbit
deriving DecidableEq, Repr, Inhabited

inductive SveFpCrossOp where
  | fcvt | scvtf | ucvtf | fcvtzs | fcvtzu
deriving DecidableEq, Repr, Inhabited

inductive SvePermKind where
  | zip1 | zip2 | uzp1 | uzp2 | trn1 | trn2
deriving DecidableEq, Repr, Inhabited

inductive SveMmlaKind where
  | smmla | ummla | usmmla
deriving DecidableEq, Repr, Inhabited

inductive SveBitpermKind where
  | bext | bdep | bgrp
deriving DecidableEq, Repr, Inhabited

inductive SveSatKind where
  | sqadd | uqadd | sqsub | uqsub
deriving DecidableEq, Repr, Inhabited

inductive SveFpFmaKind where
  | fmla | fmls | fmad | fmsb | fnmla | fnmls | fnmad | fnmsb
deriving DecidableEq, Repr, Inhabited

inductive SveFpCmpKind where
  | eq | ne | ge | gt | lt | le | uo | acge | acgt
deriving DecidableEq, Repr, Inhabited

inductive SvePairKind where
  | add
  | smax
  | smin
  | umax
  | umin
deriving DecidableEq, Repr, Inhabited

inductive SveSqxtnKind where
  | sqxtn
  | uqxtn
  | sqxtun
deriving DecidableEq, Repr, Inhabited

inductive SveBitwiseKind where
  | bsl | bsl1n | bsl2n | nbsl | bcax
deriving DecidableEq, Repr, Inhabited

inductive VPermKind where
  | uzp1 | uzp2 | zip1 | zip2 | trn1 | trn2
deriving DecidableEq, Repr, Inhabited

inductive CondSelKind where
  | csel | csinc | csinv | csneg
deriving DecidableEq, Repr, Inhabited

inductive VReduceKind where
  | addv | smaxv | sminv | umaxv | uminv | fmaxv | fminv | fmaxnmv | fminnmv
deriving DecidableEq, Repr, Inhabited

inductive SveTrigOp where
  | ftsmul (zd zn zm : Reg)
  | ftssel (zd zn zm : Reg)
  | ftmad (imm : UInt32) (zdn zm : Reg)
deriving DecidableEq, Repr, Inhabited

inductive SveBfDotOp where
  | vectors
  | indexed (index : UInt32)
deriving DecidableEq, Repr, Inhabited

inductive SveSelKind where
  | single (bits : UInt32) (pg : UInt32) (zd zn zm : Reg)
  | multi (bits : UInt32) (nreg : UInt32) (pn : UInt32)
      (zd zn zm : Reg)
deriving DecidableEq, Repr, Inhabited

inductive SvePredCountOp where
  | cntp (bits : UInt32) (xd : Reg) (pg pn : UInt32)
  | cntpCounter (bits : UInt32) (xd : Reg) (pn : UInt32) (width : UInt32)
  | pext (bits : UInt32) (pd pn part : UInt32) (pair : Bool)
  | whileCounter (signed orEqual lowToHigh : Bool) (bits width : UInt32)
      (pn : UInt32) (rn rm : Reg)
deriving DecidableEq, Repr, Inhabited

/-- Offset form for SME2 strided multi-vector loads/stores. The immediate
    encoding stores the signed imm4 field in units of nreg * VL bytes. -/
inductive SmeStrideOffset where
  | imm (imm4 : UInt32)
  | reg (rm : Reg)
deriving DecidableEq, Repr, Inhabited

inductive SmeMultiVecOp where
  | add | smax | smin | umax | umin | sqdmulh | srshl | urshl
  | fmax | fmin | fmaxnm | fminnm | fscale
  | famax | famin
  | bfmax | bfmin | bfmaxnm | bfminnm | bfscale
deriving DecidableEq, Repr, Inhabited

inductive SmeMultiVec3Op where
  | fmul | bfmul
deriving DecidableEq, Repr, Inhabited

inductive SmeClampKind where
  | fclamp | sclamp | uclamp | bfclamp
deriving DecidableEq, Repr, Inhabited

inductive SmeCvtKind where
  | fcvtzs | fcvtzu | scvtf | ucvtf | frinta | frintm | frintn | frintp
deriving DecidableEq, Repr, Inhabited

inductive SmeUnpkKind where
  | sunpk | uunpk
deriving DecidableEq, Repr, Inhabited

inductive SmeZipUzpKind where
  | zip | uzp
deriving DecidableEq, Repr, Inhabited

inductive SmeZaArithKind where
  | add | sub
deriving DecidableEq, Repr, Inhabited

inductive SmeZaArithForm where
  | zzv | zzw | zw
deriving DecidableEq, Repr, Inhabited

inductive SmeZaDotKind where
  | sdot | udot | sudot | usdot | bfdot | fdot | fp8dot16 | fp8dot32
deriving DecidableEq, Repr, Inhabited

inductive SmeZaDotForm where
  | zzv | zzw
deriving DecidableEq, Repr, Inhabited

inductive SmeZaFmaKind where
  | fmla | fmls | fmlaHalf | fmlsHalf | bfmla | bfmls
deriving DecidableEq, Repr, Inhabited

inductive SmeZaFpArithKind where
  | fadd | fsub | bfadd | bfsub
deriving DecidableEq, Repr, Inhabited

inductive SmeZaWideKind where
  | smlal | umlal | smlsl | umlsl | sumlal | usmlal
deriving DecidableEq, Repr, Inhabited

inductive SmeZaFmlalKind where
  | fmlal | fmlsl
deriving DecidableEq, Repr, Inhabited

inductive SmeMop4Kind where
  | smop4a | smop4s | umop4a | umop4s
  | sumop4a | sumop4s | usmop4a | usmop4s
deriving DecidableEq, Repr, Inhabited

inductive SmeFvdotKind where
  | f16 | b32 | t32 | f16f32
deriving DecidableEq, Repr, Inhabited

inductive SmeVdotKind where
  | svdot32 | uvdot32 | suvdot32 | usvdot32
  | svdot64 | uvdot64
  | svdot2 | uvdot2 | bfvdot
deriving DecidableEq, Repr, Inhabited

inductive SveQvKind where
  | add | bitAnd | bitOr | bitEor
  | smax | smin | umax | umin
  | fadd | fmax | fmin | fmaxnm | fminnm
deriving DecidableEq, Repr, Inhabited

inductive VSha1Kind where
  | sha1c | sha1p | sha1m
deriving DecidableEq, Repr, Inhabited

inductive VSm3TtKind where
  | tt1a | tt1b | tt2a | tt2b
deriving DecidableEq, Repr, Inhabited

inductive VSqdmulhKind where
  | sqdmulh | sqrdmulh | sqrdmlah | sqrdmlsh
deriving DecidableEq, Repr, Inhabited

inductive VSqdmullKind where
  | sqdmull | sqdmlal | sqdmlsl
deriving DecidableEq, Repr, Inhabited

inductive MteMemKind where
  | stg | stzg | st2g | stz2g | ldg | stgm | stzgm | ldgm
deriving DecidableEq, Repr, Inhabited

inductive PauthKeyKind where
  | ia | ib | da | db | ga
deriving DecidableEq, Repr, Inhabited

inductive PauthOp where
  | pacia | pacib | pacda | pacdb
  | autia | autib | autda | autdb
  | paciza | pacizb | pacdza | pacdzb
  | autiza | autizb | autdza | autdzb
  | xpaci | xpacd
  | pacga
  | pacia1716 | pacib1716 | autia1716 | autib1716
  | paciasp | pacibsp | autiasp | autibsp
  | paciaz | pacibz | autiaz | autibz
  | xpaclri
  | pacia171615 | pacib171615 | autia171615 | autib171615
  | paciasppc | pacibsppc | pacnbiasppc | pacnbibsppc
  | autiasppc | autibsppc
  | autiasppcr | autibsppcr
deriving DecidableEq, Repr, Inhabited

def PauthOp.isTwoModifier : PauthOp → Bool
  | .pacia171615 | .pacib171615 | .autia171615 | .autib171615
  | .paciasppc | .pacibsppc | .pacnbiasppc | .pacnbibsppc
  | .autiasppc | .autibsppc
  | .autiasppcr | .autibsppcr => true
  | _ => false

def PauthOp.usesPcSecond : PauthOp → Bool
  | .paciasppc | .pacibsppc | .pacnbiasppc | .pacnbibsppc => true
  | _ => false

inductive PauthBranchOp where
  | braa | brab | blraa | blrab
  | braaz | brabz | blraaz | blrabz
deriving DecidableEq, Repr, Inhabited

def PauthBranchOp.isLink : PauthBranchOp → Bool
  | .blraa | .blrab | .blraaz | .blrabz => true
  | _ => false

def PauthBranchOp.isKeyB : PauthBranchOp → Bool
  | .brab | .blrab | .brabz | .blrabz => true
  | _ => false

def PauthBranchOp.isZeroModifier : PauthBranchOp → Bool
  | .braaz | .brabz | .blraaz | .blrabz => true
  | _ => false

inductive SveQvPermKind where
  | zipq1 | zipq2 | uzpq1 | uzpq2 | tblq | tbxq
deriving DecidableEq, Repr, Inhabited

inductive SmeFp8CvtKind where
  | fcvt16 | bfcvt16 | fcvt32 | fcvtn32
deriving DecidableEq, Repr, Inhabited

inductive SmeFp8WidenKind where
  | f1cvt | f2cvt | f1cvtl | f2cvtl
  | bf1cvt | bf2cvt | bf1cvtl | bf2cvtl
deriving DecidableEq, Repr, Inhabited

inductive SveFp8CvtKind where
  | f1cvt | f2cvt | f1cvtlt | f2cvtlt
  | bf1cvt | bf2cvt | bf1cvtlt | bf2cvtlt
  | fcvtn | bfcvtn | fcvtnt | fcvtnb
deriving DecidableEq, Repr, Inhabited

inductive SmeFpCvtWidenKind where
  | fcvt | fcvtl
deriving DecidableEq, Repr, Inhabited

inductive SmeFpCvtNarrowKind where
  | fcvtn | bfcvt | bfcvtn
deriving DecidableEq, Repr, Inhabited

inductive SmeSatNarrowKind where
  | sqcvt | sqcvtu | uqcvt
  | sqcvtn | sqcvtun | uqcvtn
deriving DecidableEq, Repr, Inhabited

inductive SmeSatShiftNarrowKind where
  | sqrshr | sqrshrn | sqrshru | sqrshrun | uqrshr | uqrshrn
deriving DecidableEq, Repr, Inhabited

inductive SmeStmopaKind where
  | stmopa | utmopa | sutmopa | ustmopa
deriving DecidableEq, Repr, Inhabited

inductive SmeTmopFpKind where
  | ftmopaH | ftmopaS | bftmopaH | ftmopaW | bftmopaW
deriving DecidableEq, Repr, Inhabited

/-- FEAT_MOPS memory copy/set kind. -/
inductive MopsKind where
  | cpyf | cpy | set | setg
deriving DecidableEq, Repr, Inhabited

/-- FEAT_MOPS prologue/main/epilogue stage. -/
inductive MopsStage where
  | prologue | main | epilogue
deriving DecidableEq, Repr, Inhabited

/-- FEAT_LSE128 128-bit pair atomic operation. -/
inductive Lse128Op where
  | swpp | ldclrp | ldsetp
deriving DecidableEq, Repr, Inhabited

/-- FEAT_THE read-check-write operation kind. -/
inductive RcwOp where
  | set | clr | swp | cas
deriving DecidableEq, Repr, Inhabited

/-- FEAT_BTI branch target identification hint kinds. -/
inductive BtiOp where
  | none
  | c
  | j
  | jc
deriving DecidableEq, Repr, Inhabited

/-- PSTATE fields writable by MSR (immediate) modeled here. -/
inductive PstateImmField where
  | pan
  | uao
  | dit
  | ssbs
  | allint
  | daifset
  | daifclr
  | spsel
deriving DecidableEq, Repr, Inhabited

/-- FEAT_FlagM / FEAT_FlagM2 condition-flag manipulation instructions. -/
inductive CondFlagOp where
  | cfinv | axflag | xaflag
deriving DecidableEq, Repr, Inhabited

/-- AArch64 address-translation (AT) system instructions. -/
inductive AtOp where
  | s1e1r | s1e1w | s1e1rp | s1e1wp
  | s1e0r | s1e0w
  | s1e2r | s1e2w
  | s1e3r | s1e3w
  | s12e1r | s12e1w | s12e0r | s12e0w
deriving DecidableEq, Repr, Inhabited

def AtOp.toEncoding : AtOp → UInt32
  | .s1e1r => 0xD5087800
  | .s1e1w => 0xD5087820
  | .s1e0r => 0xD5087840
  | .s1e0w => 0xD5087860
  | .s1e1rp => 0xD5087900
  | .s1e1wp => 0xD5087920
  | .s1e2r => 0xD50C7800
  | .s1e2w => 0xD50C7820
  | .s1e3r => 0xD50E7800
  | .s1e3w => 0xD50E7820
  | .s12e1r => 0xD50C7880
  | .s12e1w => 0xD50C78A0
  | .s12e0r => 0xD50C78C0
  | .s12e0w => 0xD50C78E0

/-- FEAT_GCS instructions and SYS/SYSL aliases. -/
inductive GcsOp where
  | barrier
  | chkfeat
  | str (isUnpriv : Bool) (rt rn : Reg)
  | pushm (rt : Reg)
  | pushx
  | popx
  | popcx
  | popm (rt : Reg)
  | ss1 (rt : Reg)
  | ss2 (rt : Reg)
deriving DecidableEq, Repr, Inhabited

inductive VIntByElemKind where
  | mul | mla | mls
deriving DecidableEq, Repr, Inhabited

inductive VFpByElemKind where
  | fmla | fmls | fmul | fmulx
deriving DecidableEq, Repr, Inhabited

inductive FpScalarHKind where
  | fadd | fsub | fmul | fdiv | fmax | fmin | fmaxnm | fminnm
  | fabs | fneg | fsqrt
  | fmadd | fmsub | fnmadd | fnmsub
deriving DecidableEq, Repr, Inhabited

inductive FpHalfCvtKind where
  | hFromS | hFromD | sFromH | dFromH
deriving DecidableEq, Repr, Inhabited

inductive FpHIntCvtKind where
  | scvtfW | scvtfX | ucvtfW | ucvtfX
  | fcvtzsW | fcvtzsX | fcvtzuW | fcvtzuX
deriving DecidableEq, Repr, Inhabited

inductive VFpRecpKind where
  | fmulx | frecps | frsqrts
deriving DecidableEq, Repr, Inhabited

/-- FEAT_SPECRES / FEAT_SPECRES2 prediction-restriction SYS aliases. -/
inductive PredRctxKind where
  | cfp | dvp | cpp | cosp
deriving DecidableEq, Repr, Inhabited

/-- Extended SME/SVE operation constructors (kept in a nested inductive to
    stay within the runtime constructor-tag budget for `SmeZtOp`). -/
inductive SveBfArithKind where
  | add | sub | mul | max | maxnm | min | minnm
deriving DecidableEq, Repr, Inhabited

inductive SveFdotKind where
  | f16 | fp8ToFp16 | fp8ToFp32
deriving DecidableEq, Repr, Inhabited

inductive FpAtomicOp where
  | fadd | fmax | fmaxnm | fmin | fminnm
  | bfadd | bfmax | bfmaxnm | bfmin | bfminnm
deriving DecidableEq, Repr, Inhabited

inductive SmeZtExtOp where
  | mlalIdx (unsigned subtract top : Bool) (bits : UInt32)
      (zda zn zm : Reg) (index : UInt32)
  | sqdmlalIdx (subtract top : Bool) (bits : UInt32)
      (zda zn zm : Reg) (index : UInt32)
  | sqrdmlIdx (subtract : Bool) (bits : UInt32)
      (zda zn zm : Reg) (index : UInt32)
  | subltb (bits : UInt32) (zd zn zm : Reg)
  | pmlal (zda zn zm : Reg)
  | vCmpZero (kind : VCmpZeroKind) (size : VecSize) (rd rn : Reg)
  | vLdapStl1 (isLoad index : Bool) (rt rn : Reg)
  | zaBfmlal (isSub : Bool) (form : SmeZaDotForm) (nreg : UInt32)
      (wv : Reg) (offset : UInt32) (zn zm : Reg)
  | zaBfmlalIdx (isSub : Bool) (nreg : UInt32) (wv : Reg)
      (offset : UInt32) (zn zm : Reg) (index : UInt32)
  | sveAddSubWide (unsigned subtract top : Bool) (bits : UInt32)
      (zd zn zm : Reg)
  | sveFp8Fmlall (sel : UInt32) (zda zn zm : Reg)
  | sveFp8FmlallIdx (sel : UInt32) (zda zn zm : Reg) (index : UInt32)
  | atomicFp (isStore : Bool) (op : FpAtomicOp) (bits : UInt32)
      (acquire release : Bool) (rs rt rn : Reg)
  | sveFdot (kind : SveFdotKind) (indexed : Bool) (index : UInt32)
      (zda zn zm : Reg)
  | sveFp8Fmlal (top indexed : Bool) (index : UInt32)
      (zda zn zm : Reg)
  | sveFpWideningFmaIdx (bf16 sub top : Bool) (index : UInt32)
      (zda zn zm : Reg)
  | sveExpand (bits : UInt32) (pg : UInt32) (zd zn : Reg)
  | vFp8Dot (is16 isElem q : Bool) (index : UInt32)
      (vd vn vm : Reg)
  | vFp8Fmmla (is16 : Bool) (vd vn vm : Reg)
  | vFp8CvtW (bf16 src2 upper : Bool) (vd vn : Reg)
  | vFp8Narrow16 (q : Bool) (vd vn vm : Reg)
  | vFp8Narrow32 (q : Bool) (vd vn vm : Reg)
  | sveCountVec (isDec : Bool) (bits : UInt32) (zd : Reg)
      (pattern imm4 : UInt32)
  | sveCtermne (bits : UInt32) (rn rm : Reg)
  | sveBfUnpred (kind : SveBfArithKind) (zd zn zm : Reg)
  | sveBfPred (kind : SveBfArithKind) (pg : UInt32) (zdn zm : Reg)
  | sveBfFma (isSub : Bool) (pg : UInt32) (zda zn zm : Reg)
  | sveBfFmaIdx (isSub : Bool) (index : UInt32) (zda zn zm : Reg)
  | udf (imm16 : UInt32)
  | dcps (level : UInt32) (imm16 : UInt32)
  | drps
  | apas (rt : Reg)
deriving DecidableEq, Repr, Inhabited

inductive SmeZtOp where
  | loadMem (rn : Reg)
  | storeMem (rn : Reg)
  | arrayMem (isStore : Bool) (wv : Reg) (offset : UInt32) (rn : Reg)
  | mop4 (kind : SmeMop4Kind) (bits srcBits nreg mreg : UInt32)
      (zn zm : Reg) (da : UInt32)
  | stmopa (kind : SmeStmopaKind) (srcBits : UInt32)
      (zn zm zk : Reg) (index da : UInt32)
  | tmop (kind : SmeTmopFpKind) (zn zm zk : Reg) (index da : UInt32)
  | fpMop4 (isBf isSub widening : Bool) (srcBits bits nreg mreg : UInt32)
      (zn zm : Reg) (da : UInt32)
  | fp8Mop4 (bits nreg mreg : UInt32) (zn zm : Reg) (da : UInt32)
  | fp8Tmop (bits : UInt32) (zn zm zk : Reg) (index da : UInt32)
  | fp8Mopa (bits : UInt32) (tile : UInt32) (pg1 pg2 : UInt32)
      (zn zm : Reg)
  | bmop (isSub : Bool) (tile : UInt32) (pg1 pg2 : UInt32)
      (zn zm : Reg)
  | aes2 (decrypt : Bool) (nreg : UInt32) (dn zm : Reg) (index : UInt32)
  | fvdot (kind : SmeFvdotKind) (wv : Reg) (offset : UInt32)
      (zn zm : Reg) (index : UInt32)
  | vdot (kind : SmeVdotKind) (wv : Reg) (offset : UInt32)
      (zn zm : Reg) (index : UInt32)
  | fp8Cvt (kind : SmeFp8CvtKind) (zd zn : Reg)
  | fp8Widen (kind : SmeFp8WidenKind) (zd zn : Reg)
  | sveFp8Cvt (kind : SveFp8CvtKind) (zd zn : Reg)
  | sveQv (kind : SveQvKind) (bits pg : UInt32) (vd zn : Reg)
  | sveDupq (bits index : UInt32) (zd zn : Reg)
  | sveExtq (imm4 : UInt32) (zdn zm : Reg)
  | sveQvPerm (kind : SveQvPermKind) (bits : UInt32) (zd zn zm : Reg)
  | sveQMemVec (isStore : Bool) (zt zn rm : Reg) (pg : UInt32)
  | sveQContigMulti (isStore : Bool) (nreg : UInt32) (zt rn : Reg) (pg : UInt32)
      (isReg : Bool) (offset : Reg) (imm4 : UInt32)
  | sveContigNtVec (isStore signed : Bool) (esize msize : UInt32)
      (zt zn rm : Reg) (pg : UInt32)
  | svePmovPred (esize imm pd : UInt32) (zn : Reg)
  | svePmovVec (esize imm : UInt32) (zd : Reg) (pn : UInt32)
  | svePsel (bits imm pd pn pm : UInt32) (wv : Reg)
  | sveRevd (zeroing : Bool) (pg : UInt32) (zd zn : Reg)
  | svePfirst (pg pdn : UInt32)
  | svePnext (bits pv pdn : UInt32)
  | sveCtermeq (bits : UInt32) (rn rm : Reg)
  | sveWhileMem (isRead : Bool) (bits pd : UInt32) (rn rm : Reg)
  | sveClamp3 (kind : SmeClampKind) (bits : UInt32) (zd zn zm : Reg)
  | sveFamaxMin (isMax : Bool) (bits pg : UInt32) (zdn zm : Reg)
  | vAesRound (decrypt : Bool) (vd vn : Reg)
  | vAesMix (inverse : Bool) (vd vn : Reg)
  | vSm4e (vd vn : Reg)
  | vSm4ekey (zd vn vm : Reg)
  | vPmull (q wide : Bool) (vd vn vm : Reg)
  | vSha1Round (kind : VSha1Kind) (qd sn vm : Reg)
  | vSha1H (sd sn : Reg)
  | vSha1Su0 (vd vn vm : Reg)
  | vSha1Su1 (vd vn : Reg)
  | vSha256Hash (isH2 : Bool) (qd qn vm : Reg)
  | vSha256Su0 (vd vn : Reg)
  | vSha256Su1 (vd vn vm : Reg)
  | vSm3Ss1 (vd vn vm va : Reg)
  | vSm3Tt (kind : VSm3TtKind) (imm2 : UInt32) (vd vn vm : Reg)
  | vSm3PartW (isPart2 : Bool) (vd vn vm : Reg)
  | vSha512H (isH2 : Bool) (qd qn vm : Reg)
  | vSha512Su0 (vd vn : Reg)
  | vSha512Su1 (vd vn vm : Reg)
  | vEor3 (vd vn vm va : Reg)
  | vBcax (vd vn vm va : Reg)
  | vRax1 (vd vn vm : Reg)
  | vXar (imm6 : UInt32) (vd vn vm : Reg)
  | vTbl (isTbx q : Bool) (numTables : UInt32) (rd rn rm : Reg)
  | vDotProd (isSigned indexed q : Bool) (index : UInt32) (vd vn vm : Reg)
  | vSqdmulh (kind : VSqdmulhKind) (bits : UInt32) (q : Bool) (vd vn vm : Reg)
  | vSqdmull (kind : VSqdmullKind) (isHigh : Bool) (srcBits : UInt32) (vd vn vm : Reg)
  | vFmlal (isSub isUpper q : Bool) (vd vn vm : Reg)
  | vMmla (kind : SveMmlaKind) (vd vn vm : Reg)
  | vFcadd (rot270 : Bool) (bits : UInt32) (q : Bool) (vd vn vm : Reg)
  | vFcmla (bits : UInt32) (q : Bool) (rot : UInt32) (vd vn vm : Reg)
  | vBfDot (indexed q : Bool) (index : UInt32) (vd vn vm : Reg)
  | vBfMmla (vd vn vm : Reg)
  | vBfCvtScalar (hd sn : Reg)
  | vBfCvtN (isN2 : Bool) (vd vn : Reg)
  | vFcmlaIdx (bits : UInt32) (q : Bool) (index rot : UInt32)
      (vd vn vm : Reg)
  | vFpByElem (kind : VFpByElemKind) (bits : UInt32) (q : Bool)
      (index : UInt32) (vd vn vm : Reg)
  | vFpByElemScalar (kind : VFpByElemKind) (bits : UInt32)
      (index : UInt32) (hd sn vm : Reg)
  | vFpScalarH (op : FpScalarHKind) (rd rn rm ra : Reg)
  | vFpScalarHCompare (isZero raising : Bool) (rn rm : Reg)
  | vFpScalarHRint (mode : FRintSKind) (rd rn : Reg)
  | vFpScalarHMove (rd rn : Reg)
  | vFpScalarHCvt (kind : FpHalfCvtKind) (rd rn : Reg)
  | vFpScalarHIntCvt (kind : FpHIntCvtKind) (rd rn : Reg)
  | vFpScalarHRoundCvt (mode : FCvtIntSKind) (is64 : Bool)
      (rd rn : Reg)
  | vFpScalarHIntRound (mode : FCvtIntSKind) (rd rn : Reg)
  | vFpScalarHFmovImm (imm8 : UInt32) (rd : Reg)
  | vFpScalarHFcsel (rd rn rm : Reg) (cond : Cond)
  | vFjcvtzs (rd rn : Reg)
  | vFpRecpStep (kind : VFpRecpKind) (bits : UInt32) (q : Bool)
      (vd vn vm : Reg)
  | vFpRecpScalar (kind : VFpRecpKind) (bits : UInt32)
      (hd sn sm : Reg)
  | vFabd (bits : UInt32) (q : Bool) (vd vn vm : Reg)
  | vFabdScalar (bits : UInt32) (hd sn sm : Reg)
  | vUsdot (indexed q : Bool) (index : UInt32) (vd vn vm : Reg)
  | mteAddSubG (isSub : Bool) (imm6 imm4 : UInt32) (rd rn : Reg)
  | mteIrg (rd rn rm : Reg)
  | mteGmi (rd rn rm : Reg)
  | mteSubp (setFlags : Bool) (rd rn rm : Reg)
  | mteMem (kind : MteMemKind) (post pre : Bool) (imm9 : UInt32)
      (rt rn : Reg)
  | mteStgp (post pre : Bool) (simm7 : UInt32) (rt rt2 rn : Reg)
  | pauth (op : PauthOp) (rd rn rm : Reg)
  | pauthBranch (op : PauthBranchOp) (rn rm : Reg)
  | pauthRet (isEret isKeyB : Bool)
  | pauthSppcImm (isRet isKeyB : Bool) (imm16 : UInt32)
  | pauthRetSppcReg (isKeyB : Bool) (rm : Reg)
  | pauthPacm
  | cpaAdd (isSub : Bool) (rd rn rm : Reg)
  | cpaMul (isSub : Bool) (rd rn rm ra : Reg)
  | sveCpaAdd (isSub predicated : Bool) (pg : UInt32) (zd zn zm : Reg)
  | sveCpaMul (isLapt : Bool) (zd zn zm : Reg)
  | brk (imm16 : UInt32)
  | msrTcoImm (imm : UInt32)
  | msrPstateImm (field : PstateImmField) (imm : UInt32)
  | condFlag (op : CondFlagOp)
  | atOp (op : AtOp) (rt : Reg)
  | unprivMem (isLoad : Bool) (bits : UInt32) (signed : Bool) (dest64 : Bool)
      (pauth authKeyB wb : Bool) (rt rn : Reg) (imm9 : UInt32)
  | mops (kind : MopsKind) (stage : MopsStage) (options : UInt32)
      (rd rs rn : Reg)
  | casp (is64 acquire release : Bool) (rs rt rn : Reg)
  | ldxp (bits : UInt32) (acquire : Bool) (rt rt2 rn : Reg)
  | stxp (bits : UInt32) (release : Bool) (ws rt rt2 rn : Reg)
  | lse128Op (op : Lse128Op) (acquire release : Bool)
      (rt rt2 rn : Reg)
  | ldapr (bits : UInt32) (rt rn : Reg)
  | ldapur (bits : UInt32) (signed is64 : Bool) (rt rn : Reg)
      (imm9 : UInt32)
  | stlur (bits : UInt32) (rt rn : Reg) (imm9 : UInt32)
  | bti (op : BtiOp)
  | gcs (op : GcsOp)
  | predRctx (kind : PredRctxKind) (rt : Reg)
  | rprfm (prfop : UInt32) (xn xm : Reg)
  | ld64b (rt rn : Reg)
  | st64b (rt rn : Reg)
  | st64bv (rs rt rn : Reg)
  | st64bv0 (rs rt rn : Reg)
  | fpCvtWiden (kind : SmeFpCvtWidenKind) (zd zn : Reg)
  | fpCvtNarrow (kind : SmeFpCvtNarrowKind) (zd zn : Reg)
  | satNarrow (kind : SmeSatNarrowKind) (nreg esize : UInt32) (zd zn : Reg)
  | satShiftNarrow (kind : SmeSatShiftNarrowKind)
      (nreg esize shift : UInt32) (zd zn : Reg)
  | strided (isStore : Bool) (bits nreg : UInt32) (pg : UInt32)
      (rn rt : Reg) (off : SmeStrideOffset)
  | stridedNt (isStore : Bool) (bits nreg : UInt32) (pg : UInt32)
      (rn rt : Reg) (off : SmeStrideOffset)
  | multiVec (zzw : Bool) (op : SmeMultiVecOp) (bits nreg : UInt32)
      (dn zm : Reg)
  | multiVec3 (zzw : Bool) (op : SmeMultiVec3Op) (bits nreg : UInt32)
      (zd zn zm : Reg)
  | clamp (kind : SmeClampKind) (bits nreg : UInt32)
      (zd zn zm : Reg)
  | cvt (kind : SmeCvtKind) (nreg : UInt32) (zd zn : Reg)
  | unpk (kind : SmeUnpkKind) (bits nreg : UInt32) (zd zn : Reg)
  | zipUzp (kind : SmeZipUzpKind) (bits nreg : UInt32)
      (zd zn zm : Reg)
  | zaArith (kind : SmeZaArithKind) (form : SmeZaArithForm)
      (bits nreg : UInt32) (wv : Reg) (offset : UInt32)
      (zn zm : Reg)
  | zaDot (kind : SmeZaDotKind) (form : SmeZaDotForm)
      (bits nreg : UInt32) (wv : Reg) (offset : UInt32)
      (zn zm : Reg)
  | zaDotIdx (kind : SmeZaDotKind) (nreg : UInt32)
      (wv : Reg) (offset : UInt32) (zn zm : Reg) (index : UInt32)
  | zaFma (kind : SmeZaFmaKind) (form : SmeZaDotForm)
      (bits nreg : UInt32) (wv : Reg) (offset : UInt32)
      (zn zm : Reg)
  | zaFmaIdx (kind : SmeZaFmaKind)
      (bits nreg : UInt32) (wv : Reg) (offset : UInt32)
      (zn zm : Reg) (index : UInt32)
  | zaFpArith (kind : SmeZaFpArithKind)
      (bits nreg : UInt32) (wv : Reg) (offset : UInt32)
      (zm : Reg)
  | zaWide (kind : SmeZaWideKind) (form : SmeZaDotForm)
      (nreg : UInt32) (wv : Reg) (offset : UInt32)
      (zn zm : Reg)
  | zaFmlal (kind : SmeZaFmlalKind) (form : SmeZaDotForm)
      (nreg : UInt32) (wv : Reg) (offset : UInt32)
      (zn zm : Reg)
  | zaFmlalIdx (kind : SmeZaFmlalKind) (nreg : UInt32)
      (wv : Reg) (offset : UInt32) (zn zm : Reg) (index : UInt32)
  | zaFmlalF8 (form : SmeZaDotForm) (nreg : UInt32)
      (wv : Reg) (offset : UInt32) (zn zm : Reg)
  | zaFmlalF8Idx (nreg : UInt32) (wv : Reg) (offset : UInt32)
      (zn zm : Reg) (index : UInt32)
  | zaFdotIdx (nreg : UInt32) (wv : Reg) (offset : UInt32)
      (zn zm : Reg) (index : UInt32)
  | zaFp8DotIdx (bits nreg : UInt32) (wv : Reg) (offset : UInt32)
      (zn zm : Reg) (index : UInt32)
  | zaFmlall (form : SmeZaDotForm) (nreg : UInt32) (wv : Reg)
      (offset : UInt32) (zn zm : Reg)
  | zaFmlallIdx (nreg : UInt32) (wv : Reg) (offset : UInt32)
      (zn zm : Reg) (index : UInt32)
  | zaQuad (kind : SmeZaWideKind) (form : SmeZaDotForm)
      (bits nreg : UInt32) (wv : Reg) (offset : UInt32)
      (zn zm : Reg)
  | zaQuadIdx (kind : SmeZaWideKind)
      (bits nreg : UInt32) (wv : Reg) (offset : UInt32)
      (zn zm : Reg) (index : UInt32)
  | movVector (imm : UInt32) (zt : Reg)
  | movToTable (imm : UInt32) (rt : Reg)
  | movFromTable (imm : UInt32) (rt : Reg)
  | movaMulti (toZa : Bool) (nreg bits : UInt32) (vertical : Bool)
      (tile : UInt32) (wv : Reg) (imm : UInt32) (z : Reg)
  | movaArray (toArray : Bool) (nreg : UInt32) (wv : Reg)
      (offset : UInt32) (z : Reg)
  | movazArray (nreg : UInt32) (wv : Reg) (offset : UInt32) (z : Reg)
  | rdSvl (xd : Reg) (imm6 : UInt32)
  | addSvl (xd xn : Reg) (imm6 : UInt32)
  | addSpl (xd xn : Reg) (imm6 : UInt32)
  | zeroZa (nvec ngrp : UInt32) (wv : Reg) (offset : UInt32)
  | prefetchImm (prfop : UInt32) (rn : Reg) (imm12 : UInt32)
  | prefetchUnscaled (prfop : UInt32) (rn : Reg) (imm9 : UInt32)
  | prefetchReg (prfop : UInt32) (rn rm : Reg) (option : UInt32)
      (scaled : Bool)
  | prefetchLiteral (prfop : UInt32) (imm19 : UInt32)
  | ldrLiteralFp (bits : UInt32) (rt : Reg) (imm19 : UInt32)
  | ldrLiteralSw (rt : Reg) (imm19 : UInt32)
  | vFpRecpH (isSqrt q scalar : Bool) (vd vn : Reg)
  | vFpRecpSD (isSqrt sizeD q scalar : Bool) (vd vn : Reg)
  | vFpPair (op : VecFpBinKind) (size : VecSize) (vd vn vm : Reg)
  | vFpHWiden (isHigh : Bool) (vd vn : Reg)
  | vFpHNarrow (isHigh : Bool) (vd vn : Reg)
  | vSatNarrow (kind : VSqxtnKind) (high : Bool) (destBits : UInt32)
      (vd vn : Reg)
  | vSatUnary (kind : VSatUnaryKind) (size : VecSize) (vd vn : Reg)
  | vAddhn (subtract round high : Bool) (destBits : UInt32)
      (vd vn vm : Reg)
  | vAddWide (isUnsigned subtract high : Bool) (srcBits : UInt32)
      (vd vn vm : Reg)
  | vMulLong (isUnsigned isSub isHigh : Bool) (srcBits : UInt32)
      (vd vn vm : Reg)
  | vAddLong (isUnsigned subtract high : Bool) (srcBits : UInt32)
      (vd vn vm : Reg)
  | vAbsDiffLong (isUnsigned accumulate high : Bool) (srcBits : UInt32)
      (vd vn vm : Reg)
  | vAba (isUnsigned : Bool) (size : VecSize) (vd vn vm : Reg)
  | vShiftSat (isUnsigned isRounding : Bool) (size : VecSize)
      (vd vn vm : Reg)
  | vFpScalarHIntLane (isUnsigned isToFloat : Bool) (rd rn : Reg)
  | vFpScalarHRecpx (rd rn : Reg)
  | vScalarSqdmulh (rounding : Bool) (bits : UInt32) (hd sn sm : Reg)
  | vNarrowShift (kind : VNarrowShiftKind) (high : Bool)
      (destBits shift : UInt32) (vd vn : Reg)
  | vShiftVecRound (unsigned : Bool) (size : VecSize) (rd rn rm : Reg)
  | vIntByElem (kind : VIntByElemKind) (bits : UInt32) (q : Bool)
      (index : UInt32) (vd vn vm : Reg)
  | vSqdmulhIdx (kind : VSqdmulhKind) (bits : UInt32) (q : Bool)
      (index : UInt32) (vd vn vm : Reg)
  | rcw (op : RcwOp) (is128 soft acquire release : Bool)
      (rs rt rt2 rn : Reg)
  | rmif (shift mask : UInt32) (rn : Reg)
  | setf (is16 : Bool) (rn : Reg)
  | ldiapp (is64 postindex : Bool) (rt rt2 rn : Reg)
  | stilp (is64 preindex : Bool) (rt rt2 rn : Reg)
  | unprivAtomicOp (bits : UInt32) (op : AtomicOp) (acquire release : Bool)
      (rs rt rn : Reg)
  | unprivCas (isPair acquire release : Bool) (rs rt rn : Reg)
  | unprivExclLoad (bits : UInt32) (rt rn : Reg)
  | unprivExclLoadPlain (bits : UInt32) (rt rn : Reg)
  | unprivExclStore (bits : UInt32) (release : Bool) (ws rt rn : Reg)
  | unprivPair (isLoad : Bool) (mode : PairMode)
      (rt rt2 rn : Reg) (imm7 : UInt32)
  | cmpBrImm (is64 : Bool) (cc imm6 imm9 : UInt32) (rt : Reg)
  | cmpBrReg (is64 : Bool) (cc : UInt32) (rm : Reg)
      (imm9 : UInt32) (rt : Reg)
  | cmpBrSmall (isHalf : Bool) (cc : UInt32) (rm : Reg)
      (imm9 : UInt32) (rt : Reg)
  | tlbip (isVa isInner : Bool) (rt rt2 : Reg)
  | tlbipOp (op2 : UInt32) (isInner : Bool) (rt rt2 : Reg)
  | trcit (rt : Reg)
  | bfm (rd rn : Reg) (immr imms : UInt32)
  | bfmW (rd rn : Reg) (immr imms : UInt32)
  | fnmul (bits : UInt32) (rd rn rm : Reg)
  | vFp8Fmlall (isElem : Bool) (sel index : UInt32) (vd vn vm : Reg)
  | vUnsignedEstimate (isSqrt q : Bool) (vd vn : Reg)
  | svePredBreak (kind : SvePredBreakKind) (pd pg pn pm : UInt32)
  | svePredLogicSetFlags (op : SvePredLogicKind)
      (pd pg pn pm : UInt32)
  | addPl (xd xn : Reg) (imm6 : UInt32)
  | svePtrues (bits pattern pd : UInt32)
  | sveCnot (merging : Bool) (bits pg : UInt32) (zd zn : Reg)
  | svePredUnpk (hi : Bool) (pd pn : UInt32)
  | sveRdffrs (pd pg : UInt32)
  | sveLastp (bits : UInt32) (xd : Reg) (pg pn : UInt32)
  | sveFpPredImm (op : SveFpImmOp) (size : VecSize) (immOne : Bool)
      (pg : UInt32) (zd : Reg)
  | sveFpSubr (size : VecSize) (pg : UInt32) (zd zm : Reg)
  | sveVarShiftRev (kind : SveShiftKind) (bits pg : UInt32) (zd zm : Reg)
  | sveDivRev (unsigned : Bool) (bits pg : UInt32) (zd zm : Reg)
  | sveAsrd (bits pg : UInt32) (zd : Reg) (amount : UInt32)
  | sveCmlaIdx (bits index rot : UInt32) (zda zn zm : Reg)
  | sveSqrdcmlaIdx (bits index rot : UInt32) (zda zn zm : Reg)
  | sveRshlRev (unsigned : Bool) (bits pg : UInt32) (zd zm : Reg)
  | sveQshlRev (unsigned : Bool) (bits pg : UInt32) (zd zm : Reg)
  | sveQrshlRev (unsigned : Bool) (bits pg : UInt32) (zd zm : Reg)
  | sveRevWithin (swBits : UInt32) (zeroing : Bool) (bits pg : UInt32)
      (zd zn : Reg)
  | sveShiftLong (unsigned top : Bool) (bits : UInt32) (zd zn : Reg)
      (amount : UInt32)
  | sveFpCvtXnt (zeroing : Bool) (pg : UInt32) (zd zn : Reg)
  | sveSqdmLongBT (subtract : Bool) (bits : UInt32) (zda zn zm : Reg)
  | sveSatIncDecScalar (unsigned isDec : Bool) (bits : UInt32)
      (sf64 : Bool) (rd : Reg) (imm4 pattern : UInt32)
  | sveSatIncDecVec (unsigned isDec : Bool) (bits : UInt32)
      (zd : Reg) (imm4 pattern : UInt32)
  | svePredSubr (bits pg : UInt32) (zd zm : Reg)
  | sveImmSubr (shift8 : Bool) (bits : UInt32) (zd : Reg) (imm8 : UInt32)
  | sveSatSubr (unsigned : Bool) (bits pg : UInt32) (zd zm : Reg)
  | sveFirstp (bits : UInt32) (xd : Reg) (pg pn : UInt32)
  | smeExt (op : SmeZtExtOp)
  | sveCdot (bits rot : UInt32) (zda zn zm : Reg)
  | sveCdotIdx (bits index rot : UInt32) (zda zn zm : Reg)
deriving DecidableEq, Repr, Inhabited

inductive SveFmmlaKind where
  | f32 | f64 | f16f32 | fp8ToFp16 | fp8ToFp32
deriving DecidableEq, Repr, Inhabited

inductive MiscOp where
  | bitSelect (kind : VBitSelectKind) (rd rn rm : Reg)
  | dupLane (size : VecSize) (index : UInt32) (rd rn : Reg)
  | fmovVecImm (size : VecSize) (imm8 : UInt32) (rd : Reg)
  | fmovScalarImm (isDouble : Bool) (imm8 : UInt32) (rd : Reg)
  | fcsel (isDouble : Bool) (rd rn rm : Reg) (cond : Cond)
  | fcvtIntW (mode : ScalarIntCvtKind) (srcDouble : Bool) (rd rn : Reg)
  | reduce (kind : VReduceKind) (size : VecSize) (rd rn : Reg)
  | condSelW (kind : CondSelKind) (rd rn rm : Reg) (cond : Cond)
  | moviScalarD (imm8 : UInt32) (rd : Reg)
  | fpLoad (isDouble : Bool) (mode : FpMemMode) (rt rn : Reg) (imm9 : UInt32)
  | fpStore (isDouble : Bool) (mode : FpMemMode) (rt rn : Reg) (imm9 : UInt32)
  | fpRegOffset (bits : UInt32) (isLoad : Bool) (rt rn rm : Reg)
      (option : UInt32) (scaled : Bool)
  | addp (size : VecSize) (rd rn rm : Reg)
  | faddp (size : VecSize) (rd rn rm : Reg)
  | ext (size : VecSize) (index : UInt32) (rd rn rm : Reg)
  | readLane (signed : Bool) (size : VecSize) (index : UInt32) (dest64 : Bool)
      (rd rn : Reg)
  | insLaneGpr (size : VecSize) (index : UInt32) (rd rn : Reg)
  | insLaneVec (size : VecSize) (dstIndex srcIndex : UInt32) (rd rn : Reg)
  | perm (kind : VPermKind) (size : VecSize) (rd rn rm : Reg)
  | fcvtl (high : Bool) (rd rn : Reg)
  | fcvtn (high : Bool) (rd rn : Reg)
  | widenShift (unsigned high : Bool) (srcBits shift : UInt32) (rd rn : Reg)
  | simdScalarCvt (op : VecFpCvtKind) (isDouble : Bool) (rd rn : Reg)
  | pairQLoad (bits : UInt32) (mode : FpMemMode) (rt rt2 rn : Reg) (imm7 : UInt32)
  | pairQStore (bits : UInt32) (mode : FpMemMode) (rt rt2 rn : Reg) (imm7 : UInt32)
  | scalarCvtW (unsigned isDouble : Bool) (rd rn : Reg)
  | tbz (isNz : Bool) (rt : Reg) (bit : UInt32) (imm14 : UInt32)
  | addCarry (isSub setFlags is64 : Bool) (rd rn rm : Reg)
  | bitsOp (is64 : Bool) (op : BitOpKind) (rd rn : Reg)
  | ldp32 (mode : PairMode) (rt rt2 rn : Reg) (imm7 : UInt32)
  | stp32 (mode : PairMode) (rt rt2 rn : Reg) (imm7 : UInt32)
  | ldurSigned (bits : UInt32) (rt rn : Reg) (imm9 : UInt32)
  | sturSized (bits : UInt32) (rt rn : Reg) (imm9 : UInt32)
  | ccmpReg (is64 isCmn : Bool) (rn rm : Reg) (nzcv : UInt32) (cond : Cond)
  | ccmpImm (is64 isCmn : Bool) (rn : Reg) (imm5 nzcv : UInt32) (cond : Cond)
  | addExt (is64 isSub setFlags : Bool) (rd rn rm : Reg) (option shift : UInt32)
  | mulLong (isSigned isSub : Bool) (rd rn rm ra : Reg)
  | ldpsw (mode : PairMode) (rt rt2 rn : Reg) (imm7 : UInt32)
  | barrierOp (kind : BarrierKind) (option : UInt32)
  | clrex (imm : UInt32)
  | hint (imm : UInt32)
  | hvc (imm16 : UInt32)
  | smc (imm16 : UInt32)
  | logicImmW (kind : LogicImmKind) (rd rn : Reg) (n immr imms : UInt32)
  | satBin (size : VecSize) (op : VSatKind) (rd rn rm : Reg)
  | pairwiseLong (unsigned accumulate : Bool) (srcBits : UInt32) (isQ : Bool)
      (rd rn : Reg)
  | cnt (size : VecSize) (rd rn : Reg)
  | revBlock (blockBits : UInt32) (size : VecSize) (rd rn : Reg)
  | structSingle (isLoad : Bool) (numRegs : UInt32) (hasLane : Bool) (lane : UInt32)
      (size : VecSize) (isPost : Bool) (rm : Reg) (rt rn : Reg)
  | structPair (isLoad : Bool) (size : VecSize)
      (isPost : Bool) (rm : Reg) (rt rn : Reg)
  | structGroup (isLoad : Bool) (numRegs : UInt32) (size : VecSize)
      (isPost : Bool) (rm : Reg) (rt rn : Reg)
  | structReplicate (numRegs : UInt32) (size : VecSize)
      (isPost : Bool) (rm : Reg) (rt rn : Reg)
  | atomicOp (bits : UInt32) (op : AtomicOp) (acquire release : Bool)
      (rs rt rn : Reg)
  | atomicCas (bits : UInt32) (acquire release : Bool) (rs rt rn : Reg)
  | atomicLoad (bits : UInt32) (limited : Bool) (rt rn : Reg)
  | atomicStore (bits : UInt32) (limited : Bool) (rt rn : Reg)
  | atomicExclLoad (bits : UInt32) (acquire : Bool) (rt rn : Reg)
  | atomicExclStore (bits : UInt32) (release : Bool) (ws rt rn : Reg)
  | svePtrue (counter : Bool) (bits pattern pd : UInt32)
  | svePfalse (pd : UInt32)
  | sveLoadReplicate (bits : UInt32) (zt rn : Reg) (pg imm6 : UInt32)
  | sveLoadReplicateExt (signed : Bool) (srcBits bits : UInt32)
      (zt rn : Reg) (pg imm6 : UInt32)
  | sveLoadReplicateQuad (bits : UInt32) (zt rn : Reg) (pg : UInt32)
      (isReg : Bool) (offset : Reg) (imm4 : UInt32)
  | sveLoadReplicateOcta (bits : UInt32) (zt rn : Reg) (pg : UInt32)
      (isReg : Bool) (offset : Reg) (imm4 : UInt32)
  | sveMovGpr (bits : UInt32) (zd rs : Reg)
  | sveArith (isSub : Bool) (bits : UInt32) (zd zn zm : Reg)
  | sveLogic (kind : SveLogicKind) (zd zn zm : Reg)
  | sveContig (isStore : Bool) (bits : UInt32) (zt rn : Reg) (pg : UInt32)
  | sveContigMulti (isStore nreg bits : UInt32) (zt rn : Reg) (pg : UInt32)
      (isReg : Bool) (offset : Reg) (imm4 : UInt32)
  | sveContigOff (isStore : Bool) (bits : UInt32) (zt rn : Reg) (pg : UInt32)
      (imm4 : UInt32)
  | sveLoadExtend (signed : Bool) (srcBits bits : UInt32) (zt rn : Reg)
      (pg : UInt32) (isReg : Bool) (offset : Reg) (imm4 : UInt32)
  | sveFaultLoad (nonFault signed : Bool) (srcBits bits : UInt32)
      (pg : UInt32) (zt rn : Reg) (isReg : Bool) (rm : Reg) (imm4 : UInt32)
  | sveStoreExtend (srcBits bits : UInt32) (zt rn : Reg)
      (pg : UInt32) (isReg : Bool) (offset : Reg) (imm4 : UInt32)
  | sveContigNt (isStore : Bool) (bits : UInt32) (zt rn : Reg) (pg : UInt32)
  | sveContigNtOff (isStore : Bool) (bits : UInt32) (zt rn : Reg) (pg : UInt32)
      (imm4 : UInt32)
  | sveContigNtScalar (isStore : Bool) (bits : UInt32) (zt rn rm : Reg) (pg : UInt32)
  | svePtest (pg pn : UInt32)
  | sveWhile (signed orEqual : Bool) (bits : UInt32) (pd : UInt32) (rn rm : Reg)
  | sveIndex (bits : UInt32) (zd zn zm : Reg)
  | svePredBin (pg : UInt32) (bits : UInt32) (op : SvePredBinKind) (zd zm : Reg)
  | sveImmArith (isSub shift8 : Bool) (bits : UInt32) (zd : Reg) (imm8 : UInt32)
  | sveImmMinMax (signed isMax : Bool) (bits : UInt32) (zd : Reg) (imm8 : UInt32)
  | sveMovImm (bits : UInt32) (zd : Reg) (imm8 : UInt32) (shift8 : Bool)
  | sveDupM (n immr imms : UInt32) (zd : Reg)
  | sveUnaryInt (op : SveUnaryKind) (bits : UInt32) (pg : UInt32) (zd zn : Reg)
  | sveExtend (unsigned : Bool) (srcBits bits : UInt32) (pg : UInt32) (zd zn : Reg)
  | sveFpUnary (op : VecFpUnaryKind) (size : VecSize) (pg : UInt32) (zd zn : Reg)
  | sveFrecpx (kind : SveFrecpKind) (size : VecSize) (pg : UInt32) (zd zn : Reg)
  | sveFscale (size : VecSize) (pg : UInt32) (zd zm : Reg)
  | sveBfscale (pg : UInt32) (zd zm : Reg)
  | sveTrig (bits : UInt32) (op : SveTrigOp)
  | sveFlogb (size : VecSize) (pg : UInt32) (zd zn : Reg)
  | svePrefetch (isReg : Bool) (prfop kind : UInt32) (pg : UInt32)
      (rn rm : Reg) (imm6 : UInt32)
  | sveFpRint (mode : FRintSKind) (size : VecSize) (pg : UInt32) (zd zn : Reg)
  | sveFpCvt (kind : VecFpCvtKind) (size : VecSize) (pg : UInt32) (zd zn : Reg)
  | sveFpCross (op : SveFpCrossOp) (sFromD : Bool) (pg : UInt32) (zd zn : Reg)
  | sveFpReduce (op : VecFpBinKind) (size : VecSize) (pd : Reg) (pg : UInt32) (zn : Reg)
  | sveFpAddAcc (size : VecSize) (pd : Reg) (pg : UInt32) (zm : Reg)
  | sveIntReduce (signed isMax : Bool) (bits : UInt32) (pd : Reg) (pg : UInt32)
      (zn : Reg)
  | sveBitReduce (kind : SveLogicKind) (bits : UInt32) (pd : Reg) (pg : UInt32)
      (zn : Reg)
  | sveLast (isAfter : Bool) (bits : UInt32) (pd : Reg) (pg : UInt32) (zn : Reg)
  | sveSetffr
  | sveWrffr (pn : UInt32)
  | sveRdffr (pd pg : UInt32) (predicated : Bool)
  | sveGather (isStore : Bool) (bits : UInt32) (signedIdx scaled : Bool)
      (pg : UInt32) (zt rn zm : Reg)
  | sveMovPredImm (bits : UInt32) (zd : Reg) (imm8 : UInt32) (shift8 : Bool) (pg : UInt32)
  | sveMovPredGpr (bits : UInt32) (zd rm : Reg) (pg : UInt32)
  | svePredLogic (op : SvePredLogicKind) (pd pg pn pm : UInt32)
  | svePredPerm (kind : SvePermKind) (bits : UInt32) (pd pn pm : UInt32)
  | svePredRev (bits : UInt32) (pd pn : UInt32)
  | sveBrk (isAfter : Bool) (pd pg pn : UInt32)
  | sveReduceAdd (unsigned : Bool) (bits : UInt32) (dd : Reg) (pg : UInt32)
      (zn : Reg)
  | sveShift (kind : SveShiftKind) (bits : UInt32) (zd zn : Reg) (amount : UInt32)
  | sveVarShift (kind : SveShiftKind) (bits : UInt32) (pg : UInt32) (zd zm : Reg)
  | svePredShift (kind : SveImmShiftKind) (bits : UInt32) (pg : UInt32) (zd : Reg)
      (amount : UInt32)
  | sveRoundShift (unsigned : Bool) (bits : UInt32) (pg : UInt32) (zd : Reg)
      (amount : UInt32)
  | sveShiftAcc (unsigned : Bool) (bits : UInt32) (zd zn : Reg) (amount : UInt32)
  | sveShiftInsert (isSli : Bool) (bits : UInt32) (zd zn : Reg) (amount : UInt32)
  | sveRshl (unsigned : Bool) (bits : UInt32) (pg : UInt32) (zd zm : Reg)
  | sveQshl (unsigned : Bool) (bits : UInt32) (pg : UInt32) (zd zm : Reg)
  | sveQrshl (unsigned : Bool) (bits : UInt32) (pg : UInt32) (zd zm : Reg)
  | sveAbd (unsigned : Bool) (bits : UInt32) (pg : UInt32) (zd zm : Reg)
  | svePmul (zd zn zm : Reg)
  | sveTbl (numTables : UInt32) (zd zn zm : Reg)
  | sveTbx (bits : UInt32) (zd zn zm : Reg)
  | sveMul (bits : UInt32) (zd zn zm : Reg)
  | sveFpBin (size : VecSize) (op : VecFpBinKind) (zd zn zm : Reg)
  | sveFpPredBin (size : VecSize) (op : VecFpBinKind) (pg : UInt32) (zd zm : Reg)
  | sveFpPair (op : VecFpBinKind) (size : VecSize) (pg : UInt32) (zd zm : Reg)
  | sveCmp (kind : SveCmpKind) (bits : UInt32) (pd pg : UInt32) (zn zm : Reg)
  | sveCmpImm (kind : SveCmpKind) (unsigned : Bool) (bits pd pg : UInt32)
      (zn : Reg) (imm : UInt32)
  | sveCmpWide (kind : SveCmpKind) (bits pd pg : UInt32) (zn zm : Reg)
  | sveDiv (unsigned : Bool) (bits : UInt32) (pg : UInt32) (zd zm : Reg)
  | sveDupLane (bits : UInt32) (zd zn : Reg) (index : UInt32)
  | sveInsr (bits : UInt32) (zd rn : Reg)
  | sveFabd (bits : UInt32) (pg : UInt32) (zd zm : Reg)
  | sveFmulx (bits : UInt32) (pg : UInt32) (zd zm : Reg)
  | sveFdivr (bits : UInt32) (pg : UInt32) (zd zm : Reg)
  | sveMla (isSub : Bool) (bits : UInt32) (pg : UInt32) (zd zn zm : Reg)
  | sveMad (isSub : Bool) (bits : UInt32) (pg : UInt32) (zdn zm za : Reg)
  | sveDot (signed : Bool) (zd zn zm : Reg)
  | sveMatch (negate : Bool) (pd pg : UInt32) (zn zm : Reg)
  | sveNarrowShift (round top : Bool) (bits : UInt32) (zd zn : Reg) (amount : UInt32)
  | sveSatNarrowShift (unsigned round top : Bool) (bits : UInt32) (zd zn : Reg)
      (amount : UInt32)
  | sveSqshrun (round top : Bool) (bits : UInt32) (zd zn : Reg) (amount : UInt32)
  | sveSqxtn (kind : SveSqxtnKind) (top : Bool) (bits : UInt32) (zd zn : Reg)
  | sveAddhn (round top : Bool) (bits : UInt32) (zd zn zm : Reg)
  | sveSubhn (round top : Bool) (bits : UInt32) (zd zn zm : Reg)
  | sveSatAcc (usqadd : Bool) (bits : UInt32) (pg : UInt32) (zd zm : Reg)
  | sveSqUnary (negate : Bool) (bits : UInt32) (pg : UInt32) (zd zn : Reg)
  | sveHadd (signed round : Bool) (bits : UInt32) (pg : UInt32) (zd zm : Reg)
  | sveHsub (signed reversed : Bool) (bits : UInt32) (pg : UInt32) (zd zm : Reg)
  | svePair (kind : SvePairKind) (bits : UInt32) (pg : UInt32) (zd zm : Reg)
  | sveAddLongPair (unsigned : Bool) (bits : UInt32) (pg : UInt32) (zd zn : Reg)
  | svePmull (top : Bool) (bits : UInt32) (zd zn zm : Reg)
  | sveAba (unsigned : Bool) (bits : UInt32) (zd zn zm : Reg)
  | sveAbal (unsigned top : Bool) (bits : UInt32) (zd zn zm : Reg)
  | sveAbdl (unsigned top : Bool) (bits : UInt32) (zd zn zm : Reg)
  | sveAddSubLong (unsigned subtract top : Bool) (bits : UInt32) (zd zn zm : Reg)
  | sveAddSubLongBT (subtract : Bool) (bits : UInt32) (zd zn zm : Reg)
  | sveSqdmulh (rounding : Bool) (bits : UInt32) (zd zn zm : Reg)
  | sveSqrdml (isSub : Bool) (bits : UInt32) (zd zn zm : Reg)
  | sveMlal (unsigned subtract top : Bool) (bits : UInt32) (zd zn zm : Reg)
  | sveMull (unsigned top : Bool) (bits : UInt32) (zd zn zm : Reg)
  | sveSqdmlal (subtract top : Bool) (bits : UInt32) (zd zn zm : Reg)
  | sveSqdmull (top : Bool) (bits : UInt32) (zd zn zm : Reg)
  | sveMulh (signed : Bool) (bits : UInt32) (zd zn zm : Reg)
  | sveExt (zd zm : Reg) (index : UInt32)
  | sveEor3 (zd zm zk : Reg)
  | sveBitwise (kind : SveBitwiseKind) (zd zm zk : Reg)
  | sveEorBT (top : Bool) (bits : UInt32) (zd zn zm : Reg)
  | sveXar (bits : UInt32) (zd zm : Reg) (imm : UInt32)
  | sveHistcnt (bits : UInt32) (pg : UInt32) (zd zn zm : Reg)
  | sveHistseg (zd zn zm : Reg)
  | sveCompact (bits : UInt32) (pg : UInt32) (zd zn : Reg)
  | sveSplice (bits : UInt32) (pg : UInt32) (zd zm : Reg)
  | sveClast (after : Bool) (bits : UInt32) (pg : UInt32) (zd zm : Reg)
  | sveIncDecP (isDec : Bool) (bits : UInt32) (xd : Reg) (pg : UInt32)
  | sveIncDecPSat (unsigned isDec : Bool) (bits : UInt32) (xd : Reg) (pg : UInt32)
  | sveIncDecPVecSat (unsigned isDec : Bool) (bits : UInt32) (zd : Reg) (pg : UInt32)
  | sveFexpa (bits : UInt32) (zd zn : Reg)
  | sveAesRound (decrypt : Bool) (zd zm : Reg)
  | sveAesMix (inverse : Bool) (zd : Reg)
  | sveSm4e (zd zm : Reg)
  | sveSm4ekey (zd zn zm : Reg)
  | sveRax1 (zd zn zm : Reg)
  | sveMmla (kind : SveMmlaKind) (zd zn zm : Reg)
  | sveFmmla (kind : SveFmmlaKind) (zda zn zm : Reg)
  | sveBitperm (kind : SveBitpermKind) (bits : UInt32) (zd zn zm : Reg)
  | sveComplexAdd (saturate rot270 : Bool) (bits : UInt32) (zd zm : Reg)
  | sveAdcl (subtract top : Bool) (bits : UInt32) (zda zn zm : Reg)
  | sveFpDupImm (predicated : Bool) (bits : UInt32) (pg : UInt32)
      (zd : Reg) (imm8 : UInt32)
  | sveFcadd (rot270 : Bool) (bits : UInt32) (pg : UInt32) (zd zm : Reg)
  | sveFpWideningFma (bf16 top : Bool) (zd zn zm : Reg)
  | sveFpWideningFms (bf16 top : Bool) (zd zn zm : Reg)
  | sveBfDot (op : SveBfDotOp) (zd zn zm : Reg)
  | sveBfMmla (zd zn zm : Reg)
  | sveBfCvt (nt : Bool) (pg : UInt32) (zd zn : Reg)
  | sveFpCvtNt (narrowBits : UInt32) (pg : UInt32) (zd zn : Reg)
  | sveFpCvtLt (wideBits : UInt32) (pg : UInt32) (zd zn : Reg)
  | sveFpCvtX (pg : UInt32) (zd zn : Reg)
  | sveComplexMla (saturate : Bool) (bits rot : UInt32) (zd zn zm : Reg)
  | sveFcmla (bits rot : UInt32) (pg : UInt32) (zda zn zm : Reg)
  | sveMovprfx (bits : UInt32) (pg : UInt32) (merge : Bool) (zd zn : Reg)
  | sveMovprfxUnpred (zd zn : Reg)
  | svePerm (kind : SvePermKind) (bits : UInt32) (zd zn zm : Reg)
  | sveRev (bits : UInt32) (zd zn : Reg)
  | sveSel (kind : SveSelKind)
  | svePredCount (op : SvePredCountOp)
  | sveRdvl (xd : Reg) (imm6 : UInt32)
  | sveAddvl (xd xn : Reg) (imm6 : UInt32)
  | sveSatArith (kind : SveSatKind) (bits : UInt32) (zd zn zm : Reg)
  | sveUnpk (signed high : Bool) (bits : UInt32) (zd zn : Reg)
  | sveContigScalar (isStore : Bool) (bits : UInt32) (zt rn rm : Reg) (pg : UInt32)
  | sveFpFma (kind : SveFpFmaKind) (bits : UInt32) (pg : UInt32) (zd zn zm : Reg)
  | sveFpCmp (kind : SveFpCmpKind) (bits : UInt32) (pd pg : UInt32) (zn zm : Reg)
  | sveFpCmpZero (kind : SveFpCmpKind) (bits pd pg : UInt32) (zn : Reg)
  | sveCount (isIncDec isDec : Bool) (bits : UInt32) (rd : Reg)
      (pattern mulMinus1 : UInt32)
  | smeControl (start sm za : Bool)
  | smeZeroZa
  | smeZeroZt0
  | smeMova (toZa : Bool) (bits : UInt32) (vertical : Bool) (tile : UInt32)
      (wv : Reg) (imm : UInt32) (pg : UInt32) (z : Reg)
  | smeZaMem (isLoad : Bool) (bits : UInt32) (vertical : Bool) (tile : UInt32)
      (wv : Reg) (imm : UInt32) (pg : UInt32) (rn rm : Reg)
  | smeMovaz (bits : UInt32) (vertical : Bool) (tile : UInt32)
      (wv : Reg) (imm : UInt32) (z : Reg)
  | smeZtOp (op : SmeZtOp)
  | smeAddZa (vertical : Bool) (tile : UInt32) (pg1 pg2 : UInt32) (z : Reg)
  | smeMopa (signed1 signed2 isSub : Bool) (srcBits bits tile : UInt32)
      (pg1 pg2 : UInt32) (zn zm : Reg)
  | smeFpMopa (isSub : Bool) (tile : UInt32) (pg1 pg2 : UInt32) (zn zm : Reg)
  | smeBfMopa (isSub : Bool) (tile : UInt32) (pg1 pg2 : UInt32) (zn zm : Reg)
  | smeLuti (is4 : Bool) (bits : UInt32) (count : UInt32) (imm : UInt32)
      (zd zn : Reg)
  | memRegOffset (bits : UInt32) (isLoad signed dest64 : Bool) (rt rn rm : Reg)
      (option : UInt32) (scaled : Bool)
  | qUnscaled (isLoad : Bool) (rt rn : Reg) (imm9 : UInt32)
  | byteMemIndexed (isLoad signed dest64 : Bool) (bits : UInt32) (mode : FpMemMode)
      (rt rn : Reg) (imm9 : UInt32)
  | vdupGpr (bits : UInt32) (rd rn : Reg)
  | vShiftVec (unsigned : Bool) (size : VecSize) (rd rn rm : Reg)
  | vxtn (high : Bool) (destBits : UInt32) (rd rn : Reg)
  | vshll (high : Bool) (srcBits : UInt32) (rd rn : Reg)
  | vBitwiseQ0 (kind : UInt32) (rd rn rm : Reg)
  | tlbi (isVa isInner : Bool) (rt : Reg)
  | tlbiOp (op2 : UInt32) (isInner : Bool) (rt : Reg)
  | dcZva (rt : Reg)
  | dcSetWay (op : UInt32) (rt : Reg)
  | fmovGprToH (is64 : Bool) (rd rn : Reg)
  | fmovHToGpr (is64 : Bool) (rd rn : Reg)
deriving DecidableEq, Repr, Inhabited

inductive Dp2WKind where
  | udiv | sdiv | lslv | lsrv | asrv | rorv
deriving DecidableEq, Repr, Inhabited

inductive Crc32Kind where
  | crc32b | crc32h | crc32w | crc32x
  | crc32cb | crc32ch | crc32cw | crc32cx
deriving DecidableEq, Repr, Inhabited

inductive VecFpOp where
  | bin (size : VecSize) (op : VecFpBinKind) (rd rn rm : Reg)
  | famaxMin (isMax : Bool) (size : VecSize) (rd rn rm : Reg)
  | unary (size : VecSize) (op : VecFpUnaryKind) (rd rn : Reg)
  | mla (size : VecSize) (sub : Bool) (rd rn rm : Reg)
  | cvt (size : VecSize) (op : VecFpCvtKind) (rd rn : Reg)
  | rint (size : VecSize) (mode : FRintSKind) (rd rn : Reg)
  | cvtInt (size : VecSize) (mode : FCvtIntSKind) (rd rn : Reg)
  | cmp (size : VecSize) (op : VecFpCmpKind) (rd rn rm : Reg)
  | cmpZero (size : VecSize) (op : VecFpCmpKind) (rd rn : Reg)
  | vFcvtXN (high scalar : Bool) (rd rn : Reg)
  | vFrintWide (wide roundingX scalar : Bool) (size : VecSize) (rd rn : Reg)
  | vModImm (kind : VModImmKind) (size : VecSize) (imm8 shift : UInt32) (rd : Reg)
  | vAddLongReduce (unsigned : Bool) (size : VecSize) (rd rn : Reg)
  | vMinMaxP (size : VecSize) (op : VMinMaxKind) (rd rn rm : Reg)
  | vHAddSub (kind : VHAddSubKind) (size : VecSize) (rd rn rm : Reg)
  | dp2W (kind : Dp2WKind) (rd rn rm : Reg)
  | scalarMinMaxReg (is64 : Bool) (op : VMinMaxKind) (rd rn rm : Reg)
  | scalarMinMaxImm (is64 : Bool) (op : VMinMaxKind) (rd rn : Reg) (imm8 : UInt32)
  | fcmpE (isDouble isZero : Bool) (rn rm : Reg)
  | fccmp (isDouble signaling : Bool) (rn rm : Reg) (nzcv : UInt32) (cond : Cond)
  | crc32 (kind : Crc32Kind) (rd rn rm : Reg)
  | misc (op : MiscOp)
deriving DecidableEq, Repr, Inhabited

inductive BrbRecKind where
  | inf | src | tgt
deriving DecidableEq, Repr, Inhabited

/-- Parameterized FEAT_SPMU event/group register kind. -/
inductive SpmRegKind where
  | evcntr | evtyper | evfiltr | evfilt2r | cgcr
deriving DecidableEq, Repr, Inhabited

inductive TrcRegKind where
  | rsel | ssccr | sscsr | sspcicr | seqevr | imspec | cntrldvr | cntctlr | cntvr
  | acvr | acatr | dvcvr | dvcmr | cidcvr | vmidcvr | cidcctlr | vmidcctlr
  | id | ctl
deriving DecidableEq, Repr, Inhabited

namespace TrcRegKind

def valid : TrcRegKind → UInt32 → Bool
  | .rsel, n => n >= 2 && n <= 31
  | .ssccr, n => n <= 7
  | .sscsr, n => n <= 7
  | .sspcicr, n => n <= 7
  | .seqevr, n => n <= 2
  | .imspec, n => n <= 7
  | .cntrldvr, n => n <= 3
  | .cntctlr, n => n <= 3
  | .cntvr, n => n <= 3
  | .acvr, n => n <= 15
  | .acatr, n => n <= 15
  | .dvcvr, n => n <= 7
  | .dvcmr, n => n <= 7
  | .cidcvr, n => n <= 7
  | .vmidcvr, n => n <= 7
  | .cidcctlr, n => n <= 1
  | .vmidcctlr, n => n <= 1
  | .id, n => n <= 17
  | .ctl, n => n <= 8

def idCode? (n : UInt32) : Option UInt32 :=
  let codes : List UInt32 := [0xD53172E0, 0xD53173E0, 0xD5317FC0, 0xD5317AC0, 0xD5317BC0, 0xD53178E0, 0xD53179E0, 0xD5317AE0, 0xD5317BE0, 0xD53174E0, 0xD53175E0, 0xD53176E0, 0xD53177E0, 0xD5317CE0, 0xD5317DE0, 0xD5317EE0, 0xD5317FE0, 0xD5317EC0]
  codes[n.toNat]?

def ctlCode? (n : UInt32) : Option UInt32 :=
  let codes : List UInt32 := [0xD5317080, 0xD53178C0, 0xD53179C0, 0xD5317CC0, 0xD5317DC0, 0xD5311080, 0xD5311180, 0xD5311480, 0xD5311580]
  codes[n.toNat]?

def encoding? : TrcRegKind → UInt32 → Option UInt32
  | kind, n =>
      if !kind.valid n then none
      else
        let base : UInt32 := 0xD5310000
        let code : UInt32 :=
          match kind with
          | .rsel =>
              base ||| ((1 : UInt32) <<< 12) |||
                ((n &&& 15) <<< 8) ||| (((n >>> 4) &&& 1) <<< 5)
          | .ssccr =>
              base ||| ((1 : UInt32) <<< 12) ||| (n <<< 8) |||
                ((2 : UInt32) <<< 5)
          | .sscsr =>
              base ||| ((1 : UInt32) <<< 12) ||| ((n + 8) <<< 8) |||
                ((2 : UInt32) <<< 5)
          | .sspcicr =>
              base ||| ((1 : UInt32) <<< 12) ||| (n <<< 8) |||
                ((3 : UInt32) <<< 5)
          | .seqevr => base ||| (n <<< 8) ||| ((4 : UInt32) <<< 5)
          | .imspec => base ||| (n <<< 8) ||| ((7 : UInt32) <<< 5)
          | .cntrldvr => base ||| (n <<< 8) ||| ((5 : UInt32) <<< 5)
          | .cntctlr => base ||| ((n + 4) <<< 8) ||| ((5 : UInt32) <<< 5)
          | .cntvr => base ||| ((n + 8) <<< 8) ||| ((5 : UInt32) <<< 5)
          | .acvr =>
              base ||| ((2 : UInt32) <<< 12) |||
                (((n &&& 7) <<< 9)) ||| (((n >>> 3) &&& 1) <<< 5)
          | .acatr =>
              base ||| ((2 : UInt32) <<< 12) ||| ((2 : UInt32) <<< 5) |||
                (((n &&& 7) <<< 9)) ||| (((n >>> 3) &&& 1) <<< 5)
          | .dvcvr =>
              base ||| ((2 : UInt32) <<< 12) ||| ((4 : UInt32) <<< 5) |||
                (((n &&& 3) <<< 10)) ||| (((n >>> 2) &&& 1) <<< 5)
          | .dvcmr =>
              base ||| ((2 : UInt32) <<< 12) ||| ((6 : UInt32) <<< 5) |||
                (((n &&& 3) <<< 10)) ||| (((n >>> 2) &&& 1) <<< 5)
          | .cidcvr =>
              base ||| ((3 : UInt32) <<< 12) ||| (n <<< 9)
          | .vmidcvr =>
              base ||| ((3 : UInt32) <<< 12) ||| ((1 : UInt32) <<< 5) |||
                (n <<< 9)
          | .cidcctlr =>
              base ||| ((3 : UInt32) <<< 12) ||| ((2 : UInt32) <<< 5) |||
                (n <<< 8)
          | .vmidcctlr =>
              base ||| ((3 : UInt32) <<< 12) ||| ((2 : UInt32) <<< 5) |||
                ((2 : UInt32) <<< 8) ||| (n <<< 8)
          | .id => (idCode? n).getD 0
          | .ctl => (ctlCode? n).getD 0
        some code


def slotBase : TrcRegKind → UInt32
  | .rsel => 0x100
  | .ssccr => 0x120
  | .sscsr => 0x128
  | .sspcicr => 0x130
  | .seqevr => 0x138
  | .imspec => 0x140
  | .cntrldvr => 0x148
  | .cntctlr => 0x14C
  | .cntvr => 0x150
  | .acvr => 0x160
  | .acatr => 0x170
  | .dvcvr => 0x180
  | .dvcmr => 0x188
  | .cidcvr => 0x190
  | .vmidcvr => 0x198
  | .cidcctlr => 0x1A0
  | .vmidcctlr => 0x1A2
  | .id => 0x1B0
  | .ctl => 0x1D0

def slot (kind : TrcRegKind) (n : UInt32) : UInt32 := kind.slotBase + n

def ofSlot? (s : UInt32) : Option (TrcRegKind × UInt32) :=
  if s >= 0x100 && s <= 0x11F then some (.rsel, s - 0x100)
  else if s >= 0x120 && s <= 0x127 then some (.ssccr, s - 0x120)
  else if s >= 0x128 && s <= 0x12F then some (.sscsr, s - 0x128)
  else if s >= 0x130 && s <= 0x137 then some (.sspcicr, s - 0x130)
  else if s >= 0x138 && s <= 0x13A then some (.seqevr, s - 0x138)
  else if s >= 0x140 && s <= 0x147 then some (.imspec, s - 0x140)
  else if s >= 0x148 && s <= 0x14B then some (.cntrldvr, s - 0x148)
  else if s >= 0x14C && s <= 0x14F then some (.cntctlr, s - 0x14C)
  else if s >= 0x150 && s <= 0x153 then some (.cntvr, s - 0x150)
  else if s >= 0x160 && s <= 0x16F then some (.acvr, s - 0x160)
  else if s >= 0x170 && s <= 0x17F then some (.acatr, s - 0x170)
  else if s >= 0x180 && s <= 0x187 then some (.dvcvr, s - 0x180)
  else if s >= 0x188 && s <= 0x18F then some (.dvcmr, s - 0x188)
  else if s >= 0x190 && s <= 0x197 then some (.cidcvr, s - 0x190)
  else if s >= 0x198 && s <= 0x19F then some (.vmidcvr, s - 0x198)
  else if s >= 0x1A0 && s <= 0x1A1 then some (.cidcctlr, s - 0x1A0)
  else if s >= 0x1A2 && s <= 0x1A3 then some (.vmidcctlr, s - 0x1A2)
  else if s >= 0x1B0 && s <= 0x1C1 then some (.id, s - 0x1B0)
  else if s >= 0x1D0 && s <= 0x1D8 then some (.ctl, s - 0x1D0)
  else none

end TrcRegKind

inductive SysRegId where
  | actlrEl1
  | parEl1
  | ttbr0El1 | ttbr1El1 | sctlrEl1 | sctlr2El1 | tcrEl1 | mairEl1 | cpacrEl1 | smcrEl1 | smpriEl1
  | vbarEl1 | elrEl1 | spsrEl1 | esrEl1 | farEl1
  | contextidrEl1 | contextidrEl2 | afsr0El1 | afsr1El1 | amairEl1 | zcrEl1 | zcrEl2 | zcrEl3 | tfsrEl1
  | accdataEl1
  | tcr2El1 | tcr2El2 | tcr2El12
  | pirEl1 | pire0El1 | porEl0 | porEl1
  | pirEl12 | pire0El12 | porEl12
  | pirEl2 | pire0El2 | porEl2
  | pirEl3 | porEl3
  | s2pirEl2 | s2porEl1
  | idAa64Mmfr3El1
  | gcscre0El1 | gcscrEl1 | gcscrEl2 | gcscrEl3 | gcscrEl12
  | gcsprEl0 | gcsprEl1 | gcsprEl2 | gcsprEl3 | gcsprEl12
  | tfsre0El1
  | gcrEl1 | rgsrEl1 | gmidEl1
  | apiaKeyLoEl1 | apiaKeyHiEl1 | apibKeyLoEl1 | apibKeyHiEl1
  | apdaKeyLoEl1 | apdaKeyHiEl1 | apdbKeyLoEl1 | apdbKeyHiEl1
  | apgaKeyLoEl1 | apgaKeyHiEl1
  | cntpctEl0 | cntpctssEl0 | cntpCvalEl0 | cntpCtlEl0 | cntpTvalEl0
  | cntvctEl0 | cntvctssEl0 | cntvCvalEl0 | cntvCtlEl0 | cntvTvalEl0 | cntfrqEl0
  | cntpTvalEl02 | cntpCtlEl02 | cntpCvalEl02
  | cntvTvalEl02 | cntvCtlEl02 | cntvCvalEl02
  | dczidEl0
  | rndr | rndrrs
  | midrEl1 | mpidrEl1
  | idAa64Pfr0El1 | idAa64Mmfr0El1 | idAa64Isar0El1
  | idAa64Pfr1El1 | idAa64Dfr0El1 | idAa64Isar1El1 | idAa64Isar2El1
  | idAa64Pfr2El1 | idAa64Isar3El1 | idAa64Mmfr4El1
  | idAa64Mmfr1El1 | idAa64Mmfr2El1 | idAa64Zfr0El1 | idAa64Smfr0El1
  | revidrEl1 | aidrEl1 | smidrEl1
  | idPfr0El1 | impDefCrn11El1 | impDefCrn15El1
  | lorSaEl1 | lorEaEl1 | lorNEl1 | lorCEl1 | lorIdEl1
  | errIdrEl1 | errSelrEl1 | erxFrEl1 | erxCtlrEl1 | erxStatusEl1
  | erxAddrEl1 | erxMisc0El1 | erxMisc1El1 | erxMisc2El1 | erxMisc3El1
  | erxPfGfEl1 | erxPfGctlEl1 | erxPfGcdnEl1
  | ctrEl0 | ccsidrEl1 | clidrEl1 | ccsidr2El1 | csselrEl1
  | hcrEl2 | vttbrEl2 | vncrEl2 | vtcrEl2 | vbarEl2 | elrEl2 | spsrEl2 | cptrEl2 | smcrEl2 | smprimapEl2
  | sctlr2El2
  | esrEl2 | farEl2 | spEl2
  | tpidrEl2 | vmpidrEl2 | cntpoffEl2 | hcrxEl2 | hstrEl2 | tfsrEl2 | mdcrEl2
  | hfgrtrEl2 | hfgwtrEl2 | hdfgrtrEl2 | hdfgwtrEl2 | hfgitrEl2
  | hafgrtrEl2
  | hdfgrtr2El2 | hdfgwtr2El2 | hfgrtr2El2 | hfgwtr2El2 | hfgitr2El2
  | pmcrEl0 | pmcntensetEl0 | pmcntenclrEl0 | pmovsclrEl0 | pmovssetEl0
  | pmswincEl0 | pmselrEl0 | pmceid0El0 | pmceid1El0 | pmccntrEl0
  | pmccfiltrEl0 | pmuserenrEl0 | pmzrEl0
  | pmevcntr (n : UInt32) | pmevtyper (n : UInt32)
  | pmevcntsvr (n : UInt32) | pmccntsvrEl1 | pmicntsvrEl1 | pmsscrEl1
  | pmxevcntrEl0 | pmxevtyperEl0
  | pmintensetEl1 | pmintenclrEl1 | pmmirEl1
  | amcrEl0 | amcfgrEl0 | amcgcrEl0 | amuserenrEl0
  | amcntenclr0El0 | amcntenset0El0 | amcntenclr1El0 | amcntenset1El0
  | amevcntr0 (n : UInt32) | amevtyper0 (n : UInt32)
  | amevcntr1 (n : UInt32) | amevtyper1 (n : UInt32)
  | amcg1idrEl0
  | amevcntvoff0 (n : UInt32) | amevcntvoff1 (n : UInt32)
  | mdscrEl1 | oslarEl1 | oslsrEl1 | osdlrEl1 | dbgprcrEl1
  | mdccintEl1 | mdccsrEl0 | dbgdtrEl0 | dbgdtrrxEl0 | dbgdtrtxEl0
  | osdtrrxEl1 | osdtrtxEl1 | oseccrEl1
  | mdrarEl1 | dbgclaimsetEl1 | dbgclaimclrEl1 | dbgauthstatusEl1
  | dbgvcr32El2
  | trfcrEl1 | trfcrEl2 | trfcrEl12
  | trblimitrEl1 | trbbaserEl1 | trbptrEl1 | trbtrgEl1 | trbmarEl1
  | trbidrEl1 | trbsrEl1 | trbsrEl2 | trbsrEl3 | trbsrEl12
  | trbmpamEl1
  | dbgbvr (n : UInt32) | dbgbcr (n : UInt32)
  | dbgwvr (n : UInt32) | dbgwcr (n : UInt32)
  | brbInj (kind : BrbRecKind)
  | brbRec (kind : BrbRecKind) (n : UInt32)
  | spmSpec (kind : SpmRegKind) (n : UInt32)
  | mpamVpm (n : UInt32)
  | pfarEl1 | erxgsrEl1 | rcwSmaskEl1 | rcwMaskEl1
  | rmrEl1 | rmrEl2 | rmrEl3 | rvbarEl1 | rvbarEl2 | rvbarEl3
  | cpacrmaskEl1 | sctlrMaskEl1 | sctlr2MaskEl1 | tcrMaskEl1 | tcr2MaskEl1
  | cpacrAliasEl1 | sctlrAliasEl1 | sctlr2AliasEl1 | tcrAliasEl1 | tcr2AliasEl1
  | actlrMaskEl1 | actlrAliasEl1
  | pmecrEl1 | pmiarEl1 | pmuacrEl1 | mdselrEl1 | mdstepopEl1
  | pmicntrEl0 | pmicfiltrEl0
  | mpamidrEl1 | mpam0El1 | mpam1El1 | mpamSmEl1
  | mpam2El2 | mpam3El3 | mpamHcrEl2 | mpamVpmvEl2
  | brbcrEl1 | brbcrEl2 | brbfcrEl1 | brbidr0El1 | brbtsEl1
  | pmscrEl1 | pmscrEl2 | pmblimitrEl1 | pmbptrEl1 | pmbsrEl1
  | pmbidrEl1 | pmsidrEl1
  | pmsicrEl1 | pmsirrEl1 | pmsfcrEl1 | pmsevfrEl1 | pmslatfrEl1
  | pmsnevfrEl1
  | pmbsrEl2 | pmbsrEl3
  | iccIar1El1 | iccEoir1El1 | iccPmrEl1 | iccSreEl1 | iccIgrpen1El1
  | iccBpr1El1 | iccCtlrEl1 | iccRprEl1 | iccHppir1El1 | iccDirEl1
  | iccNmiar1El1 | isrEl1
  | iccIar0El1 | iccEoir0El1 | iccHppir0El1 | iccBpr0El1 | iccIgrpen0El1
  | iccAp0r0El1 | iccAp0r1El1 | iccAp0r2El1 | iccAp0r3El1
  | iccAp1r0El1 | iccAp1r1El1 | iccAp1r2El1 | iccAp1r3El1
  | iccSgi0rEl1 | iccSgi1rEl1 | iccAsgi1rEl1
  | tpidrEl0 | tpidr2El0 | tpidrEl1 | tpidrroEl0 | scxtnumEl0 | scxtnumEl1
  | scxtnumEl2 | scxtnumEl3 | cntkctlEl1
  | spEl0 | spEl1 | nzcv | daif | currentEl | spsel | tco
  | fpcr | fpsr
  | pan | uao | dit | ssbs | allint
  | cntvoffEl2 | cnthctlEl2
  | cnthpCtlEl2 | cnthpTvalEl2 | cnthpCvalEl2
  | cnthvCtlEl2 | cnthvTvalEl2 | cnthvCvalEl2
  | cnthpsCtlEl2 | cnthpsTvalEl2 | cnthpsCvalEl2
  | cnthvsCtlEl2 | cnthvsTvalEl2 | cnthvsCvalEl2
  | sctlrEl2 | ttbr0El2 | tcrEl2 | mairEl2 | vpidrEl2
  | ichHcrEl2 | ichVmcrEl2
  | ichVtrEl2 | ichMisrEl2 | ichEisrEl2 | ichElrsrEl2
  | ichAp0r0El2 | ichAp0r1El2 | ichAp0r2El2 | ichAp0r3El2
  | ichAp1r0El2 | ichAp1r1El2 | ichAp1r2El2 | ichAp1r3El2
  | ichLr0El2 | ichLr1El2 | ichLr2El2 | ichLr3El2 | ichLr4El2
  | ichLr5El2 | ichLr6El2 | ichLr7El2 | ichLr8El2 | ichLr9El2
  | ichLr10El2 | ichLr11El2 | ichLr12El2 | ichLr13El2 | ichLr14El2
  | ichLr15El2
  | svcr
  | fpmr
  | scrEl3 | vbarEl3 | elrEl3 | spsrEl3 | esrEl3 | farEl3
  | sctlrEl3 | sctlr2El3 | ttbr0El3 | tcrEl3 | mairEl3 | cptrEl3 | smcrEl3
  | tfsrEl3 | tpidrEl3
  | fgwte3El3 | mdcrEl3
  | mair2El1 | mair2El2 | mair2El3 | mair2El12
  | amair2El1 | amair2El2 | amair2El3 | amair2El12
  | mecidP0El2 | mecidA0El2 | mecidP1El2 | mecidA1El2
  | vmecidPEl2 | vmecidAEl2 | mecidRlAEl3 | mecidrEl2
  | hacdbsbrEl2 | hacdbsconsEl2
  | gpccrEl3 | gptbrEl3 | gpcbwEl3
  | hdbssbrEl2 | hdbssprodEl2
  | spmaccessrEl1 | spmaccessrEl2 | spmaccessrEl3
  | spmiidrEl1 | spmdevarchEl1 | spmdevaffEl1 | spmcfgrEl1
  | spmintensetEl1 | spmintenclrEl1
  | spmcrEl0 | spmcntensetEl0 | spmcntenclrEl0 | spmovsclrEl0 | spmselrEl0
  | spmovssetEl0 | spmscrEl1 | spmrootcrEl3 | spmzrEl0
  | pmbmarEl1 | pmsdsfrEl1
  | afsr0El2 | afsr1El2 | afsr0El3 | afsr1El3 | amairEl2 | amairEl3
  | actlrEl2 | actlrEl3 | hpfarEl2 | mfarEl3 | pfarEl2
  | disrEl1 | vdisrEl2 | vdisrEl3 | vsesrEl2 | vsesrEl3
  | hacrEl2 | idAa64Afr0El1 | idAa64Afr1El1 | idAfr0El1
  | sctlrMaskEl2 | actlrMaskEl2 | cptrMaskEl2 | sctlr2MaskEl2
  | tcrMaskEl2 | tcr2MaskEl2
  | idAa64Fpfr0El1 | mvfr0El1 | mvfr1El1 | mvfr2El1 | ttbr1El2
  | cntpsCtlEl1 | cntpsCvalEl1 | cntpsTvalEl1
  | vsttbrEl2 | vstcrEl2
  | mpambwIdrEl1 | mpambwCapEl2 | mpambwSmEl1
  | mpambw0El1 | mpambw1El1 | mpambw2El2 | mpambw3El3
  | idAa64Dfr1El1 | idAa64Dfr2El1
  | dlrEl0 | dspsrEl0
  | idPfr1El1
  | idPfr2El1
  | idDfr0El1
  | idDfr1El1
  | idMmfr0El1
  | idMmfr1El1
  | idMmfr2El1
  | idMmfr3El1
  | idMmfr4El1
  | idMmfr5El1
  | idIsar0El1
  | idIsar1El1
  | idIsar2El1
  | idIsar3El1
  | idIsar4El1
  | idIsar5El1
  | idIsar6El1
  | spsrIrq
  | spsrAbt
  | spsrUnd
  | spsrFiq
  | dacr32El2
  | fpexc32El2
  | ifsr32El2
  | sder32El2
  | sder32El3
  | ttbr0El12
  | ttbr1El12
  | sctlrEl12
  | sctlr2El12
  | cpacrEl12
  | tcrEl12
  | mairEl12
  | smcrEl12
  | vbarEl12
  | elrEl12
  | spsrEl12
  | esrEl12
  | farEl12
  | contextidrEl12
  | afsr0El12
  | afsr1El12
  | amairEl12
  | zcrEl12
  | tfsrEl12
  | cntkctlEl12
  | scxtnumEl12
  | pfarEl12
  | brbcrEl12
  | pmscrEl12
  | mpam1El12
  | spmaccessrEl12
  | trcitecrEl1 | trcitecrEl2 | trcitecrEl12
  | iccSreEl2 | iccCtlrEl3 | iccSreEl3 | iccIgrpen1El3
  | cntscaleEl2 | cntiscaleEl2 | cntvfrqEl2
  | trcSeqrstevr | trcSeqstr
  | mpuirEl1 | mpuirEl2 | prenrEl1 | prenrEl2
  | prselrEl1 | prselrEl2 | prbarEl1 | prbarEl2 | prlarEl1 | prlarEl2
  | trcPrgctlr
  | trcStatr
  | trcConfigr
  | trcEventctl0r
  | trcEventctl1r
  | trcStallctlr
  | trcTsctlr
  | trcSyncpr
  | trcCcctlr
  | trcBbctlr
  | trcTraceidr
  | trcVictlr
  | trcIdr0
  | trcIdr1
  | trcIdr2
  | trcIdr3
  | trcIdr4
  | trcIdr5
  | trcIdr6
  | trcIdr7
  | trcIdr8
  | trcIdr9
  | trcIdr10
  | trcIdr11
  | trcIdr12
  | trcIdr13
deriving DecidableEq, Repr, Inhabited

def SysRegId.code : SysRegId → UInt32
  | .actlrEl1 => 0xD5381020
  | .parEl1 => 0xD5387400
  | .gmidEl1 => 0xD5390080
  | .ttbr0El1 => 0xD5382000
  | .ttbr1El1 => 0xD5382020
  | .ttbr0El12 => 0xD53D2000
  | .ttbr1El12 => 0xD53D2020
  | .sctlrEl12 => 0xD53D1000
  | .sctlr2El12 => 0xD53D1060
  | .cpacrEl12 => 0xD53D1040
  | .tcrEl12 => 0xD53D2040
  | .mairEl12 => 0xD53DA200
  | .smcrEl12 => 0xD53D12C0
  | .vbarEl12 => 0xD53DC000
  | .elrEl12 => 0xD53D4020
  | .spsrEl12 => 0xD53D4000
  | .esrEl12 => 0xD53D5200
  | .farEl12 => 0xD53D6000
  | .contextidrEl12 => 0xD53DD020
  | .afsr0El12 => 0xD53D5100
  | .afsr1El12 => 0xD53D5120
  | .amairEl12 => 0xD53DA300
  | .zcrEl12 => 0xD53D1200
  | .tfsrEl12 => 0xD53D5600
  | .cntkctlEl12 => 0xD53DE100
  | .scxtnumEl12 => 0xD53DD0E0
  | .pfarEl12 => 0xD53D60A0
  | .brbcrEl12 => 0xD5359000
  | .pmscrEl12 => 0xD53D9900
  | .mpam1El12 => 0xD53DA500
  | .spmaccessrEl12 => 0xD5359D60
  | .sctlrEl1 => 0xD5381000
  | .sctlr2El1 => 0xD5381060
  | .tcrEl1 => 0xD5382040
  | .mairEl1 => 0xD538A200
  | .cpacrEl1 => 0xD5381040
  | .smcrEl1 => 0xD53812C0
  | .smpriEl1 => 0xD5381280
  | .vbarEl1 => 0xD538C000
  | .elrEl1 => 0xD5384020
  | .spsrEl1 => 0xD5384000
  | .esrEl1 => 0xD5385200
  | .farEl1 => 0xD5386000
  | .contextidrEl1 => 0xD538D020
  | .contextidrEl2 => 0xD53CD020
  | .afsr0El1 => 0xD5385100
  | .afsr1El1 => 0xD5385120
  | .amairEl1 => 0xD538A300
  | .zcrEl1 => 0xD5381200
  | .zcrEl2 => 0xD53C1200
  | .zcrEl3 => 0xD53E1200
  | .accdataEl1 => 0xD538D0A0
  | .tcr2El1 => 0xD5382060
  | .tcr2El2 => 0xD53C2060
  | .tcr2El12 => 0xD53D2060
  | .pirEl1 => 0xD538A260
  | .pire0El1 => 0xD538A240
  | .porEl0 => 0xD53BA280
  | .porEl1 => 0xD538A280
  | .pirEl12 => 0xD53DA260
  | .pire0El12 => 0xD53DA240
  | .porEl12 => 0xD53DA280
  | .pirEl2 => 0xD53CA260
  | .pire0El2 => 0xD53CA240
  | .porEl2 => 0xD53CA280
  | .pirEl3 => 0xD53EA260
  | .porEl3 => 0xD53EA280
  | .s2pirEl2 => 0xD53CA2A0
  | .s2porEl1 => 0xD538A2A0
  | .idAa64Mmfr3El1 => 0xD5380760
  | .gcscre0El1 => 0xD5382540
  | .gcscrEl1 => 0xD5382500
  | .gcscrEl2 => 0xD53C2500
  | .gcscrEl3 => 0xD53E2500
  | .gcscrEl12 => 0xD53D2500
  | .gcsprEl0 => 0xD53B2520
  | .gcsprEl1 => 0xD5382520
  | .gcsprEl2 => 0xD53C2520
  | .gcsprEl3 => 0xD53E2520
  | .gcsprEl12 => 0xD53D2520
  | .tfsrEl1 => 0xD5385600
  | .tfsre0El1 => 0xD5385620
  | .gcrEl1 => 0xD53810C0
  | .rgsrEl1 => 0xD53810A0
  | .apiaKeyLoEl1 => 0xD5382100
  | .apiaKeyHiEl1 => 0xD5382120
  | .apibKeyLoEl1 => 0xD5382140
  | .apibKeyHiEl1 => 0xD5382160
  | .apdaKeyLoEl1 => 0xD5382200
  | .apdaKeyHiEl1 => 0xD5382220
  | .apdbKeyLoEl1 => 0xD5382240
  | .apdbKeyHiEl1 => 0xD5382260
  | .apgaKeyLoEl1 => 0xD5382300
  | .apgaKeyHiEl1 => 0xD5382320
  | .cntpctEl0 => 0xD53BE020
  | .cntpctssEl0 => 0xD53BE0A0
  | .cntpCvalEl0 => 0xD53BE240
  | .cntpCtlEl0 => 0xD53BE220
  | .cntpTvalEl0 => 0xD53BE200
  | .cntvctEl0 => 0xD53BE040
  | .cntvctssEl0 => 0xD53BE0C0
  | .cntvCvalEl0 => 0xD53BE340
  | .cntvCtlEl0 => 0xD53BE320
  | .cntvTvalEl0 => 0xD53BE300
  | .cntfrqEl0 => 0xD53BE000
  | .cntpTvalEl02 => 0xD53DE200
  | .cntpCtlEl02 => 0xD53DE220
  | .cntpCvalEl02 => 0xD53DE240
  | .cntvTvalEl02 => 0xD53DE300
  | .cntvCtlEl02 => 0xD53DE320
  | .cntvCvalEl02 => 0xD53DE340
  | .dczidEl0 => 0xD53B00E0
  | .rndr => 0xD53B2400
  | .rndrrs => 0xD53B2420
  | .midrEl1 => 0xD5380000
  | .mpidrEl1 => 0xD53800A0
  | .idAa64Pfr0El1 => 0xD5380400
  | .idAa64Mmfr0El1 => 0xD5380700
  | .idAa64Isar0El1 => 0xD5380600
  | .idAa64Pfr1El1 => 0xD5380420
  | .idAa64Dfr0El1 => 0xD5380500
  | .idAa64Isar1El1 => 0xD5380620
  | .idAa64Isar2El1 => 0xD5380640
  | .idAa64Pfr2El1 => 0xD5380440
  | .idAa64Isar3El1 => 0xD5380660
  | .idAa64Mmfr4El1 => 0xD5380780
  | .idAa64Mmfr1El1 => 0xD5380720
  | .idAa64Mmfr2El1 => 0xD5380740
  | .idAa64Zfr0El1 => 0xD5380480
  | .idAa64Smfr0El1 => 0xD53804A0
  | .revidrEl1 => 0xD53800C0
  | .aidrEl1 => 0xD53900E0
  | .smidrEl1 => 0xD53900C0
  | .idPfr0El1 => 0xD5380100
  | .impDefCrn11El1 => 0xD538B000
  | .impDefCrn15El1 => 0xD538F000
  | .lorSaEl1 => 0xD538A400
  | .lorEaEl1 => 0xD538A420
  | .lorNEl1 => 0xD538A440
  | .lorCEl1 => 0xD538A460
  | .lorIdEl1 => 0xD538A4E0
  | .errIdrEl1 => 0xD5385300
  | .errSelrEl1 => 0xD5385320
  | .erxFrEl1 => 0xD5385400
  | .erxCtlrEl1 => 0xD5385420
  | .erxStatusEl1 => 0xD5385440
  | .erxAddrEl1 => 0xD5385460
  | .erxPfGfEl1 => 0xD5385480
  | .erxPfGctlEl1 => 0xD53854A0
  | .erxPfGcdnEl1 => 0xD53854C0
  | .erxMisc0El1 => 0xD5385500
  | .erxMisc1El1 => 0xD5385520
  | .erxMisc2El1 => 0xD5385540
  | .erxMisc3El1 => 0xD5385560
  | .ctrEl0 => 0xD53B0020
  | .ccsidrEl1 => 0xD5390000
  | .clidrEl1 => 0xD5390020
  | .ccsidr2El1 => 0xD5390040
  | .csselrEl1 => 0xD53A0000
  | .hcrEl2 => 0xD53C1100
  | .cptrEl2 => 0xD53C1140
  | .smcrEl2 => 0xD53C12C0
  | .smprimapEl2 => 0xD53C12A0
  | .vncrEl2 => 0xD53C2200
  | .vttbrEl2 => 0xD53C2100
  | .vtcrEl2 => 0xD53C2140
  | .vbarEl2 => 0xD53CC000
  | .elrEl2 => 0xD53C4020
  | .spsrEl2 => 0xD53C4000
  | .esrEl2 => 0xD53C5200
  | .farEl2 => 0xD53C6000
  | .spEl2 => 0xD53E4100
  | .tpidrEl2 => 0xD53CD040
  | .scxtnumEl2 => 0xD53CD0E0
  | .vmpidrEl2 => 0xD53C00A0
  | .cntscaleEl2 => 0xD53CE080
  | .cntiscaleEl2 => 0xD53CE0A0
  | .cntvfrqEl2 => 0xD53CE0E0
  | .cntpoffEl2 => 0xD53CE0C0
  | .hcrxEl2 => 0xD53C1240
  | .mdcrEl2 => 0xD53C1120
  | .hstrEl2 => 0xD53C1160
  | .hfgrtrEl2 => 0xD53C1180
  | .hfgwtrEl2 => 0xD53C11A0
  | .hdfgrtrEl2 => 0xD53C3180
  | .hdfgwtrEl2 => 0xD53C31A0
  | .hfgitrEl2 => 0xD53C11C0
  | .hdfgrtr2El2 => 0xD53C3100
  | .hdfgwtr2El2 => 0xD53C3120
  | .hfgrtr2El2 => 0xD53C3140
  | .hfgwtr2El2 => 0xD53C3160
  | .hfgitr2El2 => 0xD53C31E0
  | .pmevcntr n => (0xD53BE800 : UInt32) + ((n &&& 0x1F) <<< 5)
  | .pmevtyper n => (0xD53BEC00 : UInt32) + ((n &&& 0x1F) <<< 5)
  | .pmccntsvrEl1 => 0xD530EBE0
  | .pmicntsvrEl1 => 0xD530EC00
  | .pmevcntsvr n =>
      (0xD530E800 : UInt32) + (((n >>> 3) &&& 3) <<< 8) +
        ((n &&& 7) <<< 5)
  | .pmsscrEl1 => 0xD5389D60
  | .pmxevcntrEl0 => 0xD53B9D40
  | .pmxevtyperEl0 => 0xD53B9D20
  | .pmcrEl0 => 0xD53B9C00
  | .pmcntensetEl0 => 0xD53B9C20
  | .pmcntenclrEl0 => 0xD53B9C40
  | .pmovsclrEl0 => 0xD53B9C60
  | .pmswincEl0 => 0xD53B9C80
  | .pmselrEl0 => 0xD53B9CA0
  | .pmceid0El0 => 0xD53B9CC0
  | .pmceid1El0 => 0xD53B9CE0
  | .pmccntrEl0 => 0xD53B9D00
  | .pmccfiltrEl0 => 0xD53BEFE0
  | .pmuserenrEl0 => 0xD53B9E00
  | .pmzrEl0 => 0xD53B9D80
  | .pmovssetEl0 => 0xD53B9E60
  | .pmintensetEl1 => 0xD5389E20
  | .pmintenclrEl1 => 0xD5389E40
  | .pmmirEl1 => 0xD5389EC0
  | .amcrEl0 => 0xD53BD200
  | .amcfgrEl0 => 0xD53BD220
  | .amcgcrEl0 => 0xD53BD240
  | .amuserenrEl0 => 0xD53BD260
  | .amcg1idrEl0 => 0xD53BD2C0
  | .amcntenclr0El0 => 0xD53BD280
  | .amcntenset0El0 => 0xD53BD2A0
  | .amcntenclr1El0 => 0xD53BD300
  | .amcntenset1El0 => 0xD53BD320
  | .amevcntr0 n => (0xD53BD400 : UInt32) + ((n &&& 3) <<< 5)
  | .amevtyper0 n => (0xD53BD600 : UInt32) + ((n &&& 3) <<< 5)
  | .amevcntr1 n =>
      (0xD53BDC00 : UInt32) + (((n >>> 3) &&& 1) <<< 8) +
        ((n &&& 7) <<< 5)
  | .amevtyper1 n =>
      (0xD53BDE00 : UInt32) + (((n >>> 3) &&& 1) <<< 8) +
        ((n &&& 7) <<< 5)
  | .amevcntvoff0 n =>
      (0xD53CD800 : UInt32) + (((n >>> 3) &&& 1) <<< 8) +
        ((n &&& 7) <<< 5)
  | .amevcntvoff1 n =>
      (0xD53CDA00 : UInt32) + (((n >>> 3) &&& 1) <<< 8) +
        ((n &&& 7) <<< 5)
  | .hafgrtrEl2 => 0xD53C31C0
  | .dbgbvr n => (0xD5300080 : UInt32) + ((n &&& 0xF) <<< 8)
  | .dbgbcr n => (0xD53000A0 : UInt32) + ((n &&& 0xF) <<< 8)
  | .dbgwvr n => (0xD53000C0 : UInt32) + ((n &&& 0xF) <<< 8)
  | .dbgwcr n => (0xD53000E0 : UInt32) + ((n &&& 0xF) <<< 8)
  | .mdscrEl1 => 0xD5300240
  | .mdccintEl1 => 0xD5300200
  | .mdccsrEl0 => 0xD5330100
  | .dbgdtrEl0 => 0xD5330400
  | .dlrEl0 => 0xD53B4520
  | .dspsrEl0 => 0xD53B4500
  | .idPfr1El1 => 0xD5380120
  | .idPfr2El1 => 0xD5380380
  | .idDfr0El1 => 0xD5380140
  | .idDfr1El1 => 0xD53803A0
  | .idMmfr0El1 => 0xD5380180
  | .idMmfr1El1 => 0xD53801A0
  | .idMmfr2El1 => 0xD53801C0
  | .idMmfr3El1 => 0xD53801E0
  | .idMmfr4El1 => 0xD53802C0
  | .idMmfr5El1 => 0xD53803C0
  | .idIsar0El1 => 0xD5380200
  | .idIsar1El1 => 0xD5380220
  | .idIsar2El1 => 0xD5380240
  | .idIsar3El1 => 0xD5380260
  | .idIsar4El1 => 0xD5380280
  | .idIsar5El1 => 0xD53802A0
  | .idIsar6El1 => 0xD53802E0
  | .spsrIrq => 0xD53C4300
  | .spsrAbt => 0xD53C4320
  | .spsrUnd => 0xD53C4340
  | .spsrFiq => 0xD53C4360
  | .dacr32El2 => 0xD53C3000
  | .fpexc32El2 => 0xD53C5300
  | .ifsr32El2 => 0xD53C5020
  | .sder32El2 => 0xD53C1320
  | .sder32El3 => 0xD53E1120
  | .dbgdtrrxEl0 => 0xD5330500
  | .dbgdtrtxEl0 => 0xD5330500
  | .osdtrrxEl1 => 0xD5300040
  | .osdtrtxEl1 => 0xD5300340
  | .oseccrEl1 => 0xD5300640
  | .mdrarEl1 => 0xD5301000
  | .dbgclaimsetEl1 => 0xD53078C0
  | .dbgclaimclrEl1 => 0xD53079C0
  | .dbgauthstatusEl1 => 0xD5307EC0
  | .dbgvcr32El2 => 0xD5340700
  | .trfcrEl1 => 0xD5381220
  | .trfcrEl2 => 0xD53C1220
  | .trfcrEl12 => 0xD53D1220
  | .trcitecrEl1 => 0xD5381260
  | .trcitecrEl2 => 0xD53C1260
  | .trcitecrEl12 => 0xD53D1260
  | .trblimitrEl1 => 0xD5389B00
  | .trbptrEl1 => 0xD5389B20
  | .trbbaserEl1 => 0xD5389B40
  | .trbsrEl1 => 0xD5389B60
  | .trbmarEl1 => 0xD5389B80
  | .trbtrgEl1 => 0xD5389BC0
  | .trbidrEl1 => 0xD5389BE0
  | .trbsrEl2 => 0xD53C9B60
  | .trbsrEl3 => 0xD53E9B60
  | .trbsrEl12 => 0xD53D9B60
  | .trbmpamEl1 => 0xD5389BA0
  | .mair2El1 => 0xD538A220
  | .mair2El2 => 0xD53CA120
  | .mair2El3 => 0xD53EA120
  | .mair2El12 => 0xD53DA220
  | .amair2El1 => 0xD538A320
  | .amair2El2 => 0xD53CA320
  | .amair2El3 => 0xD53EA320
  | .amair2El12 => 0xD53DA320
  | .mecidP0El2 => 0xD53CA800
  | .mecidA0El2 => 0xD53CA820
  | .mecidP1El2 => 0xD53CA840
  | .mecidA1El2 => 0xD53CA860
  | .mecidrEl2 => 0xD53CA8E0
  | .vmecidPEl2 => 0xD53CA900
  | .vmecidAEl2 => 0xD53CA920
  | .mecidRlAEl3 => 0xD53EAA20
  | .hacdbsbrEl2 => 0xD53C2380
  | .hacdbsconsEl2 => 0xD53C23A0
  | .gpccrEl3 => 0xD53E21C0
  | .gptbrEl3 => 0xD53E2180
  | .gpcbwEl3 => 0xD53E21A0
  | .hdbssbrEl2 => 0xD53C2340
  | .hdbssprodEl2 => 0xD53C2360
  | .spmaccessrEl1 => 0xD5309D60
  | .spmaccessrEl2 => 0xD5349D60
  | .spmaccessrEl3 => 0xD5369D60
  | .spmiidrEl1 => 0xD5309D80
  | .spmdevarchEl1 => 0xD5309DA0
  | .spmdevaffEl1 => 0xD5309DC0
  | .spmcfgrEl1 => 0xD5309DE0
  | .spmintensetEl1 => 0xD5309E20
  | .spmintenclrEl1 => 0xD5309E40
  | .spmcrEl0 => 0xD5339C00
  | .spmcntensetEl0 => 0xD5339C20
  | .spmcntenclrEl0 => 0xD5339C40
  | .spmovsclrEl0 => 0xD5339C60
  | .spmselrEl0 => 0xD5339CA0
  | .spmovssetEl0 => 0xD5339E60
  | .spmscrEl1 => 0xD5379EE0
  | .spmrootcrEl3 => 0xD5369EE0
  | .spmzrEl0 => 0xD5339C80
  | .spmSpec kind n =>
      let base : UInt32 :=
        match kind with
        | .evcntr => 0xD533E000
        | .evtyper => 0xD533E200
        | .evfiltr => 0xD533E400
        | .evfilt2r => 0xD533E600
        | .cgcr => 0xD5309D00
      let mask : UInt32 := if kind == .cgcr then 1 else 0xF
      base + ((n &&& mask) <<< 5)
  | .idAa64Dfr1El1 => 0xD5380520
  | .idAa64Dfr2El1 => 0xD5380540
  | .pmbmarEl1 => 0xD5389AA0
  | .pmsdsfrEl1 => 0xD5389A80
  | .afsr0El2 => 0xD53C5100
  | .afsr1El2 => 0xD53C5120
  | .afsr0El3 => 0xD53E5100
  | .afsr1El3 => 0xD53E5120
  | .amairEl2 => 0xD53CA300
  | .amairEl3 => 0xD53EA300
  | .actlrEl2 => 0xD53C1020
  | .actlrEl3 => 0xD53E1020
  | .hpfarEl2 => 0xD53C6080
  | .mfarEl3 => 0xD53E60A0
  | .pfarEl2 => 0xD53C60A0
  | .disrEl1 => 0xD538C120
  | .vdisrEl2 => 0xD53CC120
  | .vdisrEl3 => 0xD53EC120
  | .vsesrEl2 => 0xD53C5260
  | .vsesrEl3 => 0xD53E5260
  | .hacrEl2 => 0xD53C11E0
  | .idAa64Afr0El1 => 0xD5380580
  | .idAa64Afr1El1 => 0xD53805A0
  | .idAfr0El1 => 0xD5380160
  | .sctlrMaskEl2 => 0xD53C1400
  | .actlrMaskEl2 => 0xD53C1420
  | .cptrMaskEl2 => 0xD53C1440
  | .sctlr2MaskEl2 => 0xD53C1460
  | .tcrMaskEl2 => 0xD53C2740
  | .tcr2MaskEl2 => 0xD53C2760
  | .idAa64Fpfr0El1 => 0xD53804E0
  | .mvfr0El1 => 0xD5380300
  | .mvfr1El1 => 0xD5380320
  | .mvfr2El1 => 0xD5380340
  | .ttbr1El2 => 0xD53C2020
  | .cntpsCtlEl1 => 0xD53FE220
  | .cntpsCvalEl1 => 0xD53FE240
  | .cntpsTvalEl1 => 0xD53FE200
  | .vsttbrEl2 => 0xD53C2600
  | .vstcrEl2 => 0xD53C2640
  | .mpambwIdrEl1 => 0xD538A4A0
  | .mpambwCapEl2 => 0xD53CA5C0
  | .mpambwSmEl1 => 0xD538A5E0
  | .mpambw0El1 => 0xD538A5A0
  | .mpambw1El1 => 0xD538A580
  | .mpambw2El2 => 0xD53CA580
  | .mpambw3El3 => 0xD53EA580
  | .oslarEl1 => 0xD5301080
  | .oslsrEl1 => 0xD5301180
  | .osdlrEl1 => 0xD5301380
  | .dbgprcrEl1 => 0xD5301480
  | .pfarEl1 => 0xD53860A0
  | .erxgsrEl1 => 0xD5385340
  | .rcwSmaskEl1 => 0xD538D060
  | .rcwMaskEl1 => 0xD538D0C0
  | .rmrEl1 => 0xD538C040
  | .rmrEl2 => 0xD53CC040
  | .rmrEl3 => 0xD53EC040
  | .rvbarEl1 => 0xD538C020
  | .rvbarEl2 => 0xD53CC020
  | .rvbarEl3 => 0xD53EC020
  | .cpacrmaskEl1 => 0xD5381440
  | .sctlrMaskEl1 => 0xD5381400
  | .sctlr2MaskEl1 => 0xD5381460
  | .tcrMaskEl1 => 0xD5382740
  | .tcr2MaskEl1 => 0xD5382760
  | .cpacrAliasEl1 => 0xD5381480
  | .sctlrAliasEl1 => 0xD53814C0
  | .sctlr2AliasEl1 => 0xD53814E0
  | .tcrAliasEl1 => 0xD53827C0
  | .tcr2AliasEl1 => 0xD53827E0
  | .actlrMaskEl1 => 0xD5381420
  | .actlrAliasEl1 => 0xD53814A0
  | .pmecrEl1 => 0xD5389EA0
  | .pmiarEl1 => 0xD5389EE0
  | .pmicntrEl0 => 0xD53B9400
  | .pmicfiltrEl0 => 0xD53B9600
  | .pmuacrEl1 => 0xD5389E80
  | .mdselrEl1 => 0xD5300440
  | .mdstepopEl1 => 0xD5300540
  | .mpamidrEl1 => 0xD538A480
  | .mpam0El1 => 0xD538A520
  | .mpam1El1 => 0xD538A500
  | .mpamSmEl1 => 0xD538A560
  | .mpam2El2 => 0xD53CA500
  | .mpam3El3 => 0xD53EA500
  | .mpamHcrEl2 => 0xD53CA400
  | .mpamVpm n =>
      if n <= 7 then (0xD53CA600 : UInt32) + (n <<< 5)
      else match TrcRegKind.ofSlot? n with
        | some (kind, idx) => (kind.encoding? idx).getD 0
        | none => 0
  | .mpamVpmvEl2 => 0xD53CA420
  | .brbcrEl1 => 0xD5319000
  | .brbcrEl2 => 0xD5349000
  | .brbfcrEl1 => 0xD5319020
  | .brbidr0El1 => 0xD5319200
  | .brbtsEl1 => 0xD5319040
  | .brbInj kind =>
      match kind with
      | .inf => 0xD5319100
      | .src => 0xD5319120
      | .tgt => 0xD5319140
  | .brbRec kind n =>
      let kindBase : UInt32 :=
        match kind with
        | .inf => 0xD5318000
        | .src => 0xD5318020
        | .tgt => 0xD5318040
      kindBase + ((n &&& 0xF) <<< 8) + (((n >>> 4) &&& 1) <<< 7)
  | .pmscrEl1 => 0xD5389900
  | .pmscrEl2 => 0xD53C9900
  | .pmblimitrEl1 => 0xD5389A00
  | .pmbptrEl1 => 0xD5389A20
  | .pmbsrEl1 => 0xD5389A60
  | .pmbidrEl1 => 0xD5389AE0
  | .pmsidrEl1 => 0xD53899E0
  | .pmsicrEl1 => 0xD5389940
  | .pmsirrEl1 => 0xD5389960
  | .pmsfcrEl1 => 0xD5389980
  | .pmsevfrEl1 => 0xD53899A0
  | .pmslatfrEl1 => 0xD53899C0
  | .pmsnevfrEl1 => 0xD5389920
  | .pmbsrEl2 => 0xD53C9A60
  | .pmbsrEl3 => 0xD53E9A60
  | .tfsrEl2 => 0xD53C5600
  | .iccIar1El1 => 0xD538CC00
  | .iccEoir1El1 => 0xD538CC20
  | .iccPmrEl1 => 0xD5384600
  | .iccSreEl1 => 0xD538CCA0
  | .iccIgrpen1El1 => 0xD538CCE0
  | .iccBpr1El1 => 0xD538CC60
  | .iccCtlrEl1 => 0xD538CC80
  | .iccRprEl1 => 0xD538CB60
  | .iccHppir1El1 => 0xD538CC40
  | .iccDirEl1 => 0xD538CB20
  | .iccNmiar1El1 => 0xD538C9A0
  | .isrEl1 => 0xD538C100
  | .iccIar0El1 => 0xD538C800
  | .iccEoir0El1 => 0xD538C820
  | .iccHppir0El1 => 0xD538C840
  | .iccBpr0El1 => 0xD538C860
  | .iccAp0r0El1 => 0xD538C880
  | .iccAp0r1El1 => 0xD538C8A0
  | .iccAp0r2El1 => 0xD538C8C0
  | .iccAp0r3El1 => 0xD538C8E0
  | .iccAp1r0El1 => 0xD538C900
  | .iccAp1r1El1 => 0xD538C920
  | .iccAp1r2El1 => 0xD538C940
  | .iccAp1r3El1 => 0xD538C960
  | .trcSeqrstevr => 0xD5310680
  | .trcSeqstr => 0xD5310780
  | .iccSreEl2 => 0xD53CC9A0
  | .iccCtlrEl3 => 0xD53ECC80
  | .iccSreEl3 => 0xD53ECCA0
  | .iccIgrpen1El3 => 0xD53ECCE0
  | .mpuirEl1 => 0xD5380080
  | .mpuirEl2 => 0xD53C0080
  | .prenrEl1 => 0xD5386120
  | .prenrEl2 => 0xD53C6120
  | .prselrEl1 => 0xD5386220
  | .prselrEl2 => 0xD53C6220
  | .prbarEl1 => 0xD5386800
  | .prbarEl2 => 0xD53C6800
  | .prlarEl1 => 0xD5386820
  | .prlarEl2 => 0xD53C6820
  | .trcPrgctlr => 0xD5310100
  | .trcStatr => 0xD5310300
  | .trcConfigr => 0xD5310400
  | .trcEventctl0r => 0xD5310800
  | .trcEventctl1r => 0xD5310900
  | .trcStallctlr => 0xD5310B00
  | .trcTsctlr => 0xD5310C00
  | .trcSyncpr => 0xD5310D00
  | .trcCcctlr => 0xD5310E00
  | .trcBbctlr => 0xD5310F00
  | .trcTraceidr => 0xD5310020
  | .trcVictlr => 0xD5310040
  | .trcIdr0 => 0xD53108E0
  | .trcIdr1 => 0xD53109E0
  | .trcIdr2 => 0xD5310AE0
  | .trcIdr3 => 0xD5310BE0
  | .trcIdr4 => 0xD5310CE0
  | .trcIdr5 => 0xD5310DE0
  | .trcIdr6 => 0xD5310EE0
  | .trcIdr7 => 0xD5310FE0
  | .trcIdr8 => 0xD53100C0
  | .trcIdr9 => 0xD53101C0
  | .trcIdr10 => 0xD53102C0
  | .trcIdr11 => 0xD53103C0
  | .trcIdr12 => 0xD53104C0
  | .trcIdr13 => 0xD53105C0
  | .iccIgrpen0El1 => 0xD538CCC0
  | .iccSgi0rEl1 => 0xD538CBE0
  | .iccSgi1rEl1 => 0xD538CBA0
  | .iccAsgi1rEl1 => 0xD538CBC0
  | .tpidrEl0 => 0xD53BD040
  | .tpidr2El0 => 0xD53BD0A0
  | .scxtnumEl0 => 0xD53BD0E0
  | .tpidrEl1 => 0xD538D080
  | .scxtnumEl1 => 0xD538D0E0
  | .tpidrroEl0 => 0xD53BD060
  | .cntkctlEl1 => 0xD538E100
  | .spEl0 => 0xD5384100
  | .spEl1 => 0xD53C4100
  | .tco => 0xD53B42E0
  | .pan => 0xD5384260
  | .uao => 0xD5384280
  | .dit => 0xD53B42A0
  | .ssbs => 0xD53B42C0
  | .allint => 0xD5384300
  | .nzcv => 0xD53B4200
  | .daif => 0xD53B4220
  | .currentEl => 0xD5384240
  | .spsel => 0xD5384200
  | .fpcr => 0xD53B4400
  | .fpsr => 0xD53B4420
  | .cntvoffEl2 => 0xD53CE060
  | .cnthctlEl2 => 0xD53CE100
  | .cnthpCtlEl2 => 0xD53CE220
  | .cnthpTvalEl2 => 0xD53CE200
  | .cnthpCvalEl2 => 0xD53CE240
  | .cnthvCtlEl2 => 0xD53CE320
  | .cnthvTvalEl2 => 0xD53CE300
  | .cnthvCvalEl2 => 0xD53CE340
  | .cnthpsCtlEl2 => 0xD53CE520
  | .cnthpsTvalEl2 => 0xD53CE500
  | .cnthpsCvalEl2 => 0xD53CE540
  | .cnthvsCtlEl2 => 0xD53CE420
  | .cnthvsTvalEl2 => 0xD53CE400
  | .cnthvsCvalEl2 => 0xD53CE440
  | .sctlrEl2 => 0xD53C1000
  | .sctlr2El2 => 0xD53C1060
  | .ttbr0El2 => 0xD53C2000
  | .tcrEl2 => 0xD53C2040
  | .mairEl2 => 0xD53CA200
  | .vpidrEl2 => 0xD53C0000
  | .ichHcrEl2 => 0xD53CCB00
  | .ichVmcrEl2 => 0xD53CCBE0
  | .ichVtrEl2 => 0xD53CCB20
  | .ichMisrEl2 => 0xD53CCB40
  | .ichEisrEl2 => 0xD53CCB60
  | .ichElrsrEl2 => 0xD53CCBA0
  | .ichAp0r0El2 => 0xD53CC800
  | .ichAp0r1El2 => 0xD53CC820
  | .ichAp0r2El2 => 0xD53CC840
  | .ichAp0r3El2 => 0xD53CC860
  | .ichAp1r0El2 => 0xD53CC900
  | .ichAp1r1El2 => 0xD53CC920
  | .ichAp1r2El2 => 0xD53CC940
  | .ichAp1r3El2 => 0xD53CC960
  | .ichLr0El2 => 0xD53CCC00
  | .ichLr1El2 => 0xD53CCC20
  | .ichLr2El2 => 0xD53CCC40
  | .ichLr3El2 => 0xD53CCC60
  | .ichLr4El2 => 0xD53CCC80
  | .ichLr5El2 => 0xD53CCCA0
  | .ichLr6El2 => 0xD53CCCC0
  | .ichLr7El2 => 0xD53CCCE0
  | .ichLr8El2 => 0xD53CCD00
  | .ichLr9El2 => 0xD53CCD20
  | .ichLr10El2 => 0xD53CCD40
  | .ichLr11El2 => 0xD53CCD60
  | .ichLr12El2 => 0xD53CCD80
  | .ichLr13El2 => 0xD53CCDA0
  | .ichLr14El2 => 0xD53CCDC0
  | .ichLr15El2 => 0xD53CCDE0
  | .svcr => 0xD53B4240
  | .fpmr => 0xD53B4440
  | .scrEl3 => 0xD53E1100
  | .vbarEl3 => 0xD53EC000
  | .elrEl3 => 0xD53E4020
  | .spsrEl3 => 0xD53E4000
  | .esrEl3 => 0xD53E5200
  | .farEl3 => 0xD53E6000
  | .sctlrEl3 => 0xD53E1000
  | .sctlr2El3 => 0xD53E1060
  | .cptrEl3 => 0xD53E1140
  | .smcrEl3 => 0xD53E12C0
  | .tfsrEl3 => 0xD53E5600
  | .tpidrEl3 => 0xD53ED040
  | .scxtnumEl3 => 0xD53ED0E0
  | .ttbr0El3 => 0xD53E2000
  | .tcrEl3 => 0xD53E2040
  | .mairEl3 => 0xD53EA200
  | .fgwte3El3 => 0xD53E11A0
  | .mdcrEl3 => 0xD53E1320

inductive ShiftKind where
  | lsl | lsr | asr | ror
deriving DecidableEq, Repr, Inhabited

/-- The A64 instruction subset currently modelled by the executable vertical slice. -/
inductive Instr where
  | nop
  | movz (rd : Reg) (imm : UInt32) (hw : UInt32)
  | movk (rd : Reg) (imm : UInt32) (hw : UInt32)
  | movn (rd : Reg) (imm : UInt32) (hw : UInt32)
  | movzW (rd : Reg) (imm : UInt32) (hw : UInt32)
  | movkW (rd : Reg) (imm : UInt32) (hw : UInt32)
  | movnW (rd : Reg) (imm : UInt32) (hw : UInt32)
  | adr (rd : Reg) (imm21 : UInt32)
  | adrp (rd : Reg) (imm21 : UInt32)
  | addImm (rd rn : Reg) (imm : UInt32) (shift12 : Bool)
  | addsImm (rd rn : Reg) (imm : UInt32) (shift12 : Bool)
  | subImm (rd rn : Reg) (imm : UInt32) (shift12 : Bool)
  | subsImm (rd rn : Reg) (imm : UInt32) (shift12 : Bool)
  | cmpImm (rn : Reg) (imm : UInt32) (shift12 : Bool)
  | addWImm (rd rn : Reg) (imm : UInt32) (shift12 : Bool)
  | addsWImm (rd rn : Reg) (imm : UInt32) (shift12 : Bool)
  | subWImm (rd rn : Reg) (imm : UInt32) (shift12 : Bool)
  | subsWImm (rd rn : Reg) (imm : UInt32) (shift12 : Bool)
  | cmpWImm (rn : Reg) (imm : UInt32) (shift12 : Bool)
  | addReg (rd rn rm : Reg) (shift : UInt32)
  | addsReg (rd rn rm : Reg) (shift : UInt32)
  | subReg (rd rn rm : Reg) (shift : UInt32)
  | subsReg (rd rn rm : Reg) (shift : UInt32)
  | cmpReg (rn rm : Reg) (shift : UInt32)
  | addWReg (rd rn rm : Reg) (shift : UInt32)
  | addsWReg (rd rn rm : Reg) (shift : UInt32)
  | subWReg (rd rn rm : Reg) (shift : UInt32)
  | subsWReg (rd rn rm : Reg) (shift : UInt32)
  | cmpWReg (rn rm : Reg) (shift : UInt32)
  | movReg (rd rm : Reg)
  | movWReg (rd rm : Reg)
  | andReg (rd rn rm : Reg) (kind : ShiftKind) (amount : UInt32)
  | andWReg (rd rn rm : Reg) (kind : ShiftKind) (amount : UInt32)
  | orrWReg (rd rn rm : Reg) (kind : ShiftKind) (amount : UInt32)
  | eorWReg (rd rn rm : Reg) (kind : ShiftKind) (amount : UInt32)
  | andsWReg (rd rn rm : Reg) (kind : ShiftKind) (amount : UInt32)
  | bicReg (rd rn rm : Reg) (kind : ShiftKind) (amount : UInt32)
  | bicWReg (rd rn rm : Reg) (kind : ShiftKind) (amount : UInt32)
  | ornWReg (rd rn rm : Reg) (kind : ShiftKind) (amount : UInt32)
  | eonWReg (rd rn rm : Reg) (kind : ShiftKind) (amount : UInt32)
  | bicsWReg (rd rn rm : Reg) (kind : ShiftKind) (amount : UInt32)
  | orrReg (rd rn rm : Reg) (kind : ShiftKind) (amount : UInt32)
  | ornReg (rd rn rm : Reg) (kind : ShiftKind) (amount : UInt32)
  | eorReg (rd rn rm : Reg) (kind : ShiftKind) (amount : UInt32)
  | eonReg (rd rn rm : Reg) (kind : ShiftKind) (amount : UInt32)
  | andsReg (rd rn rm : Reg) (kind : ShiftKind) (amount : UInt32)
  | bicsReg (rd rn rm : Reg) (kind : ShiftKind) (amount : UInt32)
  | madd (rd rn rm ra : Reg)
  | madd32 (rd rn rm ra : Reg)
  | msub (rd rn rm ra : Reg)
  | msub32 (rd rn rm ra : Reg)
  | umulh (rd rn rm : Reg)
  | smulh (rd rn rm : Reg)
  | extr (rd rn rm : Reg) (lsb : UInt32)
  | extrW (rd rn rm : Reg) (lsb : UInt32)
  | csel (rd rn rm : Reg) (cond : Cond)
  | csinc (rd rn rm : Reg) (cond : Cond)
  | csinv (rd rn rm : Reg) (cond : Cond)
  | csneg (rd rn rm : Reg) (cond : Cond)
  | fadd (rd rn rm : Reg)
  | fsub (rd rn rm : Reg)
  | fmul (rd rn rm : Reg)
  | fdiv (rd rn rm : Reg)
  | faddS (rd rn rm : Reg)
  | fsubS (rd rn rm : Reg)
  | fmulS (rd rn rm : Reg)
  | fdivS (rd rn rm : Reg)
  | fabsS (rd rn : Reg)
  | fnegS (rd rn : Reg)
  | fsqrtS (rd rn : Reg)
  | fcmpS (rn rm : Reg)
  | fcmpZeroS (rn : Reg)
  | fminmaxS (op : FMinMaxSKind) (rd rn rm : Reg)
  | fmovGprToS (rd rn : Reg)
  | fmovSToGpr (rd rn : Reg)
  | frintS (mode : FRintSKind) (rd rn : Reg)
  | fcvtIntS (mode : FCvtIntSKind) (rd rn : Reg)
  | scvtfS (rd rn : Reg)
  | fcvtzsS (rd rn : Reg)
  | fcvtzuS (rd rn : Reg)
  | fcvtsd (rd rn : Reg)
  | fcvtds (rd rn : Reg)
  | frintN (rd rn : Reg)
  | frintP (rd rn : Reg)
  | frintM (rd rn : Reg)
  | frintZ (rd rn : Reg)
  | frintA (rd rn : Reg)
  | frintX (rd rn : Reg)
  | frintI (rd rn : Reg)
  | fcvtns (rd rn : Reg)
  | fcvtnu (rd rn : Reg)
  | fcvtps (rd rn : Reg)
  | fcvtpu (rd rn : Reg)
  | fcvtms (rd rn : Reg)
  | fcvtmu (rd rn : Reg)
  | fcvtas (rd rn : Reg)
  | fcvtau (rd rn : Reg)
  | fabs (rd rn : Reg)
  | fneg (rd rn : Reg)
  | fsqrt (rd rn : Reg)
  | fmax (rd rn rm : Reg)
  | fmin (rd rn rm : Reg)
  | fmaxnm (rd rn rm : Reg)
  | fminnm (rd rn rm : Reg)
  | fmadd (rd rn rm ra : Reg)
  | fmsub (rd rn rm ra : Reg)
  | fnmadd (rd rn rm ra : Reg)
  | fnmsub (rd rn rm ra : Reg)
  | fmaddS (rd rn rm ra : Reg)
  | fmsubS (rd rn rm ra : Reg)
  | fnmaddS (rd rn rm ra : Reg)
  | fnmsubS (rd rn rm ra : Reg)
  | fcmp (rn rm : Reg)
  | fcmpZero (rn : Reg)
  | fmovReg (rd rn : Reg)
  | fmovGprToFp (rd rn : Reg)
  | fmovFpToGpr (rd rn : Reg)
  | scvtf (rd rn : Reg)
  | fcvtzs (rd rn : Reg)
  | fcvtzu (rd rn : Reg)
  | vadd16b (rd rn rm : Reg)
  | vsub16b (rd rn rm : Reg)
  | vadd8b (rd rn rm : Reg)
  | vsub8b (rd rn rm : Reg)
  | vadd4s (rd rn rm : Reg)
  | vsub4s (rd rn rm : Reg)
  | vmul4s (rd rn rm : Reg)
  | vadd2d (rd rn rm : Reg)
  | vsub2d (rd rn rm : Reg)
  | addpD (rd rn : Reg)
  | saddw2d (rd rn rm : Reg)
  | saddw2dHigh (rd rn rm : Reg)
  | vdup16b (rd rn : Reg)
  | vdup4s (rd rn : Reg)
  | vzero16b (rd : Reg)
  | vzero2d (rd : Reg)
  | vand16b (rd rn rm : Reg)
  | vbic16b (rd rn rm : Reg)
  | veor (rd rn rm : Reg)
  | vorr (rd rn rm : Reg)
  | vAddSize (size : VecSize) (rd rn rm : Reg)
  | vSubSize (size : VecSize) (rd rn rm : Reg)
  | vMulSize (size : VecSize) (rd rn rm : Reg)
  | vMinMax (size : VecSize) (op : VMinMaxKind) (rd rn rm : Reg)
  | vCmp (size : VecSize) (op : VCmpKind) (rd rn rm : Reg)
  | vMla (size : VecSize) (sub : Bool) (rd rn rm : Reg)
  | vUnary (size : VecSize) (op : VUnaryKind) (rd rn : Reg)
  | vMovi (size : VecSize) (imm8 shift : UInt32) (rd : Reg)
  | vFp (op : VecFpOp)
  | vShiftImm (size : VecSize) (op : VShiftKind) (shift : UInt32) (rd rn : Reg)
  | ubfm (rd rn : Reg) (immr imms : UInt32)
  | sbfm (rd rn : Reg) (immr imms : UInt32)
  | ubfmW (rd rn : Reg) (immr imms : UInt32)
  | sbfmW (rd rn : Reg) (immr imms : UInt32)
  | andImm (rd rn : Reg) (n immr imms : UInt32)
  | orrImm (rd rn : Reg) (n immr imms : UInt32)
  | eorImm (rd rn : Reg) (n immr imms : UInt32)
  | andsImm (rd rn : Reg) (n immr imms : UInt32)
  | udiv (rd rn rm : Reg)
  | sdiv (rd rn rm : Reg)
  | lslv (rd rn rm : Reg)
  | lsrv (rd rn rm : Reg)
  | asrv (rd rn rm : Reg)
  | rorv (rd rn rm : Reg)
  | clz (rd rn : Reg)
  | rbit (rd rn : Reg)
  | rev16 (rd rn : Reg)
  | rev32 (rd rn : Reg)
  | rev (rd rn : Reg)
  | mrs (rd : Reg) (id : SysRegId) (wide : Bool := false)
  | msr (id : SysRegId) (rn : Reg) (wide : Bool := false)
  | eret
  | b (imm26 : UInt32)
  | bl (imm26 : UInt32)
  | br (rn : Reg)
  | blr (rn : Reg)
  | bCond (cond : Cond) (imm19 : UInt32) (consistent : Bool)
  | cbz (rt : Reg) (imm19 : UInt32)
  | cbnz (rt : Reg) (imm19 : UInt32)
  | cbz32 (rt : Reg) (imm19 : UInt32)
  | cbnz32 (rt : Reg) (imm19 : UInt32)
  | ldrLiteral64 (rt : Reg) (imm19 : UInt32)
  | ldrLiteral32 (rt : Reg) (imm19 : UInt32)
  | ldrQ (rt rn : Reg) (imm12 : UInt32)
  | strQ (rt rn : Reg) (imm12 : UInt32)
  | ldrD (rt rn : Reg) (imm12 : UInt32)
  | strD (rt rn : Reg) (imm12 : UInt32)
  | ldrS (rt rn : Reg) (imm12 : UInt32)
  | strS (rt rn : Reg) (imm12 : UInt32)
  | ldr64 (rt rn : Reg) (imm12 : UInt32)
  | str64 (rt rn : Reg) (imm12 : UInt32)
  | ldr32 (rt rn : Reg) (imm12 : UInt32)
  | str32 (rt rn : Reg) (imm12 : UInt32)
  | ldrb (rt rn : Reg) (imm12 : UInt32)
  | strb (rt rn : Reg) (imm12 : UInt32)
  | ldrh (rt rn : Reg) (imm12 : UInt32)
  | strh (rt rn : Reg) (imm12 : UInt32)
  | ldrsb64 (rt rn : Reg) (imm12 : UInt32)
  | ldrsh64 (rt rn : Reg) (imm12 : UInt32)
  | ldrsw (rt rn : Reg) (imm12 : UInt32)
  | ldrswPost (rt rn : Reg) (imm9 : UInt32)
  | ldrswPre (rt rn : Reg) (imm9 : UInt32)
  | ldr64Reg (rt rn rm : Reg)
  | str64Reg (rt rn rm : Reg)
  | ldr32Reg (rt rn rm : Reg)
  | str32Reg (rt rn rm : Reg)
  | ldrbReg (rt rn rm : Reg)
  | strbReg (rt rn rm : Reg)
  | ldrhReg (rt rn rm : Reg)
  | strhReg (rt rn rm : Reg)
  | ldr64Post (rt rn : Reg) (imm9 : UInt32)
  | str64Post (rt rn : Reg) (imm9 : UInt32)
  | ldr64Pre (rt rn : Reg) (imm9 : UInt32)
  | str64Pre (rt rn : Reg) (imm9 : UInt32)
  | ldr32Post (rt rn : Reg) (imm9 : UInt32)
  | str32Post (rt rn : Reg) (imm9 : UInt32)
  | ldr32Pre (rt rn : Reg) (imm9 : UInt32)
  | str32Pre (rt rn : Reg) (imm9 : UInt32)
  | ldar64 (rt rn : Reg)
  | stlr64 (rt rn : Reg)
  | ldxr64 (rt rn : Reg)
  | stxr64 (ws rt rn : Reg)
  | ldar32 (rt rn : Reg)
  | stlr32 (rt rn : Reg)
  | ldxr32 (rt rn : Reg)
  | stxr32 (ws rt rn : Reg)
  | ldadd64 (rs rt rn : Reg)
  | ldadd32 (rs rt rn : Reg)
  | cas64 (rs rt rn : Reg)
  | cas32 (rs rt rn : Reg)
  | ldur64 (rt rn : Reg) (imm9 : UInt32)
  | stur64 (rt rn : Reg) (imm9 : UInt32)
  | ldur32 (rt rn : Reg) (imm9 : UInt32)
  | stur32 (rt rn : Reg) (imm9 : UInt32)
  | ldpQ (rt rt2 rn : Reg) (imm7 : UInt32)
  | stpQ (rt rt2 rn : Reg) (imm7 : UInt32)
  | ldp64 (mode : PairMode) (rt rt2 rn : Reg) (imm7 : UInt32)
  | stp64 (mode : PairMode) (rt rt2 rn : Reg) (imm7 : UInt32)
  | ldp64Pre (rt rt2 rn : Reg) (imm7 : UInt32)
  | stp64Pre (rt rt2 rn : Reg) (imm7 : UInt32)
  | ldp64Post (rt rt2 rn : Reg) (imm7 : UInt32)
  | stp64Post (rt rt2 rn : Reg) (imm7 : UInt32)
  | svc (imm16 : UInt32)
  | ret (rn : Reg)
deriving DecidableEq, Repr, Inhabited

end Arm64
