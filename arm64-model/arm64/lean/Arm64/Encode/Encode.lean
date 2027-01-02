-- SPDX-License-Identifier: Apache-2.0
import Arm64.Syntax.Instr
import Arm64.State.FpSimd
import Arm64.Decode.Decode

namespace Arm64

private def imm21Parts (imm : UInt32) : UInt32 × UInt32 :=
  ((imm &&& 3) <<< 29, ((imm >>> 2) &&& 0x7FFFF) <<< 5)

private def pairPrefix (base : UInt32) (rt rt2 rn : Reg) (imm7 : UInt32) : UInt32 :=
  base ||| ((imm7 &&& 0x7F) <<< 15) ||| (rt2.val.toUInt32 <<< 10)
    ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32

private def selectEncode (op op2 : UInt32) (rd rn rm : Reg) (cond : Cond) : UInt32 :=
  (0x9A800000 : UInt32) ||| (op <<< 30) ||| (rm.val.toUInt32 <<< 16)
    ||| (condBits cond <<< 12) ||| (op2 <<< 10)
    ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32

private def dp2Encode (opcode : UInt32) (rd rn rm : Reg) : UInt32 :=
  (0x9AC00000 : UInt32) ||| (opcode <<< 10) ||| (rm.val.toUInt32 <<< 16)
    ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32

private def dp2EncodeW (opcode : UInt32) (rd rn rm : Reg) : UInt32 :=
  (0x1AC00000 : UInt32) ||| (opcode <<< 10) ||| (rm.val.toUInt32 <<< 16)
    ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32

private def oneSourceEncode (opcode : UInt32) (rd rn : Reg) : UInt32 :=
  (0xDAC00000 : UInt32) ||| (opcode <<< 10)
    ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32

private def addShiftEncodeBits (shift : UInt32) : UInt32 :=
  (((shift >>> 8) &&& 3) <<< 22) ||| ((shift &&& 0x3F) <<< 10)

private def logicRegEncode (base : UInt32) (nbit : UInt32) (rd rn rm : Reg)
    (kind : ShiftKind) (amount : UInt32) : UInt32 :=
  base ||| (shiftKindBits kind <<< 22) ||| (nbit <<< 21) ||| ((amount &&& 0x3F) <<< 10)
    ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32


private def vecSizeQBit (size : VecSize) : UInt32 :=
  if vecSizeIsQ size then (0x40000000 : UInt32) else 0

private def vecSizeField (size : VecSize) : UInt32 :=
  match size with
  | .b16 | .b8 => 0
  | .h8 | .h4 => 1
  | .s4 | .s2 => 2
  | .d2 => 3

private def vec3SameEncode (base : UInt32) (size : VecSize) (rd rn rm : Reg) : UInt32 :=
  base ||| vecSizeQBit size ||| (vecSizeField size <<< 22)
    ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32


private def vecFpSizeFields (size : VecSize) : UInt32 :=
  vecSizeQBit size ||| (if size = .d2 then (0x00400000 : UInt32) else 0)

private def vecFp3SameEncode (base : UInt32) (size : VecSize) (rd rn rm : Reg) : UInt32 :=
  base ||| vecFpSizeFields size
    ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32

private def vecFpUnaryEncode (base : UInt32) (size : VecSize) (rd rn : Reg) : UInt32 :=
  base ||| vecFpSizeFields size ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32

/-- Whether a TLBIP Rt field names a valid 128-bit SYSP register pair:
    an even Rt from 0..30 with Rt2 = Rt + 1, or both XZR (31). -/
def tlbipPairValid (rt rt2 : Reg) : Bool :=
  (rt.val == 31 && rt2.val == 31) ||
  (rt.val % 2 == 0 && rt.val < 31 && rt2.val == rt.val + 1 && rt2.val < 32)

private def encodeZaBfmlal (isSub : Bool) (form : SmeZaDotForm)
    (nreg : UInt32) (wv : Reg) (offset : UInt32) (zn zm : Reg) : UInt32 :=
  let base? : Option UInt32 :=
    match form with
    | .zzv =>
        if nreg == 1 then some 0xC1200C10
        else if nreg == 2 then some 0xC1200810
        else if nreg == 4 then some 0xC1300810
        else none
    | .zzw =>
        if nreg == 2 then some 0xC1A00810
        else if nreg == 4 then some 0xC1A10810
        else none
  let sBit : UInt32 := if isSub then 8 else 0
  match base? with
  | none => 0
  | some base =>
      let wvBits : UInt32 :=
        if wv.val >= 8 && wv.val < 12 then
          (wv.val - 8).toUInt32 <<< 13
        else 0
      let offBits : UInt32 :=
        if nreg == 1 then (offset / 2) &&& 7
        else (offset / 2) &&& 3
      let (znBits, zmBits) : UInt32 × UInt32 :=
        match form with
        | .zzv =>
            (UInt32.ofNat (zn.val % 32) <<< 5,
              UInt32.ofNat (zm.val % 16) <<< 16)
        | .zzw =>
            if nreg == 2 then
              (UInt32.ofNat ((zn.val / 2) % 16) <<< 6,
                UInt32.ofNat ((zm.val / 2) % 16) <<< 17)
            else
              (UInt32.ofNat ((zn.val / 4) % 8) <<< 7,
                UInt32.ofNat ((zm.val / 4) % 8) <<< 18)
      base ||| sBit ||| wvBits ||| offBits ||| znBits ||| zmBits

private def encodeZaBfmlalIdx (isSub : Bool) (nreg : UInt32) (wv : Reg)
    (offset : UInt32) (zn zm : Reg) (index : UInt32) : UInt32 :=
  let base? : Option UInt32 :=
    if nreg == 1 then some 0xC1801010
    else if nreg == 2 then some 0xC1901010
    else if nreg == 4 then some 0xC1909010
    else none
  let sBit : UInt32 := if isSub then 8 else 0
  match base? with
  | none => 0
  | some base =>
      if index > 7 then 0
      else
        let wvBits : UInt32 :=
          if wv.val >= 8 && wv.val < 12 then
            (wv.val - 8).toUInt32 <<< 13
          else 0
        let offBits : UInt32 :=
          if nreg == 1 then (offset / 2) &&& 7
          else (offset / 2) &&& 3
        let zmBits : UInt32 :=
          UInt32.ofNat (zm.val % 16) <<< 16
        let znBits : UInt32 :=
          if nreg == 1 then
            UInt32.ofNat (zn.val % 32) <<< 5
          else if nreg == 2 then
            UInt32.ofNat ((zn.val / 2) % 16) <<< 6
          else
            UInt32.ofNat ((zn.val / 4) % 8) <<< 7
        let idxBits : UInt32 :=
          if nreg == 1 then
            (((index >>> 2) &&& 1) <<< 15) |||
              ((index &&& 3) <<< 10)
          else
            (((index >>> 1) &&& 3) <<< 10) |||
              ((index &&& 1) <<< 2)
        base ||| sBit ||| wvBits ||| offBits ||| znBits |||
          zmBits ||| idxBits

private def encodeSveAddSubWide (unsigned subtract top : Bool)
    (bits : UInt32) (zd zn zm : Reg) : UInt32 :=
  let sz : UInt32 :=
    if bits == 16 then 1 else if bits == 32 then 2
    else if bits == 64 then 3 else 0
  if sz == 0 then 0
  else
    (0x45004000 : UInt32) ||| (sz <<< 22) |||
      (zm.val.toUInt32 <<< 16) |||
      (if subtract then (1 : UInt32) <<< 12 else 0) |||
      (if unsigned then (1 : UInt32) <<< 11 else 0) |||
      (if top then (1 : UInt32) <<< 10 else 0) |||
      (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32

private def sveBfOpc (kind : SveBfArithKind) : UInt32 :=
  match kind with
  | .add => 0 | .sub => 1 | .mul => 2
  | .maxnm => 4 | .minnm => 5 | .max => 6 | .min => 7

private def encodeSveBfUnpred (kind : SveBfArithKind)
    (zd zn zm : Reg) : UInt32 :=
  (0x65000000 : UInt32) ||| (sveBfOpc kind <<< 10) |||
    (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5) |||
    zd.val.toUInt32

private def encodeSveBfPred (kind : SveBfArithKind)
    (pg : UInt32) (zdn zm : Reg) : UInt32 :=
  (0x65008000 : UInt32) ||| (sveBfOpc kind <<< 16) |||
    ((pg &&& 7) <<< 10) ||| (zm.val.toUInt32 <<< 5) |||
    zdn.val.toUInt32

private def encodeSveBfFma (isSub : Bool) (pg : UInt32)
    (zda zn zm : Reg) : UInt32 :=
  (0x65200000 : UInt32) ||| ((if isSub then (1 : UInt32) else 0) <<< 13) |||
    ((pg &&& 7) <<< 10) ||| (zm.val.toUInt32 <<< 16) |||
    (zn.val.toUInt32 <<< 5) ||| zda.val.toUInt32

private def encodeSveBfFmaIdx (isSub : Bool) (index : UInt32)
    (zda zn zm : Reg) : UInt32 :=
  if index > 7 || zm.val >= 8 then 0
  else
    (0x64200800 : UInt32) |||
      (((index >>> 2) &&& 1) <<< 22) |||
      ((index &&& 3) <<< 19) |||
      (zm.val.toUInt32 <<< 16) |||
      ((if isSub then (1 : UInt32) else 0) <<< 10) |||
      (zn.val.toUInt32 <<< 5) ||| zda.val.toUInt32

private def encodeSveCountVec (isDec : Bool) (bits : UInt32) (zd : Reg)
    (pattern imm4 : UInt32) : UInt32 :=
  let sz : UInt32 :=
    if bits == 16 then 1 else if bits == 32 then 2
    else if bits == 64 then 3 else 0
  if sz == 0 then 0
  else
    (0x0430C000 : UInt32) ||| (sz <<< 22) |||
      ((imm4 &&& 15) <<< 16) |||
      ((if isDec then (1 : UInt32) else 0) <<< 10) |||
      ((pattern &&& 31) <<< 5) ||| zd.val.toUInt32

private def encodeVFp8CvtW (bf16 src2 upper : Bool)
    (vd vn : Reg) : UInt32 :=
  (0x2E217800 : UInt32) |||
    (if upper then (1 : UInt32) <<< 30 else 0) |||
    (if bf16 then (1 : UInt32) <<< 23 else 0) |||
    (if src2 then (1 : UInt32) <<< 22 else 0) |||
    (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32

private def encodeVFp8Narrow (is16 q : Bool)
    (vd vn vm : Reg) : UInt32 :=
  let base : UInt32 := if is16 then 0x0E40F400 else 0x0E00F400
  base ||| (if q then (1 : UInt32) <<< 30 else 0) |||
    (vm.val.toUInt32 <<< 16) ||| (vn.val.toUInt32 <<< 5) |||
    vd.val.toUInt32

private def encodeVFp8Fmmla (is16 : Bool)
    (vd vn vm : Reg) : UInt32 :=
  let base : UInt32 := if is16 then 0x6E00EC00 else 0x6E80EC00
  base ||| (vm.val.toUInt32 <<< 16) ||| (vn.val.toUInt32 <<< 5) |||
    vd.val.toUInt32

private def encodeVFp8Dot (is16 isElem q : Bool) (index : UInt32)
    (vd vn vm : Reg) : UInt32 :=
  if !isElem then
    let base : UInt32 := if is16 then 0x0E40FC00 else 0x0E00FC00
    base ||| (if q then (1 : UInt32) <<< 30 else 0) |||
      (vm.val.toUInt32 <<< 16) ||| (vn.val.toUInt32 <<< 5) |||
      vd.val.toUInt32
  else if is16 then
    if vm.val >= 16 || index > 7 then 0
    else
      (0x0F400000 : UInt32) |||
        (if q then (1 : UInt32) <<< 30 else 0) |||
        (((index >>> 1) &&& 1) <<< 21) ||| ((index &&& 1) <<< 20) |||
        (vm.val.toUInt32 <<< 16) |||
        (((index >>> 2) &&& 1) <<< 11) ||| (vn.val.toUInt32 <<< 5) |||
        vd.val.toUInt32
  else
    if index > 3 then 0
    else
      (0x0F000000 : UInt32) |||
        (if q then (1 : UInt32) <<< 30 else 0) |||
        ((index &&& 1) <<< 21) ||| (vm.val.toUInt32 <<< 16) |||
        (((index >>> 1) &&& 1) <<< 11) ||| (vn.val.toUInt32 <<< 5) |||
        vd.val.toUInt32

private def encodeSveExpand (bits : UInt32) (pg : UInt32)
    (zd zn : Reg) : UInt32 :=
  let sz : UInt32 :=
    if bits == 8 then 0 else if bits == 16 then 1
    else if bits == 32 then 2 else 3
  (0x05318000 : UInt32) ||| (sz <<< 22) |||
    ((pg &&& 7) <<< 10) ||| (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32

private def encodeSveFpWideningFmaIdx (bf16 sub top : Bool) (index : UInt32)
    (zda zn zm : Reg) : UInt32 :=
  if zm.val >= 8 || index > 7 then 0
  else
    (0x64A04000 : UInt32) ||| ((if bf16 then (1 : UInt32) else 0) <<< 22) |||
      ((if sub then (1 : UInt32) else 0) <<< 13) |||
      ((if top then (1 : UInt32) else 0) <<< 10) |||
      (((index >>> 1) &&& 3) <<< 19) ||| (zm.val.toUInt32 <<< 16) |||
      ((index &&& 1) <<< 11) ||| (zn.val.toUInt32 <<< 5) |||
      zda.val.toUInt32

private def encodeSveFp8Fmlal (top indexed : Bool) (index : UInt32)
    (zda zn zm : Reg) : UInt32 :=
  if !indexed then
    (0x64A08800 : UInt32) ||| ((if top then (1 : UInt32) else 0) <<< 12) |||
      (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5) |||
      zda.val.toUInt32
  else if zm.val >= 8 || index > 15 then 0
  else
    (0x64205000 : UInt32) ||| ((if top then (1 : UInt32) else 0) <<< 23) |||
      ((index >>> 2) <<< 19) ||| (zm.val.toUInt32 <<< 16) |||
      ((index &&& 3) <<< 10) ||| (zn.val.toUInt32 <<< 5) |||
      zda.val.toUInt32

private def encodeSveFdot (kind : SveFdotKind) (indexed : Bool)
    (index : UInt32) (zda zn zm : Reg) : UInt32 :=
  let isFp8 := kind != .f16
  let op4 := kind == .fp8ToFp32
  let commonTop : UInt32 :=
    (0x64000000 : UInt32) ||| ((if op4 then (1 : UInt32) else 0) <<< 22) |||
      ((1 : UInt32) <<< 21)
  if !indexed then
    commonTop ||| (zm.val.toUInt32 <<< 16) |||
      ((1 : UInt32) <<< 15) |||
      ((if isFp8 then (1 : UInt32) else 0) <<< 10) |||
      (zn.val.toUInt32 <<< 5) ||| zda.val.toUInt32
  else if zm.val >= 8 then 0
  else
    match kind with
    | .f16 =>
        if index > 3 then 0
        else
          commonTop ||| (index <<< 19) ||| (zm.val.toUInt32 <<< 16) |||
            ((1 : UInt32) <<< 14) ||| (zn.val.toUInt32 <<< 5) |||
            zda.val.toUInt32
    | .fp8ToFp16 =>
        if index > 7 then 0
        else
          commonTop ||| ((index >>> 1) <<< 19) |||
            (zm.val.toUInt32 <<< 16) ||| ((1 : UInt32) <<< 14) |||
            ((index &&& 1) <<< 11) ||| ((1 : UInt32) <<< 10) |||
            (zn.val.toUInt32 <<< 5) ||| zda.val.toUInt32
    | .fp8ToFp32 =>
        if index > 3 then 0
        else
          commonTop ||| (index <<< 19) ||| (zm.val.toUInt32 <<< 16) |||
            ((1 : UInt32) <<< 14) ||| ((1 : UInt32) <<< 10) |||
            (zn.val.toUInt32 <<< 5) ||| zda.val.toUInt32

private def encodeAtomicFp (isStore : Bool) (op : FpAtomicOp)
    (bits : UInt32) (acquire release : Bool)
    (rs rt rn : Reg) : UInt32 :=
  let isBf :=
    match op with
    | .bfadd | .bfmax | .bfmaxnm | .bfmin | .bfminnm => true
    | _ => false
  let opc : UInt32 :=
    match op with
    | .fadd | .bfadd => 0
    | .fmax | .bfmax => 4
    | .fmin | .bfmin => 5
    | .fmaxnm | .bfmaxnm => 6
    | .fminnm | .bfminnm => 7
  let sz? : Option UInt32 :=
    if isBf then
      if bits == 16 then some 0 else none
    else if bits == 16 then some 1
    else if bits == 32 then some 2
    else if bits == 64 then some 3
    else none
  match sz? with
  | none => 0
  | some sz =>
      if isStore && (acquire || rt.val != 31) then 0
      else
        let top : UInt32 := (((sz &&& 3) <<< 6) ||| 0x3C) <<< 24
        top ||| ((if acquire then (1 : UInt32) else 0) <<< 23) |||
          ((if release then (1 : UInt32) else 0) <<< 22) |||
          ((1 : UInt32) <<< 21) ||| (rs.val.toUInt32 <<< 16) |||
          ((if isStore then (1 : UInt32) else 0) <<< 15) |||
          (opc <<< 12) ||| (rn.val.toUInt32 <<< 5) |||
          (if isStore then (31 : UInt32) else rt.val.toUInt32)

private def encodeSveFp8Fmlall (sel : UInt32)
    (zda zn zm : Reg) : UInt32 :=
  if sel > 3 then 0
  else
    (0x64208800 : UInt32) ||| ((sel &&& 3) <<< 12) |||
      (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5) |||
      zda.val.toUInt32

private def encodeSveFp8FmlallIdx (sel : UInt32)
    (zda zn zm : Reg) (index : UInt32) : UInt32 :=
  if sel > 3 || zm.val >= 8 || index > 15 then 0
  else
    (0x6420C000 : UInt32) ||| ((sel &&& 3) <<< 22) |||
      (((index >>> 2) &&& 3) <<< 19) |||
      (zm.val.toUInt32 <<< 16) |||
      ((index &&& 3) <<< 10) ||| (zn.val.toUInt32 <<< 5) |||
      zda.val.toUInt32

/-- Encode the modelled A64 instruction subset to its 32-bit little-endian machine word. -/
def encode (i : Instr) : UInt32 :=
  match i with
  | .nop => (0xD503201F : UInt32)
  | .movz rd imm hw =>
      (0xD2800000 : UInt32) ||| ((hw &&& 3) <<< 21) ||| ((imm &&& 0xFFFF) <<< 5) ||| rd.val.toUInt32
  | .movk rd imm hw =>
      (0xF2800000 : UInt32) ||| ((hw &&& 3) <<< 21) ||| ((imm &&& 0xFFFF) <<< 5) ||| rd.val.toUInt32
  | .movn rd imm hw =>
      (0x92800000 : UInt32) ||| ((hw &&& 3) <<< 21) ||| ((imm &&& 0xFFFF) <<< 5) ||| rd.val.toUInt32
  | .movzW rd imm hw =>
      (0x52800000 : UInt32) ||| ((hw &&& 1) <<< 21) ||| ((imm &&& 0xFFFF) <<< 5) ||| rd.val.toUInt32
  | .movkW rd imm hw =>
      (0x72800000 : UInt32) ||| ((hw &&& 1) <<< 21) ||| ((imm &&& 0xFFFF) <<< 5) ||| rd.val.toUInt32
  | .movnW rd imm hw =>
      (0x12800000 : UInt32) ||| ((hw &&& 1) <<< 21) ||| ((imm &&& 0xFFFF) <<< 5) ||| rd.val.toUInt32
  | .adr rd imm21 =>
      let (lo, hi) := imm21Parts imm21
      (0x10000000 : UInt32) ||| lo ||| hi ||| rd.val.toUInt32
  | .adrp rd imm21 =>
      let (lo, hi) := imm21Parts imm21
      (0x90000000 : UInt32) ||| lo ||| hi ||| rd.val.toUInt32
  | .addWImm rd rn imm shift12 =>
      (0x11000000 : UInt32) ||| (if shift12 then (1 : UInt32) <<< 22 else (0 : UInt32))
        ||| ((imm &&& 0xFFF) <<< 10) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .addsWImm rd rn imm shift12 =>
      (0x31000000 : UInt32) ||| (if shift12 then (1 : UInt32) <<< 22 else (0 : UInt32))
        ||| ((imm &&& 0xFFF) <<< 10) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .subWImm rd rn imm shift12 =>
      (0x51000000 : UInt32) ||| (if shift12 then (1 : UInt32) <<< 22 else (0 : UInt32))
        ||| ((imm &&& 0xFFF) <<< 10) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .subsWImm rd rn imm shift12 =>
      (0x71000000 : UInt32) ||| (if shift12 then (1 : UInt32) <<< 22 else (0 : UInt32))
        ||| ((imm &&& 0xFFF) <<< 10) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .cmpWImm rn imm shift12 =>
      (0x71000000 : UInt32) ||| (if shift12 then (1 : UInt32) <<< 22 else (0 : UInt32))
        ||| ((imm &&& 0xFFF) <<< 10) ||| (rn.val.toUInt32 <<< 5) ||| (31 : UInt32)
  | .addImm rd rn imm shift12 =>
      (0x91000000 : UInt32) ||| (if shift12 then (1 : UInt32) <<< 22 else (0 : UInt32))
        ||| ((imm &&& 0xFFF) <<< 10) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .addsImm rd rn imm shift12 =>
      (0xB1000000 : UInt32) ||| (if shift12 then (1 : UInt32) <<< 22 else (0 : UInt32))
        ||| ((imm &&& 0xFFF) <<< 10) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .subImm rd rn imm shift12 =>
      (0xD1000000 : UInt32) ||| (if shift12 then (1 : UInt32) <<< 22 else (0 : UInt32))
        ||| ((imm &&& 0xFFF) <<< 10) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .subsImm rd rn imm shift12 =>
      (0xF1000000 : UInt32) ||| (if shift12 then (1 : UInt32) <<< 22 else (0 : UInt32))
        ||| ((imm &&& 0xFFF) <<< 10) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .cmpImm rn imm shift12 =>
      (0xF1000000 : UInt32) ||| (if shift12 then (1 : UInt32) <<< 22 else (0 : UInt32))
        ||| ((imm &&& 0xFFF) <<< 10) ||| (rn.val.toUInt32 <<< 5) ||| (31 : UInt32)
  | .addWReg rd rn rm shift =>
      (0x0B000000 : UInt32) ||| addShiftEncodeBits shift ||| (rm.val.toUInt32 <<< 16)
        ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .addsWReg rd rn rm shift =>
      (0x2B000000 : UInt32) ||| addShiftEncodeBits shift ||| (rm.val.toUInt32 <<< 16)
        ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .subWReg rd rn rm shift =>
      (0x4B000000 : UInt32) ||| addShiftEncodeBits shift ||| (rm.val.toUInt32 <<< 16)
        ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .subsWReg rd rn rm shift =>
      (0x6B000000 : UInt32) ||| addShiftEncodeBits shift ||| (rm.val.toUInt32 <<< 16)
        ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .cmpWReg rn rm shift =>
      (0x6B000000 : UInt32) ||| addShiftEncodeBits shift ||| (rm.val.toUInt32 <<< 16)
        ||| (rn.val.toUInt32 <<< 5) ||| (31 : UInt32)
  | .addReg rd rn rm shift =>
      (0x8B000000 : UInt32) ||| addShiftEncodeBits shift ||| (rm.val.toUInt32 <<< 16)
        ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .addsReg rd rn rm shift =>
      (0xAB000000 : UInt32) ||| addShiftEncodeBits shift ||| (rm.val.toUInt32 <<< 16)
        ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .subReg rd rn rm shift =>
      (0xCB000000 : UInt32) ||| addShiftEncodeBits shift ||| (rm.val.toUInt32 <<< 16)
        ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .subsReg rd rn rm shift =>
      (0xEB000000 : UInt32) ||| addShiftEncodeBits shift ||| (rm.val.toUInt32 <<< 16)
        ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .cmpReg rn rm shift =>
      (0xEB000000 : UInt32) ||| addShiftEncodeBits shift ||| (rm.val.toUInt32 <<< 16)
        ||| (rn.val.toUInt32 <<< 5) ||| (31 : UInt32)
  | .movReg rd rm =>
      (0xAA0003E0 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| rd.val.toUInt32
  | .movWReg rd rm =>
      (0x2A0003E0 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| rd.val.toUInt32
  | .andWReg rd rn rm kind amount => logicRegEncode (0x0A000000 : UInt32) 0 rd rn rm kind amount
  | .orrWReg rd rn rm kind amount => logicRegEncode (0x2A000000 : UInt32) 0 rd rn rm kind amount
  | .eorWReg rd rn rm kind amount => logicRegEncode (0x4A000000 : UInt32) 0 rd rn rm kind amount
  | .andsWReg rd rn rm kind amount => logicRegEncode (0x6A000000 : UInt32) 0 rd rn rm kind amount
  | .andReg rd rn rm kind amount => logicRegEncode (0x8A000000 : UInt32) 0 rd rn rm kind amount
  | .bicReg rd rn rm kind amount => logicRegEncode (0x8A000000 : UInt32) 1 rd rn rm kind amount
  | .bicWReg rd rn rm kind amount => logicRegEncode (0x0A000000 : UInt32) 1 rd rn rm kind amount
  | .ornWReg rd rn rm kind amount => logicRegEncode (0x2A000000 : UInt32) 1 rd rn rm kind amount
  | .eonWReg rd rn rm kind amount => logicRegEncode (0x4A000000 : UInt32) 1 rd rn rm kind amount
  | .bicsWReg rd rn rm kind amount => logicRegEncode (0x6A000000 : UInt32) 1 rd rn rm kind amount
  | .orrReg rd rn rm kind amount => logicRegEncode (0xAA000000 : UInt32) 0 rd rn rm kind amount
  | .ornReg rd rn rm kind amount => logicRegEncode (0xAA000000 : UInt32) 1 rd rn rm kind amount
  | .eorReg rd rn rm kind amount => logicRegEncode (0xCA000000 : UInt32) 0 rd rn rm kind amount
  | .eonReg rd rn rm kind amount => logicRegEncode (0xCA000000 : UInt32) 1 rd rn rm kind amount
  | .andsReg rd rn rm kind amount => logicRegEncode (0xEA000000 : UInt32) 0 rd rn rm kind amount
  | .bicsReg rd rn rm kind amount => logicRegEncode (0xEA000000 : UInt32) 1 rd rn rm kind amount
  | .madd rd rn rm ra =>
      (0x9B000000 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (ra.val.toUInt32 <<< 10)
        ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .msub rd rn rm ra =>
      (0x9B008000 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (ra.val.toUInt32 <<< 10)
        ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .madd32 rd rn rm ra =>
      (0x1B000000 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (ra.val.toUInt32 <<< 10)
        ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .msub32 rd rn rm ra =>
      (0x1B008000 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (ra.val.toUInt32 <<< 10)
        ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .umulh rd rn rm =>
      (0x9BC07C00 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .smulh rd rn rm =>
      (0x9B407C00 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .extr rd rn rm lsb =>
      (0x93C00000 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| ((lsb &&& 0x3F) <<< 10)
        ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .extrW rd rn rm lsb =>
      (0x13800000 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| ((lsb &&& 0x3F) <<< 10)
        ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .csel rd rn rm cond => selectEncode (0 : UInt32) 0 rd rn rm cond
  | .csinc rd rn rm cond => selectEncode 0 1 rd rn rm cond
  | .csinv rd rn rm cond => selectEncode 1 0 rd rn rm cond
  | .csneg rd rn rm cond => selectEncode 1 1 rd rn rm cond
  | .faddS rd rn rm =>
      (0x1E202800 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fsubS rd rn rm =>
      (0x1E203800 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fmulS rd rn rm =>
      (0x1E200800 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fdivS rd rn rm =>
      (0x1E201800 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fminmaxS op rd rn rm =>
      (match op with
       | .fmax => (0x1E204800 : UInt32)
       | .fmin => (0x1E205800 : UInt32)
       | .fmaxnm => (0x1E206800 : UInt32)
       | .fminnm => (0x1E207800 : UInt32))
        ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fmovGprToS rd rn =>
      (0x1E270000 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fmovSToGpr rd rn =>
      (0x1E260000 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .frintS mode rd rn =>
      (match mode with
       | .n => (0x1E244000 : UInt32)
       | .p => (0x1E24C000 : UInt32)
       | .m => (0x1E254000 : UInt32)
       | .z => (0x1E25C000 : UInt32)
       | .a => (0x1E264000 : UInt32)
       | .x => (0x1E274000 : UInt32)
       | .i => (0x1E27C000 : UInt32))
        ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fcvtIntS mode rd rn =>
      (match mode with
       | .ns => (0x9E200000 : UInt32)
       | .nu => (0x9E210000 : UInt32)
       | .ps => (0x9E280000 : UInt32)
       | .pu => (0x9E290000 : UInt32)
       | .ms => (0x9E300000 : UInt32)
       | .mu => (0x9E310000 : UInt32)
       | .as => (0x9E240000 : UInt32)
       | .au => (0x9E250000 : UInt32))
        ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fabsS rd rn => (0x1E20C000 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fnegS rd rn => (0x1E214000 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fsqrtS rd rn => (0x1E21C000 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fcmpS rn rm =>
      (0x1E202000 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5)
  | .fcmpZeroS rn =>
      (0x1E202008 : UInt32) ||| (rn.val.toUInt32 <<< 5)
  | .scvtfS rd rn =>
      (0x9E220000 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fcvtzsS rd rn =>
      (0x9E380000 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fcvtzuS rd rn =>
      (0x9E390000 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fcvtsd rd rn =>
      (0x1E22C000 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fcvtds rd rn =>
      (0x1E624000 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .frintN rd rn => (0x1E644000 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .frintP rd rn => (0x1E64C000 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .frintM rd rn => (0x1E654000 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .frintZ rd rn => (0x1E65C000 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .frintA rd rn => (0x1E664000 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .frintX rd rn => (0x1E674000 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .frintI rd rn => (0x1E67C000 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fcvtns rd rn => (0x9E600000 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fcvtnu rd rn => (0x9E610000 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fcvtps rd rn => (0x9E680000 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fcvtpu rd rn => (0x9E690000 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fcvtms rd rn => (0x9E700000 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fcvtmu rd rn => (0x9E710000 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fcvtas rd rn => (0x9E640000 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fcvtau rd rn => (0x9E650000 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fadd rd rn rm =>
      (0x1E602800 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fsub rd rn rm =>
      (0x1E603800 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fmul rd rn rm =>
      (0x1E600800 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fdiv rd rn rm =>
      (0x1E601800 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fabs rd rn => (0x1E60C000 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fneg rd rn => (0x1E614000 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fsqrt rd rn => (0x1E61C000 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fmax rd rn rm =>
      (0x1E604800 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fmin rd rn rm =>
      (0x1E605800 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fmaxnm rd rn rm =>
      (0x1E606800 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fminnm rd rn rm =>
      (0x1E607800 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fmadd rd rn rm ra =>
      (0x1F400000 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (ra.val.toUInt32 <<< 10)
        ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fmsub rd rn rm ra =>
      (0x1F408000 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (ra.val.toUInt32 <<< 10)
        ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fnmadd rd rn rm ra =>
      (0x1F600000 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (ra.val.toUInt32 <<< 10)
        ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fnmsub rd rn rm ra =>
      (0x1F608000 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (ra.val.toUInt32 <<< 10)
        ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fmaddS rd rn rm ra =>
      (0x1F000000 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (ra.val.toUInt32 <<< 10)
        ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fmsubS rd rn rm ra =>
      (0x1F008000 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (ra.val.toUInt32 <<< 10)
        ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fnmaddS rd rn rm ra =>
      (0x1F200000 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (ra.val.toUInt32 <<< 10)
        ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fnmsubS rd rn rm ra =>
      (0x1F208000 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (ra.val.toUInt32 <<< 10)
        ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fcmp rn rm =>
      (0x1E602000 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5)
  | .fcmpZero rn =>
      (0x1E602008 : UInt32) ||| (rn.val.toUInt32 <<< 5)
  | .fmovReg rd rn =>
      (0x1E604000 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fmovGprToFp rd rn =>
      (0x9E670000 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fmovFpToGpr rd rn =>
      (0x9E660000 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .scvtf rd rn =>
      (0x9E620000 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fcvtzs rd rn =>
      (0x9E780000 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .fcvtzu rd rn =>
      (0x9E790000 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .vadd16b rd rn rm =>
      (0x4E208400 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .vsub16b rd rn rm =>
      (0x6E208400 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .vadd8b rd rn rm =>
      (0x0E208400 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .vsub8b rd rn rm =>
      (0x2E208400 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .vadd4s rd rn rm =>
      (0x4EA08400 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .vsub4s rd rn rm =>
      (0x6EA08400 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .vmul4s rd rn rm =>
      (0x4EA09C00 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .vadd2d rd rn rm =>
      (0x4EE08400 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .vsub2d rd rn rm =>
      (0x6EE08400 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .addpD rd rn =>
      (0x5EF1B800 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .saddw2d rd rn rm =>
      (0x0EA01000 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .saddw2dHigh rd rn rm =>
      (0x4EA01000 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .vdup16b rd rn =>
      (0x4E010C00 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .vdup4s rd rn =>
      (0x4E040C00 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .vzero16b rd =>
      (0x4F00E400 : UInt32) ||| rd.val.toUInt32
  | .vzero2d rd =>
      (0x6F00E400 : UInt32) ||| rd.val.toUInt32
  | .vand16b rd rn rm =>
      (0x4E201C00 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .vbic16b rd rn rm =>
      (0x4E601C00 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .veor rd rn rm =>
      (0x6E201C00 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .vorr rd rn rm =>
      (0x4EA01C00 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .vAddSize size rd rn rm =>
      vec3SameEncode (0x0E208400 : UInt32) size rd rn rm
  | .vSubSize size rd rn rm =>
      vec3SameEncode (0x2E208400 : UInt32) size rd rn rm
  | .vMulSize size rd rn rm =>
      vec3SameEncode (0x0E209C00 : UInt32) size rd rn rm
  | .vMinMax size op rd rn rm =>
      let base : UInt32 :=
        match op with
        | .smax => 0x0E206400
        | .smin => 0x0E206C00
        | .umax => 0x2E206400
        | .umin => 0x2E206C00
      vec3SameEncode base size rd rn rm
  | .vCmp size op rd rn rm =>
      let base : UInt32 :=
        match op with
        | .cmeq => 0x2E208C00
        | .cmtst => 0x0E208C00
        | .cmgt => 0x0E203400
        | .cmge => 0x0E203C00
        | .cmhi => 0x2E203400
        | .cmhs => 0x2E203C00
      vec3SameEncode base size rd rn rm
  | .vMla size sub rd rn rm =>
      vec3SameEncode (if sub then (0x2E209400 : UInt32) else (0x0E209400 : UInt32)) size rd rn rm
  | .vUnary size op rd rn =>
      let base : UInt32 :=
        match op with
        | .abs => 0x0E20B800
        | .neg => 0x2E20B800
        | .not => 0x2E205800
        | .rbit => 0x2E605800
      base ||| vecSizeQBit size ||| (vecSizeField size <<< 22)
        ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .vMovi size imm8 shift rd =>
      let imm := imm8 &&& 0xFF
      let base : UInt32 := if size = .d2 then 0x2F000400 else 0x0F000400
      let cmode : UInt32 :=
        match size with
        | .b16 | .b8 | .d2 => 0xE
        | .h8 | .h4 => if shift == 8 then 0xA else 0x8
        | .s4 | .s2 => (shift / 4) &&& 0xF
      base ||| vecSizeQBit size ||| ((imm &&& 0xE0) <<< 11) ||| ((imm &&& 0x1F) <<< 5)
        ||| (cmode <<< 12) ||| rd.val.toUInt32
  | .vFp op =>
      match op with
      | .bin size kind rd rn rm =>
          match size with
          | .h4 | .h8 =>
              let base : UInt32 :=
                match kind with
                | .fadd => 0x0E401400
                | .fsub => 0x0EC01400
                | .fmul => 0x2E401C00
                | .fdiv => 0x2E403C00
                | .fmax => 0x0E403400
                | .fmin => 0x0EC03400
                | .fmaxnm => 0x0E400400
                | .fminnm => 0x0EC00400
              base ||| vecSizeQBit size ||| (rm.val.toUInt32 <<< 16)
                ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
          | _ =>
              let base : UInt32 :=
                match kind with
                | .fadd => 0x0E20D400
                | .fsub => 0x0EA0D400
                | .fmul => 0x2E20DC00
                | .fdiv => 0x2E20FC00
                | .fmax => 0x0E20F400
                | .fmin => 0x0EA0F400
                | .fmaxnm => 0x0E20C400
                | .fminnm => 0x0EA0C400
              vecFp3SameEncode base size rd rn rm
      | .famaxMin isMax size rd rn rm =>
          match size with
          | .h4 | .h8 =>
              let base : UInt32 :=
                if isMax then 0x0EC01C00 else 0x2EC01C00
              base ||| vecSizeQBit size ||| (rm.val.toUInt32 <<< 16)
                ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
          | _ =>
              let base : UInt32 :=
                if isMax then 0x0EA0DC00 else 0x2EA0DC00
              vecFp3SameEncode base size rd rn rm
      | .unary size kind rd rn =>
          match size with
          | .h4 | .h8 =>
              let base : UInt32 :=
                match kind with
                | .fabs => 0x0EF8F800
                | .fneg => 0x2EF8F800
                | .fsqrt => 0x2EF9F800
              base ||| vecSizeQBit size ||| (rn.val.toUInt32 <<< 5)
                ||| rd.val.toUInt32
          | _ =>
              let base : UInt32 :=
                match kind with
                | .fabs => 0x0EA0F800
                | .fneg => 0x2EA0F800
                | .fsqrt => 0x2EA1F800
              vecFpUnaryEncode base size rd rn
      | .mla size sub rd rn rm =>
          match size with
          | .h4 | .h8 =>
              let base : UInt32 :=
                if sub then 0x0EC00C00 else 0x0E400C00
              base ||| vecSizeQBit size ||| (rm.val.toUInt32 <<< 16)
                ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
          | _ =>
              vecFp3SameEncode (if sub then (0x0EA0CC00 : UInt32) else (0x0E20CC00 : UInt32)) size rd rn rm
      | .cvt size kind rd rn =>
          match size with
          | .h4 | .h8 =>
              let base : UInt32 :=
                match kind with
                | .scvtf => 0x0E79D800
                | .ucvtf => 0x2E79D800
                | .fcvtzs => 0x0EF9B800
                | .fcvtzu => 0x2EF9B800
              base ||| vecSizeQBit size ||| (rn.val.toUInt32 <<< 5)
                ||| rd.val.toUInt32
          | _ =>
              let base : UInt32 :=
                match kind with
                | .scvtf => 0x0E21D800
                | .ucvtf => 0x2E21D800
                | .fcvtzs => 0x0EA1B800
                | .fcvtzu => 0x2EA1B800
              vecFpUnaryEncode base size rd rn
      | .rint size mode rd rn =>
          match size with
          | .h4 | .h8 =>
              let base : UInt32 :=
                match mode with
                | .n => 0x0E798800
                | .p => 0x0EF98800
                | .m => 0x0E799800
                | .z => 0x0EF99800
                | .a => 0x2E798800
                | .x => 0x2E799800
                | .i => 0x2EF99800
              base ||| vecSizeQBit size ||| (rn.val.toUInt32 <<< 5)
                ||| rd.val.toUInt32
          | _ =>
              let base : UInt32 :=
                match mode with
                | .n => 0x0E218800
                | .p => 0x0EA18800
                | .m => 0x0E219800
                | .z => 0x0EA19800
                | .a => 0x2E218800
                | .x => 0x2E219800
                | .i => 0x2EA19800
              vecFpUnaryEncode base size rd rn
      | .cvtInt size mode rd rn =>
          match size with
          | .h4 | .h8 =>
              let base : UInt32 :=
                match mode with
                | .ns => 0x0E79A800
                | .nu => 0x2E79A800
                | .ps => 0x0EF9A800
                | .pu => 0x2EF9A800
                | .ms => 0x0E79B800
                | .mu => 0x2E79B800
                | .as => 0x0E79C800
                | .au => 0x2E79C800
              base ||| vecSizeQBit size ||| (rn.val.toUInt32 <<< 5)
                ||| rd.val.toUInt32
          | _ =>
              let base : UInt32 :=
                match mode with
                | .ns => 0x0E21A800
                | .nu => 0x2E21A800
                | .ps => 0x0EA1A800
                | .pu => 0x2EA1A800
                | .ms => 0x0E21B800
                | .mu => 0x2E21B800
                | .as => 0x0E21C800
                | .au => 0x2E21C800
              vecFpUnaryEncode base size rd rn
      | .cmp size kind rd rn rm =>
          let (kind', rn', rm') : VecFpCmpKind × Reg × Reg :=
            match kind with
            | .fcmle => (.fcmge, rm, rn)
            | .fcmlt => (.fcmgt, rm, rn)
            | _ => (kind, rn, rm)
          match size with
          | .h4 | .h8 =>
              let base : UInt32 :=
                match kind' with
                | .fcmeq => 0x0E402400
                | .fcmgt => 0x2EC02400
                | .fcmge => 0x2E402400
                | .facge => 0x2E402C00
                | .facgt => 0x2EC02C00
                | _ => 0
              if base == 0 then 0
              else base ||| vecSizeQBit size |||
                (rm'.val.toUInt32 <<< 16) ||| (rn'.val.toUInt32 <<< 5) |||
                rd.val.toUInt32
          | _ =>
              let base : UInt32 :=
                match kind' with
                | .fcmeq => 0x0E20E400
                | .fcmgt => 0x2EA0E400
                | .fcmge => 0x2E20E400
                | .facge => 0x2E20EC00
                | .facgt => 0x2EA0EC00
                | _ => 0
              if base == 0 then 0
              else vecFp3SameEncode base size rd rn' rm'
      | .cmpZero size kind rd rn =>
          let base : UInt32 :=
            match kind, size with
            | .fcmeq, .h4 | .fcmeq, .h8 => 0x0EF8D800
            | .fcmgt, .h4 | .fcmgt, .h8 => 0x0EF8C800
            | .fcmge, .h4 | .fcmge, .h8 => 0x2EF8C800
            | .fcmle, .h4 | .fcmle, .h8 => 0x2EF8D800
            | .fcmlt, .h4 | .fcmlt, .h8 => 0x0EF8E800
            | .fcmeq, .s2 | .fcmeq, .s4 => 0x0EA0D800
            | .fcmgt, .s2 | .fcmgt, .s4 => 0x0EA0C800
            | .fcmge, .s2 | .fcmge, .s4 => 0x2EA0C800
            | .fcmle, .s2 | .fcmle, .s4 => 0x2EA0D800
            | .fcmlt, .s2 | .fcmlt, .s4 => 0x0EA0E800
            | .fcmeq, .d2 => 0x0EE0D800
            | .fcmgt, .d2 => 0x0EE0C800
            | .fcmge, .d2 => 0x2EE0C800
            | .fcmle, .d2 => 0x2EE0D800
            | .fcmlt, .d2 => 0x0EE0E800
            | _, _ => 0
          if base == 0 then 0
          else base ||| vecSizeQBit size ||| (rn.val.toUInt32 <<< 5)
            ||| rd.val.toUInt32
      | .vFrintWide wide roundingX scalar size rd rn =>
          if scalar then
            let isD := size == .d2
            (0x1E284000 : UInt32) |||
              (if isD then ((1 : UInt32) <<< 22) else 0) |||
              (if wide then ((1 : UInt32) <<< 16) else 0) |||
              (if roundingX then ((1 : UInt32) <<< 15) else 0) |||
              (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
          else
            let isD := size == .d2
            (0x0E21E800 : UInt32) |||
              (if vecSizeIsQ size then ((1 : UInt32) <<< 30) else 0) |||
              (if roundingX then ((1 : UInt32) <<< 29) else 0) |||
              (if isD then ((1 : UInt32) <<< 22) else 0) |||
              (if wide then ((1 : UInt32) <<< 12) else 0) |||
              (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
      | .vFcvtXN high scalar rd rn =>
          let base : UInt32 :=
            if scalar then 0x7E616800
            else if high then 0x6E616800 else 0x2E616800
          base ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
      | .vModImm kind size imm8 shift rd =>
          let imm := imm8 &&& 0xFF
          let base : UInt32 :=
            match kind with
            | .mvni | .mvniMsl | .bic => 0x2F000400
            | .orr => 0x0F000400
          let cmode : UInt32 :=
            match kind, size with
            | .mvni, .s4 | .mvni, .s2 => (shift / 4) &&& 0xF
            | .mvni, .h8 | .mvni, .h4 => 8 + (((shift / 4) &&& 0x2))
            | .mvniMsl, _ => if shift == 8 then 0xC else 0xD
            | .orr, .s4 | .orr, .s2 | .bic, .s4 | .bic, .s2 =>
                1 + ((shift / 4) &&& 0xF)
            | .orr, .h8 | .orr, .h4 | .bic, .h8 | .bic, .h4 =>
                9 + (((shift / 4) &&& 0x2))
            | _, _ => 0
          base ||| vecSizeQBit size ||| ((imm &&& 0xE0) <<< 11)
            ||| ((imm &&& 0x1F) <<< 5) ||| (cmode <<< 12)
            ||| rd.val.toUInt32
      | .vAddLongReduce unsigned size rd rn =>
          let base : UInt32 :=
            if unsigned then 0x2E303800 else 0x0E303800
          let sizeCode : UInt32 :=
            match size with
            | .b16 | .b8 => 0
            | .h8 | .h4 => 1
            | .s4 => 2
            | _ => 3
          base ||| vecSizeQBit size ||| (sizeCode <<< 22)
            ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
      | .vMinMaxP size op rd rn rm =>
          let base : UInt32 :=
            match op with
            | .smax => 0x0E20A400
            | .smin => 0x0E20AC00
            | .umax => 0x2E20A400
            | .umin => 0x2E20AC00
          vec3SameEncode base size rd rn rm
      | .vHAddSub kind size rd rn rm =>
          let base : UInt32 :=
            match kind with
            | .shadd => 0x0E200400
            | .uhadd => 0x2E200400
            | .srhadd => 0x0E201400
            | .urhadd => 0x2E201400
            | .shsub => 0x0E202400
            | .uhsub => 0x2E202400
          vec3SameEncode base size rd rn rm
      | .dp2W kind rd rn rm =>
          let opcode : UInt32 :=
            match kind with
            | .udiv => 2
            | .sdiv => 3
            | .lslv => 8
            | .lsrv => 9
            | .asrv => 10
            | .rorv => 11
          dp2EncodeW opcode rd rn rm
      | .scalarMinMaxReg is64 op rd rn rm =>
          let opc : UInt32 :=
            match op with
            | .smax => 24
            | .umax => 25
            | .smin => 26
            | .umin => 27
          let sf : UInt32 := if is64 then (0x80000000 : UInt32) else 0
          sf ||| (0x1AC00000 : UInt32) ||| (rm.val.toUInt32 <<< 16) |||
            (opc <<< 10) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
      | .scalarMinMaxImm is64 op rd rn imm8 =>
          let opc : UInt32 :=
            match op with
            | .smax => 0
            | .umax => 1
            | .smin => 2
            | .umin => 3
          let base : UInt32 := if is64 then 0x91C00000 else 0x11C00000
          base ||| (opc <<< 18) ||| ((imm8 &&& 0xFF) <<< 10) |||
            (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
      | .fcmpE isDouble isZero rn rm =>
          let base : UInt32 :=
            (if isDouble then (0x1E602000 : UInt32) else 0x1E202000) |||
              (0x10 : UInt32)
          if isZero then base ||| (8 : UInt32) ||| (rn.val.toUInt32 <<< 5)
          else base ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5)
      | .fccmp isDouble signaling rn rm nzcv cond =>
          let base : UInt32 :=
            (if isDouble then (0x1E600400 : UInt32) else 0x1E200400) |||
              (if signaling then (0x10 : UInt32) else 0)
          base ||| (rm.val.toUInt32 <<< 16) ||| (condBits cond <<< 12) |||
            (rn.val.toUInt32 <<< 5) ||| (nzcv &&& 0xF)
      | .crc32 kind rd rn rm =>
          let opcode : UInt32 :=
            match kind with
            | .crc32b => 16
            | .crc32h => 17
            | .crc32w => 18
            | .crc32x => 19
            | .crc32cb => 20
            | .crc32ch => 21
            | .crc32cw => 22
            | .crc32cx => 23
          let base : UInt32 :=
            if kind == .crc32x || kind == .crc32cx then 0x9AC00000 else 0x1AC00000
          base ||| (opcode <<< 10) ||| (rm.val.toUInt32 <<< 16)
            ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
      | .misc mop =>
          match mop with
          | .bitSelect kind rd rn rm =>
              let base : UInt32 :=
                match kind with
                | .bsl => 0x6E601C00
                | .bit => 0x6EA01C00
                | .bif => 0x6EE01C00
              base ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
          | .dupLane size index rd rn =>
              let tz : Nat :=
                match size with
                | .b16 | .b8 => 0
                | .h8 | .h4 => 1
                | .s4 | .s2 => 2
                | .d2 => 3
              let imm5 := (index.toNat <<< (tz + 1)) ||| (1 <<< tz)
              let base : UInt32 := 0x0E000400
              base ||| vecSizeQBit size ||| (UInt32.ofNat (imm5 &&& 0x1F) <<< 16)
                ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
          | .fmovVecImm size imm8 rd =>
              let imm := imm8 &&& 0xFF
              let base : UInt32 := if size = .d2 then 0x2F00F400 else 0x0F00F400
              base ||| (if size = .s4 || size = .d2 then (0x40000000 : UInt32) else 0)
                ||| ((imm &&& 0xE0) <<< 11) ||| ((imm &&& 0x1F) <<< 5) ||| rd.val.toUInt32
          | .fmovScalarImm isDouble imm8 rd =>
              let base : UInt32 := if isDouble then 0x1E601000 else 0x1E201000
              base ||| ((imm8 &&& 0xFF) <<< 13) ||| rd.val.toUInt32
          | .fcsel isDouble rd rn rm cond =>
              let base : UInt32 := if isDouble then 0x1E600C00 else 0x1E200C00
              base ||| (rm.val.toUInt32 <<< 16) ||| (condBits cond <<< 12)
                ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
          | .fcvtIntW mode srcDouble rd rn =>
              let base : UInt32 :=
                match mode with
                | .ns => 0x1E200000
                | .nu => 0x1E210000
                | .as => 0x1E240000
                | .au => 0x1E250000
                | .ps => 0x1E280000
                | .pu => 0x1E290000
                | .ms => 0x1E300000
                | .mu => 0x1E310000
                | .zs => 0x1E380000
                | .zu => 0x1E390000
              let base := if srcDouble then base ||| 0x00400000 else base
              base ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
          | .condSelW kind rd rn rm cond =>
              let op : UInt32 :=
                match kind with
                | .csel => 0 | .csinc => 0 | .csinv => 1 | .csneg => 1
              let op2 : UInt32 :=
                match kind with
                | .csel => 0 | .csinc => 1 | .csinv => 0 | .csneg => 1
              (0x1A800000 : UInt32) ||| (op <<< 30) ||| (rm.val.toUInt32 <<< 16)
                ||| (condBits cond <<< 12) ||| (op2 <<< 10)
                ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
          | .moviScalarD imm8 rd =>
              let imm := imm8 &&& 0xFF
              (0x2F00E400 : UInt32) ||| ((imm &&& 0xE0) <<< 11)
                ||| ((imm &&& 0x1F) <<< 5) ||| rd.val.toUInt32
          | .readLane signed size index dest64 rd rn =>
              let tz : Nat :=
                match size with
                | .b16 | .b8 => 0
                | .h8 | .h4 => 1
                | .s4 | .s2 => 2
                | .d2 => 3
              let imm5 := (index.toNat <<< (tz + 1)) ||| (1 <<< tz)
              let base : UInt32 := if signed then 0x0E002C00 else 0x0E003C00
              let base := if dest64 then base ||| 0x40000000 else base
              base ||| (UInt32.ofNat (imm5 &&& 0x1F) <<< 16)
                ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
          | .insLaneGpr size index rd rn =>
              let tz : Nat :=
                match size with
                | .b16 | .b8 => 0
                | .h8 | .h4 => 1
                | .s4 | .s2 => 2
                | .d2 => 3
              let imm5 := (index.toNat <<< (tz + 1)) ||| (1 <<< tz)
              (0x4E001C00 : UInt32) ||| (UInt32.ofNat (imm5 &&& 0x1F) <<< 16)
                ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
          | .insLaneVec size dstIndex srcIndex rd rn =>
              let tz : Nat :=
                match size with
                | .b16 | .b8 => 0
                | .h8 | .h4 => 1
                | .s4 | .s2 => 2
                | .d2 => 3
              let imm5 := (dstIndex.toNat <<< (tz + 1)) ||| (1 <<< tz)
              let bytesPer := vecSizeBits size / 8
              let srcByte := srcIndex.toNat * bytesPer
              (0x6E000400 : UInt32) ||| (UInt32.ofNat (imm5 &&& 0x1F) <<< 16)
                ||| (UInt32.ofNat (srcByte &&& 0xF) <<< 11)
                ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
          | .perm kind size rd rn rm =>
              let base : UInt32 :=
                match kind with
                | .uzp1 => 0x0E001800
                | .uzp2 => 0x0E005800
                | .zip1 => 0x0E003800
                | .zip2 => 0x0E007800
                | .trn1 => 0x0E002800
                | .trn2 => 0x0E006800
              vec3SameEncode base size rd rn rm
          | .fcvtl high rd rn =>
              let base : UInt32 := if high then 0x4E617800 else 0x0E617800
              base ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
          | .fcvtn high rd rn =>
              let base : UInt32 := if high then 0x4E616800 else 0x0E616800
              base ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
          | .widenShift unsigned high srcBits shift rd rn =>
              let imm7 := (srcBits + shift) &&& 0x7F
              (0x0F00A400 : UInt32)
                ||| (if unsigned then (0x20000000 : UInt32) else 0)
                ||| (if high then (0x40000000 : UInt32) else 0)
                ||| ((imm7 &&& 0x7F) <<< 16)
                ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
          | .simdScalarCvt op isDouble rd rn =>
              let base : UInt32 :=
                match op, isDouble with
                | .scvtf, false => 0x5E21D800
                | .ucvtf, false => 0x7E21D800
                | .fcvtzs, false => 0x5EA1B800
                | .fcvtzu, false => 0x7EA1B800
                | .scvtf, true => 0x5E61D800
                | .ucvtf, true => 0x7E61D800
                | .fcvtzs, true => 0x5EE1B800
                | .fcvtzu, true => 0x7EE1B800
              base ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
          | .tbz isNz rt bit imm14 =>
              let base : UInt32 := if isNz then 0x37000000 else 0x36000000
              let hi : UInt32 := if bit >= 32 then (0x80000000 : UInt32) else 0
              base ||| hi ||| ((bit &&& 0x1F) <<< 19) ||| ((imm14 &&& 0x3FFF) <<< 5)
                ||| rt.val.toUInt32
          | .addCarry isSub setFlags is64 rd rn rm =>
              let base : UInt32 := 0x1A000000
              let sf : UInt32 := if is64 then 0x80000000 else 0
              let op : UInt32 := if isSub then 0x40000000 else 0
              let sbit : UInt32 := if setFlags then 0x20000000 else 0
              base ||| sf ||| op ||| sbit ||| (rm.val.toUInt32 <<< 16)
                ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
          | .bitsOp is64 op rd rn =>
              let base : UInt32 :=
                match is64, op with
                | true, .clz => 0xDAC01000
                | true, .cls => 0xDAC01400
                | true, .rbit => 0xDAC00000
                | true, .rev16 => 0xDAC00400
                | true, .rev32 => 0xDAC00800
                | true, .rev => 0xDAC00C00
                | true, .cnt => 0xDAC01C00
                | true, .ctz => 0xDAC01800
                | true, .abs => 0xDAC02000
                | false, .clz => 0x5AC01000
                | false, .cls => 0x5AC01400
                | false, .rbit => 0x5AC00000
                | false, .rev16 => 0x5AC00400
                | false, .rev32 => 0x5AC00800
                | false, .rev => 0x5AC00800
                | false, .cnt => 0x5AC01C00
                | false, .ctz => 0x5AC01800
                | false, .abs => 0x5AC02000
              base ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
          | .ldp32 mode rt rt2 rn imm7 =>
              let base : UInt32 :=
                match mode with
                | .offset => 0x29400000
                | .pre => 0x29C00000
                | .post => 0x28C00000
                | .noAlloc => 0x28400000
              pairPrefix base rt rt2 rn imm7
          | .stp32 mode rt rt2 rn imm7 =>
              let base : UInt32 :=
                match mode with
                | .offset => 0x29000000
                | .pre => 0x29800000
                | .post => 0x28800000
                | .noAlloc => 0x28000000
              pairPrefix base rt rt2 rn imm7
          | .ldurSigned bits rt rn imm9 =>
              let base : UInt32 :=
                if bits == 8 then 0x38800000
                else if bits == 16 then 0x78800000
                else 0xB8800000
              base ||| ((imm9 &&& 0x1FF) <<< 12) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
          | .sturSized bits rt rn imm9 =>
              let base : UInt32 := if bits == 8 then 0x38000000 else 0x78000000
              base ||| ((imm9 &&& 0x1FF) <<< 12) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
          | .structSingle isLoad numRegs hasLane lane size isPost rm rt rn =>
              if hasLane then
                let qBit : UInt32 :=
                  match size with
                  | .b8 | .b16 => if (lane &&& 8) != 0 then 0x40000000 else 0
                  | .h4 | .h8 => if (lane &&& 4) != 0 then 0x40000000 else 0
                  | .s2 | .s4 => if (lane &&& 2) != 0 then 0x40000000 else 0
                  | .d2 => if (lane &&& 1) != 0 then 0x40000000 else 0
                let sizeIndex : UInt32 :=
                  match size with
                  | .b8 | .b16 => (lane &&& 7) <<< 10
                  | .h4 | .h8 => (0x4000 : UInt32) ||| ((lane &&& 3) <<< 11)
                  | .s2 | .s4 => (0x8000 : UInt32) ||| ((lane &&& 1) <<< 12)
                  | .d2 => (0x8400 : UInt32)
                let base : UInt32 := (0x0D000000 : UInt32) ||| qBit
                  ||| (if isLoad then (0x00400000 : UInt32) else 0)
                  ||| (if isPost then (0x00800000 : UInt32) else 0)
                base ||| (if isPost then (rm.val.toUInt32 <<< 16) else 0)
                  ||| sizeIndex ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
              else
                let opcode : UInt32 :=
                  if numRegs == 1 then 0x7000
                  else if numRegs == 2 then 0xA000
                  else if numRegs == 3 then 0x6000
                  else 0x2000
                let base : UInt32 := (0x0C000000 : UInt32) ||| vecSizeQBit size
                  ||| (if isLoad then (0x00400000 : UInt32) else 0)
                  ||| (if isPost then (0x00800000 : UInt32) else 0)
                base ||| (if isPost then (rm.val.toUInt32 <<< 16) else 0)
                  ||| opcode ||| (vecSizeField size <<< 10)
                  ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
          | .structPair isLoad size isPost rm rt rn =>
              let base : UInt32 := (0x0C000000 : UInt32) ||| vecSizeQBit size
                ||| (if isLoad then (0x00400000 : UInt32) else 0)
                ||| (if isPost then (0x00800000 : UInt32) else 0)
              base ||| (if isPost then (rm.val.toUInt32 <<< 16) else 0)
                ||| (0x8000 : UInt32) ||| (vecSizeField size <<< 10)
                ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
          | .memRegOffset bits isLoad signed dest64 rt rn rm option scaled =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let opc : UInt32 :=
                if !isLoad then 0
                else if !signed then 1
                else if dest64 then 2 else 3
              (0x38200800 : UInt32) ||| (sz <<< 30) ||| (opc <<< 22)
                ||| (rm.val.toUInt32 <<< 16) ||| ((option &&& 7) <<< 13)
                ||| (if scaled then (0x1000 : UInt32) else 0)
                ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
          | .svePtrue counter bits pattern pd =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              if counter then
                (0x25207810 : UInt32) ||| (sz <<< 22) |||
                  (((pd - 8) &&& 7))
              else
                (0x2518E000 : UInt32) ||| (sz <<< 22)
                  ||| ((pattern &&& 0x1F) <<< 5) ||| (pd &&& 0xF)
          | .svePfalse pd =>
              (0x2518E400 : UInt32) ||| (pd &&& 0xF)
          | .sveLoadReplicate bits zt rn pg imm6 =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x84408000 : UInt32) ||| (sz <<< 13) ||| (sz <<< 23)
                ||| (rn.val.toUInt32 <<< 5) ||| ((pg &&& 7) <<< 10)
                ||| ((imm6 &&& 0x3F) <<< 16) ||| zt.val.toUInt32
          | .sveLoadReplicateExt signed srcBits bits zt rn pg imm6 =>
              let idx : UInt32 :=
                if signed then
                  (if srcBits == 8 then
                     (if bits == 16 then 14 else if bits == 32 then 13 else 12)
                   else if srcBits == 16 then
                     (if bits == 32 then 9 else 8)
                   else 4)
                else
                  (if srcBits == 8 then
                     (if bits == 8 then 0 else if bits == 16 then 1
                      else if bits == 32 then 2 else 3)
                   else if srcBits == 16 then
                     (if bits == 16 then 5 else if bits == 32 then 6 else 7)
                   else if srcBits == 32 then
                     (if bits == 32 then 10 else 11)
                   else 15)
              let a := idx / 4
              let b := idx % 4
              (0x84408000 : UInt32) ||| (b <<< 13) ||| (a <<< 23)
                ||| (rn.val.toUInt32 <<< 5) ||| ((pg &&& 7) <<< 10)
                ||| ((imm6 &&& 0x3F) <<< 16) ||| zt.val.toUInt32
          | .sveLoadReplicateQuad bits zt rn pg isReg offset imm4 =>
              let sz23 : UInt32 := if bits == 16 || bits == 64 then 1 else 0
              let sz24 : UInt32 := if bits == 32 || bits == 64 then 1 else 0
              (0xA4000000 : UInt32) ||| (sz23 <<< 23) ||| (sz24 <<< 24) |||
                (rn.val.toUInt32 <<< 5) ||| ((pg &&& 7) <<< 10) |||
                (if isReg then (offset.val.toUInt32 <<< 16)
                 else ((1 : UInt32) <<< 13) ||| ((imm4 &&& 0xF) <<< 16)) |||
                zt.val.toUInt32
          | .sveLoadReplicateOcta bits zt rn pg isReg offset imm4 =>
              let sz23 : UInt32 := if bits == 16 || bits == 64 then 1 else 0
              let sz24 : UInt32 := if bits == 32 || bits == 64 then 1 else 0
              (0xA4200000 : UInt32) ||| (sz23 <<< 23) ||| (sz24 <<< 24) |||
                (rn.val.toUInt32 <<< 5) ||| ((pg &&& 7) <<< 10) |||
                (if isReg then (offset.val.toUInt32 <<< 16)
                 else ((1 : UInt32) <<< 13) ||| ((imm4 &&& 0xF) <<< 16)) |||
                zt.val.toUInt32
          | .sveMovGpr bits zd rs =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x05203800 : UInt32) ||| (sz <<< 22)
                ||| (rs.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .sveMovprfxUnpred zd zn =>
              (0x0420BC00 : UInt32) ||| (zn.val.toUInt32 <<< 5) |||
                zd.val.toUInt32
          | .svePerm kind bits zd zn zm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let base : UInt32 :=
                match kind with
                | .zip1 => 0x05206000
                | .zip2 => 0x05206400
                | .uzp1 => 0x05206800
                | .uzp2 => 0x05206C00
                | .trn1 => 0x05207000
                | .trn2 => 0x05207400
              base ||| (sz <<< 22) ||| (zm.val.toUInt32 <<< 16)
                ||| (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .sveRev bits zd zn =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x05383800 : UInt32) ||| (sz <<< 22)
                ||| (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .sveSel (.single bits pg zd zn zm) =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x0520C000 : UInt32) ||| (sz <<< 22) ||| (zm.val.toUInt32 <<< 16)
                ||| ((pg &&& 0xF) <<< 10) ||| (zn.val.toUInt32 <<< 5)
                ||| zd.val.toUInt32
          | .sveSel (.multi bits nreg pn zd zn zm) =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              if nreg == 2 then
                (0xC1208000 : UInt32) ||| (sz <<< 22)
                  ||| ((zm.val.toUInt32 / 2) <<< 17)
                  ||| (((pn - 8) &&& 7) <<< 10)
                  ||| ((zn.val.toUInt32 / 2) <<< 6)
                  ||| ((zd.val.toUInt32 / 2) <<< 1)
              else
                (0xC1218000 : UInt32) ||| (sz <<< 22)
                  ||| ((zm.val.toUInt32 / 4) <<< 18)
                  ||| (((pn - 8) &&& 7) <<< 10)
                  ||| ((zn.val.toUInt32 / 4) <<< 7)
                  ||| ((zd.val.toUInt32 / 4) <<< 2)
          | .svePredCount (.cntp bits xd pg pn) =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x25208000 : UInt32) ||| (sz <<< 22) ||| ((pg &&& 0xF) <<< 10)
                ||| ((pn &&& 0x1F) <<< 5) ||| xd.val.toUInt32
          | .svePredCount (.cntpCounter bits xd pn width) =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x25208200 : UInt32) ||| (sz <<< 22) |||
                (if width == 4 then (1 : UInt32) <<< 10 else 0) |||
                ((pn &&& 0xF) <<< 5) ||| xd.val.toUInt32
          | .svePredCount (.pext bits pd pn part pair) =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let base : UInt32 := if pair then 0x25207410 else 0x25207010
              let partMask : UInt32 := if pair then 1 else 3
              base ||| (sz <<< 22) ||| ((part &&& partMask) <<< 8) |||
                (((pn - 8) &&& 7) <<< 5) ||| (pd &&& 0xF)
          | .svePredCount (.whileCounter signed orEqual lowToHigh bits width pn rn rm) =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x25204010 : UInt32) ||| (sz <<< 22) |||
                (rm.val.toUInt32 <<< 16) |||
                (if width == 4 then (1 : UInt32) <<< 13 else 0) |||
                (if !signed then (1 : UInt32) <<< 11 else 0) |||
                (if lowToHigh then (1 : UInt32) <<< 10 else 0) |||
                (rn.val.toUInt32 <<< 5) |||
                (if orEqual then (1 : UInt32) <<< 3 else 0) |||
                ((pn - 8) &&& 7)
          | .sveRdvl xd imm6 =>
              (0x04BF5000 : UInt32) ||| ((imm6 &&& 0x3F) <<< 5)
                ||| xd.val.toUInt32
          | .sveAddvl xd xn imm6 =>
              (0x04205000 : UInt32) ||| (xn.val.toUInt32 <<< 16)
                ||| ((imm6 &&& 0x3F) <<< 5) ||| xd.val.toUInt32
          | .sveSatArith kind bits zd zn zm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let op : UInt32 :=
                match kind with
                | .sqadd => 0
                | .uqadd => 1
                | .sqsub => 2
                | .uqsub => 3
              (0x04201000 : UInt32) ||| (sz <<< 22) ||| (op <<< 10)
                ||| (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5)
                ||| zd.val.toUInt32
          | .sveUnpk signed high bits zd zn =>
              let sz : UInt32 :=
                if bits == 16 then 1 else if bits == 32 then 2 else 3
              let op5 : UInt32 :=
                (if signed then (16 : UInt32) else 18) + (if high then 1 else 0)
              (0x05203800 : UInt32) ||| ((op5 &&& 0x1F) <<< 16)
                ||| (sz <<< 22) ||| (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .sveCount isIncDec isDec bits rd pattern mulMinus1 =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x0420E000 : UInt32) ||| (sz <<< 22)
                ||| (if isIncDec then (1 : UInt32) <<< 20 else 0)
                ||| ((mulMinus1 &&& 0xF) <<< 16)
                ||| (if isDec then (1 : UInt32) <<< 10 else 0)
                ||| ((pattern &&& 0x1F) <<< 5) ||| rd.val.toUInt32
          | .sveContigScalar isStore bits zt rn rm pg =>
              let base : UInt32 :=
                if isStore then
                  (if bits == 8 then 0xE4004000
                   else if bits == 16 then 0xE4A04000
                   else if bits == 32 then 0xE5404000 else 0xE5E04000)
                else
                  (if bits == 8 then 0xA4004000
                   else if bits == 16 then 0xA4A04000
                   else if bits == 32 then 0xA5404000 else 0xA5E04000)
              base ||| (rm.val.toUInt32 <<< 16) ||| ((pg &&& 7) <<< 10)
                ||| (rn.val.toUInt32 <<< 5) ||| zt.val.toUInt32
          | .sveFpFma kind bits pg zd zn zm =>
              let op : UInt32 :=
                match kind with
                | .fmla => 0
                | .fmls => 1
                | .fnmla => 2
                | .fnmls => 3
                | .fmad => 4
                | .fmsb => 5
                | .fnmad => 6
                | .fnmsb => 7
              let base : UInt32 :=
                if bits == 16 then 0x65600000
                else if bits == 64 then 0x65E00000
                else 0x65A00000
              base ||| (op <<< 13) ||| (zm.val.toUInt32 <<< 16)
                ||| ((pg &&& 7) <<< 10) ||| (zn.val.toUInt32 <<< 5)
                ||| zd.val.toUInt32
          | .sveFpCmp kind bits pd pg zn zm =>
              let op : UInt32 :=
                match kind with
                | .ge | .le => 0
                | .gt | .lt => 1
                | .eq => 2
                | .ne => 3
                | .uo => 4
                | .acge => 5
                | .acgt => 7
              let swap := kind == .lt || kind == .le
              let n := if swap then zm else zn
              let m := if swap then zn else zm
              (0x65804000 : UInt32) ||| (if bits == 64 then (1 : UInt32) <<< 22 else 0)
                ||| (if (op &&& 1) != 0 then (1 : UInt32) <<< 4 else 0)
                ||| (if (op &&& 2) != 0 then (1 : UInt32) <<< 13 else 0)
                ||| (if (op &&& 4) != 0 then (1 : UInt32) <<< 15 else 0)
                ||| (m.val.toUInt32 <<< 16) ||| ((pg &&& 7) <<< 10)
                ||| (n.val.toUInt32 <<< 5) ||| (pd &&& 0xF)
          | .sveFpCmpZero kind bits pd pg zn =>
              let sz : UInt32 := if bits == 16 then 1 else if bits == 32 then 2 else 3
              let op : UInt32 :=
                match kind with
                | .ge | .gt => 0
                | .lt | .le => 1
                | .eq => 2
                | .ne => 3
                | _ => 0
              let strict := kind == .gt || kind == .le
              (0x65102000 : UInt32) ||| (sz <<< 22) ||| (op <<< 16) |||
                (if strict then (1 : UInt32) <<< 4 else 0) |||
                ((pg &&& 7) <<< 10) ||| (zn.val.toUInt32 <<< 5) |||
                (pd &&& 0xF)
          | .sveArith isSub bits zd zn zm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x04200000 : UInt32) ||| (sz <<< 22)
                ||| (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5)
                ||| zd.val.toUInt32 ||| (if isSub then (0x400 : UInt32) else 0)
          | .sveLogic kind zd zn zm =>
              let base : UInt32 :=
                match kind with
                | .and => 0x04203000
                | .orr => 0x04603000
                | .eor => 0x04A03000
              base ||| (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5)
                ||| zd.val.toUInt32
          | .sveContigMulti isStore nreg bits zt rn pg isReg offset imm4 =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let base : UInt32 :=
                if isStore == 1 then
                  if isReg then 0xE4006000 else 0xE410E000
                else
                  if isReg then 0xA400C000 else 0xA400E000
              base ||| ((nreg - 1) <<< 21) |||
                ((sz &&& 1) <<< 23) ||| (((sz >>> 1) &&& 1) <<< 24) |||
                (rn.val.toUInt32 <<< 5) ||| ((pg &&& 7) <<< 10) |||
                (if isReg then (offset.val.toUInt32 <<< 16)
                 else ((imm4 &&& 0xF) <<< 16)) |||
                zt.val.toUInt32
          | .sveContig isStore bits zt rn pg =>
              let base : UInt32 :=
                if isStore then
                  (if bits == 8 then 0xE400E000
                   else if bits == 16 then 0xE4A0E000
                   else if bits == 32 then 0xE540E000 else 0xE5E0E000)
                else
                  (if bits == 8 then 0xA400A000
                   else if bits == 16 then 0xA4A0A000
                   else if bits == 32 then 0xA540A000 else 0xA5E0A000)
              base ||| ((pg &&& 7) <<< 10)
                ||| (rn.val.toUInt32 <<< 5) ||| zt.val.toUInt32
          | .sveContigNt isStore bits zt rn pg =>
              let base : UInt32 :=
                if isStore then
                  (if bits == 8 then 0xE410E000
                   else if bits == 16 then 0xE490E000
                   else if bits == 32 then 0xE510E000 else 0xE590E000)
                else
                  (if bits == 8 then 0xA400E000
                   else if bits == 16 then 0xA480E000
                   else if bits == 32 then 0xA500E000 else 0xA580E000)
              base ||| ((pg &&& 7) <<< 10)
                ||| (rn.val.toUInt32 <<< 5) ||| zt.val.toUInt32
          | .sveContigNtOff isStore bits zt rn pg imm4 =>
              let base : UInt32 :=
                if isStore then
                  (if bits == 8 then 0xE410E000
                   else if bits == 16 then 0xE490E000
                   else if bits == 32 then 0xE510E000 else 0xE590E000)
                else
                  (if bits == 8 then 0xA400E000
                   else if bits == 16 then 0xA480E000
                   else if bits == 32 then 0xA500E000 else 0xA580E000)
              base ||| ((imm4 &&& 0xF) <<< 16) ||| ((pg &&& 7) <<< 10)
                ||| (rn.val.toUInt32 <<< 5) ||| zt.val.toUInt32
          | .sveContigNtScalar isStore bits zt rn rm pg =>
              let base : UInt32 :=
                if isStore then
                  (if bits == 8 then 0xE4006000
                   else if bits == 16 then 0xE4806000
                   else if bits == 32 then 0xE5006000 else 0xE5806000)
                else
                  (if bits == 8 then 0xA400C000
                   else if bits == 16 then 0xA480C000
                   else if bits == 32 then 0xA500C000 else 0xA580C000)
              base ||| (rm.val.toUInt32 <<< 16) ||| ((pg &&& 7) <<< 10)
                ||| (rn.val.toUInt32 <<< 5) ||| zt.val.toUInt32
          | .atomicLoad bits limited rt rn =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let base : UInt32 :=
                if limited then 0x08DF7C00 else 0x08DFFC00
              base ||| (sz <<< 30) ||| (rn.val.toUInt32 <<< 5) |||
                rt.val.toUInt32
          | .atomicStore bits limited rt rn =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let base : UInt32 :=
                if limited then 0x089F7C00 else 0x089FFC00
              base ||| (sz <<< 30) ||| (rn.val.toUInt32 <<< 5) |||
                rt.val.toUInt32
          | .atomicExclLoad bits acquire rt rn =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x085F7C00 : UInt32) ||| (sz <<< 30)
                ||| (if acquire then (0x8000 : UInt32) else 0)
                ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
          | .atomicExclStore bits release ws rt rn =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x08007C00 : UInt32) ||| (sz <<< 30)
                ||| (if release then (0x8000 : UInt32) else 0)
                ||| (ws.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5)
                ||| rt.val.toUInt32
          | .svePredLogic op pd pg pn pm =>
              let base : UInt32 :=
                match op with
                | .and => 0x25004000
                | .orr => 0x25804000
                | .eor => 0x25004200
                | .bic => 0x25004010
                | .nand => 0x25804210
                | .nor => 0x25804200
                | .orn => 0x25804010
              base ||| ((pm &&& 0xF) <<< 16) ||| ((pg &&& 0xF) <<< 10)
                ||| ((pn &&& 0xF) <<< 5) ||| (pd &&& 0xF)
          | .svePredPerm kind bits pd pn pm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let op : UInt32 :=
                match kind with
                | .zip1 => 0
                | .zip2 => 1
                | .uzp1 => 2
                | .uzp2 => 3
                | .trn1 => 4
                | .trn2 => 5
              (0x05204000 : UInt32) ||| (sz <<< 22) ||| (op <<< 10)
                ||| ((pm &&& 0xF) <<< 16) ||| ((pn &&& 0xF) <<< 5)
                ||| (pd &&& 0xF)
          | .svePredRev bits pd pn =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x05344000 : UInt32) ||| (sz <<< 22)
                ||| ((pn &&& 0xF) <<< 5) ||| (pd &&& 0xF)
          | .sveBrk isAfter pd pg pn =>
              (0x25104000 : UInt32) |||
                (if isAfter then (0 : UInt32) else ((1 : UInt32) <<< 23)) |||
                ((pg &&& 0xF) <<< 10) ||| ((pn &&& 0xF) <<< 5) |||
                (pd &&& 0xF)
          | .sveReduceAdd unsigned bits dd pg zn =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x04002000 : UInt32) ||| (sz <<< 22)
                ||| (if unsigned then (0x10000 : UInt32) else 0)
                ||| ((pg &&& 7) <<< 10) ||| (zn.val.toUInt32 <<< 5)
                ||| dd.val.toUInt32
          | .svePredBin pg bits op zd zm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let opc : UInt32 :=
                match op with
                | .add => 0
                | .sub => 1
                | .smax => 8
                | .umax => 9
                | .smin => 0xA
                | .umin => 0xB
                | .orr => 0x18
                | .eor => 0x19
                | .and => 0x1A
              (0x04000000 : UInt32) ||| (sz <<< 22) ||| (opc <<< 16)
                ||| ((pg &&& 0xF) <<< 10) ||| (zm.val.toUInt32 <<< 5)
                ||| zd.val.toUInt32
          | .sveImmArith isSub shift8 bits zd imm8 =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x2520C000 : UInt32) ||| (sz <<< 22)
                ||| (if isSub then (0x00010000 : UInt32) else 0)
                ||| (if shift8 then (0x2000 : UInt32) else 0)
                ||| ((imm8 &&& 0xFF) <<< 5) ||| zd.val.toUInt32
          | .sveAbd unsigned bits pg zd zm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let op : UInt32 := if unsigned then 0x0D else 0x0C
              (0x04000000 : UInt32) ||| (sz <<< 22) ||| (op <<< 16)
                ||| ((pg &&& 7) <<< 10) ||| (zm.val.toUInt32 <<< 5)
                ||| zd.val.toUInt32
          | .svePmul zd zn zm =>
              (0x04206400 : UInt32) ||| (zm.val.toUInt32 <<< 16)
                ||| (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .sveTbl numTables zd zn zm =>
              let op : UInt32 := if numTables == 1 then 4 else 2
              (0x05202000 : UInt32) ||| (op <<< 10)
                ||| (zn.val.toUInt32 <<< 5) ||| (zm.val.toUInt32 <<< 16)
                ||| zd.val.toUInt32
          | .sveTbx bits zd zn zm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x05202C00 : UInt32) ||| (sz <<< 22)
                ||| (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5)
                ||| zd.val.toUInt32
          | .sveRshl unsigned bits pg zd zm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let op : UInt32 := if unsigned then 3 else 2
              (0x44008000 : UInt32) ||| (sz <<< 22) ||| (op <<< 16)
                ||| ((pg &&& 7) <<< 10) ||| (zm.val.toUInt32 <<< 5)
                ||| zd.val.toUInt32
          | .sveQshl unsigned bits pg zd zm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let op : UInt32 := if unsigned then 9 else 8
              (0x44008000 : UInt32) ||| (sz <<< 22) ||| (op <<< 16)
                ||| ((pg &&& 7) <<< 10) ||| (zm.val.toUInt32 <<< 5)
                ||| zd.val.toUInt32
          | .sveQrshl unsigned bits pg zd zm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let op : UInt32 := if unsigned then 11 else 10
              (0x44008000 : UInt32) ||| (sz <<< 22) ||| (op <<< 16)
                ||| ((pg &&& 7) <<< 10) ||| (zm.val.toUInt32 <<< 5)
                ||| zd.val.toUInt32
          | .sveRoundShift unsigned bits pg zd amount =>
              let enc : UInt32 :=
                if bits == 8 || bits == 16 then 16 - amount
                else if bits == 32 then 32 - amount
                else 64 - amount
              let baseSz : UInt32 :=
                if bits == 8 || bits == 16 then 0
                else if bits == 32 then (1 : UInt32) <<< 22
                else (2 : UInt32) <<< 22
              let high64 : UInt32 :=
                if bits == 64 then ((enc >>> 5) &&& 1) <<< 22 else 0
              let op : UInt32 := if unsigned then 0x0D else 0x0C
              (0x04008000 : UInt32) ||| baseSz ||| high64 ||| (op <<< 16)
                ||| ((pg &&& 7) <<< 10)
                ||| ((if bits == 16 then ((enc &&& 0xF) ||| 0x10) else (enc &&& 0x1F)) <<< 5)
                ||| zd.val.toUInt32
          | .sveShiftAcc unsigned bits zd zn amount =>
              let opBits : UInt32 := if unsigned then (3 : UInt32) <<< 10 else (2 : UInt32) <<< 10
              let base : UInt32 :=
                if bits == 8 then 0x4508E000
                else if bits == 16 then 0x4510E000
                else if bits == 32 then 0x4540E000
                else 0x4580E000
              let encAmt : UInt32 := bits - amount
              let immField : UInt32 :=
                if bits == 8 then (encAmt &&& 7) <<< 16
                else if bits == 16 then (encAmt &&& 15) <<< 16
                else if bits == 32 then (encAmt &&& 31) <<< 16
                else ((encAmt &&& 31) <<< 16) ||| (((encAmt >>> 5) &&& 1) <<< 22)
              base ||| opBits ||| immField
                ||| (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .sveShiftInsert isSli bits zd zn amount =>
              let opBits : UInt32 := if isSli then (5 : UInt32) <<< 10 else (4 : UInt32) <<< 10
              let base : UInt32 :=
                if bits == 8 then 0x4508E000
                else if bits == 16 then 0x4510E000
                else if bits == 32 then 0x4540E000
                else 0x4580E000
              let encAmt : UInt32 := if isSli then amount else bits - amount
              let immField : UInt32 :=
                if bits == 8 then (encAmt &&& 7) <<< 16
                else if bits == 16 then (encAmt &&& 15) <<< 16
                else if bits == 32 then (encAmt &&& 31) <<< 16
                else ((encAmt &&& 31) <<< 16) ||| (((encAmt >>> 5) &&& 1) <<< 22)
              base ||| opBits ||| immField
                ||| (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .sveVarShift kind bits pg zd zm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let op : UInt32 :=
                match kind with
                | .asr => 0x10
                | .lsr => 0x11
                | .lsl => 0x13
              (0x04008000 : UInt32) ||| (sz <<< 22) ||| (op <<< 16)
                ||| ((pg &&& 7) <<< 10) ||| (zm.val.toUInt32 <<< 5)
                ||| zd.val.toUInt32
          | .svePredShift kind bits pg zd amount =>
              let opCode : UInt32 :=
                match kind with
                | .asr => 0
                | .lsr => 1
                | .lsl => 3
                | .sqshl => 6
                | .uqshl => 7
                | .sqshlu => 15
              let sizeTag : UInt32 :=
                if bits == 8 then (1 : UInt32) <<< 8
                else if bits == 16 then (1 : UInt32) <<< 9
                else if bits == 32 then (1 : UInt32) <<< 22
                else (1 : UInt32) <<< 23
              let encAmount : UInt32 :=
                match kind with
                | .lsr | .asr => bits - amount
                | _ => amount
              let amtLow : UInt32 := (encAmount &&& (0x1F : UInt32)) <<< 5
              let amtHigh : UInt32 :=
                if bits == 64 then ((encAmount >>> 5) &&& (1 : UInt32)) <<< 22 else 0
              (0x04008000 : UInt32) ||| (opCode <<< 16) ||| sizeTag |||
                amtLow ||| amtHigh ||| ((pg &&& 7) <<< 10) |||
                zd.val.toUInt32
          | .sveIntReduce signed isMax bits pd pg zn =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let op : UInt32 :=
                if signed && isMax then 8
                else if !signed && isMax then 9
                else if signed && !isMax then 10
                else 11
              (0x04002000 : UInt32) ||| (sz <<< 22) ||| (op <<< 16)
                ||| ((pg &&& 7) <<< 10) ||| (zn.val.toUInt32 <<< 5)
                ||| pd.val.toUInt32
          | .sveMovPredImm bits zd imm8 shift8 pg =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x05104000 : UInt32) ||| (sz <<< 22)
                ||| (if shift8 then (0x2000 : UInt32) else 0)
                ||| ((pg &&& 7) <<< 16) ||| ((imm8 &&& 0xFF) <<< 5)
                ||| zd.val.toUInt32
          | .sveMovPredGpr bits zd rm pg =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x0528A000 : UInt32) ||| (sz <<< 22)
                ||| ((pg &&& 7) <<< 10) ||| (rm.val.toUInt32 <<< 5)
                ||| zd.val.toUInt32
          | .sveGather isStore bits signedIdx scaled pg zt rn zm =>
              let base : UInt32 :=
                if bits == 32 then
                  (if isStore then 0xE5408000 else 0x85004000)
                else
                  (if isStore then 0xE580A000 else 0xC5C0C000)
              let signBit : UInt32 :=
                if bits == 32 && signedIdx then
                  (if isStore then 0x00004000 else 0x00400000)
                else 0
              let scaleBit : UInt32 := if scaled then 0x00200000 else 0
              base ||| signBit ||| scaleBit ||| ((pg &&& 7) <<< 10)
                ||| (zm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5)
                ||| zt.val.toUInt32
          | .sveSetffr => (0x252C9000 : UInt32)
          | .sveWrffr pn =>
              (0x25289000 : UInt32) ||| ((pn &&& 0xF) <<< 5)
          | .sveRdffr pd pg predicated =>
              let base : UInt32 := if predicated then 0x2518F000 else 0x2519F000
              let pgPart : UInt32 :=
                if predicated then ((pg &&& 0xF) <<< 5) else 0
              base ||| (pd &&& 0xF) ||| pgPart
          | .sveLast isAfter bits pd pg zn =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let op : UInt32 := if isAfter then 2 else 3
              (0x05208000 : UInt32) ||| (sz <<< 22) ||| (op <<< 16)
                ||| ((pg &&& 7) <<< 10) ||| (zn.val.toUInt32 <<< 5)
                ||| pd.val.toUInt32
          | .sveBitReduce kind bits pd pg zn =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let op : UInt32 :=
                match kind with
                | .orr => 0x18
                | .eor => 0x19
                | .and => 0x1A
              (0x04002000 : UInt32) ||| (sz <<< 22) ||| (op <<< 16)
                ||| ((pg &&& 7) <<< 10) ||| (zn.val.toUInt32 <<< 5)
                ||| pd.val.toUInt32
          | .sveFpAddAcc size pd pg zm =>
              let sz : UInt32 :=
                if size == .d2 then 3
                else if size == .h8 || size == .h4 then 1 else 2
              (0x65182000 : UInt32) ||| (sz <<< 22)
                ||| ((pg &&& 7) <<< 10) ||| (zm.val.toUInt32 <<< 5)
                ||| pd.val.toUInt32
          | .sveFpReduce op size pd pg zn =>
              let sz : UInt32 :=
                if size == .d2 then 3
                else if size == .h8 || size == .h4 then 1 else 2
              let opcode : UInt32 :=
                match op with
                | .fadd => 0
                | .fmaxnm => 4
                | .fminnm => 5
                | .fmax => 6
                | .fmin => 7
                | _ => 0
              (0x65002000 : UInt32) ||| (sz <<< 22) ||| (opcode <<< 16)
                ||| ((pg &&& 7) <<< 10) ||| (zn.val.toUInt32 <<< 5)
                ||| pd.val.toUInt32
          | .sveFpCross op sFromD pg zd zn =>
              let opcode : UInt32 :=
                match op with
                | .fcvt => if sFromD then 0x0A else 0x0B
                | .scvtf => if sFromD then 0x14 else 0x10
                | .ucvtf => if sFromD then 0x15 else 0x11
                | .fcvtzs => if sFromD then 0x18 else 0x1C
                | .fcvtzu => if sFromD then 0x19 else 0x1D
              (0x6500A000 : UInt32) ||| ((3 : UInt32) <<< 22) ||| (opcode <<< 16)
                ||| ((pg &&& 7) <<< 10) ||| (zn.val.toUInt32 <<< 5)
                ||| zd.val.toUInt32
          | .sveFpRint mode size pg zd zn =>
              let sz : UInt32 :=
                if size == .h8 || size == .h4 then 1
                else if size == .d2 then 3 else 2
              let op : UInt32 :=
                match mode with
                | .n => 0x00 | .p => 0x01 | .m => 0x02 | .z => 0x03
                | .a => 0x04 | .x => 0x06 | .i => 0x07
              (0x6500A000 : UInt32) ||| (sz <<< 22) ||| (op <<< 16)
                ||| ((pg &&& 7) <<< 10) ||| (zn.val.toUInt32 <<< 5)
                ||| zd.val.toUInt32
          | .sveFpCvt kind size pg zd zn =>
              let sz : UInt32 :=
                if size == .d2 then 3
                else if size == .h8 || size == .h4 then 1 else 2
              let op : UInt32 :=
                (match kind with
                 | .scvtf => 0x12 | .ucvtf => 0x13
                 | .fcvtzs => 0x1A | .fcvtzu => 0x1B)
                + (if size == .d2 then 4 else if size == .s4 || size == .s2 then 2 else 0)
              (0x6500A000 : UInt32) ||| (sz <<< 22) ||| (op <<< 16)
                ||| ((pg &&& 7) <<< 10) ||| (zn.val.toUInt32 <<< 5)
                ||| zd.val.toUInt32
          | .sveFpUnary op size pg zd zn =>
              let sz : UInt32 :=
                if size == .h8 || size == .h4 then 1
                else if size == .d2 then 3 else 2
              let base : UInt32 :=
                match op with
                | .fabs => 0x041CA000
                | .fneg => 0x041DA000
                | .fsqrt => 0x650DA000
              base ||| (sz <<< 22) ||| ((pg &&& 7) <<< 10)
                ||| (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .sveFrecpx kind size pg zd zn =>
              let sz : UInt32 :=
                if size == .h8 || size == .h4 then 1
                else if size == .d2 then 3 else 2
              match kind with
              | .frecpx =>
                  (0x650CA000 : UInt32) ||| (sz <<< 22)
                    ||| ((pg &&& 7) <<< 10) ||| (zn.val.toUInt32 <<< 5)
                    ||| zd.val.toUInt32
              | .frecpe =>
                  (0x650E3000 : UInt32) ||| (sz <<< 22)
                    ||| (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
              | .frsqrte =>
                  (0x650F3000 : UInt32) ||| (sz <<< 22)
                    ||| (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .sveFlogb size pg zd zn =>
              let base : UInt32 :=
                match size with
                | .h8 | .h4 => 0x651AA000
                | .s4 | .s2 => 0x651CA000
                | .d2 => 0x651EA000
                | _ => 0x651CA000
              base ||| ((pg &&& 7) <<< 10) ||| (zn.val.toUInt32 <<< 5) |||
                zd.val.toUInt32
          | .sveTrig bits op =>
              let sz : UInt32 :=
                if bits == 16 then 1 else if bits == 32 then 2 else 3
              match op with
              | .ftsmul zd zn zm =>
                  (0x65000C00 : UInt32) ||| (sz <<< 22) |||
                    (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5) |||
                    zd.val.toUInt32
              | .ftssel zd zn zm =>
                  (0x0420B000 : UInt32) ||| (sz <<< 22) |||
                    (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5) |||
                    zd.val.toUInt32
              | .ftmad imm zdn zm =>
                  (0x65108000 : UInt32) ||| (sz <<< 22) |||
                    ((imm &&& 7) <<< 16) ||| (zm.val.toUInt32 <<< 5) |||
                    zdn.val.toUInt32
          | .sveBfscale pg zd zm =>
              (0x65098000 : UInt32) ||| ((pg &&& 7) <<< 10) |||
                (zm.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .sveFscale size pg zd zm =>
              let sz : UInt32 :=
                if size == .h8 || size == .h4 then 1
                else if size == .d2 then 3 else 2
              (0x65098000 : UInt32) ||| (sz <<< 22) |||
                ((pg &&& 7) <<< 10) ||| (zm.val.toUInt32 <<< 5) |||
                zd.val.toUInt32
          | .svePrefetch isReg prfop kind pg rn rm imm6 =>
              if isReg then
                (0x8400C000 : UInt32) ||| ((kind &&& 3) <<< 23) |||
                  (rm.val.toUInt32 <<< 16) ||| ((pg &&& 7) <<< 10) |||
                  (rn.val.toUInt32 <<< 5) ||| (prfop &&& 31)
              else
                (0x85C00000 : UInt32) ||| ((kind &&& 3) <<< 13) |||
                  ((imm6 &&& 0x3F) <<< 16) ||| ((pg &&& 7) <<< 10) |||
                  (rn.val.toUInt32 <<< 5) ||| (prfop &&& 31)
          | .sveUnaryInt op bits pg zd zn =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let base : UInt32 :=
                match op with
                | .sabs => 0x0416A000
                | .sneg => 0x0417A000
                | .scls => 0x0418A000
                | .sclz => 0x0419A000
                | .scnt => 0x041AA000
                | .snot => 0x041EA000
                | .srbit => 0x05278000
              base ||| (sz <<< 22) ||| ((pg &&& 7) <<< 10)
                ||| (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .sveExtend unsigned srcBits bits pg zd zn =>
              let sz : UInt32 :=
                if bits == 16 then 1 else if bits == 32 then 2 else 3
              let baseOp : UInt32 :=
                if srcBits == 8 then 16 else if srcBits == 16 then 18 else 20
              let opCode : UInt32 := baseOp ||| (if unsigned then 1 else 0)
              (0x0400A000 : UInt32) ||| (sz <<< 22) ||| (opCode <<< 16) |||
                ((pg &&& 7) <<< 10) ||| (zn.val.toUInt32 <<< 5) |||
                zd.val.toUInt32
          | .sveDupM n immr imms zd =>
              (0x05C00000 : UInt32) ||| ((n &&& 1) <<< 17)
                ||| ((immr &&& 0x3F) <<< 11) ||| ((imms &&& 0x3F) <<< 5)
                ||| zd.val.toUInt32
          | .sveImmMinMax signed isMax bits zd imm8 =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let op : UInt32 :=
                (if signed then 0 else 0x10000) |||
                (if isMax then 0 else 0x20000)
              (0x2528C000 : UInt32) ||| (sz <<< 22) ||| op
                ||| ((imm8 &&& 0xFF) <<< 5) ||| zd.val.toUInt32
          | .sveMovImm bits zd imm8 shift8 =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x2538C000 : UInt32) ||| (sz <<< 22)
                ||| (if shift8 then (0x2000 : UInt32) else 0)
                ||| ((imm8 &&& 0xFF) <<< 5) ||| zd.val.toUInt32
          | .sveContigOff isStore bits zt rn pg imm4 =>
              let base : UInt32 :=
                if isStore then
                  (if bits == 8 then 0xE400E000
                   else if bits == 16 then 0xE4A0E000
                   else if bits == 32 then 0xE540E000 else 0xE5E0E000)
                else
                  (if bits == 8 then 0xA400A000
                   else if bits == 16 then 0xA4A0A000
                   else if bits == 32 then 0xA540A000 else 0xA5E0A000)
              base ||| ((imm4 &&& 0xF) <<< 16) ||| ((pg &&& 7) <<< 10)
                ||| (rn.val.toUInt32 <<< 5) ||| zt.val.toUInt32
          | .sveFaultLoad nonFault signed srcBits bits pg zt rn isReg rm imm4 =>
              let code : UInt32 :=
                if !signed then
                  (if srcBits == 8 && bits == 8 then 0
                   else if srcBits == 8 && bits == 32 then 2
                   else if srcBits == 8 && bits == 64 then 3
                   else if srcBits == 16 && bits == 16 then 5
                   else if srcBits == 16 && bits == 32 then 6
                   else if srcBits == 16 && bits == 64 then 7
                   else if srcBits == 32 && bits == 32 then 10
                   else if srcBits == 32 && bits == 64 then 11
                   else 15)
                else
                  (if srcBits == 8 && bits == 32 then 13
                   else if srcBits == 8 && bits == 64 then 12
                   else if srcBits == 16 && bits == 32 then 9
                   else if srcBits == 16 && bits == 64 then 8
                   else 4)
              let mode : UInt32 := if nonFault then 5 else 3
              let off : UInt32 :=
                if nonFault then (1 : UInt32) <<< 4 ||| (imm4 &&& 0xF)
                else if isReg then rm.val.toUInt32 else 31
              (0xA4000000 : UInt32) ||| (mode <<< 13) ||| (off <<< 16) |||
                (code <<< 21) ||| ((pg &&& 7) <<< 10) |||
                (rn.val.toUInt32 <<< 5) ||| zt.val.toUInt32
          | .sveStoreExtend srcBits bits zt rn pg isReg offset imm4 =>
              let code : UInt32 :=
                if srcBits == 8 && bits == 32 then 2
                else if srcBits == 8 && bits == 64 then 3
                else if srcBits == 16 && bits == 32 then 6
                else if srcBits == 16 && bits == 64 then 7
                else 11
              (0xE4000000 : UInt32) ||| (code <<< 21) |||
                (rn.val.toUInt32 <<< 5) ||| ((pg &&& 7) <<< 10) |||
                (if isReg then ((2 : UInt32) <<< 13) |||
                    (offset.val.toUInt32 <<< 16)
                 else ((7 : UInt32) <<< 13) |||
                    ((imm4 &&& 0xF) <<< 16)) |||
                zt.val.toUInt32
          | .sveLoadExtend signed srcBits bits zt rn pg isReg offset imm4 =>
              let code : UInt32 :=
                if !signed then
                  (if srcBits == 8 && bits == 32 then 2
                   else if srcBits == 8 && bits == 64 then 3
                   else if srcBits == 16 && bits == 32 then 6
                   else if srcBits == 16 && bits == 64 then 7
                   else 11)
                else
                  (if srcBits == 8 && bits == 32 then 13
                   else if srcBits == 8 && bits == 64 then 12
                   else if srcBits == 16 && bits == 32 then 9
                   else if srcBits == 16 && bits == 64 then 8
                   else 4)
              (0xA4000000 : UInt32) ||| (code <<< 21) |||
                (rn.val.toUInt32 <<< 5) ||| ((pg &&& 7) <<< 10) |||
                (if isReg then ((2 : UInt32) <<< 13) |||
                    (offset.val.toUInt32 <<< 16)
                 else ((5 : UInt32) <<< 13) |||
                    ((imm4 &&& 0xF) <<< 16)) |||
                zt.val.toUInt32
          | .svePtest pg pn =>
              (0x2550C000 : UInt32) ||| ((pg &&& 0xF) <<< 10)
                ||| ((pn &&& 0xF) <<< 5)
          | .sveWhile signed orEqual bits pd rn rm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x25201400 : UInt32) ||| (sz <<< 22)
                ||| (if signed then 0 else (0x800 : UInt32))
                ||| (if orEqual then (0x10 : UInt32) else 0)
                ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5)
                ||| (pd &&& 0xF)
          | .sveIndex bits zd zn zm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x04204C00 : UInt32) ||| (sz <<< 22)
                ||| (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5)
                ||| zd.val.toUInt32
          | .sveShift kind bits zd zn amount =>
              let opBits : UInt32 :=
                match kind with
                | .asr => 0
                | .lsr => 0x400
                | .lsl => 0xC00
              let base : UInt32 :=
                if bits == 8 then 0x04289000
                else if bits == 16 then 0x04309000
                else if bits == 32 then 0x04609000
                else 0x04A09000
              let encAmt : UInt32 :=
                if kind == .lsl then amount else bits - amount
              let immField : UInt32 :=
                if bits == 8 then (encAmt &&& 7) <<< 16
                else if bits == 16 then (encAmt &&& 15) <<< 16
                else if bits == 32 then (encAmt &&& 31) <<< 16
                else ((encAmt &&& 31) <<< 16) ||| (((encAmt >>> 5) &&& 1) <<< 22)
              base ||| opBits ||| immField
                ||| (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .sveMul bits zd zn zm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x04206000 : UInt32) ||| (sz <<< 22)
                ||| (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5)
                ||| zd.val.toUInt32
          | .sveFdivr bits pg zd zm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x650C8000 : UInt32) ||| (sz <<< 22) |||
                ((pg &&& 7) <<< 10) ||| (zm.val.toUInt32 <<< 5) |||
                zd.val.toUInt32
          | .sveFmulx bits pg zd zm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x650A8000 : UInt32) ||| (sz <<< 22) |||
                ((pg &&& 7) <<< 10) ||| (zm.val.toUInt32 <<< 5) |||
                zd.val.toUInt32
          | .sveXar bits zd zm imm =>
              let esz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let x : UInt32 := ((16 : UInt32) <<< esz) - imm
              (0x04203400 : UInt32) |||
                (((x >>> 5) &&& 3) <<< 22) ||| ((x &&& 31) <<< 16) |||
                (zm.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .sveFabd bits pg zd zm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x65088000 : UInt32) ||| (sz <<< 22) |||
                ((pg &&& 7) <<< 10) ||| (zm.val.toUInt32 <<< 5) |||
                zd.val.toUInt32
          | .sveInsr bits zd rn =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x05243800 : UInt32) ||| (sz <<< 22) |||
                (rn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .sveFpPredBin size op pg zd zm =>
              let base : UInt32 :=
                if size == .d2 then 0x65C08000
                else if size == .h8 || size == .h4 then 0x65408000
                else 0x65808000
              let opBits : UInt32 :=
                match op with
                | .fadd => 0
                | .fsub => 1
                | .fmul => 2
                | .fdiv => 13
                | .fmax => 6
                | .fmin => 7
                | .fmaxnm => 4
                | .fminnm => 5
              base ||| (opBits <<< 16) ||| (zm.val.toUInt32 <<< 5)
                ||| ((pg &&& 7) <<< 10) ||| zd.val.toUInt32
          | .sveFpPair op size pg zd zm =>
              let sz : UInt32 :=
                if size == .d2 then 3
                else if size == .h8 || size == .h4 then 1 else 2
              let opcode : UInt32 :=
                match op with
                | .fadd => 0x10
                | .fmaxnm => 0x14
                | .fminnm => 0x15
                | .fmax => 0x16
                | .fmin => 0x17
                | _ => 0
              (0x64108000 : UInt32) ||| (sz <<< 22) ||| (opcode <<< 16)
                ||| ((pg &&& 7) <<< 10) ||| (zm.val.toUInt32 <<< 5)
                ||| zd.val.toUInt32
          | .sveFpBin size op zd zn zm =>
              let base : UInt32 :=
                if size == .d2 then 0x65C00000
                else if size == .h8 || size == .h4 then 0x65400000
                else 0x65800000
              let opBits : UInt32 :=
                match op with
                | .fadd => 0
                | .fsub => 0x400
                | .fmul => 0x800
                | _ => 0
              base ||| opBits ||| (zm.val.toUInt32 <<< 16)
                ||| (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .sveCmp kind bits pd pg zn zm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let base : UInt32 :=
                match kind with
                | .eq => 0x2400A000
                | .ne => 0x2400A010
                | .gt => 0x24008010
                | .ge => 0x24008000
                | .hi => 0x24000010
                | .hs => 0x24000000
                | .lt => 0x24008010
                | .le => 0x24008000
                | .lo => 0x24000010
                | .ls => 0x24000000
              let swap := kind == .lt || kind == .le || kind == .lo || kind == .ls
              let n := if swap then zm else zn
              let m := if swap then zn else zm
              base ||| (sz <<< 22) ||| (n.val.toUInt32 <<< 5)
                ||| (m.val.toUInt32 <<< 16) ||| ((pg &&& 7) <<< 10)
                ||| (pd &&& 0xF)
          | .sveCmpWide kind bits pd pg zn zm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1 else 2
              let op : UInt32 :=
                match kind with
                | .eq | .ne => 1
                | .ge | .gt => 2
                | .lt | .le => 3
                | .hs | .hi => 6
                | .lo | .ls => 7
              let strict :=
                kind == .ne || kind == .gt || kind == .le ||
                kind == .hi || kind == .ls
              (0x24000000 : UInt32) ||| (sz <<< 22) |||
                (zm.val.toUInt32 <<< 16) ||| (op <<< 13) |||
                ((pg &&& 7) <<< 10) ||| (zn.val.toUInt32 <<< 5) |||
                (if strict then (1 : UInt32) <<< 4 else 0) ||| (pd &&& 0xF)
          | .sveCmpImm kind unsigned bits pd pg zn imm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              if unsigned then
                let opHi := kind == .lo || kind == .ls
                let strict := kind == .hi || kind == .ls
                (0x24200000 : UInt32) ||| (sz <<< 22) |||
                  ((imm &&& 0x7F) <<< 14) |||
                  (if opHi then (1 : UInt32) <<< 13 else 0) |||
                  ((pg &&& 7) <<< 10) ||| (zn.val.toUInt32 <<< 5) |||
                  (if strict then (1 : UInt32) <<< 4 else 0) |||
                  (pd &&& 0xF)
              else
                let op : UInt32 :=
                  match kind with
                  | .ge | .gt => 0
                  | .lt | .le => 1
                  | .eq | .ne => 4
                  | _ => 0
                let strict := kind == .gt || kind == .le || kind == .ne
                (0x25000000 : UInt32) ||| (sz <<< 22) |||
                  ((imm &&& 0x1F) <<< 16) ||| (op <<< 13) |||
                  ((pg &&& 7) <<< 10) ||| (zn.val.toUInt32 <<< 5) |||
                  (if strict then (1 : UInt32) <<< 4 else 0) |||
                  (pd &&& 0xF)
          | .sveDiv unsigned bits pg zd zm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x04140000 : UInt32) ||| (sz <<< 22)
                ||| (if unsigned then (0x10000 : UInt32) else 0)
                ||| ((pg &&& 7) <<< 10) ||| (zm.val.toUInt32 <<< 5)
                ||| zd.val.toUInt32
          | .sveDupLane bits zd zn index =>
              let szLog : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let imm : UInt32 :=
                (index <<< (szLog + 1)) ||| ((1 : UInt32) <<< szLog)
              (0x05202000 : UInt32) ||| ((imm &&& 0x1F) <<< 16)
                ||| (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .sveDot signed zd zn zm =>
              (0x44800000 : UInt32) |||
                (if signed then (0 : UInt32) else (1 : UInt32) <<< 10) |||
                zd.val.toUInt32 ||| (zn.val.toUInt32 <<< 5) |||
                (zm.val.toUInt32 <<< 16)
          | .sveMatch negate pd pg zn zm =>
              (0x45208000 : UInt32) |||
                (if negate then (1 : UInt32) <<< 4 else (0 : UInt32)) |||
                (pd &&& (0xF : UInt32)) ||| (zn.val.toUInt32 <<< 5) |||
                ((pg &&& (0xF : UInt32)) <<< 10) ||| (zm.val.toUInt32 <<< 16)
          | .sveNarrowShift round top bits zd zn amount =>
              let szBit : UInt32 :=
                if bits == 32 then (1 : UInt32) <<< 22 else 0
              let baseShift : UInt32 := if bits == 8 then 16 else 32
              let enc : UInt32 := baseShift - amount
              let op : UInt32 := (if round then (2 : UInt32) else 0) |||
                (if top then (1 : UInt32) else 0)
              (0x45201000 : UInt32) ||| szBit |||
                ((enc &&& (0x1F : UInt32)) <<< 16) |||
                (op <<< 10) ||| (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .sveSatNarrowShift unsigned round top bits zd zn amount =>
              let op : UInt32 := (if unsigned then (4 : UInt32) else 0) |||
                (if round then (2 : UInt32) else 0) |||
                (if top then (1 : UInt32) else 0)
              let enc : UInt32 :=
                if bits == 8 then (16 : UInt32) - amount
                else (32 : UInt32) - amount
              let sizeBit : UInt32 :=
                if bits == 32 then (1 : UInt32) <<< 22 else 0
              (0x45202000 : UInt32) ||| sizeBit |||
                ((enc &&& (0x1F : UInt32)) <<< 16) ||| (op <<< 10) |||
                (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .sveSqshrun round top bits zd zn amount =>
              let op : UInt32 :=
                (if round then (2 : UInt32) else 0) |||
                (if top then (1 : UInt32) else 0)
              let enc : UInt32 :=
                if bits == 8 then (16 : UInt32) - amount
                else (32 : UInt32) - amount
              let sizeBit : UInt32 :=
                if bits == 32 then (1 : UInt32) <<< 22 else 0
              (0x45200000 : UInt32) ||| sizeBit |||
                ((enc &&& (0x1F : UInt32)) <<< 16) ||| (op <<< 10) |||
                (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .sveAddhn round top bits zd zn zm =>
              let sz : UInt32 :=
                if bits == 8 then 1 else if bits == 16 then 2 else 3
              let op : UInt32 :=
                (if top then (1 : UInt32) <<< 10 else 0) |||
                (if round then (1 : UInt32) <<< 11 else 0)
              (0x45206000 : UInt32) ||| (sz <<< 22) ||| op |||
                (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5) |||
                zd.val.toUInt32
          | .sveSubhn round top bits zd zn zm =>
              let sz : UInt32 :=
                if bits == 8 then 1 else if bits == 16 then 2 else 3
              let op : UInt32 :=
                (if top then (1 : UInt32) <<< 10 else 0) |||
                (if round then (1 : UInt32) <<< 11 else 0)
              (0x45207000 : UInt32) ||| (sz <<< 22) ||| op |||
                (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5) |||
                zd.val.toUInt32
          | .sveSatAcc usqadd bits pg zd zm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let op : UInt32 := if usqadd then 0x1D else 0x1C
              (0x44008000 : UInt32) ||| (sz <<< 22) ||| (op <<< 16) |||
                ((pg &&& (7 : UInt32)) <<< 10) ||| (zm.val.toUInt32 <<< 5) |||
                zd.val.toUInt32
          | .sveSqUnary neg bits pg zd zn =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x4408A000 : UInt32) ||| (sz <<< 22) |||
                (if neg then (1 : UInt32) <<< 16 else 0) |||
                ((pg &&& (7 : UInt32)) <<< 10) ||| (zn.val.toUInt32 <<< 5) |||
                zd.val.toUInt32
          | .sveHadd signed round bits pg zd zm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let op : UInt32 := (16 : UInt32) |||
                (if round then (4 : UInt32) else 0) |||
                (if signed then (0 : UInt32) else 1)
              (0x44008000 : UInt32) ||| (sz <<< 22) ||| (op <<< 16) |||
                ((pg &&& (7 : UInt32)) <<< 10) ||| (zm.val.toUInt32 <<< 5) |||
                zd.val.toUInt32
          | .sveHsub signed reversed bits pg zd zm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let op : UInt32 := (18 : UInt32) |||
                (if reversed then (4 : UInt32) else 0) |||
                (if signed then (0 : UInt32) else 1)
              (0x44008000 : UInt32) ||| (sz <<< 22) ||| (op <<< 16) |||
                ((pg &&& (7 : UInt32)) <<< 10) ||| (zm.val.toUInt32 <<< 5) |||
                zd.val.toUInt32
          | .svePair kind bits pg zd zm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let op : UInt32 :=
                match kind with
                | .add => 17
                | .smax => 20
                | .umax => 21
                | .smin => 22
                | .umin => 23
              (0x4400A000 : UInt32) ||| (sz <<< 22) ||| (op <<< 16) |||
                ((pg &&& (7 : UInt32)) <<< 10) ||| (zm.val.toUInt32 <<< 5) |||
                zd.val.toUInt32
          | .sveAddLongPair unsigned bits pg zd zn =>
              let sz : UInt32 :=
                if bits == 16 then 1 else if bits == 32 then 2 else 3
              (0x4404A000 : UInt32) ||| (sz <<< 22) |||
                (if unsigned then (1 : UInt32) <<< 16 else 0) |||
                ((pg &&& (7 : UInt32)) <<< 10) ||| (zn.val.toUInt32 <<< 5) |||
                zd.val.toUInt32
          | .svePmull top bits zd zn zm =>
              let sz : UInt32 := if bits == 16 then 1 else 3
              (0x45006800 : UInt32) ||| (sz <<< 22) |||
                (if top then (1 : UInt32) <<< 10 else 0) |||
                (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5) |||
                zd.val.toUInt32
          | .sveAba unsigned bits zd zn zm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x4500F800 : UInt32) ||| (sz <<< 22) |||
                (if unsigned then (1 : UInt32) <<< 10 else 0) |||
                (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5) |||
                zd.val.toUInt32
          | .sveAbal unsigned top bits zd zn zm =>
              let sz : UInt32 :=
                if bits == 16 then 1 else if bits == 32 then 2 else 3
              (0x4500C000 : UInt32) ||| (sz <<< 22) |||
                (if top then (1 : UInt32) <<< 10 else 0) |||
                (if unsigned then (1 : UInt32) <<< 11 else 0) |||
                (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5) |||
                zd.val.toUInt32
          | .sveAbdl unsigned top bits zd zn zm =>
              let sz : UInt32 :=
                if bits == 16 then 1 else if bits == 32 then 2 else 3
              (0x45003000 : UInt32) ||| (sz <<< 22) |||
                (if top then (1 : UInt32) <<< 10 else 0) |||
                (if unsigned then (1 : UInt32) <<< 11 else 0) |||
                (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5) |||
                zd.val.toUInt32
          | .sveAddSubLong unsigned subtract top bits zd zn zm =>
              let sz : UInt32 :=
                if bits == 16 then 1 else if bits == 32 then 2 else 3
              (0x45000000 : UInt32) ||| (sz <<< 22) |||
                (if subtract then (1 : UInt32) <<< 12 else 0) |||
                (if unsigned then (1 : UInt32) <<< 11 else 0) |||
                (if top then (1 : UInt32) <<< 10 else 0) |||
                (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5) |||
                zd.val.toUInt32
          | .sveAddSubLongBT subtract bits zd zn zm =>
              let sz : UInt32 :=
                if bits == 16 then 1 else if bits == 32 then 2 else 3
              (0x45008000 : UInt32) ||| (sz <<< 22) |||
                (if subtract then (1 : UInt32) <<< 11 else 0) |||
                (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5) |||
                zd.val.toUInt32
          | .sveSqxtn kind top bits zd zn =>
              let sizeBits : UInt32 :=
                if bits == 8 then (1 : UInt32) <<< 19
                else if bits == 16 then (1 : UInt32) <<< 20
                else (1 : UInt32) <<< 22
              let op : UInt32 :=
                (if top then (1 : UInt32) <<< 10 else 0) |||
                (match kind with
                 | .sqxtn => 0
                 | .uqxtn => (1 : UInt32) <<< 11
                 | .sqxtun => (1 : UInt32) <<< 12)
              (0x45204000 : UInt32) ||| sizeBits ||| op |||
                (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .sveMad isSub bits pg zdn zm za =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x0400C000 : UInt32) ||| (sz <<< 22) |||
                (if isSub then (1 : UInt32) <<< 13 else 0) |||
                (zm.val.toUInt32 <<< 16) ||| ((pg &&& 7) <<< 10) |||
                (za.val.toUInt32 <<< 5) ||| zdn.val.toUInt32
          | .sveMla isSub bits pg zd zn zm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (if isSub then (0x04006000 : UInt32) else 0x04004000)
                ||| (sz <<< 22) ||| (zm.val.toUInt32 <<< 16)
                ||| ((pg &&& 7) <<< 10) ||| (zn.val.toUInt32 <<< 5)
                ||| zd.val.toUInt32
          | .sveMulh signed bits zd zn zm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x04206000 : UInt32) ||| (sz <<< 22)
                ||| (if signed then (0x800 : UInt32) else 0xC00)
                ||| (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5)
                ||| zd.val.toUInt32
          | .sveSqdmulh rounding bits zd zn zm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x04207000 : UInt32) ||| (sz <<< 22) |||
                (if rounding then (1 : UInt32) <<< 10 else 0) |||
                (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5) |||
                zd.val.toUInt32
          | .sveSqrdml isSub bits zd zn zm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x44007000 : UInt32) ||| (sz <<< 22) |||
                (if isSub then (1 : UInt32) <<< 10 else 0) |||
                (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5) |||
                zd.val.toUInt32
          | .sveMlal unsigned subtract top bits zd zn zm =>
              let sz : UInt32 :=
                if bits == 16 then 1 else if bits == 32 then 2 else 3
              (0x44004000 : UInt32) ||| (sz <<< 22) |||
                (if subtract then (1 : UInt32) <<< 12 else 0) |||
                (if unsigned then (1 : UInt32) <<< 11 else 0) |||
                (if top then (1 : UInt32) <<< 10 else 0) |||
                (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5) |||
                zd.val.toUInt32
          | .sveMull unsigned top bits zd zn zm =>
              let sz : UInt32 :=
                if bits == 16 then 1 else if bits == 32 then 2 else 3
              (0x45007000 : UInt32) ||| (sz <<< 22) |||
                (if unsigned then (1 : UInt32) <<< 11 else 0) |||
                (if top then (1 : UInt32) <<< 10 else 0) |||
                (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5) |||
                zd.val.toUInt32
          | .sveSqdmlal subtract top bits zd zn zm =>
              let sz : UInt32 :=
                if bits == 16 then 1 else if bits == 32 then 2 else 3
              (0x44006000 : UInt32) ||| (sz <<< 22) |||
                (if subtract then (1 : UInt32) <<< 11 else 0) |||
                (if top then (1 : UInt32) <<< 10 else 0) |||
                (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5) |||
                zd.val.toUInt32
          | .sveSqdmull top bits zd zn zm =>
              let sz : UInt32 :=
                if bits == 16 then 1 else if bits == 32 then 2 else 3
              (0x45006000 : UInt32) ||| (sz <<< 22) |||
                (if top then (1 : UInt32) <<< 10 else 0) |||
                (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5) |||
                zd.val.toUInt32
          | .sveExt zd zm index =>
              (0x05200000 : UInt32)
                ||| ((index &&& 7) <<< 10)
                ||| (((index >>> 3) &&& 0x1F) <<< 16)
                ||| (zm.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .sveEor3 zd zm zk =>
              (0x04203800 : UInt32) ||| (zm.val.toUInt32 <<< 16)
                ||| (zk.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .sveBitwise kind zd zm zk =>
              let base : UInt32 :=
                match kind with
                | .bsl => 0x04203C00
                | .bsl1n => 0x04603C00
                | .bsl2n => 0x04A03C00
                | .nbsl => 0x04E03C00
                | .bcax => 0x04603800
              base ||| (zm.val.toUInt32 <<< 16) ||| (zk.val.toUInt32 <<< 5)
                ||| zd.val.toUInt32
          | .sveEorBT top bits zd zn zm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x45009000 : UInt32) ||| (sz <<< 22)
                ||| (if top then (0x400 : UInt32) else 0)
                ||| (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5)
                ||| zd.val.toUInt32
          | .sveHistcnt bits pg zd zn zm =>
              let sz : UInt32 := if bits == 32 then 2 else 3
              (0x4520C000 : UInt32) ||| (sz <<< 22)
                ||| ((pg &&& 7) <<< 10) ||| (zm.val.toUInt32 <<< 16)
                ||| (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .sveHistseg zd zn zm =>
              (0x4520A000 : UInt32) ||| (zm.val.toUInt32 <<< 16)
                ||| (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .sveCompact bits pg zd zn =>
              let sz : UInt32 := if bits == 32 then 2 else 3
              (0x05218000 : UInt32) ||| (sz <<< 22)
                ||| ((pg &&& 7) <<< 10) ||| (zn.val.toUInt32 <<< 5)
                ||| zd.val.toUInt32
          | .sveSplice bits pg zd zm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x052C8000 : UInt32) ||| (sz <<< 22)
                ||| ((pg &&& 7) <<< 10) ||| (zm.val.toUInt32 <<< 5)
                ||| zd.val.toUInt32
          | .sveClast after bits pg zd zm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let base : UInt32 := if after then 0x05288000 else 0x05298000
              base ||| (sz <<< 22)
                ||| ((pg &&& 7) <<< 10) ||| (zm.val.toUInt32 <<< 5)
                ||| zd.val.toUInt32
          | .sveIncDecP isDec bits xd pg =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x252C8800 : UInt32) ||| (sz <<< 22)
                ||| (if isDec then (0x10000 : UInt32) else 0)
                ||| ((pg &&& 7) <<< 5) ||| xd.val.toUInt32
          | .sveIncDecPSat unsigned isDec bits xd pg =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let op : UInt32 := (if unsigned then 9 else 8) + (if isDec then 2 else 0)
              (0x25208C00 : UInt32) ||| (sz <<< 22) ||| (op <<< 16)
                ||| ((pg &&& 7) <<< 5) ||| xd.val.toUInt32
          | .sveIncDecPVecSat unsigned isDec bits zd pg =>
              let sz : UInt32 :=
                if bits == 16 then 1 else if bits == 32 then 2 else 3
              let op : UInt32 := (if unsigned then 9 else 8) + (if isDec then 2 else 0)
              (0x25208000 : UInt32) ||| (sz <<< 22) ||| (op <<< 16)
                ||| ((pg &&& 7) <<< 5) ||| zd.val.toUInt32
          | .sveFexpa bits zd zn =>
              (0x04A0B800 : UInt32)
                ||| (if bits == 64 then (1 : UInt32) <<< 22 else 0)
                ||| (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .sveAesRound decrypt zd zm =>
              (if decrypt then (0x4522E400 : UInt32) else 0x4522E000) |||
                (zm.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .sveAesMix inverse zd =>
              (if inverse then (0x4520E400 : UInt32) else 0x4520E000) |||
                zd.val.toUInt32
          | .sveSm4e zd zm =>
              (0x4523E000 : UInt32) ||| (zm.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .sveSm4ekey zd zn zm =>
              (0x4520F000 : UInt32) ||| (zm.val.toUInt32 <<< 16) |||
                (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .sveRax1 zd zn zm =>
              (0x4520F400 : UInt32) ||| (zm.val.toUInt32 <<< 16) |||
                (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .sveMmla kind zd zn zm =>
              let op : UInt32 :=
                match kind with
                | .smmla => 0
                | .usmmla => 2
                | .ummla => 3
              (0x45009800 : UInt32) ||| (op <<< 22) |||
                (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5) |||
                zd.val.toUInt32
          | .sveFmmla kind zda zn zm =>
              let base : UInt32 :=
                match kind with
                | .f32 => 0x64A0E400
                | .f64 => 0x64E0E400
                | .f16f32 => 0x6420E400
                | .fp8ToFp16 => 0x6460E000
                | .fp8ToFp32 => 0x6420E000
              base ||| (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5) |||
                zda.val.toUInt32
          | .sveBitperm kind bits zd zn zm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let op : UInt32 :=
                match kind with
                | .bext => 0
                | .bdep => 1
                | .bgrp => 2
              (0x4500B000 : UInt32) ||| (sz <<< 22) ||| (op <<< 10) |||
                (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5) |||
                zd.val.toUInt32
          | .sveFcadd rot270 bits pg zd zm =>
              let sz : UInt32 :=
                if bits == 16 then 1 else if bits == 32 then 2 else 3
              (0x64008000 : UInt32) ||| (sz <<< 22) |||
                (if rot270 then (1 : UInt32) <<< 16 else 0) |||
                ((pg &&& 7) <<< 10) |||
                (zm.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .sveFpDupImm predicated bits pg zd imm8 =>
              let sz : UInt32 :=
                if bits == 16 then 1 else if bits == 32 then 2 else 3
              let base : UInt32 :=
                if predicated then 0x0510C000 else 0x2539C000
              base ||| (sz <<< 22) ||| ((imm8 &&& 0xFF) <<< 5) |||
                (if predicated then ((pg &&& 7) <<< 16) else 0) |||
                zd.val.toUInt32
          | .sveAdcl subtract top bits zda zn zm =>
              (0x4500D000 : UInt32) |||
                (if bits == 64 then (1 : UInt32) <<< 22 else 0) |||
                (if subtract then (1 : UInt32) <<< 23 else 0) |||
                (if top then (1 : UInt32) <<< 10 else 0) |||
                (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5) |||
                zda.val.toUInt32
          | .sveComplexAdd saturate rot270 bits zd zm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x4500D800 : UInt32) ||| (sz <<< 22) |||
                (if saturate then (1 : UInt32) <<< 16 else 0) |||
                (if rot270 then (1 : UInt32) <<< 10 else 0) |||
                (zm.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .sveFpWideningFma bf16 top zd zn zm =>
              (0x64A08000 : UInt32) |||
                (if bf16 then (1 : UInt32) <<< 22 else 0) |||
                (if top then (1 : UInt32) <<< 10 else 0) |||
                (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5) |||
                zd.val.toUInt32
          | .sveFpWideningFms bf16 top zd zn zm =>
              (0x64A0A000 : UInt32) |||
                (if bf16 then (1 : UInt32) <<< 22 else 0) |||
                (if top then (1 : UInt32) <<< 10 else 0) |||
                (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5) |||
                zd.val.toUInt32
          | .sveBfDot op zd zn zm =>
              match op with
              | .vectors =>
                  (0x64608000 : UInt32) |||
                    (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5) |||
                    zd.val.toUInt32
              | .indexed index =>
                  (0x64604000 : UInt32) ||| ((index &&& 3) <<< 19) |||
                    ((zm.val.toUInt32 &&& 7) <<< 16) |||
                    (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .sveBfMmla zd zn zm =>
              (0x6460E400 : UInt32) |||
                (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5) |||
                zd.val.toUInt32
          | .sveBfCvt nt pg zd zn =>
              (0x648AA000 : UInt32) |||
                (if nt then (0 : UInt32) else (1 : UInt32) <<< 24) |||
                (pg <<< 10) ||| (zn.val.toUInt32 <<< 5) |||
                zd.val.toUInt32
          | .sveFcmla bits rot pg zda zn zm =>
              let sz : UInt32 :=
                if bits == 16 then 1 else if bits == 32 then 2 else 3
              (0x64000000 : UInt32) ||| (sz <<< 22) |||
                (zm.val.toUInt32 <<< 16) ||| ((rot &&& 3) <<< 13) |||
                ((pg &&& 7) <<< 10) ||| (zn.val.toUInt32 <<< 5) |||
                zda.val.toUInt32
          | .sveFpCvtNt narrowBits pg zd zn =>
              let base : UInt32 := if narrowBits == 16 then 0x6488A000 else 0x64CAA000
              base ||| (pg <<< 10) ||| (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .sveFpCvtLt wideBits pg zd zn =>
              let base : UInt32 := if wideBits == 32 then 0x6489A000 else 0x64CBA000
              base ||| (pg <<< 10) ||| (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .sveFpCvtX pg zd zn =>
              (0x650AA000 : UInt32) ||| (pg <<< 10) |||
                (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .sveComplexMla saturate bits rot zd zn zm =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x44002000 : UInt32) ||| (sz <<< 22) |||
                (if saturate then (1 : UInt32) <<< 12 else 0) |||
                ((rot &&& 3) <<< 10) |||
                (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5) |||
                zd.val.toUInt32
          | .sveMovprfx bits pg merge zd zn =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x04102000 : UInt32) ||| (sz <<< 22) ||| (zn.val.toUInt32 <<< 5)
                ||| ((pg &&& 7) <<< 10) ||| (if merge then (1 : UInt32) <<< 16 else 0)
                ||| zd.val.toUInt32
          | .smeControl start sm za =>
              (0xD503407F : UInt32)
                ||| (if start then (0x100 : UInt32) else 0)
                ||| (if sm then (0x200 : UInt32) else 0)
                ||| (if za then (0x400 : UInt32) else 0)
          | .smeZeroZa => (0xC00800FF : UInt32)
          | .smeZeroZt0 => (0xC0480001 : UInt32)
          | .smeMova toZa bits vertical tile wv imm pg z =>
              let szLog : Nat :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let sz := UInt32.ofNat szLog
              let immBits := 4 - szLog
              let immMask : UInt32 := ((1 : UInt32) <<< UInt32.ofNat immBits) - 1
              let comb : UInt32 := ((tile &&& 0xF) <<< UInt32.ofNat immBits)
                ||| (imm &&& immMask)
              let wvBits : UInt32 :=
                if wv.val >= 12 && wv.val < 16 then (wv.val - 12).toUInt32 else 0
              let common : UInt32 := (0xC0000000 : UInt32) ||| (sz <<< 22)
                ||| (if vertical then (0x8000 : UInt32) else 0)
                ||| (wvBits <<< 13) ||| ((pg &&& 7) <<< 10)
              if toZa then
                common ||| (z.val.toUInt32 <<< 5) ||| comb
              else
                common ||| (0x20000 : UInt32) ||| (comb <<< 5)
                  ||| z.val.toUInt32
          | .smeMovaz bits vertical tile wv imm z =>
              let szLog : Nat :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let sz := UInt32.ofNat szLog
              let immBits := 4 - szLog
              let immMask : UInt32 := ((1 : UInt32) <<< UInt32.ofNat immBits) - 1
              let comb : UInt32 := ((tile &&& 0xF) <<< UInt32.ofNat immBits)
                ||| (imm &&& immMask)
              let wvBits : UInt32 :=
                if wv.val >= 12 && wv.val < 16 then (wv.val - 12).toUInt32 else 0
              (0xC0000000 : UInt32) ||| (0x20000 : UInt32) ||| (sz <<< 22)
                ||| (if vertical then (0x8000 : UInt32) else 0)
                ||| (wvBits <<< 13) ||| (0x200 : UInt32)
                ||| (comb <<< 5) ||| z.val.toUInt32
          | .smeZtOp op =>
              match op with
              | .loadMem rn =>
                  (0xE11F8000 : UInt32) ||| (rn.val.toUInt32 <<< 5)
              | .storeMem rn =>
                  (0xE13F8000 : UInt32) ||| (rn.val.toUInt32 <<< 5)
              | .arrayMem isStore wv offset rn =>
                  let wvBits : UInt32 :=
                    if wv.val >= 12 && wv.val < 16 then
                      (wv.val - 12).toUInt32 <<< 13
                    else 0
                  (if isStore then (0xE1200000 : UInt32)
                   else (0xE1000000 : UInt32)) |||
                    wvBits ||| (rn.val.toUInt32 <<< 5) ||| (offset &&& 0xF)
              | .bmop isSub tile pg1 pg2 zn zm =>
                  (0x80800008 : UInt32) |||
                    (if isSub then (0x10 : UInt32) else 0) |||
                    (zm.val.toUInt32 <<< 16) ||| ((pg2 &&& 7) <<< 13) |||
                    ((pg1 &&& 7) <<< 10) ||| (zn.val.toUInt32 <<< 5) |||
                    (tile &&& 3)
              | .aes2 decrypt nreg dn zm index =>
                  let base? : Option UInt32 :=
                    if nreg == 2 then
                      some (if decrypt then 0x4523EC00 else 0x4523E800)
                    else if nreg == 4 then
                      some (if decrypt then 0x4527EC00 else 0x4527E800)
                    else none
                  match base? with
                  | none => 0
                  | some base =>
                      let align := if nreg == 2 then 2 else 4
                      if dn.val >= 32 || dn.val % align != 0 ||
                          zm.val >= 32 || index > 3 then 0
                      else
                        let dnBits : UInt32 :=
                          if nreg == 2 then
                            UInt32.ofNat (dn.val / 2) <<< 1
                          else
                            UInt32.ofNat (dn.val / 4) <<< 2
                        base ||| ((index &&& 3) <<< 19) ||| dnBits |||
                          (zm.val.toUInt32 <<< 5)
              | .sveQv kind bits pg vd zn =>
                  let base? : Option UInt32 :=
                    match kind with
                    | .add => some 0x04052000
                    | .bitAnd => some 0x041E2000
                    | .bitOr => some 0x041C2000
                    | .bitEor => some 0x041D2000
                    | .smax => some 0x040C2000
                    | .umax => some 0x040D2000
                    | .smin => some 0x040E2000
                    | .umin => some 0x040F2000
                    | .fadd => some 0x6410A000
                    | .fmaxnm => some 0x6414A000
                    | .fminnm => some 0x6415A000
                    | .fmax => some 0x6416A000
                    | .fmin => some 0x6417A000
                  match base? with
                  | none => 0
                  | some base =>
                      let isFp : Bool :=
                        match kind with
                        | .fadd | .fmax | .fmin | .fmaxnm | .fminnm => true
                        | _ => false
                      if (bits != 8 && bits != 16 && bits != 32 && bits != 64) ||
                          (isFp && bits == 8) ||
                          pg > 7 || vd.val >= 32 || zn.val >= 32 then 0
                      else
                        let sz : UInt32 :=
                          if bits == 8 then 0 else if bits == 16 then 1
                          else if bits == 32 then 2 else 3
                        base ||| (sz <<< 22) ||| ((pg &&& 7) <<< 10) |||
                          (zn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .sveDupq bits index zd zn =>
                  if (bits != 8 && bits != 16 && bits != 32 && bits != 64) ||
                      zd.val >= 32 || zn.val >= 32 then 0
                  else
                    let lsb : UInt32 :=
                      if bits == 8 then 0 else if bits == 16 then 1
                      else if bits == 32 then 2 else 3
                    let elements : UInt32 :=
                      if bits == 8 then 16 else if bits == 16 then 8
                      else if bits == 32 then 4 else 2
                    if index >= elements then 0
                    else
                      let imm5 : UInt32 :=
                        (index <<< (lsb + 1)) ||| ((1 : UInt32) <<< lsb)
                      let i1 := (imm5 >>> 4) &&& 1
                      let tsz := imm5 &&& 0xF
                      (0x05202400 : UInt32) ||| (i1 <<< 20) |||
                        (tsz <<< 16) ||| (zn.val.toUInt32 <<< 5) |||
                        zd.val.toUInt32
              | .sveExtq imm4 zdn zm =>
                  if imm4 > 15 || zdn.val >= 32 || zm.val >= 32 then 0
                  else
                    (0x05602400 : UInt32) ||| ((imm4 &&& 0xF) <<< 16) |||
                      (zm.val.toUInt32 <<< 5) ||| zdn.val.toUInt32
              | .sveQvPerm kind bits zd zn zm =>
                  let base? : Option UInt32 :=
                    match kind with
                    | .zipq1 => some 0x4400E000
                    | .zipq2 => some 0x4400E400
                    | .uzpq1 => some 0x4400E800
                    | .uzpq2 => some 0x4400EC00
                    | .tblq => some 0x4400F800
                    | .tbxq => some 0x05203400
                  match base? with
                  | none => 0
                  | some base =>
                      if (bits != 8 && bits != 16 && bits != 32 && bits != 64) ||
                          zd.val >= 32 || zn.val >= 32 || zm.val >= 32 then 0
                      else
                        let sz : UInt32 :=
                          if bits == 8 then 0 else if bits == 16 then 1
                          else if bits == 32 then 2 else 3
                        base ||| (sz <<< 22) |||
                          (zm.val.toUInt32 <<< 16) |||
                          (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
              | .sveQMemVec isStore zt zn rm pg =>
                  if pg > 7 || zt.val >= 32 || zn.val >= 32 || rm.val >= 32
                  then 0
                  else
                    let base : UInt32 :=
                      if isStore then 0xE4202000 else 0xC400A000
                    base ||| (rm.val.toUInt32 <<< 16) |||
                      ((pg &&& 7) <<< 10) ||| (zn.val.toUInt32 <<< 5) |||
                      zt.val.toUInt32
              | .sveQContigMulti isStore nreg zt rn pg isReg offset imm4 =>
                  if nreg < 2 || nreg > 4 || pg > 7 ||
                      zt.val >= 32 || rn.val >= 32 ||
                      (isReg && offset.val >= 31) || (!isReg && imm4 > 15)
                  then 0
                  else
                    let base : UInt32 :=
                      if isStore then
                        (if isReg then (0xE4200000 : UInt32) + ((nreg - 1) <<< 22)
                         else (0xE4000000 : UInt32) + ((nreg - 1) <<< 22))
                      else
                        (if isReg then (0xA4208000 : UInt32) + ((nreg - 1) <<< 23)
                         else (0xA410E000 : UInt32) + ((nreg - 1) <<< 23))
                    base |||
                      (if isReg then (offset.val.toUInt32 <<< 16)
                       else ((imm4 &&& 0xF) <<< 16)) |||
                      ((pg &&& 7) <<< 10) ||| (rn.val.toUInt32 <<< 5) |||
                      zt.val.toUInt32
              | .sveContigNtVec isStore signed esize msize zt zn rm pg =>
                  let base? : Option UInt32 :=
                    if isStore then
                      if signed then none
                      else if esize == 32 && msize == 8 then some 0xE4402000
                      else if esize == 32 && msize == 16 then some 0xE4C02000
                      else if esize == 32 && msize == 32 then some 0xE5402000
                      else if esize == 64 && msize == 64 then some 0xE5802000
                      else none
                    else if signed then
                      if esize == 32 && msize == 8 then some 0x84008000
                      else if esize == 32 && msize == 16 then some 0x84808000
                      else if esize == 64 && msize == 32 then some 0xC5008000
                      else none
                    else
                      if esize == 32 && msize == 8 then some 0x8400A000
                      else if esize == 32 && msize == 16 then some 0x8480A000
                      else if esize == 32 && msize == 32 then some 0x8500A000
                      else if esize == 64 && msize == 64 then some 0xC580C000
                      else none
                  match base? with
                  | none => 0
                  | some base =>
                      if pg > 7 || zt.val >= 32 || zn.val >= 32 ||
                          rm.val >= 32 then 0
                      else
                        base ||| (rm.val.toUInt32 <<< 16) |||
                          ((pg &&& 7) <<< 10) |||
                          (zn.val.toUInt32 <<< 5) ||| zt.val.toUInt32
              | .svePmovPred esize imm pd zn =>
                  if (esize != 8 && esize != 16 && esize != 32 &&
                        esize != 64) || pd > 15 || zn.val >= 32 then 0
                  else
                    let psize : UInt32 := esize / 8
                    if imm >= psize then 0
                    else
                      let base : UInt32 :=
                        if esize == 8 then 0x052A3800
                        else if esize == 16 then 0x052C3800
                        else if esize == 32 then 0x05683800
                        else 0x05A83800
                      let immBits : UInt32 :=
                        if esize == 64 then
                          (((imm >>> 2) &&& 1) <<< 22) |||
                            ((imm &&& 3) <<< 17)
                        else if esize == 8 then 0
                        else (imm &&& 3) <<< 17
                      base ||| immBits ||| (zn.val.toUInt32 <<< 5) ||| pd
              | .svePmovVec esize imm zd pn =>
                  if (esize != 8 && esize != 16 && esize != 32 &&
                        esize != 64) || pn > 15 || zd.val >= 32 then 0
                  else
                    let psize : UInt32 := esize / 8
                    if imm >= psize then 0
                    else
                      let base : UInt32 :=
                        if esize == 8 then 0x052B3800
                        else if esize == 16 then 0x052D3800
                        else if esize == 32 then 0x05693800
                        else 0x05A93800
                      let immBits : UInt32 :=
                        if esize == 64 then
                          (((imm >>> 2) &&& 1) <<< 22) |||
                            ((imm &&& 3) <<< 17)
                        else if esize == 8 then 0
                        else (imm &&& 3) <<< 17
                      base ||| immBits ||| (pn <<< 5) ||| zd.val.toUInt32
              | .svePsel bits imm pd pn pm wv =>
                  if (bits != 8 && bits != 16 && bits != 32 && bits != 64) ||
                      pd > 15 || pn > 15 || pm > 15 ||
                      wv.val < 12 || wv.val > 15 then 0
                  else
                    let elements : UInt32 := 128 / bits
                    if imm >= elements then 0
                    else
                      let lsb : UInt32 :=
                        if bits == 8 then 0 else if bits == 16 then 1
                        else if bits == 32 then 2 else 3
                      let imm5 : UInt32 :=
                        (imm <<< (lsb + 1)) ||| ((1 : UInt32) <<< lsb)
                      let i1 := (imm5 >>> 4) &&& 1
                      let tszh := (imm5 >>> 3) &&& 1
                      let tszl := imm5 &&& 7
                      let rv : UInt32 := UInt32.ofNat (wv.val - 12)
                      (0x25204000 : UInt32) ||| (i1 <<< 23) |||
                        (tszh <<< 22) ||| (tszl <<< 18) ||| (rv <<< 16) |||
                        (pn <<< 10) ||| (pm <<< 5) ||| pd
              | .sveRevd zeroing pg zd zn =>
                  if pg > 7 || zd.val >= 32 || zn.val >= 32 then 0
                  else
                    let base : UInt32 :=
                      if zeroing then 0x052EA000 else 0x052E8000
                    base ||| ((pg &&& 7) <<< 10) |||
                      (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
              | .svePfirst pg pdn =>
                  if pg > 15 || pdn > 15 then 0
                  else (0x2558C000 : UInt32) |||
                    ((pg &&& 0xF) <<< 5) ||| (pdn &&& 0xF)
              | .svePnext bits pv pdn =>
                  if (bits != 8 && bits != 16 && bits != 32 && bits != 64) ||
                      pv > 15 || pdn > 15 then 0
                  else
                    let sz : UInt32 :=
                      if bits == 8 then 0 else if bits == 16 then 1
                      else if bits == 32 then 2 else 3
                    (0x2519C400 : UInt32) ||| (sz <<< 22) |||
                      ((pv &&& 0xF) <<< 5) ||| (pdn &&& 0xF)
              | .sveCtermeq bits rn rm =>
                  if (bits != 32 && bits != 64) ||
                      rn.val >= 32 || rm.val >= 32 then 0
                  else
                    let szBit : UInt32 := if bits == 64 then 1 else 0
                    (0x25A02000 : UInt32) ||| (szBit <<< 22) |||
                      (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5)
              | .sveWhileMem isRead bits pd rn rm =>
                  if (bits != 8 && bits != 16 && bits != 32 && bits != 64) ||
                      pd > 15 || rn.val >= 32 || rm.val >= 32 then 0
                  else
                    let sz : UInt32 :=
                      if bits == 8 then 0 else if bits == 16 then 1
                      else if bits == 32 then 2 else 3
                    let base : UInt32 :=
                      if isRead then 0x25203010 else 0x25203000
                    base ||| (sz <<< 22) |||
                      (rm.val.toUInt32 <<< 16) |||
                      (rn.val.toUInt32 <<< 5) ||| (pd &&& 0xF)
              | .sveClamp3 kind bits zd zn zm =>
                  let base : UInt32 :=
                    match kind with
                    | .fclamp | .bfclamp => 0x64202400
                    | .sclamp => 0x4400C000
                    | .uclamp => 0x4400C400
                  if (bits != 8 && bits != 16 && bits != 32 && bits != 64) ||
                      (kind == .fclamp && bits == 8) ||
                      (kind == .bfclamp && bits != 16) ||
                      zd.val >= 32 || zn.val >= 32 || zm.val >= 32 then 0
                  else
                    let sz : UInt32 :=
                      if kind == .bfclamp then 0
                      else if bits == 8 then 0 else if bits == 16 then 1
                      else if bits == 32 then 2 else 3
                    base ||| (sz <<< 22) |||
                      (zm.val.toUInt32 <<< 16) |||
                      (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
              | .sveFamaxMin isMax bits pg zdn zm =>
                  if (bits != 16 && bits != 32 && bits != 64) ||
                      pg > 7 || zdn.val >= 32 || zm.val >= 32 then 0
                  else
                    let sz : UInt32 :=
                      if bits == 16 then 1 else if bits == 32 then 2 else 3
                    let base : UInt32 :=
                      if isMax then 0x650E8000 else 0x650F8000
                    base ||| (sz <<< 22) ||| ((pg &&& 7) <<< 10) |||
                      (zm.val.toUInt32 <<< 5) ||| zdn.val.toUInt32
              | .vAesRound decrypt vd vn =>
                  if vd.val >= 32 || vn.val >= 32 then 0
                  else
                    let base : UInt32 :=
                      if decrypt then 0x4E285800 else 0x4E284800
                    base ||| (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vAesMix inverse vd vn =>
                  if vd.val >= 32 || vn.val >= 32 then 0
                  else
                    let base : UInt32 :=
                      if inverse then 0x4E287800 else 0x4E286800
                    base ||| (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vSm4e vd vn =>
                  if vd.val >= 32 || vn.val >= 32 then 0
                  else
                    (0xCEC08400 : UInt32) |||
                      (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vSm4ekey zd vn vm =>
                  if zd.val >= 32 || vn.val >= 32 || vm.val >= 32 then 0
                  else
                    (0xCE60C800 : UInt32) |||
                      (vm.val.toUInt32 <<< 16) |||
                      (vn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
              | .vPmull q wide vd vn vm =>
                  if vd.val >= 32 || vn.val >= 32 || vm.val >= 32 then 0
                  else
                    (0x0E20E000 : UInt32) |||
                      (if q then (1 : UInt32) <<< 30 else 0) |||
                      (if wide then (3 : UInt32) <<< 22 else 0) |||
                      (vm.val.toUInt32 <<< 16) |||
                      (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vSha1Round kind qd sn vm =>
                  if qd.val >= 32 || sn.val >= 32 || vm.val >= 32 then 0
                  else
                    let base : UInt32 :=
                      match kind with
                      | .sha1c => 0x5E000000
                      | .sha1p => 0x5E001000
                      | .sha1m => 0x5E002000
                    base ||| (vm.val.toUInt32 <<< 16) |||
                      (sn.val.toUInt32 <<< 5) ||| qd.val.toUInt32
              | .vSha1H sd sn =>
                  if sd.val >= 32 || sn.val >= 32 then 0
                  else (0x5E280800 : UInt32) |||
                    (sn.val.toUInt32 <<< 5) ||| sd.val.toUInt32
              | .vSha1Su0 vd vn vm =>
                  if vd.val >= 32 || vn.val >= 32 || vm.val >= 32 then 0
                  else (0x5E003000 : UInt32) |||
                    (vm.val.toUInt32 <<< 16) |||
                    (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vSha1Su1 vd vn =>
                  if vd.val >= 32 || vn.val >= 32 then 0
                  else (0x5E281800 : UInt32) |||
                    (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vSha256Hash isH2 qd qn vm =>
                  if qd.val >= 32 || qn.val >= 32 || vm.val >= 32 then 0
                  else
                    let base : UInt32 :=
                      if isH2 then 0x5E005000 else 0x5E004000
                    base ||| (vm.val.toUInt32 <<< 16) |||
                      (qn.val.toUInt32 <<< 5) ||| qd.val.toUInt32
              | .vSha256Su0 vd vn =>
                  if vd.val >= 32 || vn.val >= 32 then 0
                  else (0x5E282800 : UInt32) |||
                    (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vSha256Su1 vd vn vm =>
                  if vd.val >= 32 || vn.val >= 32 || vm.val >= 32 then 0
                  else (0x5E006000 : UInt32) |||
                    (vm.val.toUInt32 <<< 16) |||
                    (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vSm3Ss1 vd vn vm va =>
                  if vd.val >= 32 || vn.val >= 32 || vm.val >= 32 ||
                      va.val >= 32 then 0
                  else (0xCE400000 : UInt32) |||
                    (vm.val.toUInt32 <<< 16) |||
                    (va.val.toUInt32 <<< 10) |||
                    (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vSm3Tt kind imm2 vd vn vm =>
                  if imm2 > 3 || vd.val >= 32 || vn.val >= 32 ||
                      vm.val >= 32 then 0
                  else
                    let base : UInt32 :=
                      match kind with
                      | .tt1a => 0xCE408000
                      | .tt1b => 0xCE408400
                      | .tt2a => 0xCE408800
                      | .tt2b => 0xCE408C00
                    base ||| (vm.val.toUInt32 <<< 16) |||
                      ((imm2 &&& 3) <<< 12) |||
                      (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vSm3PartW isPart2 vd vn vm =>
                  if vd.val >= 32 || vn.val >= 32 || vm.val >= 32 then 0
                  else
                    let base : UInt32 :=
                      if isPart2 then 0xCE60C400 else 0xCE60C000
                    base ||| (vm.val.toUInt32 <<< 16) |||
                      (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vSha512H isH2 qd qn vm =>
                  if qd.val >= 32 || qn.val >= 32 || vm.val >= 32 then 0
                  else
                    let base : UInt32 :=
                      if isH2 then 0xCE608400 else 0xCE608000
                    base ||| (vm.val.toUInt32 <<< 16) |||
                      (qn.val.toUInt32 <<< 5) ||| qd.val.toUInt32
              | .vSha512Su0 vd vn =>
                  if vd.val >= 32 || vn.val >= 32 then 0
                  else (0xCEC08000 : UInt32) |||
                    (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vSha512Su1 vd vn vm =>
                  if vd.val >= 32 || vn.val >= 32 || vm.val >= 32 then 0
                  else (0xCE608800 : UInt32) |||
                    (vm.val.toUInt32 <<< 16) |||
                    (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vEor3 vd vn vm va =>
                  if vd.val >= 32 || vn.val >= 32 || vm.val >= 32 ||
                      va.val >= 32 then 0
                  else (0xCE000000 : UInt32) |||
                    (vm.val.toUInt32 <<< 16) |||
                    (va.val.toUInt32 <<< 10) |||
                    (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vBcax vd vn vm va =>
                  if vd.val >= 32 || vn.val >= 32 || vm.val >= 32 ||
                      va.val >= 32 then 0
                  else (0xCE200000 : UInt32) |||
                    (vm.val.toUInt32 <<< 16) |||
                    (va.val.toUInt32 <<< 10) |||
                    (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vRax1 vd vn vm =>
                  if vd.val >= 32 || vn.val >= 32 || vm.val >= 32 then 0
                  else (0xCE608C00 : UInt32) |||
                    (vm.val.toUInt32 <<< 16) |||
                    (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vXar imm6 vd vn vm =>
                  if imm6 > 63 || vd.val >= 32 || vn.val >= 32 ||
                      vm.val >= 32 then 0
                  else (0xCE800000 : UInt32) |||
                    ((imm6 &&& 0x3F) <<< 10) |||
                    (vm.val.toUInt32 <<< 16) |||
                    (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vTbl isTbx q numTables rd rn rm =>
                  if numTables < 1 || numTables > 4 ||
                      rd.val >= 32 || rn.val >= 32 || rm.val >= 32 then 0
                  else (0x0E000000 : UInt32) |||
                    (if q then (1 : UInt32) <<< 30 else 0) |||
                    (rm.val.toUInt32 <<< 16) |||
                    ((numTables - 1) <<< 13) |||
                    (if isTbx then (1 : UInt32) <<< 12 else 0) |||
                    (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
              | .vSqdmulh kind bits q vd vn vm =>
                  if (bits != 16 && bits != 32) ||
                      vd.val >= 32 || vn.val >= 32 || vm.val >= 32 then 0
                  else
                    let base : UInt32 :=
                      match kind with
                      | .sqdmulh => 0x0E20B400
                      | .sqrdmulh => 0x2E20B400
                      | .sqrdmlah => 0x2E008400
                      | .sqrdmlsh => 0x2E008C00
                    let sizeBits : UInt32 :=
                      if bits == 16 then ((1 : UInt32) <<< 22)
                      else ((2 : UInt32) <<< 22)
                    base ||| (if q then ((1 : UInt32) <<< 30) else 0) |||
                      sizeBits ||| (vm.val.toUInt32 <<< 16) |||
                      (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vSqdmull kind isHigh srcBits vd vn vm =>
                  if (srcBits != 16 && srcBits != 32) ||
                      vd.val >= 32 || vn.val >= 32 || vm.val >= 32 then 0
                  else
                    let base : UInt32 :=
                      match kind with
                      | .sqdmull => 0x0E20D000
                      | .sqdmlal => 0x0E209000
                      | .sqdmlsl => 0x0E20B000
                    let sizeBits : UInt32 :=
                      if srcBits == 16 then ((1 : UInt32) <<< 22)
                      else ((2 : UInt32) <<< 22)
                    base ||| (if isHigh then ((1 : UInt32) <<< 30) else 0) |||
                      sizeBits ||| (vm.val.toUInt32 <<< 16) |||
                      (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vFmlal isSub isUpper q vd vn vm =>
                  if vd.val >= 32 || vn.val >= 32 || vm.val >= 32 then 0
                  else
                    let base : UInt32 :=
                      match isSub, isUpper with
                      | false, false => 0x0E20EC00
                      | false, true => 0x2E20CC00
                      | true, false => 0x0EA0EC00
                      | true, true => 0x2EA0CC00
                    base ||| (if q then ((1 : UInt32) <<< 30) else 0) |||
                      (vm.val.toUInt32 <<< 16) |||
                      (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vMmla kind vd vn vm =>
                  if vd.val >= 32 || vn.val >= 32 || vm.val >= 32 then 0
                  else
                    let base : UInt32 :=
                      match kind with
                      | .smmla => 0x4E80A400
                      | .ummla => 0x6E80A400
                      | .usmmla => 0x4E80AC00
                    base ||| (vm.val.toUInt32 <<< 16) |||
                      (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vFcadd rot270 bits q vd vn vm =>
                  if (bits != 16 && bits != 32 && bits != 64) ||
                      (bits == 64 && !q) ||
                      vd.val >= 32 || vn.val >= 32 || vm.val >= 32 then 0
                  else
                    let sizeBits : UInt32 :=
                      if bits == 16 then ((1 : UInt32) <<< 22)
                      else if bits == 32 then ((2 : UInt32) <<< 22)
                      else ((3 : UInt32) <<< 22)
                    (0x2E00E400 : UInt32) |||
                      (if q then ((1 : UInt32) <<< 30) else 0) |||
                      sizeBits |||
                      (if rot270 then ((1 : UInt32) <<< 12) else 0) |||
                      (vm.val.toUInt32 <<< 16) |||
                      (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vFcmla bits q rot vd vn vm =>
                  if (bits != 16 && bits != 32) || rot > 3 ||
                      vd.val >= 32 || vn.val >= 32 || vm.val >= 32 then 0
                  else
                    let sizeBits : UInt32 :=
                      if bits == 16 then ((1 : UInt32) <<< 22)
                      else ((2 : UInt32) <<< 22)
                    (0x2E00C400 : UInt32) |||
                      (if q then ((1 : UInt32) <<< 30) else 0) |||
                      sizeBits |||
                      ((rot &&& 1) <<< 11) |||
                      (((rot >>> 1) &&& 1) <<< 12) |||
                      (vm.val.toUInt32 <<< 16) |||
                      (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vBfDot indexed q index vd vn vm =>
                  if vd.val >= 32 || vn.val >= 32 || vm.val >= 32 then 0
                  else if indexed then
                    if index > 3 then 0
                    else
                      (0x0F40F000 : UInt32) |||
                        (if q then ((1 : UInt32) <<< 30) else 0) |||
                        ((index &&& 1) <<< 21) |||
                        (((index >>> 1) &&& 1) <<< 11) |||
                        (vm.val.toUInt32 <<< 16) |||
                        (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
                  else
                    (0x2E40FC00 : UInt32) |||
                      (if q then ((1 : UInt32) <<< 30) else 0) |||
                      (vm.val.toUInt32 <<< 16) |||
                      (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vBfMmla vd vn vm =>
                  if vd.val >= 32 || vn.val >= 32 || vm.val >= 32 then 0
                  else (0x6E40EC00 : UInt32) |||
                    (vm.val.toUInt32 <<< 16) |||
                    (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vBfCvtScalar hd sn =>
                  if hd.val >= 32 || sn.val >= 32 then 0
                  else (0x1E634000 : UInt32) |||
                    (sn.val.toUInt32 <<< 5) ||| hd.val.toUInt32
              | .vBfCvtN isN2 vd vn =>
                  if vd.val >= 32 || vn.val >= 32 then 0
                  else (0x0EA16800 : UInt32) |||
                    (if isN2 then ((1 : UInt32) <<< 30) else 0) |||
                    (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vFcmlaIdx bits q index rot vd vn vm =>
                  let maxIdx : UInt32 :=
                    if q && bits == 16 then 4 else 2
                  if (bits != 16 && bits != 32) || rot > 3 ||
                      (bits == 32 && !q) || index >= maxIdx ||
                      vd.val >= 32 || vn.val >= 32 || vm.val >= 32 then 0
                  else
                    let sizeBits : UInt32 :=
                      if bits == 16 then ((1 : UInt32) <<< 22)
                      else ((2 : UInt32) <<< 22)
                    let idxBits : UInt32 :=
                      if bits == 32 then ((index &&& 1) <<< 11)
                      else ((index &&& 1) <<< 21) |||
                        (((index >>> 1) &&& 1) <<< 11)
                    (0x2F001000 : UInt32) |||
                      (if q then ((1 : UInt32) <<< 30) else 0) |||
                      sizeBits ||| idxBits |||
                      ((rot &&& 3) <<< 13) |||
                      (vm.val.toUInt32 <<< 16) |||
                      (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vFpByElem kind bits q index vd vn vm =>
                  let maxIdx : UInt32 :=
                    if bits == 16 then 8 else if bits == 32 then 4 else 2
                  if (bits != 16 && bits != 32 && bits != 64) ||
                      index >= maxIdx || (bits == 16 && vm.val >= 16) ||
                      (bits == 64 && !q) ||
                      vd.val >= 32 || vn.val >= 32 || vm.val >= 32 then 0
                  else
                    let sizeBits : UInt32 :=
                      if bits == 16 then (0 : UInt32)
                      else if bits == 32 then ((2 : UInt32) <<< 22)
                      else ((3 : UInt32) <<< 22)
                    let opBits : UInt32 :=
                      match kind with
                      | .fmla => 0
                      | .fmls => ((1 : UInt32) <<< 14)
                      | .fmul => ((2 : UInt32) <<< 14)
                      | .fmulx => ((2 : UInt32) <<< 14)
                    let extra : UInt32 :=
                      if kind == .fmulx then ((1 : UInt32) <<< 29) else 0
                    let idxBits : UInt32 :=
                      if bits == 16 then
                        ((index &&& 1) <<< 20) |||
                        (((index >>> 1) &&& 1) <<< 21) |||
                        (((index >>> 2) &&& 1) <<< 11)
                      else if bits == 32 then
                        ((index &&& 1) <<< 21) |||
                        (((index >>> 1) &&& 1) <<< 11)
                      else ((index &&& 1) <<< 11)
                    (0x0F001000 : UInt32) ||| extra |||
                      (if q then ((1 : UInt32) <<< 30) else 0) |||
                      sizeBits ||| opBits ||| idxBits |||
                      (vm.val.toUInt32 <<< 16) |||
                      (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vFpScalarH op rd rn rm ra =>
                  if rd.val >= 32 || rn.val >= 32 || rm.val >= 32 ||
                      ra.val >= 32 then 0
                  else
                    let base : UInt32 :=
                      match op with
                      | .fadd => 0x1EE02800
                      | .fsub => 0x1EE03800
                      | .fmul => 0x1EE00800
                      | .fdiv => 0x1EE01800
                      | .fmax => 0x1EE04800
                      | .fmin => 0x1EE05800
                      | .fmaxnm => 0x1EE06800
                      | .fminnm => 0x1EE07800
                      | .fabs => 0x1EE0C000
                      | .fneg => 0x1EE14000
                      | .fsqrt => 0x1EE1C000
                      | .fmadd => 0x1FC00000
                      | .fmsub => 0x1FC08000
                      | .fnmadd => 0x1FE00000
                      | .fnmsub => 0x1FE08000
                    let r := rn.val.toUInt32 <<< 5 ||| rd.val.toUInt32
                    match op with
                    | .fadd | .fsub | .fmul | .fdiv
                    | .fmax | .fmin | .fmaxnm | .fminnm =>
                        base ||| (rm.val.toUInt32 <<< 16) ||| r
                    | .fabs | .fneg | .fsqrt => base ||| r
                    | .fmadd | .fmsub | .fnmadd | .fnmsub =>
                        base ||| (rm.val.toUInt32 <<< 16) |||
                          (ra.val.toUInt32 <<< 10) ||| r
              | .vFpScalarHCompare isZero raising rn rm =>
                  if rn.val >= 32 || rm.val >= 32 then 0
                  else
                    let base : UInt32 :=
                      (if isZero then (0x1EE02008 : UInt32) else 0x1EE02000) |||
                      (if raising then ((1 : UInt32) <<< 4) else 0)
                    if isZero then base ||| (rn.val.toUInt32 <<< 5)
                    else base ||| (rm.val.toUInt32 <<< 16) |||
                      (rn.val.toUInt32 <<< 5)
              | .vFpScalarHRint mode rd rn =>
                  if rd.val >= 32 || rn.val >= 32 then 0
                  else
                    let base : UInt32 :=
                      match mode with
                      | .n => 0x1EE44000
                      | .p => 0x1EE4C000
                      | .m => 0x1EE54000
                      | .z => 0x1EE5C000
                      | .a => 0x1EE64000
                      | .x => 0x1EE74000
                      | .i => 0x1EE7C000
                    base ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
              | .vFpScalarHMove rd rn =>
                  if rd.val >= 32 || rn.val >= 32 then 0
                  else (0x1EE04000 : UInt32) |||
                    (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
              | .vFpScalarHCvt kind rd rn =>
                  if rd.val >= 32 || rn.val >= 32 then 0
                  else
                    let base : UInt32 :=
                      match kind with
                      | .hFromS => 0x1E23C000
                      | .hFromD => 0x1E63C000
                      | .sFromH => 0x1EE24000
                      | .dFromH => 0x1EE2C000
                    base ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
              | .vFpScalarHIntCvt kind rd rn =>
                  if rd.val >= 32 || rn.val >= 32 then 0
                  else
                    let base : UInt32 :=
                      match kind with
                      | .scvtfW => 0x1EE20000
                      | .scvtfX => 0x9EE20000
                      | .ucvtfW => 0x1EE30000
                      | .ucvtfX => 0x9EE30000
                      | .fcvtzsW => 0x1EF80000
                      | .fcvtzsX => 0x9EF80000
                      | .fcvtzuW => 0x1EF90000
                      | .fcvtzuX => 0x9EF90000
                    base ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
              | .vFpScalarHRoundCvt mode is64 rd rn =>
                  if rd.val >= 32 || rn.val >= 32 then 0
                  else
                    let base : UInt32 :=
                      match mode with
                      | .ns => 0x1EE00000
                      | .nu => 0x1EE10000
                      | .as => 0x1EE40000
                      | .au => 0x1EE50000
                      | .ps => 0x1EE80000
                      | .pu => 0x1EE90000
                      | .ms => 0x1EF00000
                      | .mu => 0x1EF10000
                    (base ||| (if is64 then ((1 : UInt32) <<< 31) else 0)) |||
                      (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
              | .vFpScalarHIntRound mode rd rn =>
                  if rd.val >= 32 || rn.val >= 32 then 0
                  else
                    let base : UInt32 :=
                      match mode with
                      | .ns => 0x5E79A800
                      | .nu => 0x7E79A800
                      | .ps => 0x5EF9A800
                      | .pu => 0x7EF9A800
                      | .ms => 0x5E79B800
                      | .mu => 0x7E79B800
                      | .as => 0x5E79C800
                      | .au => 0x7E79C800
                    base ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
              | .vFpScalarHFmovImm imm8 rd =>
                  if rd.val >= 32 then 0
                  else (0x1EE01000 : UInt32) |||
                    ((imm8 &&& 0xFF) <<< 13) ||| rd.val.toUInt32
              | .vFpScalarHFcsel rd rn rm cond =>
                  if rd.val >= 32 || rn.val >= 32 || rm.val >= 32 then 0
                  else (0x1EE00C00 : UInt32) |||
                    (rm.val.toUInt32 <<< 16) |||
                    (condBits cond <<< 12) |||
                    (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
              | .prefetchImm prfop rn imm12 =>
                  (0xF9800000 : UInt32) ||| ((imm12 &&& 0xFFF) <<< 10)
                    ||| (rn.val.toUInt32 <<< 5) ||| (prfop &&& 0x1F)
              | .prefetchUnscaled prfop rn imm9 =>
                  (0xF8800000 : UInt32) ||| ((imm9 &&& 0x1FF) <<< 12)
                    ||| (rn.val.toUInt32 <<< 5) ||| (prfop &&& 0x1F)
              | .prefetchReg prfop rn rm option scaled =>
                  (0xF8A00800 : UInt32) ||| (rm.val.toUInt32 <<< 16)
                    ||| ((option &&& 7) <<< 13)
                    ||| (if scaled then (1 : UInt32) <<< 12 else 0)
                    ||| (rn.val.toUInt32 <<< 5) ||| (prfop &&& 0x1F)
              | .prefetchLiteral prfop imm19 =>
                  (0xD8000000 : UInt32) ||| ((imm19 &&& 0x7FFFF) <<< 5)
                    ||| (prfop &&& 0x1F)
              | .ldrLiteralFp bits rt imm19 =>
                  let base : UInt32 :=
                    if bits == 32 then 0x1C000000
                    else if bits == 64 then 0x5C000000
                    else 0x9C000000
                  base ||| ((imm19 &&& 0x7FFFF) <<< 5) ||| rt.val.toUInt32
              | .ldrLiteralSw rt imm19 =>
                  (0x98000000 : UInt32) ||| ((imm19 &&& 0x7FFFF) <<< 5)
                    ||| rt.val.toUInt32
              | .vFpRecpH isSqrt q scalar vd vn =>
                  (if isSqrt then (0x2EF9D800 : UInt32) else 0x0EF9D800) |||
                    (if q then (0x40000000 : UInt32) else 0) |||
                    (if scalar then (0x10000000 : UInt32) else 0) |||
                    (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vFpRecpSD isSqrt sizeD q scalar vd vn =>
                  let base : UInt32 :=
                    if sizeD then 0x0EE1D800 else 0x0EA1D800
                  base |||
                    (if isSqrt then (0x20000000 : UInt32) else 0) |||
                    (if q then (0x40000000 : UInt32) else 0) |||
                    (if scalar then (0x10000000 : UInt32) else 0) |||
                    (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vFpHWiden isHigh vd vn =>
                  (if isHigh then (0x4E217800 : UInt32) else 0x0E217800) |||
                    (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vFpHNarrow isHigh vd vn =>
                  (if isHigh then (0x4E216800 : UInt32) else 0x0E216800) |||
                    (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vSatNarrow kind high destBits vd vn =>
                  let base : UInt32 :=
                    match kind with
                    | .sqxtn => 0x0E214800
                    | .uqxtn => 0x2E214800
                    | .sqxtun => 0x2E212800
                  let sz : UInt32 :=
                    if destBits == 8 then 0
                    else if destBits == 16 then 1 else 2
                  base ||| (if high then (0x40000000 : UInt32) else 0) |||
                    (sz <<< 22) ||| (vn.val.toUInt32 <<< 5) |||
                    vd.val.toUInt32
              | .vSatUnary kind size vd vn =>
                  let base : UInt32 :=
                    match kind with
                    | .sqabs => 0x0E207800
                    | .sqneg => 0x2E207800
                    | .suqadd => 0x0E203800
                    | .usqadd => 0x2E203800
                    | .cls => 0x0E204800
                    | .clz => 0x2E204800
                  base ||| vecSizeQBit size ||| (vecSizeField size <<< 22) |||
                    (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vAddhn subtract round high destBits vd vn vm =>
                  let base : UInt32 :=
                    match subtract, round with
                    | false, false => 0x0E204000
                    | true, false => 0x0E206000
                    | false, true => 0x2E204000
                    | true, true => 0x2E206000
                  let sz : UInt32 :=
                    if destBits == 8 then 0
                    else if destBits == 16 then 1 else 2
                  base ||| (if high then (0x40000000 : UInt32) else 0) |||
                    (sz <<< 22) ||| (vm.val.toUInt32 <<< 16) |||
                    (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vAddWide isUnsigned subtract high srcBits vd vn vm =>
                  if (srcBits != 8 && srcBits != 16 && srcBits != 32) ||
                      vd.val >= 32 || vn.val >= 32 || vm.val >= 32 then 0
                  else
                    let base : UInt32 :=
                      match isUnsigned, subtract with
                      | false, false => 0x0E201000
                      | true, false => 0x2E201000
                      | false, true => 0x0E203000
                      | true, true => 0x2E203000
                    let sz : UInt32 :=
                      if srcBits == 8 then 0
                      else if srcBits == 16 then 1 else 2
                    base ||| (if high then (0x40000000 : UInt32) else 0) |||
                      (sz <<< 22) ||| (vm.val.toUInt32 <<< 16) |||
                      (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vMulLong isUnsigned isSub isHigh srcBits vd vn vm =>
                  if (srcBits != 8 && srcBits != 16 && srcBits != 32) ||
                      vd.val >= 32 || vn.val >= 32 || vm.val >= 32 then 0
                  else
                    let base : UInt32 :=
                      match isUnsigned, isSub with
                      | false, false => 0x0E208000
                      | true, false => 0x2E208000
                      | false, true => 0x0E20A000
                      | true, true => 0x2E20A000
                    let sz : UInt32 :=
                      if srcBits == 8 then 0
                      else if srcBits == 16 then 1 else 2
                    base ||| (if isHigh then (0x40000000 : UInt32) else 0) |||
                      (sz <<< 22) ||| (vm.val.toUInt32 <<< 16) |||
                      (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vSqdmulhIdx kind bits q index vd vn vm =>
                  if (bits != 16 && bits != 32) || vd.val >= 32 ||
                      vn.val >= 32 then 0
                  else
                    let base : UInt32 :=
                      match kind with
                      | .sqdmulh => 0x0F00C000
                      | .sqrdmulh => 0x0F00D000
                      | .sqrdmlah => 0x2F00D000
                      | .sqrdmlsh => 0x2F00F000
                    let sz : UInt32 := if bits == 16 then 1 else 2
                    let qbit : UInt32 := if q then 0x40000000 else 0
                    if bits == 16 then
                      if index >= 8 || vm.val >= 16 then 0
                      else
                        base ||| qbit ||| (sz <<< 22) |||
                        ((index &&& 1) <<< 20) |||
                        (((index >>> 1) &&& 1) <<< 21) |||
                        (((index >>> 2) &&& 1) <<< 11) |||
                        (vm.val.toUInt32 <<< 16) |||
                        (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
                    else
                      if index >= 4 then 0
                      else
                        base ||| qbit ||| (sz <<< 22) |||
                        ((index &&& 1) <<< 21) |||
                        (((index >>> 1) &&& 1) <<< 11) |||
                        (vm.val.toUInt32 <<< 16) |||
                        (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vIntByElem kind bits q index vd vn vm =>
                  if (bits != 16 && bits != 32) || vd.val >= 32 ||
                      vn.val >= 32 then 0
                  else
                    let base : UInt32 :=
                      match kind with
                      | .mul => 0x0F008000
                      | .mla => 0x2F000000
                      | .mls => 0x2F004000
                    let sz : UInt32 := if bits == 16 then 1 else 2
                    let qbit : UInt32 := if q then 0x40000000 else 0
                    if bits == 16 then
                      if index >= 8 || vm.val >= 16 then 0
                      else
                        base ||| qbit ||| (sz <<< 22) |||
                        ((index &&& 1) <<< 20) |||
                        (((index >>> 1) &&& 1) <<< 21) |||
                        (((index >>> 2) &&& 1) <<< 11) |||
                        (vm.val.toUInt32 <<< 16) |||
                        (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
                    else
                      if index >= 4 then 0
                      else
                        base ||| qbit ||| (sz <<< 22) |||
                        ((index &&& 1) <<< 21) |||
                        (((index >>> 1) &&& 1) <<< 11) |||
                        (vm.val.toUInt32 <<< 16) |||
                        (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vShiftVecRound unsigned size rd rn rm =>
                  let sizeField : UInt32 :=
                    match size with
                    | .b8 | .b16 => 0
                    | .h4 | .h8 => 1
                    | .s2 | .s4 => 2
                    | .d2 => 3
                  (0x0E205400 : UInt32)
                    ||| (if unsigned then (0x20000000 : UInt32) else 0)
                    ||| (if vecSizeIsQ size then (0x40000000 : UInt32) else 0)
                    ||| (sizeField <<< 22) ||| (rm.val.toUInt32 <<< 16)
                    ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
              | .vAddLong isUnsigned subtract high srcBits vd vn vm =>
                  if (srcBits != 8 && srcBits != 16 && srcBits != 32) ||
                      vd.val >= 32 || vn.val >= 32 || vm.val >= 32 then 0
                  else
                    let base : UInt32 :=
                      match isUnsigned, subtract with
                      | false, false => 0x0E200000
                      | true, false => 0x2E200000
                      | false, true => 0x0E202000
                      | true, true => 0x2E202000
                    let sz : UInt32 :=
                      if srcBits == 8 then 0
                      else if srcBits == 16 then 1 else 2
                    base ||| (if high then (0x40000000 : UInt32) else 0) |||
                      (sz <<< 22) ||| (vm.val.toUInt32 <<< 16) |||
                      (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vAbsDiffLong isUnsigned accumulate high srcBits vd vn vm =>
                  if (srcBits != 8 && srcBits != 16 && srcBits != 32) ||
                      vd.val >= 32 || vn.val >= 32 || vm.val >= 32 then 0
                  else
                    let base : UInt32 :=
                      match isUnsigned, accumulate with
                      | false, false => 0x0E207000
                      | true, false => 0x2E207000
                      | false, true => 0x0E205000
                      | true, true => 0x2E205000
                    let sz : UInt32 :=
                      if srcBits == 8 then 0
                      else if srcBits == 16 then 1 else 2
                    base ||| (if high then (0x40000000 : UInt32) else 0) |||
                      (sz <<< 22) ||| (vm.val.toUInt32 <<< 16) |||
                      (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vAba isUnsigned size vd vn vm =>
                  (0x0E207C00 : UInt32) |||
                    (if isUnsigned then (0x20000000 : UInt32) else 0) |||
                    vecSizeQBit size ||| (vecSizeField size <<< 22) |||
                    (vm.val.toUInt32 <<< 16) ||| (vn.val.toUInt32 <<< 5) |||
                    vd.val.toUInt32
              | .vShiftSat isUnsigned isRounding size vd vn vm =>
                  let base : UInt32 :=
                    if isRounding then 0x0E205C00 else 0x0E204C00
                  base ||| (if isUnsigned then (0x20000000 : UInt32) else 0) |||
                    vecSizeQBit size ||| (vecSizeField size <<< 22) |||
                    (vm.val.toUInt32 <<< 16) ||| (vn.val.toUInt32 <<< 5) |||
                    vd.val.toUInt32
              | .vFpScalarHIntLane isUnsigned isToFloat rd rn =>
                  if rd.val >= 32 || rn.val >= 32 then 0
                  else
                    let base : UInt32 :=
                      match isToFloat, isUnsigned with
                      | true, false => 0x5E79D800
                      | true, true => 0x7E79D800
                      | false, false => 0x5EF9B800
                      | false, true => 0x7EF9B800
                    base ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
              | .vFpScalarHRecpx rd rn =>
                  if rd.val >= 32 || rn.val >= 32 then 0
                  else (0x5EF9F800 : UInt32) |||
                    (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
              | .vScalarSqdmulh rounding bits hd sn sm =>
                  if (bits != 16 && bits != 32) ||
                      hd.val >= 32 || sn.val >= 32 || sm.val >= 32 then 0
                  else
                    let base : UInt32 :=
                      if bits == 16 then 0x5E60B400 else 0x5EA0B400
                    base ||| (if rounding then (0x20000000 : UInt32) else 0) |||
                      (sm.val.toUInt32 <<< 16) ||| (sn.val.toUInt32 <<< 5) |||
                      hd.val.toUInt32
              | .vNarrowShift kind high destBits shift vd vn =>
                  let base : UInt32 :=
                    match kind with
                    | .sqshrn => 0x0F009400
                    | .uqshrn => 0x2F009400
                    | .sqrshrn => 0x0F009C00
                    | .uqrshrn => 0x2F009C00
                    | .sqshrun => 0x2F008400
                    | .sqrshrun => 0x2F008C00
                    | .shrn => 0x0F008400
                    | .rshrn => 0x0F008C00
                  let esz := destBits.toNat
                  let imm7 := 2 * esz - shift.toNat
                  base ||| (if high then (0x40000000 : UInt32) else 0) |||
                    (UInt32.ofNat (imm7 &&& 0x7F) <<< 16) |||
                    (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vFpPair op size vd vn vm =>
                  let base : UInt32 :=
                    match op, size with
                    | .fmax, .h4 | .fmax, .h8 => 0x2E403400
                    | .fmin, .h4 | .fmin, .h8 => 0x2EC03400
                    | .fmaxnm, .h4 | .fmaxnm, .h8 => 0x2E400400
                    | .fminnm, .h4 | .fminnm, .h8 => 0x2EC00400
                    | .fmax, .s2 | .fmax, .s4 => 0x2E20F400
                    | .fmin, .s2 | .fmin, .s4 => 0x2EA0F400
                    | .fmaxnm, .s2 | .fmaxnm, .s4 => 0x2E20C400
                    | .fminnm, .s2 | .fminnm, .s4 => 0x2EA0C400
                    | .fmax, .d2 => 0x2E60F400
                    | .fmin, .d2 => 0x2EE0F400
                    | .fmaxnm, .d2 => 0x2E60C400
                    | .fminnm, .d2 => 0x2EE0C400
                    | _, _ => 0
                  if base == 0 then 0
                  else base ||| vecSizeQBit size |||
                    (vm.val.toUInt32 <<< 16) ||| (vn.val.toUInt32 <<< 5) |||
                    vd.val.toUInt32
              | .vFjcvtzs rd rn =>
                  if rd.val >= 32 || rn.val >= 32 then 0
                  else (0x1E7E0000 : UInt32) |||
                    (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
              | .vFpByElemScalar kind bits index hd sn vm =>
                  let maxIdx : UInt32 :=
                    if bits == 16 then 8 else if bits == 32 then 4 else 2
                  if (bits != 16 && bits != 32 && bits != 64) ||
                      index >= maxIdx || (bits == 16 && vm.val >= 16) ||
                      hd.val >= 32 || sn.val >= 32 || vm.val >= 32 then 0
                  else
                    let sizeBits : UInt32 :=
                      if bits == 16 then (0 : UInt32)
                      else if bits == 32 then ((2 : UInt32) <<< 22)
                      else ((3 : UInt32) <<< 22)
                    let opBits : UInt32 :=
                      match kind with
                      | .fmla => 0
                      | .fmls => ((1 : UInt32) <<< 14)
                      | .fmul => ((2 : UInt32) <<< 14)
                      | .fmulx => ((2 : UInt32) <<< 14)
                    let extra : UInt32 :=
                      if kind == .fmulx then ((1 : UInt32) <<< 29) else 0
                    let idxBits : UInt32 :=
                      if bits == 16 then
                        ((index &&& 1) <<< 20) |||
                        (((index >>> 1) &&& 1) <<< 21) |||
                        (((index >>> 2) &&& 1) <<< 11)
                      else if bits == 32 then
                        ((index &&& 1) <<< 21) |||
                        (((index >>> 1) &&& 1) <<< 11)
                      else ((index &&& 1) <<< 11)
                    (0x5F001000 : UInt32) ||| extra |||
                      sizeBits ||| opBits ||| idxBits |||
                      (vm.val.toUInt32 <<< 16) |||
                      (sn.val.toUInt32 <<< 5) ||| hd.val.toUInt32
              | .vDotProd isSigned indexed q index vd vn vm =>
                  if vd.val >= 32 || vn.val >= 32 || vm.val >= 32 ||
                      (indexed && index > 3) then 0
                  else
                    let common : UInt32 :=
                      (if q then ((1 : UInt32) <<< 30) else 0) |||
                      (if isSigned then (0 : UInt32) else ((1 : UInt32) <<< 29)) |||
                      (vm.val.toUInt32 <<< 16) |||
                      (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
                    if indexed then
                      (0x0F80E000 : UInt32) ||| common |||
                        ((index &&& 1) <<< 21) |||
                        (((index >>> 1) &&& 1) <<< 11)
                    else (0x0E809400 : UInt32) ||| common
              | .vFpRecpStep kind bits q vd vn vm =>
                  if vd.val >= 32 || vn.val >= 32 || vm.val >= 32 ||
                      (bits != 16 && bits != 32 && bits != 64) ||
                      (bits == 64 && !q) then 0
                  else
                    let base : UInt32 :=
                      match kind, bits with
                      | .fmulx, 16 => 0x0E401C00
                      | .frecps, 16 => 0x0E403C00
                      | .frsqrts, 16 => 0x0EC03C00
                      | .fmulx, 32 => 0x0E20DC00
                      | .frecps, 32 => 0x0E20FC00
                      | .frsqrts, 32 => 0x0EA0FC00
                      | .fmulx, 64 => 0x0E60DC00
                      | .frecps, 64 => 0x0E60FC00
                      | .frsqrts, 64 => 0x0EE0FC00
                      | _, _ => 0
                    base ||| (if q then ((1 : UInt32) <<< 30) else 0) |||
                      (vm.val.toUInt32 <<< 16) |||
                      (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vFpRecpScalar kind bits hd sn sm =>
                  if hd.val >= 32 || sn.val >= 32 || sm.val >= 32 ||
                      (bits != 16 && bits != 32 && bits != 64) then 0
                  else
                    let base : UInt32 :=
                      match kind, bits with
                      | .fmulx, 16 => 0x5E401C00
                      | .frecps, 16 => 0x5E403C00
                      | .frsqrts, 16 => 0x5EC03C00
                      | .fmulx, 32 => 0x5E20DC00
                      | .frecps, 32 => 0x5E20FC00
                      | .frsqrts, 32 => 0x5EA0FC00
                      | .fmulx, 64 => 0x5E60DC00
                      | .frecps, 64 => 0x5E60FC00
                      | .frsqrts, 64 => 0x5EE0FC00
                      | _, _ => 0
                    base ||| (sm.val.toUInt32 <<< 16) |||
                      (sn.val.toUInt32 <<< 5) ||| hd.val.toUInt32
              | .vFabd bits q vd vn vm =>
                  if vd.val >= 32 || vn.val >= 32 || vm.val >= 32 ||
                      (bits != 16 && bits != 32 && bits != 64) ||
                      (bits == 64 && !q) then 0
                  else
                    let base : UInt32 :=
                      if bits == 16 then 0x2EC01400
                      else if bits == 32 then 0x2EA0D400
                      else 0x2EE0D400
                    base ||| (if q then ((1 : UInt32) <<< 30) else 0) |||
                      (vm.val.toUInt32 <<< 16) |||
                      (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vFabdScalar bits hd sn sm =>
                  if hd.val >= 32 || sn.val >= 32 || sm.val >= 32 ||
                      (bits != 16 && bits != 32 && bits != 64) then 0
                  else
                    let base : UInt32 :=
                      if bits == 16 then 0x7EC01400
                      else if bits == 32 then 0x7EA0D400
                      else 0x7EE0D400
                    base ||| (sm.val.toUInt32 <<< 16) |||
                      (sn.val.toUInt32 <<< 5) ||| hd.val.toUInt32
              | .vUsdot indexed q index vd vn vm =>
                  if vd.val >= 32 || vn.val >= 32 || vm.val >= 32 ||
                      (indexed && index > 3) then 0
                  else
                    let common : UInt32 :=
                      (if q then ((1 : UInt32) <<< 30) else 0) |||
                      (vm.val.toUInt32 <<< 16) |||
                      (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
                    if indexed then
                      (0x0F80F000 : UInt32) ||| common |||
                        ((index &&& 1) <<< 21) |||
                        (((index >>> 1) &&& 1) <<< 11)
                    else (0x0E809C00 : UInt32) ||| common
              | .mteAddSubG isSub imm6 imm4 rd rn =>
                  if imm6 > 0x3F || imm4 > 0xF ||
                      rd.val >= 32 || rn.val >= 32 then 0
                  else
                    let base : UInt32 :=
                      if isSub then 0xD1800000 else 0x91800000
                    base ||| ((imm6 &&& 0x3F) <<< 16) |||
                      ((imm4 &&& 0xF) <<< 10) |||
                      (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
              | .mteIrg rd rn rm =>
                  if rd.val >= 32 || rn.val >= 32 || rm.val >= 32 then 0
                  else (0x9AC01000 : UInt32) |||
                    (rm.val.toUInt32 <<< 16) |||
                    (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
              | .mteGmi rd rn rm =>
                  if rd.val >= 32 || rn.val >= 32 || rm.val >= 32 then 0
                  else (0x9AC01400 : UInt32) |||
                    (rm.val.toUInt32 <<< 16) |||
                    (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
              | .mteSubp setFlags rd rn rm =>
                  if rd.val >= 32 || rn.val >= 32 || rm.val >= 32 then 0
                  else
                    let base : UInt32 :=
                      if setFlags then 0xBAC00000 else 0x9AC00000
                    base ||| (rm.val.toUInt32 <<< 16) |||
                      (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
              | .mteMem kind post pre imm9 rt rn =>
                  if (post && pre) || imm9 > 0x1FF ||
                      rt.val >= 32 || rn.val >= 32 then 0
                  else
                    let base? : Option UInt32 :=
                      match kind with
                      | .stg =>
                          if post then some 0xD9200400
                          else if pre then some 0xD9200C00
                          else some 0xD9200800
                      | .ldg =>
                          if post || pre then none else some 0xD9600000
                      | .stzg =>
                          if post then some 0xD9600400
                          else if pre then some 0xD9600C00
                          else some 0xD9600800
                      | .st2g =>
                          if post then some 0xD9A00400
                          else if pre then some 0xD9A00C00
                          else some 0xD9A00800
                      | .stz2g =>
                          if post then some 0xD9E00400
                          else if pre then some 0xD9E00C00
                          else some 0xD9E00800
                      | .stzgm =>
                          if post || pre || imm9 != 0 then none
                          else some 0xD9200000
                      | .stgm =>
                          if post || pre || imm9 != 0 then none
                          else some 0xD9A00000
                      | .ldgm =>
                          if post || pre || imm9 != 0 then none
                          else some 0xD9E00000
                    match base? with
                    | none => 0
                    | some base =>
                        base ||| ((imm9 &&& 0x1FF) <<< 12) |||
                          (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
              | .mteStgp post pre simm7 rt rt2 rn =>
                  if (post && pre) || simm7 > 0x7F ||
                      rt.val >= 32 || rt2.val >= 32 || rn.val >= 32 then 0
                  else
                    let base : UInt32 :=
                      if post then 0x68800000
                      else if pre then 0x69800000
                      else 0x69000000
                    base ||| ((simm7 &&& 0x7F) <<< 15) |||
                      (rt2.val.toUInt32 <<< 10) |||
                      (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
              | .pauth op rd rn rm =>
                  let base? : Option UInt32 :=
                    match op with
                    | .pacia => some 0xDAC10000
                    | .pacib => some 0xDAC10400
                    | .pacda => some 0xDAC10800
                    | .pacdb => some 0xDAC10C00
                    | .autia => some 0xDAC11000
                    | .autib => some 0xDAC11400
                    | .autda => some 0xDAC11800
                    | .autdb => some 0xDAC11C00
                    | .paciza => some 0xDAC123E0
                    | .pacizb => some 0xDAC127E0
                    | .pacdza => some 0xDAC12BE0
                    | .pacdzb => some 0xDAC12FE0
                    | .autiza => some 0xDAC133E0
                    | .autizb => some 0xDAC137E0
                    | .autdza => some 0xDAC13BE0
                    | .autdzb => some 0xDAC13FE0
                    | .xpaci => some 0xDAC143E0
                    | .xpacd => some 0xDAC147E0
                    | .pacga => some 0x9AC03000
                    | .pacia1716 => some 0xD503211F
                    | .pacib1716 => some 0xD503215F
                    | .autia1716 => some 0xD503219F
                    | .autib1716 => some 0xD50321DF
                    | .paciasp => some 0xD503233F
                    | .pacibsp => some 0xD503237F
                    | .autiasp => some 0xD50323BF
                    | .autibsp => some 0xD50323FF
                    | .paciaz => some 0xD503231F
                    | .pacibz => some 0xD503235F
                    | .autiaz => some 0xD503239F
                    | .autibz => some 0xD50323DF
                    | .xpaclri => some 0xD50320FF
                    | .pacia171615 => some 0xDAC18BFE
                    | .pacib171615 => some 0xDAC18FFE
                    | .autia171615 => some 0xDAC1BBFE
                    | .autib171615 => some 0xDAC1BFFE
                    | .paciasppc => some 0xDAC1A3FE
                    | .pacibsppc => some 0xDAC1A7FE
                    | .pacnbiasppc => some 0xDAC183FE
                    | .pacnbibsppc => some 0xDAC187FE
                    | .autiasppcr => some 0xDAC1901E
                    | .autibsppcr => some 0xDAC1941E
                    | .autiasppc | .autibsppc => none
                  match base? with
                  | none => 0
                  | some base =>
                      match op with
                      | .xpaci | .xpacd =>
                          if rd.val >= 32 then 0
                          else base ||| rd.val.toUInt32
                      | .pacia1716 | .pacib1716 | .autia1716 | .autib1716
                      | .paciasp | .pacibsp | .autiasp | .autibsp
                      | .paciaz | .pacibz | .autiaz | .autibz
                      | .xpaclri | .pacia171615 | .pacib171615
                      | .autia171615 | .autib171615
                      | .paciasppc | .pacibsppc
                      | .pacnbiasppc | .pacnbibsppc => base
                      | .autiasppcr | .autibsppcr =>
                          if rm.val >= 32 then 0
                          else base ||| (rm.val.toUInt32 <<< 5)
                      | .pacga =>
                          if rd.val >= 32 || rn.val >= 32 || rm.val >= 32 then 0
                          else base ||| (rm.val.toUInt32 <<< 16) |||
                            (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
                      | .paciza | .pacizb | .pacdza | .pacdzb
                      | .autiza | .autizb | .autdza | .autdzb =>
                          if rd.val >= 32 then 0
                          else base ||| rd.val.toUInt32
                      | _ =>
                          if rd.val >= 32 || rn.val >= 32 then 0
                          else base ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
              | .pauthBranch op rn rm =>
                  let base : UInt32 :=
                    match op with
                    | .braa => 0xD71F0800
                    | .brab => 0xD71F0C00
                    | .blraa => 0xD73F0800
                    | .blrab => 0xD73F0C00
                    | .braaz => 0xD61F081F
                    | .brabz => 0xD61F0C1F
                    | .blraaz => 0xD63F081F
                    | .blrabz => 0xD63F0C1F
                  if rn.val >= 32 || (!op.isZeroModifier && rm.val >= 32) then 0
                  else if op.isZeroModifier then
                    base ||| (rn.val.toUInt32 <<< 5)
                  else
                    base ||| (rn.val.toUInt32 <<< 5) ||| rm.val.toUInt32
              | .pauthRet isEret isKeyB =>
                  if isEret then
                    if isKeyB then 0xD69F0FFF else 0xD69F0BFF
                  else
                    if isKeyB then 0xD65F0FFF else 0xD65F0BFF
              | .pauthSppcImm isRet isKeyB imm16 =>
                  if imm16 > 0xFFFF then 0
                  else
                    let base : UInt32 :=
                      if isRet then
                        if isKeyB then 0x5520001F else 0x5500001F
                      else
                        if isKeyB then 0xF3A0001F else 0xF380001F
                    base ||| ((imm16 &&& 0xFFFF) <<< 5)
              | .pauthRetSppcReg isKeyB rm =>
                  if rm.val == 31 then 0
                  else
                    let base : UInt32 :=
                      if isKeyB then 0xD65F0FE0 else 0xD65F0BE0
                    base ||| rm.val.toUInt32
              | .pauthPacm => (0xD50324FF : UInt32)
              | .cpaAdd isSub rd rn rm =>
                  if rd.val >= 32 || rn.val >= 32 || rm.val >= 32 then 0
                  else
                    let base : UInt32 := if isSub then 0xDA002000 else 0x9A002000
                    base ||| (rm.val.toUInt32 <<< 16) |||
                      (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
              | .cpaMul isSub rd rn rm ra =>
                  if rd.val >= 32 || rn.val >= 32 || rm.val >= 32 ||
                      ra.val >= 32 then 0
                  else
                    let base : UInt32 := if isSub then 0x9B608000 else 0x9B600000
                    base ||| (rm.val.toUInt32 <<< 16) |||
                      (ra.val.toUInt32 <<< 10) |||
                      (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
              | .sveCpaAdd isSub predicated pg zd zn zm =>
                  if zd.val >= 32 || zn.val >= 32 || zm.val >= 32 then 0
                  else if predicated then
                    if pg > 7 then 0
                    else
                      let base : UInt32 :=
                        if isSub then 0x04C50000 else 0x04C40000
                      base ||| ((pg &&& 7) <<< 10) |||
                        (zm.val.toUInt32 <<< 5) ||| zd.val.toUInt32
                  else
                    let base : UInt32 :=
                      if isSub then 0x04E00C00 else 0x04E00800
                    base ||| (zm.val.toUInt32 <<< 16) |||
                      (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
              | .sveCpaMul isLapt zd zn zm =>
                  if zd.val >= 32 || zn.val >= 32 || zm.val >= 32 then 0
                  else
                    let base : UInt32 :=
                      if isLapt then 0x44C0D000 else 0x44C0D800
                    base ||| (zm.val.toUInt32 <<< 16) |||
                      (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
              | .brk imm16 =>
                  let base : UInt32 :=
                    if (imm16 &&& 0x10000) != 0 then 0xD4400000 else 0xD4200000
                  base ||| ((imm16 &&& 0xFFFF) <<< 5)
              | .msrTcoImm imm =>
                  (0xD503409F : UInt32) ||| ((imm &&& 1) <<< 8)
              | .unprivMem isLoad bits signed dest64 pauth authKeyB wb rt rn imm9 =>
                  if pauth then
                    let raw := imm9 &&& 0x3FF
                    let signBit := (raw >>> 9) &&& 1
                    (0xF8200400 : UInt32)
                      ||| (if authKeyB then (0x00800000 : UInt32) else 0)
                      ||| (signBit <<< 22) ||| ((raw &&& 0x1FF) <<< 12)
                      ||| (if wb then (0x800 : UInt32) else 0)
                      ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
                  else
                    let size : UInt32 :=
                      if bits == 8 then 0 else if bits == 16 then 1
                      else if bits == 32 then 2 else 3
                    let opc : UInt32 :=
                      if !isLoad then 0
                      else if !signed then 1
                      else if dest64 then 2 else 3
                    (0x38000000 : UInt32) ||| (size <<< 30) ||| (opc <<< 22) |||
                      ((imm9 &&& 0x1FF) <<< 12) ||| (0x800 : UInt32) |||
                      (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
              | .condFlag op =>
                  match op with
                  | .cfinv => (0xD500401F : UInt32)
                  | .axflag => (0xD500405F : UInt32)
                  | .xaflag => (0xD500403F : UInt32)
              | .atOp op rt =>
                  op.toEncoding ||| (rt.val.toUInt32 &&& 31)
              | .msrPstateImm field imm =>
                  let base : UInt32 :=
                    match field with
                    | .pan => 0xD500409F
                    | .uao => 0xD500407F
                    | .dit => 0xD503405F
                    | .ssbs => 0xD503403F
                    | .allint => 0xD501401F
                    | .daifset => 0xD50340DF
                    | .daifclr => 0xD50340FF
                    | .spsel => 0xD50040BF
                  let immBits :=
                    if field == .daifset || field == .daifclr || field == .spsel then
                      imm &&& 0xF
                    else imm &&& 1
                  base ||| (immBits <<< 8)
              | .bti op =>
                  match op with
                  | .none => (0xD503241F : UInt32)
                  | .c => (0xD503245F : UInt32)
                  | .j => (0xD503249F : UInt32)
                  | .jc => (0xD50324DF : UInt32)
              | .rprfm prfop xn xm =>
                  (0xF8A04818 : UInt32) |||
                    (((prfop >>> 3) &&& (3 : UInt32)) <<< 12) |||
                    (prfop &&& (7 : UInt32)) |||
                    (xn.val.toUInt32 <<< 16) |||
                    (xm.val.toUInt32 <<< 5)
              | .predRctx kind rt =>
                  let base : UInt32 :=
                    match kind with
                    | .cfp => 0xD50B7380
                    | .dvp => 0xD50B73A0
                    | .cosp => 0xD50B73C0
                    | .cpp => 0xD50B73E0
                  base ||| (rt.val.toUInt32 &&& 31)
              | .gcs op =>
                  match op with
                  | .barrier => (0xD503227F : UInt32)
                  | .chkfeat => (0xD503251F : UInt32)
                  | .str isUnpriv rt rn =>
                      if rt.val >= 32 || rn.val >= 32 then 0
                      else
                        (if isUnpriv then (0xD91F1C00 : UInt32)
                         else (0xD91F0C00 : UInt32)) |||
                          (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
                  | .pushm rt =>
                      if rt.val >= 32 then 0
                      else (0xD50B7700 : UInt32) ||| rt.val.toUInt32
                  | .pushx => (0xD508779F : UInt32)
                  | .popx => (0xD50877DF : UInt32)
                  | .popcx => (0xD50877BF : UInt32)
                  | .popm rt =>
                      if rt.val >= 32 then 0
                      else (0xD52B7720 : UInt32) ||| rt.val.toUInt32
                  | .ss1 rt =>
                      if rt.val >= 32 then 0
                      else (0xD50B7740 : UInt32) ||| rt.val.toUInt32
                  | .ss2 rt =>
                      if rt.val >= 32 then 0
                      else (0xD52B7760 : UInt32) ||| rt.val.toUInt32
              | .ld64b rt rn =>
                  if rn.val >= 32 || rt.val >= 32 || (rt.val % 2) != 0 ||
                      rt.val >= 24 then 0
                  else (0xF83FD000 : UInt32) |||
                    (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
              | .st64b rt rn =>
                  if rn.val >= 32 || rt.val >= 32 || (rt.val % 2) != 0 ||
                      rt.val >= 24 then 0
                  else (0xF83F9000 : UInt32) |||
                    (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
              | .st64bv rs rt rn =>
                  if rs.val >= 32 || rn.val >= 32 || rt.val >= 32 ||
                      (rt.val % 2) != 0 || rt.val >= 24 then 0
                  else (0xF820B000 : UInt32) |||
                    (rs.val.toUInt32 <<< 16) |||
                    (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
              | .st64bv0 rs rt rn =>
                  if rs.val >= 32 || rn.val >= 32 || rt.val >= 32 ||
                      (rt.val % 2) != 0 || rt.val >= 24 then 0
                  else (0xF820A000 : UInt32) |||
                    (rs.val.toUInt32 <<< 16) |||
                    (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
              | .casp is64 acquire release rs rt rn =>
                  if rs.val >= 32 || rt.val >= 32 || rn.val >= 32 then 0
                  else
                    (0x08207C00 : UInt32) |||
                      (if is64 then (1 : UInt32) <<< 30 else 0) |||
                      (if acquire then (1 : UInt32) <<< 22 else 0) |||
                      (if release then (1 : UInt32) <<< 15 else 0) |||
                      (rs.val.toUInt32 <<< 16) |||
                      (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
              | .ldxp bits acquire rt rt2 rn =>
                  if rt.val >= 32 || rt2.val >= 32 || rn.val >= 32 ||
                      (bits != 32 && bits != 64) then 0
                  else
                    (0x887F0000 : UInt32) |||
                      (if bits == 64 then (1 : UInt32) <<< 30 else 0) |||
                      (if acquire then (1 : UInt32) <<< 15 else 0) |||
                      (rt2.val.toUInt32 <<< 10) |||
                      (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
              | .stxp bits release ws rt rt2 rn =>
                  if ws.val >= 32 || rt.val >= 32 || rt2.val >= 32 ||
                      rn.val >= 32 || (bits != 32 && bits != 64) then 0
                  else
                    (0x88200000 : UInt32) |||
                      (if bits == 64 then (1 : UInt32) <<< 30 else 0) |||
                      (if release then (1 : UInt32) <<< 15 else 0) |||
                      (ws.val.toUInt32 <<< 16) |||
                      (rt2.val.toUInt32 <<< 10) |||
                      (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
              | .lse128Op op acquire release rt rt2 rn =>
                  if rt.val >= 32 || rt2.val >= 32 || rn.val >= 32 then 0
                  else
                    let opc : UInt32 :=
                      match op with
                      | .swpp => 8
                      | .ldclrp => 1
                      | .ldsetp => 3
                    (0x19200000 : UInt32) |||
                      (if acquire then (1 : UInt32) <<< 23 else 0) |||
                      (if release then (1 : UInt32) <<< 22 else 0) |||
                      (rt2.val.toUInt32 <<< 16) ||| (opc <<< 12) |||
                      (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
              | .rcw op is128 soft acquire release rs rt rt2 rn =>
                  if rs.val >= 32 || rt.val >= 32 || rt2.val >= 32 ||
                      rn.val >= 32 then 0
                  else
                    let opc : UInt32 :=
                      match op with
                      | .clr => 9
                      | .swp => 10
                      | .set => 11
                      | .cas => 0
                    let common : UInt32 :=
                      (if soft then (0x40000000 : UInt32) else 0) |||
                      (if acquire then (0x00800000 : UInt32) else 0) |||
                      (if release then (0x00400000 : UInt32) else 0)
                    if op == .cas then
                      if is128 && ((rs.val % 2) != 0 || (rt.val % 2) != 0) then 0
                      else
                        (0x19200800 : UInt32) ||| common |||
                          (rs.val.toUInt32 <<< 16) |||
                          (if is128 then (0x400 : UInt32) else 0) |||
                          (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
                    else if is128 then
                      if rt.val == 31 || rt2.val == 31 then 0
                      else
                        (0x19200000 : UInt32) ||| common |||
                          (rt2.val.toUInt32 <<< 16) ||| (opc <<< 12) |||
                          (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
                    else
                      (0x38200000 : UInt32) ||| common |||
                        (rs.val.toUInt32 <<< 16) ||| (opc <<< 12) |||
                        (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
              | .unprivAtomicOp bits op acquire release rs rt rn =>
                  let sz : UInt32 := if bits == 64 then 1 else 0
                  let opc : UInt32 :=
                    match op with
                    | .ldadd => 0
                    | .ldclr => 1
                    | .ldset => 3
                    | _ => 0
                  let base : UInt32 :=
                    match op with
                    | .swp => 0x19208400
                    | _ => 0x19200400
                  let acquireBit : Bool :=
                    if op == .swp then acquire && rt.val != 31 else acquire
                  base ||| (sz <<< 30) |||
                    (if acquireBit then (0x00800000 : UInt32) else 0) |||
                    (if release then (0x00400000 : UInt32) else 0) |||
                    (rs.val.toUInt32 <<< 16) ||| (opc <<< 12) |||
                    (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
              | .unprivCas isPair acquire release rs rt rn =>
                  if isPair && ((rs.val % 2) != 0 || (rt.val % 2) != 0) then 0
                  else
                    let base : UInt32 :=
                      if isPair then 0x49807C00 else 0xC9807C00
                    base ||| (if acquire then (0x00400000 : UInt32) else 0) |||
                      (if release then (0x00008000 : UInt32) else 0) |||
                      (rs.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) |||
                      rt.val.toUInt32
              | .unprivExclLoad bits rt rn =>
                  if bits != 32 && bits != 64 then 0
                  else
                    (0x895FFC00 : UInt32) |||
                      (if bits == 64 then (0x40000000 : UInt32) else 0) |||
                      (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
              | .unprivExclStore bits release ws rt rn =>
                  if bits != 32 && bits != 64 then 0
                  else
                    (0x89007C00 : UInt32) |||
                      (if bits == 64 then (0x40000000 : UInt32) else 0) |||
                      (if release then (0x00008000 : UInt32) else 0) |||
                      (ws.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) |||
                      rt.val.toUInt32
              | .unprivExclLoadPlain bits rt rn =>
                  if bits != 32 && bits != 64 then 0
                  else
                    (0x895F7C00 : UInt32) |||
                      (if bits == 64 then (0x40000000 : UInt32) else 0) |||
                      (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
              | .unprivPair isLoad mode rt rt2 rn imm7 =>
                  if imm7 > 0x7F || rt.val >= 32 || rt2.val >= 32 ||
                      rn.val >= 32 then 0
                  else
                    let base : UInt32 :=
                      match isLoad, mode with
                      | true, .pre => 0xE9C00000
                      | true, .post => 0xE8C00000
                      | true, .offset => 0xE9400000
                      | true, .noAlloc => 0xE8400000
                      | false, .pre => 0xE9800000
                      | false, .post => 0xE8800000
                      | false, .offset => 0xE9000000
                      | false, .noAlloc => 0xE8000000
                    base ||| ((imm7 &&& 0x7F) <<< 15) |||
                      (rt2.val.toUInt32 <<< 10) |||
                      (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
              | .cmpBrImm is64 cc imm6 imm9 rt =>
                  if cc == 4 || cc == 5 || cc > 7 || imm6 > 0x3F ||
                      imm9 > 0x1FF || rt.val >= 32 then 0
                  else
                    let base : UInt32 :=
                      if is64 then 0xF5000000 else 0x75000000
                    base ||| ((cc &&& 7) <<< 21) |||
                      ((imm6 &&& 0x3F) <<< 15) |||
                      ((imm9 &&& 0x1FF) <<< 5) ||| rt.val.toUInt32
              | .cmpBrReg is64 cc rm imm9 rt =>
                  if cc == 4 || cc == 5 || cc > 7 || imm9 > 0x1FF ||
                      rm.val >= 32 || rt.val >= 32 then 0
                  else
                    let base : UInt32 :=
                      if is64 then 0xF4000000 else 0x74000000
                    base ||| ((cc &&& 7) <<< 21) |||
                      (rm.val.toUInt32 <<< 16) |||
                      ((imm9 &&& 0x1FF) <<< 5) ||| rt.val.toUInt32
              | .cmpBrSmall isHalf cc rm imm9 rt =>
                  if cc == 4 || cc == 5 || cc > 7 || imm9 > 0x1FF ||
                      rm.val >= 32 || rt.val >= 32 then 0
                  else
                    let base : UInt32 :=
                      if isHalf then 0x7400C000 else 0x74008000
                    base ||| ((cc &&& 7) <<< 21) |||
                      (rm.val.toUInt32 <<< 16) |||
                      ((imm9 &&& 0x1FF) <<< 5) ||| rt.val.toUInt32
              | .trcit rt =>
                  (0xD50B72E0 : UInt32) ||| (rt.val.toUInt32 &&& 31)
              | .bfm rd rn immr imms =>
                  (0xB3400000 : UInt32) ||| ((immr &&& 0x3F) <<< 16) |||
                    ((imms &&& 0x3F) <<< 10) ||| (rn.val.toUInt32 <<< 5) |||
                    rd.val.toUInt32
              | .bfmW rd rn immr imms =>
                  (0x33000000 : UInt32) ||| ((immr &&& 0x3F) <<< 16) |||
                    ((imms &&& 0x3F) <<< 10) ||| (rn.val.toUInt32 <<< 5) |||
                    rd.val.toUInt32
              | .addPl xd xn imm6 =>
                  (0x04605000 : UInt32) ||| (xn.val.toUInt32 <<< 16) |||
                    ((imm6 &&& 0x3F) <<< 5) ||| xd.val.toUInt32
              | .sveLastp bits xd pg pn =>
                  let sz : UInt32 :=
                    if bits == 8 then 0 else if bits == 16 then 1
                    else if bits == 32 then 2 else 3
                  (0x25228000 : UInt32) ||| (sz <<< 22) |||
                    ((pg &&& 0xF) <<< 10) ||| ((pn &&& 0xF) <<< 5) |||
                    xd.val.toUInt32
              | .sveFpPredImm op size immOne pg zd =>
                  let sz : UInt32 :=
                    if size == .d2 then 3
                    else if size == .h8 || size == .h4 then 1 else 2
                  let opBits : UInt32 :=
                    match op with
                    | .fadd => 0
                    | .fsub => 1
                    | .fmul => 2
                    | .fsubr => 3
                    | .fmaxnm => 4
                    | .fminnm => 5
                    | .fmax => 6
                    | .fmin => 7
                  (0x65188000 : UInt32) ||| (sz <<< 22) |||
                    (opBits <<< 16) |||
                    ((if immOne then 1 else 0 : UInt32) <<< 5) |||
                    ((pg &&& 7) <<< 10) ||| zd.val.toUInt32
              | .sveFpSubr size pg zd zm =>
                  let sz : UInt32 :=
                    if size == .d2 then 3
                    else if size == .h8 || size == .h4 then 1 else 2
                  (0x65038000 : UInt32) ||| (sz <<< 22) |||
                    ((pg &&& 7) <<< 10) ||| (zm.val.toUInt32 <<< 5) |||
                    zd.val.toUInt32
              | .sveCdot bits rot zda zn zm =>
                  let size : UInt32 := if bits == 32 then 2 else 3
                  (0x44001000 : UInt32) ||| (size <<< 22) |||
                    (zm.val.toUInt32 <<< 16) ||| ((rot &&& 3) <<< 10) |||
                    (zn.val.toUInt32 <<< 5) ||| zda.val.toUInt32
              | .sveCmlaIdx bits index rot zda zn zm =>
                  if bits == 16 then
                    (0x44A06000 : UInt32) ||| ((index &&& 3) <<< 19) |||
                      ((zm.val.toUInt32 &&& 7) <<< 16) |||
                      ((rot &&& 3) <<< 10) ||| (zn.val.toUInt32 <<< 5) |||
                      zda.val.toUInt32
                  else
                    (0x44E06000 : UInt32) ||| ((index &&& 1) <<< 20) |||
                      ((zm.val.toUInt32 &&& 15) <<< 16) |||
                      ((rot &&& 3) <<< 10) ||| (zn.val.toUInt32 <<< 5) |||
                      zda.val.toUInt32
              | .sveSqrdcmlaIdx bits index rot zda zn zm =>
                  if bits == 16 then
                    (0x44A07000 : UInt32) ||| ((index &&& 3) <<< 19) |||
                      ((zm.val.toUInt32 &&& 7) <<< 16) |||
                      ((rot &&& 3) <<< 10) ||| (zn.val.toUInt32 <<< 5) |||
                      zda.val.toUInt32
                  else
                    (0x44E07000 : UInt32) ||| ((index &&& 1) <<< 20) |||
                      ((zm.val.toUInt32 &&& 15) <<< 16) |||
                      ((rot &&& 3) <<< 10) ||| (zn.val.toUInt32 <<< 5) |||
                      zda.val.toUInt32
              | .sveCdotIdx bits index rot zda zn zm =>
                  if bits == 32 then
                    (0x44A04000 : UInt32) ||| ((index &&& 3) <<< 19) |||
                      ((zm.val.toUInt32 &&& 7) <<< 16) |||
                      ((rot &&& 3) <<< 10) ||| (zn.val.toUInt32 <<< 5) |||
                      zda.val.toUInt32
                  else
                    (0x44E04000 : UInt32) ||| ((index &&& 1) <<< 20) |||
                      ((zm.val.toUInt32 &&& 15) <<< 16) |||
                      ((rot &&& 3) <<< 10) ||| (zn.val.toUInt32 <<< 5) |||
                      zda.val.toUInt32
              | .sveAsrd bits pg zd amount =>
                  let combined := (bits <<< 1) - amount
                  (0x04048000 : UInt32) |||
                    (((combined >>> 5) &&& 3) <<< 22) |||
                    ((pg &&& 7) <<< 10) |||
                    ((combined &&& 0x1F) <<< 5) ||| zd.val.toUInt32
              | .sveVarShiftRev kind bits pg zd zm =>
                  let sz : UInt32 :=
                    if bits == 8 then 0 else if bits == 16 then 1
                    else if bits == 32 then 2 else 3
                  let op : UInt32 :=
                    match kind with
                    | .asr => 0x14
                    | .lsr => 0x15
                    | .lsl => 0x17
                  (0x04008000 : UInt32) ||| (sz <<< 22) ||| (op <<< 16)
                    ||| ((pg &&& 7) <<< 10) ||| (zm.val.toUInt32 <<< 5)
                    ||| zd.val.toUInt32
              | .sveDivRev unsigned bits pg zd zm =>
                  let sz : UInt32 :=
                    if bits == 8 then 0 else if bits == 16 then 1
                    else if bits == 32 then 2 else 3
                  (0x04160000 : UInt32) ||| (sz <<< 22)
                    ||| (if unsigned then (0x10000 : UInt32) else 0)
                    ||| ((pg &&& 7) <<< 10) ||| (zm.val.toUInt32 <<< 5)
                    ||| zd.val.toUInt32
                | .sveRshlRev unsigned bits pg zd zm =>
                    let sz : UInt32 :=
                      if bits == 8 then 0 else if bits == 16 then 1
                      else if bits == 32 then 2 else 3
                    let op : UInt32 := if unsigned then 7 else 6
                    (0x44008000 : UInt32) ||| (sz <<< 22) ||| (op <<< 16)
                      ||| ((pg &&& 7) <<< 10) ||| (zm.val.toUInt32 <<< 5)
                      ||| zd.val.toUInt32
                | .sveQshlRev unsigned bits pg zd zm =>
                    let sz : UInt32 :=
                      if bits == 8 then 0 else if bits == 16 then 1
                      else if bits == 32 then 2 else 3
                    let op : UInt32 := if unsigned then 13 else 12
                    (0x44008000 : UInt32) ||| (sz <<< 22) ||| (op <<< 16)
                      ||| ((pg &&& 7) <<< 10) ||| (zm.val.toUInt32 <<< 5)
                      ||| zd.val.toUInt32
                | .sveQrshlRev unsigned bits pg zd zm =>
                    let sz : UInt32 :=
                      if bits == 8 then 0 else if bits == 16 then 1
                      else if bits == 32 then 2 else 3
                    let op : UInt32 := if unsigned then 15 else 14
                    (0x44008000 : UInt32) ||| (sz <<< 22) ||| (op <<< 16)
                      ||| ((pg &&& 7) <<< 10) ||| (zm.val.toUInt32 <<< 5)
                      ||| zd.val.toUInt32
              | .sveRevWithin swBits zeroing bits pg zd zn =>
                  let sz : UInt32 :=
                    if bits == 16 then 1 else if bits == 32 then 2 else 3
                  let opc : UInt32 :=
                    if swBits == 8 then 4 else if swBits == 16 then 5 else 6
                  (0x05208000 : UInt32) ||| (sz <<< 22) ||| (opc <<< 16) |||
                    ((if zeroing then (1 : UInt32) else 0) <<< 13) |||
                    ((pg &&& 7) <<< 10) ||| (zn.val.toUInt32 <<< 5) |||
                    zd.val.toUInt32
              | .sveFpCvtXnt zeroing pg zd zn =>
                  (if zeroing then (0x6402A000 : UInt32)
                   else (0x640AA000 : UInt32)) |||
                    ((pg &&& 7) <<< 10) ||| (zn.val.toUInt32 <<< 5) |||
                    zd.val.toUInt32
              | .sveSqdmLongBT subtract bits zda zn zm =>
                  let sz : UInt32 :=
                    if bits == 16 then 1 else if bits == 32 then 2 else 3
                  (0x44000800 : UInt32) ||| (sz <<< 22) |||
                    (zm.val.toUInt32 <<< 16) |||
                    ((if subtract then (1 : UInt32) else 0) <<< 10) |||
                    (zn.val.toUInt32 <<< 5) ||| zda.val.toUInt32
              | .sveSatIncDecScalar unsigned isDec bits sf64 rd imm4 pattern =>
                  let sz : UInt32 :=
                    if bits == 8 then 0 else if bits == 16 then 1
                    else if bits == 32 then 2 else 3
                  (0x0420F000 : UInt32) ||| (sz <<< 22) |||
                    ((if sf64 then (1 : UInt32) else 0) <<< 20) |||
                    ((imm4 &&& 15) <<< 16) |||
                    ((if isDec then (1 : UInt32) else 0) <<< 11) |||
                    ((if unsigned then (1 : UInt32) else 0) <<< 10) |||
                    ((pattern &&& 31) <<< 5) ||| rd.val.toUInt32
              | .sveSatIncDecVec unsigned isDec bits zd imm4 pattern =>
                  let sz : UInt32 :=
                    if bits == 16 then 1 else if bits == 32 then 2 else 3
                  (0x0420C000 : UInt32) ||| (sz <<< 22) |||
                    ((imm4 &&& 15) <<< 16) |||
                    ((if isDec then (1 : UInt32) else 0) <<< 11) |||
                    ((if unsigned then (1 : UInt32) else 0) <<< 10) |||
                    ((pattern &&& 31) <<< 5) ||| zd.val.toUInt32
              | .smeExt (.mlalIdx unsigned subtract top bits zda zn zm index) =>
                  if bits == 32 then
                    (0x44A08000 : UInt32) |||
                      (((index >>> 1) &&& 3) <<< 19) |||
                      ((zm.val.toUInt32 &&& 7) <<< 16) |||
                      ((if subtract then (1 : UInt32) else 0) <<< 13) |||
                      ((if unsigned then (1 : UInt32) else 0) <<< 12) |||
                      ((index &&& 1) <<< 11) |||
                      ((if top then (1 : UInt32) else 0) <<< 10) |||
                      (zn.val.toUInt32 <<< 5) ||| zda.val.toUInt32
                  else
                    (0x44E08000 : UInt32) |||
                      (((index >>> 1) &&& 1) <<< 20) |||
                      ((zm.val.toUInt32 &&& 15) <<< 16) |||
                      ((if subtract then (1 : UInt32) else 0) <<< 13) |||
                      ((if unsigned then (1 : UInt32) else 0) <<< 12) |||
                      ((index &&& 1) <<< 11) |||
                      ((if top then (1 : UInt32) else 0) <<< 10) |||
                      (zn.val.toUInt32 <<< 5) ||| zda.val.toUInt32
              | .smeExt (.sqdmlalIdx subtract top bits zda zn zm index) =>
                  if bits == 32 then
                    (0x44A02000 : UInt32) |||
                      (((index >>> 1) &&& 3) <<< 19) |||
                      ((zm.val.toUInt32 &&& 7) <<< 16) |||
                      ((if subtract then (1 : UInt32) else 0) <<< 12) |||
                      ((index &&& 1) <<< 11) |||
                      ((if top then (1 : UInt32) else 0) <<< 10) |||
                      (zn.val.toUInt32 <<< 5) ||| zda.val.toUInt32
                  else
                    (0x44E02000 : UInt32) |||
                      (((index >>> 1) &&& 1) <<< 20) |||
                      ((zm.val.toUInt32 &&& 15) <<< 16) |||
                      ((if subtract then (1 : UInt32) else 0) <<< 12) |||
                      ((index &&& 1) <<< 11) |||
                      ((if top then (1 : UInt32) else 0) <<< 10) |||
                      (zn.val.toUInt32 <<< 5) ||| zda.val.toUInt32
              | .smeExt (.vLdapStl1 isLoad index rt rn) =>
                  let base : UInt32 :=
                    if isLoad then 0x0D418400 else 0x0D018400
                  base ||| ((if index then (1 : UInt32) else 0) <<< 30) |||
                    (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
              | .smeExt (.vCmpZero kind size rd rn) =>
                  let base : UInt32 :=
                    match kind with
                    | .cmeq => 0x0E209800
                    | .cmge => 0x2E208800
                    | .cmgt => 0x0E208800
                    | .cmle => 0x2E209800
                    | .cmlt => 0x0E20A800
                  base ||| vecSizeQBit size ||| (vecSizeField size <<< 22) |||
                    (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
              | .smeExt (.pmlal zda zn zm) =>
                  (0x4520FC00 : UInt32) ||| (zm.val.toUInt32 <<< 16) |||
                    (zn.val.toUInt32 <<< 5) |||
                    (zda.val.toUInt32 &&& 0x1E)
              | .smeExt (.sveBfUnpred kind zd zn zm) =>
                  encodeSveBfUnpred kind zd zn zm
              | .smeExt (.sveBfPred kind pg zdn zm) =>
                  encodeSveBfPred kind pg zdn zm
              | .smeExt (.sveBfFma isSub pg zda zn zm) =>
                  encodeSveBfFma isSub pg zda zn zm
              | .smeExt (.sveBfFmaIdx isSub index zda zn zm) =>
                  encodeSveBfFmaIdx isSub index zda zn zm
              | .smeExt (.udf imm16) =>
                  if imm16 > 0xFFFF then 0 else imm16
              | .smeExt (.dcps level imm16) =>
                  if (level != 1 && level != 2 && level != 3) ||
                      imm16 > 0xFFFF then 0
                  else
                    (0xD4A00000 : UInt32) |||
                      ((imm16 &&& 0xFFFF) <<< 5) ||| (level &&& 3)
              | .smeExt (.drps) => 0xD6BF03E0
              | .smeExt (.apas rt) =>
                  if rt.val >= 32 then 0
                  else (0xD50E7000 : UInt32) ||| rt.val.toUInt32
              | .smeExt (.sveCtermne bits rn rm) =>
                  if (bits != 32 && bits != 64) ||
                      rn.val >= 32 || rm.val >= 32 then 0
                  else
                    let szBit : UInt32 := if bits == 64 then 1 else 0
                    (0x25A02010 : UInt32) ||| (szBit <<< 22) |||
                      (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5)
              | .smeExt (.sveCountVec isDec bits zd pattern imm4) =>
                  encodeSveCountVec isDec bits zd pattern imm4
              | .smeExt (.vFp8CvtW bf16 src2 upper vd vn) =>
                  encodeVFp8CvtW bf16 src2 upper vd vn
              | .smeExt (.vFp8Narrow16 q vd vn vm) =>
                  encodeVFp8Narrow true q vd vn vm
              | .smeExt (.vFp8Narrow32 q vd vn vm) =>
                  encodeVFp8Narrow false q vd vn vm
              | .smeExt (.vFp8Fmmla is16 vd vn vm) =>
                  encodeVFp8Fmmla is16 vd vn vm
              | .smeExt (.vFp8Dot is16 isElem q index vd vn vm) =>
                  encodeVFp8Dot is16 isElem q index vd vn vm
              | .smeExt (.sveExpand bits pg zd zn) =>
                  encodeSveExpand bits pg zd zn
              | .smeExt (.sveFpWideningFmaIdx bf16 sub top index zda zn zm) =>
                  encodeSveFpWideningFmaIdx bf16 sub top index zda zn zm
              | .smeExt (.sveFp8Fmlal top indexed index zda zn zm) =>
                  encodeSveFp8Fmlal top indexed index zda zn zm
              | .smeExt (.sveFdot kind indexed index zda zn zm) =>
                  encodeSveFdot kind indexed index zda zn zm
              | .smeExt (.atomicFp isStore op bits acquire release rs rt rn) =>
                  encodeAtomicFp isStore op bits acquire release rs rt rn
              | .smeExt (.sveFp8Fmlall sel zda zn zm) =>
                  encodeSveFp8Fmlall sel zda zn zm
              | .smeExt (.sveFp8FmlallIdx sel zda zn zm index) =>
                  encodeSveFp8FmlallIdx sel zda zn zm index
              | .smeExt (.sveAddSubWide unsigned subtract top bits zd zn zm) =>
                  encodeSveAddSubWide unsigned subtract top bits zd zn zm
              | .smeExt (.subltb bits zd zn zm) =>
                  let sz : UInt32 :=
                    if bits == 16 then 1 else if bits == 32 then 2 else 3
                  (0x45008C00 : UInt32) ||| (sz <<< 22) |||
                    (zm.val.toUInt32 <<< 16) ||| (zn.val.toUInt32 <<< 5) |||
                    zd.val.toUInt32
              | .smeExt (.sqrdmlIdx subtract bits zda zn zm index) =>
                  if bits == 16 then
                    (0x44201000 : UInt32) |||
                      (((index >>> 2) &&& 1) <<< 22) |||
                      ((index &&& 3) <<< 19) |||
                      ((zm.val.toUInt32 &&& 7) <<< 16) |||
                      ((if subtract then (1 : UInt32) else 0) <<< 10) |||
                      (zn.val.toUInt32 <<< 5) ||| zda.val.toUInt32
                  else if bits == 32 then
                    (0x44A01000 : UInt32) ||| ((index &&& 3) <<< 19) |||
                      ((zm.val.toUInt32 &&& 7) <<< 16) |||
                      ((if subtract then (1 : UInt32) else 0) <<< 10) |||
                      (zn.val.toUInt32 <<< 5) ||| zda.val.toUInt32
                  else
                    (0x44E01000 : UInt32) |||
                      (((index &&& 1) <<< 20) |||
                      ((zm.val.toUInt32 &&& 15) <<< 16) |||
                      ((if subtract then (1 : UInt32) else 0) <<< 10) |||
                      (zn.val.toUInt32 <<< 5) ||| zda.val.toUInt32)
              | .sveFirstp bits xd pg pn =>
                  let sz : UInt32 :=
                    if bits == 8 then 0 else if bits == 16 then 1
                    else if bits == 32 then 2 else 3
                  (0x25218000 : UInt32) ||| (sz <<< 22) |||
                    ((pg &&& 0xF) <<< 10) ||| ((pn &&& 0xF) <<< 5) |||
                    xd.val.toUInt32
              | .svePredSubr bits pg zd zm =>
                  let sz : UInt32 :=
                    if bits == 8 then 0 else if bits == 16 then 1
                    else if bits == 32 then 2 else 3
                  (0x04000000 : UInt32) ||| (sz <<< 22) |||
                    ((3 : UInt32) <<< 16) ||| ((pg &&& 15) <<< 10) |||
                    (zm.val.toUInt32 <<< 5) ||| zd.val.toUInt32
              | .sveImmSubr shift8 bits zd imm8 =>
                  let sz : UInt32 :=
                    if bits == 8 then 0 else if bits == 16 then 1
                    else if bits == 32 then 2 else 3
                  (0x2523C000 : UInt32) ||| (sz <<< 22) |||
                    ((if shift8 then (1 : UInt32) else 0) <<< 13) |||
                    ((imm8 &&& 0xFF) <<< 5) ||| zd.val.toUInt32
              | .sveSatSubr unsigned bits pg zd zm =>
                  let sz : UInt32 :=
                    if bits == 8 then 0 else if bits == 16 then 1
                    else if bits == 32 then 2 else 3
                  (0x441E8000 : UInt32) ||| (sz <<< 22) |||
                    ((if unsigned then (1 : UInt32) else 0) <<< 16) |||
                    ((pg &&& 7) <<< 10) ||| (zm.val.toUInt32 <<< 5) |||
                    zd.val.toUInt32
              | .sveShiftLong unsigned top bits zd zn amount =>
                  let combined := bits + amount
                  let tsize := combined >>> 3
                  let tszHi := (tsize >>> 2) &&& 1
                  let tszLo := tsize &&& 3
                  (0x4500A000 : UInt32) ||| (tszHi <<< 22) |||
                    (tszLo <<< 19) ||| ((combined &&& 7) <<< 16) |||
                    ((if unsigned then (1 : UInt32) else 0) <<< 11) |||
                    ((if top then (1 : UInt32) else 0) <<< 10) |||
                    (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
              | .svePredUnpk hi pd pn =>
                  (if hi then (0x05314000 : UInt32)
                   else (0x05304000 : UInt32)) |||
                    ((pn &&& 0xF) <<< 5) ||| (pd &&& 0xF)
              | .sveRdffrs pd pg =>
                  (0x2558F000 : UInt32) ||| ((pg &&& 0xF) <<< 5) |||
                    (pd &&& 0xF)
              | .sveCnot merging bits pg zd zn =>
                  let sz : UInt32 :=
                    if bits == 8 then 0 else if bits == 16 then 1
                    else if bits == 32 then 2 else 3
                  (if merging then (0x041BA000 : UInt32)
                   else (0x040BA000 : UInt32)) |||
                    (sz <<< 22) ||| ((pg &&& 7) <<< 10) |||
                    (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
              | .svePtrues bits pattern pd =>
                  let sz : UInt32 :=
                    if bits == 8 then 0 else if bits == 16 then 1
                    else if bits == 32 then 2 else 3
                  (0x2519E000 : UInt32) ||| (sz <<< 22) |||
                    ((pattern &&& 0x1F) <<< 5) ||| (pd &&& 0xF)
              | .svePredLogicSetFlags op pd pg pn pm =>
                  let base : UInt32 :=
                    match op with
                    | .and => 0x25404000
                    | .orr => 0x25C04000
                    | .eor => 0x25404200
                    | .bic => 0x25404010
                    | .nand => 0x25C04210
                    | .nor => 0x25C04200
                    | .orn => 0x25C04010
                  base ||| ((pm &&& 0xF) <<< 16) ||| ((pg &&& 0xF) <<< 10)
                    ||| ((pn &&& 0xF) <<< 5) ||| (pd &&& 0xF)
              | .svePredBreak kind pd pg pn pm =>
                  let base : UInt32 :=
                    match kind with
                    | .brkas => 0x25504000
                    | .brkbs => 0x25D04000
                    | .brkn => 0x25184000
                    | .brkns => 0x25584000
                    | .brkpa => 0x2500C000
                    | .brkpb => 0x2500C010
                    | .brkpas => 0x2540C000
                    | .brkpbs => 0x2540C010
                  let pmBits : UInt32 :=
                    match kind with
                    | .brkpa | .brkpb | .brkpas | .brkpbs =>
                        ((pm &&& 0xF) <<< 16)
                    | _ => 0
                  base ||| pmBits ||| ((pg &&& 0xF) <<< 10) |||
                    ((pn &&& 0xF) <<< 5) ||| (pd &&& 0xF)
              | .vUnsignedEstimate isSqrt q vd vn =>
                  (if isSqrt then (0x2EA1C800 : UInt32)
                   else (0x0EA1C800 : UInt32)) |||
                    (if q then (0x40000000 : UInt32) else 0) |||
                    (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .vFp8Fmlall isElem sel index vd vn vm =>
                  if sel > 3 || vd.val >= 32 || vn.val >= 32 then 0
                  else if isElem then
                    if vm.val >= 8 || index > 15 then 0
                    else
                      let idxBits : UInt32 :=
                        (((index &&& 1) <<< 19) |||
                         (((index >>> 1) &&& 1) <<< 20) |||
                         (((index >>> 2) &&& 1) <<< 21) |||
                         (((index >>> 3) &&& 1) <<< 11))
                      (0x2F008000 : UInt32) |||
                        (if sel >= 2 then (0x40000000 : UInt32) else 0) |||
                        (if sel % 2 == 1 then (0x00400000 : UInt32) else 0) |||
                        idxBits ||| (vm.val.toUInt32 <<< 16) |||
                        (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
                  else if vm.val >= 32 then 0
                  else
                    (0x0E00C400 : UInt32) |||
                      (if sel >= 2 then (0x40000000 : UInt32) else 0) |||
                      (if sel % 2 == 1 then (0x00400000 : UInt32) else 0) |||
                      (vm.val.toUInt32 <<< 16) |||
                      (vn.val.toUInt32 <<< 5) ||| vd.val.toUInt32
              | .fnmul bits rd rn rm =>
                  if bits == 16 then
                    (0x1EE08800 : UInt32) ||| (rm.val.toUInt32 <<< 16) |||
                      (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
                  else if bits == 32 then
                    (0x1E208800 : UInt32) ||| (rm.val.toUInt32 <<< 16) |||
                      (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
                  else if bits == 64 then
                    (0x1E608800 : UInt32) ||| (rm.val.toUInt32 <<< 16) |||
                      (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
                  else 0
              | .tlbip isVa isInner rt rt2 =>
                  if !tlbipPairValid rt rt2 then 0
                  else
                    (0xD5488300 : UInt32) |||
                      (if isVa then (1 : UInt32) <<< 5 else 0) |||
                      (if isInner then (0 : UInt32) else (1 : UInt32) <<< 10) |||
                      (rt.val.toUInt32 &&& 31)
              | .tlbipOp op2 isInner rt rt2 =>
                  if !tlbipPairValid rt rt2 then 0
                  else if op2 >= 0x500 then
                    let idx := op2 - 0x500
                    let crm : UInt32 :=
                      if idx == 0 then 6 else if idx == 1 then 2 else 5
                    (0xD54C8000 : UInt32) ||| (crm <<< 8) |||
                      ((2 : UInt32) <<< 5) ||| (rt.val.toUInt32 &&& 31)
                  else if op2 >= 0x400 then
                    let variant := (op2 - 0x400) &&& 7
                    (0xD5488100 : UInt32) ||| (variant <<< 5) |||
                      (rt.val.toUInt32 &&& 31)
                  else if op2 >= 0x300 then
                    let idx := op2 - 0x300
                    let crm := (idx / 16) &&& 0xF
                    let variant := idx % 16
                    (0xD54C8000 : UInt32) ||| (crm <<< 8) |||
                      ((variant &&& 7) <<< 5) ||| (rt.val.toUInt32 &&& 31)
                  else if op2 >= 0x200 then
                    let idx := op2 - 0x200
                    let share := idx / 16
                    let variant := idx % 16
                    let crm : UInt32 :=
                      if share == 0 then 2 else if share == 1 then 5 else 6
                    (0xD54C8000 : UInt32) ||| (crm <<< 8) |||
                      ((variant &&& 7) <<< 5) ||| (rt.val.toUInt32 &&& 31)
                  else if op2 >= 0x100 then
                    let idx := op2 - 0x100
                    let share := idx / 16
                    let variant := idx % 16
                    let crm : UInt32 :=
                      if share == 0 then 2 else if share == 1 then 5 else 6
                    (0xD5488000 : UInt32) ||| ((crm &&& 0xF) <<< 8) |||
                      ((variant &&& 7) <<< 5) ||| (rt.val.toUInt32 &&& 31)
                  else
                    (0xD5488300 : UInt32) ||| ((op2 &&& 7) <<< 5) |||
                      (if isInner then (0 : UInt32) else (1 : UInt32) <<< 10) |||
                      (rt.val.toUInt32 &&& 31)
              | .ldiapp is64 postindex rt rt2 rn =>
                  if rt.val >= 32 || rt2.val >= 32 || rn.val >= 32 then 0
                  else
                    (0x99000800 : UInt32) |||
                      (if is64 then (0x40000000 : UInt32) else 0) |||
                      (0x00400000 : UInt32) |||
                      (if postindex then 0 else (0x1000 : UInt32)) |||
                      (rt2.val.toUInt32 <<< 16) |||
                      (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
              | .stilp is64 preindex rt rt2 rn =>
                  if rt.val >= 32 || rt2.val >= 32 || rn.val >= 32 then 0
                  else
                    (0x99000800 : UInt32) |||
                      (if is64 then (0x40000000 : UInt32) else 0) |||
                      (if preindex then 0 else (0x1000 : UInt32)) |||
                      (rt2.val.toUInt32 <<< 16) |||
                      (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
              | .rmif shift mask rn =>
                  if rn.val >= 32 then 0
                  else
                    (0xBA000400 : UInt32) ||| ((shift &&& 0x3F) <<< 15) |||
                      (rn.val.toUInt32 <<< 5) ||| (mask &&& 0xF)
              | .setf is16 rn =>
                  if rn.val >= 32 then 0
                  else
                    (0x3A00080D : UInt32) |||
                      (if is16 then (0x4000 : UInt32) else 0) |||
                      (rn.val.toUInt32 <<< 5)
              | .ldapr bits rt rn =>
                  if rt.val >= 32 || rn.val >= 32 ||
                      (bits != 8 && bits != 16 && bits != 32 && bits != 64) then 0
                  else
                    let sz : UInt32 :=
                      if bits == 8 then 0 else if bits == 16 then 1
                      else if bits == 32 then 2 else 3
                    (0x38BFC000 : UInt32) ||| (sz <<< 30) |||
                      (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
              | .ldapur bits signed is64 rt rn imm9 =>
                  if rt.val >= 32 || rn.val >= 32 then 0
                  else
                    let rest? : Option UInt32 :=
                      if bits == 64 && !signed && is64 then some 0xD9400000
                      else if bits == 32 && !signed && !is64 then some 0x99400000
                      else if bits == 8 && !signed && !is64 then some 0x19400000
                      else if bits == 16 && !signed && !is64 then some 0x59400000
                      else if bits == 8 && signed && is64 then some 0x19800000
                      else if bits == 8 && signed && !is64 then some 0x19C00000
                      else if bits == 16 && signed && is64 then some 0x59800000
                      else if bits == 16 && signed && !is64 then some 0x59C00000
                      else if bits == 32 && signed && is64 then some 0x99800000
                      else none
                    match rest? with
                    | none => 0
                    | some rest =>
                        rest ||| ((imm9 &&& 0x1FF) <<< 12) |||
                          (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
              | .stlur bits rt rn imm9 =>
                  if rt.val >= 32 || rn.val >= 32 then 0
                  else
                    let rest? : Option UInt32 :=
                      if bits == 64 then some 0xD9000000
                      else if bits == 32 then some 0x99000000
                      else if bits == 8 then some 0x19000000
                      else if bits == 16 then some 0x59000000
                      else none
                    match rest? with
                    | none => 0
                    | some rest =>
                        rest ||| ((imm9 &&& 0x1FF) <<< 12) |||
                          (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
              | .mops kind stage options rd rs rn =>
                  if rd.val >= 32 || rs.val >= 32 || rn.val >= 32 then 0
                  else
                    match kind with
                    | .cpy | .cpyf =>
                        let kindBit : UInt32 :=
                          if kind == .cpy then (1 : UInt32) <<< 26 else 0
                        let stageBits : UInt32 :=
                          match stage with
                          | .prologue => 0
                          | .main => (1 : UInt32) <<< 22
                          | .epilogue => (1 : UInt32) <<< 23
                        (0x19000400 : UInt32) ||| kindBit ||| stageBits |||
                          ((options &&& 0xF) <<< 12) |||
                          (rs.val.toUInt32 <<< 16) |||
                          (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
                    | .set | .setg =>
                        let kindBit : UInt32 :=
                          if kind == .setg then (1 : UInt32) <<< 26 else 0
                        let stageBits : UInt32 :=
                          match stage with
                          | .prologue => 0
                          | .main => (1 : UInt32) <<< 14
                          | .epilogue => (1 : UInt32) <<< 15
                        (0x19C00400 : UInt32) ||| kindBit ||| stageBits |||
                          ((options &&& 0x3) <<< 12) |||
                          (rs.val.toUInt32 <<< 16) |||
                          (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
              | .sveFp8Cvt kind zd zn =>
                  if zd.val >= 32 || zn.val >= 32 then 0
                  else
                    match kind with
                    | .f1cvt =>
                        (0x65083000 : UInt32) |||
                          (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
                    | .f2cvt =>
                        (0x65083400 : UInt32) |||
                          (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
                    | .bf1cvt =>
                        (0x65083800 : UInt32) |||
                          (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
                    | .bf2cvt =>
                        (0x65083C00 : UInt32) |||
                          (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
                    | .f1cvtlt =>
                        (0x65093000 : UInt32) |||
                          (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
                    | .f2cvtlt =>
                        (0x65093400 : UInt32) |||
                          (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
                    | .bf1cvtlt =>
                        (0x65093800 : UInt32) |||
                          (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
                    | .bf2cvtlt =>
                        (0x65093C00 : UInt32) |||
                          (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
                    | .fcvtn =>
                        if zn.val % 2 != 0 then 0
                        else (0x650A3000 : UInt32) |||
                          (UInt32.ofNat (zn.val / 2) <<< 6) |||
                          zd.val.toUInt32
                    | .fcvtnb =>
                        if zn.val % 2 != 0 then 0
                        else (0x650A3400 : UInt32) |||
                          (UInt32.ofNat (zn.val / 2) <<< 6) |||
                          zd.val.toUInt32
                    | .bfcvtn =>
                        if zn.val % 2 != 0 then 0
                        else (0x650A3800 : UInt32) |||
                          (UInt32.ofNat (zn.val / 2) <<< 6) |||
                          zd.val.toUInt32
                    | .fcvtnt =>
                        if zn.val % 2 != 0 then 0
                        else (0x650A3C00 : UInt32) |||
                          (UInt32.ofNat (zn.val / 2) <<< 6) |||
                          zd.val.toUInt32
              | .mop4 kind bits srcBits nreg mreg zn zm da =>
                  let u1 : Bool :=
                    match kind with
                    | .umop4a | .umop4s | .usmop4a | .usmop4s => true
                    | _ => false
                  let u2 : Bool :=
                    match kind with
                    | .umop4a | .umop4s | .sumop4a | .sumop4s => true
                    | _ => false
                  let isSub : Bool :=
                    match kind with
                    | .smop4s | .umop4s | .sumop4s | .usmop4s => true
                    | _ => false
                  let base? : Option UInt32 :=
                    if bits == 32 then
                      if srcBits == 8 then
                        some
                          (if u1 && u2 then 0x81208000
                           else if u1 then 0x81008000
                           else if u2 then 0x80208000
                           else 0x80008000)
                      else if srcBits == 16 then
                        if u1 && u2 then some 0x81008008
                        else if !u1 && !u2 then some 0x80008008
                        else none
                      else none
                    else if bits == 64 && srcBits == 16 then
                      some
                        (if u1 && u2 then 0xA1E00008
                         else if !u1 && !u2 then 0xA0C00008
                         else if !u1 && u2 then 0xA0E00008
                         else 0xA1C00008)
                    else none
                  match base? with
                  | none => 0
                  | some base =>
                      if (nreg != 1 && nreg != 2) ||
                          (mreg != 1 && mreg != 2) then 0
                      else if zn.val % 2 != 0 || zn.val >= 16 ||
                          zm.val < 16 || zm.val % 2 != 0 || zm.val >= 32 then 0
                      else if (bits == 64 && da >= 8) ||
                          (bits != 64 && da >= 4) then 0
                      else
                        base ||| (if isSub then (0x10 : UInt32) else 0) |||
                          (if nreg == 2 then (0x200 : UInt32) else 0) |||
                          (if mreg == 2 then (0x100000 : UInt32) else 0) |||
                          (UInt32.ofNat ((zn.val / 2) % 8) <<< 6) |||
                          (UInt32.ofNat (((zm.val - 16) / 2) % 8) <<< 17) |||
                          da
              | .stmopa kind srcBits zn zm zk index da =>
                  let base? : Option UInt32 :=
                    if srcBits == 8 then
                      match kind with
                      | .stmopa => some 0x80408000
                      | .utmopa => some 0x81608000
                      | .sutmopa => some 0x80608000
                      | .ustmopa => some 0x81408000
                    else if srcBits == 16 then
                      match kind with
                      | .stmopa => some 0x80408008
                      | .utmopa => some 0x81408008
                      | _ => none
                    else none
                  match base? with
                  | none => 0
                  | some base =>
                      if zn.val % 2 != 0 || zn.val >= 32 ||
                          index > 3 || da > 3 then 0
                      else
                        let k := zk.val
                        let kz? : Option UInt32 :=
                          if k >= 20 && k <= 23 then
                            some (((k - 20).toUInt32 &&& 3) <<< 10)
                          else if k >= 28 && k <= 31 then
                            some ((0x1000 : UInt32) ||| (((k - 28).toUInt32 &&& 3) <<< 10))
                          else none
                        match kz? with
                        | none => 0
                        | some kzBits =>
                            base ||| (zm.val.toUInt32 <<< 16) ||| kzBits |||
                              (UInt32.ofNat ((zn.val / 2) % 16) <<< 6) |||
                              ((index &&& 3) <<< 4) ||| (da &&& 3)
              | .tmop kind zn zm zk index da =>
                  let isH : Bool :=
                    match kind with | .ftmopaH | .bftmopaH => true | _ => false
                  let base : UInt32 :=
                    match kind with
                    | .ftmopaH => 0x81400008
                    | .ftmopaS => 0x80400000
                    | .bftmopaH => 0x81600008
                    | .ftmopaW => 0x81600000
                    | .bftmopaW => 0x81400000
                  if zn.val % 2 != 0 || zn.val >= 32 || index > 3 ||
                      (isH && da > 1) || da > 3 then 0
                  else
                    let k := zk.val
                    let kz? : Option UInt32 :=
                      if k >= 20 && k <= 23 then
                        some (((k - 20).toUInt32 &&& 3) <<< 10)
                      else if k >= 28 && k <= 31 then
                        some ((0x1000 : UInt32) |||
                          (((k - 28).toUInt32 &&& 3) <<< 10))
                      else none
                    match kz? with
                    | none => 0
                    | some kzBits =>
                        base ||| (zm.val.toUInt32 <<< 16) ||| kzBits |||
                          (UInt32.ofNat ((zn.val / 2) % 16) <<< 6) |||
                          ((index &&& 3) <<< 4) |||
                          (da &&& (if isH then 1 else 3))
              | .fpMop4 isBf isSub widening srcBits bits nreg mreg zn zm da =>
                  let srcOk : Bool :=
                    if widening then srcBits == 16 && bits == 32
                    else srcBits == bits &&
                      (bits == 16 || (bits == 32 && !isBf) ||
                       (bits == 64 && !isBf))
                  let base? : Option UInt32 :=
                    if !srcOk then none
                    else if widening then
                      some (if isBf then 0x81000000 else 0x81200000)
                    else if bits == 16 then
                      some (if isBf then 0x81200008 else 0x81000008)
                    else if bits == 32 then some 0x80000000
                    else if bits == 64 then some 0x80C00008
                    else none
                  let daMax : UInt32 :=
                    if bits == 64 then 8 else if bits == 32 then 4 else 2
                  match base? with
                  | none => 0
                  | some base =>
                      if (nreg != 1 && nreg != 2) ||
                          (mreg != 1 && mreg != 2) then 0
                      else if zn.val % 2 != 0 || zn.val >= 16 ||
                          zm.val < 16 || zm.val % 2 != 0 ||
                          zm.val >= 32 || da >= daMax then 0
                      else
                        base ||| (if isSub then (0x10 : UInt32) else 0) |||
                          (if nreg == 2 then (0x200 : UInt32) else 0) |||
                          (if mreg == 2 then (0x100000 : UInt32) else 0) |||
                          (UInt32.ofNat ((zn.val / 2) % 8) <<< 6) |||
                          (UInt32.ofNat (((zm.val - 16) / 2) % 8) <<< 17) |||
                          da
              | .fp8Mop4 bits nreg mreg zn zm da =>
                  let base? : Option UInt32 :=
                    if bits == 16 then some 0x80200008
                    else if bits == 32 then some 0x80200000
                    else none
                  let daMax : UInt32 := if bits == 16 then 2 else 4
                  match base? with
                  | none => 0
                  | some base =>
                      if (nreg != 1 && nreg != 2) ||
                          (mreg != 1 && mreg != 2) then 0
                      else if zn.val % 2 != 0 || zn.val >= 16 ||
                          zm.val < 16 || zm.val % 2 != 0 ||
                          zm.val >= 32 || da >= daMax then 0
                      else
                        base |||
                          (if nreg == 2 then (0x200 : UInt32) else 0) |||
                          (if mreg == 2 then (0x100000 : UInt32) else 0) |||
                          (UInt32.ofNat ((zn.val / 2) % 8) <<< 6) |||
                          (UInt32.ofNat (((zm.val - 16) / 2) % 8) <<< 17) |||
                          da
              | .fp8Tmop bits zn zm zk index da =>
                  let base? : Option UInt32 :=
                    if bits == 16 then some 0x80600008
                    else if bits == 32 then some 0x80600000
                    else none
                  let daMax : UInt32 := if bits == 16 then 2 else 4
                  match base? with
                  | none => 0
                  | some base =>
                      if zn.val % 2 != 0 || zn.val >= 32 || index > 3 ||
                          da >= daMax then 0
                      else
                        let k := zk.val
                        let kz? : Option UInt32 :=
                          if k >= 20 && k <= 23 then
                            some (((k - 20).toUInt32 &&& 3) <<< 10)
                          else if k >= 28 && k <= 31 then
                            some ((0x1000 : UInt32) |||
                              (((k - 28).toUInt32 &&& 3) <<< 10))
                          else none
                        match kz? with
                        | none => 0
                        | some kzBits =>
                            base ||| (zm.val.toUInt32 <<< 16) ||| kzBits |||
                              (UInt32.ofNat ((zn.val / 2) % 16) <<< 6) |||
                              ((index &&& 3) <<< 4) ||| da
              | .fp8Mopa bits tile pg1 pg2 zn zm =>
                  let base? : Option UInt32 :=
                    if bits == 16 then some 0x80A00008
                    else if bits == 32 then some 0x80A00000
                    else none
                  let daMax : UInt32 := if bits == 16 then 2 else 4
                  match base? with
                  | none => 0
                  | some base =>
                      if tile >= daMax || zn.val >= 32 || zm.val >= 32 then 0
                      else
                        base ||| (zm.val.toUInt32 <<< 16) |||
                          ((pg2 &&& 7) <<< 13) ||| ((pg1 &&& 7) <<< 10) |||
                          (zn.val.toUInt32 <<< 5) ||| tile
              | .fvdot kind wv offset zn zm index =>
                  let base : UInt32 :=
                    match kind with
                    | .f16 => 0xC1D01020
                    | .b32 => 0xC1D00800
                    | .t32 => 0xC1D00810
                    | .f16f32 => 0xC1500008
                  let maxIndex : UInt32 :=
                    match kind with | .f16 => 7 | _ => 3
                  if wv.val < 8 || wv.val >= 12 || offset > 7 ||
                      zn.val % 2 != 0 || zn.val >= 32 || zm.val >= 16 ||
                      index > maxIndex then 0
                  else
                    let idxBits : UInt32 :=
                      match kind with
                      | .f16 =>
                          (((index >>> 1) &&& 7) <<< 10) |||
                            ((index &&& 1) <<< 3)
                      | .f16f32 => (index &&& 3) <<< 10
                      | _ =>
                          (((index >>> 1) &&& 1) <<< 10) |||
                            ((index &&& 1) <<< 3)
                    base ||| (zm.val.toUInt32 <<< 16) |||
                      ((wv.val - 8).toUInt32 <<< 13) ||| idxBits |||
                      (UInt32.ofNat ((zn.val / 2) % 16) <<< 6) |||
                      (offset &&& 7)
              | .vdot kind wv offset zn zm index =>
                  let (base, fourReg, maxIndex) : UInt32 × Bool × UInt32 :=
                    match kind with
                    | .svdot32 => (0xC1508020, true, 3)
                    | .uvdot32 => (0xC1508030, true, 3)
                    | .usvdot32 => (0xC1508028, true, 3)
                    | .suvdot32 => (0xC1508038, true, 3)
                    | .svdot64 => (0xC1D08808, true, 1)
                    | .uvdot64 => (0xC1D08818, true, 1)
                    | .svdot2 => (0xC1500020, false, 3)
                    | .uvdot2 => (0xC1500030, false, 3)
                    | .bfvdot => (0xC1500018, false, 3)
                  if wv.val < 8 || wv.val >= 12 || offset > 7 ||
                      zm.val >= 16 || index > maxIndex || zn.val >= 32 then 0
                  else if fourReg && zn.val % 4 != 0 then 0
                  else if !fourReg && zn.val % 2 != 0 then 0
                  else
                    let znBits : UInt32 :=
                      if fourReg then
                        UInt32.ofNat (zn.val / 4) <<< 7
                      else
                        UInt32.ofNat (zn.val / 2) <<< 6
                    base ||| (zm.val.toUInt32 <<< 16) |||
                      ((wv.val - 8).toUInt32 <<< 13) |||
                      ((index &&& 3) <<< 10) |||
                      znBits ||| (offset &&& 7)
              | .fp8Cvt kind zd zn =>
                  let base : UInt32 :=
                    match kind with
                    | .fcvt16 => 0xC124E000
                    | .bfcvt16 => 0xC164E000
                    | .fcvt32 => 0xC134E000
                    | .fcvtn32 => 0xC134E020
                  let two := kind == .fcvt16 || kind == .bfcvt16
                  if zd.val >= 32 || zn.val >= 32 then 0
                  else if two then
                    if zn.val % 2 != 0 then 0
                    else base ||| (UInt32.ofNat (zn.val / 2) <<< 6) |||
                      zd.val.toUInt32
                  else
                    if zn.val % 4 != 0 then 0
                    else base ||| (UInt32.ofNat (zn.val / 4) <<< 7) |||
                      zd.val.toUInt32
              | .fp8Widen kind zd zn =>
                  let base : UInt32 :=
                    match kind with
                    | .f1cvt => 0xC126E000
                    | .f2cvt => 0xC1A6E000
                    | .f1cvtl => 0xC126E001
                    | .f2cvtl => 0xC1A6E001
                    | .bf1cvt => 0xC166E000
                    | .bf2cvt => 0xC1E6E000
                    | .bf1cvtl => 0xC166E001
                    | .bf2cvtl => 0xC1E6E001
                  if zd.val >= 32 || zn.val >= 32 || zd.val % 2 != 0 then 0
                  else base ||| (zn.val.toUInt32 <<< 5) |||
                    (UInt32.ofNat (zd.val / 2) <<< 1)
              | .fpCvtWiden kind zd zn =>
                  let base : UInt32 :=
                    match kind with
                    | .fcvt => 0xC1A0E000
                    | .fcvtl => 0xC1A0E001
                  if zd.val >= 32 || zn.val >= 32 || zd.val % 2 != 0 then 0
                  else base ||| (zn.val.toUInt32 <<< 5) |||
                    (UInt32.ofNat (zd.val / 2) <<< 1)
              | .fpCvtNarrow kind zd zn =>
                  let base : UInt32 :=
                    match kind with
                    | .fcvtn => 0xC120E020
                    | .bfcvt => 0xC160E000
                    | .bfcvtn => 0xC160E020
                  if zd.val >= 32 || zn.val >= 32 || zn.val % 2 != 0 then 0
                  else base ||| (UInt32.ofNat (zn.val / 2) <<< 6) |||
                    zd.val.toUInt32
              | .satNarrow kind nreg esize zd zn =>
                  if nreg == 2 then
                    if esize != 16 || zd.val >= 32 || zn.val >= 32 ||
                        zn.val % 2 != 0 then 0
                    else
                      let base? : Option UInt32 :=
                        match kind with
                        | .sqcvt => some 0xC123E000
                        | .sqcvtu => some 0xC163E000
                        | .uqcvt => some 0xC123E020
                        | _ => none
                      match base? with
                      | none => 0
                      | some base =>
                          base ||| (UInt32.ofNat (zn.val / 2) <<< 6) |||
                            zd.val.toUInt32
                  else if nreg == 4 then
                    if (esize != 8 && esize != 16) || zd.val >= 32 ||
                        zn.val >= 32 || zn.val % 4 != 0 then 0
                    else
                      let szBit : UInt32 := if esize == 16 then 0x800000 else 0
                      let base? : Option UInt32 :=
                        match kind with
                        | .sqcvt => some 0xC133E000
                        | .sqcvtn => some 0xC133E040
                        | .sqcvtu => some 0xC173E000
                        | .sqcvtun => some 0xC173E040
                        | .uqcvt => some 0xC133E020
                        | .uqcvtn => some 0xC133E060
                      match base? with
                      | none => 0
                      | some base =>
                          base ||| szBit |||
                            (UInt32.ofNat (zn.val / 4) <<< 7) ||| zd.val.toUInt32
                  else 0
              | .satShiftNarrow kind nreg esize shift zd zn =>
                  if nreg == 2 then
                    if esize != 16 || shift < 1 || shift > 16 ||
                        zd.val >= 32 || zn.val >= 32 ||
                        zn.val % 2 != 0 then 0
                    else
                      let base? : Option UInt32 :=
                        match kind with
                        | .sqrshr => some 0xC1E0D400
                        | .sqrshru => some 0xC1F0D400
                        | .uqrshr => some 0xC1E0D420
                        | _ => none
                      match base? with
                      | none => 0
                      | some base =>
                          let imm4 : UInt32 := 16 - shift
                          base ||| (imm4 <<< 16) |||
                            (UInt32.ofNat (zn.val / 2) <<< 6) |||
                            zd.val.toUInt32
                  else if nreg == 4 then
                    if (esize != 8 && esize != 16) || shift < 1 ||
                        (esize == 8 && shift > 32) ||
                        (esize == 16 && shift > 64) ||
                        zd.val >= 32 || zn.val >= 32 ||
                        zn.val % 4 != 0 then 0
                    else
                      let base? : Option UInt32 :=
                        match kind with
                        | .sqrshr => some 0xC120D800
                        | .sqrshrn => some 0xC120DC00
                        | .sqrshru => some 0xC120D840
                        | .sqrshrun => some 0xC120DC40
                        | .uqrshr => some 0xC120D820
                        | .uqrshrn => some 0xC120DC20
                      match base? with
                      | none => 0
                      | some base =>
                          let (tsize, imm5) : UInt32 × UInt32 :=
                            if esize == 8 then (1, 32 - shift)
                            else
                              let combined : UInt32 := 128 - shift
                              (combined / 32, combined % 32)
                          base ||| (tsize <<< 22) ||| (imm5 <<< 16) |||
                            (UInt32.ofNat (zn.val / 4) <<< 7) |||
                            zd.val.toUInt32
                  else 0
              | .strided isStore bits nreg pg rn rt off =>
                  if nreg != 2 && nreg != 4 then 0
                  else
                    let msz : UInt32 :=
                      if bits == 8 then 0 else if bits == 16 then 1
                      else if bits == 32 then 2 else 3
                    let nregBit : UInt32 :=
                      if nreg == 4 then 0x8000 else 0
                    let tBit : UInt32 := if rt.val >= 16 then 0x10 else 0
                    let ztBits : UInt32 :=
                      if nreg == 4 then UInt32.ofNat (rt.val % 4)
                      else UInt32.ofNat (rt.val % 8)
                    let pgBits : UInt32 := (pg - 8) &&& 7
                    let common : UInt32 := (msz <<< 13) ||| nregBit |||
                      (pgBits <<< 10) ||| (rn.val.toUInt32 <<< 5) |||
                      tBit ||| ztBits
                    match off with
                    | .imm imm4 =>
                        let high : UInt32 :=
                          if isStore then 0xA1600000 else 0xA1400000
                        high ||| ((imm4 &&& 0xF) <<< 16) ||| common
                    | .reg rm =>
                        let high : UInt32 :=
                          if isStore then 0xA1200000 else 0xA1000000
                        high ||| (rm.val.toUInt32 <<< 16) ||| common
              | .stridedNt isStore bits nreg pg rn rt off =>
                  if nreg != 2 && nreg != 4 then 0
                  else
                    let msz : UInt32 :=
                      if bits == 8 then 0 else if bits == 16 then 1
                      else if bits == 32 then 2 else 3
                    let nregBit : UInt32 :=
                      if nreg == 4 then 0x8000 else 0
                    let tBit : UInt32 := if rt.val >= 16 then 0x10 else 0
                    let ztBits : UInt32 :=
                      if nreg == 4 then UInt32.ofNat (rt.val % 4)
                      else UInt32.ofNat (rt.val % 8)
                    let pgBits : UInt32 := (pg - 8) &&& 7
                    let common : UInt32 := (msz <<< 13) ||| nregBit |||
                      (pgBits <<< 10) ||| (rn.val.toUInt32 <<< 5) |||
                      tBit ||| ztBits
                    match off with
                    | .imm imm4 =>
                        let high : UInt32 :=
                          if isStore then 0xA1600008 else 0xA1400008
                        high ||| ((imm4 &&& 0xF) <<< 16) ||| common
                    | .reg rm =>
                        let high : UInt32 :=
                          if isStore then 0xA1200008 else 0xA1000008
                        high ||| (rm.val.toUInt32 <<< 16) ||| common
              | .multiVec zzw op bits nreg dn zm =>
                  if nreg != 2 && nreg != 4 then 0
                  else
                    let fpOp :=
                      match op with
                      | .fmax | .fmin | .fmaxnm | .fminnm | .fscale => true
                      | .famax | .famin => true
                      | _ => false
                    let bfOp :=
                      match op with
                      | .bfmax | .bfmin | .bfmaxnm | .bfminnm | .bfscale => true
                      | _ => false
                    if fpOp && bits != 16 && bits != 32 && bits != 64 then 0
                    else if bfOp && bits != 16 then 0
                    else
                      let opLow? : Option UInt32 :=
                        match op with
                        | .add => if zzw then none else some 0xA300
                        | .smax => some (if zzw then 0xB000 else 0xA000)
                        | .smin => some (if zzw then 0xB020 else 0xA020)
                        | .umax => some (if zzw then 0xB001 else 0xA001)
                        | .umin => some (if zzw then 0xB021 else 0xA021)
                        | .sqdmulh => some (if zzw then 0xB400 else 0xA400)
                        | .srshl => some (if zzw then 0xB220 else 0xA220)
                        | .urshl => some (if zzw then 0xB221 else 0xA221)
                        | .fmax | .bfmax => some (if zzw then 0xB100 else 0xA100)
                        | .fmin | .bfmin => some (if zzw then 0xB101 else 0xA101)
                        | .fmaxnm | .bfmaxnm => some (if zzw then 0xB120 else 0xA120)
                        | .fminnm | .bfminnm => some (if zzw then 0xB121 else 0xA121)
                        | .fscale | .bfscale => some (if zzw then 0xB180 else 0xA180)
                        | .famax => if zzw then some 0xB140 else none
                        | .famin => if zzw then some 0xB141 else none
                      match opLow? with
                      | none => 0
                      | some opLow =>
                          let msz : UInt32 :=
                            if bfOp then 0
                            else if bits == 8 then 0 else if bits == 16 then 1
                            else if bits == 32 then 2 else 3
                          let nregBit : UInt32 :=
                            if nreg == 4 then 0x800 else 0
                          let dnBits : UInt32 :=
                            if nreg == 2 then
                              UInt32.ofNat (dn.val / 2) <<< 1
                            else
                              UInt32.ofNat (dn.val / 4) <<< 2
                          let zmBits : UInt32 :=
                            if zzw then
                              if nreg == 2 then
                                UInt32.ofNat (zm.val / 2) <<< 17
                              else
                                UInt32.ofNat (zm.val / 4) <<< 18
                            else
                              zm.val.toUInt32 <<< 16
                          (0xC1200000 : UInt32) ||| (msz <<< 22) ||| zmBits |||
                            opLow ||| nregBit ||| dnBits
              | .multiVec3 zzw op bits nreg zd zn zm =>
                  if nreg != 2 && nreg != 4 then 0
                  else
                    let msz? : Option UInt32 :=
                      match op with
                      | .fmul =>
                          if bits == 16 then some 1
                          else if bits == 32 then some 2
                          else if bits == 64 then some 3 else none
                      | .bfmul => if bits == 16 then some 0 else none
                    match msz? with
                    | none => 0
                    | some msz =>
                        let nregBit : UInt32 :=
                          if nreg == 4 then 0x10000 else 0
                        let opLow : UInt32 := if zzw then 0xE400 else 0xE800
                        let zmBits : UInt32 :=
                          if zzw then
                            if nreg == 2 then
                              UInt32.ofNat (zm.val / 2) <<< 17
                            else
                              UInt32.ofNat (zm.val / 4) <<< 18
                          else
                            zm.val.toUInt32 <<< 17
                        let znBits : UInt32 :=
                          if nreg == 2 then
                            UInt32.ofNat (zn.val / 2) <<< 6
                          else
                            UInt32.ofNat (zn.val / 4) <<< 7
                        let zdBits : UInt32 :=
                          if nreg == 2 then
                            UInt32.ofNat (zd.val / 2) <<< 1
                          else
                            UInt32.ofNat (zd.val / 4) <<< 2
                        (0xC1200000 : UInt32) ||| (msz <<< 22) ||| zmBits |||
                          opLow ||| nregBit ||| znBits ||| zdBits
              | .clamp kind bits nreg zd zn zm =>
                  if nreg != 2 && nreg != 4 then 0
                  else
                    let msz? : Option UInt32 :=
                      match kind with
                      | .fclamp =>
                          if bits == 16 then some 1
                          else if bits == 32 then some 2
                          else if bits == 64 then some 3 else none
                      | .bfclamp => if bits == 16 then some 0 else none
                      | .sclamp | .uclamp =>
                          if bits == 8 then some 0
                          else if bits == 16 then some 1
                          else if bits == 32 then some 2
                          else if bits == 64 then some 3 else none
                    match msz? with
                    | none => 0
                    | some msz =>
                        let opLow : UInt32 :=
                          match kind with
                          | .fclamp | .bfclamp => 0xC000
                          | .sclamp => 0xC400
                          | .uclamp => 0xC401
                        let nregBit : UInt32 :=
                          if nreg == 4 then 0x800 else 0
                        let zdBits : UInt32 :=
                          if nreg == 2 then
                            UInt32.ofNat (zd.val / 2) <<< 1
                          else
                            UInt32.ofNat (zd.val / 4) <<< 2
                        let znBits : UInt32 := zn.val.toUInt32 <<< 5
                        let zmBits : UInt32 := zm.val.toUInt32 <<< 16
                        (0xC1200000 : UInt32) ||| (msz <<< 22) ||| zmBits |||
                          znBits ||| opLow ||| nregBit ||| zdBits
              | .cvt kind nreg zd zn =>
                  if nreg != 2 && nreg != 4 then 0
                  else
                    let base : UInt32 :=
                      match kind with
                      | .fcvtzs => if nreg == 2 then 0xC121E000 else 0xC131E000
                      | .fcvtzu => if nreg == 2 then 0xC121E020 else 0xC131E020
                      | .scvtf => if nreg == 2 then 0xC122E000 else 0xC132E000
                      | .ucvtf => if nreg == 2 then 0xC122E020 else 0xC132E020
                      | .frinta => if nreg == 2 then 0xC1ACE000 else 0xC1BCE000
                      | .frintm => if nreg == 2 then 0xC1AAE000 else 0xC1BAE000
                      | .frintn => if nreg == 2 then 0xC1A8E000 else 0xC1B8E000
                      | .frintp => if nreg == 2 then 0xC1A9E000 else 0xC1B9E000
                    let znBits : UInt32 :=
                      if nreg == 2 then
                        UInt32.ofNat (zn.val / 2) <<< 6
                      else
                        UInt32.ofNat (zn.val / 4) <<< 7
                    let zdBits : UInt32 :=
                      if nreg == 2 then
                        UInt32.ofNat (zd.val / 2) <<< 1
                      else
                        UInt32.ofNat (zd.val / 4) <<< 2
                    base ||| znBits ||| zdBits
              | .unpk kind bits nreg zd zn =>
                  if nreg != 2 && nreg != 4 then 0
                  else if bits != 16 && bits != 32 && bits != 64 then 0
                  else
                    let msz : UInt32 :=
                      if bits == 16 then 1 else if bits == 32 then 2 else 3
                    let uBit : UInt32 :=
                      match kind with
                      | .sunpk => 0
                      | .uunpk => 1
                    let nregBit : UInt32 :=
                      if nreg == 4 then 0x100000 else 0
                    let znBits : UInt32 :=
                      if nreg == 2 then zn.val.toUInt32 <<< 5
                      else UInt32.ofNat (zn.val / 2) <<< 6
                    let zdBits : UInt32 :=
                      if nreg == 2 then
                        UInt32.ofNat (zd.val / 2) <<< 1
                      else
                        UInt32.ofNat (zd.val / 4) <<< 2
                    (0xC125E000 : UInt32) ||| (msz <<< 22) ||| nregBit |||
                      uBit ||| znBits ||| zdBits
              | .zipUzp kind bits nreg zd zn zm =>
                  if nreg != 2 && nreg != 4 then 0
                  else if bits != 8 && bits != 16 && bits != 32 &&
                      bits != 64 && bits != 128 then 0
                  else
                    let kindBit : UInt32 :=
                      match kind with
                      | .zip => 0
                      | .uzp => 1
                    if nreg == 2 then
                      let base : UInt32 :=
                        if bits == 128 then 0xC120D400
                        else
                          let msz : UInt32 :=
                            if bits == 8 then 0 else if bits == 16 then 1
                            else if bits == 32 then 2 else 3
                          (0xC120D000 : UInt32) ||| (msz <<< 22)
                      let zmBits : UInt32 := zm.val.toUInt32 <<< 16
                      let znBits : UInt32 := zn.val.toUInt32 <<< 5
                      let zdBits : UInt32 :=
                        UInt32.ofNat (zd.val / 2) <<< 1
                      base ||| kindBit ||| zmBits ||| znBits ||| zdBits
                    else
                      let base : UInt32 :=
                        if bits == 128 then 0xC137E000
                        else
                          let msz : UInt32 :=
                            if bits == 8 then 0 else if bits == 16 then 1
                            else if bits == 32 then 2 else 3
                          (0xC136E000 : UInt32) ||| (msz <<< 22)
                      let znBits : UInt32 :=
                        UInt32.ofNat (zn.val / 4) <<< 7
                      let zdBits : UInt32 :=
                        UInt32.ofNat (zd.val / 4) <<< 2
                      base ||| (kindBit <<< 1) ||| znBits ||| zdBits
              | .zaArith kind form bits nreg wv offset zn zm =>
                  if nreg != 2 && nreg != 4 then 0
                  else if bits != 32 && bits != 64 then 0
                  else
                    let base : UInt32 :=
                      match form with
                      | .zzv =>
                          if nreg == 2 then 0xC1201810 else 0xC1301810
                      | .zzw =>
                          if nreg == 2 then 0xC1A01810 else 0xC1A11810
                      | .zw =>
                          if nreg == 2 then 0xC1A01C10 else 0xC1A11C10
                    let szBit : UInt32 := if bits == 64 then (1 : UInt32) <<< 22 else 0
                    let opBit : UInt32 :=
                      match kind with
                      | .add => 0
                      | .sub => 8
                    let wvBits : UInt32 :=
                      if wv.val >= 8 && wv.val < 12 then
                        (wv.val - 8).toUInt32 <<< 13
                      else 0
                    let offBits : UInt32 := offset &&& 7
                    let znBits : UInt32 :=
                      match form with
                      | .zzv => zn.val.toUInt32 <<< 5
                      | .zzw =>
                          if nreg == 2 then
                            UInt32.ofNat ((zn.val / 2) % 16) <<< 6
                          else
                            UInt32.ofNat ((zn.val / 4) % 8) <<< 7
                      | .zw => 0
                    let zmBits : UInt32 :=
                      match form with
                      | .zzv => UInt32.ofNat (zm.val % 16) <<< 16
                      | .zzw =>
                          if nreg == 2 then
                            UInt32.ofNat ((zm.val / 2) % 16) <<< 17
                          else
                            UInt32.ofNat ((zm.val / 4) % 8) <<< 18
                      | .zw =>
                          if nreg == 2 then
                            UInt32.ofNat ((zm.val / 2) % 16) <<< 6
                          else
                            UInt32.ofNat ((zm.val / 4) % 8) <<< 7
                    base ||| szBit ||| opBit ||| wvBits ||| offBits |||
                      znBits ||| zmBits
              | .zaDot kind form bits nreg wv offset zn zm =>
                  if nreg != 2 && nreg != 4 then 0
                  else
                    let base? : Option UInt32 :=
                      match kind with
                      | .sdot | .udot | .sudot | .usdot =>
                          let isMixed := kind == .sudot || kind == .usdot
                          if (isMixed && bits != 32) ||
                              (!isMixed && bits != 32 && bits != 64) then none
                          else if kind == .sudot && form == .zzw then none
                          else
                            let szBit : UInt32 :=
                              if bits == 64 then (1 : UInt32) <<< 22 else 0
                            let uBit : UInt32 :=
                              match kind with
                              | .udot | .sudot => 0x10
                              | _ => 0
                            let sBit : UInt32 :=
                              match kind with
                              | .sudot | .usdot => 0x8
                              | _ => 0
                            match form with
                            | .zzv =>
                                some ((if nreg == 2 then 0xC1201400
                                       else 0xC1301400) ||| szBit ||| uBit |||
                                  sBit)
                            | .zzw =>
                                some ((if nreg == 2 then 0xC1A01400
                                       else 0xC1A11400) ||| szBit ||| uBit |||
                                  sBit)
                      | .bfdot =>
                          if bits != 32 then none
                          else
                            match form with
                            | .zzv =>
                                some (if nreg == 2 then 0xC1201010
                                      else 0xC1301010)
                            | .zzw =>
                                some (if nreg == 2 then 0xC1A01010
                                      else 0xC1A11010)
                      | .fdot =>
                          if bits != 32 then none
                          else
                            match form with
                            | .zzv =>
                                some (if nreg == 2 then 0xC1201000
                                      else 0xC1301000)
                            | .zzw =>
                                some (if nreg == 2 then 0xC1A01000
                                      else 0xC1A11000)
                      | .fp8dot16 =>
                          if bits != 16 then none
                          else
                            match form with
                            | .zzv =>
                                some (if nreg == 2 then 0xC1201008
                                      else 0xC1301008)
                            | .zzw =>
                                some (if nreg == 2 then 0xC1A01020
                                      else 0xC1A11020)
                      | .fp8dot32 =>
                          if bits != 32 then none
                          else
                            match form with
                            | .zzv =>
                                some (if nreg == 2 then 0xC1201018
                                      else 0xC1301018)
                            | .zzw =>
                                some (if nreg == 2 then 0xC1A01030
                                      else 0xC1A11030)
                    match base? with
                    | none => 0
                    | some base =>
                        let wvBits : UInt32 :=
                          if wv.val >= 8 && wv.val < 12 then
                            (wv.val - 8).toUInt32 <<< 13
                          else 0
                        let offBits : UInt32 := offset &&& 7
                        let znBits : UInt32 :=
                          match form with
                          | .zzv => zn.val.toUInt32 <<< 5
                          | .zzw =>
                              if nreg == 2 then
                                UInt32.ofNat ((zn.val / 2) % 16) <<< 6
                              else
                                UInt32.ofNat ((zn.val / 4) % 8) <<< 7
                        let zmBits : UInt32 :=
                          match form with
                          | .zzv => UInt32.ofNat (zm.val % 16) <<< 16
                          | .zzw =>
                              if nreg == 2 then
                                UInt32.ofNat ((zm.val / 2) % 16) <<< 17
                              else
                                UInt32.ofNat ((zm.val / 4) % 8) <<< 18
                        base ||| wvBits ||| offBits ||| znBits ||| zmBits
              | .zaDotIdx kind nreg wv offset zn zm index =>
                  let base? : Option UInt32 :=
                    match kind with
                    | .sudot =>
                        if nreg == 2 then some 0xC1501038
                        else if nreg == 4 then some 0xC1509038
                        else none
                    | .usdot =>
                        if nreg == 2 then some 0xC1501028
                        else if nreg == 4 then some 0xC1509028
                        else none
                    | _ => none
                  match base? with
                  | none => 0
                  | some base =>
                      if index > 3 || wv.val < 8 || wv.val >= 12 then 0
                      else
                        let wvBits : UInt32 :=
                          (wv.val - 8).toUInt32 <<< 13
                        let offBits : UInt32 := offset &&& 7
                        let zmBits : UInt32 :=
                          UInt32.ofNat (zm.val % 16) <<< 16
                        let znBits : UInt32 :=
                          if nreg == 2 then
                            UInt32.ofNat ((zn.val / 2) % 16) <<< 6
                          else
                            UInt32.ofNat ((zn.val / 4) % 8) <<< 7
                        let idxBits : UInt32 := (index &&& 3) <<< 10
                        base ||| wvBits ||| offBits ||| znBits ||| zmBits |||
                          idxBits
              | .zaFma kind form bits nreg wv offset zn zm =>
                  if nreg != 2 && nreg != 4 then 0
                  else
                    let base? : Option UInt32 :=
                      match kind with
                      | .fmla | .fmls =>
                          if bits != 32 && bits != 64 then none
                          else
                            let szBit : UInt32 :=
                              if bits == 64 then (1 : UInt32) <<< 22 else 0
                            let opBit : UInt32 :=
                              match kind with | .fmls => 8 | _ => 0
                            match form with
                            | .zzv =>
                                some ((if nreg == 2 then 0xC1201800
                                       else 0xC1301800) ||| szBit ||| opBit)
                            | .zzw =>
                                some ((if nreg == 2 then 0xC1A01800
                                       else 0xC1A11800) ||| szBit ||| opBit)
                      | .fmlaHalf | .fmlsHalf =>
                          if bits != 16 then none
                          else
                            let isSub :=
                              match kind with | .fmlsHalf => true | _ => false
                            match form with
                            | .zzv =>
                                some ((if nreg == 2 then 0xC1201C00
                                       else 0xC1301C00) |||
                                      (if isSub then (8 : UInt32) else 0))
                            | .zzw =>
                                some ((if nreg == 2 then 0xC1A01008
                                       else 0xC1A11008) |||
                                      (if isSub then (0x10 : UInt32) else 0))
                      | .bfmla | .bfmls =>
                          if bits != 16 then none
                          else
                            let isSub :=
                              match kind with | .bfmls => true | _ => false
                            match form with
                            | .zzv =>
                                some ((if nreg == 2 then 0xC1601C00
                                       else 0xC1701C00) |||
                                      (if isSub then (8 : UInt32) else 0))
                            | .zzw =>
                                some ((if nreg == 2 then 0xC1E01008
                                       else 0xC1E11008) |||
                                      (if isSub then (0x10 : UInt32) else 0))
                    match base? with
                    | none => 0
                    | some base =>
                        let wvBits : UInt32 :=
                          if wv.val >= 8 && wv.val < 12 then
                            (wv.val - 8).toUInt32 <<< 13
                          else 0
                        let offBits : UInt32 := offset &&& 7
                        let znBits : UInt32 :=
                          match form with
                          | .zzv => zn.val.toUInt32 <<< 5
                          | .zzw =>
                              if nreg == 2 then
                                UInt32.ofNat ((zn.val / 2) % 16) <<< 6
                              else
                                UInt32.ofNat ((zn.val / 4) % 8) <<< 7
                        let zmBits : UInt32 :=
                          match form with
                          | .zzv => UInt32.ofNat (zm.val % 16) <<< 16
                          | .zzw =>
                              if nreg == 2 then
                                UInt32.ofNat ((zm.val / 2) % 16) <<< 17
                              else
                                UInt32.ofNat ((zm.val / 4) % 8) <<< 18
                        base ||| wvBits ||| offBits ||| znBits ||| zmBits
              | .zaFmaIdx kind bits nreg wv offset zn zm index =>
                  if nreg != 2 && nreg != 4 then 0
                  else
                    let isBf : Bool :=
                      match kind with | .bfmla | .bfmls => true | _ => false
                    let isHalf : Bool :=
                      match kind with
                      | .fmlaHalf | .fmlsHalf => true
                      | _ => false
                    let isSub : Bool :=
                      match kind with
                      | .fmls | .fmlsHalf | .bfmls => true
                      | _ => false
                    let validBits : Bool :=
                      if isBf || isHalf then bits == 16
                      else bits == 32 || bits == 64
                    let base? : Option UInt32 :=
                      if !validBits then none
                      else if isBf then
                        some ((if nreg == 2 then 0xC1101020
                               else 0xC1109020) |||
                              (if isSub then (0x10 : UInt32) else 0))
                      else if isHalf then
                        some ((if nreg == 2 then 0xC1101000
                               else 0xC1109000) |||
                              (if isSub then (0x10 : UInt32) else 0))
                      else if bits == 32 then
                        some ((if nreg == 2 then 0xC1500000
                               else 0xC1508000) |||
                              (if isSub then (0x10 : UInt32) else 0))
                      else
                        some ((if nreg == 2 then 0xC1D00000
                               else 0xC1D08000) |||
                              (if isSub then (0x10 : UInt32) else 0))
                    let maxIndex : UInt32 :=
                      if bits == 16 then 7 else if bits == 32 then 3 else 1
                    match base? with
                    | none => 0
                    | some base =>
                        if index > maxIndex then 0
                        else
                          let wvBits : UInt32 :=
                            if wv.val >= 8 && wv.val < 12 then
                              (wv.val - 8).toUInt32 <<< 13
                            else 0
                          let offBits : UInt32 := offset &&& 7
                          let znBits : UInt32 :=
                            if nreg == 2 then
                              UInt32.ofNat ((zn.val / 2) % 16) <<< 6
                            else
                              UInt32.ofNat ((zn.val / 4) % 8) <<< 7
                          let zmBits : UInt32 :=
                            UInt32.ofNat (zm.val % 16) <<< 16
                          let idxBits : UInt32 :=
                            if bits == 16 then
                              (((index >>> 1) &&& 3) <<< 10) |||
                                ((index &&& 1) <<< 3)
                            else if bits == 32 then
                              (index &&& 3) <<< 10
                            else
                              (index &&& 1) <<< 10
                          base ||| wvBits ||| offBits ||| znBits ||| zmBits |||
                            idxBits
              | .zaFpArith kind bits nreg wv offset zm =>
                  if nreg != 2 && nreg != 4 then 0
                  else
                    let base? : Option UInt32 :=
                      match kind with
                      | .fadd | .fsub =>
                          if bits != 32 && bits != 64 then none
                          else
                            let szBit : UInt32 :=
                              if bits == 64 then (1 : UInt32) <<< 22 else 0
                            let subBit : UInt32 :=
                              match kind with | .fsub => 8 | _ => 0
                            some ((if nreg == 2 then 0xC1A01C00
                                   else 0xC1A11C00) ||| szBit ||| subBit)
                      | .bfadd | .bfsub =>
                          if bits != 16 then none
                          else
                            let subBit : UInt32 :=
                              match kind with | .bfsub => 8 | _ => 0
                            some ((if nreg == 2 then 0xC1E41C00
                                   else 0xC1E51C00) ||| subBit)
                    match base? with
                    | none => 0
                    | some base =>
                        let wvBits : UInt32 :=
                          if wv.val >= 8 && wv.val < 12 then
                            (wv.val - 8).toUInt32 <<< 13
                          else 0
                        let offBits : UInt32 := offset &&& 7
                        let zmBits : UInt32 :=
                          if nreg == 2 then
                            UInt32.ofNat ((zm.val / 2) % 16) <<< 6
                          else
                            UInt32.ofNat ((zm.val / 4) % 8) <<< 7
                        base ||| wvBits ||| offBits ||| zmBits
              | .zaWide kind form nreg wv offset zn zm =>
                  let base? : Option UInt32 :=
                    match form with
                    | .zzv =>
                        if nreg == 1 then some 0xC1600C00
                        else if nreg == 2 then some 0xC1600800
                        else if nreg == 4 then some 0xC1700800
                        else none
                    | .zzw =>
                        if nreg == 2 then some 0xC1E00800
                        else if nreg == 4 then some 0xC1E10800
                        else none
                  let uBit : UInt32 :=
                    match kind with
                    | .umlal | .umlsl | .sumlal => 0x10
                    | _ => 0
                  let sBit : UInt32 :=
                    match kind with
                    | .smlsl | .umlsl => 0x8
                    | _ => 0
                  match base? with
                  | none => 0
                  | some base =>
                      let wvBits : UInt32 :=
                        if wv.val >= 8 && wv.val < 12 then
                          (wv.val - 8).toUInt32 <<< 13
                        else 0
                      let offBits : UInt32 :=
                        if nreg == 1 then (offset / 2) &&& 7
                        else (offset / 2) &&& 3
                      let (znBits, zmBits) : UInt32 × UInt32 :=
                        match form with
                        | .zzv =>
                            (UInt32.ofNat (zn.val % 32) <<< 5,
                              UInt32.ofNat (zm.val % 16) <<< 16)
                        | .zzw =>
                            if nreg == 2 then
                              (UInt32.ofNat ((zn.val / 2) % 16) <<< 6,
                                UInt32.ofNat ((zm.val / 2) % 16) <<< 17)
                            else
                              (UInt32.ofNat ((zn.val / 4) % 8) <<< 7,
                                UInt32.ofNat ((zm.val / 4) % 8) <<< 18)
                      base ||| uBit ||| sBit ||| wvBits ||| offBits |||
                        znBits ||| zmBits
              | .smeExt (.zaBfmlal isSub form nreg wv offset zn zm) =>
                  encodeZaBfmlal isSub form nreg wv offset zn zm
              | .smeExt (.zaBfmlalIdx isSub nreg wv offset zn zm index) =>
                  encodeZaBfmlalIdx isSub nreg wv offset zn zm index
              | .zaFmlal kind form nreg wv offset zn zm =>
                  let base? : Option UInt32 :=
                    match form with
                    | .zzv =>
                        if nreg == 1 then some 0xC1200C00
                        else if nreg == 2 then some 0xC1200800
                        else if nreg == 4 then some 0xC1300800
                        else none
                    | .zzw =>
                        if nreg == 2 then some 0xC1A00800
                        else if nreg == 4 then some 0xC1A10800
                        else none
                  let sBit : UInt32 :=
                    match kind with | .fmlsl => 8 | _ => 0
                  match base? with
                  | none => 0
                  | some base =>
                      let wvBits : UInt32 :=
                        if wv.val >= 8 && wv.val < 12 then
                          (wv.val - 8).toUInt32 <<< 13
                        else 0
                      let offBits : UInt32 :=
                        if nreg == 1 then (offset / 2) &&& 7
                        else (offset / 2) &&& 3
                      let (znBits, zmBits) : UInt32 × UInt32 :=
                        match form with
                        | .zzv =>
                            (UInt32.ofNat (zn.val % 32) <<< 5,
                              UInt32.ofNat (zm.val % 16) <<< 16)
                        | .zzw =>
                            if nreg == 2 then
                              (UInt32.ofNat ((zn.val / 2) % 16) <<< 6,
                                UInt32.ofNat ((zm.val / 2) % 16) <<< 17)
                            else
                              (UInt32.ofNat ((zn.val / 4) % 8) <<< 7,
                                UInt32.ofNat ((zm.val / 4) % 8) <<< 18)
                      base ||| sBit ||| wvBits ||| offBits ||| znBits ||| zmBits
              | .zaFmlalF8 form nreg wv offset zn zm =>
                  let wvOk := wv.val >= 8 && wv.val < 12
                  let base? : Option UInt32 :=
                    match form with
                    | .zzv =>
                        if nreg == 1 then some 0xC1300C00
                        else if nreg == 2 then some 0xC1200804
                        else if nreg == 4 then some 0xC1300804
                        else none
                    | .zzw =>
                        if nreg == 2 then some 0xC1A00820
                        else if nreg == 4 then some 0xC1A10820
                        else none
                  match base? with
                  | none => 0
                  | some base =>
                      if !wvOk || offset % 2 != 0 || offset > 14 ||
                          zn.val >= 32 || zm.val >= 32 then 0
                      else
                        let wvBits : UInt32 :=
                          (wv.val - 8).toUInt32 <<< 13
                        let offField : UInt32 :=
                          if nreg == 1 then (offset / 2) &&& 7
                          else (offset / 2) &&& 3
                        match form with
                        | .zzv =>
                            base ||| (zm.val.toUInt32 <<< 16) ||| wvBits |||
                              (zn.val.toUInt32 <<< 5) ||| offField
                        | .zzw =>
                            if nreg == 2 then
                              if zn.val % 2 != 0 || zm.val % 2 != 0 then 0
                              else
                                base ||| ((zm.val / 2).toUInt32 <<< 17) |||
                                  wvBits |||
                                  ((zn.val / 2).toUInt32 <<< 6) ||| offField
                            else
                              if zn.val % 4 != 0 || zm.val % 4 != 0 then 0
                              else
                                base ||| ((zm.val / 4).toUInt32 <<< 18) |||
                                  wvBits |||
                                  ((zn.val / 4).toUInt32 <<< 7) ||| offField
              | .zaFmlalF8Idx nreg wv offset zn zm index =>
                  let base? : Option UInt32 :=
                    if nreg == 1 then some 0xC1C00000
                    else if nreg == 2 then some 0xC1901030
                    else if nreg == 4 then some 0xC1909020
                    else none
                  let maxIndex : UInt32 := 15
                  match base? with
                  | none => 0
                  | some base =>
                      if wv.val < 8 || wv.val >= 12 || offset % 2 != 0 ||
                          offset > 14 || zm.val >= 16 || zn.val >= 32 ||
                          index > maxIndex then 0
                      else
                        let wvBits : UInt32 :=
                          (wv.val - 8).toUInt32 <<< 13
                        let offField : UInt32 :=
                          if nreg == 1 then (offset / 2) &&& 7
                          else (offset / 2) &&& 3
                        if nreg == 1 then
                          base ||| (zm.val.toUInt32 <<< 16) |||
                            (((index >>> 3) &&& 1) <<< 15) ||| wvBits |||
                            (((index >>> 1) &&& 3) <<< 10) |||
                            (zn.val.toUInt32 <<< 5) |||
                            ((index &&& 1) <<< 3) ||| offField
                        else if nreg == 2 then
                          if zn.val % 2 != 0 then 0
                          else
                            base ||| (zm.val.toUInt32 <<< 16) ||| wvBits |||
                              (((index >>> 2) &&& 3) <<< 10) |||
                              ((zn.val / 2).toUInt32 <<< 6) |||
                              ((index &&& 3) <<< 2) ||| offField
                        else
                          if zn.val % 4 != 0 then 0
                          else
                            base ||| (zm.val.toUInt32 <<< 16) ||| wvBits |||
                              (((index >>> 2) &&& 3) <<< 10) |||
                              ((zn.val / 4).toUInt32 <<< 7) |||
                              ((index &&& 3) <<< 2) ||| offField
              | .zaFmlalIdx kind nreg wv offset zn zm index =>
                  let base? : Option UInt32 :=
                    if nreg == 1 then some 0xC1801000
                    else if nreg == 2 then some 0xC1901000
                    else if nreg == 4 then some 0xC1909000
                    else none
                  let sBit : UInt32 :=
                    match kind with | .fmlsl => 8 | _ => 0
                  match base? with
                  | none => 0
                  | some base =>
                      if index > 7 then 0
                      else
                        let wvBits : UInt32 :=
                          if wv.val >= 8 && wv.val < 12 then
                            (wv.val - 8).toUInt32 <<< 13
                          else 0
                        let offBits : UInt32 :=
                          if nreg == 1 then (offset / 2) &&& 7
                          else (offset / 2) &&& 3
                        let zmBits : UInt32 :=
                          UInt32.ofNat (zm.val % 16) <<< 16
                        let znBits : UInt32 :=
                          if nreg == 1 then
                            UInt32.ofNat (zn.val % 32) <<< 5
                          else if nreg == 2 then
                            UInt32.ofNat ((zn.val / 2) % 16) <<< 6
                          else
                            UInt32.ofNat ((zn.val / 4) % 8) <<< 7
                        let idxBits : UInt32 :=
                          if nreg == 1 then
                            (((index >>> 2) &&& 1) <<< 15) |||
                              ((index &&& 3) <<< 10)
                          else
                            (((index >>> 1) &&& 3) <<< 10) |||
                              ((index &&& 1) <<< 2)
                        base ||| sBit ||| wvBits ||| offBits ||| znBits |||
                          zmBits ||| idxBits
              | .zaFdotIdx nreg wv offset zn zm index =>
                  let base? : Option UInt32 :=
                    if nreg == 2 then some 0xC1501008
                    else if nreg == 4 then some 0xC1509008
                    else none
                  match base? with
                  | none => 0
                  | some base =>
                      if index > 3 then 0
                      else
                        let wvBits : UInt32 :=
                          if wv.val >= 8 && wv.val < 12 then
                            (wv.val - 8).toUInt32 <<< 13
                          else 0
                        let offBits : UInt32 := offset &&& 7
                        let zmBits : UInt32 :=
                          UInt32.ofNat (zm.val % 16) <<< 16
                        let znBits : UInt32 :=
                          if nreg == 2 then
                            UInt32.ofNat ((zn.val / 2) % 16) <<< 6
                          else
                            UInt32.ofNat ((zn.val / 4) % 8) <<< 7
                        let idxBits : UInt32 :=
                          (index &&& 3) <<< 10
                        base ||| wvBits ||| offBits ||| znBits ||| zmBits |||
                          idxBits
              | .zaFp8DotIdx bits nreg wv offset zn zm index =>
                  let base? : Option UInt32 :=
                    if bits == 16 then
                      if nreg == 2 then some 0xC1D00020
                      else if nreg == 4 then some 0xC1109040
                      else none
                    else if bits == 32 then
                      if nreg == 2 then some 0xC1500038
                      else if nreg == 4 then some 0xC1508008
                      else none
                    else none
                  let maxIndex : UInt32 := if bits == 16 then 7 else 3
                  match base? with
                  | none => 0
                  | some base =>
                      if index > maxIndex then 0
                      else
                        let wvBits : UInt32 :=
                          if wv.val >= 8 && wv.val < 12 then
                            (wv.val - 8).toUInt32 <<< 13
                          else 0
                        let offBits : UInt32 := offset &&& 7
                        let zmBits : UInt32 :=
                          UInt32.ofNat (zm.val % 16) <<< 16
                        let znBits : UInt32 :=
                          if nreg == 2 then
                            UInt32.ofNat ((zn.val / 2) % 16) <<< 6
                          else
                            UInt32.ofNat ((zn.val / 4) % 8) <<< 7
                        let idxBits : UInt32 :=
                          if bits == 16 then
                            (((index >>> 1) &&& 3) <<< 10) |||
                              ((index &&& 1) <<< 3)
                          else
                            (index &&& 3) <<< 10
                        base ||| wvBits ||| offBits ||| znBits ||| zmBits |||
                          idxBits
              | .zaFmlall form nreg wv offset zn zm =>
                  let base? : Option UInt32 :=
                    match form with
                    | .zzv =>
                        if nreg == 1 then some 0xC1300400
                        else if nreg == 2 then some 0xC1200002
                        else if nreg == 4 then some 0xC1300002
                        else none
                    | .zzw =>
                        if nreg == 2 then some 0xC1A00020
                        else if nreg == 4 then some 0xC1A10020
                        else none
                  match base? with
                  | none => 0
                  | some base =>
                      let wvBits : UInt32 :=
                        if wv.val >= 8 && wv.val < 12 then
                          (wv.val - 8).toUInt32 <<< 13
                        else 0
                      let offBits : UInt32 :=
                        if nreg == 1 then (offset / 4) &&& 3
                        else (offset / 4) &&& 1
                      let (znBits, zmBits) : UInt32 × UInt32 :=
                        match form with
                        | .zzv =>
                            (UInt32.ofNat (zn.val % 32) <<< 5,
                              UInt32.ofNat (zm.val % 16) <<< 16)
                        | .zzw =>
                            if nreg == 2 then
                              (UInt32.ofNat ((zn.val / 2) % 16) <<< 6,
                                UInt32.ofNat ((zm.val / 2) % 16) <<< 17)
                            else
                              (UInt32.ofNat ((zn.val / 4) % 8) <<< 7,
                                UInt32.ofNat ((zm.val / 4) % 8) <<< 18)
                      base ||| wvBits ||| offBits ||| znBits ||| zmBits
              | .zaFmlallIdx nreg wv offset zn zm index =>
                  let base? : Option UInt32 :=
                    if nreg == 1 then some 0xC1400000
                    else if nreg == 2 then some 0xC1900020
                    else if nreg == 4 then some 0xC1108040
                    else none
                  match base? with
                  | none => 0
                  | some base =>
                      if index > 15 then 0
                      else
                        let wvBits : UInt32 :=
                          if wv.val >= 8 && wv.val < 12 then
                            (wv.val - 8).toUInt32 <<< 13
                          else 0
                        let offBits : UInt32 :=
                          if nreg == 1 then (offset / 4) &&& 3
                          else (offset / 4) &&& 1
                        let zmBits : UInt32 :=
                          UInt32.ofNat (zm.val % 16) <<< 16
                        let znBits : UInt32 :=
                          if nreg == 1 then
                            UInt32.ofNat (zn.val % 32) <<< 5
                          else if nreg == 2 then
                            UInt32.ofNat ((zn.val / 2) % 16) <<< 6
                          else
                            UInt32.ofNat ((zn.val / 4) % 8) <<< 7
                        let idxBits : UInt32 :=
                          if nreg == 1 then
                            (((index >>> 3) &&& 1) <<< 15) |||
                              ((index &&& 7) <<< 10)
                          else
                            (((index >>> 2) &&& 3) <<< 10) |||
                              ((index &&& 3) <<< 1)
                        base ||| wvBits ||| offBits ||| znBits ||| zmBits |||
                          idxBits
              | .zaQuad kind form bits nreg wv offset zn zm =>
                  if (bits != 32 && bits != 64) || nreg == 0 || nreg > 4 then 0
                  else if (kind == .sumlal || kind == .usmlal) &&
                      (bits != 32 || form != .zzv ||
                        (kind == .sumlal && nreg == 1)) then 0
                  else
                    let base? : Option UInt32 :=
                      match form with
                      | .zzv =>
                          if nreg == 1 then some 0xC1200400
                          else if nreg == 2 then some 0xC1200000
                          else if nreg == 4 then some 0xC1300000
                          else none
                      | .zzw =>
                          if nreg == 2 then some 0xC1A00000
                          else if nreg == 4 then some 0xC1A10000
                          else none
                    let szBit : UInt32 :=
                      if bits == 64 then (0x400000 : UInt32) else 0
                    let uBit : UInt32 :=
                      match kind with
                      | .umlal | .umlsl | .sumlal => 0x10
                      | _ => 0
                    let sBit : UInt32 :=
                      match kind with
                      | .smlsl | .umlsl => 0x8
                      | _ => 0
                    let opBit : UInt32 :=
                      match kind with
                      | .sumlal | .usmlal => 0x4
                      | _ => 0
                    match base? with
                    | none => 0
                    | some base =>
                        let wvBits : UInt32 :=
                          if wv.val >= 8 && wv.val < 12 then
                            (wv.val - 8).toUInt32 <<< 13
                          else 0
                        let offBits : UInt32 :=
                          if nreg == 1 then (offset / 4) &&& 3
                          else (offset / 4) &&& 1
                        let (znBits, zmBits) : UInt32 × UInt32 :=
                          match form with
                          | .zzv =>
                              (UInt32.ofNat (zn.val % 32) <<< 5,
                                UInt32.ofNat (zm.val % 16) <<< 16)
                          | .zzw =>
                              if nreg == 2 then
                                (UInt32.ofNat ((zn.val / 2) % 16) <<< 6,
                                  UInt32.ofNat ((zm.val / 2) % 16) <<< 17)
                              else
                                (UInt32.ofNat ((zn.val / 4) % 8) <<< 7,
                                  UInt32.ofNat ((zm.val / 4) % 8) <<< 18)
                        base ||| szBit ||| uBit ||| sBit ||| opBit |||
                          wvBits ||| offBits ||| znBits ||| zmBits
              | .zaQuadIdx kind bits nreg wv offset zn zm index =>
                  if (kind == .sumlal || kind == .usmlal) && bits != 32 then 0
                  else
                  let base? : Option UInt32 :=
                    if bits == 32 then
                      if nreg == 1 then some 0xC1000000
                      else if nreg == 2 then some 0xC1100000
                      else if nreg == 4 then some 0xC1108000
                      else none
                    else if bits == 64 then
                      if nreg == 1 then some 0xC1800000
                      else if nreg == 2 then some 0xC1900000
                      else if nreg == 4 then some 0xC1908000
                      else none
                    else none
                  let maxIndex : UInt32 := if bits == 32 then 15 else 7
                  let uBit : UInt32 :=
                    match kind with
                    | .umlal | .umlsl | .sumlal => 0x10
                    | _ => 0
                  let sBit : UInt32 :=
                    match kind with
                    | .smlsl | .umlsl => 0x8
                    | _ => 0
                  let opBit : UInt32 :=
                    match kind with
                    | .sumlal | .usmlal => if nreg == 1 then 0x4 else 0x20
                    | _ => 0
                  match base? with
                  | none => 0
                  | some base =>
                      if index > maxIndex then 0
                      else
                        let wvBits : UInt32 :=
                          if wv.val >= 8 && wv.val < 12 then
                            (wv.val - 8).toUInt32 <<< 13
                          else 0
                        let offBits : UInt32 :=
                          if nreg == 1 then (offset / 4) &&& 3
                          else (offset / 4) &&& 1
                        let zmBits : UInt32 :=
                          UInt32.ofNat (zm.val % 16) <<< 16
                        let znBits : UInt32 :=
                          if nreg == 1 then
                            UInt32.ofNat (zn.val % 32) <<< 5
                          else if nreg == 2 then
                            UInt32.ofNat ((zn.val / 2) % 16) <<< 6
                          else
                            UInt32.ofNat ((zn.val / 4) % 8) <<< 7
                        let idxBits : UInt32 :=
                          if nreg == 1 then
                            if bits == 32 then
                              (((index >>> 3) &&& 1) <<< 15) |||
                                ((index &&& 7) <<< 10)
                            else
                              (((index >>> 2) &&& 1) <<< 15) |||
                                ((index &&& 3) <<< 10)
                          else
                            if bits == 32 then
                              (((index >>> 2) &&& 3) <<< 10) |||
                                ((index &&& 3) <<< 1)
                            else
                              (((index >>> 2) &&& 1) <<< 10) |||
                                ((index &&& 3) <<< 1)
                        base ||| uBit ||| sBit ||| opBit ||| wvBits ||| offBits |||
                          znBits ||| zmBits ||| idxBits
              | .movVector imm zt =>
                  (0xC04F03E0 : UInt32) ||| ((imm &&& 3) <<< 12) |||
                    zt.val.toUInt32
              | .movToTable imm rt =>
                  (0xC04E03E0 : UInt32) ||| ((imm &&& 7) <<< 12) |||
                    rt.val.toUInt32
              | .movFromTable imm rt =>
                  (0xC04C03E0 : UInt32) ||| ((imm &&& 7) <<< 12) |||
                    rt.val.toUInt32
              | .movaMulti toZa nreg bits vertical tile wv imm z =>
                  let szLog : Nat :=
                    if bits == 8 then 0 else if bits == 16 then 1
                    else if bits == 32 then 2 else 3
                  let sz := UInt32.ofNat szLog
                  let logN : Nat := if nreg == 4 then 2 else 1
                  let immField := imm >>> UInt32.ofNat logN
                  let wvBits : UInt32 :=
                    if wv.val >= 12 && wv.val < 16 then
                      (wv.val - 12).toUInt32
                    else 0
                  let tileMask : UInt32 :=
                    if szLog == 0 then 0
                    else ((1 : UInt32) <<< UInt32.ofNat szLog) - 1
                  let common : UInt32 := (sz <<< 22)
                    ||| (if vertical then (0x8000 : UInt32) else 0)
                    ||| (wvBits <<< 13)
                  if toZa then
                    if nreg == 2 then
                      let immBits : Nat := 3 - szLog
                      let immMask : UInt32 :=
                        ((1 : UInt32) <<< UInt32.ofNat immBits) - 1
                      let comb : UInt32 :=
                        ((tile &&& tileMask) <<< UInt32.ofNat immBits)
                          ||| (immField &&& immMask)
                      let znBits : UInt32 :=
                        UInt32.ofNat ((z.val / 2) % 16)
                      (0xC0040000 : UInt32) ||| common |||
                        (znBits <<< 6) ||| (comb &&& 7)
                    else if nreg == 4 then
                      let combWidth : Nat := if szLog == 3 then 3 else 2
                      let immBits : Nat := if szLog >= 2 then 0 else 2 - szLog
                      let immMask : UInt32 :=
                        ((1 : UInt32) <<< UInt32.ofNat immBits) - 1
                      let comb : UInt32 :=
                        ((tile &&& tileMask) <<< UInt32.ofNat immBits)
                          ||| (immField &&& immMask)
                      let lowMask : UInt32 := if combWidth == 3 then 7 else 3
                      let znBits : UInt32 :=
                        UInt32.ofNat ((z.val / 4) % 8)
                      (0xC0040400 : UInt32) ||| common |||
                        (znBits <<< 7) ||| (comb &&& lowMask)
                    else 0
                  else
                    if nreg == 2 then
                      let immBits : Nat := 3 - szLog
                      let immMask : UInt32 :=
                        ((1 : UInt32) <<< UInt32.ofNat immBits) - 1
                      let comb : UInt32 :=
                        ((tile &&& tileMask) <<< UInt32.ofNat immBits)
                          ||| (immField &&& immMask)
                      let zdBits : UInt32 :=
                        UInt32.ofNat ((z.val / 2) % 16)
                      (0xC0060000 : UInt32) ||| common |||
                        ((comb &&& 7) <<< 5) ||| (zdBits <<< 1)
                    else if nreg == 4 then
                      let combWidth : Nat := if szLog == 3 then 3 else 2
                      let immBits : Nat := if szLog >= 2 then 0 else 2 - szLog
                      let immMask : UInt32 :=
                        ((1 : UInt32) <<< UInt32.ofNat immBits) - 1
                      let comb : UInt32 :=
                        ((tile &&& tileMask) <<< UInt32.ofNat immBits)
                          ||| (immField &&& immMask)
                      let lowMask : UInt32 := if combWidth == 3 then 7 else 3
                      let zdBits : UInt32 :=
                        UInt32.ofNat ((z.val / 4) % 8)
                      (0xC0060400 : UInt32) ||| common |||
                        ((comb &&& lowMask) <<< 5) ||| (zdBits <<< 2)
                    else 0
              | .movaArray toArray nreg wv offset z =>
                  let wvBits : UInt32 :=
                    if wv.val >= 8 && wv.val < 12 then
                      (wv.val - 8).toUInt32
                    else 0
                  let off := offset &&& 7
                  let common : UInt32 := wvBits <<< 13
                  if toArray then
                    if nreg == 2 then
                      let znBits : UInt32 := UInt32.ofNat ((z.val / 2) % 16)
                      (0xC0040800 : UInt32) ||| common |||
                        (znBits <<< 6) ||| off
                    else if nreg == 4 then
                      let znBits : UInt32 := UInt32.ofNat ((z.val / 4) % 8)
                      (0xC0040C00 : UInt32) ||| common |||
                        (znBits <<< 7) ||| off
                    else 0
                  else
                    if nreg == 2 then
                      let zdBits : UInt32 := UInt32.ofNat ((z.val / 2) % 16)
                      (0xC0060800 : UInt32) ||| common |||
                        (off <<< 5) ||| (zdBits <<< 1)
                    else if nreg == 4 then
                      let zdBits : UInt32 := UInt32.ofNat ((z.val / 4) % 8)
                      (0xC0060C00 : UInt32) ||| common |||
                        (off <<< 5) ||| (zdBits <<< 2)
                    else 0
              | .rdSvl xd imm6 =>
                  (0x04BF5800 : UInt32) ||| ((imm6 &&& 0x3F) <<< 5)
                    ||| xd.val.toUInt32
              | .addSvl xd xn imm6 =>
                  (0x04205800 : UInt32) ||| (xn.val.toUInt32 <<< 16)
                    ||| ((imm6 &&& 0x3F) <<< 5) ||| xd.val.toUInt32
              | .addSpl xd xn imm6 =>
                  (0x04605800 : UInt32) ||| (xn.val.toUInt32 <<< 16)
                    ||| ((imm6 &&& 0x3F) <<< 5) ||| xd.val.toUInt32
              | .movazArray nreg wv offset z =>
                  let wvBits : UInt32 :=
                    if wv.val >= 8 && wv.val < 12 then
                      (wv.val - 8).toUInt32
                    else 0
                  let off := offset &&& 7
                  let common : UInt32 := wvBits <<< 13
                  if nreg == 2 then
                    let zdBits : UInt32 := UInt32.ofNat ((z.val / 2) % 16)
                    (0xC0060A00 : UInt32) ||| common |||
                      (off <<< 5) ||| (zdBits <<< 1)
                  else if nreg == 4 then
                    let zdBits : UInt32 := UInt32.ofNat ((z.val / 4) % 8)
                    (0xC0060E00 : UInt32) ||| common |||
                      (off <<< 5) ||| (zdBits <<< 2)
                  else 0
              | .zeroZa nvec ngrp wv offset =>
                  let wvBits : UInt32 :=
                    if wv.val >= 8 && wv.val < 12 then
                      (wv.val - 8).toUInt32
                    else 0
                  let base : UInt32 :=
                    if nvec == 1 then
                      (if ngrp == 2 then (0xC00C0000 : UInt32)
                       else if ngrp == 4 then 0xC00E0000 else 0)
                    else if nvec == 2 then
                      (if ngrp == 1 then 0xC00C8000
                       else if ngrp == 2 then 0xC00D0000
                       else if ngrp == 4 then 0xC00D8000 else 0)
                    else if nvec == 4 then
                      (if ngrp == 1 then 0xC00E8000
                       else if ngrp == 2 then 0xC00F0000
                       else if ngrp == 4 then 0xC00F8000 else 0)
                    else 0
                  let shift : Nat :=
                    if nvec == 4 then 2 else if nvec == 2 then 1 else 0
                  let offField := offset >>> UInt32.ofNat shift
                  let offMask : UInt32 :=
                    if nvec == 1 then 7
                    else if nvec == 2 then (if ngrp == 1 then 7 else 3)
                    else (if ngrp == 1 then 3 else 1)
                  base ||| (wvBits <<< 13) ||| (offField &&& offMask)
          | .smeAddZa vertical tile pg1 pg2 z =>
              (0xC0900000 : UInt32)
                ||| (if vertical then (0x10000 : UInt32) else 0)
                ||| (tile &&& (3 : UInt32)) ||| (z.val.toUInt32 <<< 5)
                ||| ((pg1 &&& 7) <<< 10) ||| ((pg2 &&& 7) <<< 13)
          | .smeLuti is4 bits count imm zd zn =>
              let base : UInt32 :=
                if count == 1 then 0xC0CC0000
                else if count == 2 then 0xC08C4000
                else 0xC08C8000
              let base :=
                if is4 then (base &&& ~~~(0x40000 : UInt32)) ||| 0x20000 else base
              let sizeBits : UInt32 :=
                if bits == 16 then 0x1000 else if bits == 32 then 0x2000 else 0
              let immShift : Nat :=
                if count == 1 then 14 else if count == 2 then 15 else 16
              let immMask : UInt32 :=
                if is4 && count == 4 then 1 else 3
              base ||| sizeBits ||| ((imm &&& immMask) <<< UInt32.ofNat immShift)
                ||| (zn.val.toUInt32 <<< 5) ||| zd.val.toUInt32
          | .smeFpMopa isSub tile pg1 pg2 zn zm =>
              (0x80800000 : UInt32) ||| (if isSub then (0x10 : UInt32) else 0)
                ||| (zm.val.toUInt32 <<< 16) ||| ((pg2 &&& 7) <<< 13)
                ||| ((pg1 &&& 7) <<< 10) ||| (zn.val.toUInt32 <<< 5)
                ||| (tile &&& 3)
          | .smeBfMopa isSub tile pg1 pg2 zn zm =>
              (0x81800000 : UInt32) ||| (if isSub then (0x10 : UInt32) else 0)
                ||| (zm.val.toUInt32 <<< 16) ||| ((pg2 &&& 7) <<< 13)
                ||| ((pg1 &&& 7) <<< 10) ||| (zn.val.toUInt32 <<< 5)
                ||| (tile &&& 3)
          | .smeMopa signed1 signed2 isSub srcBits bits tile pg1 pg2 zn zm =>
              if (bits != 32 && bits != 64) ||
                  (bits == 32 && srcBits != 8 && srcBits != 16) ||
                  (bits == 64 && srcBits != 16) then 0
              else
                (0xA0800000 : UInt32)
                  ||| (if signed1 then 0 else (0x01000000 : UInt32))
                  ||| (if signed2 then 0 else (0x00200000 : UInt32))
                  ||| (if bits == 64 then (0x00400000 : UInt32) else 0)
                  ||| (if bits == 32 && srcBits == 16 then (8 : UInt32) else 0)
                  ||| (if isSub then (0x10 : UInt32) else 0)
                  ||| (zm.val.toUInt32 <<< 16) ||| ((pg2 &&& 7) <<< 13)
                  ||| ((pg1 &&& 7) <<< 10) ||| (zn.val.toUInt32 <<< 5)
                  ||| (tile &&& (if bits == 64 then (7 : UInt32) else 3))
          | .smeZaMem isLoad bits vertical tile wv imm pg rn rm =>
              let szLog : Nat :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let sz := UInt32.ofNat szLog
              let immBits := if bits == 128 then 0 else 4 - szLog
              let immMask : UInt32 := ((1 : UInt32) <<< UInt32.ofNat immBits) - 1
              let comb : UInt32 := ((tile &&& 0xF) <<< UInt32.ofNat immBits)
                ||| (if bits == 128 then 0 else imm &&& immMask)
              let wvBits : UInt32 :=
                if wv.val >= 12 && wv.val < 16 then (wv.val - 12).toUInt32 else 0
              (0xE0000000 : UInt32) ||| (sz <<< 22)
                ||| (if bits == 128 then (0x01000000 : UInt32) else 0)
                ||| (if isLoad then 0 else (0x200000 : UInt32))
                ||| (if vertical then (0x8000 : UInt32) else 0)
                ||| (rm.val.toUInt32 <<< 16)
                ||| (wvBits <<< 13) ||| ((pg &&& 7) <<< 10)
                ||| (rn.val.toUInt32 <<< 5) ||| comb
          | .atomicOp bits op acquire release rs rt rn =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let opc : UInt32 :=
                match op with
                | .ldadd => 0
                | .ldclr => 1
                | .ldeor => 2
                | .ldset => 3
                | .ldsmax => 4
                | .ldsmin => 5
                | .ldumax => 6
                | .ldumin => 7
                | .swp => 8
              (0x38200000 : UInt32) ||| (sz <<< 30)
                ||| (if acquire then (0x00800000 : UInt32) else 0)
                ||| (if release then (0x00400000 : UInt32) else 0)
                ||| (rs.val.toUInt32 <<< 16) ||| (opc <<< 12)
                ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
          | .atomicCas bits acquire release rs rt rn =>
              let sz : UInt32 :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              (0x08A07C00 : UInt32) ||| (sz <<< 30)
                ||| (if acquire then (0x00400000 : UInt32) else 0)
                ||| (if release then (0x00008000 : UInt32) else 0)
                ||| (rs.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
          | .structGroup isLoad numRegs size isPost rm rt rn =>
              let opcode : UInt32 := if numRegs == 3 then 0x4000 else 0x0000
              let base : UInt32 := (0x0C000000 : UInt32) ||| vecSizeQBit size
                ||| (if isLoad then (0x00400000 : UInt32) else 0)
                ||| (if isPost then (0x00800000 : UInt32) else 0)
              base ||| (if isPost then (rm.val.toUInt32 <<< 16) else 0)
                ||| opcode ||| (vecSizeField size <<< 10)
                ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
          | .structReplicate numRegs size isPost rm rt rn =>
              let opcode : UInt32 :=
                if numRegs == 1 || numRegs == 2 then 0xC000 else 0xE000
              let evenBit : UInt32 :=
                if numRegs == 2 || numRegs == 4 then 0x00200000 else 0
              let base : UInt32 := (0x0D000000 : UInt32) ||| vecSizeQBit size
                ||| (0x00400000 : UInt32)
                ||| (if isPost then (0x00800000 : UInt32) else 0)
              base ||| (if isPost then (rm.val.toUInt32 <<< 16) else 0)
                ||| evenBit ||| opcode ||| (vecSizeField size <<< 10)
                ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
          | .pairwiseLong unsigned accumulate srcBits isQ rd rn =>
              let base : UInt32 :=
                if accumulate then
                  (if unsigned then 0x2E206800 else 0x0E206800)
                else
                  (if unsigned then 0x2E202800 else 0x0E202800)
              let sf : UInt32 :=
                if srcBits == 8 then 0 else if srcBits == 16 then 1 else 2
              base ||| (if isQ then (0x40000000 : UInt32) else 0)
                ||| (sf <<< 22) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
          | .cnt size rd rn =>
              (0x0E205800 : UInt32) ||| vecSizeQBit size
                ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
          | .revBlock blockBits size rd rn =>
              let base : UInt32 :=
                if blockBits == 64 then 0x0E200800
                else if blockBits == 32 then 0x2E200800
                else 0x0E201800
              base ||| vecSizeQBit size ||| (vecSizeField size <<< 22)
                ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
          | .satBin size op rd rn rm =>
              let base : UInt32 :=
                match op with
                | .sqadd => 0x0E200C00
                | .uqadd => 0x2E200C00
                | .sqsub => 0x0E202C00
                | .uqsub => 0x2E202C00
                | .sabd => 0x0E207400
                | .uabd => 0x2E207400
              base ||| vecSizeQBit size ||| (vecSizeField size <<< 22)
                ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
          | .logicImmW kind rd rn n immr imms =>
              let base : UInt32 :=
                match kind with
                | .and => 0x12000000
                | .orr => 0x32000000
                | .eor => 0x52000000
                | .ands => 0x72000000
              base ||| ((n &&& 1) <<< 22) ||| ((immr &&& 0x3F) <<< 16)
                ||| ((imms &&& 0x3F) <<< 10) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
          | .mulLong isSigned isSub rd rn rm ra =>
              let base : UInt32 :=
                if isSigned then (if isSub then 0x9B208000 else 0x9B200000)
                else (if isSub then 0x9BA08000 else 0x9BA00000)
              base ||| (rm.val.toUInt32 <<< 16) ||| (ra.val.toUInt32 <<< 10)
                ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
          | .ldpsw mode rt rt2 rn imm7 =>
              let base : UInt32 :=
                match mode with
                | .offset => 0x69400000
                | .pre => 0x69C00000
                | .post => 0x68C00000
                | .noAlloc => 0
              pairPrefix base rt rt2 rn imm7
          | .barrierOp kind option =>
              match kind with
              | .dmb => (0xD50330BF : UInt32) ||| ((option &&& 0xF) <<< 8)
              | .dsb => (0xD503309F : UInt32) ||| ((option &&& 0xF) <<< 8)
              | .isb => (0xD50330DF : UInt32) ||| ((option &&& 0xF) <<< 8)
              | .sb => (0xD50330FF : UInt32)
              | .wfet => (0xD5031000 : UInt32) ||| (option &&& 31)
              | .wfit => (0xD5031020 : UInt32) ||| (option &&& 31)
              | .brb =>
                  if option == 5 then (0xD50972BF : UInt32)
                  else (0xD509729F : UInt32)
          | .clrex imm =>
              (0xD503305F : UInt32) ||| ((imm &&& 0xF) <<< 8)
          | .hint imm =>
              (0xD503201F : UInt32) ||| ((imm &&& 0x7F) <<< 5)
          | .hvc imm16 =>
              (0xD4000002 : UInt32) ||| ((imm16 &&& 0xFFFF) <<< 5)
          | .smc imm16 =>
              (0xD4000003 : UInt32) ||| ((imm16 &&& 0xFFFF) <<< 5)
          | .addExt is64 isSub setFlags rd rn rm option shift =>
              let base : UInt32 := (0x0B200000 : UInt32)
                ||| (if is64 then (0x80000000 : UInt32) else 0)
                ||| (if isSub then (0x40000000 : UInt32) else 0)
                ||| (if setFlags then (0x20000000 : UInt32) else 0)
              base ||| (rm.val.toUInt32 <<< 16) ||| ((option &&& 7) <<< 13)
                ||| ((shift &&& 7) <<< 10) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
          | .ccmpReg is64 isCmn rn rm nzcv cond =>
              let base : UInt32 :=
                if is64 then (if isCmn then 0xBA400000 else 0xFA400000)
                else (if isCmn then 0x3A400000 else 0x7A400000)
              base ||| (rm.val.toUInt32 <<< 16) ||| (condBits cond <<< 12)
                ||| (rn.val.toUInt32 <<< 5) ||| (nzcv &&& 0xF)
          | .ccmpImm is64 isCmn rn imm5 nzcv cond =>
              let base : UInt32 :=
                if is64 then (if isCmn then 0xBA400800 else 0xFA400800)
                else (if isCmn then 0x3A400800 else 0x7A400800)
              base ||| ((imm5 &&& 0x1F) <<< 16) ||| (condBits cond <<< 12)
                ||| (rn.val.toUInt32 <<< 5) ||| (nzcv &&& 0xF)
          | .scalarCvtW unsigned isDouble rd rn =>
              let base : UInt32 :=
                match unsigned, isDouble with
                | false, false => 0x1E220000
                | true, false => 0x1E230000
                | false, true => 0x1E620000
                | true, true => 0x1E630000
              base ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
          | .pairQLoad bits mode rt rt2 rn imm7 =>
              let szBits : UInt32 :=
                if bits == 32 then 0 else if bits == 64 then 0x40000000 else 0x80000000
              let base : UInt32 :=
                match mode with
                | .offset => 0x2D400000
                | .pre => 0x2DC00000
                | .post => 0x2CC00000
                | .noAlloc => 0x2C400000
                | _ => 0x2D400000
              pairPrefix (base ||| szBits) rt rt2 rn imm7
          | .pairQStore bits mode rt rt2 rn imm7 =>
              let szBits : UInt32 :=
                if bits == 32 then 0 else if bits == 64 then 0x40000000 else 0x80000000
              let base : UInt32 :=
                match mode with
                | .offset => 0x2D000000
                | .pre => 0x2D800000
                | .post => 0x2C800000
                | .noAlloc => 0x2C000000
                | _ => 0x2D000000
              pairPrefix (base ||| szBits) rt rt2 rn imm7
          | .addp size rd rn rm =>
              vec3SameEncode (0x0E20BC00 : UInt32) size rd rn rm
          | .faddp size rd rn rm =>
              let base : UInt32 :=
                match size with
                | .h4 | .h8 => 0x2E401400
                | .d2 => 0x2E60D400
                | _ => 0x2E20D400
              base ||| vecSizeQBit size ||| (rm.val.toUInt32 <<< 16)
                ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
          | .ext size index rd rn rm =>
              let base : UInt32 := if size = .b16 then 0x6E000000 else 0x2E000000
              base ||| ((index &&& 0xF) <<< 11) ||| (rm.val.toUInt32 <<< 16)
                ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
          | .vBitwiseQ0 kind rd rn rm =>
              let base : UInt32 :=
                if kind == 0 then 0x0E201C00
                else if kind == 1 then 0x0EA01C00
                else if kind == 2 then 0x2E201C00
                else 0x0E601C00
              base ||| (rm.val.toUInt32 <<< 16)
                ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
          | .vshll high srcBits rd rn =>
              let sz : UInt32 :=
                if srcBits == 8 then 0 else if srcBits == 16 then 1 else 2
              (0x2E213800 : UInt32)
                ||| (if high then (0x40000000 : UInt32) else 0)
                ||| (sz <<< 22) ||| (rn.val.toUInt32 <<< 5)
                ||| rd.val.toUInt32
          | .vxtn high destBits rd rn =>
              let sz : UInt32 :=
                if destBits == 8 then 0 else if destBits == 16 then 1 else 2
              (0x0E212800 : UInt32)
                ||| (if high then (0x40000000 : UInt32) else 0)
                ||| (sz <<< 22) ||| (rn.val.toUInt32 <<< 5)
                ||| rd.val.toUInt32
          | .vShiftVec unsigned size rd rn rm =>
              let sizeField : UInt32 :=
                match size with
                | .b8 | .b16 => 0
                | .h4 | .h8 => 1
                | .s2 | .s4 => 2
                | .d2 => 3
              (0x0E204400 : UInt32)
                ||| (if unsigned then (0x20000000 : UInt32) else 0)
                ||| (if vecSizeIsQ size then (0x40000000 : UInt32) else 0)
                ||| (sizeField <<< 22) ||| (rm.val.toUInt32 <<< 16)
                ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
          | .vdupGpr bits rd rn =>
              let imm5 : UInt32 :=
                if bits == 8 then 1 else if bits == 16 then 2
                else if bits == 32 then 4 else 8
              (0x4E000C00 : UInt32) ||| (imm5 <<< 16)
                ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
          | .byteMemIndexed isLoad signed dest64 bits mode rt rn imm9 =>
              let szBit : UInt32 := if bits == 16 then 0x40000000 else 0
              let opBits : UInt32 :=
                if !isLoad then 0
                else if !signed then 1
                else if dest64 then 2 else 3
              if mode == .offset then
                (0x39000000 : UInt32) ||| szBit ||| (opBits <<< 22)
                  ||| ((imm9 &&& 0xFFF) <<< 10)
                  ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
              else
                let modeBits : UInt32 :=
                  match mode with
                  | .unscaled => 0
                  | .post => 1
                  | .pre => 3
                  | .offset => 0
                  | .noAlloc => 0
                (0x38000000 : UInt32) ||| szBit ||| (opBits <<< 22)
                  ||| ((imm9 &&& 0x1FF) <<< 12) ||| (modeBits <<< 10)
                  ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
          | .qUnscaled isLoad rt rn imm9 =>
              (if isLoad then (0x3CC00000 : UInt32) else (0x3C800000 : UInt32))
                ||| ((imm9 &&& 0x1FF) <<< 12) ||| (rn.val.toUInt32 <<< 5)
                ||| rt.val.toUInt32
          | .fpLoad isDouble mode rt rn imm9 =>
              let base : UInt32 :=
                match mode with
                | .unscaled => 0xBC400000
                | .post => 0xBC400400
                | .pre => 0xBC400C00
                | .offset => 0xBC400000
                | .noAlloc => 0xBC400000
              let base := if isDouble then base ||| 0x40000000 else base
              base ||| ((imm9 &&& 0x1FF) <<< 12) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
          | .fpStore isDouble mode rt rn imm9 =>
              let base : UInt32 :=
                match mode with
                | .unscaled => 0xBC000000
                | .post => 0xBC000400
                | .pre => 0xBC000C00
                | .offset => 0xBC000000
                | .noAlloc => 0xBC000000
              let base := if isDouble then base ||| 0x40000000 else base
              base ||| ((imm9 &&& 0x1FF) <<< 12) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
          | .tlbi isVa isInner rt =>
              (0xD5088300 : UInt32) |||
                (if isVa then (1 : UInt32) <<< 5 else 0) |||
                (if isInner then (0 : UInt32) else (1 : UInt32) <<< 10) |||
                (if isVa then rt.val.toUInt32 else 31)
          | .tlbiOp op2 isInner rt =>
              if op2 >= 0x500 then
                let idx := op2 - 0x500
                let crm : UInt32 :=
                  if idx == 0 then 6 else if idx == 1 then 2 else 5
                (0xD50C8000 : UInt32) ||| (crm <<< 8) |||
                  ((2 : UInt32) <<< 5) ||| 31
              else if op2 >= 0x400 then
                let variant := (op2 - 0x400) &&& 7
                let rtField : UInt32 := if variant == 0 then 31 else rt.val.toUInt32
                (0xD5088100 : UInt32) ||| (variant <<< 5) ||| rtField
              else if op2 >= 0x300 then
                let idx := op2 - 0x300
                let crm := (idx / 16) &&& 0xF
                let variant := idx % 16
                (0xD50C8000 : UInt32) ||| (crm <<< 8) |||
                  ((variant &&& 7) <<< 5) ||| rt.val.toUInt32
              else if op2 >= 0x200 then
                let idx := op2 - 0x200
                let share := idx / 16
                let variant := idx % 16
                let crm : UInt32 :=
                  if share == 0 then 2 else if share == 1 then 5 else 6
                (0xD50C8000 : UInt32) ||| (crm <<< 8) |||
                  ((variant &&& 7) <<< 5) ||| rt.val.toUInt32
              else if op2 >= 0x100 then
                let idx := op2 - 0x100
                let share := idx / 16
                let variant := idx % 16
                let crm : UInt32 :=
                  if share == 0 then 2 else if share == 1 then 5 else 6
                (0xD5088000 : UInt32) ||| ((crm &&& 0xF) <<< 8) |||
                  ((variant &&& 7) <<< 5) ||| rt.val.toUInt32
              else
                (0xD5088300 : UInt32) ||| ((op2 &&& 7) <<< 5) |||
                  (if isInner then (0 : UInt32) else (1 : UInt32) <<< 10) |||
                  rt.val.toUInt32
          | .dcZva rt =>
              (0xD50B7420 : UInt32) ||| (rt.val.toUInt32 &&& 31)
          | .dcSetWay op rt =>
              let base : UInt32 :=
                if op == 0 then 0xD5087640
                else if op == 1 then 0xD5087A40
                else if op == 2 then 0xD5087E40
                else if op == 3 then 0xD5087620
                else if op == 4 then 0xD50B7A20
                else if op == 5 then 0xD50B7B20
                else if op == 6 then 0xD50B7E20
                else if op == 7 then 0xD50B7C20
                else if op == 8 then 0xD50B7D20
                else if op == 9 then 0xD50B7520
                else if op == 10 then 0xD508751F
                else if op == 11 then 0xD508711F
                else if op == 12 then 0xD503225F
                else if op == 13 then 0xD5087F20
                else if op == 14 then 0xD50B7460
                else if op == 15 then 0xD50B7480
                else if op == 16 then 0xD50B7E60
                else if op == 17 then 0xD50B7EA0
                else if op == 18 then 0xD50B7A60
                else if op == 19 then 0xD50B7AA0
                else if op == 20 then 0xD50B7C60
                else if op == 21 then 0xD50B7CA0
                else if op == 22 then 0xD50B7D60
                else if op == 23 then 0xD50B7DA0
                else if op == 24 then 0xD5087660
                else if op == 25 then 0xD50876A0
                else if op == 26 then 0xD5087680
                else if op == 27 then 0xD50876C0
                else if op == 28 then 0xD5087A80
                else if op == 29 then 0xD5087AC0
                else if op == 30 then 0xD5087E80
                else if op == 31 then 0xD5087EC0
                else 0
              if op == 10 || op == 11 || op == 12 then base
              else base ||| (rt.val.toUInt32 &&& 31)
          | .fmovGprToH is64 rd rn =>
              (if is64 then (0x9EE70000 : UInt32) else (0x1EE70000 : UInt32))
                ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
          | .fmovHToGpr is64 rd rn =>
              (if is64 then (0x9EE60000 : UInt32) else (0x1EE60000 : UInt32))
                ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
          | .fpRegOffset bits isLoad rt rn rm option scaled =>
              let qBit : UInt32 := if bits == 128 then (1 : UInt32) <<< 23 else 0
              let sizeBits : UInt32 :=
                if bits == 32 then (2 : UInt32) <<< 30
                else if bits == 64 then (3 : UInt32) <<< 30
                else 0
              (0x3C200800 : UInt32) ||| qBit ||| sizeBits
                ||| (if isLoad then (1 : UInt32) <<< 22 else 0)
                ||| (rm.val.toUInt32 <<< 16) ||| ((option &&& 7) <<< 13)
                ||| (if scaled then (1 : UInt32) <<< 12 else 0)
                ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
          | .reduce kind size rd rn =>
              match kind with
              | .fmaxv | .fminv | .fmaxnmv | .fminnmv =>
                  let base : UInt32 :=
                    match kind, size with
                    | .fmaxv, .h4 | .fmaxv, .h8 => 0x0E30F800
                    | .fminv, .h4 | .fminv, .h8 => 0x0EB0F800
                    | .fmaxnmv, .h4 | .fmaxnmv, .h8 => 0x0E30C800
                    | .fminnmv, .h4 | .fminnmv, .h8 => 0x0EB0C800
                    | .fmaxv, .s4 => 0x6E30F800
                    | .fminv, .s4 => 0x6EB0F800
                    | .fmaxnmv, .s4 => 0x6E30C800
                    | .fminnmv, .s4 => 0x6EB0C800
                    | _, _ => 0
                  if base == 0 then 0
                  else base ||| (if size = .h8 then (0x40000000 : UInt32) else 0) |||
                    (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
              | _ =>
                  let base : UInt32 :=
                    match kind with
                    | .addv => (0x0E300000 : UInt32) ||| ((0x6e : UInt32) <<< 10)
                    | .smaxv => (0x0E300000 : UInt32) ||| ((0x2a : UInt32) <<< 10)
                    | .sminv => (0x0E300000 : UInt32) ||| ((0x6a : UInt32) <<< 10)
                    | .umaxv => (0x2E300000 : UInt32) ||| ((0x2a : UInt32) <<< 10)
                    | .uminv => (0x2E300000 : UInt32) ||| ((0x6a : UInt32) <<< 10)
                    | _ => 0
                  let sizeCode : UInt32 :=
                    match size with
                    | .b16 | .b8 => 0
                    | .h8 | .h4 => 1
                    | .s4 | .s2 => 2
                    | .d2 => 3
                  let qbit : UInt32 := if vecSizeIsQ size then 0x40000000 else 0
                  base ||| qbit ||| (sizeCode <<< 22)
                    ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .vShiftImm size op shift rd rn =>
      let bits := vecSizeBits size
      let base : UInt32 :=
        match op with
        | .shl => 0x0F005400
        | .sshr => 0x0F000400
        | .ushr => 0x2F000400
        | .ssra => 0x0F001400
        | .usra => 0x2F001400
        | .srsra => 0x0F003400
        | .ursra => 0x2F003400
        | .srshr => 0x0F002400
        | .urshr => 0x2F002400
        | .sqshl => 0x0F007400
        | .uqshl => 0x2F007400
        | .sqshlu => 0x2F006400
        | .sri => 0x2F004400
        | .sli => 0x2F005400
      let imm7 : Nat :=
        match op with
        | .shl | .sqshl | .uqshl | .sqshlu | .sli => bits + shift.toNat
        | _ => 2 * bits - shift.toNat
      base ||| vecSizeQBit size ||| (UInt32.ofNat (imm7 &&& 0x7F) <<< 16)
        ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .ubfm rd rn immr imms =>
      (0xD3400000 : UInt32) ||| ((immr &&& 0x3F) <<< 16) ||| ((imms &&& 0x3F) <<< 10)
        ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .sbfm rd rn immr imms =>
      (0x93400000 : UInt32) ||| ((immr &&& 0x3F) <<< 16) ||| ((imms &&& 0x3F) <<< 10)
        ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .ubfmW rd rn immr imms =>
      (0x53000000 : UInt32) ||| ((immr &&& 0x3F) <<< 16) ||| ((imms &&& 0x3F) <<< 10)
        ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .sbfmW rd rn immr imms =>
      (0x13000000 : UInt32) ||| ((immr &&& 0x3F) <<< 16) ||| ((imms &&& 0x3F) <<< 10)
        ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .andImm rd rn n immr imms =>
      (0x92000000 : UInt32) ||| ((n &&& 1) <<< 22) ||| ((immr &&& 0x3F) <<< 16)
        ||| ((imms &&& 0x3F) <<< 10) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .orrImm rd rn n immr imms =>
      (0xB2000000 : UInt32) ||| ((n &&& 1) <<< 22) ||| ((immr &&& 0x3F) <<< 16)
        ||| ((imms &&& 0x3F) <<< 10) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .eorImm rd rn n immr imms =>
      (0xD2000000 : UInt32) ||| ((n &&& 1) <<< 22) ||| ((immr &&& 0x3F) <<< 16)
        ||| ((imms &&& 0x3F) <<< 10) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .andsImm rd rn n immr imms =>
      (0xF2000000 : UInt32) ||| ((n &&& 1) <<< 22) ||| ((immr &&& 0x3F) <<< 16)
        ||| ((imms &&& 0x3F) <<< 10) ||| (rn.val.toUInt32 <<< 5) ||| rd.val.toUInt32
  | .udiv rd rn rm => dp2Encode 2 rd rn rm
  | .sdiv rd rn rm => dp2Encode 3 rd rn rm
  | .lslv rd rn rm => dp2Encode 8 rd rn rm
  | .lsrv rd rn rm => dp2Encode 9 rd rn rm
  | .asrv rd rn rm => dp2Encode 10 rd rn rm
  | .rorv rd rn rm => dp2Encode 11 rd rn rm
  | .clz rd rn => oneSourceEncode 4 rd rn
  | .rbit rd rn => oneSourceEncode 0 rd rn
  | .rev16 rd rn => oneSourceEncode 1 rd rn
  | .rev32 rd rn => oneSourceEncode 2 rd rn
  | .rev rd rn => oneSourceEncode 3 rd rn
  | .mrs rd id false => id.code ||| rd.val.toUInt32
  | .mrs rd id true =>
      (id.code ||| 0x00400000) ||| rd.val.toUInt32
  | .msr id rn false => (id.code &&& 0xFFDFFFFF) ||| rn.val.toUInt32
  | .msr id rn true =>
      ((id.code &&& 0xFFDFFFFF) ||| 0x00400000) ||| rn.val.toUInt32
  | .eret => (0xD69F03E0 : UInt32)
  | .b imm26 => (0x14000000 : UInt32) ||| (imm26 &&& 0x03FFFFFF)
  | .bl imm26 => (0x94000000 : UInt32) ||| (imm26 &&& 0x03FFFFFF)
  | .br rn => (0xD61F0000 : UInt32) ||| (rn.val.toUInt32 <<< 5)
  | .blr rn => (0xD63F0000 : UInt32) ||| (rn.val.toUInt32 <<< 5)
  | .bCond cond imm19 consistent =>
      (0x54000000 : UInt32) ||| (if consistent then (0x10 : UInt32) else 0) |||
        ((imm19 &&& 0x7FFFF) <<< 5) ||| condBits cond
  | .cbz rt imm19 =>
      (0xB4000000 : UInt32) ||| ((imm19 &&& 0x7FFFF) <<< 5) ||| rt.val.toUInt32
  | .cbnz rt imm19 =>
      (0xB5000000 : UInt32) ||| ((imm19 &&& 0x7FFFF) <<< 5) ||| rt.val.toUInt32
  | .cbz32 rt imm19 =>
      (0x34000000 : UInt32) ||| ((imm19 &&& 0x7FFFF) <<< 5) ||| rt.val.toUInt32
  | .cbnz32 rt imm19 =>
      (0x35000000 : UInt32) ||| ((imm19 &&& 0x7FFFF) <<< 5) ||| rt.val.toUInt32
  | .ldrLiteral64 rt imm19 =>
      (0x58000000 : UInt32) ||| ((imm19 &&& 0x7FFFF) <<< 5) ||| rt.val.toUInt32
  | .ldrLiteral32 rt imm19 =>
      (0x18000000 : UInt32) ||| ((imm19 &&& 0x7FFFF) <<< 5) ||| rt.val.toUInt32
  | .ldrQ rt rn imm12 =>
      (0x3DC00000 : UInt32) ||| ((imm12 &&& 0xFFF) <<< 10) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .strQ rt rn imm12 =>
      (0x3D800000 : UInt32) ||| ((imm12 &&& 0xFFF) <<< 10) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .ldrD rt rn imm12 =>
      (0xFD400000 : UInt32) ||| ((imm12 &&& 0xFFF) <<< 10) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .strD rt rn imm12 =>
      (0xFD000000 : UInt32) ||| ((imm12 &&& 0xFFF) <<< 10) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .ldrS rt rn imm12 =>
      (0xBD400000 : UInt32) ||| ((imm12 &&& 0xFFF) <<< 10) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .strS rt rn imm12 =>
      (0xBD000000 : UInt32) ||| ((imm12 &&& 0xFFF) <<< 10) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .ldr64 rt rn imm12 =>
      (0xF9400000 : UInt32) ||| ((imm12 &&& 0xFFF) <<< 10) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .str64 rt rn imm12 =>
      (0xF9000000 : UInt32) ||| ((imm12 &&& 0xFFF) <<< 10) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .ldr32 rt rn imm12 =>
      (0xB9400000 : UInt32) ||| ((imm12 &&& 0xFFF) <<< 10) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .str32 rt rn imm12 =>
      (0xB9000000 : UInt32) ||| ((imm12 &&& 0xFFF) <<< 10) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .ldrb rt rn imm12 =>
      (0x39400000 : UInt32) ||| ((imm12 &&& 0xFFF) <<< 10) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .strb rt rn imm12 =>
      (0x39000000 : UInt32) ||| ((imm12 &&& 0xFFF) <<< 10) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .ldrh rt rn imm12 =>
      (0x79400000 : UInt32) ||| ((imm12 &&& 0xFFF) <<< 10) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .strh rt rn imm12 =>
      (0x79000000 : UInt32) ||| ((imm12 &&& 0xFFF) <<< 10) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .ldrsb64 rt rn imm12 =>
      (0x39800000 : UInt32) ||| ((imm12 &&& 0xFFF) <<< 10) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .ldrsh64 rt rn imm12 =>
      (0x79800000 : UInt32) ||| ((imm12 &&& 0xFFF) <<< 10) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .ldrsw rt rn imm12 =>
      (0xB9800000 : UInt32) ||| ((imm12 &&& 0xFFF) <<< 10) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .ldrswPost rt rn imm9 =>
      (0xB8800400 : UInt32) ||| ((imm9 &&& 0x1FF) <<< 12) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .ldrswPre rt rn imm9 =>
      (0xB8800C00 : UInt32) ||| ((imm9 &&& 0x1FF) <<< 12) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .ldr64Reg rt rn rm =>
      (0xF8606800 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .str64Reg rt rn rm =>
      (0xF8206800 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .ldr32Reg rt rn rm =>
      (0xB8606800 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .str32Reg rt rn rm =>
      (0xB8206800 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .ldrbReg rt rn rm =>
      (0x38606800 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .strbReg rt rn rm =>
      (0x38206800 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .ldrhReg rt rn rm =>
      (0x78606800 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .strhReg rt rn rm =>
      (0x78206800 : UInt32) ||| (rm.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .ldr64Post rt rn imm9 =>
      (0xF8400400 : UInt32) ||| ((imm9 &&& 0x1FF) <<< 12) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .str64Post rt rn imm9 =>
      (0xF8000400 : UInt32) ||| ((imm9 &&& 0x1FF) <<< 12) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .ldr64Pre rt rn imm9 =>
      (0xF8400C00 : UInt32) ||| ((imm9 &&& 0x1FF) <<< 12) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .str64Pre rt rn imm9 =>
      (0xF8000C00 : UInt32) ||| ((imm9 &&& 0x1FF) <<< 12) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .ldr32Post rt rn imm9 =>
      (0xB8400400 : UInt32) ||| ((imm9 &&& 0x1FF) <<< 12) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .str32Post rt rn imm9 =>
      (0xB8000400 : UInt32) ||| ((imm9 &&& 0x1FF) <<< 12) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .ldr32Pre rt rn imm9 =>
      (0xB8400C00 : UInt32) ||| ((imm9 &&& 0x1FF) <<< 12) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .str32Pre rt rn imm9 =>
      (0xB8000C00 : UInt32) ||| ((imm9 &&& 0x1FF) <<< 12) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .ldar64 rt rn => (0xC8DFFC00 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .stlr64 rt rn => (0xC89FFC00 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .ldxr64 rt rn => (0xC85F7C00 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .stxr64 ws rt rn =>
      (0xC8007C00 : UInt32) ||| (ws.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .ldar32 rt rn => (0x88DFFC00 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .stlr32 rt rn => (0x889FFC00 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .ldxr32 rt rn => (0x885F7C00 : UInt32) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .stxr32 ws rt rn =>
      (0x88007C00 : UInt32) ||| (ws.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .ldadd64 rs rt rn =>
      (0xF8200000 : UInt32) ||| (rs.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .ldadd32 rs rt rn =>
      (0xB8200000 : UInt32) ||| (rs.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .cas64 rs rt rn =>
      (0xC8A07C00 : UInt32) ||| (rs.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .cas32 rs rt rn =>
      (0x88A07C00 : UInt32) ||| (rs.val.toUInt32 <<< 16) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .ldur64 rt rn imm9 =>
      (0xF8400000 : UInt32) ||| ((imm9 &&& 0x1FF) <<< 12) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .stur64 rt rn imm9 =>
      (0xF8000000 : UInt32) ||| ((imm9 &&& 0x1FF) <<< 12) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .ldur32 rt rn imm9 =>
      (0xB8400000 : UInt32) ||| ((imm9 &&& 0x1FF) <<< 12) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .stur32 rt rn imm9 =>
      (0xB8000000 : UInt32) ||| ((imm9 &&& 0x1FF) <<< 12) ||| (rn.val.toUInt32 <<< 5) ||| rt.val.toUInt32
  | .ldpQ rt rt2 rn imm7 => pairPrefix (0xAD400000 : UInt32) rt rt2 rn imm7
  | .stpQ rt rt2 rn imm7 => pairPrefix (0xAD000000 : UInt32) rt rt2 rn imm7
  | .ldp64 mode rt rt2 rn imm7 =>
      let base : UInt32 :=
        match mode with
        | .offset => 0xA9400000
        | .noAlloc => 0xA8400000
        | _ => 0xA9400000
      pairPrefix base rt rt2 rn imm7
  | .stp64 mode rt rt2 rn imm7 =>
      let base : UInt32 :=
        match mode with
        | .offset => 0xA9000000
        | .noAlloc => 0xA8000000
        | _ => 0xA9000000
      pairPrefix base rt rt2 rn imm7
  | .ldp64Pre rt rt2 rn imm7 => pairPrefix (0xA9C00000 : UInt32) rt rt2 rn imm7
  | .stp64Pre rt rt2 rn imm7 => pairPrefix (0xA9800000 : UInt32) rt rt2 rn imm7
  | .ldp64Post rt rt2 rn imm7 => pairPrefix (0xA8C00000 : UInt32) rt rt2 rn imm7
  | .stp64Post rt rt2 rn imm7 => pairPrefix (0xA8800000 : UInt32) rt rt2 rn imm7
  | .svc imm16 =>
      (0xD4000001 : UInt32) ||| ((imm16 &&& 0xFFFF) <<< 5)
  | .ret rn =>
      (0xD65F0000 : UInt32) ||| (rn.val.toUInt32 <<< 5)

end Arm64
