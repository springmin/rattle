-- SPDX-License-Identifier: Apache-2.0
import Arm64.Base.Bits
import Arm64.Syntax.Instr
import Arm64.State.FpSimd

namespace Arm64

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def field (w : UInt32) (lo len : Nat) : UInt32 :=
  (w >>> UInt32.ofNat lo) &&& ((1 : UInt32) <<< UInt32.ofNat len) - 1

def regField (w : UInt32) (lo : Nat) : Reg :=
  ⟨(field w lo 5).toNat % 32, Nat.mod_lt _ (by decide)⟩

def sextBits (v : UInt32) (bits : Nat) : Int :=
  let mask := 2 ^ bits
  let x := v.toNat % mask
  if x >= 2 ^ (bits - 1) then (x : Int) - (mask : Int) else (x : Int)

/-- Decode an SME2 strided multi-vector LD1/ST1 instruction after the
    fixed load/store and immediate/register-offset opcode bits match. -/
def decodeSmeStrided? (w : UInt32) (isStore isReg isNt : Bool) : Option Instr :=
  let nreg := if ((w >>> 15) &&& 1) != 0 then (4 : UInt32) else 2
  if nreg == 4 && ((w >>> 2) &&& 1) != 0 then none
  else
    let msz := (w >>> 13) &&& 3
    let bits : UInt32 :=
      if msz == 0 then 8 else if msz == 1 then 16
      else if msz == 2 then 32 else 64
    let tBase : UInt32 := if ((w >>> 4) &&& 1) != 0 then 16 else 0
    let zt : UInt32 :=
      if nreg == 2 then (w &&& 7) else (w &&& 3)
    let rt := x (tBase + zt).toNat
    let pg : UInt32 := (8 : UInt32) + ((w >>> 10) &&& 7)
    let rn := regField w 5
    let off : SmeStrideOffset :=
      if isReg then .reg (regField w 16) else .imm ((w >>> 16) &&& 0xF)
    if isNt then
      some (.vFp (.misc (.smeZtOp (.stridedNt isStore bits nreg pg rn rt off))))
    else
      some (.vFp (.misc (.smeZtOp (.strided isStore bits nreg pg rn rt off))))

/-- Decode SME2/SME2.1 multi-vector FP absolute max/min (FAMAX/FAMIN).
    Only the zzw form exists; size 0 is reserved and both 2/4-register
    variants are supported. -/
def decodeSmeFamax? (w : UInt32) (op : SmeMultiVecOp) : Option Instr :=
  let nreg : UInt32 := if ((w >>> 11) &&& 1) != 0 then 4 else 2
  let msz := (w >>> 22) &&& 3
  if msz == 0 then none
  else
    let bits : UInt32 := if msz == 1 then 16 else if msz == 2 then 32 else 64
    let dnField : Nat :=
      if nreg == 2 then (((w >>> 1) &&& 0xF).toNat)
      else (((w >>> 2) &&& 0x7).toNat)
    let mField : Nat :=
      if nreg == 2 then (((w >>> 17) &&& 0xF).toNat)
      else (((w >>> 18) &&& 0x7).toNat)
    let dn := x (dnField * nreg.toNat)
    let zm := x (mField * nreg.toNat)
    some (.vFp (.misc (.smeZtOp (.multiVec true op bits nreg dn zm))))

/-- Decode an SME2 multi-vector arithmetic instruction (`SMAX`-style group
    with 2/4 destination/source vectors, either a single second vector (zzv)
    or a matching second vector group (zzw)). -/
def decodeSmeMultiVec? (w : UInt32) (zzw : Bool)
    (op : SmeMultiVecOp) : Option Instr :=
  let nreg : UInt32 := if ((w >>> 11) &&& 1) != 0 then 4 else 2
  let msz := (w >>> 22) &&& 3
  if nreg == 4 && ((w >>> 1) &&& 1) != 0 then none
  else if zzw && nreg == 4 && ((w >>> 17) &&& 1) != 0 then none
  else
    let bfOp? : Option SmeMultiVecOp :=
      match op with
      | .fmax => some .bfmax
      | .fmin => some .bfmin
      | .fmaxnm => some .bfmaxnm
      | .fminnm => some .bfminnm
      | .fscale => some .bfscale
      | _ => none
    let (actualOp, bits) : SmeMultiVecOp × UInt32 :=
      if msz == 0 then
        match bfOp? with
        | some bop => (bop, 16)
        | none => (op, 8)
      else
        let b : UInt32 :=
          if msz == 1 then 16 else if msz == 2 then 32 else 64
        (op, b)
    let dnField : Nat :=
      if nreg == 2 then (((w >>> 1) &&& 0xF).toNat)
      else (((w >>> 2) &&& 0x7).toNat)
    let dn := x (dnField * nreg.toNat)
    let zm : Reg :=
      if zzw then
        let mField : Nat :=
          if nreg == 2 then (((w >>> 17) &&& 0xF).toNat)
          else (((w >>> 18) &&& 0x7).toNat)
        x (mField * nreg.toNat)
      else
        x (((w >>> 16) &&& 0xF).toNat)
    some (.vFp (.misc (.smeZtOp (.multiVec zzw actualOp bits nreg dn zm))))

/-- Decode an SME2 multi-vector clamp instruction: destination group Zd used
    as the third operand, with single source vectors Zn and Zm. -/
def decodeSmeClamp? (w : UInt32) (kind : SmeClampKind) : Option Instr :=
  let nreg : UInt32 := if ((w >>> 11) &&& 1) != 0 then 4 else 2
  let msz := (w >>> 22) &&& 3
  if nreg == 4 && ((w >>> 1) &&& 1) != 0 then none
  else
    let (actualKind, bits) : SmeClampKind × UInt32 :=
      match kind with
      | .fclamp =>
          if msz == 0 then (.bfclamp, 16)
          else
            let b : UInt32 := if msz == 1 then 16 else if msz == 2 then 32 else 64
            (.fclamp, b)
      | .sclamp =>
          let b : UInt32 :=
            if msz == 0 then 8 else if msz == 1 then 16
            else if msz == 2 then 32 else 64
          (.sclamp, b)
      | .uclamp =>
          let b : UInt32 :=
            if msz == 0 then 8 else if msz == 1 then 16
            else if msz == 2 then 32 else 64
          (.uclamp, b)
      | .bfclamp => (.bfclamp, 16)
    let zdField : Nat :=
      if nreg == 2 then (((w >>> 1) &&& 0xF).toNat)
      else (((w >>> 2) &&& 0x7).toNat)
    let zd := x (zdField * nreg.toNat)
    let zn := x (((w >>> 5) &&& 0x1F).toNat)
    let zm := x (((w >>> 16) &&& 0x1F).toNat)
    some (.vFp (.misc (.smeZtOp (.clamp actualKind bits nreg zd zn zm))))

/-- Decode an SME2 multi-vector FP/integer conversion or rounding instruction
    over 2/4 consecutive S (32-bit) vector registers. -/
def decodeSmeCvt? (w : UInt32) (kind : SmeCvtKind)
    (nreg : UInt32) : Option Instr :=
  let znField : Nat :=
    if nreg == 2 then (((w >>> 6) &&& 0xF).toNat)
    else (((w >>> 7) &&& 0x7).toNat)
  let zdField : Nat :=
    if nreg == 2 then (((w >>> 1) &&& 0xF).toNat)
    else (((w >>> 2) &&& 0x7).toNat)
  let zn := x (znField * nreg.toNat)
  let zd := x (zdField * nreg.toNat)
  some (.vFp (.misc (.smeZtOp (.cvt kind nreg zd zn))))

/-- Decode SME2 ZA single-vector arithmetic ADD/SUB (zzv/zzw/zw forms):
    selected rows span nreg ZA single-vectors via Wv+offset stride. -/
def decodeSmeZaArith? (w : UInt32) (form : SmeZaArithForm)
    (nreg : UInt32) : Option Instr :=
  let kind : SmeZaArithKind :=
    if ((w >>> 3) &&& 1) != 0 then .sub else .add
  let bits : UInt32 := if ((w >>> 22) &&& 1) != 0 then 64 else 32
  let wv := x (8 + ((w >>> 13) &&& 3).toNat)
  let offset := (w >>> 0) &&& 7
  let (zn, zm) : Reg × Reg :=
    match form with
    | .zzv =>
        (x (((w >>> 5) &&& 0x1F).toNat),
          x (((w >>> 16) &&& 0xF).toNat))
    | .zzw =>
        if nreg == 2 then
          (x ((((w >>> 6) &&& 0xF).toNat) * 2),
            x ((((w >>> 17) &&& 0xF).toNat) * 2))
        else
          (x ((((w >>> 7) &&& 0x7).toNat) * 4),
            x ((((w >>> 18) &&& 0x7).toNat) * 4))
    | .zw =>
        if nreg == 2 then
          (x 0, x ((((w >>> 6) &&& 0xF).toNat) * 2))
        else
          (x 0, x ((((w >>> 7) &&& 0x7).toNat) * 4))
  some (.vFp (.misc (.smeZtOp (.zaArith kind form bits nreg wv offset zn zm))))

/-- Decode SME2 ZA single-vector dot-product SDOT/UDOT/BFDOT over 2/4 ZA
    rows selected by Wv+offset stride, using zzv or zzw vector sources. -/
def decodeSmeZaDot? (w : UInt32) (isBf : Bool) (form : SmeZaDotForm)
    (nreg : UInt32) : Option Instr :=
  let kind : SmeZaDotKind :=
    if isBf then .bfdot
    else
      match ((w >>> 4) &&& 1) != 0, ((w >>> 3) &&& 1) != 0 with
      | false, false => .sdot
      | true, false => .udot
      | false, true => .usdot
      | true, true => .sudot
  let bits : UInt32 :=
    if isBf then 32 else if ((w >>> 22) &&& 1) != 0 then 64 else 32
  let wv := x (8 + ((w >>> 13) &&& 3).toNat)
  let offset := (w >>> 0) &&& 7
  let (zn, zm) : Reg × Reg :=
    match form with
    | .zzv =>
        (x (((w >>> 5) &&& 0x1F).toNat),
          x (((w >>> 16) &&& 0xF).toNat))
    | .zzw =>
        if nreg == 2 then
          (x ((((w >>> 6) &&& 0xF).toNat) * 2),
            x ((((w >>> 17) &&& 0xF).toNat) * 2))
        else
          (x ((((w >>> 7) &&& 0x7).toNat) * 4),
            x ((((w >>> 18) &&& 0x7).toNat) * 4))
  some (.vFp (.misc (.smeZtOp (.zaDot kind form bits nreg wv offset zn zm))))

/-- Decode SME2 ZA indexed mixed-sign byte dot products SUDOT/USDOT. -/
def decodeSmeZaDotIdx? (w : UInt32) (kind : SmeZaDotKind)
    (nreg : UInt32) : Option Instr :=
  let wv := x (8 + ((w >>> 13) &&& 3).toNat)
  let offset := w &&& 7
  let zn : Reg :=
    if nreg == 2 then x ((((w >>> 6) &&& 0xF).toNat) * 2)
    else x ((((w >>> 7) &&& 0x7).toNat) * 4)
  let zm := x ((w >>> 16) &&& 0xF).toNat
  let index : UInt32 := (w >>> 10) &&& 3
  some (.vFp (.misc (.smeZtOp
    (.zaDotIdx kind nreg wv offset zn zm index))))

/-- Decode SME2 ZA FP8 dot-product FDOT (2-way to FP16 or 4-way to FP32)
    over 2/4 selected ZA rows in zzv/zzw forms. -/
def decodeSmeZaFp8Dot? (w : UInt32) (form : SmeZaDotForm)
    (bits nreg : UInt32) : Option Instr :=
  let wv := x (8 + ((w >>> 13) &&& 3).toNat)
  let offset := (w >>> 0) &&& 7
  let (zn, zm) : Reg × Reg :=
    match form with
    | .zzv =>
        (x (((w >>> 5) &&& 0x1F).toNat),
          x (((w >>> 16) &&& 0xF).toNat))
    | .zzw =>
        if nreg == 2 then
          (x ((((w >>> 6) &&& 0xF).toNat) * 2),
            x ((((w >>> 17) &&& 0xF).toNat) * 2))
        else
          (x ((((w >>> 7) &&& 0x7).toNat) * 4),
            x ((((w >>> 18) &&& 0x7).toNat) * 4))
  let kind : SmeZaDotKind :=
    if bits == 16 then .fp8dot16 else .fp8dot32
  some (.vFp (.misc (.smeZtOp (.zaDot kind form bits nreg wv offset zn zm))))

/-- Decode SME2 ZA single-vector FP16 2-way dot-product FDOT over 2/4
    selected ZA rows in zzv/zzw forms. -/
def decodeSmeZaFdot? (w : UInt32) (form : SmeZaDotForm)
    (nreg : UInt32) : Option Instr :=
  let wv := x (8 + ((w >>> 13) &&& 3).toNat)
  let offset := (w >>> 0) &&& 7
  let (zn, zm) : Reg × Reg :=
    match form with
    | .zzv =>
        (x (((w >>> 5) &&& 0x1F).toNat),
          x (((w >>> 16) &&& 0xF).toNat))
    | .zzw =>
        if nreg == 2 then
          (x ((((w >>> 6) &&& 0xF).toNat) * 2),
            x ((((w >>> 17) &&& 0xF).toNat) * 2))
        else
          (x ((((w >>> 7) &&& 0x7).toNat) * 4),
            x ((((w >>> 18) &&& 0x7).toNat) * 4))
  some (.vFp (.misc (.smeZtOp (.zaDot .fdot form 32 nreg wv offset zn zm))))

/-- Decode SME2 ZA single-vector FMLA/FMLS (F32/F64 or F16) and
    BFMLA/BFMLS in zzv/zzw forms over 2/4 selected ZA rows. -/
def decodeSmeZaFma? (w : UInt32) (isBf isHalf : Bool)
    (form : SmeZaDotForm) (nreg : UInt32) (opBit : Nat) : Option Instr :=
  let neg := ((w >>> opBit.toUInt32) &&& 1) != 0
  let kind : SmeZaFmaKind :=
    if isBf then (if neg then .bfmls else .bfmla)
    else if isHalf then (if neg then .fmlsHalf else .fmlaHalf)
    else (if neg then .fmls else .fmla)
  let bits : UInt32 :=
    if isBf || isHalf then 16
    else if ((w >>> 22) &&& 1) != 0 then 64 else 32
  let wv := x (8 + ((w >>> 13) &&& 3).toNat)
  let offset := (w >>> 0) &&& 7
  let (zn, zm) : Reg × Reg :=
    match form with
    | .zzv =>
        (x (((w >>> 5) &&& 0x1F).toNat),
          x (((w >>> 16) &&& 0xF).toNat))
    | .zzw =>
        if nreg == 2 then
          (x ((((w >>> 6) &&& 0xF).toNat) * 2),
            x ((((w >>> 17) &&& 0xF).toNat) * 2))
        else
          (x ((((w >>> 7) &&& 0x7).toNat) * 4),
            x ((((w >>> 18) &&& 0x7).toNat) * 4))
  some (.vFp (.misc (.smeZtOp (.zaFma kind form bits nreg wv offset zn zm))))

/-- Decode SME2 ZA single-vector indexed FMLA/FMLS (F16/F32/F64) and
    BFMLA/BFMLS over 2/4 selected ZA rows with a single indexed Zm source. -/
def decodeSmeZaFmaIdx? (w : UInt32) (isBf isHalf : Bool)
    (bits nreg : UInt32) : Option Instr :=
  let neg := ((w >>> 4) &&& 1) != 0
  let kind : SmeZaFmaKind :=
    if isBf then (if neg then .bfmls else .bfmla)
    else if isHalf then (if neg then .fmlsHalf else .fmlaHalf)
    else (if neg then .fmls else .fmla)
  let wv := x (8 + ((w >>> 13) &&& 3).toNat)
  let offset := (w >>> 0) &&& 7
  let zn : Reg :=
    if nreg == 2 then
      x ((((w >>> 6) &&& 0xF).toNat) * 2)
    else
      x ((((w >>> 7) &&& 0x7).toNat) * 4)
  let zm := x ((w >>> 16) &&& 0xF).toNat
  let index : UInt32 :=
    if bits == 16 then
      (((w >>> 10) &&& 3) <<< 1) ||| ((w >>> 3) &&& 1)
    else if bits == 32 then
      (w >>> 10) &&& 3
    else
      (w >>> 10) &&& 1
  some (.vFp (.misc (.smeZtOp (.zaFmaIdx kind bits nreg wv offset zn zm index))))

/-- Decode SME2 ZA single-vector floating-point FADD/FSUB (F32/F64) and
    BFADD in zw form over 2/4 ZA rows with a matching source Z group. -/
def decodeSmeZaFpArith? (w : UInt32) (isBf : Bool)
    (nreg : UInt32) : Option Instr :=
  let kind : SmeZaFpArithKind :=
    if isBf then
      (if ((w >>> 3) &&& 1) != 0 then .bfsub else .bfadd)
    else if ((w >>> 3) &&& 1) != 0 then .fsub else .fadd
  let bits : UInt32 :=
    if isBf then 16
    else if ((w >>> 22) &&& 1) != 0 then 64 else 32
  let wv := x (8 + ((w >>> 13) &&& 3).toNat)
  let offset := (w >>> 0) &&& 7
  let zm : Reg :=
    if nreg == 2 then
      x ((((w >>> 6) &&& 0xF).toNat) * 2)
    else
      x ((((w >>> 7) &&& 0x7).toNat) * 4)
  some (.vFp (.misc (.smeZtOp (.zaFpArith kind bits nreg wv offset zm))))

/-- Decode SME2 ZA widening 16-to-32-bit SMLAL/UMLAL/SMLSL/UMLSL over
    1/2/4 ZA double-vector groups in zzv form or 2/4 in zzw form. -/
def decodeSmeZaWide? (w : UInt32) (form : SmeZaDotForm)
    (nreg : UInt32) : Option Instr :=
  let isSub := ((w >>> 3) &&& 1) != 0
  let isUnsigned := ((w >>> 4) &&& 1) != 0
  let kind : SmeZaWideKind :=
    match isUnsigned, isSub with
    | false, false => .smlal
    | true, false => .umlal
    | false, true => .smlsl
    | true, true => .umlsl
  let wv := x (8 + ((w >>> 13) &&& 3).toNat)
  let offset : UInt32 :=
    if nreg == 1 then ((w >>> 0) &&& 7) <<< 1
    else ((w >>> 0) &&& 3) <<< 1
  let (zn, zm) : Reg × Reg :=
    match form with
    | .zzv =>
        (x (((w >>> 5) &&& 0x1F).toNat),
          x (((w >>> 16) &&& 0xF).toNat))
    | .zzw =>
        if nreg == 2 then
          (x ((((w >>> 6) &&& 0xF).toNat) * 2),
            x ((((w >>> 17) &&& 0xF).toNat) * 2))
        else
          (x ((((w >>> 7) &&& 0x7).toNat) * 4),
            x ((((w >>> 18) &&& 0x7).toNat) * 4))
  some (.vFp (.misc (.smeZtOp (.zaWide kind form nreg wv offset zn zm))))

/-- Decode SME2 ZA widening FP16-to-FP32 FMLAL/FMLSL over 1/2/4 ZA
    double-vector groups in zzv form or 2/4 in zzw form. -/
def decodeSmeZaFmlal? (w : UInt32) (form : SmeZaDotForm)
    (nreg : UInt32) (bf : Bool := false) : Option Instr :=
  let kind : SmeZaFmlalKind :=
    if ((w >>> 3) &&& 1) != 0 then .fmlsl else .fmlal
  let wv := x (8 + ((w >>> 13) &&& 3).toNat)
  let offset : UInt32 :=
    if nreg == 1 then ((w >>> 0) &&& 7) <<< 1
    else ((w >>> 0) &&& 3) <<< 1
  let (zn, zm) : Reg × Reg :=
    match form with
    | .zzv =>
        (x (((w >>> 5) &&& 0x1F).toNat),
          x (((w >>> 16) &&& 0xF).toNat))
    | .zzw =>
        if nreg == 2 then
          (x ((((w >>> 6) &&& 0xF).toNat) * 2),
            x ((((w >>> 17) &&& 0xF).toNat) * 2))
        else
          (x ((((w >>> 7) &&& 0x7).toNat) * 4),
            x ((((w >>> 18) &&& 0x7).toNat) * 4))
  if bf then
    some (.vFp (.misc (.smeZtOp (.smeExt (.zaBfmlal (kind == .fmlsl)
      form nreg wv offset zn zm)))))
  else
    some (.vFp (.misc (.smeZtOp (.zaFmlal kind form nreg wv offset zn zm))))

/-- Decode SME2 ZA widening FP16-to-FP32 indexed FMLAL/FMLSL over
    1/2/4 ZA double-vector groups with one indexed halfword from Zm. -/
def decodeSmeZaFmlalIdx? (w : UInt32) (nreg : UInt32)
    (bf : Bool := false) : Option Instr :=
  let kind : SmeZaFmlalKind :=
    if ((w >>> 3) &&& 1) != 0 then .fmlsl else .fmlal
  let wv := x (8 + ((w >>> 13) &&& 3).toNat)
  let offset : UInt32 :=
    if nreg == 1 then ((w >>> 0) &&& 7) <<< 1
    else ((w >>> 0) &&& 3) <<< 1
  let zm := x ((w >>> 16) &&& 0xF).toNat
  let zn : Reg :=
    if nreg == 1 then
      x ((w >>> 5) &&& 0x1F).toNat
    else if nreg == 2 then
      x ((((w >>> 6) &&& 0xF).toNat) * 2)
    else
      x ((((w >>> 7) &&& 0x7).toNat) * 4)
  let index : UInt32 :=
    if nreg == 1 then
      (((w >>> 15) &&& 1) <<< 2) ||| ((w >>> 10) &&& 3)
    else
      (((w >>> 10) &&& 3) <<< 1) ||| ((w >>> 2) &&& 1)
  if bf then
    some (.vFp (.misc (.smeZtOp (.smeExt (.zaBfmlalIdx (kind == .fmlsl)
      nreg wv offset zn zm index)))))
  else
    some (.vFp (.misc (.smeZtOp
      (.zaFmlalIdx kind nreg wv offset zn zm index))))

/-- Decode SME2 ZA widening FP8-to-FP16 FMLAL over 1/2/4 ZA
    double-vector groups in zzv form or 2/4 in zzw form. -/
def decodeSmeZaFmlalF8? (w : UInt32) (form : SmeZaDotForm)
    (nreg : UInt32) : Option Instr :=
  let wv := x (8 + ((w >>> 13) &&& 3).toNat)
  let offset : UInt32 :=
    if nreg == 1 then (w &&& 7) <<< 1 else (w &&& 3) <<< 1
  let (zn, zm) : Reg × Reg :=
    match form with
    | .zzv =>
        (x ((w >>> 5) &&& 0x1F).toNat,
          x ((w >>> 16) &&& 0xF).toNat)
    | .zzw =>
        if nreg == 2 then
          (x ((((w >>> 6) &&& 0xF).toNat) * 2),
            x ((((w >>> 17) &&& 0xF).toNat) * 2))
        else
          (x ((((w >>> 7) &&& 0x7).toNat) * 4),
            x ((((w >>> 18) &&& 0x7).toNat) * 4))
  some (.vFp (.misc (.smeZtOp (.zaFmlalF8 form nreg wv offset zn zm))))

/-- Decode SME2 ZA indexed FP8-to-FP16 FMLAL over 1/2/4 double-vector
    groups with one indexed byte from Zm per 128-bit segment. -/
def decodeSmeZaFmlalF8Idx? (w : UInt32) (nreg : UInt32) : Option Instr :=
  let wv := x (8 + ((w >>> 13) &&& 3).toNat)
  let offset : UInt32 :=
    if nreg == 1 then (w &&& 7) <<< 1 else (w &&& 3) <<< 1
  let zm := x ((w >>> 16) &&& 0xF).toNat
  let zn : Reg :=
    if nreg == 1 then x ((w >>> 5) &&& 0x1F).toNat
    else if nreg == 2 then x ((((w >>> 6) &&& 0xF).toNat) * 2)
    else x ((((w >>> 7) &&& 0x7).toNat) * 4)
  let index : UInt32 :=
    if nreg == 1 then
      (((w >>> 15) &&& 1) <<< 3) ||| (((w >>> 10) &&& 3) <<< 1) |||
        ((w >>> 3) &&& 1)
    else
      (((w >>> 10) &&& 3) <<< 2) ||| ((w >>> 2) &&& 3)
  some (.vFp (.misc (.smeZtOp
    (.zaFmlalF8Idx nreg wv offset zn zm index))))

/-- Decode SME2 ZA indexed FP16 2-way dot-product FDOT over 2/4 single-vector
    rows with one indexed 32-bit element pair from Zm per 128-bit segment. -/
def decodeSmeZaFdotIdx? (w : UInt32) (nreg : UInt32) : Option Instr :=
  let wv := x (8 + ((w >>> 13) &&& 3).toNat)
  let offset := (w >>> 0) &&& 7
  let zn : Reg :=
    if nreg == 2 then
      x ((((w >>> 6) &&& 0xF).toNat) * 2)
    else
      x ((((w >>> 7) &&& 0x7).toNat) * 4)
  let zm := x ((w >>> 16) &&& 0xF).toNat
  let index := (w >>> 10) &&& 3
  some (.vFp (.misc (.smeZtOp
    (.zaFdotIdx nreg wv offset zn zm index))))

/-- Decode SME2 ZA widening 8/16-to-32/64-bit quad-vector-group
    SMLALL/UMLALL/SMLSLL/UMLSLL over 1/2/4 groups in zzv or 2/4 in zzw. -/
def decodeSmeZaQuad? (w : UInt32) (form : SmeZaDotForm)
    (nreg : UInt32) : Option Instr :=
  let isSub := ((w >>> 3) &&& 1) != 0
  let isUnsigned := ((w >>> 4) &&& 1) != 0
  let kind : SmeZaWideKind :=
    match isUnsigned, isSub with
    | false, false => .smlal
    | true, false => .umlal
    | false, true => .smlsl
    | true, true => .umlsl
  let bits : UInt32 :=
    if ((w >>> 22) &&& 1) != 0 then 64 else 32
  let wv := x (8 + ((w >>> 13) &&& 3).toNat)
  let offset : UInt32 :=
    if nreg == 1 then ((w >>> 0) &&& 3) <<< 2
    else ((w >>> 0) &&& 1) <<< 2
  let (zn, zm) : Reg × Reg :=
    match form with
    | .zzv =>
        (x (((w >>> 5) &&& 0x1F).toNat),
          x (((w >>> 16) &&& 0xF).toNat))
    | .zzw =>
        if nreg == 2 then
          (x ((((w >>> 6) &&& 0xF).toNat) * 2),
            x ((((w >>> 17) &&& 0xF).toNat) * 2))
        else
          (x ((((w >>> 7) &&& 0x7).toNat) * 4),
            x ((((w >>> 18) &&& 0x7).toNat) * 4))
  some (.vFp (.misc (.smeZtOp
    (.zaQuad kind form bits nreg wv offset zn zm))))

def decodeSmeZaQuadMixed? (w : UInt32) (form : SmeZaDotForm)
    (nreg : UInt32) (kind : SmeZaWideKind) : Option Instr :=
  let bits : UInt32 := 32
  let wv := x (8 + ((w >>> 13) &&& 3).toNat)
  let offset : UInt32 :=
    if nreg == 1 then ((w >>> 0) &&& 3) <<< 2
    else ((w >>> 0) &&& 1) <<< 2
  let (zn, zm) : Reg × Reg :=
    match form with
    | .zzv =>
        (x (((w >>> 5) &&& 0x1F).toNat),
          x (((w >>> 16) &&& 0xF).toNat))
    | .zzw =>
        if nreg == 2 then
          (x ((((w >>> 6) &&& 0xF).toNat) * 2),
            x ((((w >>> 17) &&& 0xF).toNat) * 2))
        else
          (x ((((w >>> 7) &&& 0x7).toNat) * 4),
            x ((((w >>> 18) &&& 0x7).toNat) * 4))
  some (.vFp (.misc (.smeZtOp
    (.zaQuad kind form bits nreg wv offset zn zm))))

/-- Decode SME2 ZA indexed FP8 dot-product FDOT (2-way to FP16 or 4-way
    to FP32) over 2/4 selected ZA rows with one indexed pair/group from Zm. -/
def decodeSmeZaFp8DotIdx? (w : UInt32) (bits nreg : UInt32) : Option Instr :=
  let wv := x (8 + ((w >>> 13) &&& 3).toNat)
  let offset := (w >>> 0) &&& 7
  let zn : Reg :=
    if nreg == 2 then
      x ((((w >>> 6) &&& 0xF).toNat) * 2)
    else
      x ((((w >>> 7) &&& 0x7).toNat) * 4)
  let zm := x ((w >>> 16) &&& 0xF).toNat
  let index : UInt32 :=
    if bits == 16 then
      (((w >>> 10) &&& 3) <<< 1) ||| ((w >>> 3) &&& 1)
    else
      (w >>> 10) &&& 3
  some (.vFp (.misc (.smeZtOp
    (.zaFp8DotIdx bits nreg wv offset zn zm index))))

/-- Decode SME2 ZA FP8 FMLALL over 1/2/4 ZA quad-vector groups in zzv form
    or 2/4 in zzw form with FPMR-selected FP8 operands. -/
def decodeSmeZaFmlall? (w : UInt32) (form : SmeZaDotForm)
    (nreg : UInt32) : Option Instr :=
  let wv := x (8 + ((w >>> 13) &&& 3).toNat)
  let offset : UInt32 :=
    if nreg == 1 then ((w >>> 0) &&& 3) <<< 2
    else ((w >>> 0) &&& 1) <<< 2
  let (zn, zm) : Reg × Reg :=
    match form with
    | .zzv =>
        (x ((w >>> 5) &&& 0x1F).toNat,
          x ((w >>> 16) &&& 0xF).toNat)
    | .zzw =>
        if nreg == 2 then
          (x ((((w >>> 6) &&& 0xF).toNat) * 2),
            x ((((w >>> 17) &&& 0xF).toNat) * 2))
        else
          (x ((((w >>> 7) &&& 0x7).toNat) * 4),
            x ((((w >>> 18) &&& 0x7).toNat) * 4))
  some (.vFp (.misc (.smeZtOp
    (.zaFmlall form nreg wv offset zn zm))))

/-- Decode SME2 ZA indexed FP8 FMLALL over 1/2/4 quad-vector groups with one
    indexed byte from Zm per 128-bit segment. -/
def decodeSmeZaFmlallIdx? (w : UInt32) (nreg : UInt32) : Option Instr :=
  let wv := x (8 + ((w >>> 13) &&& 3).toNat)
  let offset : UInt32 :=
    if nreg == 1 then ((w >>> 0) &&& 3) <<< 2
    else ((w >>> 0) &&& 1) <<< 2
  let zm := x ((w >>> 16) &&& 0xF).toNat
  let zn : Reg :=
    if nreg == 1 then x ((w >>> 5) &&& 0x1F).toNat
    else if nreg == 2 then x ((((w >>> 6) &&& 0xF).toNat) * 2)
    else x ((((w >>> 7) &&& 0x7).toNat) * 4)
  let index : UInt32 :=
    if nreg == 1 then
      (((w >>> 15) &&& 1) <<< 3) ||| ((w >>> 10) &&& 7)
    else
      (((w >>> 10) &&& 3) <<< 2) ||| ((w >>> 1) &&& 3)
  some (.vFp (.misc (.smeZtOp
    (.zaFmlallIdx nreg wv offset zn zm index))))

/-- Decode SME2 ZA indexed quad-vector-group widening SMLALL/UMLALL/
    SMLSLL/UMLSLL over 1/2/4 groups with one indexed halfword/byte from Zm. -/
def decodeSmeZaQuadIdx? (w : UInt32) (bits nreg : UInt32) : Option Instr :=
  let isSub := ((w >>> 3) &&& 1) != 0
  let isUnsigned := ((w >>> 4) &&& 1) != 0
  let kind : SmeZaWideKind :=
    match isUnsigned, isSub with
    | false, false => .smlal
    | true, false => .umlal
    | false, true => .smlsl
    | true, true => .umlsl
  let wv := x (8 + ((w >>> 13) &&& 3).toNat)
  let offset : UInt32 :=
    if nreg == 1 then ((w >>> 0) &&& 3) <<< 2
    else ((w >>> 0) &&& 1) <<< 2
  let zm := x ((w >>> 16) &&& 0xF).toNat
  let zn : Reg :=
    if nreg == 1 then
      x ((w >>> 5) &&& 0x1F).toNat
    else if nreg == 2 then
      x ((((w >>> 6) &&& 0xF).toNat) * 2)
    else
      x ((((w >>> 7) &&& 0x7).toNat) * 4)
  let index : UInt32 :=
    if nreg == 1 then
      if bits == 32 then
        (((w >>> 15) &&& 1) <<< 3) ||| ((w >>> 10) &&& 7)
      else
        (((w >>> 15) &&& 1) <<< 2) ||| ((w >>> 10) &&& 3)
    else
      if bits == 32 then
        (((w >>> 10) &&& 3) <<< 2) ||| ((w >>> 1) &&& 3)
      else
        (((w >>> 10) &&& 1) <<< 2) ||| ((w >>> 1) &&& 3)
  some (.vFp (.misc (.smeZtOp
    (.zaQuadIdx kind bits nreg wv offset zn zm index))))

def decodeSmeZaQuadIdxMixed? (w : UInt32) (nreg : UInt32)
    (kind : SmeZaWideKind) : Option Instr :=
  let bits : UInt32 := 32
  let wv := x (8 + ((w >>> 13) &&& 3).toNat)
  let offset : UInt32 :=
    if nreg == 1 then ((w >>> 0) &&& 3) <<< 2
    else ((w >>> 0) &&& 1) <<< 2
  let zm := x ((w >>> 16) &&& 0xF).toNat
  let zn : Reg :=
    if nreg == 1 then x ((w >>> 5) &&& 0x1F).toNat
    else if nreg == 2 then x ((((w >>> 6) &&& 0xF).toNat) * 2)
    else x ((((w >>> 7) &&& 0x7).toNat) * 4)
  let index : UInt32 :=
    if nreg == 1 then
      (((w >>> 15) &&& 1) <<< 3) ||| ((w >>> 10) &&& 7)
    else
      (((w >>> 10) &&& 3) <<< 2) ||| ((w >>> 1) &&& 3)
  some (.vFp (.misc (.smeZtOp
    (.zaQuadIdx kind bits nreg wv offset zn zm index))))

/-- Decode SME2 integer sparse TMOPA (STMOPA/UTMOPA/SUTMOPA/USTMOPA) with
    8-bit 4-way or 16-bit 2-way source elements. -/
def decodeSmeStmopa? (w : UInt32) (kind : SmeStmopaKind)
    (widening : Bool) : Option Instr :=
  let srcBits : UInt32 := if widening then 16 else 8
  let zn := x (((w >>> 6) &&& 0xF).toNat * 2)
  let zm := x ((w >>> 16) &&& 0x1F).toNat
  let k : Nat := 20 + (((w >>> 12) &&& 1).toNat * 8) +
    ((w >>> 10) &&& 3).toNat
  let zk := x k
  let index := (w >>> 4) &&& 3
  let da := w &&& 3
  some (.vFp (.misc (.smeZtOp
    (.stmopa kind srcBits zn zm zk index da))))

/-- Decode SME2 floating-point/BFloat16 MOP4 quarter-tile outer products
    FMOP4A/FMOP4S (non-widening .H/.S/.D) and BFMOP4A/BFMOP4S (.H), plus
    widening 2-way FP16/BF16->FP32 variants. -/
def decodeSmeFpMop4? (w : UInt32) (isBf widening : Bool)
    (srcBits bits : UInt32) : Option Instr :=
  let isSub := ((w >>> 4) &&& (1 : UInt32)) != 0
  let nreg : UInt32 := if ((w >>> 9) &&& (1 : UInt32)) != 0 then 2 else 1
  let mreg : UInt32 := if ((w >>> 20) &&& (1 : UInt32)) != 0 then 2 else 1
  let zn := x (((w >>> 6) &&& 7).toNat * 2)
  let zm := x (16 + ((w >>> 17) &&& 7).toNat * 2)
  let da : UInt32 :=
    if bits == 64 then w &&& 7
    else if bits == 32 then w &&& 3
    else w &&& 1
  some (.vFp (.misc (.smeZtOp
    (.fpMop4 isBf isSub widening srcBits bits nreg mreg zn zm da))))

/-- Decode SME2 FP8 outer products FMOPA (widening 2-way FP8->FP16 and
    widening 4-way FP8->FP32). -/
def decodeSmeFp8Mopa? (w : UInt32) (bits : UInt32) : Option Instr :=
  let zm := regField w 16
  let pg2 := field w 13 3
  let pg1 := field w 10 3
  let zn := regField w 5
  let da : UInt32 := if bits == 16 then w &&& 1 else w &&& 3
  some (.vFp (.misc (.smeZtOp (.fp8Mopa bits da pg1 pg2 zn zm))))

/-- Decode SME2 vertical dot products SVDOT/UVDOT/SUVDOT/USVDOT
    (4-way 8/16-bit and 2-way 16-bit) and BFVDOT. -/
def decodeSmeVdot? (w : UInt32) (kind : SmeVdotKind) : Option Instr :=
  let wv := x (8 + ((w >>> 13) &&& (3 : UInt32)).toNat)
  let offset : UInt32 := w &&& (7 : UInt32)
  let zm := x ((w >>> 16) &&& (0xF : UInt32)).toNat
  let isFour : Bool :=
    match kind with
    | .svdot2 | .uvdot2 | .bfvdot => false
    | _ => true
  let zn :=
    if isFour then x ((((w >>> 7) &&& (0x7 : UInt32)).toNat) * 4)
    else x ((((w >>> 6) &&& (0xF : UInt32)).toNat) * 2)
  let index : UInt32 :=
    match kind with
    | .svdot64 | .uvdot64 => (w >>> 10) &&& (1 : UInt32)
    | _ => (w >>> 10) &&& (3 : UInt32)
  some (.vFp (.misc (.smeZtOp (.vdot kind wv offset zn zm index))))

/-- Decode SME2 FP8 vertical dot products FVDOT (FP8->FP16), FVDOTB and
    FVDOTT (FP8->FP32) over ZA vector rows with one indexed source pair. -/
def decodeSmeFvdot? (w : UInt32) (kind : SmeFvdotKind) : Option Instr :=
  let wv := x (8 + ((w >>> 13) &&& 3).toNat)
  let offset := w &&& 7
  let zn := x ((((w >>> 6) &&& 0xF).toNat) * 2)
  let zm := x ((w >>> 16) &&& 0xF).toNat
  let index : UInt32 :=
    match kind with
    | .f16 =>
        (((w >>> 10) &&& 3) <<< 1) ||| ((w >>> 3) &&& 1)
    | .f16f32 => (w >>> 10) &&& 3
    | _ =>
        (((w >>> 10) &&& 1) <<< 1) ||| ((w >>> 3) &&& 1)
  some (.vFp (.misc (.smeZtOp (.fvdot kind wv offset zn zm index))))

/-- Decode SVE multi-vector FP8 narrowing conversions FCVT/BFCVT two-register
    and FCVT/FCVTN four-register forms. -/
def decodeSmeFp8Cvt2? (w : UInt32) (kind : SmeFp8CvtKind) : Option Instr :=
  let zn := x ((((w >>> 6) &&& 0xF).toNat) * 2)
  let zd := regField w 0
  some (.vFp (.misc (.smeZtOp (.fp8Cvt kind zd zn))))

def decodeSmeFp8Cvt4? (w : UInt32) (kind : SmeFp8CvtKind) : Option Instr :=
  let zn := x ((((w >>> 7) &&& 0x7).toNat) * 4)
  let zd := regField w 0
  some (.vFp (.misc (.smeZtOp (.fp8Cvt kind zd zn))))

/-- Decode multi-vector FP8 widening conversions F1CVT/F2CVT/BF1CVT/BF2CVT
    and deinterleaved F1CVTL/F2CVTL/BF1CVTL/BF2CVTL. -/
def decodeSmeFp8Widen? (w : UInt32) (kind : SmeFp8WidenKind) : Option Instr :=
  let zn := x (((w >>> 5) &&& (0x1F : UInt32)).toNat)
  let zd := x ((((w >>> 1) &&& 0xF).toNat) * 2)
  some (.vFp (.misc (.smeZtOp (.fp8Widen kind zd zn))))

/-- Decode SVE single-vector FP8 widening conversions F1CVT/F2CVT,
    BF1CVT/BF2CVT (even source bytes) and top F1CVTLT/F2CVTLT/
    BF1CVTLT/BF2CVTLT (odd source bytes). -/
def decodeSveFp8Widen? (w : UInt32) (kind : SveFp8CvtKind) : Option Instr :=
  let zn := regField w 5
  let zd := regField w 0
  some (.vFp (.misc (.smeZtOp (.sveFp8Cvt kind zd zn))))

/-- Decode SVE single-vector FP8 narrowing conversions with an aligned
    two-register source pair: FCVTN/BFCVTN (FP16/BF16 inputs) and
    FCVTNB/FCVTNT (FP32 inputs). -/
def decodeSveFp8Narrow? (w : UInt32) (kind : SveFp8CvtKind) : Option Instr :=
  let zn := x ((((w >>> 6) &&& (0xF : UInt32)).toNat) * 2)
  let zd := regField w 0
  some (.vFp (.misc (.smeZtOp (.sveFp8Cvt kind zd zn))))

/-- Decode AdvSIMD FEAT_FP8DOT2/FP8DOT4 FDOT vector forms. -/
def decodeVFp8DotVec? (w : UInt32) (is16 : Bool) : Option Instr :=
  let q := ((w >>> 30) &&& 1) != 0
  let vd := regField w 0
  let vn := regField w 5
  let vm := regField w 16
  some (.vFp (.misc (.smeZtOp (.smeExt
    (.vFp8Dot is16 false q 0 vd vn vm)))))

/-- Decode AdvSIMD FEAT_FP8DOT2/FP8DOT4 FDOT by-element forms. -/
def decodeVFp8DotElem? (w : UInt32) (is16 : Bool) : Option Instr :=
  let q := ((w >>> 30) &&& 1) != 0
  let vd := regField w 0
  let vn := regField w 5
  let h := (w >>> 11) &&& 1
  let l := (w >>> 21) &&& 1
  if is16 then
    let index : UInt32 := (h <<< 2) ||| (l <<< 1) ||| ((w >>> 20) &&& 1)
    let vm := x (field w 16 4).toNat
    some (.vFp (.misc (.smeZtOp (.smeExt
      (.vFp8Dot true true q index vd vn vm)))))
  else
    let index : UInt32 := (h <<< 1) ||| l
    let vm := x (field w 16 5).toNat
    some (.vFp (.misc (.smeZtOp (.smeExt
      (.vFp8Dot false true q index vd vn vm)))))

private def sveBfKindOfOpc? (opc : UInt32) : Option SveBfArithKind :=
  if opc == 0 then some .add
  else if opc == 1 then some .sub
  else if opc == 2 then some .mul
  else if opc == 4 then some .maxnm
  else if opc == 5 then some .minnm
  else if opc == 6 then some .max
  else if opc == 7 then some .min
  else none

private def sveBfUnpredKindOfOpc? (opc : UInt32) : Option SveBfArithKind :=
  if opc == 0 then some .add
  else if opc == 1 then some .sub
  else if opc == 2 then some .mul
  else none

/-- Decode SVE2 FP16/BF16 widening indexed FMLALB/FMLALT/FMLSLB/FMLSLT. -/
def decodeSveFpWideningFmaIdx? (w : UInt32) : Option Instr :=
  let bf16 := ((w >>> 22) &&& 1) != 0
  let sub := ((w >>> 13) &&& 1) != 0
  let top := ((w >>> 10) &&& 1) != 0
  let index : UInt32 := (field w 19 2 <<< 1) ||| ((w >>> 11) &&& 1)
  let zda := regField w 0
  let zn := regField w 5
  let zm := x (field w 16 3).toNat
  some (.vFp (.misc (.smeZtOp (.smeExt
    (.sveFpWideningFmaIdx bf16 sub top index zda zn zm)))))

/-- Decode SVE2 FP8FMA FMLALB/FMLALT vector forms. -/
def decodeSveFp8FmlalVec? (w : UInt32) : Option Instr :=
  let top := ((w >>> 12) &&& 1) != 0
  let zda := regField w 0
  let zn := regField w 5
  let zm := regField w 16
  some (.vFp (.misc (.smeZtOp (.smeExt
    (.sveFp8Fmlal top false 0 zda zn zm)))))

/-- Decode SVE2 FP8FMA FMLALB/FMLALT indexed forms. -/
def decodeSveFp8FmlalIdx? (w : UInt32) : Option Instr :=
  let top := ((w >>> 23) &&& 1) != 0
  let index : UInt32 := (field w 19 2 <<< 2) ||| field w 10 2
  let zda := regField w 0
  let zn := regField w 5
  let zm := x (field w 16 3).toNat
  some (.vFp (.misc (.smeZtOp (.smeExt
    (.sveFp8Fmlal top true index zda zn zm)))))

/-- Decode SVE2 FP8FMA FMLALLBB/BT/TB/TT vector forms: select one byte per
    FP8 32-bit container from both sources. -/
def decodeSveFp8Fmlall? (w : UInt32) : Option Instr :=
  let sel := field w 12 2
  let zda := regField w 0
  let zn := regField w 5
  let zm := regField w 16
  some (.vFp (.misc (.smeZtOp (.smeExt
    (.sveFp8Fmlall sel zda zn zm)))))

/-- Decode SVE2 FP8FMA FMLALLBB/BT/TB/TT indexed forms: select one byte per
    container from Zn and one indexed byte from each 128-bit segment of Zm. -/
def decodeSveFp8FmlallIdx? (w : UInt32) : Option Instr :=
  let sel := field w 22 2
  let zda := regField w 0
  let zn := regField w 5
  let zm := x (field w 16 3).toNat
  let index : UInt32 := (field w 19 2) <<< 2 ||| field w 10 2
  some (.vFp (.misc (.smeZtOp (.smeExt
    (.sveFp8FmlallIdx sel zda zn zm index)))))

/-- Decode SVE2 FDOT vector forms with an explicit kind. -/
def decodeSveFdotVec? (w : UInt32) (kind : SveFdotKind) : Option Instr :=
  let zda := regField w 0
  let zn := regField w 5
  let zm := regField w 16
  some (.vFp (.misc (.smeZtOp (.smeExt
    (.sveFdot kind false 0 zda zn zm)))))

/-- Decode SVE2 FDOT indexed forms with an explicit kind and index. -/
def decodeSveFdotIdx? (w : UInt32) (kind : SveFdotKind)
    (index : UInt32) : Option Instr :=
  let zda := regField w 0
  let zn := regField w 5
  let zm := x (field w 16 3).toNat
  some (.vFp (.misc (.smeZtOp (.smeExt
    (.sveFdot kind true index zda zn zm)))))

/-- Decode SME2 multi-vector half-to-single widening FCVT/FCVTL. -/
def decodeSmeFpCvtWiden? (w : UInt32) (kind : SmeFpCvtWidenKind) : Option Instr :=
  let zn := x (((w >>> 5) &&& (0x1F : UInt32)).toNat)
  let zd := x ((((w >>> 1) &&& 0xF).toNat) * 2)
  some (.vFp (.misc (.smeZtOp (.fpCvtWiden kind zd zn))))

/-- Decode SME2 multi-vector single-to-half/BFloat16 narrowing
    FCVTN/BFCVT/BFCVTN. -/
def decodeSmeFpCvtNarrow? (w : UInt32) (kind : SmeFpCvtNarrowKind) : Option Instr :=
  let zn := x ((((w >>> 6) &&& 0xF).toNat) * 2)
  let zd := regField w 0
  some (.vFp (.misc (.smeZtOp (.fpCvtNarrow kind zd zn))))

/-- Decode two-register SME2 saturating extract-narrow SQCVT/SQCVTU/UQCVT. -/
def decodeSmeSatNarrow2? (w : UInt32) (kind : SmeSatNarrowKind) : Option Instr :=
  let zn := x ((((w >>> 6) &&& (0xF : UInt32)).toNat) * 2)
  let zd := regField w 0
  some (.vFp (.misc (.smeZtOp (.satNarrow kind 2 16 zd zn))))

/-- Decode four-register SME2 saturating extract-narrow SQCVT/SQCVTN/
    SQCVTU/SQCVTUN/UQCVT/UQCVTN with 8-bit or 16-bit destination lanes. -/
def decodeSmeSatNarrow4? (w : UInt32) (kind : SmeSatNarrowKind) : Option Instr :=
  let zn := x ((((w >>> 7) &&& (0x7 : UInt32)).toNat) * 4)
  let zd := regField w 0
  let esize : UInt32 := if ((w >>> 23) &&& (1 : UInt32)) != 0 then 16 else 8
  some (.vFp (.misc (.smeZtOp (.satNarrow kind 4 esize zd zn))))

/-- Decode two-register SME2 saturating rounding shift-right narrow. -/
def decodeSmeSatShiftNarrow2? (w : UInt32)
    (kind : SmeSatShiftNarrowKind) : Option Instr :=
  let imm4 : UInt32 := (w >>> 16) &&& (0xF : UInt32)
  let shift : UInt32 := 16 - imm4
  let zn := x ((((w >>> 6) &&& (0xF : UInt32)).toNat) * 2)
  let zd := regField w 0
  some (.vFp (.misc (.smeZtOp (.satShiftNarrow kind 2 16 shift zd zn))))

/-- Decode four-register SME2 saturating rounding shift-right narrow,
    rejecting the reserved tsize=00 encoding. -/
def decodeSmeSatShiftNarrow4? (w : UInt32)
    (kind : SmeSatShiftNarrowKind) : Option Instr :=
  let tsize : UInt32 := (w >>> 22) &&& (3 : UInt32)
  if tsize == 0 then none
  else
    let esize : UInt32 := if tsize == 1 then 8 else 16
    let imm5 : UInt32 := (w >>> 16) &&& (0x1F : UInt32)
    let combined : UInt32 := (tsize <<< 5) ||| imm5
    let shift : UInt32 := esize * 8 - combined
    let zn := x ((((w >>> 7) &&& (0x7 : UInt32)).toNat) * 4)
    let zd := regField w 0
    some (.vFp (.misc (.smeZtOp
      (.satShiftNarrow kind 4 esize shift zd zn))))

/-- Decode SME2 FP8 sparse TMOP (FTMOPA widening 2-way FP8->FP16 and
    widening 4-way FP8->FP32). -/
def decodeSmeFp8Tmop? (w : UInt32) (bits : UInt32) : Option Instr :=
  let zn := x (((w >>> 6) &&& 0xF).toNat * 2)
  let zm := x ((w >>> 16) &&& 0x1F).toNat
  let k : Nat := 20 + (((w >>> 12) &&& 1).toNat * 8) +
    ((w >>> 10) &&& 3).toNat
  let zk := x k
  let index := (w >>> 4) &&& 3
  let da : UInt32 := if bits == 16 then w &&& 1 else w &&& 3
  some (.vFp (.misc (.smeZtOp (.fp8Tmop bits zn zm zk index da))))

/-- Decode SME2 FP8 MOP4 quarter-tile outer products FMOP4A (widening 2-way
    FP8->FP16 and widening 4-way FP8->FP32). -/
def decodeSmeFp8Mop4? (w : UInt32) (bits : UInt32) : Option Instr :=
  let nreg : UInt32 := if ((w >>> 9) &&& (1 : UInt32)) != 0 then 2 else 1
  let mreg : UInt32 := if ((w >>> 20) &&& (1 : UInt32)) != 0 then 2 else 1
  let zn := x (((w >>> 6) &&& 7).toNat * 2)
  let zm := x (16 + ((w >>> 17) &&& 7).toNat * 2)
  let da : UInt32 := if bits == 16 then w &&& 1 else w &&& 3
  some (.vFp (.misc (.smeZtOp (.fp8Mop4 bits nreg mreg zn zm da))))

/-- Decode SME2 floating-point/BFloat16 sparse TMOP (FTMOPA/BFTMOPA)
    non-widening .H/.S and widening 2-way 16->32 classes. -/
def decodeSmeTmopFp? (w : UInt32) (kind : SmeTmopFpKind) : Option Instr :=
  let zn := x (((w >>> 6) &&& 0xF).toNat * 2)
  let zm := x ((w >>> 16) &&& 0x1F).toNat
  let k : Nat := 20 + (((w >>> 12) &&& 1).toNat * 8) +
    ((w >>> 10) &&& 3).toNat
  let zk := x k
  let index := (w >>> 4) &&& 3
  let isH : Bool :=
    match kind with | .ftmopaH | .bftmopaH => true | _ => false
  let da := if isH then w &&& 1 else w &&& 3
  some (.vFp (.misc (.smeZtOp (.tmop kind zn zm zk index da))))

/-- Decode SME2 MOP4 integer outer-products (SMOP4A/SMOP4S/UMOP4A/UMOP4S)
    for 32-bit non-widening/widening and 64-bit non-widening classes. -/
def decodeSmeMop4? (w : UInt32) (unsigned1 unsigned2 widening : Bool)
    (bits : UInt32) : Option Instr :=
  let isSub := ((w >>> 4) &&& 1) != 0
  let kind : SmeMop4Kind :=
    if unsigned1 then
      if unsigned2 then (if isSub then .umop4s else .umop4a)
      else (if isSub then .usmop4s else .usmop4a)
    else
      if unsigned2 then (if isSub then .sumop4s else .sumop4a)
      else (if isSub then .smop4s else .smop4a)
  let srcBits : UInt32 :=
    if widening then bits / 2 else bits / 4
  let nreg : UInt32 := if ((w >>> 9) &&& 1) != 0 then 2 else 1
  let mreg : UInt32 := if ((w >>> 20) &&& 1) != 0 then 2 else 1
  let zn := x (((w >>> 6) &&& 7).toNat * 2)
  let zm := x (16 + ((w >>> 17) &&& 7).toNat * 2)
  let da : UInt32 := if bits == 64 then field w 0 3 else field w 0 2
  some (.vFp (.misc (.smeZtOp
    (.mop4 kind bits srcBits nreg mreg zn zm da))))

/-- Decode SME tile-slice LD1B/H/W/D/Q or ST1B/H/W/D/Q (scalar plus scalar). -/
def decodeSmeZaMem? (w : UInt32) (isLoad : Bool) (bits : UInt32) : Option Instr :=
  let szLog : Nat :=
    if bits == 8 then 0 else if bits == 16 then 1
    else if bits == 32 then 2 else if bits == 64 then 3 else 4
  let immBits := 4 - szLog
  let comb := field w 0 4
  let tile := comb >>> UInt32.ofNat immBits
  let immMask : UInt32 := ((1 : UInt32) <<< UInt32.ofNat immBits) - 1
  let imm := comb &&& immMask
  let vertical := ((w >>> 15) &&& (1 : UInt32)) != 0
  let ws := x (12 + (field w 13 2).toNat)
  let pg := field w 10 3
  let rn := regField w 5
  let rm := regField w 16
  some (.vFp (.misc (.smeZaMem isLoad bits vertical tile ws imm pg rn rm)))

/-- Decode SME array-vector LDR/STR ZA. -/
def decodeSmeArrayMem? (w : UInt32) (isStore : Bool) : Option Instr :=
  let wv := x (12 + (field w 13 2).toNat)
  let offset := field w 0 4
  let rn := regField w 5
  some (.vFp (.misc (.smeZtOp (.arrayMem isStore wv offset rn))))

/-- Decode SME2 multi-vector ZIP/UZP: two destination registers from two
    single source vectors, or four destination registers from a four-vector
    source group, including the 128-bit element class. -/
def decodeSmeZipUzp? (w : UInt32) (nreg : UInt32)
    (is128 : Bool) : Option Instr :=
  let kind : SmeZipUzpKind :=
    if nreg == 2 then
      if ((w >>> 0) &&& 1) != 0 then .uzp else .zip
    else
      if ((w >>> 1) &&& 1) != 0 then .uzp else .zip
  let bits : UInt32 :=
    if is128 then 128
    else
      let msz := (w >>> 22) &&& 3
      if msz == 0 then 8 else if msz == 1 then 16
      else if msz == 2 then 32 else 64
  if nreg == 2 then
    let zd := x ((((w >>> 1) &&& 0xF).toNat) * 2)
    let zn := x (((w >>> 5) &&& 0x1F).toNat)
    let zm := x (((w >>> 16) &&& 0x1F).toNat)
    some (.vFp (.misc (.smeZtOp (.zipUzp kind bits nreg zd zn zm))))
  else
    let zd := x ((((w >>> 2) &&& 0x7).toNat) * 4)
    let zn := x ((((w >>> 7) &&& 0x7).toNat) * 4)
    some (.vFp (.misc (.smeZtOp (.zipUzp kind bits nreg zd zn (x 0)))))

/-- Decode SME2 multi-vector S/UUNPK widening unpack: 2 dest registers from
    one source vector, or 4 dest registers from a 2-vector source group. -/
def decodeSmeUnpk? (w : UInt32) (kind : SmeUnpkKind) : Option Instr :=
  let msz := (w >>> 22) &&& 3
  let nreg : UInt32 := if ((w >>> 20) &&& 1) != 0 then 4 else 2
  if msz == 0 then none
  else if nreg == 4 && (((w >>> 5) &&& 1) != 0 || ((w >>> 1) &&& 1) != 0) then none
  else
    let bits : UInt32 :=
      if msz == 1 then 16 else if msz == 2 then 32 else 64
    let zdField : Nat :=
      if nreg == 2 then (((w >>> 1) &&& 0xF).toNat)
      else (((w >>> 2) &&& 0x7).toNat)
    let zd := x (zdField * nreg.toNat)
    let zn : Reg :=
      if nreg == 2 then x (((w >>> 5) &&& 0x1F).toNat)
      else x ((((w >>> 6) &&& 0xF).toNat) * 2)
    some (.vFp (.misc (.smeZtOp (.unpk kind bits nreg zd zn))))

/-- Decode SME2p2 multi-vector FP multiply with distinct destination, first
    source and second source register groups. -/
def decodeSmeMultiVecFmul? (w : UInt32) (zzw : Bool) : Option Instr :=
  let msz := (w >>> 22) &&& 3
  let nreg : UInt32 := if ((w >>> 16) &&& 1) != 0 then 4 else 2
  if nreg == 4 && ((w >>> 1) &&& 1) != 0 then none
  else if nreg == 4 && ((w >>> 6) &&& 1) != 0 then none
  else if zzw && nreg == 4 && ((w >>> 17) &&& 1) != 0 then none
  else
    let (op, bits) : SmeMultiVec3Op × UInt32 :=
      if msz == 0 then (.bfmul, 16)
      else if msz == 1 then (.fmul, 16)
      else if msz == 2 then (.fmul, 32)
      else (.fmul, 64)
    let zdField : Nat :=
      if nreg == 2 then (((w >>> 1) &&& 0xF).toNat)
      else (((w >>> 2) &&& 0x7).toNat)
    let znField : Nat :=
      if nreg == 2 then (((w >>> 6) &&& 0xF).toNat)
      else (((w >>> 7) &&& 0x7).toNat)
    let zd := x (zdField * nreg.toNat)
    let zn := x (znField * nreg.toNat)
    let zm : Reg :=
      if zzw then
        let mField : Nat :=
          if nreg == 2 then (((w >>> 17) &&& 0xF).toNat)
          else (((w >>> 18) &&& 0x7).toNat)
        x (mField * nreg.toNat)
      else
        x (((w >>> 17) &&& 0xF).toNat)
    some (.vFp (.misc (.smeZtOp (.multiVec3 zzw op bits nreg zd zn zm))))

def condOfNat? : Nat → Option Cond
  | 0 => some .eq
  | 1 => some .ne
  | 2 => some .cs
  | 3 => some .cc
  | 4 => some .mi
  | 5 => some .pl
  | 6 => some .vs
  | 7 => some .vc
  | 8 => some .hi
  | 9 => some .ls
  | 10 => some .ge
  | 11 => some .lt
  | 12 => some .gt
  | 13 => some .le
  | 14 => some .al
  | _ => none

def condBits : Cond → UInt32
  | .eq => 0 | .ne => 1 | .cs => 2 | .cc => 3
  | .mi => 4 | .pl => 5 | .vs => 6 | .vc => 7
  | .hi => 8 | .ls => 9 | .ge => 10 | .lt => 11
  | .gt => 12 | .le => 13 | .al => 14

def shiftKindOfNat? : Nat → Option ShiftKind
  | 0 => some .lsl
  | 1 => some .lsr
  | 2 => some .asr
  | 3 => some .ror
  | _ => none

def shiftKindBits : ShiftKind → UInt32
  | .lsl => 0 | .lsr => 1 | .asr => 2 | .ror => 3

private def packedShiftField (w : UInt32) : UInt32 :=
  (field w 22 2 <<< 8) ||| field w 10 6

private def decodeIchAp? (base : UInt32) : Option SysRegId :=
  if (base &&& (0x1F : UInt32)) != 0 then none
  else
    let off := ((base - 0xD53CC800) >>> 5).toNat
    match off with
    | 0 => some .ichAp0r0El2
    | 1 => some .ichAp0r1El2
    | 2 => some .ichAp0r2El2
    | 3 => some .ichAp0r3El2
    | 8 => some .ichAp1r0El2
    | 9 => some .ichAp1r1El2
    | 10 => some .ichAp1r2El2
    | 11 => some .ichAp1r3El2
    | _ => none

private def decodeIccAp? (base : UInt32) : Option SysRegId :=
  if (base &&& (0x1F : UInt32)) != 0 then none
  else
    let off := ((base - 0xD538C880) >>> 5).toNat
    match off with
    | 0 => some .iccAp0r0El1
    | 1 => some .iccAp0r1El1
    | 2 => some .iccAp0r2El1
    | 3 => some .iccAp0r3El1
    | 4 => some .iccAp1r0El1
    | 5 => some .iccAp1r1El1
    | 6 => some .iccAp1r2El1
    | 7 => some .iccAp1r3El1
    | _ => none

private def sysRegIdOfCode? (w : UInt32) : Option SysRegId :=
  let base := w &&& 0xFFFFFFE0
  if base = 0xD5381020 then some .actlrEl1
  else if base = 0xD5387400 then some .parEl1
  else if base = 0xD5382000 then some .ttbr0El1
  else if base = 0xD5382020 then some .ttbr1El1
  else if base = 0xD53D2000 then some .ttbr0El12
  else if base = 0xD53D2020 then some .ttbr1El12
  else if base = 0xD53D1000 then some .sctlrEl12
  else if base = 0xD53D1060 then some .sctlr2El12
  else if base = 0xD53D1040 then some .cpacrEl12
  else if base = 0xD53D2040 then some .tcrEl12
  else if base = 0xD53DA200 then some .mairEl12
  else if base = 0xD53D12C0 then some .smcrEl12
  else if base = 0xD53DC000 then some .vbarEl12
  else if base = 0xD53D4020 then some .elrEl12
  else if base = 0xD53D4000 then some .spsrEl12
  else if base = 0xD53D5200 then some .esrEl12
  else if base = 0xD53D6000 then some .farEl12
  else if base = 0xD53DD020 then some .contextidrEl12
  else if base = 0xD53D5100 then some .afsr0El12
  else if base = 0xD53D5120 then some .afsr1El12
  else if base = 0xD53DA300 then some .amairEl12
  else if base = 0xD53D1200 then some .zcrEl12
  else if base = 0xD53D5600 then some .tfsrEl12
  else if base = 0xD53DE100 then some .cntkctlEl12
  else if base = 0xD53DD0E0 then some .scxtnumEl12
  else if base = 0xD53D60A0 then some .pfarEl12
  else if base = 0xD5359000 then some .brbcrEl12
  else if base = 0xD53D9900 then some .pmscrEl12
  else if base = 0xD53DA500 then some .mpam1El12
  else if base = 0xD5359D60 then some .spmaccessrEl12
  else if base = 0xD5381000 then some .sctlrEl1
  else if base = 0xD5381060 then some .sctlr2El1
  else if base = 0xD5382040 then some .tcrEl1
  else if base = 0xD538A200 then some .mairEl1
  else if base = 0xD5381040 then some .cpacrEl1
  else if base = 0xD53812C0 then some .smcrEl1
  else if base = 0xD5381280 then some .smpriEl1
  else if base = 0xD538C000 then some .vbarEl1
  else if base = 0xD5384020 then some .elrEl1
  else if base = 0xD5384000 then some .spsrEl1
  else if base = 0xD5385200 then some .esrEl1
  else if base = 0xD5386000 then some .farEl1
  else if base = 0xD538D020 then some .contextidrEl1
  else if base = 0xD53CD020 then some .contextidrEl2
  else if base = 0xD5385100 then some .afsr0El1
  else if base = 0xD5385120 then some .afsr1El1
  else if base = 0xD538A300 then some .amairEl1
  else if base = 0xD5381200 then some .zcrEl1
  else if base = 0xD53C1200 then some .zcrEl2
  else if base = 0xD53E1200 then some .zcrEl3
  else if base = 0xD538D0A0 then some .accdataEl1
  else if base = 0xD5382060 then some .tcr2El1
  else if base = 0xD53C2060 then some .tcr2El2
  else if base = 0xD53D2060 then some .tcr2El12
  else if base = 0xD538A260 then some .pirEl1
  else if base = 0xD538A240 then some .pire0El1
  else if base = 0xD53BA280 then some .porEl0
  else if base = 0xD538A280 then some .porEl1
  else if base = 0xD53DA260 then some .pirEl12
  else if base = 0xD53DA240 then some .pire0El12
  else if base = 0xD53DA280 then some .porEl12
  else if base = 0xD53CA260 then some .pirEl2
  else if base = 0xD53CA240 then some .pire0El2
  else if base = 0xD53CA280 then some .porEl2
  else if base = 0xD53EA260 then some .pirEl3
  else if base = 0xD53EA280 then some .porEl3
  else if base = 0xD53CA2A0 then some .s2pirEl2
  else if base = 0xD538A2A0 then some .s2porEl1
  else if base = 0xD5380760 then some .idAa64Mmfr3El1
  else if base = 0xD5382540 then some .gcscre0El1
  else if base = 0xD5382500 then some .gcscrEl1
  else if base = 0xD53C2500 then some .gcscrEl2
  else if base = 0xD53E2500 then some .gcscrEl3
  else if base = 0xD53D2500 then some .gcscrEl12
  else if base = 0xD53B2520 then some .gcsprEl0
  else if base = 0xD5382520 then some .gcsprEl1
  else if base = 0xD53C2520 then some .gcsprEl2
  else if base = 0xD53E2520 then some .gcsprEl3
  else if base = 0xD53D2520 then some .gcsprEl12
  else if base = 0xD5385600 then some .tfsrEl1
  else if base = 0xD5385620 then some .tfsre0El1
  else if base = 0xD53810C0 then some .gcrEl1
  else if base = 0xD53810A0 then some .rgsrEl1
  else if base = 0xD5382100 then some .apiaKeyLoEl1
  else if base = 0xD5382120 then some .apiaKeyHiEl1
  else if base = 0xD5382140 then some .apibKeyLoEl1
  else if base = 0xD5382160 then some .apibKeyHiEl1
  else if base = 0xD5382200 then some .apdaKeyLoEl1
  else if base = 0xD5382220 then some .apdaKeyHiEl1
  else if base = 0xD5382240 then some .apdbKeyLoEl1
  else if base = 0xD5382260 then some .apdbKeyHiEl1
  else if base = 0xD5382300 then some .apgaKeyLoEl1
  else if base = 0xD5382320 then some .apgaKeyHiEl1
  else if base = 0xD53BE020 then some .cntpctEl0
  else if base = 0xD53BE0A0 then some .cntpctssEl0
  else if base = 0xD53BE240 then some .cntpCvalEl0
  else if base = 0xD53BE220 then some .cntpCtlEl0
  else if base = 0xD53BE200 then some .cntpTvalEl0
  else if base = 0xD53BE040 then some .cntvctEl0
  else if base = 0xD53BE0C0 then some .cntvctssEl0
  else if base = 0xD53BE340 then some .cntvCvalEl0
  else if base = 0xD53BE320 then some .cntvCtlEl0
  else if base = 0xD53BE300 then some .cntvTvalEl0
  else if base = 0xD53BE000 then some .cntfrqEl0
  else if base = 0xD53DE200 then some .cntpTvalEl02
  else if base = 0xD53DE220 then some .cntpCtlEl02
  else if base = 0xD53DE240 then some .cntpCvalEl02
  else if base = 0xD53DE300 then some .cntvTvalEl02
  else if base = 0xD53DE320 then some .cntvCtlEl02
  else if base = 0xD53DE340 then some .cntvCvalEl02
  else if base = 0xD53B00E0 then some .dczidEl0
  else if base = 0xD53B2400 then some .rndr
  else if base = 0xD53B2420 then some .rndrrs
  else if base = 0xD5390080 then some .gmidEl1
  else if base = 0xD5380000 then some .midrEl1
  else if base = 0xD53800A0 then some .mpidrEl1
  else if base = 0xD5380400 then some .idAa64Pfr0El1
  else if base = 0xD5380700 then some .idAa64Mmfr0El1
  else if base = 0xD5380600 then some .idAa64Isar0El1
  else if base = 0xD5380420 then some .idAa64Pfr1El1
  else if base = 0xD5380500 then some .idAa64Dfr0El1
  else if base = 0xD5380620 then some .idAa64Isar1El1
  else if base = 0xD5380640 then some .idAa64Isar2El1
  else if base = 0xD5380440 then some .idAa64Pfr2El1
  else if base = 0xD5380660 then some .idAa64Isar3El1
  else if base = 0xD5380780 then some .idAa64Mmfr4El1
  else if base = 0xD5380720 then some .idAa64Mmfr1El1
  else if base = 0xD5380740 then some .idAa64Mmfr2El1
  else if base = 0xD5380480 then some .idAa64Zfr0El1
  else if base = 0xD53804A0 then some .idAa64Smfr0El1
  else if base = 0xD53800C0 then some .revidrEl1
  else if base = 0xD53900E0 then some .aidrEl1
  else if base = 0xD53900C0 then some .smidrEl1
  else if base = 0xD5380100 then some .idPfr0El1
  else if base = 0xD538B000 then some .impDefCrn11El1
  else if base = 0xD538F000 then some .impDefCrn15El1
  else if base = 0xD538A400 then some .lorSaEl1
  else if base = 0xD538A420 then some .lorEaEl1
  else if base = 0xD538A440 then some .lorNEl1
  else if base = 0xD538A460 then some .lorCEl1
  else if base = 0xD538A4E0 then some .lorIdEl1
  else if base = 0xD5385300 then some .errIdrEl1
  else if base = 0xD5385320 then some .errSelrEl1
  else if base = 0xD5385400 then some .erxFrEl1
  else if base = 0xD5385420 then some .erxCtlrEl1
  else if base = 0xD5385440 then some .erxStatusEl1
  else if base = 0xD5385460 then some .erxAddrEl1
  else if base = 0xD5385480 then some .erxPfGfEl1
  else if base = 0xD53854A0 then some .erxPfGctlEl1
  else if base = 0xD53854C0 then some .erxPfGcdnEl1
  else if base = 0xD5385500 then some .erxMisc0El1
  else if base = 0xD5385520 then some .erxMisc1El1
  else if base = 0xD5385540 then some .erxMisc2El1
  else if base = 0xD5385560 then some .erxMisc3El1
  else if base = 0xD53B0020 then some .ctrEl0
  else if base = 0xD5390000 then some .ccsidrEl1
  else if base = 0xD5390020 then some .clidrEl1
  else if base = 0xD5390040 then some .ccsidr2El1
  else if base = 0xD53A0000 then some .csselrEl1
  else if base = 0xD53C1100 then some .hcrEl2
  else if base = 0xD53C1140 then some .cptrEl2
  else if base = 0xD53C12C0 then some .smcrEl2
  else if base = 0xD53C12A0 then some .smprimapEl2
  else if base = 0xD53C2200 then some .vncrEl2
  else if base = 0xD53C2100 then some .vttbrEl2
  else if base = 0xD53C2140 then some .vtcrEl2
  else if base = 0xD53CC000 then some .vbarEl2
  else if base = 0xD53C4020 then some .elrEl2
  else if base = 0xD53C4000 then some .spsrEl2
  else if base = 0xD53C5200 then some .esrEl2
  else if base = 0xD53C6000 then some .farEl2
  else if base = 0xD53E4100 then some .spEl2
  else if base = 0xD53CD040 then some .tpidrEl2
  else if base = 0xD53CD0E0 then some .scxtnumEl2
  else if base = 0xD53C00A0 then some .vmpidrEl2
  else if base = 0xD53CE0C0 then some .cntpoffEl2
  else if base = 0xD53C1240 then some .hcrxEl2
  else if base = 0xD53C1120 then some .mdcrEl2
  else if base = 0xD53C1160 then some .hstrEl2
  else if base = 0xD53C1180 then some .hfgrtrEl2
  else if base = 0xD53C11A0 then some .hfgwtrEl2
  else if base = 0xD53C11C0 then some .hfgitrEl2
  else if base = 0xD53C3180 then some .hdfgrtrEl2
  else if base = 0xD53C31A0 then some .hdfgwtrEl2
  else if base = 0xD53C3100 then some .hdfgrtr2El2
  else if base = 0xD53C3120 then some .hdfgwtr2El2
  else if base = 0xD53C3140 then some .hfgrtr2El2
  else if base = 0xD53C3160 then some .hfgwtr2El2
  else if base = 0xD53C31E0 then some .hfgitr2El2
  else if base = 0xD53C31C0 then some .hafgrtrEl2
  else if base = 0xD53E11A0 then some .fgwte3El3
  else if base = 0xD53E1320 then some .mdcrEl3
  else if base >= 0xD53BE800 && base <= 0xD53BEBC0 then
    some (.pmevcntr (((base - 0xD53BE800) >>> 5)))
  else if base >= 0xD53BEC00 && base <= 0xD53BEFC0 then
    some (.pmevtyper (((base - 0xD53BEC00) >>> 5)))
  else if base = 0xD530EBE0 then some .pmccntsvrEl1
  else if base = 0xD530EC00 then some .pmicntsvrEl1
  else if (base &&& 0xFFFFFC1F) == 0xD530E800 then
    let n : UInt32 := (((base >>> 8) &&& 3) <<< 3) ||| ((base >>> 5) &&& 7)
    if n < 31 then some (.pmevcntsvr n) else none
  else if base = 0xD5389D60 then some .pmsscrEl1
  else if base = 0xD53B9D20 then some .pmxevtyperEl0
  else if base = 0xD53B9D40 then some .pmxevcntrEl0
  else if base = 0xD53B9C00 then some .pmcrEl0
  else if base = 0xD53B9C20 then some .pmcntensetEl0
  else if base = 0xD53B9C40 then some .pmcntenclrEl0
  else if base = 0xD53B9C60 then some .pmovsclrEl0
  else if base = 0xD53B9C80 then some .pmswincEl0
  else if base = 0xD53B9CA0 then some .pmselrEl0
  else if base = 0xD53B9CC0 then some .pmceid0El0
  else if base = 0xD53B9CE0 then some .pmceid1El0
  else if base = 0xD53B9D00 then some .pmccntrEl0
  else if base = 0xD53BEFE0 then some .pmccfiltrEl0
  else if base = 0xD53B9E00 then some .pmuserenrEl0
  else if base = 0xD53B9D80 then some .pmzrEl0
  else if base = 0xD53B9E60 then some .pmovssetEl0
  else if base = 0xD5389E20 then some .pmintensetEl1
  else if base = 0xD5389E40 then some .pmintenclrEl1
  else if base = 0xD5389EC0 then some .pmmirEl1
  else if base = 0xD53BD200 then some .amcrEl0
  else if base = 0xD53BD220 then some .amcfgrEl0
  else if base = 0xD53BD240 then some .amcgcrEl0
  else if base = 0xD53BD260 then some .amuserenrEl0
  else if base = 0xD53BD2C0 then some .amcg1idrEl0
  else if base = 0xD53BD280 then some .amcntenclr0El0
  else if base = 0xD53BD2A0 then some .amcntenset0El0
  else if base = 0xD53BD300 then some .amcntenclr1El0
  else if base = 0xD53BD320 then some .amcntenset1El0
  else if (base &&& 0xFFFFFF9F) == 0xD53BD400 &&
      ((base >>> 5) &&& 7) < 4 then
    some (.amevcntr0 (((base >>> 5) &&& 7)))
  else if (base &&& 0xFFFFFF9F) == 0xD53BD600 &&
      ((base >>> 5) &&& 7) < 4 then
    some (.amevtyper0 (((base >>> 5) &&& 7)))
  else if (base &&& 0xFFFFFE1F) == 0xD53BDC00 then
    let n : UInt32 := (((base >>> 8) &&& 1) <<< 3) ||| ((base >>> 5) &&& 7)
    some (.amevcntr1 n)
  else if (base &&& 0xFFFFFE1F) == 0xD53BDE00 then
    let n : UInt32 := (((base >>> 8) &&& 1) <<< 3) ||| ((base >>> 5) &&& 7)
    some (.amevtyper1 n)
  else if (base &&& 0xFFFFFE1F) == 0xD53CD800 then
    let n : UInt32 := (((base >>> 8) &&& 1) <<< 3) ||| ((base >>> 5) &&& 7)
    some (.amevcntvoff0 n)
  else if (base &&& 0xFFFFFE1F) == 0xD53CDA00 then
    let n : UInt32 := (((base >>> 8) &&& 1) <<< 3) ||| ((base >>> 5) &&& 7)
    some (.amevcntvoff1 n)
  else if base >= 0xD5300080 && base <= 0xD5300F80 && (base &&& 0xFF) == 0x80 then
    some (.dbgbvr (((base - 0xD5300080) >>> 8)))
  else if base >= 0xD53000A0 && base <= 0xD5300FA0 && (base &&& 0xFF) == 0xA0 then
    some (.dbgbcr (((base - 0xD53000A0) >>> 8)))
  else if base >= 0xD53000C0 && base <= 0xD5300FC0 && (base &&& 0xFF) == 0xC0 then
    some (.dbgwvr (((base - 0xD53000C0) >>> 8)))
  else if base >= 0xD53000E0 && base <= 0xD5300FE0 && (base &&& 0xFF) == 0xE0 then
    some (.dbgwcr (((base - 0xD53000E0) >>> 8)))
  else if base = 0xD5300240 then some .mdscrEl1
  else if base = 0xD5300200 then some .mdccintEl1
  else if base = 0xD5330100 then some .mdccsrEl0
  else if base = 0xD5330400 then some .dbgdtrEl0
  else if base = 0xD53B4520 then some .dlrEl0
  else if base = 0xD53B4500 then some .dspsrEl0
  else if base = 0xD5380120 then some .idPfr1El1
  else if base = 0xD5380380 then some .idPfr2El1
  else if base = 0xD5380140 then some .idDfr0El1
  else if base = 0xD53803A0 then some .idDfr1El1
  else if base = 0xD5380180 then some .idMmfr0El1
  else if base = 0xD53801A0 then some .idMmfr1El1
  else if base = 0xD53801C0 then some .idMmfr2El1
  else if base = 0xD53801E0 then some .idMmfr3El1
  else if base = 0xD53802C0 then some .idMmfr4El1
  else if base = 0xD53803C0 then some .idMmfr5El1
  else if base = 0xD5380200 then some .idIsar0El1
  else if base = 0xD5380220 then some .idIsar1El1
  else if base = 0xD5380240 then some .idIsar2El1
  else if base = 0xD5380260 then some .idIsar3El1
  else if base = 0xD5380280 then some .idIsar4El1
  else if base = 0xD53802A0 then some .idIsar5El1
  else if base = 0xD53802E0 then some .idIsar6El1
  else if base = 0xD53C4300 then some .spsrIrq
  else if base = 0xD53C4320 then some .spsrAbt
  else if base = 0xD53C4340 then some .spsrUnd
  else if base = 0xD53C4360 then some .spsrFiq
  else if base = 0xD53C3000 then some .dacr32El2
  else if base = 0xD53C5300 then some .fpexc32El2
  else if base = 0xD53C5020 then some .ifsr32El2
  else if base = 0xD53C1320 then some .sder32El2
  else if base = 0xD53E1120 then some .sder32El3
  else if base = 0xD5330500 then some .dbgdtrrxEl0
  else if base = 0xD5300040 then some .osdtrrxEl1
  else if base = 0xD5300340 then some .osdtrtxEl1
  else if base = 0xD5300640 then some .oseccrEl1
  else if base = 0xD5301000 then some .mdrarEl1
  else if base = 0xD53078C0 then some .dbgclaimsetEl1
  else if base = 0xD53079C0 then some .dbgclaimclrEl1
  else if base = 0xD5307EC0 then some .dbgauthstatusEl1
  else if base = 0xD5340700 then some .dbgvcr32El2
  else if base = 0xD5381220 then some .trfcrEl1
  else if base = 0xD53C1220 then some .trfcrEl2
  else if base = 0xD53D1220 then some .trfcrEl12
  else if base = 0xD5381260 then some .trcitecrEl1
  else if base = 0xD53C1260 then some .trcitecrEl2
  else if base = 0xD53D1260 then some .trcitecrEl12
  else if base = 0xD5389B00 then some .trblimitrEl1
  else if base = 0xD5389B20 then some .trbptrEl1
  else if base = 0xD5389B40 then some .trbbaserEl1
  else if base = 0xD5389B60 then some .trbsrEl1
  else if base = 0xD5389B80 then some .trbmarEl1
  else if base = 0xD5389BC0 then some .trbtrgEl1
  else if base = 0xD5389BE0 then some .trbidrEl1
  else if base = 0xD53C9B60 then some .trbsrEl2
  else if base = 0xD53E9B60 then some .trbsrEl3
  else if base = 0xD53D9B60 then some .trbsrEl12
  else if base = 0xD5389BA0 then some .trbmpamEl1
  else if base = 0xD538A220 then some .mair2El1
  else if base = 0xD53CA120 then some .mair2El2
  else if base = 0xD53EA120 then some .mair2El3
  else if base = 0xD53DA220 then some .mair2El12
  else if base = 0xD538A320 then some .amair2El1
  else if base = 0xD53CA320 then some .amair2El2
  else if base = 0xD53EA320 then some .amair2El3
  else if base = 0xD53DA320 then some .amair2El12
  else if base = 0xD53CA800 then some .mecidP0El2
  else if base = 0xD53CA820 then some .mecidA0El2
  else if base = 0xD53CA840 then some .mecidP1El2
  else if base = 0xD53CA860 then some .mecidA1El2
  else if base = 0xD53CA8E0 then some .mecidrEl2
  else if base = 0xD53CA900 then some .vmecidPEl2
  else if base = 0xD53CA920 then some .vmecidAEl2
  else if base = 0xD53EAA20 then some .mecidRlAEl3
  else if base = 0xD53C2380 then some .hacdbsbrEl2
  else if base = 0xD53C23A0 then some .hacdbsconsEl2
  else if base = 0xD53E21C0 then some .gpccrEl3
  else if base = 0xD53E2180 then some .gptbrEl3
  else if base = 0xD53E21A0 then some .gpcbwEl3
  else if base = 0xD53C2340 then some .hdbssbrEl2
  else if base = 0xD53C2360 then some .hdbssprodEl2
  else if base = 0xD5309D60 then some .spmaccessrEl1
  else if base = 0xD5349D60 then some .spmaccessrEl2
  else if base = 0xD5369D60 then some .spmaccessrEl3
  else if base = 0xD5309D80 then some .spmiidrEl1
  else if base = 0xD5309DA0 then some .spmdevarchEl1
  else if base = 0xD5309DC0 then some .spmdevaffEl1
  else if base = 0xD5309DE0 then some .spmcfgrEl1
  else if base = 0xD5309E20 then some .spmintensetEl1
  else if base = 0xD5309E40 then some .spmintenclrEl1
  else if base = 0xD5339C00 then some .spmcrEl0
  else if base = 0xD5339C20 then some .spmcntensetEl0
  else if base = 0xD5339C40 then some .spmcntenclrEl0
  else if base = 0xD5339C60 then some .spmovsclrEl0
  else if base = 0xD5339CA0 then some .spmselrEl0
  else if base = 0xD5339E60 then some .spmovssetEl0
  else if base = 0xD5379EE0 then some .spmscrEl1
  else if base = 0xD5369EE0 then some .spmrootcrEl3
  else if base = 0xD5380520 then some .idAa64Dfr1El1
  else if base = 0xD5380540 then some .idAa64Dfr2El1
  else if base = 0xD5389AA0 then some .pmbmarEl1
  else if base = 0xD5389A80 then some .pmsdsfrEl1
  else if base = 0xD53C5100 then some .afsr0El2
  else if base = 0xD53C5120 then some .afsr1El2
  else if base = 0xD53E5100 then some .afsr0El3
  else if base = 0xD53E5120 then some .afsr1El3
  else if base = 0xD53CA300 then some .amairEl2
  else if base = 0xD53EA300 then some .amairEl3
  else if base = 0xD53C1020 then some .actlrEl2
  else if base = 0xD53E1020 then some .actlrEl3
  else if base = 0xD53C6080 then some .hpfarEl2
  else if base = 0xD53E60A0 then some .mfarEl3
  else if base = 0xD53C60A0 then some .pfarEl2
  else if base = 0xD538C120 then some .disrEl1
  else if base = 0xD53CC120 then some .vdisrEl2
  else if base = 0xD53EC120 then some .vdisrEl3
  else if base = 0xD53C5260 then some .vsesrEl2
  else if base = 0xD53E5260 then some .vsesrEl3
  else if base = 0xD53C11E0 then some .hacrEl2
  else if base = 0xD5380580 then some .idAa64Afr0El1
  else if base = 0xD53805A0 then some .idAa64Afr1El1
  else if base = 0xD5380160 then some .idAfr0El1
  else if base = 0xD53C1400 then some .sctlrMaskEl2
  else if base = 0xD53C1420 then some .actlrMaskEl2
  else if base = 0xD53C1440 then some .cptrMaskEl2
  else if base = 0xD53C1460 then some .sctlr2MaskEl2
  else if base = 0xD53C2740 then some .tcrMaskEl2
  else if base = 0xD53C2760 then some .tcr2MaskEl2
  else if base = 0xD53804E0 then some .idAa64Fpfr0El1
  else if base = 0xD5380300 then some .mvfr0El1
  else if base = 0xD5380320 then some .mvfr1El1
  else if base = 0xD5380340 then some .mvfr2El1
  else if base = 0xD53C2020 then some .ttbr1El2
  else if base = 0xD53FE220 then some .cntpsCtlEl1
  else if base = 0xD53FE240 then some .cntpsCvalEl1
  else if base = 0xD53FE200 then some .cntpsTvalEl1
  else if base = 0xD53C2600 then some .vsttbrEl2
  else if base = 0xD53C2640 then some .vstcrEl2
  else if base = 0xD538A4A0 then some .mpambwIdrEl1
  else if base = 0xD53CA5C0 then some .mpambwCapEl2
  else if base = 0xD538A5E0 then some .mpambwSmEl1
  else if base = 0xD538A5A0 then some .mpambw0El1
  else if base = 0xD538A580 then some .mpambw1El1
  else if base = 0xD53CA580 then some .mpambw2El2
  else if base = 0xD53EA580 then some .mpambw3El3
  else if base = 0xD5339C80 then some .spmzrEl0
  else if base >= 0xD533E000 && base <= 0xD533E1E0 then
    some (.spmSpec .evcntr (((base - 0xD533E000) >>> 5)))
  else if base >= 0xD533E200 && base <= 0xD533E3E0 then
    some (.spmSpec .evtyper (((base - 0xD533E200) >>> 5)))
  else if base >= 0xD533E400 && base <= 0xD533E5E0 then
    some (.spmSpec .evfiltr (((base - 0xD533E400) >>> 5)))
  else if base >= 0xD533E600 && base <= 0xD533E7E0 then
    some (.spmSpec .evfilt2r (((base - 0xD533E600) >>> 5)))
  else if base = 0xD5309D00 then some (.spmSpec .cgcr 0)
  else if base = 0xD5309D20 then some (.spmSpec .cgcr 1)
  else if base = 0xD5301080 then some .oslarEl1
  else if base = 0xD5301180 then some .oslsrEl1
  else if base = 0xD5301380 then some .osdlrEl1
  else if base = 0xD5301480 then some .dbgprcrEl1
  else if base = 0xD53860A0 then some .pfarEl1
  else if base = 0xD5385340 then some .erxgsrEl1
  else if base = 0xD538D060 then some .rcwSmaskEl1
  else if base = 0xD538D0C0 then some .rcwMaskEl1
  else if base = 0xD538C040 then some .rmrEl1
  else if base = 0xD53CC040 then some .rmrEl2
  else if base = 0xD53EC040 then some .rmrEl3
  else if base = 0xD538C020 then some .rvbarEl1
  else if base = 0xD53CC020 then some .rvbarEl2
  else if base = 0xD53EC020 then some .rvbarEl3
  else if base = 0xD5381440 then some .cpacrmaskEl1
  else if base = 0xD5381400 then some .sctlrMaskEl1
  else if base = 0xD5381460 then some .sctlr2MaskEl1
  else if base = 0xD5382740 then some .tcrMaskEl1
  else if base = 0xD5382760 then some .tcr2MaskEl1
  else if base = 0xD5381480 then some .cpacrAliasEl1
  else if base = 0xD53814C0 then some .sctlrAliasEl1
  else if base = 0xD53814E0 then some .sctlr2AliasEl1
  else if base = 0xD53827C0 then some .tcrAliasEl1
  else if base = 0xD53827E0 then some .tcr2AliasEl1
  else if base = 0xD5381420 then some .actlrMaskEl1
  else if base = 0xD53814A0 then some .actlrAliasEl1
  else if base = 0xD5389EA0 then some .pmecrEl1
  else if base = 0xD5389EE0 then some .pmiarEl1
  else if base = 0xD53B9400 then some .pmicntrEl0
  else if base = 0xD53B9600 then some .pmicfiltrEl0
  else if base = 0xD5389E80 then some .pmuacrEl1
  else if base = 0xD538A480 then some .mpamidrEl1
  else if base = 0xD538A520 then some .mpam0El1
  else if base = 0xD538A500 then some .mpam1El1
  else if base = 0xD538A560 then some .mpamSmEl1
  else if base = 0xD53CA500 then some .mpam2El2
  else if base = 0xD53EA500 then some .mpam3El3
  else if base = 0xD53CA400 then some .mpamHcrEl2
  else if base >= 0xD53CA600 && base <= 0xD53CA6E0 then
    some (.mpamVpm ((base - 0xD53CA600) >>> 5))
  else if base = 0xD53CA420 then some .mpamVpmvEl2
  else if base = 0xD5319000 then some .brbcrEl1
  else if base = 0xD5349000 then some .brbcrEl2
  else if base = 0xD5319020 then some .brbfcrEl1
  else if base = 0xD5319200 then some .brbidr0El1
  else if base = 0xD5319040 then some .brbtsEl1
  else if base = 0xD5319100 then some (.brbInj .inf)
  else if base = 0xD5319120 then some (.brbInj .src)
  else if base = 0xD5319140 then some (.brbInj .tgt)
  else if (base &&& 0xFFFFF01F) == 0xD5318000 &&
      (((base >>> 5) &&& 3) <= 2) then
    let n : UInt32 := (((base >>> 7) &&& 1) <<< 4) ||| ((base >>> 8) &&& 0xF)
    match (base >>> 5) &&& 3 with
    | 0 => some (.brbRec .inf n)
    | 1 => some (.brbRec .src n)
    | _ => some (.brbRec .tgt n)
  else if base = 0xD5389900 then some .pmscrEl1
  else if base = 0xD53C9900 then some .pmscrEl2
  else if base = 0xD5389A00 then some .pmblimitrEl1
  else if base = 0xD5389A20 then some .pmbptrEl1
  else if base = 0xD5389A60 then some .pmbsrEl1
  else if base = 0xD5389AE0 then some .pmbidrEl1
  else if base = 0xD53899E0 then some .pmsidrEl1
  else if base = 0xD5389940 then some .pmsicrEl1
  else if base = 0xD5389960 then some .pmsirrEl1
  else if base = 0xD5389980 then some .pmsfcrEl1
  else if base = 0xD53899A0 then some .pmsevfrEl1
  else if base = 0xD53899C0 then some .pmslatfrEl1
  else if base = 0xD5389920 then some .pmsnevfrEl1
  else if base = 0xD53C9A60 then some .pmbsrEl2
  else if base = 0xD53E9A60 then some .pmbsrEl3
  else if base = 0xD5300440 then some .mdselrEl1
  else if base = 0xD5300540 then some .mdstepopEl1
  else if base = 0xD53C5600 then some .tfsrEl2
  else if base = 0xD538CC00 then some .iccIar1El1
  else if base = 0xD538CC20 then some .iccEoir1El1
  else if base = 0xD5384600 then some .iccPmrEl1
  else if base = 0xD538CCA0 then some .iccSreEl1
  else if base = 0xD538CCE0 then some .iccIgrpen1El1
  else if base = 0xD538CC60 then some .iccBpr1El1
  else if base = 0xD538CC80 then some .iccCtlrEl1
  else if base = 0xD538CB60 then some .iccRprEl1
  else if base = 0xD538CC40 then some .iccHppir1El1
  else if base = 0xD538CB20 then some .iccDirEl1
  else if base = 0xD538C9A0 then some .iccNmiar1El1
  else if base = 0xD538C100 then some .isrEl1
  else if base = 0xD538C800 then some .iccIar0El1
  else if base = 0xD538C820 then some .iccEoir0El1
  else if base = 0xD538C840 then some .iccHppir0El1
  else if base = 0xD538C860 then some .iccBpr0El1
  else if base = 0xD53CC9A0 then some .iccSreEl2
  else if base = 0xD53ECC80 then some .iccCtlrEl3
  else if base = 0xD53ECCA0 then some .iccSreEl3
  else if base = 0xD5310100 then some .trcPrgctlr
  else if base = 0xD5310300 then some .trcStatr
  else if base = 0xD5310400 then some .trcConfigr
  else if base = 0xD5310800 then some .trcEventctl0r
  else if base = 0xD5310900 then some .trcEventctl1r
  else if base = 0xD5310B00 then some .trcStallctlr
  else if base = 0xD5310C00 then some .trcTsctlr
  else if base = 0xD5310D00 then some .trcSyncpr
  else if base = 0xD5310E00 then some .trcCcctlr
  else if base = 0xD5310F00 then some .trcBbctlr
  else if base = 0xD5310020 then some .trcTraceidr
  else if base = 0xD5310040 then some .trcVictlr
  else if base = 0xD53108E0 then some .trcIdr0
  else if base = 0xD53109E0 then some .trcIdr1
  else if base = 0xD5310AE0 then some .trcIdr2
  else if base = 0xD5310BE0 then some .trcIdr3
  else if base = 0xD5310CE0 then some .trcIdr4
  else if base = 0xD5310DE0 then some .trcIdr5
  else if base = 0xD5310EE0 then some .trcIdr6
  else if base = 0xD5310FE0 then some .trcIdr7
  else if base = 0xD53100C0 then some .trcIdr8
  else if base = 0xD53101C0 then some .trcIdr9
  else if base = 0xD53102C0 then some .trcIdr10
  else if base = 0xD53103C0 then some .trcIdr11
  else if base = 0xD53104C0 then some .trcIdr12
  else if base = 0xD53105C0 then some .trcIdr13
  else if base = 0xD5312000 then some (.mpamVpm (TrcRegKind.acvr.slot 0))
  else if base = 0xD5312200 then some (.mpamVpm (TrcRegKind.acvr.slot 1))
  else if base = 0xD5312400 then some (.mpamVpm (TrcRegKind.acvr.slot 2))
  else if base = 0xD5312600 then some (.mpamVpm (TrcRegKind.acvr.slot 3))
  else if base = 0xD5312800 then some (.mpamVpm (TrcRegKind.acvr.slot 4))
  else if base = 0xD5312A00 then some (.mpamVpm (TrcRegKind.acvr.slot 5))
  else if base = 0xD5312C00 then some (.mpamVpm (TrcRegKind.acvr.slot 6))
  else if base = 0xD5312E00 then some (.mpamVpm (TrcRegKind.acvr.slot 7))
  else if base = 0xD5312020 then some (.mpamVpm (TrcRegKind.acvr.slot 8))
  else if base = 0xD5312220 then some (.mpamVpm (TrcRegKind.acvr.slot 9))
  else if base = 0xD5312420 then some (.mpamVpm (TrcRegKind.acvr.slot 10))
  else if base = 0xD5312620 then some (.mpamVpm (TrcRegKind.acvr.slot 11))
  else if base = 0xD5312820 then some (.mpamVpm (TrcRegKind.acvr.slot 12))
  else if base = 0xD5312A20 then some (.mpamVpm (TrcRegKind.acvr.slot 13))
  else if base = 0xD5312C20 then some (.mpamVpm (TrcRegKind.acvr.slot 14))
  else if base = 0xD5312E20 then some (.mpamVpm (TrcRegKind.acvr.slot 15))
  else if base = 0xD5312040 then some (.mpamVpm (TrcRegKind.acatr.slot 0))
  else if base = 0xD5312240 then some (.mpamVpm (TrcRegKind.acatr.slot 1))
  else if base = 0xD5312440 then some (.mpamVpm (TrcRegKind.acatr.slot 2))
  else if base = 0xD5312640 then some (.mpamVpm (TrcRegKind.acatr.slot 3))
  else if base = 0xD5312840 then some (.mpamVpm (TrcRegKind.acatr.slot 4))
  else if base = 0xD5312A40 then some (.mpamVpm (TrcRegKind.acatr.slot 5))
  else if base = 0xD5312C40 then some (.mpamVpm (TrcRegKind.acatr.slot 6))
  else if base = 0xD5312E40 then some (.mpamVpm (TrcRegKind.acatr.slot 7))
  else if base = 0xD5312060 then some (.mpamVpm (TrcRegKind.acatr.slot 8))
  else if base = 0xD5312260 then some (.mpamVpm (TrcRegKind.acatr.slot 9))
  else if base = 0xD5312460 then some (.mpamVpm (TrcRegKind.acatr.slot 10))
  else if base = 0xD5312660 then some (.mpamVpm (TrcRegKind.acatr.slot 11))
  else if base = 0xD5312860 then some (.mpamVpm (TrcRegKind.acatr.slot 12))
  else if base = 0xD5312A60 then some (.mpamVpm (TrcRegKind.acatr.slot 13))
  else if base = 0xD5312C60 then some (.mpamVpm (TrcRegKind.acatr.slot 14))
  else if base = 0xD5312E60 then some (.mpamVpm (TrcRegKind.acatr.slot 15))
  else if base = 0xD5312080 then some (.mpamVpm (TrcRegKind.dvcvr.slot 0))
  else if base = 0xD5312480 then some (.mpamVpm (TrcRegKind.dvcvr.slot 1))
  else if base = 0xD5312880 then some (.mpamVpm (TrcRegKind.dvcvr.slot 2))
  else if base = 0xD5312C80 then some (.mpamVpm (TrcRegKind.dvcvr.slot 3))
  else if base = 0xD53120A0 then some (.mpamVpm (TrcRegKind.dvcvr.slot 4))
  else if base = 0xD53124A0 then some (.mpamVpm (TrcRegKind.dvcvr.slot 5))
  else if base = 0xD53128A0 then some (.mpamVpm (TrcRegKind.dvcvr.slot 6))
  else if base = 0xD5312CA0 then some (.mpamVpm (TrcRegKind.dvcvr.slot 7))
  else if base = 0xD53120C0 then some (.mpamVpm (TrcRegKind.dvcmr.slot 0))
  else if base = 0xD53124C0 then some (.mpamVpm (TrcRegKind.dvcmr.slot 1))
  else if base = 0xD53128C0 then some (.mpamVpm (TrcRegKind.dvcmr.slot 2))
  else if base = 0xD5312CC0 then some (.mpamVpm (TrcRegKind.dvcmr.slot 3))
  else if base = 0xD53120E0 then some (.mpamVpm (TrcRegKind.dvcmr.slot 4))
  else if base = 0xD53124E0 then some (.mpamVpm (TrcRegKind.dvcmr.slot 5))
  else if base = 0xD53128E0 then some (.mpamVpm (TrcRegKind.dvcmr.slot 6))
  else if base = 0xD5312CE0 then some (.mpamVpm (TrcRegKind.dvcmr.slot 7))
  else if base = 0xD5313000 then some (.mpamVpm (TrcRegKind.cidcvr.slot 0))
  else if base = 0xD5313200 then some (.mpamVpm (TrcRegKind.cidcvr.slot 1))
  else if base = 0xD5313400 then some (.mpamVpm (TrcRegKind.cidcvr.slot 2))
  else if base = 0xD5313600 then some (.mpamVpm (TrcRegKind.cidcvr.slot 3))
  else if base = 0xD5313800 then some (.mpamVpm (TrcRegKind.cidcvr.slot 4))
  else if base = 0xD5313A00 then some (.mpamVpm (TrcRegKind.cidcvr.slot 5))
  else if base = 0xD5313C00 then some (.mpamVpm (TrcRegKind.cidcvr.slot 6))
  else if base = 0xD5313E00 then some (.mpamVpm (TrcRegKind.cidcvr.slot 7))
  else if base = 0xD5313020 then some (.mpamVpm (TrcRegKind.vmidcvr.slot 0))
  else if base = 0xD5313220 then some (.mpamVpm (TrcRegKind.vmidcvr.slot 1))
  else if base = 0xD5313420 then some (.mpamVpm (TrcRegKind.vmidcvr.slot 2))
  else if base = 0xD5313620 then some (.mpamVpm (TrcRegKind.vmidcvr.slot 3))
  else if base = 0xD5313820 then some (.mpamVpm (TrcRegKind.vmidcvr.slot 4))
  else if base = 0xD5313A20 then some (.mpamVpm (TrcRegKind.vmidcvr.slot 5))
  else if base = 0xD5313C20 then some (.mpamVpm (TrcRegKind.vmidcvr.slot 6))
  else if base = 0xD5313E20 then some (.mpamVpm (TrcRegKind.vmidcvr.slot 7))
  else if base = 0xD5313040 then some (.mpamVpm (TrcRegKind.cidcctlr.slot 0))
  else if base = 0xD5313140 then some (.mpamVpm (TrcRegKind.cidcctlr.slot 1))
  else if base = 0xD5313240 then some (.mpamVpm (TrcRegKind.vmidcctlr.slot 0))
  else if base = 0xD5313340 then some (.mpamVpm (TrcRegKind.vmidcctlr.slot 1))
  else if base = 0xD53172E0 then some (.mpamVpm (TrcRegKind.id.slot 0))
  else if base = 0xD53173E0 then some (.mpamVpm (TrcRegKind.id.slot 1))
  else if base = 0xD5317FC0 then some (.mpamVpm (TrcRegKind.id.slot 2))
  else if base = 0xD5317AC0 then some (.mpamVpm (TrcRegKind.id.slot 3))
  else if base = 0xD5317BC0 then some (.mpamVpm (TrcRegKind.id.slot 4))
  else if base = 0xD53178E0 then some (.mpamVpm (TrcRegKind.id.slot 5))
  else if base = 0xD53179E0 then some (.mpamVpm (TrcRegKind.id.slot 6))
  else if base = 0xD5317AE0 then some (.mpamVpm (TrcRegKind.id.slot 7))
  else if base = 0xD5317BE0 then some (.mpamVpm (TrcRegKind.id.slot 8))
  else if base = 0xD53174E0 then some (.mpamVpm (TrcRegKind.id.slot 9))
  else if base = 0xD53175E0 then some (.mpamVpm (TrcRegKind.id.slot 10))
  else if base = 0xD53176E0 then some (.mpamVpm (TrcRegKind.id.slot 11))
  else if base = 0xD53177E0 then some (.mpamVpm (TrcRegKind.id.slot 12))
  else if base = 0xD5317CE0 then some (.mpamVpm (TrcRegKind.id.slot 13))
  else if base = 0xD5317DE0 then some (.mpamVpm (TrcRegKind.id.slot 14))
  else if base = 0xD5317EE0 then some (.mpamVpm (TrcRegKind.id.slot 15))
  else if base = 0xD5317FE0 then some (.mpamVpm (TrcRegKind.id.slot 16))
  else if base = 0xD5317EC0 then some (.mpamVpm (TrcRegKind.id.slot 17))
  else if base = 0xD5317080 then some (.mpamVpm (TrcRegKind.ctl.slot 0))
  else if base = 0xD53178C0 then some (.mpamVpm (TrcRegKind.ctl.slot 1))
  else if base = 0xD53179C0 then some (.mpamVpm (TrcRegKind.ctl.slot 2))
  else if base = 0xD5317CC0 then some (.mpamVpm (TrcRegKind.ctl.slot 3))
  else if base = 0xD5317DC0 then some (.mpamVpm (TrcRegKind.ctl.slot 4))
  else if base = 0xD5311080 then some (.mpamVpm (TrcRegKind.ctl.slot 5))
  else if base = 0xD5311180 then some (.mpamVpm (TrcRegKind.ctl.slot 6))
  else if base = 0xD5311480 then some (.mpamVpm (TrcRegKind.ctl.slot 7))
  else if base = 0xD5311580 then some (.mpamVpm (TrcRegKind.ctl.slot 8))
  else if base = 0xD53CE080 then some .cntscaleEl2
  else if base = 0xD53CE0A0 then some .cntiscaleEl2
  else if base = 0xD53CE0E0 then some .cntvfrqEl2
  else if base = 0xD53ECCE0 then some .iccIgrpen1El3
  else if base = 0xD5310680 then some .trcSeqrstevr
  else if base = 0xD5310780 then some .trcSeqstr
  else if base = 0xD5311200 then some (.mpamVpm (TrcRegKind.rsel.slot 2))
  else if base = 0xD5311300 then some (.mpamVpm (TrcRegKind.rsel.slot 3))
  else if base = 0xD5311400 then some (.mpamVpm (TrcRegKind.rsel.slot 4))
  else if base = 0xD5311500 then some (.mpamVpm (TrcRegKind.rsel.slot 5))
  else if base = 0xD5311600 then some (.mpamVpm (TrcRegKind.rsel.slot 6))
  else if base = 0xD5311700 then some (.mpamVpm (TrcRegKind.rsel.slot 7))
  else if base = 0xD5311800 then some (.mpamVpm (TrcRegKind.rsel.slot 8))
  else if base = 0xD5311900 then some (.mpamVpm (TrcRegKind.rsel.slot 9))
  else if base = 0xD5311A00 then some (.mpamVpm (TrcRegKind.rsel.slot 10))
  else if base = 0xD5311B00 then some (.mpamVpm (TrcRegKind.rsel.slot 11))
  else if base = 0xD5311C00 then some (.mpamVpm (TrcRegKind.rsel.slot 12))
  else if base = 0xD5311D00 then some (.mpamVpm (TrcRegKind.rsel.slot 13))
  else if base = 0xD5311E00 then some (.mpamVpm (TrcRegKind.rsel.slot 14))
  else if base = 0xD5311F00 then some (.mpamVpm (TrcRegKind.rsel.slot 15))
  else if base = 0xD5311020 then some (.mpamVpm (TrcRegKind.rsel.slot 16))
  else if base = 0xD5311120 then some (.mpamVpm (TrcRegKind.rsel.slot 17))
  else if base = 0xD5311220 then some (.mpamVpm (TrcRegKind.rsel.slot 18))
  else if base = 0xD5311320 then some (.mpamVpm (TrcRegKind.rsel.slot 19))
  else if base = 0xD5311420 then some (.mpamVpm (TrcRegKind.rsel.slot 20))
  else if base = 0xD5311520 then some (.mpamVpm (TrcRegKind.rsel.slot 21))
  else if base = 0xD5311620 then some (.mpamVpm (TrcRegKind.rsel.slot 22))
  else if base = 0xD5311720 then some (.mpamVpm (TrcRegKind.rsel.slot 23))
  else if base = 0xD5311820 then some (.mpamVpm (TrcRegKind.rsel.slot 24))
  else if base = 0xD5311920 then some (.mpamVpm (TrcRegKind.rsel.slot 25))
  else if base = 0xD5311A20 then some (.mpamVpm (TrcRegKind.rsel.slot 26))
  else if base = 0xD5311B20 then some (.mpamVpm (TrcRegKind.rsel.slot 27))
  else if base = 0xD5311C20 then some (.mpamVpm (TrcRegKind.rsel.slot 28))
  else if base = 0xD5311D20 then some (.mpamVpm (TrcRegKind.rsel.slot 29))
  else if base = 0xD5311E20 then some (.mpamVpm (TrcRegKind.rsel.slot 30))
  else if base = 0xD5311F20 then some (.mpamVpm (TrcRegKind.rsel.slot 31))
  else if base = 0xD5311040 then some (.mpamVpm (TrcRegKind.ssccr.slot 0))
  else if base = 0xD5311140 then some (.mpamVpm (TrcRegKind.ssccr.slot 1))
  else if base = 0xD5311240 then some (.mpamVpm (TrcRegKind.ssccr.slot 2))
  else if base = 0xD5311340 then some (.mpamVpm (TrcRegKind.ssccr.slot 3))
  else if base = 0xD5311440 then some (.mpamVpm (TrcRegKind.ssccr.slot 4))
  else if base = 0xD5311540 then some (.mpamVpm (TrcRegKind.ssccr.slot 5))
  else if base = 0xD5311640 then some (.mpamVpm (TrcRegKind.ssccr.slot 6))
  else if base = 0xD5311740 then some (.mpamVpm (TrcRegKind.ssccr.slot 7))
  else if base = 0xD5311840 then some (.mpamVpm (TrcRegKind.sscsr.slot 0))
  else if base = 0xD5311940 then some (.mpamVpm (TrcRegKind.sscsr.slot 1))
  else if base = 0xD5311A40 then some (.mpamVpm (TrcRegKind.sscsr.slot 2))
  else if base = 0xD5311B40 then some (.mpamVpm (TrcRegKind.sscsr.slot 3))
  else if base = 0xD5311C40 then some (.mpamVpm (TrcRegKind.sscsr.slot 4))
  else if base = 0xD5311D40 then some (.mpamVpm (TrcRegKind.sscsr.slot 5))
  else if base = 0xD5311E40 then some (.mpamVpm (TrcRegKind.sscsr.slot 6))
  else if base = 0xD5311F40 then some (.mpamVpm (TrcRegKind.sscsr.slot 7))
  else if base = 0xD5311060 then some (.mpamVpm (TrcRegKind.sspcicr.slot 0))
  else if base = 0xD5311160 then some (.mpamVpm (TrcRegKind.sspcicr.slot 1))
  else if base = 0xD5311260 then some (.mpamVpm (TrcRegKind.sspcicr.slot 2))
  else if base = 0xD5311360 then some (.mpamVpm (TrcRegKind.sspcicr.slot 3))
  else if base = 0xD5311460 then some (.mpamVpm (TrcRegKind.sspcicr.slot 4))
  else if base = 0xD5311560 then some (.mpamVpm (TrcRegKind.sspcicr.slot 5))
  else if base = 0xD5311660 then some (.mpamVpm (TrcRegKind.sspcicr.slot 6))
  else if base = 0xD5311760 then some (.mpamVpm (TrcRegKind.sspcicr.slot 7))
  else if base = 0xD5310080 then some (.mpamVpm (TrcRegKind.seqevr.slot 0))
  else if base = 0xD5310180 then some (.mpamVpm (TrcRegKind.seqevr.slot 1))
  else if base = 0xD5310280 then some (.mpamVpm (TrcRegKind.seqevr.slot 2))
  else if base = 0xD53100E0 then some (.mpamVpm (TrcRegKind.imspec.slot 0))
  else if base = 0xD53101E0 then some (.mpamVpm (TrcRegKind.imspec.slot 1))
  else if base = 0xD53102E0 then some (.mpamVpm (TrcRegKind.imspec.slot 2))
  else if base = 0xD53103E0 then some (.mpamVpm (TrcRegKind.imspec.slot 3))
  else if base = 0xD53104E0 then some (.mpamVpm (TrcRegKind.imspec.slot 4))
  else if base = 0xD53105E0 then some (.mpamVpm (TrcRegKind.imspec.slot 5))
  else if base = 0xD53106E0 then some (.mpamVpm (TrcRegKind.imspec.slot 6))
  else if base = 0xD53107E0 then some (.mpamVpm (TrcRegKind.imspec.slot 7))
  else if base = 0xD53100A0 then some (.mpamVpm (TrcRegKind.cntrldvr.slot 0))
  else if base = 0xD53101A0 then some (.mpamVpm (TrcRegKind.cntrldvr.slot 1))
  else if base = 0xD53102A0 then some (.mpamVpm (TrcRegKind.cntrldvr.slot 2))
  else if base = 0xD53103A0 then some (.mpamVpm (TrcRegKind.cntrldvr.slot 3))
  else if base = 0xD53104A0 then some (.mpamVpm (TrcRegKind.cntctlr.slot 0))
  else if base = 0xD53105A0 then some (.mpamVpm (TrcRegKind.cntctlr.slot 1))
  else if base = 0xD53106A0 then some (.mpamVpm (TrcRegKind.cntctlr.slot 2))
  else if base = 0xD53107A0 then some (.mpamVpm (TrcRegKind.cntctlr.slot 3))
  else if base = 0xD53108A0 then some (.mpamVpm (TrcRegKind.cntvr.slot 0))
  else if base = 0xD53109A0 then some (.mpamVpm (TrcRegKind.cntvr.slot 1))
  else if base = 0xD5310AA0 then some (.mpamVpm (TrcRegKind.cntvr.slot 2))
  else if base = 0xD5310BA0 then some (.mpamVpm (TrcRegKind.cntvr.slot 3))
  else if base = 0xD5380080 then some .mpuirEl1
  else if base = 0xD53C0080 then some .mpuirEl2
  else if base = 0xD5386120 then some .prenrEl1
  else if base = 0xD53C6120 then some .prenrEl2
  else if base = 0xD5386220 then some .prselrEl1
  else if base = 0xD53C6220 then some .prselrEl2
  else if base = 0xD5386800 then some .prbarEl1
  else if base = 0xD53C6800 then some .prbarEl2
  else if base = 0xD5386820 then some .prlarEl1
  else if base = 0xD53C6820 then some .prlarEl2
  else if base = 0xD538CCC0 then some .iccIgrpen0El1
  else if base = 0xD538CBE0 then some .iccSgi0rEl1
  else if base = 0xD538CBA0 then some .iccSgi1rEl1
  else if base = 0xD538CBC0 then some .iccAsgi1rEl1
  else if base >= 0xD538C880 && base <= 0xD538C960 &&
      (base &&& (0x1F : UInt32)) == 0 then
    decodeIccAp? base
  else if base = 0xD53BD040 then some .tpidrEl0
  else if base = 0xD53BD0A0 then some .tpidr2El0
  else if base = 0xD53BD0E0 then some .scxtnumEl0
  else if base = 0xD538D080 then some .tpidrEl1
  else if base = 0xD538D0E0 then some .scxtnumEl1
  else if base = 0xD53BD060 then some .tpidrroEl0
  else if base = 0xD538E100 then some .cntkctlEl1
  else if base = 0xD5384100 then some .spEl0
  else if base = 0xD53C4100 then some .spEl1
  else if base = 0xD53B4200 then some .nzcv
  else if base = 0xD53B4240 then some .svcr
  else if base = 0xD53B4440 then some .fpmr
  else if base = 0xD53B4220 then some .daif
  else if base = 0xD53B42E0 then some .tco
  else if base = 0xD5384260 then some .pan
  else if base = 0xD5384280 then some .uao
  else if base = 0xD53B42A0 then some .dit
  else if base = 0xD53B42C0 then some .ssbs
  else if base = 0xD5384300 then some .allint
  else if base = 0xD5384240 then some .currentEl
  else if base = 0xD5384200 then some .spsel
  else if base = 0xD53B4400 then some .fpcr
  else if base = 0xD53B4420 then some .fpsr
  else if base = 0xD53CE060 then some .cntvoffEl2
  else if base = 0xD53CE100 then some .cnthctlEl2
  else if base = 0xD53CE220 then some .cnthpCtlEl2
  else if base = 0xD53CE200 then some .cnthpTvalEl2
  else if base = 0xD53CE240 then some .cnthpCvalEl2
  else if base = 0xD53CE320 then some .cnthvCtlEl2
  else if base = 0xD53CE300 then some .cnthvTvalEl2
  else if base = 0xD53CE340 then some .cnthvCvalEl2
  else if base = 0xD53CE520 then some .cnthpsCtlEl2
  else if base = 0xD53CE500 then some .cnthpsTvalEl2
  else if base = 0xD53CE540 then some .cnthpsCvalEl2
  else if base = 0xD53CE420 then some .cnthvsCtlEl2
  else if base = 0xD53CE400 then some .cnthvsTvalEl2
  else if base = 0xD53CE440 then some .cnthvsCvalEl2
  else if base = 0xD53C1000 then some .sctlrEl2
  else if base = 0xD53C1060 then some .sctlr2El2
  else if base = 0xD53C2000 then some .ttbr0El2
  else if base = 0xD53C2040 then some .tcrEl2
  else if base = 0xD53CA200 then some .mairEl2
  else if base = 0xD53C0000 then some .vpidrEl2
  else if base = 0xD53CCB00 then some .ichHcrEl2
  else if base = 0xD53CCB20 then some .ichVtrEl2
  else if base = 0xD53CCB40 then some .ichMisrEl2
  else if base = 0xD53CCB60 then some .ichEisrEl2
  else if base = 0xD53CCBA0 then some .ichElrsrEl2
  else if base >= 0xD53CC800 && base <= 0xD53CC960 && (base &&& (0x1F : UInt32)) == 0 then
    decodeIchAp? base
  else if base = 0xD53CCBE0 then some .ichVmcrEl2
  else if base >= 0xD53CCC00 && base <= 0xD53CCDE0 &&
      (base &&& (0x1F : UInt32)) == 0 then
    match (((base >>> 5) &&& (0xF : UInt32)).toNat) with
    | 0 => some .ichLr0El2
    | 1 => some .ichLr1El2
    | 2 => some .ichLr2El2
    | 3 => some .ichLr3El2
    | 4 => some .ichLr4El2
    | 5 => some .ichLr5El2
    | 6 => some .ichLr6El2
    | 7 => some .ichLr7El2
    | 8 => some .ichLr8El2
    | 9 => some .ichLr9El2
    | 10 => some .ichLr10El2
    | 11 => some .ichLr11El2
    | 12 => some .ichLr12El2
    | 13 => some .ichLr13El2
    | 14 => some .ichLr14El2
    | 15 => some .ichLr15El2
    | _ => none
  else if base = 0xD53E1100 then some .scrEl3
  else if base = 0xD53EC000 then some .vbarEl3
  else if base = 0xD53E4020 then some .elrEl3
  else if base = 0xD53E4000 then some .spsrEl3
  else if base = 0xD53E5200 then some .esrEl3
  else if base = 0xD53E6000 then some .farEl3
  else if base = 0xD53E1000 then some .sctlrEl3
  else if base = 0xD53E1060 then some .sctlr2El3
  else if base = 0xD53E1140 then some .cptrEl3
  else if base = 0xD53E12C0 then some .smcrEl3
  else if base = 0xD53E5600 then some .tfsrEl3
  else if base = 0xD53ED040 then some .tpidrEl3
  else if base = 0xD53ED0E0 then some .scxtnumEl3
  else if base = 0xD53E2000 then some .ttbr0El3
  else if base = 0xD53E2040 then some .tcrEl3
  else if base = 0xD53EA200 then some .mairEl3
  else none


private def vecSizeOf? (q size : UInt32) : Option VecSize :=
  match size &&& 3 with
  | 0 => if q != 0 then some .b16 else some .b8
  | 1 => if q != 0 then some .h8 else some .h4
  | 2 => if q != 0 then some .s4 else some .s2
  | _ => if q != 0 then some .d2 else none

private def decodeVecShift? (w : UInt32) : Option (VShiftKind × VecSize × UInt32) :=
  let q := field w 30 1
  let imm7 := field w 16 7
  let immh := field w 19 4
  let sizeAndEsize : Option (UInt32 × Nat) :=
    if (immh &&& 8) != 0 then some (3, 64)
    else if (immh &&& 4) != 0 then some (2, 32)
    else if (immh &&& 2) != 0 then some (1, 16)
    else if (immh &&& 1) != 0 then some (0, 8)
    else none
  match sizeAndEsize with
  | none => none
  | some (sc, esz) =>
      match vecSizeOf? q sc with
      | none => none
      | some vs =>
          if imm7.toNat >= esz && imm7.toNat < 2 * esz then
            let mask := w &&& 0x3F00FC00
            if mask = 0x0F005400 then
              some (.shl, vs, UInt32.ofNat (imm7.toNat - esz))
            else if mask = 0x0F000400 then
              some (.sshr, vs, UInt32.ofNat (2 * esz - imm7.toNat))
            else if mask = 0x2F000400 then
              some (.ushr, vs, UInt32.ofNat (2 * esz - imm7.toNat))
            else if mask = 0x0F001400 then
              some (.ssra, vs, UInt32.ofNat (2 * esz - imm7.toNat))
            else if mask = 0x2F001400 then
              some (.usra, vs, UInt32.ofNat (2 * esz - imm7.toNat))
            else if mask = 0x0F003400 then
              some (.srsra, vs, UInt32.ofNat (2 * esz - imm7.toNat))
            else if mask = 0x2F003400 then
              some (.ursra, vs, UInt32.ofNat (2 * esz - imm7.toNat))
            else if mask = 0x0F002400 then
              some (.srshr, vs, UInt32.ofNat (2 * esz - imm7.toNat))
            else if mask = 0x2F002400 then
              some (.urshr, vs, UInt32.ofNat (2 * esz - imm7.toNat))
            else if mask = 0x0F007400 then
              some (.sqshl, vs, UInt32.ofNat (imm7.toNat - esz))
            else if mask = 0x2F007400 then
              some (.uqshl, vs, UInt32.ofNat (imm7.toNat - esz))
            else if mask = 0x2F006400 then
              some (.sqshlu, vs, UInt32.ofNat (imm7.toNat - esz))
            else if mask = 0x2F004400 then
              some (.sri, vs, UInt32.ofNat (2 * esz - imm7.toNat))
            else if mask = 0x2F005400 then
              some (.sli, vs, UInt32.ofNat (imm7.toNat - esz))
            else none
          else none

private def isVecNarrowShiftKey (key : UInt32) : Bool :=
  key == 0x0F009400 || key == 0x2F009400
    || key == 0x0F009C00 || key == 0x2F009C00
    || key == 0x0F008400 || key == 0x0F008C00
    || key == 0x2F008400 || key == 0x2F008C00

private def decodeVecNarrowShift? (w : UInt32) : Option Instr :=
  let q := field w 30 1
  let imm7 := field w 16 7
  let immh := field w 19 4
  let sizeAndEsize : Option (UInt32 × Nat) :=
    if (immh &&& 8) != 0 then none
    else if (immh &&& 4) != 0 then some (2, 32)
    else if (immh &&& 2) != 0 then some (1, 16)
    else if (immh &&& 1) != 0 then some (0, 8)
    else none
  match sizeAndEsize with
  | none => none
  | some (sc, esz) =>
      match vecSizeOf? q sc with
      | none => none
      | some _ =>
          if imm7.toNat >= esz && imm7.toNat < 2 * esz then
            let key := w &&& 0x3F00FC00
            let kind : VNarrowShiftKind :=
              if key == 0x0F009400 then .sqshrn
              else if key == 0x2F009400 then .uqshrn
              else if key == 0x0F009C00 then .sqrshrn
              else if key == 0x2F009C00 then .uqrshrn
              else if key == 0x2F008400 then .sqshrun
              else if key == 0x2F008C00 then .sqrshrun
              else if key == 0x0F008400 then .shrn
              else .rshrn
            let destBits : UInt32 := if esz == 8 then 8 else if esz == 16 then 16 else 32
            let shift : UInt32 := UInt32.ofNat (2 * esz - imm7.toNat)
            some (.vFp (.misc (.smeZtOp (.vNarrowShift kind (q != 0)
              destBits shift (regField w 0) (regField w 5)))))
          else none

private def decodeModImm? (w : UInt32) : Option Instr :=
  let q := field w 30 1
  let op := field w 29 1
  let imm8 := (field w 16 3 <<< 5) ||| field w 5 5
  let cmode := field w 12 4
  let rd := regField w 0
  let s32 : VecSize := if q != 0 then .s4 else .s2
  let h16 : VecSize := if q != 0 then .h8 else .h4
  if cmode = 0 || cmode = 2 || cmode = 4 || cmode = 6 then
    let shift := cmode * 4
    if op == 0 then some (.vMovi s32 imm8 shift rd)
    else some (.vFp (.vModImm .mvni s32 imm8 shift rd))
  else if cmode = 8 || cmode = 10 then
    let shift := (cmode - 8) * 4
    if op == 0 then some (.vMovi h16 imm8 shift rd)
    else some (.vFp (.vModImm .mvni h16 imm8 shift rd))
  else if cmode = 14 then
    if op != 0 then
      if q != 0 then some (.vMovi .d2 imm8 0 rd) else none
    else
      some (.vMovi (if q != 0 then .b16 else .b8) imm8 0 rd)
  else if cmode = 1 || cmode = 3 || cmode = 5 || cmode = 7 then
    let shift := (cmode - 1) * 4
    let kind : VModImmKind := if op == 0 then .orr else .bic
    some (.vFp (.vModImm kind s32 imm8 shift rd))
  else if cmode = 9 || cmode = 11 then
    let shift := (cmode - 9) * 4
    let kind : VModImmKind := if op == 0 then .orr else .bic
    some (.vFp (.vModImm kind h16 imm8 shift rd))
  else if (cmode = 12 || cmode = 13) && op != 0 then
    let shift : UInt32 := if cmode = 12 then 8 else 16
    some (.vFp (.vModImm .mvniMsl s32 imm8 shift rd))
  else none


private def vecFpSizeOf? (q szBit : UInt32) : Option VecSize :=
  if szBit != 0 then
    if q != 0 then some .d2 else none
  else if q != 0 then some .s4 else some .s2

private def vecFpCmpDecode (w : UInt32) (kind : VecFpCmpKind) : Option Instr :=
  match vecFpSizeOf? (field w 30 1) (field w 22 1) with
  | some vs => some (.vFp (.cmp vs kind (regField w 0) (regField w 5) (regField w 16)))
  | none => none

private def vecFpBinDecode (w : UInt32) (kind : VecFpBinKind) : Option Instr :=
  match vecFpSizeOf? (field w 30 1) (field w 22 1) with
  | some vs => some (.vFp (.bin vs kind (regField w 0) (regField w 5) (regField w 16)))
  | none => none

private def vecFpUnaryDecode (w : UInt32) (mk : VecSize → Reg → Reg → VecFpOp) : Option Instr :=
  match vecFpSizeOf? (field w 30 1) (field w 22 1) with
  | some vs => some (.vFp (mk vs (regField w 0) (regField w 5)))
  | none => none


private def decodeDupLane? (w : UInt32) : Option Instr :=
  let imm5 := field w 16 5
  let q := field w 30 1
  let sizeAndIndex : Option (VecSize × UInt32) :=
    if (imm5 &&& 1) != 0 then
      let idx := imm5 >>> 1
      if idx < 16 then some ((if q != 0 then .b16 else .b8), idx) else none
    else if (imm5 &&& 2) != 0 then
      let idx := imm5 >>> 2
      if idx < 8 then some ((if q != 0 then .h8 else .h4), idx) else none
    else if (imm5 &&& 4) != 0 then
      let idx := imm5 >>> 3
      if idx < 4 then some ((if q != 0 then .s4 else .s2), idx) else none
    else if (imm5 &&& 8) != 0 then
      let idx := imm5 >>> 4
      if q != 0 && idx < 2 then some (.d2, idx) else none
    else none
  match sizeAndIndex with
  | some (vs, idx) => some (.vFp (.misc (.dupLane vs idx (regField w 0) (regField w 5))))
  | none => none

private def decodeFmovVecImm? (w : UInt32) : Option Instr :=
  let q := field w 30 1
  let sz := field w 29 1
  let imm8 := (field w 16 3 <<< 5) ||| field w 5 5
  if sz != 0 then
    if q != 0 then some (.vFp (.misc (.fmovVecImm .d2 imm8 (regField w 0)))) else none
  else
    some (.vFp (.misc (.fmovVecImm (if q != 0 then .s4 else .s2) imm8 (regField w 0))))

private def decodeScalarCvtW (w : UInt32) (mode : ScalarIntCvtKind) : Option Instr :=
  let srcDouble := (w &&& 0x00400000) != 0
  some (.vFp (.misc (.fcvtIntW mode srcDouble (regField w 0) (regField w 5))))


private def decodeReduce? (w : UInt32) : Option Instr :=
  let q := field w 30 1
  let u := field w 29 1
  let sizeCode := field w 22 2
  let opcode := field w 10 7
  let size? : Option VecSize :=
    match sizeCode.toNat, q != 0 with
    | 0, true => some .b16 | 0, false => some .b8
    | 1, true => some .h8 | 1, false => some .h4
    | 2, true => some .s4
    | _, _ => none
  match size?, opcode with
  | some vs, 0x0e => some (.vFp (.vAddLongReduce (u != 0) vs (regField w 0) (regField w 5)))
  | some vs, 0x6e => some (.vFp (.misc (.reduce .addv vs (regField w 0) (regField w 5))))
  | some vs, 0x2a => some (.vFp (.misc (.reduce (if u != 0 then .umaxv else .smaxv) vs (regField w 0) (regField w 5))))
  | some vs, 0x6a => some (.vFp (.misc (.reduce (if u != 0 then .uminv else .sminv) vs (regField w 0) (regField w 5))))
  | _, _ => none


private def isFpPairKey (key : UInt32) : Bool :=
  match key with
  | 0x2E401400 | 0x2E403400 | 0x2EC03400 | 0x2E400400 | 0x2EC00400
  | 0x2E20F400 | 0x2EA0F400 | 0x2E20C400 | 0x2EA0C400
  | 0x2E60F400 | 0x2EE0F400 | 0x2E60C400 | 0x2EE0C400
  | 0x2E20D400 | 0x2E60D400 => true
  | _ => false

private def decodeFpPair? (w : UInt32) : Option Instr :=
  let key := w &&& 0xBFE0FC00
  let q := ((w >>> 30) &&& 1) != 0
  let rd := regField w 0
  let rn := regField w 5
  let rm := regField w 16
  let mk (op : VecFpBinKind) (size : VecSize) : Option Instr :=
    some (.vFp (.misc (.smeZtOp (.vFpPair op size rd rn rm))))
  match key with
  | 0x2E401400 =>
      some (.vFp (.misc (.faddp (if q then .h8 else .h4) rd rn rm)))
  | 0x2E403400 => mk .fmax (if q then .h8 else .h4)
  | 0x2EC03400 => mk .fmin (if q then .h8 else .h4)
  | 0x2E400400 => mk .fmaxnm (if q then .h8 else .h4)
  | 0x2EC00400 => mk .fminnm (if q then .h8 else .h4)
  | 0x2E20F400 => mk .fmax (if q then .s4 else .s2)
  | 0x2EA0F400 => mk .fmin (if q then .s4 else .s2)
  | 0x2E20C400 => mk .fmaxnm (if q then .s4 else .s2)
  | 0x2EA0C400 => mk .fminnm (if q then .s4 else .s2)
  | 0x2E60F400 => if q then mk .fmax .d2 else none
  | 0x2EE0F400 => if q then mk .fmin .d2 else none
  | 0x2E60C400 => if q then mk .fmaxnm .d2 else none
  | 0x2EE0C400 => if q then mk .fminnm .d2 else none
  | 0x2E20D400 =>
      some (.vFp (.misc (.faddp (if q then .s4 else .s2) rd rn rm)))
  | 0x2E60D400 =>
      if q then some (.vFp (.misc (.faddp .d2 rd rn rm))) else none
  | _ => none

private def isVecFpHBinKey (key : UInt32) : Bool :=
  match key with
  | 0x0E401400 | 0x0EC01400 | 0x2E401C00 | 0x2E403C00
  | 0x0E403400 | 0x0EC03400 | 0x0E400400 | 0x0EC00400
  | 0x0EC01C00 | 0x2EC01C00 | 0x0E400C00 | 0x0EC00C00 => true
  | _ => false

private def decodeVecFpHBin? (w : UInt32) : Option Instr :=
  let key := w &&& 0xBFE0FC00
  let q := ((w >>> 30) &&& 1) != 0
  let size : VecSize := if q then .h8 else .h4
  let rd := regField w 0
  let rn := regField w 5
  let rm := regField w 16
  let mk (kind : VecFpBinKind) : Option Instr :=
    some (.vFp (.bin size kind rd rn rm))
  match key with
  | 0x0E401400 => mk .fadd
  | 0x0EC01400 => mk .fsub
  | 0x2E401C00 => mk .fmul
  | 0x2E403C00 => mk .fdiv
  | 0x0E403400 => mk .fmax
  | 0x0EC03400 => mk .fmin
  | 0x0E400400 => mk .fmaxnm
  | 0x0EC00400 => mk .fminnm
  | 0x0EC01C00 =>
      some (.vFp (.famaxMin true size rd rn rm))
  | 0x2EC01C00 =>
      some (.vFp (.famaxMin false size rd rn rm))
  | 0x0E400C00 => some (.vFp (.mla size false rd rn rm))
  | 0x0EC00C00 => some (.vFp (.mla size true rd rn rm))
  | _ => none

private def isVecFpHUnaryKey (key : UInt32) : Bool :=
  key == 0x0EF8F800 || key == 0x2EF8F800 || key == 0x2EF9F800

private def decodeVecFpHUnary? (w : UInt32) : Option Instr :=
  let key := w &&& 0xBFFFFC00
  let q := ((w >>> 30) &&& 1) != 0
  let size : VecSize := if q then .h8 else .h4
  let rd := regField w 0
  let rn := regField w 5
  let kind : VecFpUnaryKind :=
    if key == 0x0EF8F800 then .fabs
    else if key == 0x2EF8F800 then .fneg
    else .fsqrt
  some (.vFp (.unary size kind rd rn))

private def isVecFHCompareKey (key : UInt32) : Bool :=
  match key with
  | 0x0E402400 | 0x2EC02400 | 0x2E402400 | 0x2E402C00 | 0x2EC02C00 => true
  | _ => false

private def decodeVecFHCompare? (w : UInt32) : Option Instr :=
  let key := w &&& 0xBFE0FC00
  let q := ((w >>> 30) &&& 1) != 0
  let size : VecSize := if q then .h8 else .h4
  let rd := regField w 0
  let rn := regField w 5
  let rm := regField w 16
  let op : VecFpCmpKind :=
    if key == 0x0E402400 then .fcmeq
    else if key == 0x2EC02400 then .fcmgt
    else if key == 0x2E402400 then .fcmge
    else if key == 0x2E402C00 then .facge
    else .facgt
  some (.vFp (.cmp size op rd rn rm))

private def isVecFHUnaryCvtKey (key : UInt32) : Bool :=
  match key with
  | 0x0E79D800 | 0x2E79D800 | 0x0EF9B800 | 0x2EF9B800
  | 0x0E798800 | 0x0EF98800 | 0x0E799800 | 0x0EF99800
  | 0x2E798800 | 0x2E799800 | 0x2EF99800
  | 0x0E79A800 | 0x2E79A800 | 0x0EF9A800 | 0x2EF9A800
  | 0x0E79B800 | 0x2E79B800 | 0x0E79C800 | 0x2E79C800 => true
  | _ => false

private def decodeVecFHUnaryCvt? (w : UInt32) : Option Instr :=
  let key := w &&& 0xBFFFFC00
  let q := ((w >>> 30) &&& 1) != 0
  let size : VecSize := if q then .h8 else .h4
  let rd := regField w 0
  let rn := regField w 5
  match key with
  | 0x0E79D800 => some (.vFp (.cvt size .scvtf rd rn))
  | 0x2E79D800 => some (.vFp (.cvt size .ucvtf rd rn))
  | 0x0EF9B800 => some (.vFp (.cvt size .fcvtzs rd rn))
  | 0x2EF9B800 => some (.vFp (.cvt size .fcvtzu rd rn))
  | 0x0E798800 => some (.vFp (.rint size .n rd rn))
  | 0x0EF98800 => some (.vFp (.rint size .p rd rn))
  | 0x0E799800 => some (.vFp (.rint size .m rd rn))
  | 0x0EF99800 => some (.vFp (.rint size .z rd rn))
  | 0x2E798800 => some (.vFp (.rint size .a rd rn))
  | 0x2E799800 => some (.vFp (.rint size .x rd rn))
  | 0x2EF99800 => some (.vFp (.rint size .i rd rn))
  | 0x0E79A800 => some (.vFp (.cvtInt size .ns rd rn))
  | 0x2E79A800 => some (.vFp (.cvtInt size .nu rd rn))
  | 0x0EF9A800 => some (.vFp (.cvtInt size .ps rd rn))
  | 0x2EF9A800 => some (.vFp (.cvtInt size .pu rd rn))
  | 0x0E79B800 => some (.vFp (.cvtInt size .ms rd rn))
  | 0x2E79B800 => some (.vFp (.cvtInt size .mu rd rn))
  | 0x0E79C800 => some (.vFp (.cvtInt size .as rd rn))
  | 0x2E79C800 => some (.vFp (.cvtInt size .au rd rn))
  | _ => none

private def isVecFpCmpZeroKey (key : UInt32) : Bool :=
  match key with
  | 0x0EF8D800 | 0x0EF8C800 | 0x2EF8C800 | 0x2EF8D800 | 0x0EF8E800
  | 0x0EA0D800 | 0x0EA0C800 | 0x2EA0C800 | 0x2EA0D800 | 0x0EA0E800
  | 0x0EE0D800 | 0x0EE0C800 | 0x2EE0C800 | 0x2EE0D800 | 0x0EE0E800 => true
  | _ => false

private def decodeVecFpCmpZero? (w : UInt32) : Option Instr :=
  let key := w &&& 0xBFFFFC00
  let q := ((w >>> 30) &&& 1) != 0
  let rd := regField w 0
  let rn := regField w 5
  let opOf (eq gt ge le lt : UInt32) : VecFpCmpKind :=
    if key == eq then .fcmeq
    else if key == gt then .fcmgt
    else if key == ge then .fcmge
    else if key == le then .fcmle
    else if key == lt then .fcmlt
    else .fcmeq
  if key == 0x0EF8D800 || key == 0x0EF8C800 || key == 0x2EF8C800
      || key == 0x2EF8D800 || key == 0x0EF8E800 then
    let size : VecSize := if q then .h8 else .h4
    some (.vFp (.cmpZero size
      (opOf 0x0EF8D800 0x0EF8C800 0x2EF8C800 0x2EF8D800 0x0EF8E800)
      rd rn))
  else if key == 0x0EA0D800 || key == 0x0EA0C800 || key == 0x2EA0C800
      || key == 0x2EA0D800 || key == 0x0EA0E800 then
    let size : VecSize := if q then .s4 else .s2
    some (.vFp (.cmpZero size
      (opOf 0x0EA0D800 0x0EA0C800 0x2EA0C800 0x2EA0D800 0x0EA0E800)
      rd rn))
  else if q then
    some (.vFp (.cmpZero .d2
      (opOf 0x0EE0D800 0x0EE0C800 0x2EE0C800 0x2EE0D800 0x0EE0E800)
      rd rn))
  else none

private def isVecSatNarrowKey (key : UInt32) : Bool :=
  key == 0x0E214800 || key == 0x2E214800 || key == 0x2E212800

private def decodeVecSatNarrow? (w : UInt32) : Option Instr :=
  let key := w &&& 0xBF3FFC00
  let high := ((w >>> 30) &&& 1) != 0
  let sz := field w 22 2
  let bits? : Option UInt32 :=
    if sz == 0 then some 8
    else if sz == 1 then some 16
    else if sz == 2 then some 32
    else none
  let kind : VSqxtnKind :=
    if key == 0x0E214800 then .sqxtn
    else if key == 0x2E214800 then .uqxtn
    else .sqxtun
  match bits? with
  | some bits =>
      some (.vFp (.misc (.smeZtOp (.vSatNarrow kind high bits
        (regField w 0) (regField w 5)))))
  | none => none

private def isVecSatUnaryKey (key : UInt32) : Bool :=
  key == 0x0E207800 || key == 0x2E207800
    || key == 0x0E203800 || key == 0x2E203800
    || key == 0x0E204800 || key == 0x2E204800

private def decodeVecSatUnary? (w : UInt32) : Option Instr :=
  let key := w &&& 0xBF3FFC00
  match vecSizeOf? (field w 30 1) (field w 22 2) with
  | some vs =>
      let kind : VSatUnaryKind :=
        if key == 0x0E207800 then .sqabs
        else if key == 0x2E207800 then .sqneg
        else if key == 0x0E203800 then .suqadd
        else if key == 0x2E203800 then .usqadd
        else if key == 0x2E204800 then .clz
        else .cls
      if (kind == .clz || kind == .cls) && vs == .d2 then none
      else
        some (.vFp (.misc (.smeZtOp (.vSatUnary kind vs
          (regField w 0) (regField w 5)))))
  | none => none

private def isVecAddhnKey (key : UInt32) : Bool :=
  key == 0x0E204000 || key == 0x0E206000
    || key == 0x2E204000 || key == 0x2E206000

private def decodeVecAddhn? (w : UInt32) : Option Instr :=
  let key := w &&& 0xBF20FC00
  let high := ((w >>> 30) &&& 1) != 0
  let sz := field w 22 2
  let bits? : Option UInt32 :=
    if sz == 0 then some 8
    else if sz == 1 then some 16
    else if sz == 2 then some 32
    else none
  let subtract := key == 0x0E206000 || key == 0x2E206000
  let round := key == 0x2E204000 || key == 0x2E206000
  match bits? with
  | some bits =>
      some (.vFp (.misc (.smeZtOp (.vAddhn subtract round high bits
        (regField w 0) (regField w 5) (regField w 16)))))
  | none => none

private def decodeFpMem? (w : UInt32) : Option Instr :=
  let key := (w &&& 0xFFE00C00) &&& ~~~0x40000000
  let isDouble := (w &&& 0x40000000) != 0
  let imm9 := field w 12 9
  let rt := regField w 0
  let rn := regField w 5
  match key with
  | 0xBC400000 => some (.vFp (.misc (.fpLoad isDouble .unscaled rt rn imm9)))
  | 0xBC000000 => some (.vFp (.misc (.fpStore isDouble .unscaled rt rn imm9)))
  | 0xBC400400 => some (.vFp (.misc (.fpLoad isDouble .post rt rn imm9)))
  | 0xBC000400 => some (.vFp (.misc (.fpStore isDouble .post rt rn imm9)))
  | 0xBC400C00 => some (.vFp (.misc (.fpLoad isDouble .pre rt rn imm9)))
  | 0xBC000C00 => some (.vFp (.misc (.fpStore isDouble .pre rt rn imm9)))
  | _ => none


private def decodeLaneImm5? (imm5 : UInt32) : Option (VecSize × UInt32) :=
  if (imm5 &&& 1) != 0 then
    let idx := imm5 >>> 1
    if idx < 16 then some (.b16, idx) else none
  else if (imm5 &&& 2) != 0 then
    let idx := imm5 >>> 2
    if idx < 8 then some (.h8, idx) else none
  else if (imm5 &&& 4) != 0 then
    let idx := imm5 >>> 3
    if idx < 4 then some (.s4, idx) else none
  else if (imm5 &&& 8) != 0 then
    let idx := imm5 >>> 4
    if idx < 2 then some (.d2, idx) else none
  else none

private def decodeReadLane? (w : UInt32) (signed : Bool) : Option Instr :=
  let dest64 := (field w 30 1) != 0
  match decodeLaneImm5? (field w 16 5) with
  | some (vs, idx) =>
      some (.vFp (.misc (.readLane signed vs idx dest64 (regField w 0) (regField w 5))))
  | none => none

private def decodeInsGpr? (w : UInt32) : Option Instr :=
  match decodeLaneImm5? (field w 16 5) with
  | some (vs, idx) => some (.vFp (.misc (.insLaneGpr vs idx (regField w 0) (regField w 5))))
  | none => none

private def decodeInsVec? (w : UInt32) : Option Instr :=
  match decodeLaneImm5? (field w 16 5) with
  | some (vs, dstIdx) =>
      let srcByte := field w 11 4
      let bytesPer := vecSizeBits vs / 8
      if srcByte.toNat % bytesPer == 0 then
        let srcIdx := srcByte.toNat / bytesPer
        let maxLanes := 128 / vecSizeBits vs
        if srcIdx < maxLanes then
          some (.vFp (.misc (.insLaneVec vs dstIdx (UInt32.ofNat srcIdx) (regField w 0) (regField w 5))))
        else none
      else none
  | none => none


private def decodePerm? (w : UInt32) : Option Instr :=
  let key := w &&& 0x3F20FC00
  let kind? : Option VPermKind :=
    if key = 0x0E001800 then some .uzp1
    else if key = 0x0E005800 then some .uzp2
    else if key = 0x0E003800 then some .zip1
    else if key = 0x0E007800 then some .zip2
    else if key = 0x0E002800 then some .trn1
    else if key = 0x0E006800 then some .trn2
    else none
  match kind?, vecSizeOf? (field w 30 1) (field w 22 2) with
  | some k, some vs =>
      some (.vFp (.misc (.perm k vs (regField w 0) (regField w 5) (regField w 16))))
  | _, _ => none

private def decodeWidenShift? (w : UInt32) : Option Instr :=
  let q := field w 30 1
  let u := field w 29 1
  let imm7 := field w 16 7
  let srcBits? : Option Nat :=
    if (imm7 &&& 32) != 0 then some 32
    else if (imm7 &&& 16) != 0 then some 16
    else if (imm7 &&& 8) != 0 then some 8
    else none
  match srcBits? with
  | none => none
  | some srcBits =>
      if imm7.toNat >= srcBits && imm7.toNat < 2 * srcBits then
        some (.vFp (.misc (.widenShift (u != 0) (q != 0)
          srcBits.toUInt32 (UInt32.ofNat (imm7.toNat - srcBits))
          (regField w 0) (regField w 5))))
      else none

private def decodeSimdScalarCvt? (w : UInt32) : Option Instr :=
  let key := w &&& 0xFFFFFC00
  let matchOp? : Option (VecFpCvtKind × Bool) :=
    if key = 0x5E21D800 then some (.scvtf, false)
    else if key = 0x7E21D800 then some (.ucvtf, false)
    else if key = 0x5EA1B800 then some (.fcvtzs, false)
    else if key = 0x7EA1B800 then some (.fcvtzu, false)
    else if key = 0x5E61D800 then some (.scvtf, true)
    else if key = 0x7E61D800 then some (.ucvtf, true)
    else if key = 0x5EE1B800 then some (.fcvtzs, true)
    else if key = 0x7EE1B800 then some (.fcvtzu, true)
    else none
  match matchOp? with
  | some (op, isDouble) =>
      some (.vFp (.misc (.simdScalarCvt op isDouble (regField w 0) (regField w 5))))
  | none => none

private def sveElemBitsOf (sz : UInt32) : UInt32 :=
  if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64

private def decodeSveContig? (isStore : Bool) (bits : UInt32) (w : UInt32) : Option Instr :=
  let zt := regField w 0
  let rn := regField w 5
  let pg := field w 10 3
  let imm4 := field w 16 4
  if imm4 == 0 then
    some (.vFp (.misc (.sveContig isStore bits zt rn pg)))
  else
    some (.vFp (.misc (.sveContigOff isStore bits zt rn pg imm4)))

private def sveLoadExtendKind? : UInt32 → Option (Bool × UInt32 × UInt32)
  | 2 => some (false, 8, 32)
  | 3 => some (false, 8, 64)
  | 6 => some (false, 16, 32)
  | 7 => some (false, 16, 64)
  | 11 => some (false, 32, 64)
  | 13 => some (true, 8, 32)
  | 12 => some (true, 8, 64)
  | 9 => some (true, 16, 32)
  | 8 => some (true, 16, 64)
  | 4 => some (true, 32, 64)
  | _ => none

private def isSveLoadExtendOpcode (op : UInt32) : Bool :=
  match sveLoadExtendKind? op with
  | some _ => true
  | none => false

private def sveStoreExtendKind? : UInt32 → Option (UInt32 × UInt32)
  | 2 => some (8, 32)
  | 3 => some (8, 64)
  | 6 => some (16, 32)
  | 7 => some (16, 64)
  | 11 => some (32, 64)
  | _ => none

private def isSveStoreExtendOpcode (op : UInt32) : Bool :=
  match sveStoreExtendKind? op with
  | some _ => true
  | none => false

private def decodeSveStoreExtend? (w : UInt32) : Option Instr :=
  match sveStoreExtendKind? (field w 21 4) with
  | none => none
  | some (srcBits, bits) =>
      let mode := field w 13 3
      let zt := regField w 0
      let rn := regField w 5
      let pg := field w 10 3
      if mode == 7 then
        some (.vFp (.misc (.sveStoreExtend srcBits bits zt rn pg false
          (x 0) (field w 16 4))))
      else if mode == 2 then
        if field w 16 5 == 31 then none
        else
          some (.vFp (.misc (.sveStoreExtend srcBits bits zt rn pg true
            (regField w 16) 0)))
      else none

private def sveFaultLoadKind? : UInt32 → Option (Bool × UInt32 × UInt32)
  | 0 => some (false, 8, 8)
  | 5 => some (false, 16, 16)
  | 10 => some (false, 32, 32)
  | 15 => some (false, 64, 64)
  | op => sveLoadExtendKind? op

private def decodeSveLoadExtend? (w : UInt32) : Option Instr :=
  match sveLoadExtendKind? (field w 21 4) with
  | none => none
  | some (signed, srcBits, bits) =>
      let mode := field w 13 3
      let zt := regField w 0
      let rn := regField w 5
      let pg := field w 10 3
      if mode == 5 then
        some (.vFp (.misc (.sveLoadExtend signed srcBits bits zt rn pg false
          (x 0) (field w 16 4))))
      else if mode == 2 then
        if field w 16 5 == 31 then none
        else
          some (.vFp (.misc (.sveLoadExtend signed srcBits bits zt rn pg true
            (regField w 16) 0)))
      else none

private def decodeSveContigNt? (isStore : Bool) (bits : UInt32) (w : UInt32) : Option Instr :=
  let zt := regField w 0
  let rn := regField w 5
  let pg := field w 10 3
  let imm4 := field w 16 4
  if imm4 == 0 then
    some (.vFp (.misc (.sveContigNt isStore bits zt rn pg)))
  else
    some (.vFp (.misc (.sveContigNtOff isStore bits zt rn pg imm4)))

private def sveLoadReplicateDtype? (a b : UInt32) :
    Option (Bool × UInt32 × UInt32) :=
  let idx := a * 4 + b
  if idx == 0 then some (false, 8, 8)
  else if idx == 1 then some (false, 8, 16)
  else if idx == 2 then some (false, 8, 32)
  else if idx == 3 then some (false, 8, 64)
  else if idx == 4 then some (true, 32, 64)
  else if idx == 5 then some (false, 16, 16)
  else if idx == 6 then some (false, 16, 32)
  else if idx == 7 then some (false, 16, 64)
  else if idx == 8 then some (true, 16, 64)
  else if idx == 9 then some (true, 16, 32)
  else if idx == 10 then some (false, 32, 32)
  else if idx == 11 then some (false, 32, 64)
  else if idx == 12 then some (true, 8, 64)
  else if idx == 13 then some (true, 8, 32)
  else if idx == 14 then some (true, 8, 16)
  else if idx == 15 then some (false, 64, 64)
  else none

/-- Decode FEAT_MOPS CPYF*/CPY*/SET*/SETG* instructions. The operand
    fields are `rd` [4:0], `rs` [20:16], `rn` [9:5] and options [15:12]
    (CPY, 4 bits) or [13:12] (SET, 2 bits). -/
def decodeMops? (w : UInt32) : Option Instr :=
  if (w &&& 0xFB200C00) = 0x19000400 then
    let isCopyFamily := ((w >>> 22) &&& 3) != 3
    if isCopyFamily then
      let stageBits := (w >>> 22) &&& 3
      let stage : MopsStage :=
        if stageBits == 0 then .prologue
        else if stageBits == 1 then .main
        else .epilogue
      let kind : MopsKind :=
        if ((w >>> 26) &&& 1) != 0 then .cpy else .cpyf
      let options := (w >>> 12) &&& 0xF
      some (.vFp (.misc (.smeZtOp (.mops kind stage options
        (regField w 0) (regField w 16) (regField w 5)))))
    else
      let stageBits := (w >>> 14) &&& 3
      if stageBits == 3 then none
      else
        let stage : MopsStage :=
          if stageBits == 0 then .prologue
          else if stageBits == 1 then .main
          else .epilogue
        let kind : MopsKind :=
          if ((w >>> 26) &&& 1) != 0 then .setg else .set
        let options := (w >>> 12) &&& 0x3
        some (.vFp (.misc (.smeZtOp (.mops kind stage options
          (regField w 0) (regField w 16) (regField w 5)))))
  else none

/-- Decode scalar FP16 arithmetic, unary and fused-multiply-add ops. -/
def decodeScalarH? (w : UInt32) : Option Instr :=
  if (w &&& 0xFFE0FC00) = 0x1EE02800 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarH .fadd
      (regField w 0) (regField w 5) (regField w 16) (x 0)))))
  else if (w &&& 0xFFE0FC00) = 0x1EE03800 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarH .fsub
      (regField w 0) (regField w 5) (regField w 16) (x 0)))))
  else if (w &&& 0xFFE0FC00) = 0x1EE00800 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarH .fmul
      (regField w 0) (regField w 5) (regField w 16) (x 0)))))
  else if (w &&& 0xFFE0FC00) = 0x1EE08800 then
    some (.vFp (.misc (.smeZtOp (.fnmul 16
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0FC00) = 0x1EE01800 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarH .fdiv
      (regField w 0) (regField w 5) (regField w 16) (x 0)))))
  else if (w &&& 0xFFE0FC00) = 0x1EE04800 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarH .fmax
      (regField w 0) (regField w 5) (regField w 16) (x 0)))))
  else if (w &&& 0xFFE0FC00) = 0x1EE05800 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarH .fmin
      (regField w 0) (regField w 5) (regField w 16) (x 0)))))
  else if (w &&& 0xFFE0FC00) = 0x1EE06800 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarH .fmaxnm
      (regField w 0) (regField w 5) (regField w 16) (x 0)))))
  else if (w &&& 0xFFE0FC00) = 0x1EE07800 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarH .fminnm
      (regField w 0) (regField w 5) (regField w 16) (x 0)))))
  else if (w &&& 0xFFFFFC00) = 0x1EE0C000 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarH .fabs
      (regField w 0) (regField w 5) (x 0) (x 0)))))
  else if (w &&& 0xFFFFFC00) = 0x1EE14000 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarH .fneg
      (regField w 0) (regField w 5) (x 0) (x 0)))))
  else if (w &&& 0xFFFFFC00) = 0x1EE1C000 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarH .fsqrt
      (regField w 0) (regField w 5) (x 0) (x 0)))))
  else if (w &&& 0xFFE08000) = 0x1FC00000 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarH .fmadd
      (regField w 0) (regField w 5) (regField w 16) (regField w 10)))))
  else if (w &&& 0xFFE08000) = 0x1FC08000 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarH .fmsub
      (regField w 0) (regField w 5) (regField w 16) (regField w 10)))))
  else if (w &&& 0xFFE08000) = 0x1FE00000 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarH .fnmadd
      (regField w 0) (regField w 5) (regField w 16) (regField w 10)))))
  else if (w &&& 0xFFE08000) = 0x1FE08000 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarH .fnmsub
      (regField w 0) (regField w 5) (regField w 16) (regField w 10)))))
  else if (w &&& 0x7FFEFC00) = 0x1EE00000 ||
      (w &&& 0x7FFEFC00) = 0x1EE40000 ||
      (w &&& 0x7FFEFC00) = 0x1EE80000 ||
      (w &&& 0x7FFEFC00) = 0x1EF00000 then
    let core := w &&& 0x7FFEFC00
    let is64 : Bool := ((w >>> 31) &&& 1) != 0
    let isU : Bool := ((w >>> 16) &&& 1) != 0
    let mode : FCvtIntSKind :=
      if core == 0x1EE00000 then (if isU then .nu else .ns)
      else if core == 0x1EE40000 then (if isU then .au else .as)
      else if core == 0x1EE80000 then (if isU then .pu else .ps)
      else (if isU then .mu else .ms)
    some (.vFp (.misc (.smeZtOp (.vFpScalarHRoundCvt mode is64
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFFC1F) = 0x1EE02008 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarHCompare true false
      (regField w 5) (x 0)))))
  else if (w &&& 0xFFFFFC1F) = 0x1EE02018 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarHCompare true true
      (regField w 5) (x 0)))))
  else if (w &&& 0xFFE0FC1F) = 0x1EE02000 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarHCompare false false
      (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0FC1F) = 0x1EE02010 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarHCompare false true
      (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFFFFC00) = 0x1EE44000 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarHRint .n
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFFC00) = 0x1EE4C000 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarHRint .p
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFFC00) = 0x1EE54000 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarHRint .m
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFFC00) = 0x1EE5C000 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarHRint .z
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFFC00) = 0x1EE64000 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarHRint .a
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFFC00) = 0x1EE74000 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarHRint .x
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFFC00) = 0x1EE7C000 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarHRint .i
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFFC00) = 0x1EE04000 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarHMove
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFFC00) = 0x1EE24000 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarHCvt .sFromH
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFFC00) = 0x1EE2C000 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarHCvt .dFromH
      (regField w 0) (regField w 5)))))
  else none

/-- Decode AdvSIMD indexed-element MUL/MLA/MLS (integer 16/32-bit). -/
def decodeIntByElem? (w : UInt32) : Option Instr :=
  let key := w &&& 0xBF00F400
  let kind? : Option VIntByElemKind :=
    if key == 0x0F008000 then some .mul
    else if key == 0x2F000000 then some .mla
    else if key == 0x2F004000 then some .mls
    else none
  match kind? with
  | none => none
  | some kind =>
      let sz := (w >>> 22) &&& 3
      if sz != 1 && sz != 2 then none
      else
        let bits : UInt32 := if sz == 1 then 16 else 32
        let q : Bool := ((w >>> 30) &&& 1) != 0
        let b21 := (w >>> 21) &&& 1
        let b20 := (w >>> 20) &&& 1
        let b11 := (w >>> 11) &&& 1
        if bits == 16 then
          let vmN : Nat := ((w >>> 16) &&& 0xF).toNat
          let index : UInt32 := b20 ||| (b21 <<< 1) ||| (b11 <<< 2)
          some (.vFp (.misc (.smeZtOp (.vIntByElem kind bits q index
            (regField w 0) (regField w 5) (x vmN)))))
        else
          let index : UInt32 := b21 ||| (b11 <<< 1)
          some (.vFp (.misc (.smeZtOp (.vIntByElem kind bits q index
            (regField w 0) (regField w 5) (regField w 16)))))

/-- Decode AdvSIMD indexed-element SQDMULH/SQRDMULH/SQRDMLAH/SQRDMLSH. -/
def decodeSqdmulhIdx? (w : UInt32) : Option Instr :=
  let key := w &&& 0xBF00F400
  let kind? : Option VSqdmulhKind :=
    if key == 0x0F00C000 then some .sqdmulh
    else if key == 0x0F00D000 then some .sqrdmulh
    else if key == 0x2F00D000 then some .sqrdmlah
    else if key == 0x2F00F000 then some .sqrdmlsh
    else none
  match kind? with
  | none => none
  | some kind =>
      let sz := (w >>> 22) &&& 3
      if sz != 1 && sz != 2 then none
      else
        let bits : UInt32 := if sz == 1 then 16 else 32
        let q : Bool := ((w >>> 30) &&& 1) != 0
        let b21 := (w >>> 21) &&& 1
        let b20 := (w >>> 20) &&& 1
        let b11 := (w >>> 11) &&& 1
        if bits == 16 then
          let vmN : Nat := ((w >>> 16) &&& 0xF).toNat
          let index : UInt32 := b20 ||| (b21 <<< 1) ||| (b11 <<< 2)
          some (.vFp (.misc (.smeZtOp (.vSqdmulhIdx kind bits q index
            (regField w 0) (regField w 5) (x vmN)))))
        else
          let index : UInt32 := b21 ||| (b11 <<< 1)
          some (.vFp (.misc (.smeZtOp (.vSqdmulhIdx kind bits q index
            (regField w 0) (regField w 5) (regField w 16)))))

/-- Decode AdvSIMD vector by-element FMLA/FMLS/FMUL/FMULX. -/
def decodeFpByElem? (w : UInt32) (isFmulx : Bool) : Option Instr :=
  let sz := (w >>> 22) &&& 3
  if sz == 1 then none
  else
    let bits : UInt32 :=
      if sz == 0 then 16 else if sz == 2 then 32 else 64
    let q : Bool := ((w >>> 30) &&& 1) != 0
    let opBits := (w >>> 14) &&& 3
    let build (kind : VFpByElemKind) : Option Instr :=
      let b21 : UInt32 := (w >>> 21) &&& 1
      let b20 : UInt32 := (w >>> 20) &&& 1
      let b11 : UInt32 := (w >>> 11) &&& 1
      if bits == 16 then
        let vmN : Nat := ((w >>> 16) &&& 0xF).toNat
        let index : UInt32 := b20 ||| (b21 <<< 1) ||| (b11 <<< 2)
        some (.vFp (.misc (.smeZtOp (.vFpByElem kind bits q index
          (regField w 0) (regField w 5) (x vmN)))))
      else if bits == 32 then
        let index : UInt32 := b21 ||| (b11 <<< 1)
        some (.vFp (.misc (.smeZtOp (.vFpByElem kind bits q index
          (regField w 0) (regField w 5) (regField w 16)))))
      else if !q || b21 != 0 then none
      else
        let index : UInt32 := b11
        some (.vFp (.misc (.smeZtOp (.vFpByElem kind bits q index
          (regField w 0) (regField w 5) (regField w 16)))))
    if isFmulx then
      if opBits == 2 then build .fmulx else none
    else if opBits == 0 then build .fmla
    else if opBits == 1 then build .fmls
    else if opBits == 2 then build .fmul
    else none

/-- Decode scalar by-element FMLA/FMLS/FMUL/FMULX. -/
def decodeFpByElemScalar? (w : UInt32) (isFmulx : Bool) : Option Instr :=
  let sz := (w >>> 22) &&& 3
  if sz == 1 then none
  else
    let bits : UInt32 :=
      if sz == 0 then 16 else if sz == 2 then 32 else 64
    let opBits := (w >>> 14) &&& 3
    let build (kind : VFpByElemKind) : Option Instr :=
      let b21 : UInt32 := (w >>> 21) &&& 1
      let b20 : UInt32 := (w >>> 20) &&& 1
      let b11 : UInt32 := (w >>> 11) &&& 1
      if bits == 16 then
        let vmN : Nat := ((w >>> 16) &&& 0xF).toNat
        let index : UInt32 := b20 ||| (b21 <<< 1) ||| (b11 <<< 2)
        some (.vFp (.misc (.smeZtOp (.vFpByElemScalar kind bits index
          (regField w 0) (regField w 5) (x vmN)))))
      else if bits == 32 then
        let index : UInt32 := b21 ||| (b11 <<< 1)
        some (.vFp (.misc (.smeZtOp (.vFpByElemScalar kind bits index
          (regField w 0) (regField w 5) (regField w 16)))))
      else if b21 != 0 then none
      else
        let index : UInt32 := b11
        some (.vFp (.misc (.smeZtOp (.vFpByElemScalar kind bits index
          (regField w 0) (regField w 5) (regField w 16)))))
    if isFmulx then
      if opBits == 2 then build .fmulx else none
    else if opBits == 0 then build .fmla
    else if opBits == 1 then build .fmls
    else if opBits == 2 then build .fmul
    else none

private def atOpOfWord? (w : UInt32) : Option AtOp :=
  let base := w &&& 0xFFFFFFE0
  if base = 0xD5087800 then some .s1e1r
  else if base = 0xD5087820 then some .s1e1w
  else if base = 0xD5087840 then some .s1e0r
  else if base = 0xD5087860 then some .s1e0w
  else if base = 0xD5087900 then some .s1e1rp
  else if base = 0xD5087920 then some .s1e1wp
  else if base = 0xD50C7800 then some .s1e2r
  else if base = 0xD50C7820 then some .s1e2w
  else if base = 0xD50E7800 then some .s1e3r
  else if base = 0xD50E7820 then some .s1e3w
  else if base = 0xD50C7880 then some .s12e1r
  else if base = 0xD50C78A0 then some .s12e1w
  else if base = 0xD50C78C0 then some .s12e0r
  else if base = 0xD50C78E0 then some .s12e0w
  else none

/-- Decode one A64 instruction word in little-endian encoding order. -/

private def decodeTlbiRange? (w : UInt32) : Option Instr :=
  let base := w &&& 0xFFFFF000
  if base != 0xD5088000 && base != 0xD50C8000 then none
  else
    let crm := field w 8 4
    let op2 := field w 5 3
    let mk (code : UInt32) (isInner : Bool) : Option Instr :=
      some (.vFp (.misc (.tlbiOp code isInner (regField w 0))))
    if base == 0xD5088000 then
      if crm == 1 && (op2 == 0 || op2 == 1 || op2 == 2 || op2 == 3 ||
          op2 == 5 || op2 == 7) then
        mk ((0x400 : UInt32) + op2) false
      else
        let isCrm := crm == 2 || crm == 5 || crm == 6
        let isOp := op2 == 1 || op2 == 3 || op2 == 5 || op2 == 7
        if isCrm && isOp then
          let share : UInt32 := if crm == 2 then 0 else if crm == 5 then 1 else 2
          mk ((0x100 : UInt32) + share * 16 + op2) (share == 0)
        else none
    else
      if (crm == 6 || crm == 2 || crm == 5) && op2 == 2 then
        if (field w 0 5) != 31 then none
        else
          let share : UInt32 := if crm == 6 then 0 else if crm == 2 then 1 else 2
          mk ((0x500 : UInt32) + share) (share == 1)
      else if (crm == 2 || crm == 5 || crm == 6) && (op2 == 1 || op2 == 5) then
        let share : UInt32 := if crm == 2 then 0 else if crm == 5 then 1 else 2
        mk ((0x200 : UInt32) + share * 16 + op2) (share == 0)
      else if (crm == 0 || crm == 4) &&
          (op2 == 2 || op2 == 3 || op2 == 6 || op2 == 7) then
        mk ((0x300 : UInt32) + crm * 16 + op2) (crm == 0)
      else none

/-- Decode the classic and range TLBI SYS instruction encodings. -/
private def decodeTlbi? (w : UInt32) : Option Instr :=
  if (w &&& 0xFFFFF000) = 0xD5088000 &&
      (let crm := field w 8 4; crm == 1 || crm == 2 || crm == 5 || crm == 6) then
    decodeTlbiRange? w
  else if (w &&& 0xFFFFF000) = 0xD50C8000 &&
      (let crm := field w 8 4; crm == 0 || crm == 2 || crm == 4 || crm == 5 || crm == 6) then
    decodeTlbiRange? w
  else if (w &&& 0xFFFFFB00) = 0xD5088300 &&
      (field w 5 3 == 0 || field w 5 3 == 1) then
    let op2 := field w 5 3
    let isVa := op2 == 1
    if !isVa && field w 0 5 != 31 then none
    else
      let isInner := ((w >>> 10) &&& (1 : UInt32)) == 0
      some (.vFp (.misc (.tlbi isVa isInner (regField w 0))))
  else if (w &&& 0xFFFFFB00) = 0xD5088300 &&
      (field w 5 3 == 2 || field w 5 3 == 3 || field w 5 3 == 5 || field w 5 3 == 7) then
    let op2 := field w 5 3
    let isInner := ((w >>> 10) &&& (1 : UInt32)) == 0
    some (.vFp (.misc (.tlbiOp op2 isInner (regField w 0))))
  else none

/-- Decode FEAT_SYSINSTR128 TLBIP aliases of SYSP. The Rt field encodes an
    even/odd register pair (or both XZR), and the remaining opcode bits match
    the corresponding TLBI encoding with the SYSP bit (bit 22) set. -/
private def decodeTlbip? (w : UInt32) : Option Instr :=
  let rt := regField w 0
  if (rt.val % 2) != 0 && rt.val != 31 then none
  else
    let rt2 : Reg := if rt.val == 31 then x 31 else x (rt.val + 1)
    let classWord := (w &&& 0xFFBFFFE0) ||| 31
    match decodeTlbi? classWord with
    | some (.vFp (.misc (.tlbi isVa isInner _))) =>
        some (.vFp (.misc (.smeZtOp (.tlbip isVa isInner rt rt2))))
    | some (.vFp (.misc (.tlbiOp op2 isInner _))) =>
        some (.vFp (.misc (.smeZtOp (.tlbipOp op2 isInner rt rt2))))
    | _ => none

def decode? (w : UInt32) : Option Instr :=
  let revWithinOpc := field w 16 3
  if (w &&& 0xFFFF0000) = 0 then
    some (.vFp (.misc (.smeZtOp (.smeExt (.udf (w &&& 0xFFFF))))))
  else if w = 0xD6BF03E0 then
    some (.vFp (.misc (.smeZtOp (.smeExt .drps))))
  else if (w &&& 0xFFE0001C) = 0xD4A00000 && (w &&& 3) != 0 then
    some (.vFp (.misc (.smeZtOp (.smeExt (.dcps (w &&& 3)
      (field w 5 16))))))
  else if (w &&& 0xFFFFFFE0) = 0xD50E7000 then
    some (.vFp (.misc (.smeZtOp (.smeExt (.apas (regField w 0))))))
  else if (w &&& 0xFF38C000) = 0x05208000 &&
      (revWithinOpc == 4 || revWithinOpc == 5 || revWithinOpc == 6) then
    let sz := field w 22 2
    let opc := revWithinOpc
    let sizeValid := sz >= 1 && (opc != 5 || sz >= 2) &&
      (opc != 6 || sz >= 3)
    if !sizeValid then none
    else
      let bits : UInt32 :=
        if sz == 1 then 16 else if sz == 2 then 32 else 64
      let swBits : UInt32 := if opc == 4 then 8 else if opc == 5 then 16 else 32
      let zeroing := ((w >>> 13) &&& (1 : UInt32)) != 0
      some (.vFp (.misc (.smeZtOp (.sveRevWithin swBits zeroing bits
        (field w 10 3) (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFA0F000) = 0x4500A000 then
    let tszHi := (w >>> 22) &&& (1 : UInt32)
    let tszLo := field w 19 2
    let tsize := (tszHi <<< 2) ||| tszLo
    if tsize == 0 then none
    else
      let esize : UInt32 :=
        if (tsize &&& 4) != 0 then 32
        else if tsize >= 2 then 16 else 8
      let combined := (tsize <<< 3) ||| (field w 16 3)
      let shift := combined - esize
      let unsigned := ((w >>> 11) &&& (1 : UInt32)) != 0
      let top := ((w >>> 10) &&& (1 : UInt32)) != 0
      some (.vFp (.misc (.smeZtOp (.sveShiftLong unsigned top esize
        (regField w 0) (regField w 5) shift))))
  else if (w &&& 0xFFF7E000) = 0x6402A000 then
    let zeroing := ((w >>> 19) &&& (1 : UInt32)) == 0
    some (.vFp (.misc (.smeZtOp (.sveFpCvtXnt zeroing (field w 10 3)
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFF20F800) = 0x44000800 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let bits : UInt32 := if sz == 1 then 16 else if sz == 2 then 32 else 64
      let subtract := ((w >>> 10) &&& (1 : UInt32)) != 0
      some (.vFp (.misc (.smeZtOp (.sveSqdmLongBT subtract bits
        (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFF20F000) = 0x0420F000 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    let sf64 := ((w >>> 20) &&& (1 : UInt32)) != 0
    let unsigned := ((w >>> 10) &&& (1 : UInt32)) != 0
    let isDec := ((w >>> 11) &&& (1 : UInt32)) != 0
    some (.vFp (.misc (.smeZtOp (.sveSatIncDecScalar unsigned isDec bits
      sf64 (regField w 0) (field w 16 4) (field w 5 5)))))
  else if (w &&& 0xFF30F000) = 0x0420C000 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let bits : UInt32 := if sz == 1 then 16 else if sz == 2 then 32 else 64
      let unsigned := ((w >>> 10) &&& (1 : UInt32)) != 0
      let isDec := ((w >>> 11) &&& (1 : UInt32)) != 0
      some (.vFp (.misc (.smeZtOp (.sveSatIncDecVec unsigned isDec bits
        (regField w 0) (field w 16 4) (field w 5 5)))))
  else if (w &&& 0xFF3FC000) = 0x2523C000 then
    let sz := field w 22 2
    let shift8 := ((w >>> 13) &&& (1 : UInt32)) != 0
    if sz == 0 && shift8 then none
    else
      let bits : UInt32 :=
        if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
      some (.vFp (.misc (.smeZtOp (.sveImmSubr shift8 bits
        (regField w 0) (field w 5 8)))))
  else if (w &&& 0xFF3EE000) = 0x441E8000 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    let unsigned := ((w >>> 16) &&& (1 : UInt32)) != 0
    some (.vFp (.misc (.smeZtOp (.sveSatSubr unsigned bits
      (field w 10 3) (regField w 0) (regField w 5)))))
  else if (w &&& 0xFF3FC200) = 0x25218000 then
    let bits := sveElemBitsOf (field w 22 2)
    some (.vFp (.misc (.smeZtOp (.sveFirstp bits (regField w 0)
      (field w 10 4) (field w 5 4)))))
  else if (w &&& 0xFFE0C000) = 0x44A08000 then
    let index := (field w 19 2) <<< 1 ||| ((w >>> 11) &&& 1)
    let zm : Reg := x (field w 16 3).toNat
    let subtract := ((w >>> 13) &&& 1) != 0
    let unsigned := ((w >>> 12) &&& 1) != 0
    let top := ((w >>> 10) &&& 1) != 0
    some (.vFp (.misc (.smeZtOp (.smeExt (.mlalIdx unsigned subtract top 32
      (regField w 0) (regField w 5) zm index)))))
  else if (w &&& 0xFFE0C000) = 0x44E08000 then
    let index := (((w >>> 20) &&& 1) <<< 1) ||| ((w >>> 11) &&& 1)
    let zm : Reg := x (field w 16 4).toNat
    let subtract := ((w >>> 13) &&& 1) != 0
    let unsigned := ((w >>> 12) &&& 1) != 0
    let top := ((w >>> 10) &&& 1) != 0
    some (.vFp (.misc (.smeZtOp (.smeExt (.mlalIdx unsigned subtract top 64
      (regField w 0) (regField w 5) zm index)))))
  else if (w &&& 0xFFE0E000) = 0x44A02000 then
    let index := (field w 19 2) <<< 1 ||| ((w >>> 11) &&& 1)
    let zm : Reg := x (field w 16 3).toNat
    let subtract := ((w >>> 12) &&& 1) != 0
    let top := ((w >>> 10) &&& 1) != 0
    some (.vFp (.misc (.smeZtOp (.smeExt (.sqdmlalIdx subtract top 32
      (regField w 0) (regField w 5) zm index)))))
  else if (w &&& 0xFFE0E000) = 0x44E02000 then
    let index := (((w >>> 20) &&& 1) <<< 1) ||| ((w >>> 11) &&& 1)
    let zm : Reg := x (field w 16 4).toNat
    let subtract := ((w >>> 12) &&& 1) != 0
    let top := ((w >>> 10) &&& 1) != 0
    some (.vFp (.misc (.smeZtOp (.smeExt (.sqdmlalIdx subtract top 64
      (regField w 0) (regField w 5) zm index)))))
  else if (w &&& 0xFFA0F800) = 0x44201000 then
    let index := (((w >>> 22) &&& 1) <<< 2) ||| (field w 19 2)
    let zm : Reg := x (field w 16 3).toNat
    let subtract := ((w >>> 10) &&& 1) != 0
    some (.vFp (.misc (.smeZtOp (.smeExt (.sqrdmlIdx subtract 16
      (regField w 0) (regField w 5) zm index)))))
  else if (w &&& 0xFFE0F800) = 0x44A01000 then
    let index := field w 19 2
    let zm : Reg := x (field w 16 3).toNat
    let subtract := ((w >>> 10) &&& 1) != 0
    some (.vFp (.misc (.smeZtOp (.smeExt (.sqrdmlIdx subtract 32
      (regField w 0) (regField w 5) zm index)))))
  else if (w &&& 0xFFE0F800) = 0x44E01000 then
    let index := (w >>> 20) &&& 1
    let zm : Reg := x (field w 16 4).toNat
    let subtract := ((w >>> 10) &&& 1) != 0
    some (.vFp (.misc (.smeZtOp (.smeExt (.sqrdmlIdx subtract 64
      (regField w 0) (regField w 5) zm index)))))
  else if (w &&& 0xFFE0FC01) = 0x4520FC00 then
    let zda : Reg := x ((w &&& 0x1E).toNat)
    some (.vFp (.misc (.smeZtOp (.smeExt (.pmlal zda
      (regField w 5) (regField w 16))))))
  else if (w &&& 0xBF3FFC00) = 0x0E209800 ||
      (w &&& 0xBF3FFC00) = 0x2E208800 ||
      (w &&& 0xBF3FFC00) = 0x0E208800 ||
      (w &&& 0xBF3FFC00) = 0x2E209800 ||
      (w &&& 0xBF3FFC00) = 0x0E20A800 then
    let key := w &&& 0xBF3FFC00
    let kind : VCmpZeroKind :=
      if key == 0x0E209800 then .cmeq
      else if key == 0x2E208800 then .cmge
      else if key == 0x0E208800 then .cmgt
      else if key == 0x2E209800 then .cmle
      else .cmlt
    match vecSizeOf? (field w 30 1) (field w 22 2) with
    | some vs =>
        some (.vFp (.misc (.smeZtOp (.smeExt (.vCmpZero kind vs
          (regField w 0) (regField w 5))))))
    | none => none
  else if (w &&& 0xBFFFFC00) = 0x0D418400 then
    let index := ((w >>> 30) &&& (1 : UInt32)) != 0
    some (.vFp (.misc (.smeZtOp (.smeExt (.vLdapStl1 true index
      (regField w 0) (regField w 5))))))
  else if (w &&& 0xBFFFFC00) = 0x0D018400 then
    let index := ((w >>> 30) &&& (1 : UInt32)) != 0
    some (.vFp (.misc (.smeZtOp (.smeExt (.vLdapStl1 false index
      (regField w 0) (regField w 5))))))
  else if (w &&& 0xFF20F000) = 0x44001000 then
    let size := field w 22 2
    if size < 2 then none
    else
      let bits : UInt32 := if size == 2 then 32 else 64
      some (.vFp (.misc (.smeZtOp (.sveCdot bits (field w 10 2)
        (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0F000) = 0x44A06000 then
    let index := field w 19 2
    let zm : Reg := x (field w 16 3).toNat
    some (.vFp (.misc (.smeZtOp (.sveCmlaIdx 16 index (field w 10 2)
      (regField w 0) (regField w 5) zm))))
  else if (w &&& 0xFFE0F000) = 0x44E06000 then
    let index := field w 20 1
    let zm : Reg := x (field w 16 4).toNat
    some (.vFp (.misc (.smeZtOp (.sveCmlaIdx 32 index (field w 10 2)
      (regField w 0) (regField w 5) zm))))
  else if (w &&& 0xFFE0F000) = 0x44A07000 then
    let index := field w 19 2
    let zm : Reg := x (field w 16 3).toNat
    some (.vFp (.misc (.smeZtOp (.sveSqrdcmlaIdx 16 index (field w 10 2)
      (regField w 0) (regField w 5) zm))))
  else if (w &&& 0xFFE0F000) = 0x44E07000 then
    let index := field w 20 1
    let zm : Reg := x (field w 16 4).toNat
    some (.vFp (.misc (.smeZtOp (.sveSqrdcmlaIdx 32 index (field w 10 2)
      (regField w 0) (regField w 5) zm))))
  else if (w &&& 0xFFE0F000) = 0x44A04000 then
    let index := field w 19 2
    let zm : Reg := x (field w 16 3).toNat
    some (.vFp (.misc (.smeZtOp (.sveCdotIdx 32 index (field w 10 2)
      (regField w 0) (regField w 5) zm))))
  else if (w &&& 0xFFE0F000) = 0x44E04000 then
    let index := field w 20 1
    let zm : Reg := x (field w 16 4).toNat
    some (.vFp (.misc (.smeZtOp (.sveCdotIdx 64 index (field w 10 2)
      (regField w 0) (regField w 5) zm))))
  else if (w &&& 0xFF38E3C0) = 0x65188000 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let size : VecSize :=
        if sz == 1 then .h8 else if sz == 3 then .d2 else .s4
      let opBits := field w 16 3
      let op : SveFpImmOp :=
        if opBits == 0 then .fadd
        else if opBits == 1 then .fsub
        else if opBits == 2 then .fmul
        else if opBits == 3 then .fsubr
        else if opBits == 4 then .fmaxnm
        else if opBits == 5 then .fminnm
        else if opBits == 6 then .fmax
        else .fmin
      let immOne := ((w >>> 5) &&& (1 : UInt32)) != 0
      some (.vFp (.misc (.smeZtOp (.sveFpPredImm op size immOne
        (field w 10 3) (regField w 0)))))
  else if (w &&& 0xFF3FE000) = 0x04048000 then
    let tszh := field w 22 2
    let combined := (tszh <<< 5) ||| (field w 5 5)
    let bits? : Option UInt32 :=
      if (combined < 16) then some 8
      else if combined < 32 then some 16
      else if combined < 64 then some 32
      else if combined < 128 then some 64
      else none
    match bits? with
    | none => none
    | some bits =>
        let shift := (bits <<< 1) - combined
        if shift == 0 then none
        else
          some (.vFp (.misc (.smeZtOp (.sveAsrd bits (field w 10 3)
            (regField w 0) shift))))
  else if (w &&& 0xFF3FE000) = 0x65038000 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let size : VecSize :=
        if sz == 1 then .h8 else if sz == 3 then .d2 else .s4
      some (.vFp (.misc (.smeZtOp (.sveFpSubr size (field w 10 3)
        (regField w 0) (regField w 5)))))
  else if (w &&& 0xFF3FC200) = 0x25228000 then
    let bits := sveElemBitsOf (field w 22 2)
    some (.vFp (.misc (.smeZtOp (.sveLastp bits (regField w 0)
      (field w 10 4) (field w 5 4)))))
  else if (w &&& 0xFF2FE000) = 0x040BA000 then
    let merging := ((w >>> 20) &&& (1 : UInt32)) != 0
    let bits := sveElemBitsOf (field w 22 2)
    some (.vFp (.misc (.smeZtOp (.sveCnot merging bits
      (field w 10 3) (regField w 0) (regField w 5)))))
  else if (w &&& 0xBFA0FC00) = 0x0E00C400 then
    let sel : UInt32 :=
      (((w >>> 30) &&& (1 : UInt32)) <<< 1) |||
        ((w >>> 22) &&& (1 : UInt32))
    some (.vFp (.misc (.smeZtOp (.vFp8Fmlall false sel 0
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xBF80F400) = 0x2F008000 then
    let sel : UInt32 :=
      (((w >>> 30) &&& (1 : UInt32)) <<< 1) |||
        ((w >>> 22) &&& (1 : UInt32))
    let index : UInt32 :=
      ((w >>> 19) &&& (1 : UInt32)) |||
      (((w >>> 20) &&& (1 : UInt32)) <<< 1) |||
      (((w >>> 21) &&& (1 : UInt32)) <<< 2) |||
      (((w >>> 11) &&& (1 : UInt32)) <<< 3)
    some (.vFp (.misc (.smeZtOp (.vFp8Fmlall true sel index
      (regField w 0) (regField w 5) (x (field w 16 3).toNat)))))
  else if (w &&& 0x9FFFFC00) = 0x0EA1C800 then
    let isSqrt := ((w >>> 29) &&& (1 : UInt32)) != 0
    let q := ((w >>> 30) &&& (1 : UInt32)) != 0
    some (.vFp (.misc (.smeZtOp (.vUnsignedEstimate isSqrt q
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFB200C00) = 0x19000400 then decodeMops? w
  else if (w &&& 0x8FFFFC00) = 0x0EF9D800 then
    let isSqrt := ((w >>> 29) &&& 1) != 0
    let q := ((w >>> 30) &&& 1) != 0
    let scalar := ((w >>> 28) &&& 1) != 0
    if scalar && !q then none
    else
      some (.vFp (.misc (.smeZtOp (.vFpRecpH isSqrt q scalar
        (regField w 0) (regField w 5)))))
  else if (w &&& 0x8FFFFC00) = 0x0EA1D800 then
    let isSqrt := ((w >>> 29) &&& 1) != 0
    let q := ((w >>> 30) &&& 1) != 0
    let scalar := ((w >>> 28) &&& 1) != 0
    if scalar && !q then none
    else
      some (.vFp (.misc (.smeZtOp (.vFpRecpSD isSqrt false q scalar
        (regField w 0) (regField w 5)))))
  else if (w &&& 0x8FFFFC00) = 0x0EE1D800 then
    let isSqrt := ((w >>> 29) &&& 1) != 0
    let q := ((w >>> 30) &&& 1) != 0
    let scalar := ((w >>> 28) &&& 1) != 0
    if !q then none
    else
      some (.vFp (.misc (.smeZtOp (.vFpRecpSD isSqrt true q scalar
        (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFFC00) = 0x5E79D800
      || (w &&& 0xFFFFFC00) = 0x7E79D800
      || (w &&& 0xFFFFFC00) = 0x5EF9B800
      || (w &&& 0xFFFFFC00) = 0x7EF9B800 then
    let key := w &&& 0xFFFFFC00
    let isU := key == 0x7E79D800 || key == 0x7EF9B800
    let toFloat := key == 0x5E79D800 || key == 0x7E79D800
    some (.vFp (.misc (.smeZtOp (.vFpScalarHIntLane isU toFloat
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFFC00) = 0x5EF9F800 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarHRecpx
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xDFE0FC00) = 0x5E60B400
      || (w &&& 0xDFE0FC00) = 0x5EA0B400 then
    let key := w &&& 0xDFE0FC00
    let bits : UInt32 := if key == 0x5E60B400 then 16 else 32
    let rounding := ((w >>> 29) &&& 1) != 0
    some (.vFp (.misc (.smeZtOp (.vScalarSqdmulh rounding bits
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xDF7F8C00) = 0x5E798800 then
    let isU := ((w >>> 29) &&& 1) != 0
    let isCeil := ((w >>> 23) &&& 1) != 0
    let sel := (w >>> 12) &&& 7
    let mode? : Option FCvtIntSKind :=
      if isCeil then
        if sel == 2 then some (if isU then .pu else .ps) else none
      else if sel == 2 then some (if isU then .nu else .ns)
      else if sel == 3 then some (if isU then .mu else .ms)
      else if sel == 4 then some (if isU then .au else .as)
      else none
    match mode? with
    | none => none
    | some mode =>
        some (.vFp (.misc (.smeZtOp (.vFpScalarHIntRound mode
          (regField w 0) (regField w 5)))))
  else if (w &&& 0xBFC0F400) = 0x0F40F000 then
    let q : Bool := ((w >>> 30) &&& 1) != 0
    let index : UInt32 := ((w >>> 21) &&& (1 : UInt32)) |||
      (((w >>> 11) &&& (1 : UInt32)) <<< 1)
    some (.vFp (.misc (.smeZtOp (.vBfDot true q index
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xBFE0FC00) = 0x2E40FC00 then
    let q : Bool := ((w >>> 30) &&& 1) != 0
    some (.vFp (.misc (.smeZtOp (.vBfDot false q 0
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0FC00) = 0x6E40EC00 then
    some (.vFp (.misc (.smeZtOp (.vBfMmla
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFFFFC00) = 0x1E634000 then
    some (.vFp (.misc (.smeZtOp (.vBfCvtScalar
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xBFFFFC00) = 0x0EA16800 then
    let isN2 : Bool := ((w >>> 30) &&& 1) != 0
    some (.vFp (.misc (.smeZtOp (.vBfCvtN isN2
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFE0FC00) = 0x7EC01400 then
    some (.vFp (.misc (.smeZtOp (.vFabdScalar 16
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0FC00) = 0x7EA0D400 then
    some (.vFp (.misc (.smeZtOp (.vFabdScalar 32
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0FC00) = 0x7EE0D400 then
    some (.vFp (.misc (.smeZtOp (.vFabdScalar 64
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xBFE0FC00) = 0x2EC01400 then
    let q : Bool := ((w >>> 30) &&& 1) != 0
    some (.vFp (.misc (.smeZtOp (.vFabd 16 q
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xBFE0FC00) = 0x2EA0D400 then
    let q : Bool := ((w >>> 30) &&& 1) != 0
    some (.vFp (.misc (.smeZtOp (.vFabd 32 q
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xBFE0FC00) = 0x2EE0D400 then
    let q : Bool := ((w >>> 30) &&& 1) != 0
    if !q then none
    else some (.vFp (.misc (.smeZtOp (.vFabd 64 q
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0FC00) = 0x5E401C00 then
    some (.vFp (.misc (.smeZtOp (.vFpRecpScalar .fmulx 16
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0FC00) = 0x5E403C00 then
    some (.vFp (.misc (.smeZtOp (.vFpRecpScalar .frecps 16
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0FC00) = 0x5EC03C00 then
    some (.vFp (.misc (.smeZtOp (.vFpRecpScalar .frsqrts 16
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0FC00) = 0x5E20DC00 then
    some (.vFp (.misc (.smeZtOp (.vFpRecpScalar .fmulx 32
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0FC00) = 0x5E20FC00 then
    some (.vFp (.misc (.smeZtOp (.vFpRecpScalar .frecps 32
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0FC00) = 0x5EA0FC00 then
    some (.vFp (.misc (.smeZtOp (.vFpRecpScalar .frsqrts 32
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0FC00) = 0x5E60DC00 then
    some (.vFp (.misc (.smeZtOp (.vFpRecpScalar .fmulx 64
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0FC00) = 0x5E60FC00 then
    some (.vFp (.misc (.smeZtOp (.vFpRecpScalar .frecps 64
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0FC00) = 0x5EE0FC00 then
    some (.vFp (.misc (.smeZtOp (.vFpRecpScalar .frsqrts 64
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xBFE0FC00) = 0x0E401C00 then
    let q : Bool := ((w >>> 30) &&& 1) != 0
    some (.vFp (.misc (.smeZtOp (.vFpRecpStep .fmulx 16 q
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xBFE0FC00) = 0x0E403C00 then
    let q : Bool := ((w >>> 30) &&& 1) != 0
    some (.vFp (.misc (.smeZtOp (.vFpRecpStep .frecps 16 q
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xBFE0FC00) = 0x0EC03C00 then
    let q : Bool := ((w >>> 30) &&& 1) != 0
    some (.vFp (.misc (.smeZtOp (.vFpRecpStep .frsqrts 16 q
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xBFE0FC00) = 0x0E20DC00 then
    let q : Bool := ((w >>> 30) &&& 1) != 0
    some (.vFp (.misc (.smeZtOp (.vFpRecpStep .fmulx 32 q
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xBFE0FC00) = 0x0E20FC00 then
    let q : Bool := ((w >>> 30) &&& 1) != 0
    some (.vFp (.misc (.smeZtOp (.vFpRecpStep .frecps 32 q
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xBFE0FC00) = 0x0EA0FC00 then
    let q : Bool := ((w >>> 30) &&& 1) != 0
    some (.vFp (.misc (.smeZtOp (.vFpRecpStep .frsqrts 32 q
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xBFE0FC00) = 0x0E60DC00 then
    let q : Bool := ((w >>> 30) &&& 1) != 0
    if !q then none
    else some (.vFp (.misc (.smeZtOp (.vFpRecpStep .fmulx 64 q
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xBFE0FC00) = 0x0E60FC00 then
    let q : Bool := ((w >>> 30) &&& 1) != 0
    if !q then none
    else some (.vFp (.misc (.smeZtOp (.vFpRecpStep .frecps 64 q
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xBFE0FC00) = 0x0EE0FC00 then
    let q : Bool := ((w >>> 30) &&& 1) != 0
    if !q then none
    else some (.vFp (.misc (.smeZtOp (.vFpRecpStep .frsqrts 64 q
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xBF00F400) = 0x0F008000
      || (w &&& 0xBF00F400) = 0x2F000000
      || (w &&& 0xBF00F400) = 0x2F004000 then
    decodeIntByElem? w
  else if (w &&& 0xBF00F400) = 0x0F00C000
      || (w &&& 0xBF00F400) = 0x0F00D000
      || (w &&& 0xBF00F400) = 0x2F00D000
      || (w &&& 0xBF00F400) = 0x2F00F000 then
    decodeSqdmulhIdx? w
  else if (w &&& 0xFF003400) = 0x5F001000 then
    decodeFpByElemScalar? w false
  else if (w &&& 0xFF003400) = 0x7F001000 then
    decodeFpByElemScalar? w true
  else if (w &&& 0xBF003400) = 0x0F001000 then
    decodeFpByElem? w false
  else if (w &&& 0xBF003400) = 0x2F001000 && (w &&& 0xC000) = 0x8000 then
    decodeFpByElem? w true
  else if (w &&& 0xBF009400) = 0x2F001000 then
    let sz := (w >>> 22) &&& 3
    if sz != 1 && sz != 2 then none
    else
      let q : Bool := ((w >>> 30) &&& 1) != 0
      let rawL : UInt32 := (w >>> 21) &&& 1
      let rawH : UInt32 := (w >>> 11) &&& 1
      let bits : UInt32 := if sz == 1 then 16 else 32
      let index? : Option UInt32 :=
        if sz == 2 then
          if q && rawL == 0 then some rawH else none
        else
          if rawH == 1 && !q then none
          else some (rawL ||| (rawH <<< 1))
      match index? with
      | none => none
      | some index =>
          let rot : UInt32 := (w >>> 13) &&& 3
          some (.vFp (.misc (.smeZtOp (.vFcmlaIdx bits q index rot
            (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xBF20EC00) = 0x2E00E400 then
    let sz := (w >>> 22) &&& 3
    let q : Bool := ((w >>> 30) &&& 1) != 0
    if sz == 0 || (sz == 3 && !q) then none
    else
      let bits : UInt32 := if sz == 1 then 16 else if sz == 2 then 32 else 64
      let rot270 := ((w >>> 12) &&& 1) != 0
      some (.vFp (.misc (.smeZtOp (.vFcadd rot270 bits q
        (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xBF20E400) = 0x2E00C400 then
    let sz := (w >>> 22) &&& 3
    if sz != 1 && sz != 2 then none
    else
      let bits : UInt32 := if sz == 1 then 16 else 32
      let q : Bool := ((w >>> 30) &&& 1) != 0
      let rot : UInt32 := ((((w >>> 12) &&& 1) : UInt32) <<< 1) |||
        (((w >>> 11) &&& 1) : UInt32)
      some (.vFp (.misc (.smeZtOp (.vFcmla bits q rot
        (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xDFE0F400) = 0x4E80A400 then
    let u := ((w >>> 29) &&& 1) != 0
    let us := ((w >>> 11) &&& 1) != 0
    if u && us then none
    else
      let kind : SveMmlaKind :=
        if u then .ummla else if us then .usmmla else .smmla
      some (.vFp (.misc (.smeZtOp (.vMmla kind
        (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xBFE0FC00) = 0x0E20EC00 then
    let q : Bool := ((w >>> 30) &&& 1) != 0
    some (.vFp (.misc (.smeZtOp (.vFmlal false false q
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xBFE0FC00) = 0x2E20CC00 then
    let q : Bool := ((w >>> 30) &&& 1) != 0
    some (.vFp (.misc (.smeZtOp (.vFmlal false true q
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xBFE0FC00) = 0x0EA0EC00 then
    let q : Bool := ((w >>> 30) &&& 1) != 0
    some (.vFp (.misc (.smeZtOp (.vFmlal true false q
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xBFE0FC00) = 0x2EA0CC00 then
    let q : Bool := ((w >>> 30) &&& 1) != 0
    some (.vFp (.misc (.smeZtOp (.vFmlal true true q
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xBF20FC00) = 0x0E201000
      || (w &&& 0xBF20FC00) = 0x2E201000
      || (w &&& 0xBF20FC00) = 0x0E203000
      || (w &&& 0xBF20FC00) = 0x2E203000 then
    let key := w &&& 0xBF20FC00
    let sz := (w >>> 22) &&& 3
    let srcBits? : Option UInt32 :=
      if sz == 0 then some 8
      else if sz == 1 then some 16
      else if sz == 2 then some 32
      else none
    let isUnsigned := key == 0x2E201000 || key == 0x2E203000
    let subtract := key == 0x0E203000 || key == 0x2E203000
    let isHigh := ((w >>> 30) &&& 1) != 0
    match srcBits? with
    | some srcBits =>
        some (.vFp (.misc (.smeZtOp (.vAddWide isUnsigned subtract isHigh
          srcBits (regField w 0) (regField w 5) (regField w 16)))))
    | none => none
  else if (w &&& 0xBF20FC00) = 0x0E208000
      || (w &&& 0xBF20FC00) = 0x2E208000
      || (w &&& 0xBF20FC00) = 0x0E20A000
      || (w &&& 0xBF20FC00) = 0x2E20A000 then
    let key := w &&& 0xBF20FC00
    let sz := (w >>> 22) &&& 3
    let srcBits? : Option UInt32 :=
      if sz == 0 then some 8
      else if sz == 1 then some 16
      else if sz == 2 then some 32
      else none
    let isUnsigned := key == 0x2E208000 || key == 0x2E20A000
    let isSub := key == 0x0E20A000 || key == 0x2E20A000
    let isHigh := ((w >>> 30) &&& 1) != 0
    match srcBits? with
    | some srcBits =>
        some (.vFp (.misc (.smeZtOp (.vMulLong isUnsigned isSub isHigh
          srcBits (regField w 0) (regField w 5) (regField w 16)))))
    | none => none
  else if (w &&& 0xBF20FC00) = 0x0E200000
      || (w &&& 0xBF20FC00) = 0x2E200000
      || (w &&& 0xBF20FC00) = 0x0E202000
      || (w &&& 0xBF20FC00) = 0x2E202000 then
    let key := w &&& 0xBF20FC00
    let sz := (w >>> 22) &&& 3
    let srcBits? : Option UInt32 :=
      if sz == 0 then some 8
      else if sz == 1 then some 16
      else if sz == 2 then some 32
      else none
    let isUnsigned := key == 0x2E200000 || key == 0x2E202000
    let subtract := key == 0x0E202000 || key == 0x2E202000
    let isHigh := ((w >>> 30) &&& 1) != 0
    match srcBits? with
    | some srcBits =>
        some (.vFp (.misc (.smeZtOp (.vAddLong isUnsigned subtract isHigh
          srcBits (regField w 0) (regField w 5) (regField w 16)))))
    | none => none
  else if (w &&& 0xBF20FC00) = 0x0E207000
      || (w &&& 0xBF20FC00) = 0x2E207000
      || (w &&& 0xBF20FC00) = 0x0E205000
      || (w &&& 0xBF20FC00) = 0x2E205000 then
    let key := w &&& 0xBF20FC00
    let sz := (w >>> 22) &&& 3
    let srcBits? : Option UInt32 :=
      if sz == 0 then some 8
      else if sz == 1 then some 16
      else if sz == 2 then some 32
      else none
    let isUnsigned := key == 0x2E207000 || key == 0x2E205000
    let accumulate := key == 0x0E205000 || key == 0x2E205000
    let isHigh := ((w >>> 30) &&& 1) != 0
    match srcBits? with
    | some srcBits =>
        some (.vFp (.misc (.smeZtOp (.vAbsDiffLong isUnsigned accumulate isHigh
          srcBits (regField w 0) (regField w 5) (regField w 16)))))
    | none => none
  else if (w &&& 0xBF20FC00) = 0x0E20D000 then
    let sz := (w >>> 22) &&& 3
    if sz != 1 && sz != 2 then none
    else
      let srcBits : UInt32 := if sz == 1 then 16 else 32
      let isHigh : Bool := ((w >>> 30) &&& 1) != 0
      some (.vFp (.misc (.smeZtOp (.vSqdmull .sqdmull isHigh srcBits
        (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xBF20FC00) = 0x0E209000 then
    let sz := (w >>> 22) &&& 3
    if sz != 1 && sz != 2 then none
    else
      let srcBits : UInt32 := if sz == 1 then 16 else 32
      let isHigh : Bool := ((w >>> 30) &&& 1) != 0
      some (.vFp (.misc (.smeZtOp (.vSqdmull .sqdmlal isHigh srcBits
        (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xBF20FC00) = 0x0E20B000 then
    let sz := (w >>> 22) &&& 3
    if sz != 1 && sz != 2 then none
    else
      let srcBits : UInt32 := if sz == 1 then 16 else 32
      let isHigh : Bool := ((w >>> 30) &&& 1) != 0
      some (.vFp (.misc (.smeZtOp (.vSqdmull .sqdmlsl isHigh srcBits
        (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0x9F20FC00) = 0x0E20B400 then
    let sz := (w >>> 22) &&& 3
    if sz != 1 && sz != 2 then none
    else
      let bits : UInt32 := if sz == 1 then 16 else 32
      let q : Bool := ((w >>> 30) &&& 1) != 0
      let kind : VSqdmulhKind :=
        if ((w >>> 29) &&& 1) != 0 then .sqrdmulh else .sqdmulh
      some (.vFp (.misc (.smeZtOp (.vSqdmulh kind bits q
        (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0x9F20F400) = 0x0E008400 then
    let sz := (w >>> 22) &&& 3
    if sz != 1 && sz != 2 then none
    else
      let bits : UInt32 := if sz == 1 then 16 else 32
      let q : Bool := ((w >>> 30) &&& 1) != 0
      let kind : VSqdmulhKind :=
        if ((w >>> 11) &&& 1) != 0 then .sqrdmlsh else .sqrdmlah
      some (.vFp (.misc (.smeZtOp (.vSqdmulh kind bits q
        (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xBFC0F400) = 0x0F80F000 then
    let q : Bool := ((w >>> 30) &&& 1) != 0
    let index : UInt32 := ((w >>> 21) &&& (1 : UInt32)) |||
      (((w >>> 11) &&& (1 : UInt32)) <<< 1)
    some (.vFp (.misc (.smeZtOp (.vUsdot true q index
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xBFE0FC00) = 0x0E809C00 then
    let q : Bool := ((w >>> 30) &&& 1) != 0
    some (.vFp (.misc (.smeZtOp (.vUsdot false q 0
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0x9FC0F400) = 0x0F80E000 then
    let q : Bool := ((w >>> 30) &&& 1) != 0
    let isSigned : Bool := ((w >>> 29) &&& 1) == 0
    let index : UInt32 := ((w >>> 21) &&& (1 : UInt32)) |||
      (((w >>> 11) &&& (1 : UInt32)) <<< 1)
    some (.vFp (.misc (.smeZtOp (.vDotProd isSigned true q index
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0x9FE0FC00) = 0x0E809400 then
    let q : Bool := ((w >>> 30) &&& 1) != 0
    let isSigned : Bool := ((w >>> 29) &&& 1) == 0
    some (.vFp (.misc (.smeZtOp (.vDotProd isSigned false q 0
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xBFE08C00) = 0x0E000000 then
    let q : Bool := ((w >>> 30) &&& 1) != 0
    let isTbx : Bool := ((w >>> 12) &&& 1) != 0
    let numTables : UInt32 := ((w >>> 13) &&& 3) + 1
    some (.vFp (.misc (.smeZtOp (.vTbl isTbx q numTables
      (regField w 0) (regField w 5) (regField w 16)))))
  else if w = 0xD503227F then
    some (.vFp (.misc (.smeZtOp (.gcs .barrier))))
  else if (w &&& 0xFFFFFC00) = 0xD91F0C00 then
    some (.vFp (.misc (.smeZtOp (.gcs (.str false (regField w 0) (regField w 5))))))
  else if (w &&& 0xFFFFFC00) = 0xD91F1C00 then
    some (.vFp (.misc (.smeZtOp (.gcs (.str true (regField w 0) (regField w 5))))))
  else if (w &&& 0xFFFFFFE0) = 0xD50B7700 then
    some (.vFp (.misc (.smeZtOp (.gcs (.pushm (regField w 0))))))
  else if w = 0xD508779F then
    some (.vFp (.misc (.smeZtOp (.gcs .pushx))))
  else if w = 0xD50877DF then
    some (.vFp (.misc (.smeZtOp (.gcs .popx))))
  else if w = 0xD50877BF then
    some (.vFp (.misc (.smeZtOp (.gcs .popcx))))
  else if (w &&& 0xFFFFFFE0) = 0xD52B7720 then
    some (.vFp (.misc (.smeZtOp (.gcs (.popm (regField w 0))))))
  else if (w &&& 0xFFFFFFE0) = 0xD50B7740 then
    some (.vFp (.misc (.smeZtOp (.gcs (.ss1 (regField w 0))))))
  else if (w &&& 0xFFFFFFE0) = 0xD52B7760 then
    some (.vFp (.misc (.smeZtOp (.gcs (.ss2 (regField w 0))))))
  else if (w &&& 0xFFFFFC00) = 0xF83FD000 then
    let rt := regField w 0
    if (rt.val % 2) != 0 || rt.val >= 24 then none
    else some (.vFp (.misc (.smeZtOp (.ld64b rt (regField w 5)))))
  else if (w &&& 0xFFFFFC00) = 0xF83F9000 then
    let rt := regField w 0
    if (rt.val % 2) != 0 || rt.val >= 24 then none
    else some (.vFp (.misc (.smeZtOp (.st64b rt (regField w 5)))))
  else if (w &&& 0xFFE0FC00) = 0xF820B000 then
    let rt := regField w 0
    if (rt.val % 2) != 0 || rt.val >= 24 then none
    else some (.vFp (.misc (.smeZtOp (.st64bv
      (regField w 16) rt (regField w 5)))))
  else if (w &&& 0xFFE0FC00) = 0xF820A000 then
    let rt := regField w 0
    if (rt.val % 2) != 0 || rt.val >= 24 then none
    else some (.vFp (.misc (.smeZtOp (.st64bv0
      (regField w 16) rt (regField w 5)))))
  else if (w &&& 0x3FFFFC00) = 0x38BFC000 then
    let sz := (w >>> 30) &&& 3
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16
      else if sz == 2 then 32 else 64
    some (.vFp (.misc (.smeZtOp (.ldapr bits (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFE00C00) = 0xD9400000 then
    some (.vFp (.misc (.smeZtOp (.ldapur 64 false true
      (regField w 0) (regField w 5) (field w 12 9)))))
  else if (w &&& 0xFFE00C00) = 0x99400000 then
    some (.vFp (.misc (.smeZtOp (.ldapur 32 false false
      (regField w 0) (regField w 5) (field w 12 9)))))
  else if (w &&& 0xFFE00C00) = 0x19400000 then
    some (.vFp (.misc (.smeZtOp (.ldapur 8 false false
      (regField w 0) (regField w 5) (field w 12 9)))))
  else if (w &&& 0xFFE00C00) = 0x59400000 then
    some (.vFp (.misc (.smeZtOp (.ldapur 16 false false
      (regField w 0) (regField w 5) (field w 12 9)))))
  else if (w &&& 0xFFE00C00) = 0x19800000 then
    some (.vFp (.misc (.smeZtOp (.ldapur 8 true true
      (regField w 0) (regField w 5) (field w 12 9)))))
  else if (w &&& 0xFFE00C00) = 0x19C00000 then
    some (.vFp (.misc (.smeZtOp (.ldapur 8 true false
      (regField w 0) (regField w 5) (field w 12 9)))))
  else if (w &&& 0xFFE00C00) = 0x59800000 then
    some (.vFp (.misc (.smeZtOp (.ldapur 16 true true
      (regField w 0) (regField w 5) (field w 12 9)))))
  else if (w &&& 0xFFE00C00) = 0x59C00000 then
    some (.vFp (.misc (.smeZtOp (.ldapur 16 true false
      (regField w 0) (regField w 5) (field w 12 9)))))
  else if (w &&& 0xFFE00C00) = 0x99800000 then
    some (.vFp (.misc (.smeZtOp (.ldapur 32 true true
      (regField w 0) (regField w 5) (field w 12 9)))))
  else if (w &&& 0xFFE00C00) = 0xD9000000 then
    some (.vFp (.misc (.smeZtOp (.stlur 64
      (regField w 0) (regField w 5) (field w 12 9)))))
  else if (w &&& 0xFFE00C00) = 0x99000000 then
    some (.vFp (.misc (.smeZtOp (.stlur 32
      (regField w 0) (regField w 5) (field w 12 9)))))
  else if (w &&& 0xFFE00C00) = 0x19000000 then
    some (.vFp (.misc (.smeZtOp (.stlur 8
      (regField w 0) (regField w 5) (field w 12 9)))))
  else if (w &&& 0xFFE00C00) = 0x59000000 then
    some (.vFp (.misc (.smeZtOp (.stlur 16
      (regField w 0) (regField w 5) (field w 12 9)))))
  else if (w &&& 0x3FA07C00) = 0x08207C00 then
    let is64 := ((w >>> 30) &&& 1) != 0
    let acquire := ((w >>> 22) &&& 1) != 0
    let release := ((w >>> 15) &&& 1) != 0
    some (.vFp (.misc (.smeZtOp (.casp is64 acquire release
      (regField w 16) (regField w 0) (regField w 5)))))
  else if (w &&& 0xBFE00000) = 0x88600000 then
    let bits : UInt32 := if ((w >>> 30) &&& 1) != 0 then 64 else 32
    let acquire := ((w >>> 15) &&& 1) != 0
    some (.vFp (.misc (.smeZtOp (.ldxp bits acquire
      (regField w 0) (regField w 10) (regField w 5)))))
  else if (w &&& 0xBFE00000) = 0x88200000 then
    let bits : UInt32 := if ((w >>> 30) &&& 1) != 0 then 64 else 32
    let release := ((w >>> 15) &&& 1) != 0
    some (.vFp (.misc (.smeZtOp (.stxp bits release
      (regField w 16) (regField w 0) (regField w 10) (regField w 5)))))
  else if (w &&& 0xFF200C00) = 0x19200000 &&
      (let opc := field w 12 4; opc == 8 || opc == 1 || opc == 3) then
    let opc := field w 12 4
    let op? : Option Lse128Op :=
      if opc = 8 then some .swpp
      else if opc = 1 then some .ldclrp
      else if opc = 3 then some .ldsetp
      else none
    match op? with
    | none => none
    | some op =>
        let acquire := ((w >>> 23) &&& 1) != 0
        let release := ((w >>> 22) &&& 1) != 0
        some (.vFp (.misc (.smeZtOp (.lse128Op op acquire release
          (regField w 0) (regField w 16) (regField w 5)))))
  else if w = 0xD503201F then some .nop
  else if (w &&& 0xFFE0001F) = 0xD4200000 then
    some (.vFp (.misc (.smeZtOp (.brk ((w >>> 5) &&& 0xFFFF)))))
  else if (w &&& 0xFFE0001F) = 0xD4400000 then
    some (.vFp (.misc (.smeZtOp (.brk ((0x10000 : UInt32) ||| ((w >>> 5) &&& 0xFFFF))))))
  else if (w &&& 0xFFFFE000) = 0xDAC10000 then
    let op : PauthOp :=
      match field w 10 3 with
      | 0 => .pacia
      | 1 => .pacib
      | 2 => .pacda
      | 3 => .pacdb
      | 4 => .autia
      | 5 => .autib
      | 6 => .autda
      | _ => .autdb
    some (.vFp (.misc (.smeZtOp (.pauth op (regField w 0) (regField w 5) (x 0)))))
  else if (w &&& 0xFFFFE3E0) = 0xDAC123E0 then
    let op : PauthOp :=
      match field w 10 3 with
      | 0 => .paciza
      | 1 => .pacizb
      | 2 => .pacdza
      | 3 => .pacdzb
      | 4 => .autiza
      | 5 => .autizb
      | 6 => .autdza
      | _ => .autdzb
    some (.vFp (.misc (.smeZtOp (.pauth op (regField w 0) (x 31) (x 0)))))
  else if (w &&& 0xFFFFFBE0) = 0xDAC143E0 then
    let op : PauthOp := if ((w >>> 10) &&& 1) == 0 then .xpaci else .xpacd
    some (.vFp (.misc (.smeZtOp (.pauth op (regField w 0) (x 0) (x 0)))))
  else if (w &&& 0xFFE0FC00) = 0x9AC03000 then
    some (.vFp (.misc (.smeZtOp (.pauth .pacga
      (regField w 0) (regField w 5) (regField w 16)))))
  else if w = 0xD503211F then
    some (.vFp (.misc (.smeZtOp (.pauth .pacia1716 (x 17) (x 16) (x 0)))))
  else if w = 0xD503215F then
    some (.vFp (.misc (.smeZtOp (.pauth .pacib1716 (x 17) (x 16) (x 0)))))
  else if w = 0xD503219F then
    some (.vFp (.misc (.smeZtOp (.pauth .autia1716 (x 17) (x 16) (x 0)))))
  else if w = 0xD50321DF then
    some (.vFp (.misc (.smeZtOp (.pauth .autib1716 (x 17) (x 16) (x 0)))))
  else if w = 0xD503233F then
    some (.vFp (.misc (.smeZtOp (.pauth .paciasp (x 30) (x 31) (x 0)))))
  else if w = 0xD503237F then
    some (.vFp (.misc (.smeZtOp (.pauth .pacibsp (x 30) (x 31) (x 0)))))
  else if w = 0xD50323BF then
    some (.vFp (.misc (.smeZtOp (.pauth .autiasp (x 30) (x 31) (x 0)))))
  else if w = 0xD50323FF then
    some (.vFp (.misc (.smeZtOp (.pauth .autibsp (x 30) (x 31) (x 0)))))
  else if w = 0xD503231F then
    some (.vFp (.misc (.smeZtOp (.pauth .paciaz (x 30) (x 0) (x 0)))))
  else if w = 0xD503235F then
    some (.vFp (.misc (.smeZtOp (.pauth .pacibz (x 30) (x 0) (x 0)))))
  else if w = 0xD503239F then
    some (.vFp (.misc (.smeZtOp (.pauth .autiaz (x 30) (x 0) (x 0)))))
  else if w = 0xD50323DF then
    some (.vFp (.misc (.smeZtOp (.pauth .autibz (x 30) (x 0) (x 0)))))
  else if w = 0xD50320FF then
    some (.vFp (.misc (.smeZtOp (.pauth .xpaclri (x 30) (x 0) (x 0)))))
  else if w = 0xDAC18BFE then
    some (.vFp (.misc (.smeZtOp (.pauth .pacia171615
      (x 17) (x 16) (x 15)))))
  else if w = 0xDAC18FFE then
    some (.vFp (.misc (.smeZtOp (.pauth .pacib171615
      (x 17) (x 16) (x 15)))))
  else if w = 0xDAC1BBFE then
    some (.vFp (.misc (.smeZtOp (.pauth .autia171615
      (x 17) (x 16) (x 15)))))
  else if w = 0xDAC1BFFE then
    some (.vFp (.misc (.smeZtOp (.pauth .autib171615
      (x 17) (x 16) (x 15)))))
  else if w = 0xDAC1A3FE then
    some (.vFp (.misc (.smeZtOp (.pauth .paciasppc (x 30) (x 31) (x 0)))))
  else if w = 0xDAC1A7FE then
    some (.vFp (.misc (.smeZtOp (.pauth .pacibsppc (x 30) (x 31) (x 0)))))
  else if w = 0xDAC183FE then
    some (.vFp (.misc (.smeZtOp (.pauth .pacnbiasppc (x 30) (x 31) (x 0)))))
  else if w = 0xDAC187FE then
    some (.vFp (.misc (.smeZtOp (.pauth .pacnbibsppc (x 30) (x 31) (x 0)))))
  else if (w &&& 0xFFFFFC1F) = 0xDAC1901E then
    some (.vFp (.misc (.smeZtOp (.pauth .autiasppcr
      (x 30) (x 31) (regField w 5)))))
  else if (w &&& 0xFFFFFC1F) = 0xDAC1941E then
    some (.vFp (.misc (.smeZtOp (.pauth .autibsppcr
      (x 30) (x 31) (regField w 5)))))
  else if (w &&& 0xFFE0001F) = 0xF380001F then
    some (.vFp (.misc (.smeZtOp (.pauthSppcImm false false
      (field w 5 16)))))
  else if (w &&& 0xFFE0001F) = 0xF3A0001F then
    some (.vFp (.misc (.smeZtOp (.pauthSppcImm false true
      (field w 5 16)))))
  else if (w &&& 0xFFC0001F) = 0x5500001F then
    let isKeyB := ((w >>> 21) &&& 1) != 0
    some (.vFp (.misc (.smeZtOp (.pauthSppcImm true isKeyB
      (field w 5 16)))))
  else if w = 0xD65F0BFF then
    some (.vFp (.misc (.smeZtOp (.pauthRet false false))))
  else if w = 0xD65F0FFF then
    some (.vFp (.misc (.smeZtOp (.pauthRet false true))))
  else if w = 0xD69F0BFF then
    some (.vFp (.misc (.smeZtOp (.pauthRet true false))))
  else if w = 0xD69F0FFF then
    some (.vFp (.misc (.smeZtOp (.pauthRet true true))))
  else if (w &&& 0xFFFFFBE0) = 0xD65F0BE0 then
    let rm := regField w 0
    if rm.val == 31 then none
    else
      let isKeyB := ((w >>> 10) &&& 1) != 0
      some (.vFp (.misc (.smeZtOp (.pauthRetSppcReg isKeyB rm))))
  else if (w &&& 0xFFFFFC00) = 0xD71F0800 then
    some (.vFp (.misc (.smeZtOp (.pauthBranch .braa
      (regField w 5) (regField w 0)))))
  else if (w &&& 0xFFFFFC00) = 0xD71F0C00 then
    some (.vFp (.misc (.smeZtOp (.pauthBranch .brab
      (regField w 5) (regField w 0)))))
  else if (w &&& 0xFFFFFC00) = 0xD73F0800 then
    some (.vFp (.misc (.smeZtOp (.pauthBranch .blraa
      (regField w 5) (regField w 0)))))
  else if (w &&& 0xFFFFFC00) = 0xD73F0C00 then
    some (.vFp (.misc (.smeZtOp (.pauthBranch .blrab
      (regField w 5) (regField w 0)))))
  else if (w &&& 0xFFFFFC1F) = 0xD61F081F then
    some (.vFp (.misc (.smeZtOp (.pauthBranch .braaz
      (regField w 5) (x 31)))))
  else if (w &&& 0xFFFFFC1F) = 0xD61F0C1F then
    some (.vFp (.misc (.smeZtOp (.pauthBranch .brabz
      (regField w 5) (x 31)))))
  else if (w &&& 0xFFFFFC1F) = 0xD63F081F then
    some (.vFp (.misc (.smeZtOp (.pauthBranch .blraaz
      (regField w 5) (x 31)))))
  else if (w &&& 0xFFFFFC1F) = 0xD63F0C1F then
    some (.vFp (.misc (.smeZtOp (.pauthBranch .blrabz
      (regField w 5) (x 31)))))
  else if (w &&& 0xFFE0FC00) = 0x9A002000 then
    some (.vFp (.misc (.smeZtOp (.cpaAdd false
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0FC00) = 0xDA002000 then
    some (.vFp (.misc (.smeZtOp (.cpaAdd true
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE08000) = 0x9B600000 then
    some (.vFp (.misc (.smeZtOp (.cpaMul false
      (regField w 0) (regField w 5) (regField w 16) (regField w 10)))))
  else if (w &&& 0xFFE08000) = 0x9B608000 then
    some (.vFp (.misc (.smeZtOp (.cpaMul true
      (regField w 0) (regField w 5) (regField w 16) (regField w 10)))))
  else if (w &&& 0xFFE0FC00) = 0x04E00800 then
    some (.vFp (.misc (.smeZtOp (.sveCpaAdd false false 0
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0FC00) = 0x04E00C00 then
    some (.vFp (.misc (.smeZtOp (.sveCpaAdd true false 0
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFFFE000) = 0x04C40000 then
    some (.vFp (.misc (.smeZtOp (.sveCpaAdd false true (field w 10 3)
      (regField w 0) (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFE000) = 0x04C50000 then
    some (.vFp (.misc (.smeZtOp (.sveCpaAdd true true (field w 10 3)
      (regField w 0) (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFE0FC00) = 0x44C0D800 then
    some (.vFp (.misc (.smeZtOp (.sveCpaMul false
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0FC00) = 0x44C0D000 then
    some (.vFp (.misc (.smeZtOp (.sveCpaMul true
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFF3FFC00) = 0x05243800 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    some (.vFp (.misc (.sveInsr bits (regField w 0) (regField w 5))))
  else if (w &&& 0xFFE0FC00) = 0x05202400 then
    let tsz := field w 16 4
    if tsz == 0 then none
    else
      let lsb : UInt32 :=
        if (tsz &&& 1) != 0 then 0
        else if (tsz &&& 2) != 0 then 1
        else if (tsz &&& 4) != 0 then 2
        else 3
      let bits : UInt32 := (8 : UInt32) <<< lsb
      let imm5 : UInt32 := (((w >>> 20) &&& 1) <<< 4) ||| tsz
      let index : UInt32 := imm5 >>> (lsb + 1)
      some (.vFp (.misc (.smeZtOp (.sveDupq bits index
        (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFF0FC00) = 0x05602400 then
    some (.vFp (.misc (.smeZtOp (.sveExtq (field w 16 4)
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFF20FC00) = 0x4400E000 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    some (.vFp (.misc (.smeZtOp (.sveQvPerm .zipq1 bits
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFF20FC00) = 0x4400E400 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    some (.vFp (.misc (.smeZtOp (.sveQvPerm .zipq2 bits
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFF20FC00) = 0x4400E800 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    some (.vFp (.misc (.smeZtOp (.sveQvPerm .uzpq1 bits
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFF20FC00) = 0x4400EC00 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    some (.vFp (.misc (.smeZtOp (.sveQvPerm .uzpq2 bits
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFF20FC00) = 0x4400F800 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    some (.vFp (.misc (.smeZtOp (.sveQvPerm .tblq bits
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFF20FC00) = 0x05203400 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    some (.vFp (.misc (.smeZtOp (.sveQvPerm .tbxq bits
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFF3FE000) = 0x04052000 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    some (.vFp (.misc (.smeZtOp (.sveQv .add bits (field w 10 3)
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFF3FE000) = 0x041E2000 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    some (.vFp (.misc (.smeZtOp (.sveQv .bitAnd bits (field w 10 3)
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFF3FE000) = 0x041C2000 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    some (.vFp (.misc (.smeZtOp (.sveQv .bitOr bits (field w 10 3)
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFF3FE000) = 0x041D2000 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    some (.vFp (.misc (.smeZtOp (.sveQv .bitEor bits (field w 10 3)
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFF3FE000) = 0x040C2000 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    some (.vFp (.misc (.smeZtOp (.sveQv .smax bits (field w 10 3)
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFF3FE000) = 0x040D2000 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    some (.vFp (.misc (.smeZtOp (.sveQv .umax bits (field w 10 3)
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFF3FE000) = 0x040E2000 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    some (.vFp (.misc (.smeZtOp (.sveQv .smin bits (field w 10 3)
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFF3FE000) = 0x040F2000 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    some (.vFp (.misc (.smeZtOp (.sveQv .umin bits (field w 10 3)
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFF3FE000) = 0x6410A000 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let bits : UInt32 := if sz == 1 then 16 else if sz == 2 then 32 else 64
      some (.vFp (.misc (.smeZtOp (.sveQv .fadd bits (field w 10 3)
        (regField w 0) (regField w 5)))))
  else if (w &&& 0xFF3FE000) = 0x6414A000 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let bits : UInt32 := if sz == 1 then 16 else if sz == 2 then 32 else 64
      some (.vFp (.misc (.smeZtOp (.sveQv .fmaxnm bits (field w 10 3)
        (regField w 0) (regField w 5)))))
  else if (w &&& 0xFF3FE000) = 0x6415A000 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let bits : UInt32 := if sz == 1 then 16 else if sz == 2 then 32 else 64
      some (.vFp (.misc (.smeZtOp (.sveQv .fminnm bits (field w 10 3)
        (regField w 0) (regField w 5)))))
  else if (w &&& 0xFF3FE000) = 0x6416A000 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let bits : UInt32 := if sz == 1 then 16 else if sz == 2 then 32 else 64
      some (.vFp (.misc (.smeZtOp (.sveQv .fmax bits (field w 10 3)
        (regField w 0) (regField w 5)))))
  else if (w &&& 0xFF3FE000) = 0x6417A000 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let bits : UInt32 := if sz == 1 then 16 else if sz == 2 then 32 else 64
      some (.vFp (.misc (.smeZtOp (.sveQv .fmin bits (field w 10 3)
        (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFE0E000) = 0xC400A000 then
    some (.vFp (.misc (.smeZtOp (.sveQMemVec false
      (regField w 0) (regField w 5) (regField w 16) (field w 10 3)))))
  else if (w &&& 0xFFE0E000) = 0xE4202000 then
    some (.vFp (.misc (.smeZtOp (.sveQMemVec true
      (regField w 0) (regField w 5) (regField w 16) (field w 10 3)))))
  else if (w &&& 0xFFE0E000) = 0xA4A08000 then
    if field w 16 5 == 31 then none
    else
      some (.vFp (.misc (.smeZtOp (.sveQContigMulti false 2
        (regField w 0) (regField w 5) (field w 10 3) true
        (regField w 16) 0))))
  else if (w &&& 0xFFE0E000) = 0xA5208000 then
    if field w 16 5 == 31 then none
    else
      some (.vFp (.misc (.smeZtOp (.sveQContigMulti false 3
        (regField w 0) (regField w 5) (field w 10 3) true
        (regField w 16) 0))))
  else if (w &&& 0xFFE0E000) = 0xA5A08000 then
    if field w 16 5 == 31 then none
    else
      some (.vFp (.misc (.smeZtOp (.sveQContigMulti false 4
        (regField w 0) (regField w 5) (field w 10 3) true
        (regField w 16) 0))))
  else if (w &&& 0xFFE0E000) = 0xE4600000 then
    if field w 16 5 == 31 then none
    else
      some (.vFp (.misc (.smeZtOp (.sveQContigMulti true 2
        (regField w 0) (regField w 5) (field w 10 3) true
        (regField w 16) 0))))
  else if (w &&& 0xFFE0E000) = 0xE4A00000 then
    if field w 16 5 == 31 then none
    else
      some (.vFp (.misc (.smeZtOp (.sveQContigMulti true 3
        (regField w 0) (regField w 5) (field w 10 3) true
        (regField w 16) 0))))
  else if (w &&& 0xFFE0E000) = 0xE4E00000 then
    if field w 16 5 == 31 then none
    else
      some (.vFp (.misc (.smeZtOp (.sveQContigMulti true 4
        (regField w 0) (regField w 5) (field w 10 3) true
        (regField w 16) 0))))
  else if (w &&& 0xFFF0E000) = 0xA490E000 then
    some (.vFp (.misc (.smeZtOp (.sveQContigMulti false 2
      (regField w 0) (regField w 5) (field w 10 3) false
      (x 0) (field w 16 4)))))
  else if (w &&& 0xFFF0E000) = 0xA510E000 then
    some (.vFp (.misc (.smeZtOp (.sveQContigMulti false 3
      (regField w 0) (regField w 5) (field w 10 3) false
      (x 0) (field w 16 4)))))
  else if (w &&& 0xFFF0E000) = 0xA590E000 then
    some (.vFp (.misc (.smeZtOp (.sveQContigMulti false 4
      (regField w 0) (regField w 5) (field w 10 3) false
      (x 0) (field w 16 4)))))
  else if (w &&& 0xFFF0E000) = 0xE4400000 then
    some (.vFp (.misc (.smeZtOp (.sveQContigMulti true 2
      (regField w 0) (regField w 5) (field w 10 3) false
      (x 0) (field w 16 4)))))
  else if (w &&& 0xFFF0E000) = 0xE4800000 then
    some (.vFp (.misc (.smeZtOp (.sveQContigMulti true 3
      (regField w 0) (regField w 5) (field w 10 3) false
      (x 0) (field w 16 4)))))
  else if (w &&& 0xFFF0E000) = 0xE4C00000 then
    some (.vFp (.misc (.smeZtOp (.sveQContigMulti true 4
      (regField w 0) (regField w 5) (field w 10 3) false
      (x 0) (field w 16 4)))))
  else if (w &&& 0xFFE0E000) = 0x8400A000 then
    some (.vFp (.misc (.smeZtOp (.sveContigNtVec false false
      32 8 (regField w 0) (regField w 5) (regField w 16)
      (field w 10 3)))))
  else if (w &&& 0xFFE0E000) = 0x8480A000 then
    some (.vFp (.misc (.smeZtOp (.sveContigNtVec false false
      32 16 (regField w 0) (regField w 5) (regField w 16)
      (field w 10 3)))))
  else if (w &&& 0xFFE0E000) = 0x8500A000 then
    some (.vFp (.misc (.smeZtOp (.sveContigNtVec false false
      32 32 (regField w 0) (regField w 5) (regField w 16)
      (field w 10 3)))))
  else if (w &&& 0xFFE0E000) = 0xC580C000 then
    some (.vFp (.misc (.smeZtOp (.sveContigNtVec false false
      64 64 (regField w 0) (regField w 5) (regField w 16)
      (field w 10 3)))))
  else if (w &&& 0xFFE0E000) = 0x84008000 then
    some (.vFp (.misc (.smeZtOp (.sveContigNtVec false true
      32 8 (regField w 0) (regField w 5) (regField w 16)
      (field w 10 3)))))
  else if (w &&& 0xFFE0E000) = 0x84808000 then
    some (.vFp (.misc (.smeZtOp (.sveContigNtVec false true
      32 16 (regField w 0) (regField w 5) (regField w 16)
      (field w 10 3)))))
  else if (w &&& 0xFFE0E000) = 0xC5008000 then
    some (.vFp (.misc (.smeZtOp (.sveContigNtVec false true
      64 32 (regField w 0) (regField w 5) (regField w 16)
      (field w 10 3)))))
  else if (w &&& 0xFFE0E000) = 0xE4402000 then
    some (.vFp (.misc (.smeZtOp (.sveContigNtVec true false
      32 8 (regField w 0) (regField w 5) (regField w 16)
      (field w 10 3)))))
  else if (w &&& 0xFFE0E000) = 0xE4C02000 then
    some (.vFp (.misc (.smeZtOp (.sveContigNtVec true false
      32 16 (regField w 0) (regField w 5) (regField w 16)
      (field w 10 3)))))
  else if (w &&& 0xFFE0E000) = 0xE5402000 then
    some (.vFp (.misc (.smeZtOp (.sveContigNtVec true false
      32 32 (regField w 0) (regField w 5) (regField w 16)
      (field w 10 3)))))
  else if (w &&& 0xFFE0E000) = 0xE5802000 then
    some (.vFp (.misc (.smeZtOp (.sveContigNtVec true false
      64 64 (regField w 0) (regField w 5) (regField w 16)
      (field w 10 3)))))
  else if (w &&& 0xFFFFFC10) = 0x052A3800 then
    some (.vFp (.misc (.smeZtOp (.svePmovPred 8 0
      (field w 0 4) (regField w 5)))))
  else if (w &&& 0xFFFDFC10) = 0x052C3800 then
    some (.vFp (.misc (.smeZtOp (.svePmovPred 16 (field w 17 1)
      (field w 0 4) (regField w 5)))))
  else if (w &&& 0xFFF9FC10) = 0x05683800 then
    some (.vFp (.misc (.smeZtOp (.svePmovPred 32 (field w 17 2)
      (field w 0 4) (regField w 5)))))
  else if (w &&& 0xFFB9FC10) = 0x05A83800 then
    let imm : UInt32 := (((w >>> 22) &&& 1) <<< 2) ||| field w 17 2
    some (.vFp (.misc (.smeZtOp (.svePmovPred 64 imm
      (field w 0 4) (regField w 5)))))
  else if (w &&& 0xFFFFFE00) = 0x052B3800 then
    some (.vFp (.misc (.smeZtOp (.svePmovVec 8 0
      (regField w 0) (field w 5 4)))))
  else if (w &&& 0xFFFDFE00) = 0x052D3800 then
    some (.vFp (.misc (.smeZtOp (.svePmovVec 16 (field w 17 1)
      (regField w 0) (field w 5 4)))))
  else if (w &&& 0xFFF9FE00) = 0x05693800 then
    some (.vFp (.misc (.smeZtOp (.svePmovVec 32 (field w 17 2)
      (regField w 0) (field w 5 4)))))
  else if (w &&& 0xFFB9FE00) = 0x05A93800 then
    let imm : UInt32 := (((w >>> 22) &&& 1) <<< 2) ||| field w 17 2
    some (.vFp (.misc (.smeZtOp (.svePmovVec 64 imm
      (regField w 0) (field w 5 4)))))
  else if (w &&& 0xFF20C210) = 0x25204000 then
    let tszh : UInt32 := (w >>> 22) &&& 1
    let tszl : UInt32 := field w 18 3
    let tsz : UInt32 := (tszh <<< 3) ||| tszl
    if tsz == 0 then none
    else
      let lsb : UInt32 :=
        if (tsz &&& 1) != 0 then 0
        else if (tsz &&& 2) != 0 then 1
        else if (tsz &&& 4) != 0 then 2
        else 3
      let bits : UInt32 := (8 : UInt32) <<< lsb
      let i1 : UInt32 := (w >>> 23) &&& 1
      let imm5 : UInt32 := (i1 <<< 4) ||| tsz
      let imm : UInt32 := imm5 >>> (lsb + 1)
      let wv : Reg := x (12 + (field w 16 2).toNat)
      some (.vFp (.misc (.smeZtOp (.svePsel bits imm
        (field w 0 4) (field w 10 4) (field w 5 4) wv))))
  else if (w &&& 0xFFFFE000) = 0x052E8000 then
    some (.vFp (.misc (.smeZtOp (.sveRevd false
      (field w 10 3) (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFE000) = 0x052EA000 then
    some (.vFp (.misc (.smeZtOp (.sveRevd true
      (field w 10 3) (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFFE10) = 0x2558C000 then
    some (.vFp (.misc (.smeZtOp (.svePfirst
      (field w 5 4) (field w 0 4)))))
  else if (w &&& 0xFF3FFE10) = 0x2519C400 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    some (.vFp (.misc (.smeZtOp (.svePnext bits
      (field w 5 4) (field w 0 4)))))
  else if (w &&& 0xFFA0FC1F) = 0x25A02000 then
    let bits : UInt32 :=
      if ((w >>> 22) &&& 1) == 0 then 32 else 64
    some (.vFp (.misc (.smeZtOp (.sveCtermeq bits
      (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFA0FC1F) = 0x25A02010 then
    let bits : UInt32 :=
      if ((w >>> 22) &&& 1) == 0 then 32 else 64
    some (.vFp (.misc (.smeZtOp (.smeExt (.sveCtermne bits
      (regField w 5) (regField w 16))))))
  else if (w &&& 0xFF20FC10) = 0x25203010 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    some (.vFp (.misc (.smeZtOp (.sveWhileMem true bits
      (field w 0 4) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFF20FC10) = 0x25203000 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    some (.vFp (.misc (.smeZtOp (.sveWhileMem false bits
      (field w 0 4) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFF20FC00) = 0x64202400 then
    let sz := field w 22 2
    if sz == 0 then
      some (.vFp (.misc (.smeZtOp (.sveClamp3 .bfclamp 16
        (regField w 0) (regField w 5) (regField w 16)))))
    else
      let bits : UInt32 := if sz == 1 then 16 else if sz == 2 then 32 else 64
      some (.vFp (.misc (.smeZtOp (.sveClamp3 .fclamp bits
        (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFF20FC00) = 0x4400C000 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    some (.vFp (.misc (.smeZtOp (.sveClamp3 .sclamp bits
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFF20FC00) = 0x4400C400 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    some (.vFp (.misc (.smeZtOp (.sveClamp3 .uclamp bits
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFF3FE000) = 0x650E8000 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let bits : UInt32 := if sz == 1 then 16 else if sz == 2 then 32 else 64
      some (.vFp (.misc (.smeZtOp (.sveFamaxMin true bits
        (field w 10 3) (regField w 0) (regField w 5)))))
  else if (w &&& 0xFF3FE000) = 0x650F8000 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let bits : UInt32 := if sz == 1 then 16 else if sz == 2 then 32 else 64
      some (.vFp (.misc (.smeZtOp (.sveFamaxMin false bits
        (field w 10 3) (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFFC00) = 0x4E284800 then
    some (.vFp (.misc (.smeZtOp (.vAesRound false
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFFC00) = 0x4E285800 then
    some (.vFp (.misc (.smeZtOp (.vAesRound true
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFFC00) = 0x4E286800 then
    some (.vFp (.misc (.smeZtOp (.vAesMix false
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFFC00) = 0x4E287800 then
    some (.vFp (.misc (.smeZtOp (.vAesMix true
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFFC00) = 0xCEC08400 then
    some (.vFp (.misc (.smeZtOp (.vSm4e
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFE0FC00) = 0xCE60C800 then
    some (.vFp (.misc (.smeZtOp (.vSm4ekey
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xBF20FC00) = 0x0E20E000 then
    let sz := field w 22 2
    if sz == 1 || sz == 2 then none
    else
      let q : Bool := ((w >>> 30) &&& 1) != 0
      let wide : Bool := sz == 3
      some (.vFp (.misc (.smeZtOp (.vPmull q wide
        (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0FC00) = 0x5E000000 then
    some (.vFp (.misc (.smeZtOp (.vSha1Round .sha1c
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0FC00) = 0x5E001000 then
    some (.vFp (.misc (.smeZtOp (.vSha1Round .sha1p
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0FC00) = 0x5E002000 then
    some (.vFp (.misc (.smeZtOp (.vSha1Round .sha1m
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0FC00) = 0x5E003000 then
    some (.vFp (.misc (.smeZtOp (.vSha1Su0
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0FC00) = 0x5E004000 then
    some (.vFp (.misc (.smeZtOp (.vSha256Hash false
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0FC00) = 0x5E005000 then
    some (.vFp (.misc (.smeZtOp (.vSha256Hash true
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0FC00) = 0x5E006000 then
    some (.vFp (.misc (.smeZtOp (.vSha256Su1
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFFFFC00) = 0x5E280800 then
    some (.vFp (.misc (.smeZtOp (.vSha1H
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFFC00) = 0x5E281800 then
    some (.vFp (.misc (.smeZtOp (.vSha1Su1
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFFC00) = 0x5E282800 then
    some (.vFp (.misc (.smeZtOp (.vSha256Su0
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFE08000) = 0xCE400000 then
    some (.vFp (.misc (.smeZtOp (.vSm3Ss1
      (regField w 0) (regField w 5) (regField w 16) (regField w 10)))))
  else if (w &&& 0xFFE0CC00) = 0xCE408000 then
    some (.vFp (.misc (.smeZtOp (.vSm3Tt .tt1a
      (field w 12 2) (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0CC00) = 0xCE408400 then
    some (.vFp (.misc (.smeZtOp (.vSm3Tt .tt1b
      (field w 12 2) (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0CC00) = 0xCE408800 then
    some (.vFp (.misc (.smeZtOp (.vSm3Tt .tt2a
      (field w 12 2) (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0CC00) = 0xCE408C00 then
    some (.vFp (.misc (.smeZtOp (.vSm3Tt .tt2b
      (field w 12 2) (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0FC00) = 0xCE60C000 then
    some (.vFp (.misc (.smeZtOp (.vSm3PartW false
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0FC00) = 0xCE60C400 then
    some (.vFp (.misc (.smeZtOp (.vSm3PartW true
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0FC00) = 0xCE608000 then
    some (.vFp (.misc (.smeZtOp (.vSha512H false
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0FC00) = 0xCE608400 then
    some (.vFp (.misc (.smeZtOp (.vSha512H true
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFFFFC00) = 0xCEC08000 then
    some (.vFp (.misc (.smeZtOp (.vSha512Su0
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFE0FC00) = 0xCE608800 then
    some (.vFp (.misc (.smeZtOp (.vSha512Su1
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE08000) = 0xCE000000 then
    some (.vFp (.misc (.smeZtOp (.vEor3
      (regField w 0) (regField w 5) (regField w 16) (regField w 10)))))
  else if (w &&& 0xFFE08000) = 0xCE200000 then
    some (.vFp (.misc (.smeZtOp (.vBcax
      (regField w 0) (regField w 5) (regField w 16) (regField w 10)))))
  else if (w &&& 0xFFE0FC00) = 0xCE608C00 then
    some (.vFp (.misc (.smeZtOp (.vRax1
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE00000) = 0xCE800000 then
    some (.vFp (.misc (.smeZtOp (.vXar (field w 10 6)
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFC0C000) = 0x91800000 then
    some (.vFp (.misc (.smeZtOp (.mteAddSubG false
      (field w 16 6) (field w 10 4) (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFC0C000) = 0xD1800000 then
    some (.vFp (.misc (.smeZtOp (.mteAddSubG true
      (field w 16 6) (field w 10 4) (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFE0FC00) = 0x9AC01000 then
    some (.vFp (.misc (.smeZtOp (.mteIrg
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0FC00) = 0x9AC01400 then
    some (.vFp (.misc (.smeZtOp (.mteGmi
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0FC00) = 0x9AC00000 then
    some (.vFp (.misc (.smeZtOp (.mteSubp false
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0FC00) = 0xBAC00000 then
    some (.vFp (.misc (.smeZtOp (.mteSubp true
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE00C00) = 0xD9200000 then
    some (.vFp (.misc (.smeZtOp (.mteMem .stzgm false false 0
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFE00C00) = 0xD9A00000 then
    some (.vFp (.misc (.smeZtOp (.mteMem .stgm false false 0
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFE00C00) = 0xD9E00000 then
    some (.vFp (.misc (.smeZtOp (.mteMem .ldgm false false 0
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFE00C00) = 0xD9200400 then
    some (.vFp (.misc (.smeZtOp (.mteMem .stg true false
      (field w 12 9) (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFE00C00) = 0xD9200C00 then
    some (.vFp (.misc (.smeZtOp (.mteMem .stg false true
      (field w 12 9) (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFE00C00) = 0xD9200800 then
    some (.vFp (.misc (.smeZtOp (.mteMem .stg false false
      (field w 12 9) (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFE00C00) = 0xD9600000 then
    some (.vFp (.misc (.smeZtOp (.mteMem .ldg false false
      (field w 12 9) (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFE00C00) = 0xD9600400 then
    some (.vFp (.misc (.smeZtOp (.mteMem .stzg true false
      (field w 12 9) (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFE00C00) = 0xD9600C00 then
    some (.vFp (.misc (.smeZtOp (.mteMem .stzg false true
      (field w 12 9) (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFE00C00) = 0xD9600800 then
    some (.vFp (.misc (.smeZtOp (.mteMem .stzg false false
      (field w 12 9) (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFE00C00) = 0xD9A00400 then
    some (.vFp (.misc (.smeZtOp (.mteMem .st2g true false
      (field w 12 9) (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFE00C00) = 0xD9A00C00 then
    some (.vFp (.misc (.smeZtOp (.mteMem .st2g false true
      (field w 12 9) (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFE00C00) = 0xD9A00800 then
    some (.vFp (.misc (.smeZtOp (.mteMem .st2g false false
      (field w 12 9) (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFE00C00) = 0xD9E00400 then
    some (.vFp (.misc (.smeZtOp (.mteMem .stz2g true false
      (field w 12 9) (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFE00C00) = 0xD9E00C00 then
    some (.vFp (.misc (.smeZtOp (.mteMem .stz2g false true
      (field w 12 9) (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFE00C00) = 0xD9E00800 then
    some (.vFp (.misc (.smeZtOp (.mteMem .stz2g false false
      (field w 12 9) (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFC00000) = 0x68800000 then
    some (.vFp (.misc (.smeZtOp (.mteStgp true false
      (field w 15 7) (regField w 0) (regField w 10) (regField w 5)))))
  else if (w &&& 0xFFC00000) = 0x69800000 then
    some (.vFp (.misc (.smeZtOp (.mteStgp false true
      (field w 15 7) (regField w 0) (regField w 10) (regField w 5)))))
  else if (w &&& 0xFFC00000) = 0x69000000 then
    some (.vFp (.misc (.smeZtOp (.mteStgp false false
      (field w 15 7) (regField w 0) (regField w 10) (regField w 5)))))
  else if (w &&& 0xFFFFF0FF) = 0xD50330BF then
    some (.vFp (.misc (.barrierOp .dmb (field w 8 4))))
  else if (w &&& 0xFFFFF0FF) = 0xD503309F then
    some (.vFp (.misc (.barrierOp .dsb (field w 8 4))))
  else if (w &&& 0xFFFFF0FF) = 0xD50330DF then
    some (.vFp (.misc (.barrierOp .isb (field w 8 4))))
  else if w = 0xD50330FF then
    some (.vFp (.misc (.barrierOp .sb 0)))
  else if w = 0xD509729F then
    some (.vFp (.misc (.barrierOp .brb 4)))
  else if w = 0xD50972BF then
    some (.vFp (.misc (.barrierOp .brb 5)))
  else if (w &&& 0xFFFFF0FF) = 0xD503305F then
    some (.vFp (.misc (.clrex (field w 8 4))))
  else if (w &&& 0xFFFFFFE0) = 0xD5031000 then
    some (.vFp (.misc (.barrierOp .wfet (field w 0 5))))
  else if (w &&& 0xFFFFFFE0) = 0xD5031020 then
    some (.vFp (.misc (.barrierOp .wfit (field w 0 5))))
  else if w = 0xD500401F then
    some (.vFp (.misc (.smeZtOp (.condFlag .cfinv))))
  else if w = 0xD500405F then
    some (.vFp (.misc (.smeZtOp (.condFlag .axflag))))
  else if w = 0xD500403F then
    some (.vFp (.misc (.smeZtOp (.condFlag .xaflag))))
  else if (w &&& 0xFFE07C10) = 0xBA000400 then
    some (.vFp (.misc (.smeZtOp (.rmif (field w 15 6)
      (field w 0 4) (regField w 5)))))
  else if (w &&& 0xFFFFBC1F) = 0x3A00080D then
    some (.vFp (.misc (.smeZtOp (.setf (field w 14 1 != 0)
      (regField w 5)))))
  else if w = 0xD503225F then
    some (.vFp (.misc (.dcSetWay 12 (x 31))))
  else if (w &&& 0xFFFFF0FF) = 0xD50340DF then
    some (.vFp (.misc (.smeZtOp (.msrPstateImm .daifset (field w 8 4)))))
  else if (w &&& 0xFFFFF0FF) = 0xD50340FF then
    some (.vFp (.misc (.smeZtOp (.msrPstateImm .daifclr (field w 8 4)))))
  else if (w &&& 0xFFFFF0FF) = 0xD50040BF then
    some (.vFp (.misc (.smeZtOp (.msrPstateImm .spsel (field w 8 4)))))
  else if (w &&& 0xFFFFFEFF) = 0xD503409F then
    some (.vFp (.misc (.smeZtOp (.msrTcoImm (field w 8 1)))))
  else if (w &&& 0xFFFFFEFF) = 0xD500409F then
    some (.vFp (.misc (.smeZtOp (.msrPstateImm .pan (field w 8 1)))))
  else if (w &&& 0xFFFFFEFF) = 0xD500407F then
    some (.vFp (.misc (.smeZtOp (.msrPstateImm .uao (field w 8 1)))))
  else if (w &&& 0xFFFFFEFF) = 0xD503405F then
    some (.vFp (.misc (.smeZtOp (.msrPstateImm .dit (field w 8 1)))))
  else if (w &&& 0xFFFFFEFF) = 0xD503403F then
    some (.vFp (.misc (.smeZtOp (.msrPstateImm .ssbs (field w 8 1)))))
  else if (w &&& 0xFFFFFEFF) = 0xD501401F then
    some (.vFp (.misc (.smeZtOp (.msrPstateImm .allint (field w 8 1)))))
  else if (w &&& 0xFFFFFF3F) = 0xD503241F then
    let opBits := (w >>> 6) &&& 3
    let op : BtiOp :=
      if opBits == 0 then .none
      else if opBits == 1 then .c
      else if opBits == 2 then .j
      else .jc
    some (.vFp (.misc (.smeZtOp (.bti op))))
  else if w = 0xD503251F then
    some (.vFp (.misc (.smeZtOp (.gcs .chkfeat))))
  else if w = 0xD50324FF then
    some (.vFp (.misc (.smeZtOp .pauthPacm)))
  else if (w &&& 0xFFFFF01F) = 0xD503201F then
    some (.vFp (.misc (.hint (field w 5 7))))
  else if (w &&& 0xFFFFFFE0) = 0xD50B7380 then
    some (.vFp (.misc (.smeZtOp (.predRctx .cfp (regField w 0)))))
  else if (w &&& 0xFFFFFFE0) = 0xD50B73A0 then
    some (.vFp (.misc (.smeZtOp (.predRctx .dvp (regField w 0)))))
  else if (w &&& 0xFFFFFFE0) = 0xD50B73C0 then
    some (.vFp (.misc (.smeZtOp (.predRctx .cosp (regField w 0)))))
  else if (w &&& 0xFFFFFFE0) = 0xD50B73E0 then
    some (.vFp (.misc (.smeZtOp (.predRctx .cpp (regField w 0)))))
  else if (w &&& 0xFFFFFFE0) = 0xD50B72E0 then
    some (.vFp (.misc (.smeZtOp (.trcit (regField w 0)))))
  else if (w &&& 0xFFF00000) = 0xD5700000 then
    if (w &&& 1) != 0 then none
    else
      match sysRegIdOfCode? (w &&& 0xFFBFFFFF) with
      | some id => some (.mrs (regField w 0) id true)
      | none => none
  else if (w &&& 0xFFF00000) = 0xD5500000 then
    if (w &&& 1) != 0 then none
    else
      match sysRegIdOfCode? ((w &&& 0xFFBFFFFF) ||| 0x00200000) with
      | some id => some (.msr id (regField w 0) true)
      | none => none
  else if (w &&& 0xFFF00000) = 0xD5300000 then
    match sysRegIdOfCode? w with
    | some id => some (.mrs (regField w 0) id)
    | none => none
  else if (w &&& 0xFFF00000) = 0xD5100000 then
    match sysRegIdOfCode? (w ||| 0x00200000) with
    | some .dbgdtrrxEl0 => some (.msr .dbgdtrtxEl0 (regField w 0))
    | some id => some (.msr id (regField w 0))
    | none => none
  else if (w &&& 0xFFF9FE00) = 0xD5087800 then
    match atOpOfWord? w with
    | some op => some (.vFp (.misc (.smeZtOp (.atOp op (regField w 0)))))
    | none => none
  else if (w &&& 0xFFF00000) = 0xD5400000 then
    decodeTlbip? w
  else if let some i := decodeTlbi? w then
    some i
  else if (w &&& 0xFFFFFFE0) = 0xD50B7420 then
    some (.vFp (.misc (.dcZva (regField w 0))))
  else if (w &&& 0xFFFFFFE0) = 0xD50B7460 then
    some (.vFp (.misc (.dcSetWay 14 (regField w 0))))
  else if (w &&& 0xFFFFFFE0) = 0xD50B7480 then
    some (.vFp (.misc (.dcSetWay 15 (regField w 0))))
  else if (w &&& 0xFFFFFFE0) = 0xD5087640 then
    some (.vFp (.misc (.dcSetWay 0 (regField w 0))))
  else if (w &&& 0xFFFFFFE0) = 0xD5087A40 then
    some (.vFp (.misc (.dcSetWay 1 (regField w 0))))
  else if (w &&& 0xFFFFFFE0) = 0xD5087E40 then
    some (.vFp (.misc (.dcSetWay 2 (regField w 0))))
  else if (w &&& 0xFFFFFFE0) = 0xD5087620 then
    some (.vFp (.misc (.dcSetWay 3 (regField w 0))))
  else if (w &&& 0xFFFFFFE0) = 0xD50B7A20 then
    some (.vFp (.misc (.dcSetWay 4 (regField w 0))))
  else if (w &&& 0xFFFFFFE0) = 0xD50B7B20 then
    some (.vFp (.misc (.dcSetWay 5 (regField w 0))))
  else if (w &&& 0xFFFFFFE0) = 0xD50B7E20 then
    some (.vFp (.misc (.dcSetWay 6 (regField w 0))))
  else if (w &&& 0xFFFFFFE0) = 0xD50B7E60 then
    some (.vFp (.misc (.dcSetWay 16 (regField w 0))))
  else if (w &&& 0xFFFFFFE0) = 0xD50B7EA0 then
    some (.vFp (.misc (.dcSetWay 17 (regField w 0))))
  else if (w &&& 0xFFFFFFE0) = 0xD50B7A60 then
    some (.vFp (.misc (.dcSetWay 18 (regField w 0))))
  else if (w &&& 0xFFFFFFE0) = 0xD50B7AA0 then
    some (.vFp (.misc (.dcSetWay 19 (regField w 0))))
  else if (w &&& 0xFFFFFFE0) = 0xD50B7C60 then
    some (.vFp (.misc (.dcSetWay 20 (regField w 0))))
  else if (w &&& 0xFFFFFFE0) = 0xD50B7CA0 then
    some (.vFp (.misc (.dcSetWay 21 (regField w 0))))
  else if (w &&& 0xFFFFFFE0) = 0xD50B7D60 then
    some (.vFp (.misc (.dcSetWay 22 (regField w 0))))
  else if (w &&& 0xFFFFFFE0) = 0xD50B7DA0 then
    some (.vFp (.misc (.dcSetWay 23 (regField w 0))))
  else if (w &&& 0xFFFFFFE0) = 0xD5087660 then
    some (.vFp (.misc (.dcSetWay 24 (regField w 0))))
  else if (w &&& 0xFFFFFFE0) = 0xD50876A0 then
    some (.vFp (.misc (.dcSetWay 25 (regField w 0))))
  else if (w &&& 0xFFFFFFE0) = 0xD5087680 then
    some (.vFp (.misc (.dcSetWay 26 (regField w 0))))
  else if (w &&& 0xFFFFFFE0) = 0xD50876C0 then
    some (.vFp (.misc (.dcSetWay 27 (regField w 0))))
  else if (w &&& 0xFFFFFFE0) = 0xD5087A80 then
    some (.vFp (.misc (.dcSetWay 28 (regField w 0))))
  else if (w &&& 0xFFFFFFE0) = 0xD5087AC0 then
    some (.vFp (.misc (.dcSetWay 29 (regField w 0))))
  else if (w &&& 0xFFFFFFE0) = 0xD5087E80 then
    some (.vFp (.misc (.dcSetWay 30 (regField w 0))))
  else if (w &&& 0xFFFFFFE0) = 0xD5087EC0 then
    some (.vFp (.misc (.dcSetWay 31 (regField w 0))))
  else if (w &&& 0xFFFFFFE0) = 0xD50B7C20 then
    some (.vFp (.misc (.dcSetWay 7 (regField w 0))))
  else if (w &&& 0xFFFFFFE0) = 0xD50B7D20 then
    some (.vFp (.misc (.dcSetWay 8 (regField w 0))))
  else if (w &&& 0xFFFFFFE0) = 0xD50B7520 then
    some (.vFp (.misc (.dcSetWay 9 (regField w 0))))
  else if w = 0xD508751F then
    some (.vFp (.misc (.dcSetWay 10 (x 31))))
  else if w = 0xD508711F then
    some (.vFp (.misc (.dcSetWay 11 (x 31))))
  else if (w &&& 0xFFFFFFE0) = 0xD5087F20 then
    some (.vFp (.misc (.dcSetWay 13 (regField w 0))))
  else if (w &&& 0xFFFFF8FF) = 0xD503407F then
    let start := ((w >>> 8) &&& (1 : UInt32)) != 0
    let sm := ((w >>> 9) &&& (1 : UInt32)) != 0
    let za := ((w >>> 10) &&& (1 : UInt32)) != 0
    some (.vFp (.misc (.smeControl start sm za)))
  else if w = 0xC00800FF then some (.vFp (.misc .smeZeroZa))
  else if w = 0xC0480001 then some (.vFp (.misc .smeZeroZt0))
  else if (w &&& 0xFFF00008) = 0xA1400000 then
    decodeSmeStrided? w false false false
  else if (w &&& 0xFFF00008) = 0xA1600000 then
    decodeSmeStrided? w true false false
  else if (w &&& 0xFFE00008) = 0xA1000000 then
    decodeSmeStrided? w false true false
  else if (w &&& 0xFFE00008) = 0xA1200000 then
    decodeSmeStrided? w true true false
  else if (w &&& 0xFFF00008) = 0xA1400008 then
    decodeSmeStrided? w false false true
  else if (w &&& 0xFFF00008) = 0xA1600008 then
    decodeSmeStrided? w true false true
  else if (w &&& 0xFFE00008) = 0xA1000008 then
    decodeSmeStrided? w false true true
  else if (w &&& 0xFFE00008) = 0xA1200008 then
    decodeSmeStrided? w true true true
  else if (w &&& 0xFF30F7E1) = 0xC120A300 then
    decodeSmeMultiVec? w false .add
  else if (w &&& 0xFF30F7E1) = 0xC120A000 then
    decodeSmeMultiVec? w false .smax
  else if (w &&& 0xFF30F7E1) = 0xC120A020 then
    decodeSmeMultiVec? w false .smin
  else if (w &&& 0xFF30F7E1) = 0xC120A001 then
    decodeSmeMultiVec? w false .umax
  else if (w &&& 0xFF30F7E1) = 0xC120A021 then
    decodeSmeMultiVec? w false .umin
  else if (w &&& 0xFF30F7E1) = 0xC120A400 then
    decodeSmeMultiVec? w false .sqdmulh
  else if (w &&& 0xFF30F7E1) = 0xC120A220 then
    decodeSmeMultiVec? w false .srshl
  else if (w &&& 0xFF30F7E1) = 0xC120A221 then
    decodeSmeMultiVec? w false .urshl
  else if (w &&& 0xFF30F7E1) = 0xC120A100 then
    decodeSmeMultiVec? w false .fmax
  else if (w &&& 0xFF30F7E1) = 0xC120A101 then
    decodeSmeMultiVec? w false .fmin
  else if (w &&& 0xFF30F7E1) = 0xC120A120 then
    decodeSmeMultiVec? w false .fmaxnm
  else if (w &&& 0xFF30F7E1) = 0xC120A121 then
    decodeSmeMultiVec? w false .fminnm
  else if (w &&& 0xFF30F7E1) = 0xC120A180 then
    decodeSmeMultiVec? w false .fscale
  else if (w &&& 0xFF21F7E1) = 0xC120B000 then
    decodeSmeMultiVec? w true .smax
  else if (w &&& 0xFF21F7E1) = 0xC120B020 then
    decodeSmeMultiVec? w true .smin
  else if (w &&& 0xFF21F7E1) = 0xC120B001 then
    decodeSmeMultiVec? w true .umax
  else if (w &&& 0xFF21F7E1) = 0xC120B021 then
    decodeSmeMultiVec? w true .umin
  else if (w &&& 0xFF21F7E1) = 0xC120B400 then
    decodeSmeMultiVec? w true .sqdmulh
  else if (w &&& 0xFF21F7E1) = 0xC120B220 then
    decodeSmeMultiVec? w true .srshl
  else if (w &&& 0xFF21F7E1) = 0xC120B221 then
    decodeSmeMultiVec? w true .urshl
  else if (w &&& 0xFF21F7E1) = 0xC120B100 then
    decodeSmeMultiVec? w true .fmax
  else if (w &&& 0xFF21F7E1) = 0xC120B101 then
    decodeSmeMultiVec? w true .fmin
  else if (w &&& 0xFF21F7E1) = 0xC120B120 then
    decodeSmeMultiVec? w true .fmaxnm
  else if (w &&& 0xFF21F7E1) = 0xC120B121 then
    decodeSmeMultiVec? w true .fminnm
  else if (w &&& 0xFF21F7E1) = 0xC120B180 then
    decodeSmeMultiVec? w true .fscale
  else if (w &&& 0xFF21FFE1) = 0xC120B140 then
    decodeSmeFamax? w .famax
  else if (w &&& 0xFF21FFE1) = 0xC120B141 then
    decodeSmeFamax? w .famin
  else if (w &&& 0xFF23FFE3) = 0xC120B940 then
    decodeSmeFamax? w .famax
  else if (w &&& 0xFF23FFE3) = 0xC120B941 then
    decodeSmeFamax? w .famin
  else if (w &&& 0xFF20FC21) = 0xC120E800 then
    decodeSmeMultiVecFmul? w false
  else if (w &&& 0xFF20FC21) = 0xC120E400 then
    decodeSmeMultiVecFmul? w true
  else if (w &&& 0xFF20F401) = 0xC120C000 then
    decodeSmeClamp? w .fclamp
  else if (w &&& 0xFF20F401) = 0xC120C400 then
    decodeSmeClamp? w .sclamp
  else if (w &&& 0xFF20F401) = 0xC120C401 then
    decodeSmeClamp? w .uclamp
  else if (w &&& 0xFFFFFC21) = 0xC121E000 then
    decodeSmeCvt? w .fcvtzs 2
  else if (w &&& 0xFFFFFC63) = 0xC131E000 then
    decodeSmeCvt? w .fcvtzs 4
  else if (w &&& 0xFFFFFC21) = 0xC121E020 then
    decodeSmeCvt? w .fcvtzu 2
  else if (w &&& 0xFFFFFC63) = 0xC131E020 then
    decodeSmeCvt? w .fcvtzu 4
  else if (w &&& 0xFFFFFC21) = 0xC122E000 then
    decodeSmeCvt? w .scvtf 2
  else if (w &&& 0xFFFFFC63) = 0xC132E000 then
    decodeSmeCvt? w .scvtf 4
  else if (w &&& 0xFFFFFC21) = 0xC122E020 then
    decodeSmeCvt? w .ucvtf 2
  else if (w &&& 0xFFFFFC63) = 0xC132E020 then
    decodeSmeCvt? w .ucvtf 4
  else if (w &&& 0xFFFFFC21) = 0xC1ACE000 then
    decodeSmeCvt? w .frinta 2
  else if (w &&& 0xFFFFFC63) = 0xC1BCE000 then
    decodeSmeCvt? w .frinta 4
  else if (w &&& 0xFFFFFC21) = 0xC1AAE000 then
    decodeSmeCvt? w .frintm 2
  else if (w &&& 0xFFFFFC63) = 0xC1BAE000 then
    decodeSmeCvt? w .frintm 4
  else if (w &&& 0xFFFFFC21) = 0xC1A8E000 then
    decodeSmeCvt? w .frintn 2
  else if (w &&& 0xFFFFFC63) = 0xC1B8E000 then
    decodeSmeCvt? w .frintn 4
  else if (w &&& 0xFFFFFC21) = 0xC1A9E000 then
    decodeSmeCvt? w .frintp 2
  else if (w &&& 0xFFFFFC63) = 0xC1B9E000 then
    decodeSmeCvt? w .frintp 4
  else if (w &&& 0xFF2FFC01) = 0xC125E000 then
    decodeSmeUnpk? w .sunpk
  else if (w &&& 0xFF2FFC01) = 0xC125E001 then
    decodeSmeUnpk? w .uunpk
  else if (w &&& 0xFF20FC00) = 0xC120D000 then
    decodeSmeZipUzp? w 2 false
  else if (w &&& 0xFFE0FC00) = 0xC120D400 then
    decodeSmeZipUzp? w 2 true
  else if (w &&& 0xFF3FFC61) = 0xC136E000 then
    decodeSmeZipUzp? w 4 false
  else if (w &&& 0xFFFFFC61) = 0xC137E000 then
    decodeSmeZipUzp? w 4 true
  else if (w &&& 0xFFB09C10) = 0xC1201810 then
    decodeSmeZaArith? w .zzv 2
  else if (w &&& 0xFFB09C10) = 0xC1301810 then
    decodeSmeZaArith? w .zzv 4
  else if (w &&& 0xFFA19C30) = 0xC1A01810 then
    decodeSmeZaArith? w .zzw 2
  else if (w &&& 0xFFA39C70) = 0xC1A11810 then
    decodeSmeZaArith? w .zzw 4
  else if (w &&& 0xFFBF9C30) = 0xC1A01C10 then
    decodeSmeZaArith? w .zw 2
  else if (w &&& 0xFFBF9C70) = 0xC1A11C10 then
    decodeSmeZaArith? w .zw 4
  else if (w &&& 0xFFB09C08) = 0xC1201400 then
    decodeSmeZaDot? w false .zzv 2
  else if (w &&& 0xFFB09C08) = 0xC1301400 then
    decodeSmeZaDot? w false .zzv 4
  else if (w &&& 0xFFA19C28) = 0xC1A01400 then
    decodeSmeZaDot? w false .zzw 2
  else if (w &&& 0xFFA39C68) = 0xC1A11400 then
    decodeSmeZaDot? w false .zzw 4
  else if (w &&& 0xFFF09C18) = 0xC1201418 then
    decodeSmeZaDot? w false .zzv 2
  else if (w &&& 0xFFF09C18) = 0xC1301418 then
    decodeSmeZaDot? w false .zzv 4
  else if (w &&& 0xFFF09C18) = 0xC1201408 then
    decodeSmeZaDot? w false .zzv 2
  else if (w &&& 0xFFF09C18) = 0xC1301408 then
    decodeSmeZaDot? w false .zzv 4
  else if (w &&& 0xFFE19C38) = 0xC1A01408 then
    decodeSmeZaDot? w false .zzw 2
  else if (w &&& 0xFFE39C78) = 0xC1A11408 then
    decodeSmeZaDot? w false .zzw 4
  else if (w &&& 0xFFF09C18) = 0xC1201010 then
    decodeSmeZaDot? w true .zzv 2
  else if (w &&& 0xFFF09C18) = 0xC1301010 then
    decodeSmeZaDot? w true .zzv 4
  else if (w &&& 0xFFE19C38) = 0xC1A01010 then
    decodeSmeZaDot? w true .zzw 2
  else if (w &&& 0xFFE39C78) = 0xC1A11010 then
    decodeSmeZaDot? w true .zzw 4
  else if (w &&& 0xFFB09C10) = 0xC1201800 then
    decodeSmeZaFma? w false false .zzv 2 3
  else if (w &&& 0xFFB09C10) = 0xC1301800 then
    decodeSmeZaFma? w false false .zzv 4 3
  else if (w &&& 0xFFA19C30) = 0xC1A01800 then
    decodeSmeZaFma? w false false .zzw 2 3
  else if (w &&& 0xFFA39C70) = 0xC1A11800 then
    decodeSmeZaFma? w false false .zzw 4 3
  else if (w &&& 0xFFF09C10) = 0xC1201C00 then
    decodeSmeZaFma? w false true .zzv 2 3
  else if (w &&& 0xFFF09C10) = 0xC1301C00 then
    decodeSmeZaFma? w false true .zzv 4 3
  else if (w &&& 0xFFE19C28) = 0xC1A01008 then
    decodeSmeZaFma? w false true .zzw 2 4
  else if (w &&& 0xFFE39C68) = 0xC1A11008 then
    decodeSmeZaFma? w false true .zzw 4 4
  else if (w &&& 0xFFF09C10) = 0xC1601C00 then
    decodeSmeZaFma? w true false .zzv 2 3
  else if (w &&& 0xFFF09C10) = 0xC1701C00 then
    decodeSmeZaFma? w true false .zzv 4 3
  else if (w &&& 0xFFE19C28) = 0xC1E01008 then
    decodeSmeZaFma? w true false .zzw 2 4
  else if (w &&& 0xFFE39C68) = 0xC1E11008 then
    decodeSmeZaFma? w true false .zzw 4 4
  else if (w &&& 0xFFBF9C38) = 0xC1A01C00 then
    decodeSmeZaFpArith? w false 2
  else if (w &&& 0xFFBF9C38) = 0xC1A01C08 then
    decodeSmeZaFpArith? w false 2
  else if (w &&& 0xFFBF9C78) = 0xC1A11C00 then
    decodeSmeZaFpArith? w false 4
  else if (w &&& 0xFFBF9C78) = 0xC1A11C08 then
    decodeSmeZaFpArith? w false 4
  else if (w &&& 0xFFFF9C38) = 0xC1E41C00 then
    decodeSmeZaFpArith? w true 2
  else if (w &&& 0xFFFF9C78) = 0xC1E51C00 then
    decodeSmeZaFpArith? w true 4
  else if (w &&& 0xFFFF9C38) = 0xC1E41C08 then
    decodeSmeZaFpArith? w true 2
  else if (w &&& 0xFFFF9C78) = 0xC1E51C08 then
    decodeSmeZaFpArith? w true 4
  else if (w &&& 0xFFF09020) = 0xC1101000 then
    decodeSmeZaFmaIdx? w false true 16 2
  else if (w &&& 0xFFF09060) = 0xC1109000 then
    decodeSmeZaFmaIdx? w false true 16 4
  else if (w &&& 0xFFF09020) = 0xC1101020 then
    decodeSmeZaFmaIdx? w true false 16 2
  else if (w &&& 0xFFF09060) = 0xC1109020 then
    decodeSmeZaFmaIdx? w true false 16 4
  else if (w &&& 0xFFF09028) = 0xC1500000 then
    decodeSmeZaFmaIdx? w false false 32 2
  else if (w &&& 0xFFF09068) = 0xC1508000 then
    decodeSmeZaFmaIdx? w false false 32 4
  else if (w &&& 0xFFF09828) = 0xC1D00000 then
    decodeSmeZaFmaIdx? w false false 64 2
  else if (w &&& 0xFFF09868) = 0xC1D08000 then
    decodeSmeZaFmaIdx? w false false 64 4
  else if (w &&& 0xFFF09C18) = 0xC1300C00 then
    decodeSmeZaFmlalF8? w .zzv 1
  else if (w &&& 0xFFF09C1C) = 0xC1200804 then
    decodeSmeZaFmlalF8? w .zzv 2
  else if (w &&& 0xFFF09C1C) = 0xC1300804 then
    decodeSmeZaFmlalF8? w .zzv 4
  else if (w &&& 0xFFE19C3C) = 0xC1A00820 then
    decodeSmeZaFmlalF8? w .zzw 2
  else if (w &&& 0xFFE39C7C) = 0xC1A10820 then
    decodeSmeZaFmlalF8? w .zzw 4
  else if (w &&& 0xFFF01010) = 0xC1C00000 then
    decodeSmeZaFmlalF8Idx? w 1
  else if (w &&& 0xFFF09030) = 0xC1901030 then
    decodeSmeZaFmlalF8Idx? w 2
  else if (w &&& 0xFFF09070) = 0xC1909020 then
    decodeSmeZaFmlalF8Idx? w 4
  else if (w &&& 0xFFF09C10) = 0xC1200C00 then
    decodeSmeZaFmlal? w .zzv 1
  else if (w &&& 0xFFF09C14) = 0xC1200800 then
    decodeSmeZaFmlal? w .zzv 2
  else if (w &&& 0xFFF09C14) = 0xC1300800 then
    decodeSmeZaFmlal? w .zzv 4
  else if (w &&& 0xFFE19C34) = 0xC1A00800 then
    decodeSmeZaFmlal? w .zzw 2
  else if (w &&& 0xFFE39C74) = 0xC1A10800 then
    decodeSmeZaFmlal? w .zzw 4
  else if (w &&& 0xFFF09C10) = 0xC1200C10 then
    decodeSmeZaFmlal? w .zzv 1 true
  else if (w &&& 0xFFF09C14) = 0xC1200810 then
    decodeSmeZaFmlal? w .zzv 2 true
  else if (w &&& 0xFFF09C14) = 0xC1300810 then
    decodeSmeZaFmlal? w .zzv 4 true
  else if (w &&& 0xFFE19C34) = 0xC1A00810 then
    decodeSmeZaFmlal? w .zzw 2 true
  else if (w &&& 0xFFE39C74) = 0xC1A10810 then
    decodeSmeZaFmlal? w .zzw 4 true
  else if (w &&& 0xFFF09C18) = 0xC1201000 then
    decodeSmeZaFdot? w .zzv 2
  else if (w &&& 0xFFF09C18) = 0xC1301000 then
    decodeSmeZaFdot? w .zzv 4
  else if (w &&& 0xFFE19C38) = 0xC1A01000 then
    decodeSmeZaFdot? w .zzw 2
  else if (w &&& 0xFFE39C78) = 0xC1A11000 then
    decodeSmeZaFdot? w .zzw 4
  else if (w &&& 0xFFF09C18) = 0xC1201008 then
    decodeSmeZaFp8Dot? w .zzv 16 2
  else if (w &&& 0xFFF09C18) = 0xC1301008 then
    decodeSmeZaFp8Dot? w .zzv 16 4
  else if (w &&& 0xFFF09C18) = 0xC1201018 then
    decodeSmeZaFp8Dot? w .zzv 32 2
  else if (w &&& 0xFFF09C18) = 0xC1301018 then
    decodeSmeZaFp8Dot? w .zzv 32 4
  else if (w &&& 0xFFE19C38) = 0xC1A01020 then
    decodeSmeZaFp8Dot? w .zzw 16 2
  else if (w &&& 0xFFE39C78) = 0xC1A11020 then
    decodeSmeZaFp8Dot? w .zzw 16 4
  else if (w &&& 0xFFE19C38) = 0xC1A01030 then
    decodeSmeZaFp8Dot? w .zzw 32 2
  else if (w &&& 0xFFE39C78) = 0xC1A11030 then
    decodeSmeZaFp8Dot? w .zzw 32 4
  else if (w &&& 0xFFF09038) = 0xC1501038 then
    decodeSmeZaDotIdx? w .sudot 2
  else if (w &&& 0xFFF09078) = 0xC1509038 then
    decodeSmeZaDotIdx? w .sudot 4
  else if (w &&& 0xFFF09038) = 0xC1501028 then
    decodeSmeZaDotIdx? w .usdot 2
  else if (w &&& 0xFFF09078) = 0xC1509028 then
    decodeSmeZaDotIdx? w .usdot 4
  else if (w &&& 0xFFF09030) = 0xC1D00020 then
    decodeSmeZaFp8DotIdx? w 16 2
  else if (w &&& 0xFFF09070) = 0xC1109040 then
    decodeSmeZaFp8DotIdx? w 16 4
  else if (w &&& 0xFFF09038) = 0xC1500038 then
    decodeSmeZaFp8DotIdx? w 32 2
  else if (w &&& 0xFFF09078) = 0xC1508008 then
    decodeSmeZaFp8DotIdx? w 32 4
  else if (w &&& 0xFFF09C1C) = 0xC1300400 then
    decodeSmeZaFmlall? w .zzv 1
  else if (w &&& 0xFFF09C1E) = 0xC1200002 then
    decodeSmeZaFmlall? w .zzv 2
  else if (w &&& 0xFFF09C1E) = 0xC1300002 then
    decodeSmeZaFmlall? w .zzv 4
  else if (w &&& 0xFFE19C3E) = 0xC1A00020 then
    decodeSmeZaFmlall? w .zzw 2
  else if (w &&& 0xFFE39C7E) = 0xC1A10020 then
    decodeSmeZaFmlall? w .zzw 4
  else if (w &&& 0xFFF0001C) = 0xC1400000 then
    decodeSmeZaFmlallIdx? w 1
  else if (w &&& 0xFFF09038) = 0xC1900020 then
    decodeSmeZaFmlallIdx? w 2
  else if (w &&& 0xFFF09078) = 0xC1108040 then
    decodeSmeZaFmlallIdx? w 4
  else if (w &&& 0xFFF01010) = 0xC1801000 then
    decodeSmeZaFmlalIdx? w 1
  else if (w &&& 0xFFF09030) = 0xC1901000 then
    decodeSmeZaFmlalIdx? w 2
  else if (w &&& 0xFFF09070) = 0xC1909000 then
    decodeSmeZaFmlalIdx? w 4
  else if (w &&& 0xFFF01010) = 0xC1801010 then
    decodeSmeZaFmlalIdx? w 1 true
  else if (w &&& 0xFFF09030) = 0xC1901010 then
    decodeSmeZaFmlalIdx? w 2 true
  else if (w &&& 0xFFF09070) = 0xC1909010 then
    decodeSmeZaFmlalIdx? w 4 true
  else if (w &&& 0xFFF09038) = 0xC1501008 then
    decodeSmeZaFdotIdx? w 2
  else if (w &&& 0xFFF09078) = 0xC1509008 then
    decodeSmeZaFdotIdx? w 4
  else if (w &&& 0xFFF09C1C) = 0xC1200404 then
    decodeSmeZaQuadMixed? w .zzv 1 .usmlal
  else if (w &&& 0xFFF09C1E) = 0xC1200004 then
    decodeSmeZaQuadMixed? w .zzv 2 .usmlal
  else if (w &&& 0xFFF09C1E) = 0xC1300004 then
    decodeSmeZaQuadMixed? w .zzv 4 .usmlal
  else if (w &&& 0xFFF09C1E) = 0xC1200014 then
    decodeSmeZaQuadMixed? w .zzv 2 .sumlal
  else if (w &&& 0xFFF09C1E) = 0xC1300014 then
    decodeSmeZaQuadMixed? w .zzv 4 .sumlal
  else if (w &&& 0xFFB09C04) = 0xC1200400 then
    decodeSmeZaQuad? w .zzv 1
  else if (w &&& 0xFFB09C06) = 0xC1200000 then
    decodeSmeZaQuad? w .zzv 2
  else if (w &&& 0xFFB09C06) = 0xC1300000 then
    decodeSmeZaQuad? w .zzv 4
  else if (w &&& 0xFFA19C26) = 0xC1A00000 then
    decodeSmeZaQuad? w .zzw 2
  else if (w &&& 0xFFA39C66) = 0xC1A10000 then
    decodeSmeZaQuad? w .zzw 4
  else if (w &&& 0xFFF0001C) = 0xC1000004 then
    decodeSmeZaQuadIdxMixed? w 1 .usmlal
  else if (w &&& 0xFFF09038) = 0xC1100020 then
    decodeSmeZaQuadIdxMixed? w 2 .usmlal
  else if (w &&& 0xFFF09078) = 0xC1108020 then
    decodeSmeZaQuadIdxMixed? w 4 .usmlal
  else if (w &&& 0xFFF0001C) = 0xC1000014 then
    decodeSmeZaQuadIdxMixed? w 1 .sumlal
  else if (w &&& 0xFFF09038) = 0xC1100030 then
    decodeSmeZaQuadIdxMixed? w 2 .sumlal
  else if (w &&& 0xFFF09078) = 0xC1108030 then
    decodeSmeZaQuadIdxMixed? w 4 .sumlal
  else if (w &&& 0xFFF00004) = 0xC1000000 then
    decodeSmeZaQuadIdx? w 32 1
  else if (w &&& 0xFFF01004) = 0xC1800000 then
    decodeSmeZaQuadIdx? w 64 1
  else if (w &&& 0xFFF09020) = 0xC1100000 then
    decodeSmeZaQuadIdx? w 32 2
  else if (w &&& 0xFFF09820) = 0xC1900000 then
    decodeSmeZaQuadIdx? w 64 2
  else if (w &&& 0xFFF09060) = 0xC1108000 then
    decodeSmeZaQuadIdx? w 32 4
  else if (w &&& 0xFFF09860) = 0xC1908000 then
    decodeSmeZaQuadIdx? w 64 4
  else if (w &&& 0xFFF09C00) = 0xC1600C00 then
    decodeSmeZaWide? w .zzv 1
  else if (w &&& 0xFFF09C04) = 0xC1600800 then
    decodeSmeZaWide? w .zzv 2
  else if (w &&& 0xFFF09C04) = 0xC1700800 then
    decodeSmeZaWide? w .zzv 4
  else if (w &&& 0xFFE19C24) = 0xC1E00800 then
    decodeSmeZaWide? w .zzw 2
  else if (w &&& 0xFFE39C64) = 0xC1E10800 then
    decodeSmeZaWide? w .zzw 4
  else if (w &&& 0xFF21E021) = 0xC1208000 then
    some (.vFp (.misc (.sveSel (.multi
      (sveElemBitsOf (field w 22 2)) 2 (8 + field w 10 3)
      (x ((field w 1 4).toNat * 2))
      (x ((field w 6 4).toNat * 2))
      (x ((field w 17 4).toNat * 2))))))
  else if (w &&& 0xFF23E063) = 0xC1218000 then
    some (.vFp (.misc (.sveSel (.multi
      (sveElemBitsOf (field w 22 2)) 4 (8 + field w 10 3)
      (x ((field w 2 3).toNat * 4))
      (x ((field w 7 3).toNat * 4))
      (x ((field w 18 3).toNat * 4))))))
  else if (w &&& 0xFFFFCFE0) = 0xC04F03E0 then
    some (.vFp (.misc (.smeZtOp (.movVector (field w 12 2) (regField w 0)))))
  else if (w &&& 0xFFFF8FE0) = 0xC04E03E0 then
    some (.vFp (.misc (.smeZtOp (.movToTable (field w 12 3) (regField w 0)))))
  else if (w &&& 0xFFFF8FE0) = 0xC04C03E0 then
    some (.vFp (.misc (.smeZtOp (.movFromTable (field w 12 3) (regField w 0)))))
  else if (w &&& 0xFF3FFA00) = 0x25208200 then
    some (.vFp (.misc (.svePredCount (.cntpCounter
      (sveElemBitsOf (field w 22 2)) (regField w 0)
      (field w 5 4) (if ((w >>> 10) &&& (1 : UInt32)) != 0 then 4 else 2)))))
  else if (w &&& 0xFF3FFE10) = 0x25207410 then
    some (.vFp (.misc (.svePredCount (.pext
      (sveElemBitsOf (field w 22 2)) (field w 0 4)
      (8 + field w 5 3) (field w 8 1) true))))
  else if (w &&& 0xFF3FFC10) = 0x25207010 then
    some (.vFp (.misc (.svePredCount (.pext
      (sveElemBitsOf (field w 22 2)) (field w 0 4)
      (8 + field w 5 3) (field w 8 2) false))))
  else if (w &&& 0xFF20D010) = 0x25204010 then
    let unsigned := ((w >>> 11) &&& (1 : UInt32)) != 0
    let lowToHigh := ((w >>> 10) &&& (1 : UInt32)) != 0
    let orEqual := ((w >>> 3) &&& (1 : UInt32)) != 0
    let width : UInt32 := if ((w >>> 13) &&& (1 : UInt32)) != 0 then 4 else 2
    some (.vFp (.misc (.svePredCount (.whileCounter (!unsigned) orEqual lowToHigh
      (sveElemBitsOf (field w 22 2)) width
      (8 + field w 0 3) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFFF0C00) = 0xC0CC0000 then
    let imm := field w 14 2
    some (.vFp (.misc (.smeLuti false
      (if field w 12 2 == 0 then 8 else if field w 12 2 == 1 then 16 else 32)
      1 imm (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFE4C00) = 0xC08C4000 then
    let imm := field w 15 2
    some (.vFp (.misc (.smeLuti false
      (if field w 12 2 == 0 then 8 else if field w 12 2 == 1 then 16 else 32)
      2 imm (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFCCC00) = 0xC08C8000 then
    let imm := field w 16 2
    some (.vFp (.misc (.smeLuti false
      (if field w 12 2 == 0 then 8 else if field w 12 2 == 1 then 16 else 32)
      4 imm (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFF0C00) = 0xC0CA0000 then
    let imm := field w 14 2
    some (.vFp (.misc (.smeLuti true
      (if field w 12 2 == 0 then 8 else if field w 12 2 == 1 then 16 else 32)
      1 imm (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFE4C00) = 0xC08A4000 then
    let imm := field w 15 2
    some (.vFp (.misc (.smeLuti true
      (if field w 12 2 == 0 then 8 else if field w 12 2 == 1 then 16 else 32)
      2 imm (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFEDC00) = 0xC08A9000 then
    let imm := field w 16 1
    some (.vFp (.misc (.smeLuti true
      (if field w 12 2 == 0 then 8 else if field w 12 2 == 1 then 16 else 32)
      4 imm (regField w 0) (regField w 5))))
  else if (w &&& 0xFFE0001C) = 0x80800008 then
    some (.vFp (.misc (.smeZtOp (.bmop false (field w 0 2)
      (field w 10 3) (field w 13 3) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0001C) = 0x80800018 then
    some (.vFp (.misc (.smeZtOp (.bmop true (field w 0 2)
      (field w 10 3) (field w 13 3) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE00000) = 0x80800000 then
    let isSub := ((w >>> 4) &&& (1 : UInt32)) != 0
    some (.vFp (.misc (.smeFpMopa isSub (field w 0 2) (field w 10 3)
      (field w 13 3) (regField w 5) (regField w 16))))
  else if (w &&& 0xFFE00000) = 0x81800000 then
    let isSub := ((w >>> 4) &&& (1 : UInt32)) != 0
    some (.vFp (.misc (.smeBfMopa isSub (field w 0 2) (field w 10 3)
      (field w 13 3) (regField w 5) (regField w 16))))
  else if (w &&& 0xFEC00004) = 0xA0800000 then
    let signed1 := ((w >>> 24) &&& (1 : UInt32)) == 0
    let signed2 := ((w >>> 21) &&& (1 : UInt32)) == 0
    let isSub := ((w >>> 4) &&& (1 : UInt32)) != 0
    let srcBits : UInt32 := if ((w >>> 3) &&& (1 : UInt32)) != 0 then 16 else 8
    some (.vFp (.misc (.smeMopa signed1 signed2 isSub srcBits 32 (field w 0 2)
      (field w 10 3) (field w 13 3) (regField w 5) (regField w 16))))
  else if (w &&& 0xFEC00008) = 0xA0C00000 then
    let signed1 := ((w >>> 24) &&& (1 : UInt32)) == 0
    let signed2 := ((w >>> 21) &&& (1 : UInt32)) == 0
    let isSub := ((w >>> 4) &&& (1 : UInt32)) != 0
    some (.vFp (.misc (.smeMopa signed1 signed2 isSub 16 64 (field w 0 3)
      (field w 10 3) (field w 13 3) (regField w 5) (regField w 16))))
  else if (w &&& 0xFFE1FC2C) = 0x80008000 then
    decodeSmeMop4? w false false false 32
  else if (w &&& 0xFFE1FC2C) = 0x80008008 then
    decodeSmeMop4? w false false true 32
  else if (w &&& 0xFFE1FC28) = 0xA0C00008 then
    decodeSmeMop4? w false false false 64
  else if (w &&& 0xFFE1FC2C) = 0x81208000 then
    decodeSmeMop4? w true true false 32
  else if (w &&& 0xFFE1FC2C) = 0x81008008 then
    decodeSmeMop4? w true true true 32
  else if (w &&& 0xFFE1FC28) = 0xA1E00008 then
    decodeSmeMop4? w true true false 64
  else if (w &&& 0xFFE1FC2C) = 0x80208000 then
    decodeSmeMop4? w false true false 32
  else if (w &&& 0xFFE1FC28) = 0xA0E00008 then
    decodeSmeMop4? w false true false 64
  else if (w &&& 0xFFE1FC2C) = 0x81008000 then
    decodeSmeMop4? w true false false 32
  else if (w &&& 0xFFE1FC28) = 0xA1C00008 then
    decodeSmeMop4? w true false false 64
  else if (w &&& 0xFFE0E00C) = 0x80408000 then
    decodeSmeStmopa? w .stmopa false
  else if (w &&& 0xFFE0E00C) = 0x80408008 then
    decodeSmeStmopa? w .stmopa true
  else if (w &&& 0xFFE0E00C) = 0x81608000 then
    decodeSmeStmopa? w .utmopa false
  else if (w &&& 0xFFE0E00C) = 0x81408008 then
    decodeSmeStmopa? w .utmopa true
  else if (w &&& 0xFFE0E00C) = 0x80608000 then
    decodeSmeStmopa? w .sutmopa false
  else if (w &&& 0xFFE0E00C) = 0x81408000 then
    decodeSmeStmopa? w .ustmopa false
  else if (w &&& 0xFFE0E00E) = 0x81400008 then
    decodeSmeTmopFp? w .ftmopaH
  else if (w &&& 0xFFE0E00C) = 0x80400000 then
    decodeSmeTmopFp? w .ftmopaS
  else if (w &&& 0xFFE0E00E) = 0x81600008 then
    decodeSmeTmopFp? w .bftmopaH
  else if (w &&& 0xFFE0E00C) = 0x81600000 then
    decodeSmeTmopFp? w .ftmopaW
  else if (w &&& 0xFFE0E00C) = 0x81400000 then
    decodeSmeTmopFp? w .bftmopaW
  else if (w &&& 0xFFE1FC2E) = 0x81000008 then
    decodeSmeFpMop4? w false false 16 16
  else if (w &&& 0xFFE1FC2E) = 0x81200008 then
    decodeSmeFpMop4? w true false 16 16
  else if (w &&& 0xFFE1FC2C) = 0x80000000 then
    decodeSmeFpMop4? w false false 32 32
  else if (w &&& 0xFFE1FC28) = 0x80C00008 then
    decodeSmeFpMop4? w false false 64 64
  else if (w &&& 0xFFE1FC2C) = 0x81200000 then
    decodeSmeFpMop4? w false true 16 32
  else if (w &&& 0xFFE1FC2C) = 0x81000000 then
    decodeSmeFpMop4? w true true 16 32
  else if (w &&& 0xFFE1FC3E) = 0x80200008 then
    decodeSmeFp8Mop4? w 16
  else if (w &&& 0xFFE1FC3C) = 0x80200000 then
    decodeSmeFp8Mop4? w 32
  else if (w &&& 0xFFE0E00E) = 0x80600008 then
    decodeSmeFp8Tmop? w 16
  else if (w &&& 0xFFE0E00C) = 0x80600000 then
    decodeSmeFp8Tmop? w 32
  else if (w &&& 0xFFE0001E) = 0x80A00008 then
    decodeSmeFp8Mopa? w 16
  else if (w &&& 0xFFE0001C) = 0x80A00000 then
    decodeSmeFp8Mopa? w 32
  else if (w &&& 0xFFF09078) = 0xC1508020 then
    decodeSmeVdot? w .svdot32
  else if (w &&& 0xFFF09078) = 0xC1508030 then
    decodeSmeVdot? w .uvdot32
  else if (w &&& 0xFFF09078) = 0xC1508028 then
    decodeSmeVdot? w .usvdot32
  else if (w &&& 0xFFF09078) = 0xC1508038 then
    decodeSmeVdot? w .suvdot32
  else if (w &&& 0xFFF09878) = 0xC1D08808 then
    decodeSmeVdot? w .svdot64
  else if (w &&& 0xFFF09878) = 0xC1D08818 then
    decodeSmeVdot? w .uvdot64
  else if (w &&& 0xFFF09038) = 0xC1500020 then
    decodeSmeVdot? w .svdot2
  else if (w &&& 0xFFF09038) = 0xC1500030 then
    decodeSmeVdot? w .uvdot2
  else if (w &&& 0xFFF09038) = 0xC1500018 then
    decodeSmeVdot? w .bfvdot
  else if (w &&& 0xFFF09030) = 0xC1D01020 then
    decodeSmeFvdot? w .f16
  else if (w &&& 0xFFF09830) = 0xC1D00800 then
    decodeSmeFvdot? w .b32
  else if (w &&& 0xFFF09830) = 0xC1D00810 then
    decodeSmeFvdot? w .t32
  else if (w &&& 0xFFF09038) = 0xC1500008 then
    decodeSmeFvdot? w .f16f32
  else if (w &&& 0xFFFFFC20) = 0xC124E000 then
    decodeSmeFp8Cvt2? w .fcvt16
  else if (w &&& 0xFFFFFC20) = 0xC164E000 then
    decodeSmeFp8Cvt2? w .bfcvt16
  else if (w &&& 0xFFFFFC60) = 0xC134E000 then
    decodeSmeFp8Cvt4? w .fcvt32
  else if (w &&& 0xFFFFFC60) = 0xC134E020 then
    decodeSmeFp8Cvt4? w .fcvtn32
  else if (w &&& 0xFFFFFC00) = 0xC126E000 then
    decodeSmeFp8Widen? w (if (w &&& (1 : UInt32)) != 0 then .f1cvtl else .f1cvt)
  else if (w &&& 0xFFFFFC00) = 0xC1A6E000 then
    decodeSmeFp8Widen? w (if (w &&& (1 : UInt32)) != 0 then .f2cvtl else .f2cvt)
  else if (w &&& 0xFFFFFC00) = 0xC166E000 then
    decodeSmeFp8Widen? w (if (w &&& (1 : UInt32)) != 0 then .bf1cvtl else .bf1cvt)
  else if (w &&& 0xFFFFFC00) = 0xC1E6E000 then
    decodeSmeFp8Widen? w (if (w &&& (1 : UInt32)) != 0 then .bf2cvtl else .bf2cvt)
  else if (w &&& 0xFFFFFC00) = 0xC1A0E000 then
    decodeSmeFpCvtWiden? w (if (w &&& (1 : UInt32)) != 0 then .fcvtl else .fcvt)
  else if (w &&& 0xFFFFFC20) = 0xC120E020 then
    decodeSmeFpCvtNarrow? w .fcvtn
  else if (w &&& 0xFFFFFC20) = 0xC160E000 then
    decodeSmeFpCvtNarrow? w .bfcvt
  else if (w &&& 0xFFFFFC20) = 0xC160E020 then
    decodeSmeFpCvtNarrow? w .bfcvtn
  else if (w &&& 0xFFFFFC20) = 0xC123E000 then
    decodeSmeSatNarrow2? w .sqcvt
  else if (w &&& 0xFFFFFC20) = 0xC163E000 then
    decodeSmeSatNarrow2? w .sqcvtu
  else if (w &&& 0xFFFFFC20) = 0xC123E020 then
    decodeSmeSatNarrow2? w .uqcvt
  else if (w &&& 0xFF7FFC60) = 0xC133E000 then
    decodeSmeSatNarrow4? w .sqcvt
  else if (w &&& 0xFF7FFC60) = 0xC133E040 then
    decodeSmeSatNarrow4? w .sqcvtn
  else if (w &&& 0xFF7FFC60) = 0xC173E000 then
    decodeSmeSatNarrow4? w .sqcvtu
  else if (w &&& 0xFF7FFC60) = 0xC173E040 then
    decodeSmeSatNarrow4? w .sqcvtun
  else if (w &&& 0xFF7FFC60) = 0xC133E020 then
    decodeSmeSatNarrow4? w .uqcvt
  else if (w &&& 0xFF7FFC60) = 0xC133E060 then
    decodeSmeSatNarrow4? w .uqcvtn
  else if (w &&& 0xFFF0FC20) = 0xC1E0D400 then
    decodeSmeSatShiftNarrow2? w .sqrshr
  else if (w &&& 0xFFF0FC20) = 0xC1F0D400 then
    decodeSmeSatShiftNarrow2? w .sqrshru
  else if (w &&& 0xFFF0FC20) = 0xC1E0D420 then
    decodeSmeSatShiftNarrow2? w .uqrshr
  else if (w &&& 0xFF20FC60) = 0xC120D800 then
    decodeSmeSatShiftNarrow4? w .sqrshr
  else if (w &&& 0xFF20FC60) = 0xC120DC00 then
    decodeSmeSatShiftNarrow4? w .sqrshrn
  else if (w &&& 0xFF20FC60) = 0xC120D840 then
    decodeSmeSatShiftNarrow4? w .sqrshru
  else if (w &&& 0xFF20FC60) = 0xC120DC40 then
    decodeSmeSatShiftNarrow4? w .sqrshrun
  else if (w &&& 0xFF20FC60) = 0xC120D820 then
    decodeSmeSatShiftNarrow4? w .uqrshr
  else if (w &&& 0xFF20FC60) = 0xC120DC20 then
    decodeSmeSatShiftNarrow4? w .uqrshrn
  else if (w &&& 0xFFFE0000) = 0xC0900000 then
    let vertical := ((w >>> 16) &&& (1 : UInt32)) != 0
    some (.vFp (.misc (.smeAddZa vertical (field w 0 2)
      (field w 10 3) (field w 13 3) (regField w 5))))
  else if (w &&& 0xFF1FFC1F) = 0xE11F8000 then
    let isLoad := ((w >>> 21) &&& (1 : UInt32)) == 0
    if isLoad then
      some (.vFp (.misc (.smeZtOp (.loadMem (regField w 5)))))
    else
      some (.vFp (.misc (.smeZtOp (.storeMem (regField w 5)))))
  else if (w &&& 0xFE00E000) = 0xA4006000 then
    match sveFaultLoadKind? (field w 21 4) with
    | none => none
    | some (signed, srcBits, bits) =>
        let off := field w 16 5
        let isReg := off != 31
        let rm := if isReg then regField w 16 else x 0
        some (.vFp (.misc (.sveFaultLoad false signed srcBits bits
          (field w 10 3) (regField w 0) (regField w 5) isReg rm 0)))
  else if (w &&& 0xFE10E000) = 0xA410A000 then
    match sveFaultLoadKind? (field w 21 4) with
    | none => none
    | some (signed, srcBits, bits) =>
        let imm4 := field w 16 4
        some (.vFp (.misc (.sveFaultLoad true signed srcBits bits
          (field w 10 3) (regField w 0) (regField w 5) false (x 0) imm4)))
  else if (w &&& 0xFE000000) = 0xA4000000 &&
      isSveLoadExtendOpcode (field w 21 4) &&
      (field w 13 3 == 5 || field w 13 3 == 2) then
    decodeSveLoadExtend? w
  else if (w &&& 0xFE000000) = 0xE4000000 &&
      isSveStoreExtendOpcode (field w 21 4) &&
      ((field w 13 3 == 7 && field w 20 1 == 0) || field w 13 3 == 2) then
    decodeSveStoreExtend? w
  else if w = 0xD69F03E0 then some .eret
  else if w = 0x252C9000 then
    some (.vFp (.misc .sveSetffr))
  else if (w &&& 0xFFFFFE1F) = 0x25289000 then
    some (.vFp (.misc (.sveWrffr (field w 5 4))))
  else if (w &&& 0xFFFFFFE0) = 0x2519F000 then
    some (.vFp (.misc (.sveRdffr (field w 0 4) 0 false)))
  else if (w &&& 0xFFFFFE00) = 0x2518F000 then
    some (.vFp (.misc (.sveRdffr (field w 0 4) (field w 5 4) true)))
  else if (w &&& 0xFFFFFE00) = 0x2558F000 then
    some (.vFp (.misc (.smeZtOp (.sveRdffrs
      (field w 0 4) (field w 5 4)))))
  else if (w &&& 0xFFFEFE10) = 0x05304000 then
    let hi := ((w >>> 16) &&& (1 : UInt32)) != 0
    some (.vFp (.misc (.smeZtOp (.svePredUnpk hi
      (field w 0 4) (field w 5 4)))))
  else if (w &&& 0xFFFFFFF0) = 0x2518E400 then
    some (.vFp (.misc (.svePfalse (field w 0 4))))
  else if (w &&& 0xFF3EE000) = 0x040C0000 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    let unsigned := ((w >>> 16) &&& 1) != 0
    some (.vFp (.misc (.sveAbd unsigned bits (field w 10 3)
      (regField w 0) (regField w 5))))
  else if (w &&& 0xFFE0FC00) = 0x04206400 then
    some (.vFp (.misc (.svePmul (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFFE0FC00) = 0x05203000 then
    some (.vFp (.misc (.sveTbl 1 (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFFE0FC00) = 0x05202800 then
    some (.vFp (.misc (.sveTbl 2 (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFF20FC00) = 0x05202C00 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    some (.vFp (.misc (.sveTbx bits
      (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFF20E000) = 0x44008000 then
    let op := field w 16 5
    if op == 2 || op == 3 then
      let sz := field w 22 2
      let bits : UInt32 :=
        if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
      some (.vFp (.misc (.sveRshl (op == 3) bits (field w 10 3)
        (regField w 0) (regField w 5))))
    else if op == 8 || op == 9 then
      let sz := field w 22 2
      let bits : UInt32 :=
        if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
      some (.vFp (.misc (.sveQshl (op == 9) bits (field w 10 3)
        (regField w 0) (regField w 5))))
    else if op == 10 || op == 11 then
      let sz := field w 22 2
      let bits : UInt32 :=
        if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
      some (.vFp (.misc (.sveQrshl (op == 11) bits (field w 10 3)
        (regField w 0) (regField w 5))))
    else if op == 6 || op == 7 then
      let sz := field w 22 2
      let bits : UInt32 :=
        if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
      some (.vFp (.misc (.smeZtOp (.sveRshlRev (op == 7) bits
        (field w 10 3) (regField w 0) (regField w 5)))))
    else if op == 12 || op == 13 then
      let sz := field w 22 2
      let bits : UInt32 :=
        if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
      some (.vFp (.misc (.smeZtOp (.sveQshlRev (op == 13) bits
        (field w 10 3) (regField w 0) (regField w 5)))))
    else if op == 14 || op == 15 then
      let sz := field w 22 2
      let bits : UInt32 :=
        if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
      some (.vFp (.misc (.smeZtOp (.sveQrshlRev (op == 15) bits
        (field w 10 3) (regField w 0) (regField w 5)))))
    else if op == 0x1C || op == 0x1D then
      let sz := field w 22 2
      let bits : UInt32 :=
        if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
      some (.vFp (.misc (.sveSatAcc (op == 0x1D) bits (field w 10 3)
        (regField w 0) (regField w 5))))
    else if op == 16 || op == 17 || op == 20 || op == 21 then
      let sz := field w 22 2
      let bits : UInt32 :=
        if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
      let unsigned := (op &&& 1) != 0
      let round := ((op >>> 2) &&& 1) != 0
      some (.vFp (.misc (.sveHadd (!unsigned) round bits (field w 10 3)
        (regField w 0) (regField w 5))))
    else if op == 18 || op == 19 || op == 22 || op == 23 then
      let sz := field w 22 2
      let bits : UInt32 :=
        if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
      let unsigned := (op &&& 1) != 0
      let reversed := ((op >>> 2) &&& 1) != 0
      some (.vFp (.misc (.sveHsub (!unsigned) reversed bits (field w 10 3)
        (regField w 0) (regField w 5))))
    else none
  else if (w &&& 0xFF38C000) = 0x05104000 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    let shift8 := ((w >>> 13) &&& 1) != 0
    let pg := field w 16 3
    let imm8 := field w 5 8
    let zd := regField w 0
    if bits == 8 && shift8 then none
    else some (.vFp (.misc (.sveMovPredImm bits zd imm8 shift8 pg)))
  else if (w &&& 0xFF3FE000) = 0x0528A000 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    some (.vFp (.misc (.sveMovPredGpr bits (regField w 0) (regField w 5)
      (field w 10 3))))
  else if (w &&& 0xFF80E000) = 0x85004000 then
    some (.vFp (.misc (.sveGather false 32 (((w >>> 22) &&& 1) != 0)
      (((w >>> 21) &&& 1) != 0) (field w 10 3) (regField w 0)
      (regField w 5) (regField w 16))))
  else if (w &&& 0xFFC0A000) = 0xE5408000 then
    some (.vFp (.misc (.sveGather true 32 (((w >>> 14) &&& 1) != 0)
      (((w >>> 21) &&& 1) != 0) (field w 10 3) (regField w 0)
      (regField w 5) (regField w 16))))
  else if (w &&& 0xFFC0E000) = 0xC5C0C000 then
    some (.vFp (.misc (.sveGather false 64 false
      (((w >>> 21) &&& 1) != 0) (field w 10 3) (regField w 0)
      (regField w 5) (regField w 16))))
  else if (w &&& 0xFFC0E000) = 0xE580A000 then
    some (.vFp (.misc (.sveGather true 64 false
      (((w >>> 21) &&& 1) != 0) (field w 10 3) (regField w 0)
      (regField w 5) (regField w 16))))
  else if (w &&& 0xFF20E000) = 0x04008000 then
    let op := field w 16 5
    if op == 0 || op == 1 || op == 3 || op == 6 || op == 7 || op == 15 then
      let sizeAmt? : Option (UInt32 × UInt32) :=
        if ((w >>> 23) &&& (1 : UInt32)) != 0 then
          some (64, ((w >>> 5) &&& (0x1F : UInt32)) |||
            (((w >>> 22) &&& (1 : UInt32)) <<< 5))
        else if ((w >>> 22) &&& (1 : UInt32)) != 0 then
          some (32, (w >>> 5) &&& (0x1F : UInt32))
        else if ((w >>> 9) &&& (1 : UInt32)) != 0 then
          some (16, (w >>> 5) &&& (0xF : UInt32))
        else if ((w >>> 8) &&& (1 : UInt32)) != 0 then
          some (8, (w >>> 5) &&& (7 : UInt32))
        else none
      match sizeAmt? with
      | none => none
      | some (bits, amount) =>
          let kind? : Option SveImmShiftKind :=
            if op == 0 then some .asr
            else if op == 1 then some .lsr
            else if op == 3 then some .lsl
            else if op == 6 then some .sqshl
            else if op == 7 then some .uqshl
            else if op == 15 then some .sqshlu
            else none
          match kind? with
          | none => none
          | some kind =>
              let finalAmount : UInt32 :=
                match kind with
                | .lsr | .asr => bits - amount
                | _ => amount
              some (.vFp (.misc (.svePredShift kind bits (field w 10 3)
                (regField w 0) finalAmount)))
    else if op == 0x0C || op == 0x0D then
      let szField := field w 22 2
      let decoded? : Option (UInt32 × UInt32) :=
        if szField == 0 then
          let flag16 := ((w >>> 9) &&& (1 : UInt32)) != 0
          let enc : UInt32 := (w >>> 5) &&& (0xF : UInt32)
          let amt : UInt32 := (16 : UInt32) - enc
          if flag16 then some (16, amt) else some (8, amt)
        else if szField == 1 then
          let enc : UInt32 := (w >>> 5) &&& (0x1F : UInt32)
          some (32, (32 : UInt32) - enc)
        else
          let enc : UInt32 := ((w >>> 5) &&& (0x1F : UInt32)) |||
            (((w >>> 22) &&& (1 : UInt32)) <<< 5)
          some (64, (64 : UInt32) - enc)
      match decoded? with
      | none => none
      | some (bits, amount) =>
          some (.vFp (.misc (.sveRoundShift (op == 0x0D) bits
            (field w 10 3) (regField w 0) amount)))
    else
      let sz := field w 22 2
      let bits : UInt32 :=
        if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
      let kind? : Option SveShiftKind :=
        if op == 0x10 then some .asr
        else if op == 0x11 then some .lsr
        else if op == 0x13 then some .lsl
        else none
      let revKind? : Option SveShiftKind :=
        if op == 0x14 then some .asr
        else if op == 0x15 then some .lsr
        else if op == 0x17 then some .lsl
        else none
      match kind? with
      | some kind =>
          some (.vFp (.misc (.sveVarShift kind bits (field w 10 3)
            (regField w 0) (regField w 5))))
      | none =>
          match revKind? with
          | some kind =>
              some (.vFp (.misc (.smeZtOp (.sveVarShiftRev kind bits
                (field w 10 3) (regField w 0) (regField w 5)))))
          | none => none
  else if (w &&& 0xFFFC0000) = 0x05C00000 then
    let n := field w 17 1
    let immr := field w 11 6
    let imms := field w 5 6
    if (bitMaskImm? n immr imms).isSome then
      some (.vFp (.misc (.sveDupM n immr imms (regField w 0))))
    else none
  else if (w &&& 0xFF20E000) = 0x0400A000 then
    let op := field w 16 5
    let sz := field w 22 2
    if op == 16 || op == 17 || op == 18 || op == 19 || op == 20 || op == 21 then
      let srcBits : UInt32 :=
        if op <= 17 then 8 else if op <= 19 then 16 else 32
      let bits : UInt32 :=
        if sz == 0 then 0 else if sz == 1 then 16 else if sz == 2 then 32 else 64
      if srcBits < bits then
        let unsigned := (op &&& 1) != 0
        some (.vFp (.misc (.sveExtend unsigned srcBits bits (field w 10 3)
          (regField w 0) (regField w 5))))
      else none
    else if (op == 0x1C || op == 0x1D) && sz >= 1 then
      let kind : VecFpUnaryKind := if op == 0x1C then .fabs else .fneg
      let vs : VecSize := if sz == 1 then .h8 else if sz == 3 then .d2 else .s4
      some (.vFp (.misc (.sveFpUnary kind vs (field w 10 3)
        (regField w 0) (regField w 5))))
    else
      let kind? : Option SveUnaryKind :=
        if op == 0x16 then some .sabs
        else if op == 0x17 then some .sneg
        else if op == 0x18 then some .scls
        else if op == 0x19 then some .sclz
        else if op == 0x1A then some .scnt
        else if op == 0x1E then some .snot
        else none
      match kind? with
      | some kind =>
          some (.vFp (.misc (.sveUnaryInt kind (sveElemBitsOf sz)
            (field w 10 3) (regField w 0) (regField w 5))))
      | none => none
  else if (w &&& 0xFF3FE000) = 0x650DA000 then
    let sz := field w 22 2
    if sz < 1 then none
    else
      let vs : VecSize := if sz == 1 then .h8 else if sz == 3 then .d2 else .s4
      some (.vFp (.misc (.sveFpUnary .fsqrt vs (field w 10 3)
        (regField w 0) (regField w 5))))
  else if (w &&& 0xFF3FE000) = 0x650CA000 then
    let sz := field w 22 2
    if sz < 1 then none
    else
      let vs : VecSize := if sz == 1 then .h8 else if sz == 3 then .d2 else .s4
      some (.vFp (.misc (.sveFrecpx .frecpx vs (field w 10 3)
        (regField w 0) (regField w 5))))
  else if (w &&& 0xFF3FFC00) = 0x650E3000 ||
      (w &&& 0xFF3FFC00) = 0x650F3000 then
    let sz := field w 22 2
    if sz < 1 then none
    else
      let vs : VecSize := if sz == 1 then .h8 else if sz == 3 then .d2 else .s4
      let kind : SveFrecpKind :=
        if (w &&& 0xFF3FFC00) == 0x650F3000 then .frsqrte else .frecpe
      some (.vFp (.misc (.sveFrecpx kind vs 0
        (regField w 0) (regField w 5))))
  else if (w &&& 0xFF20FC00) = 0x65000C00 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let bits : UInt32 := if sz == 1 then 16 else if sz == 2 then 32 else 64
      some (.vFp (.misc (.sveTrig bits (.ftsmul (regField w 0) (regField w 5)
        (regField w 16)))))
  else if (w &&& 0xFF20FC00) = 0x0420B000 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let bits : UInt32 := if sz == 1 then 16 else if sz == 2 then 32 else 64
      some (.vFp (.misc (.sveTrig bits (.ftssel (regField w 0) (regField w 5)
        (regField w 16)))))
  else if (w &&& 0xFF38FC00) = 0x65108000 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let bits : UInt32 := if sz == 1 then 16 else if sz == 2 then 32 else 64
      some (.vFp (.misc (.sveTrig bits (.ftmad (field w 16 3)
        (regField w 0) (regField w 5)))))
  else if (w &&& 0xFF3FE000) = 0x65098000 then
    let sz := field w 22 2
    if sz == 0 then
      some (.vFp (.misc (.sveBfscale (field w 10 3)
        (regField w 0) (regField w 5))))
    else
      let vs : VecSize := if sz == 1 then .h8 else if sz == 3 then .d2 else .s4
      some (.vFp (.misc (.sveFscale vs (field w 10 3)
        (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFFE000) = 0x651AA000 then
    some (.vFp (.misc (.sveFlogb .h8 (field w 10 3)
      (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFFE000) = 0x651CA000 then
    some (.vFp (.misc (.sveFlogb .s4 (field w 10 3)
      (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFFE000) = 0x651EA000 then
    some (.vFp (.misc (.sveFlogb .d2 (field w 10 3)
      (regField w 0) (regField w 5))))
  else if (w &&& 0xFF3CE000) = 0x04082000 then
    let op := field w 16 5
    let kind? : Option (Bool × Bool) :=
      if op == 8 then some (true, true)
      else if op == 9 then some (false, true)
      else if op == 10 then some (true, false)
      else if op == 11 then some (false, false)
      else none
    match kind? with
    | none => none
    | some (signed, isMax) =>
        let sz := field w 22 2
        let bits : UInt32 :=
          if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
        some (.vFp (.misc (.sveIntReduce signed isMax bits (regField w 0)
          (field w 10 3) (regField w 5))))
  else if (w &&& 0xFF3EE000) = 0x05228000 then
    let isAfter := ((w >>> 16) &&& 1) == 0
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    some (.vFp (.misc (.sveLast isAfter bits (regField w 0) (field w 10 3)
      (regField w 5))))
  else if (w &&& 0xFF3CE000) = 0x04182000 then
    let op := field w 16 5
    let kind? : Option SveLogicKind :=
      if op == 0x18 then some .orr
      else if op == 0x19 then some .eor
      else if op == 0x1A then some .and
      else none
    match kind? with
    | none => none
    | some kind =>
        let sz := field w 22 2
        let bits : UInt32 :=
          if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
        some (.vFp (.misc (.sveBitReduce kind bits (regField w 0)
          (field w 10 3) (regField w 5))))
  else if (w &&& 0xFF3CE000) = 0x65102000 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let bits : UInt32 := if sz == 1 then 16 else if sz == 2 then 32 else 64
      let op := field w 16 2
      let strict := ((w >>> 4) &&& (1 : UInt32)) != 0
      if (op == 2 || op == 3) && strict then none
      else
        let kind : SveFpCmpKind :=
          if op == 0 then (if strict then .gt else .ge)
          else if op == 1 then (if strict then .le else .lt)
          else if op == 2 then .eq else .ne
        some (.vFp (.misc (.sveFpCmpZero kind bits (field w 0 4)
          (field w 10 3) (regField w 5))))
  else if (w &&& 0xFFFFFC00) = 0x65083000 then
    decodeSveFp8Widen? w .f1cvt
  else if (w &&& 0xFFFFFC00) = 0x65083400 then
    decodeSveFp8Widen? w .f2cvt
  else if (w &&& 0xFFFFFC00) = 0x65083800 then
    decodeSveFp8Widen? w .bf1cvt
  else if (w &&& 0xFFFFFC00) = 0x65083C00 then
    decodeSveFp8Widen? w .bf2cvt
  else if (w &&& 0xFFFFFC00) = 0x65093000 then
    decodeSveFp8Widen? w .f1cvtlt
  else if (w &&& 0xFFFFFC00) = 0x65093400 then
    decodeSveFp8Widen? w .f2cvtlt
  else if (w &&& 0xFFFFFC00) = 0x65093800 then
    decodeSveFp8Widen? w .bf1cvtlt
  else if (w &&& 0xFFFFFC00) = 0x65093C00 then
    decodeSveFp8Widen? w .bf2cvtlt
  else if (w &&& 0xBF3FFC00) = 0x2E217800 then
    let bf16 := ((w >>> 23) &&& 1) != 0
    let src2 := ((w >>> 22) &&& 1) != 0
    let upper := ((w >>> 30) &&& 1) != 0
    some (.vFp (.misc (.smeZtOp (.smeExt
      (.vFp8CvtW bf16 src2 upper (regField w 0) (regField w 5))))))
  else if (w &&& 0xBFE0FC00) = 0x0E40F400 then
    let q := ((w >>> 30) &&& 1) != 0
    some (.vFp (.misc (.smeZtOp (.smeExt
      (.vFp8Narrow16 q (regField w 0) (regField w 5) (regField w 16))))))
  else if (w &&& 0xBFE0FC00) = 0x0E00F400 then
    let q := ((w >>> 30) &&& 1) != 0
    some (.vFp (.misc (.smeZtOp (.smeExt
      (.vFp8Narrow32 q (regField w 0) (regField w 5) (regField w 16))))))
  else if (w &&& 0xFFE0FC00) = 0x6E00EC00 then
    some (.vFp (.misc (.smeZtOp (.smeExt (.vFp8Fmmla true
      (regField w 0) (regField w 5) (regField w 16))))))
  else if (w &&& 0xFFE0FC00) = 0x6E80EC00 then
    some (.vFp (.misc (.smeZtOp (.smeExt (.vFp8Fmmla false
      (regField w 0) (regField w 5) (regField w 16))))))
  else if (w &&& 0xBFE0FC00) = 0x0E40FC00 then
    decodeVFp8DotVec? w true
  else if (w &&& 0xBFE0FC00) = 0x0E00FC00 then
    decodeVFp8DotVec? w false
  else if (w &&& 0xBFC0F400) = 0x0F400000 then
    decodeVFp8DotElem? w true
  else if (w &&& 0xBFC0F400) = 0x0F000000 then
    decodeVFp8DotElem? w false
  else if (w &&& 0xFF30F800) = 0x0430C000 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let bits : UInt32 :=
        if sz == 1 then 16 else if sz == 2 then 32 else 64
      let isDec := ((w >>> 10) &&& 1) != 0
      some (.vFp (.misc (.smeZtOp (.smeExt (.sveCountVec isDec bits
        (regField w 0) (field w 5 5) (field w 16 4))))))
  else if (w &&& 0xFFA0D000) = 0x64A04000 then
    decodeSveFpWideningFmaIdx? w
  else if (w &&& 0xFFE0E000) = 0x65000000 then
    match sveBfUnpredKindOfOpc? (field w 10 3) with
    | none => none
    | some kind =>
        some (.vFp (.misc (.smeZtOp (.smeExt (.sveBfUnpred kind
          (regField w 0) (regField w 5) (regField w 16))))))
  else if (w &&& 0xFFF0E000) = 0x65008000 then
    match sveBfKindOfOpc? (field w 16 4) with
    | none => none
    | some kind =>
        some (.vFp (.misc (.smeZtOp (.smeExt (.sveBfPred kind
          (field w 10 3) (regField w 0) (regField w 5))))))
  else if (w &&& 0xFFE0C000) = 0x65200000 then
    let isSub := ((w >>> 13) &&& 1) != 0
    some (.vFp (.misc (.smeZtOp (.smeExt (.sveBfFma isSub
      (field w 10 3) (regField w 0) (regField w 5) (regField w 16))))))
  else if (w &&& 0xFFA0F800) = 0x64200800 then
    let isSub := ((w >>> 10) &&& 1) != 0
    let index : UInt32 :=
      (((w >>> 22) &&& 1) <<< 2) ||| (field w 19 2)
    some (.vFp (.misc (.smeZtOp (.smeExt (.sveBfFmaIdx isSub index
      (regField w 0) (regField w 5) (x (field w 16 3).toNat))))))
  else if (w &&& 0xFFE0EC00) = 0x64A08800 then
    decodeSveFp8FmlalVec? w
  else if (w &&& 0xFF60F000) = 0x64205000 then
    decodeSveFp8FmlalIdx? w
  else if (w &&& 0xFFE0F800) = 0x64208000 then
    if ((w >>> 10) &&& 1) == 0 then decodeSveFdotVec? w .f16
    else decodeSveFdotVec? w .fp8ToFp16
  else if (w &&& 0xFFE0FC00) = 0x64608400 then
    decodeSveFdotVec? w .fp8ToFp32
  else if (w &&& 0xFFE0FC00) = 0x64204000 then
    decodeSveFdotIdx? w .f16 (field w 19 2)
  else if (w &&& 0xFFE0F400) = 0x64204400 then
    let index : UInt32 :=
      (field w 19 2 <<< 1) ||| ((w >>> 11) &&& 1)
    decodeSveFdotIdx? w .fp8ToFp16 index
  else if (w &&& 0xFFE0FC00) = 0x64604400 then
    decodeSveFdotIdx? w .fp8ToFp32 (field w 19 2)
  else if (w &&& 0xFFE0CC00) = 0x64208800 then
    decodeSveFp8Fmlall? w
  else if (w &&& 0xFF20F000) = 0x6420C000 then
    decodeSveFp8FmlallIdx? w
  else if (w &&& 0xFFFFFC20) = 0x650A3000 then
    decodeSveFp8Narrow? w .fcvtn
  else if (w &&& 0xFFFFFC20) = 0x650A3400 then
    decodeSveFp8Narrow? w .fcvtnb
  else if (w &&& 0xFFFFFC20) = 0x650A3800 then
    decodeSveFp8Narrow? w .bfcvtn
  else if (w &&& 0xFFFFFC20) = 0x650A3C00 then
    decodeSveFp8Narrow? w .fcvtnt
  else if (w &&& 0xFF20E000) = 0x65002000 then
    let op := field w 16 5
    let kind? : Option VecFpBinKind :=
      if op == 0 then some .fadd
      else if op == 4 then some .fmaxnm
      else if op == 5 then some .fminnm
      else if op == 6 then some .fmax
      else if op == 7 then some .fmin
      else none
    let sz := field w 22 2
    match kind? with
    | none =>
        if op == 0x18 && sz >= 1 then
          let vs : VecSize :=
            if sz == 1 then .h8 else if sz == 3 then .d2 else .s4
          some (.vFp (.misc (.sveFpAddAcc vs (regField w 0)
            (field w 10 3) (regField w 5))))
        else none
    | some kind =>
        if sz < 1 then none
        else
          let vs : VecSize :=
            if sz == 1 then .h8 else if sz == 3 then .d2 else .s4
          some (.vFp (.misc (.sveFpReduce kind vs (regField w 0)
            (field w 10 3) (regField w 5))))
  else if (w &&& 0xFF208000) = 0x64000000 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let bits : UInt32 := if sz == 1 then 16 else if sz == 2 then 32 else 64
      some (.vFp (.misc (.sveFcmla bits (field w 13 2) (field w 10 3)
        (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFF20E000) = 0x44002000 then
    let saturate := ((w >>> 12) &&& (1 : UInt32)) != 0
    let rot := field w 10 2
    some (.vFp (.misc (.sveComplexMla saturate
      (sveElemBitsOf (field w 22 2)) rot
      (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFEFFE000) = 0x648AA000 then
    let nt := ((w >>> 24) &&& (1 : UInt32)) == 0
    some (.vFp (.misc (.sveBfCvt nt (field w 10 3)
      (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFFE000) = 0x6488A000 then
    some (.vFp (.misc (.sveFpCvtNt 16 (field w 10 3)
      (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFFE000) = 0x64CAA000 then
    some (.vFp (.misc (.sveFpCvtNt 32 (field w 10 3)
      (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFFE000) = 0x6489A000 then
    some (.vFp (.misc (.sveFpCvtLt 32 (field w 10 3)
      (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFFE000) = 0x64CBA000 then
    some (.vFp (.misc (.sveFpCvtLt 64 (field w 10 3)
      (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFFE000) = 0x650AA000 then
    some (.vFp (.misc (.sveFpCvtX (field w 10 3)
      (regField w 0) (regField w 5))))
  else if (w &&& 0xFF20E000) = 0x6500A000 then
    let op := field w 16 5
    let sz := field w 22 2
    if sz < 1 then none
    else
      let vs : VecSize := if sz == 1 then .h8 else if sz == 3 then .d2 else .s4
      let pg := field w 10 3
      let zd := regField w 0
      let zn := regField w 5
      let rint? : Option FRintSKind :=
        if op == 0x00 then some .n
        else if op == 0x01 then some .p
        else if op == 0x02 then some .m
        else if op == 0x03 then some .z
        else if op == 0x04 then some .a
        else if op == 0x06 then some .x
        else if op == 0x07 then some .i
        else none
      match rint? with
      | some mode => some (.vFp (.misc (.sveFpRint mode vs pg zd zn)))
      | none =>
          let cvt? : Option VecFpCvtKind :=
            if op == 0x12 && sz == 1 then some .scvtf
            else if op == 0x13 && sz == 1 then some .ucvtf
            else if op == 0x1A && sz == 1 then some .fcvtzs
            else if op == 0x1B && sz == 1 then some .fcvtzu
            else if op == 0x14 && sz == 2 then some .scvtf
            else if op == 0x15 && sz == 2 then some .ucvtf
            else if op == 0x1C && sz == 2 then some .fcvtzs
            else if op == 0x1D && sz == 2 then some .fcvtzu
            else if op == 0x16 && sz == 3 then some .scvtf
            else if op == 0x17 && sz == 3 then some .ucvtf
            else if op == 0x1E && sz == 3 then some .fcvtzs
            else if op == 0x1F && sz == 3 then some .fcvtzu
            else none
          match cvt? with
          | some kind => some (.vFp (.misc (.sveFpCvt kind vs pg zd zn)))
          | none =>
              let cross? : Option (SveFpCrossOp × Bool) :=
                if sz != 3 then none
                else if op == 0x0A then some (.fcvt, true)
                else if op == 0x0B then some (.fcvt, false)
                else if op == 0x10 then some (.scvtf, false)
                else if op == 0x14 then some (.scvtf, true)
                else if op == 0x11 then some (.ucvtf, false)
                else if op == 0x15 then some (.ucvtf, true)
                else if op == 0x18 then some (.fcvtzs, true)
                else if op == 0x1C then some (.fcvtzs, false)
                else if op == 0x19 then some (.fcvtzu, true)
                else if op == 0x1D then some (.fcvtzu, false)
                else none
              match cross? with
              | some (cop, sFromD) =>
                  some (.vFp (.misc (.sveFpCross cop sFromD pg zd zn)))
              | none => none
  else if (w &&& 0xFF3FE000) = 0x05278000 then
    some (.vFp (.misc (.sveUnaryInt .srbit (sveElemBitsOf (field w 22 2))
      (field w 10 3) (regField w 0) (regField w 5))))
  else if (w &&& 0xFF3CE000) = 0x2528C000 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    let op := field w 16 2
    let signed := (op &&& 1) == 0
    let isMax := (op &&& 2) == 0
    some (.vFp (.misc (.sveImmMinMax signed isMax bits (regField w 0)
      (field w 5 8))))
  else if (w &&& 0xFF38E000) = 0x0510C000 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let bits : UInt32 := if sz == 1 then 16 else if sz == 2 then 32 else 64
      some (.vFp (.misc (.sveFpDupImm true bits (field w 16 3)
        (regField w 0) (field w 5 8))))
  else if (w &&& 0xFF3FE000) = 0x2539C000 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let bits : UInt32 := if sz == 1 then 16 else if sz == 2 then 32 else 64
      some (.vFp (.misc (.sveFpDupImm false bits 0
        (regField w 0) (field w 5 8))))
  else if (w &&& 0xFF3FC000) = 0x2538C000 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    let shift8 := ((w >>> 13) &&& (1 : UInt32)) != 0
    if bits == 8 && shift8 then none
    else
      some (.vFp (.misc (.sveMovImm bits (regField w 0) (field w 5 8) shift8)))
  else if (w &&& 0xFFC08000) = 0x85C00000 then
    some (.vFp (.misc (.svePrefetch false (field w 0 5) (field w 13 2)
      (field w 10 3) (regField w 5) (x 0) (field w 16 6))))
  else if (w &&& 0xFE60E000) = 0x8400C000 then
    some (.vFp (.misc (.svePrefetch true (field w 0 5) (field w 23 2)
      (field w 10 3) (regField w 5) (regField w 16) 0)))
  else if (w &&& 0xFF3FFFF8) = 0x25207810 then
    some (.vFp (.misc (.svePtrue true (sveElemBitsOf (field w 22 2)) 0
      (8 + field w 0 3))))
  else if (w &&& 0xFF3FFC10) = 0x2518E000 then
    let bits := field w 22 2
    let elemBits : UInt32 :=
      if bits == 0 then 8 else if bits == 1 then 16 else if bits == 2 then 32 else 64
    some (.vFp (.misc (.svePtrue false elemBits (field w 5 5) (field w 0 4))))
  else if (w &&& 0xFF3FFC10) = 0x2519E000 then
    let bits := field w 22 2
    let elemBits : UInt32 :=
      if bits == 0 then 8 else if bits == 1 then 16 else if bits == 2 then 32 else 64
    some (.vFp (.misc (.smeZtOp (.svePtrues elemBits
      (field w 5 5) (field w 0 4)))))
  else if (w &&& 0xFE60C000) = 0xA4000000 then
    let sz : UInt32 := (if ((w >>> 23) &&& 1) != 0 then (1 : UInt32) else 0) |||
      (if ((w >>> 24) &&& 1) != 0 then (2 : UInt32) else 0)
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    let isReg := ((w >>> 13) &&& 1) == 0
    if isReg && field w 16 5 == 31 then none
    else
      let offset := if isReg then regField w 16 else x 0
      let imm4 := if isReg then 0 else field w 16 4
      some (.vFp (.misc (.sveLoadReplicateQuad bits
        (regField w 0) (regField w 5) (field w 10 3)
        isReg offset imm4)))
  else if (w &&& 0xFE60C000) = 0xA4200000 then
    let sz : UInt32 := (if ((w >>> 23) &&& 1) != 0 then (1 : UInt32) else 0) |||
      (if ((w >>> 24) &&& 1) != 0 then (2 : UInt32) else 0)
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    let isReg := ((w >>> 13) &&& 1) == 0
    if isReg && field w 16 5 == 31 then none
    else
      let offset := if isReg then regField w 16 else x 0
      let imm4 := if isReg then 0 else field w 16 4
      some (.vFp (.misc (.sveLoadReplicateOcta bits
        (regField w 0) (regField w 5) (field w 10 3)
        isReg offset imm4)))
  else if (w &&& 0xFE408000) = 0x84408000 then
    let a := field w 23 2
    let b := field w 13 2
    match sveLoadReplicateDtype? a b with
    | none => none
    | some (signed, srcBits, bits) =>
        if !signed && srcBits == bits then
          some (.vFp (.misc (.sveLoadReplicate bits (regField w 0) (regField w 5)
            (field w 10 3) (field w 16 6))))
        else
          some (.vFp (.misc (.sveLoadReplicateExt signed srcBits bits
            (regField w 0) (regField w 5) (field w 10 3) (field w 16 6))))
  else if (w &&& 0xFF3FFC00) = 0x05203800 then
    let bits := field w 22 2
    let elemBits : UInt32 :=
      if bits == 0 then 8 else if bits == 1 then 16 else if bits == 2 then 32 else 64
    some (.vFp (.misc (.sveMovGpr elemBits (regField w 0) (regField w 5))))
  else if (w &&& 0xFF20FC00) = 0x04203400 then
    let x := (((w >>> 22) &&& (3 : UInt32)) <<< 5) ||| ((w >>> 16) &&& (31 : UInt32))
    if x < 8 then none
    else
      let (bits, imm) : UInt32 × UInt32 :=
        if x >= 64 then (64, 128 - x)
        else if x >= 32 then (32, 64 - x)
        else if x >= 16 then (16, 32 - x)
        else (8, 16 - x)
      some (.vFp (.misc (.sveXar bits (regField w 0) (regField w 5) imm)))
  else if (w &&& 0xFF20F800) = 0x45009000 then
    let top := ((w >>> 10) &&& 1) != 0
    some (.vFp (.misc (.sveEorBT top (sveElemBitsOf (field w 22 2))
      (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFF20E000) = 0x4520C000 then
    let sz := field w 22 2
    if sz < 2 then none
    else
      let bits : UInt32 := if sz == 2 then 32 else 64
      some (.vFp (.misc (.sveHistcnt bits (field w 10 3)
        (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFF20FC00) = 0x4520A000 then
    some (.vFp (.misc (.sveHistseg
      (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFF3FE000) = 0x05218000 then
    let sz := field w 22 2
    if sz < 2 then none
    else
      let bits : UInt32 := if sz == 2 then 32 else 64
      some (.vFp (.misc (.sveCompact bits (field w 10 3)
        (regField w 0) (regField w 5))))
  else if (w &&& 0xFF3FE000) = 0x05318000 then
    let bits := sveElemBitsOf (field w 22 2)
    some (.vFp (.misc (.smeZtOp (.smeExt (.sveExpand bits
      (field w 10 3) (regField w 0) (regField w 5))))))
  else if (w &&& 0xFF3FE000) = 0x05288000 then
    let bits := sveElemBitsOf (field w 22 2)
    some (.vFp (.misc (.sveClast true bits (field w 10 3)
      (regField w 0) (regField w 5))))
  else if (w &&& 0xFF3FE000) = 0x05298000 then
    let bits := sveElemBitsOf (field w 22 2)
    some (.vFp (.misc (.sveClast false bits (field w 10 3)
      (regField w 0) (regField w 5))))
  else if (w &&& 0xFF3FE000) = 0x052C8000 then
    let bits := sveElemBitsOf (field w 22 2)
    some (.vFp (.misc (.sveSplice bits (field w 10 3)
      (regField w 0) (regField w 5))))
  else if (w &&& 0xFF3EFF00) = 0x252C8800 then
    let bits := sveElemBitsOf (field w 22 2)
    let isDec := ((w >>> 16) &&& 1) != 0
    some (.vFp (.misc (.sveIncDecP isDec bits
      (regField w 0) (field w 5 3))))
  else if (w &&& 0xFF38FF00) = 0x25288C00 then
    let op := field w 16 4
    if op < 8 || op > 11 then none
    else
      let sz := field w 22 2
      let bits : UInt32 :=
        if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
      let unsigned := op == 9 || op == 11
      let isDec := op == 10 || op == 11
      some (.vFp (.misc (.sveIncDecPSat unsigned isDec bits
        (regField w 0) (field w 5 3))))
  else if (w &&& 0xFF38FF00) = 0x25288000 then
    let op := field w 16 4
    let sz := field w 22 2
    if op < 8 || op > 11 || sz == 0 then none
    else
      let bits : UInt32 := if sz == 1 then 16 else if sz == 2 then 32 else 64
      let unsigned := op == 9 || op == 11
      let isDec := op == 10 || op == 11
      some (.vFp (.misc (.sveIncDecPVecSat unsigned isDec bits
        (regField w 0) (field w 5 3))))
  else if (w &&& 0xFFBFFC00) = 0x04A0B800 then
    let bits : UInt32 := if ((w >>> 22) &&& 1) != 0 then 64 else 32
    some (.vFp (.misc (.sveFexpa bits (regField w 0) (regField w 5))))
  else if (w &&& 0xFFE7FC01) = 0x4523E800 then
    let dn := x ((((w >>> 1) &&& (0xF : UInt32)).toNat) * 2)
    let zm := regField w 5
    let index : UInt32 := (w >>> 19) &&& 3
    some (.vFp (.misc (.smeZtOp (.aes2 false 2 dn zm index))))
  else if (w &&& 0xFFE7FC03) = 0x4527E800 then
    let dn := x ((((w >>> 2) &&& (0x7 : UInt32)).toNat) * 4)
    let zm := regField w 5
    let index : UInt32 := (w >>> 19) &&& 3
    some (.vFp (.misc (.smeZtOp (.aes2 false 4 dn zm index))))
  else if (w &&& 0xFFE7FC01) = 0x4523EC00 then
    let dn := x ((((w >>> 1) &&& (0xF : UInt32)).toNat) * 2)
    let zm := regField w 5
    let index : UInt32 := (w >>> 19) &&& 3
    some (.vFp (.misc (.smeZtOp (.aes2 true 2 dn zm index))))
  else if (w &&& 0xFFE7FC03) = 0x4527EC00 then
    let dn := x ((((w >>> 2) &&& (0x7 : UInt32)).toNat) * 4)
    let zm := regField w 5
    let index : UInt32 := (w >>> 19) &&& 3
    some (.vFp (.misc (.smeZtOp (.aes2 true 4 dn zm index))))
  else if (w &&& 0xFFFFFC00) = 0x4522E000 then
    some (.vFp (.misc (.sveAesRound false (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFFFC00) = 0x4522E400 then
    some (.vFp (.misc (.sveAesRound true (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFFFFE0) = 0x4520E000 then
    some (.vFp (.misc (.sveAesMix false (regField w 0))))
  else if (w &&& 0xFFFFFFE0) = 0x4520E400 then
    some (.vFp (.misc (.sveAesMix true (regField w 0))))
  else if (w &&& 0xFFFFFC00) = 0x4523E000 then
    some (.vFp (.misc (.sveSm4e (regField w 0) (regField w 5))))
  else if (w &&& 0xFFE0FC00) = 0x4520F000 then
    some (.vFp (.misc (.sveSm4ekey (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFFE0FC00) = 0x4520F400 then
    some (.vFp (.misc (.sveRax1 (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFF20F800) = 0x45009800 then
    let op := field w 22 2
    let kind? : Option SveMmlaKind :=
      if op == 0 then some .smmla else if op == 2 then some .usmmla
      else if op == 3 then some .ummla else none
    match kind? with
    | none => none
    | some kind =>
        some (.vFp (.misc (.sveMmla kind
          (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFF20F000) = 0x4500B000 then
    let op := field w 10 2
    if op > 2 then none
    else
      let kind : SveBitpermKind :=
        if op == 0 then .bext else if op == 1 then .bdep else .bgrp
      some (.vFp (.misc (.sveBitperm kind (sveElemBitsOf (field w 22 2))
        (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFF20F800) = 0x4500D000 then
    let bits : UInt32 := if ((w >>> 22) &&& (1 : UInt32)) != 0 then 64 else 32
    let subtract := ((w >>> 23) &&& (1 : UInt32)) != 0
    let top := ((w >>> 10) &&& (1 : UInt32)) != 0
    some (.vFp (.misc (.sveAdcl subtract top bits
      (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFF3EF800) = 0x4500D800 then
    let saturate := ((w >>> 16) &&& (1 : UInt32)) != 0
    let rot270 := ((w >>> 10) &&& (1 : UInt32)) != 0
    some (.vFp (.misc (.sveComplexAdd saturate rot270
      (sveElemBitsOf (field w 22 2)) (regField w 0) (regField w 5))))
  else if (w &&& 0xFF3EE000) = 0x64008000 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let bits : UInt32 := if sz == 1 then 16 else if sz == 2 then 32 else 64
      let rot270 := ((w >>> 16) &&& (1 : UInt32)) != 0
      some (.vFp (.misc (.sveFcadd rot270 bits (field w 10 3)
        (regField w 0) (regField w 5))))
  else if (w &&& 0xFFE0FC00) = 0x6420E400 then
    some (.vFp (.misc (.sveFmmla .f16f32
      (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFFE0FC00) = 0x6420E000 then
    some (.vFp (.misc (.sveFmmla .fp8ToFp32
      (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFFE0FC00) = 0x6460E000 then
    some (.vFp (.misc (.sveFmmla .fp8ToFp16
      (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFFA0FC00) = 0x64A0E400 then
    let isDouble := ((w >>> 22) &&& (1 : UInt32)) != 0
    some (.vFp (.misc (.sveFmmla (if isDouble then .f64 else .f32)
      (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFFA0F800) = 0x64A08000 then
    let bf16 := ((w >>> 22) &&& (1 : UInt32)) != 0
    let top := ((w >>> 10) &&& (1 : UInt32)) != 0
    some (.vFp (.misc (.sveFpWideningFma bf16 top
      (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFFA0F800) = 0x64A0A000 then
    let bf16 := ((w >>> 22) &&& (1 : UInt32)) != 0
    let top := ((w >>> 10) &&& (1 : UInt32)) != 0
    some (.vFp (.misc (.sveFpWideningFms bf16 top
      (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFFE0FC00) = 0x64608000 then
    some (.vFp (.misc (.sveBfDot .vectors
      (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFFE0FC00) = 0x64604000 then
    some (.vFp (.misc (.sveBfDot (.indexed (field w 19 2))
      (regField w 0) (regField w 5) (x (field w 16 3).toNat))))
  else if (w &&& 0xFFE0FC00) = 0x6460E400 then
    some (.vFp (.misc (.sveBfMmla
      (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFF30E210) = 0x05204000 then
    let op := field w 10 3
    if op > 5 then none
    else
      let kind : SvePermKind :=
        if op == 0 then .zip1 else if op == 1 then .zip2
        else if op == 2 then .uzp1 else if op == 3 then .uzp2
        else if op == 4 then .trn1 else .trn2
      some (.vFp (.misc (.svePredPerm kind (sveElemBitsOf (field w 22 2))
        (field w 0 4) (field w 5 4) (field w 16 4))))
  else if (w &&& 0xFF3FFE10) = 0x05344000 then
    some (.vFp (.misc (.svePredRev (sveElemBitsOf (field w 22 2))
      (field w 0 4) (field w 5 4))))
  else if (w &&& 0xFF20FC00) = 0x05206000 then
    some (.vFp (.misc (.svePerm .zip1 (sveElemBitsOf (field w 22 2))
      (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFF20FC00) = 0x05206400 then
    some (.vFp (.misc (.svePerm .zip2 (sveElemBitsOf (field w 22 2))
      (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFF20FC00) = 0x05206800 then
    some (.vFp (.misc (.svePerm .uzp1 (sveElemBitsOf (field w 22 2))
      (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFF20FC00) = 0x05206C00 then
    some (.vFp (.misc (.svePerm .uzp2 (sveElemBitsOf (field w 22 2))
      (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFF20FC00) = 0x05207000 then
    some (.vFp (.misc (.svePerm .trn1 (sveElemBitsOf (field w 22 2))
      (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFF20FC00) = 0x05207400 then
    some (.vFp (.misc (.svePerm .trn2 (sveElemBitsOf (field w 22 2))
      (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFF20C000) = 0x0520C000 then
    some (.vFp (.misc (.sveSel (.single (sveElemBitsOf (field w 22 2))
      (field w 10 4) (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFF20FC00) = 0x05203800 then
    let op5 := field w 16 5
    let sz := field w 22 2
    let elemBits := sveElemBitsOf sz
    let zd := regField w 0
    let zn := regField w 5
    if op5 == 24 then
      some (.vFp (.misc (.sveRev elemBits zd zn)))
    else if op5 == 16 then
      if sz == 0 then none
      else some (.vFp (.misc (.sveUnpk true false elemBits zd zn)))
    else if op5 == 17 then
      if sz == 0 then none
      else some (.vFp (.misc (.sveUnpk true true elemBits zd zn)))
    else if op5 == 18 then
      if sz == 0 then none
      else some (.vFp (.misc (.sveUnpk false false elemBits zd zn)))
    else if op5 == 19 then
      if sz == 0 then none
      else some (.vFp (.misc (.sveUnpk false true elemBits zd zn)))
    else none
  else if (w &&& 0xFF20F000) = 0x04201000 then
    let op := field w 10 2
    let kind : SveSatKind :=
      if op == 0 then .sqadd else if op == 1 then .uqadd
      else if op == 2 then .sqsub else .uqsub
    some (.vFp (.misc (.sveSatArith kind (sveElemBitsOf (field w 22 2))
      (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFFE0F800) = 0x04205000 then
    some (.vFp (.misc (.sveAddvl (regField w 0) (regField w 16) (field w 5 6))))
  else if (w &&& 0xFFE0F800) = 0x04605000 then
    some (.vFp (.misc (.smeZtOp (.addPl
      (regField w 0) (regField w 16) (field w 5 6)))))
  else if (w &&& 0xFFFFF800) = 0x04BF5000 then
    some (.vFp (.misc (.sveRdvl (regField w 0) (field w 5 6))))
  else if (w &&& 0xFFE0F800) = 0x04205800 then
    some (.vFp (.misc (.smeZtOp (.addSvl (regField w 0) (regField w 16) (field w 5 6)))))
  else if (w &&& 0xFFE0F800) = 0x04605800 then
    some (.vFp (.misc (.smeZtOp (.addSpl (regField w 0) (regField w 16) (field w 5 6)))))
  else if (w &&& 0xFFFFF800) = 0x04BF5800 then
    some (.vFp (.misc (.smeZtOp (.rdSvl (regField w 0) (field w 5 6)))))
  else if (w &&& 0xFF3FC000) = 0x25208000 then
    some (.vFp (.misc (.svePredCount (.cntp
      (sveElemBitsOf (field w 22 2)) (regField w 0)
      (field w 10 4) (field w 5 5)))))
  else if (w &&& 0xFFE0F800) = 0x44800000 then
    let signed := ((w >>> 10) &&& 1) == 0
    some (.vFp (.misc (.sveDot signed (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFFE0C000) = 0x45208000 then
    let negate := ((w >>> 4) &&& 1) != 0
    some (.vFp (.misc (.sveMatch negate (field w 0 4) (field w 10 4)
      (regField w 5) (regField w 16))))
  else if (w &&& 0xFF20F000) = 0x45206000 then
    let sz := field w 22 2
    let bits? : Option UInt32 :=
      if sz == 1 then some 8 else if sz == 2 then some 16
      else if sz == 3 then some 32 else none
    let top := ((w >>> 10) &&& 1) != 0
    let round := ((w >>> 11) &&& 1) != 0
    match bits? with
    | none => none
    | some bits =>
        some (.vFp (.misc (.sveAddhn round top bits (regField w 0)
          (regField w 5) (regField w 16))))
  else if (w &&& 0xFF20F000) = 0x45207000 then
    let sz := field w 22 2
    let bits? : Option UInt32 :=
      if sz == 1 then some 8 else if sz == 2 then some 16
      else if sz == 3 then some 32 else none
    let top := ((w >>> 10) &&& 1) != 0
    let round := ((w >>> 11) &&& 1) != 0
    match bits? with
    | none => none
    | some bits =>
        some (.vFp (.misc (.sveSubhn round top bits (regField w 0)
          (regField w 5) (regField w 16))))
  else if (w &&& 0xFFA7E000) = 0x45204000 then
    let b19 := ((w >>> 19) &&& 1) != 0
    let b20 := ((w >>> 20) &&& 1) != 0
    let b22 := ((w >>> 22) &&& 1) != 0
    let bits? : Option UInt32 :=
      if b19 && !b20 && !b22 then some 8
      else if !b19 && b20 && !b22 then some 16
      else if !b19 && !b20 && b22 then some 32
      else none
    let top := ((w >>> 10) &&& 1) != 0
    let uq := ((w >>> 11) &&& 1) != 0
    let sqxtun := ((w >>> 12) &&& 1) != 0
    match bits? with
    | none => none
    | some bits =>
        if uq && sqxtun then none
        else
          let kind : SveSqxtnKind :=
            if uq then .uqxtn else if sqxtun then .sqxtun else .sqxtn
          some (.vFp (.misc (.sveSqxtn kind top bits (regField w 0) (regField w 5))))
  else if (w &&& 0xFFA0F000) = 0x45200000 then
    let op := field w 10 3
    if op > 3 then none
    else
      let round := (op &&& 2) != 0
      let top := (op &&& 1) != 0
      let enc := field w 16 5
      let sizeAmt? : Option (UInt32 × UInt32) :=
        if ((w >>> 22) &&& (1 : UInt32)) != 0 then
          some (32, (32 : UInt32) - enc)
        else if ((w >>> 20) &&& (1 : UInt32)) != 0 then
          some (16, (32 : UInt32) - enc)
        else if enc >= 8 then
          some (8, (16 : UInt32) - enc)
        else none
      match sizeAmt? with
      | none => none
      | some (bits, amount) =>
          some (.vFp (.misc (.sveSqshrun round top bits
            (regField w 0) (regField w 5) amount)))
  else if (w &&& 0xFFA0E000) = 0x45202000 then
    let op := field w 10 3
    let unsigned := (op &&& 4) != 0
    let round := ((op >>> 1) &&& 1) != 0
    let top := (op &&& 1) != 0
    let enc := field w 16 5
    let sizeAmt? : Option (UInt32 × UInt32) :=
      if ((w >>> 22) &&& (1 : UInt32)) != 0 then
        some (32, (32 : UInt32) - enc)
      else if ((w >>> 20) &&& (1 : UInt32)) != 0 then
        some (16, (32 : UInt32) - enc)
      else if enc >= 8 then
        some (8, (16 : UInt32) - enc)
      else none
    match sizeAmt? with
    | none => none
    | some (bits, amount) =>
        some (.vFp (.misc (.sveSatNarrowShift unsigned round top bits
          (regField w 0) (regField w 5) amount)))
  else if (w &&& 0xFF20F000) = 0x45201000 then
    let op := field w 10 2
    let enc := field w 16 5
    let sizeAmt? : Option (UInt32 × UInt32) :=
      if ((w >>> 22) &&& (1 : UInt32)) != 0 then
        some (32, (32 : UInt32) - enc)
      else if ((w >>> 20) &&& (1 : UInt32)) != 0 then
        some (16, (32 : UInt32) - enc)
      else if enc >= 8 then
        some (8, (16 : UInt32) - enc)
      else none
    match sizeAmt? with
    | none => none
    | some (bits, amount) =>
        some (.vFp (.misc (.sveNarrowShift (op >= 2) (op % 2 == 1) bits
          (regField w 0) (regField w 5) amount)))
  else if (w &&& 0xFF20F800) = 0x45006800 then
    let sz := field w 22 2
    if sz == 1 || sz == 3 then
      let bits : UInt32 := if sz == 1 then 16 else 64
      let top := ((w >>> 10) &&& 1) != 0
      some (.vFp (.misc (.svePmull top bits
        (regField w 0) (regField w 5) (regField w 16))))
    else none
  else if (w &&& 0xFF20F800) = 0x4500F800 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    let unsigned := ((w >>> 10) &&& 1) != 0
    some (.vFp (.misc (.sveAba unsigned bits
      (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFF20F000) = 0x4500C000 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let bits : UInt32 := if sz == 1 then 16 else if sz == 2 then 32 else 64
      let top := ((w >>> 10) &&& 1) != 0
      let unsigned := ((w >>> 11) &&& 1) != 0
      some (.vFp (.misc (.sveAbal unsigned top bits
        (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFF20F000) = 0x45003000 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let bits : UInt32 := if sz == 1 then 16 else if sz == 2 then 32 else 64
      let top := ((w >>> 10) &&& 1) != 0
      let unsigned := ((w >>> 11) &&& 1) != 0
      some (.vFp (.misc (.sveAbdl unsigned top bits
        (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFF20E000) = 0x45000000 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let bits : UInt32 := if sz == 1 then 16 else if sz == 2 then 32 else 64
      let top := ((w >>> 10) &&& 1) != 0
      let unsigned := ((w >>> 11) &&& 1) != 0
      let subtract := ((w >>> 12) &&& 1) != 0
      some (.vFp (.misc (.sveAddSubLong unsigned subtract top bits
        (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFF20FC00) = 0x45008000 || (w &&& 0xFF20FC00) = 0x45008800 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let bits : UInt32 := if sz == 1 then 16 else if sz == 2 then 32 else 64
      let subtract := ((w >>> 11) &&& 1) != 0
      some (.vFp (.misc (.sveAddSubLongBT subtract bits
        (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFF20FC00) = 0x45008C00 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let bits : UInt32 := if sz == 1 then 16 else if sz == 2 then 32 else 64
      some (.vFp (.misc (.smeZtOp (.smeExt (.subltb bits
        (regField w 0) (regField w 5) (regField w 16))))))
  else if (w &&& 0xFF20E000) = 0x45004000 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let bits : UInt32 := if sz == 1 then 16 else if sz == 2 then 32 else 64
      let top := ((w >>> 10) &&& 1) != 0
      let unsigned := ((w >>> 11) &&& 1) != 0
      let subtract := ((w >>> 12) &&& 1) != 0
      some (.vFp (.misc (.smeZtOp (.smeExt (.sveAddSubWide unsigned
        subtract top bits (regField w 0) (regField w 5) (regField w 16))))))
  else if (w &&& 0xFF20F800) = 0x04200000 then
    let bits := field w 22 2
    let elemBits : UInt32 :=
      if bits == 0 then 8 else if bits == 1 then 16 else if bits == 2 then 32 else 64
    some (.vFp (.misc (.sveArith (((w >>> 10) &&& 1) != 0) elemBits
      (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFF20FC00) = 0x04203000 then
    let op := field w 22 2
    let kind? : Option SveLogicKind :=
      if op = 0 then some .and else if op = 1 then some .orr
      else if op = 2 then some .eor else none
    match kind? with
    | some kind => some (.vFp (.misc (.sveLogic kind
        (regField w 0) (regField w 5) (regField w 16))))
    | none => none
  else if (w &&& 0xFF7FC210) = 0x25104000 then
    let isAfter := ((w >>> 23) &&& 1) == 0
    some (.vFp (.misc (.sveBrk isAfter (field w 0 4) (field w 10 4) (field w 5 4))))
  else if (w &&& 0xFF7FC210) = 0x25504000 then
    let kind : SvePredBreakKind :=
      if ((w >>> 23) &&& 1) != 0 then .brkbs else .brkas
    some (.vFp (.misc (.smeZtOp (.svePredBreak kind
      (field w 0 4) (field w 10 4) (field w 5 4) 0))))
  else if (w &&& 0xFFB0C200) = 0x2500C000 then
    let isS := ((w >>> 22) &&& 1) != 0
    let isB := ((w >>> 4) &&& 1) != 0
    let kind : SvePredBreakKind :=
      if isS then (if isB then .brkpbs else .brkpas)
      else (if isB then .brkpb else .brkpa)
    some (.vFp (.misc (.smeZtOp (.svePredBreak kind
      (field w 0 4) (field w 10 4) (field w 5 4) (field w 16 4)))))
  else if (w &&& 0xFFBFC210) = 0x25184000 then
    let kind : SvePredBreakKind :=
      if ((w >>> 22) &&& 1) != 0 then .brkns else .brkn
    let pd := field w 0 4
    some (.vFp (.misc (.smeZtOp (.svePredBreak kind pd
      (field w 10 4) (field w 5 4) pd))))
  else if (w &&& 0xFFB0C210) = 0x25004000 ||
      (w &&& 0xFFB0C210) = 0x25804000 ||
      (w &&& 0xFFB0C210) = 0x25004200 ||
      (w &&& 0xFFB0C210) = 0x25804200 ||
      (w &&& 0xFFB0C210) = 0x25004010 ||
      (w &&& 0xFFB0C210) = 0x25804010 ||
      (w &&& 0xFFB0C210) = 0x25804210 then
    let fixed := w &&& 0xFFB0C210
    let op? : Option SvePredLogicKind :=
      if fixed = 0x25004000 then some .and
      else if fixed = 0x25804000 then some .orr
      else if fixed = 0x25004200 then some .eor
      else if fixed = 0x25804200 then some .nor
      else if fixed = 0x25004010 then some .bic
      else if fixed = 0x25804010 then some .orn
      else some .nand
    match op? with
    | some op =>
        let pd := field w 0 4
        let pg := field w 10 4
        let pn := field w 5 4
        let pm := field w 16 4
        if ((w >>> 22) &&& (1 : UInt32)) != 0 then
          some (.vFp (.misc (.smeZtOp (.svePredLogicSetFlags op
            pd pg pn pm))))
        else
          some (.vFp (.misc (.svePredLogic op pd pg pn pm)))
    | none => none
  else if (w &&& 0xFF3EE000) = 0x4408A000 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    let neg := ((w >>> 16) &&& 1) != 0
    some (.vFp (.misc (.sveSqUnary neg bits (field w 10 3)
      (regField w 0) (regField w 5))))
  else if (w &&& 0xFF3EE000) = 0x4404A000 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let bits : UInt32 := if sz == 1 then 16 else if sz == 2 then 32 else 64
      let unsigned := ((w >>> 16) &&& 1) != 0
      some (.vFp (.misc (.sveAddLongPair unsigned bits (field w 10 3)
        (regField w 0) (regField w 5))))
  else if (w &&& 0xFF20E000) = 0x4400A000 then
    let op := field w 16 5
    let kind? : Option SvePairKind :=
      if op == 17 then some .add
      else if op == 20 then some .smax
      else if op == 21 then some .umax
      else if op == 22 then some .smin
      else if op == 23 then some .umin
      else none
    match kind? with
    | none => none
    | some kind =>
        let sz := field w 22 2
        let bits : UInt32 :=
          if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
        some (.vFp (.misc (.svePair kind bits (field w 10 3)
          (regField w 0) (regField w 5))))
  else if (w &&& 0xFF3EE000) = 0x04002000 then
    let sz := field w 22 2
    let unsigned := ((w >>> 16) &&& (1 : UInt32)) != 0
    if !unsigned && sz == 3 then none
    else
      let bits : UInt32 :=
        if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
      some (.vFp (.misc (.sveReduceAdd unsigned bits (regField w 0)
        (field w 10 3) (regField w 5))))
  else if (w &&& 0xFF1EE000) = 0x04140000 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    let unsigned := ((w >>> 16) &&& (1 : UInt32)) != 0
    some (.vFp (.misc (.sveDiv unsigned bits (field w 10 3)
      (regField w 0) (regField w 5))))
  else if (w &&& 0xFF1EE000) = 0x04160000 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    let unsigned := ((w >>> 16) &&& (1 : UInt32)) != 0
    some (.vFp (.misc (.smeZtOp (.sveDivRev unsigned bits (field w 10 3)
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFF20C000) = 0x0400C000 then
    let isSub := ((w >>> 13) &&& (1 : UInt32)) != 0
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    some (.vFp (.misc (.sveMad isSub bits (field w 10 3)
      (regField w 0) (regField w 16) (regField w 5))))
  else if (w &&& 0xFF20E000) = 0x04004000 || (w &&& 0xFF20E000) = 0x04006000 then
    let isSub := (w &&& 0xFF20E000) = 0x04006000
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    some (.vFp (.misc (.sveMla isSub bits (field w 10 3)
      (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFFE0FC00) = 0x05202000 then
    let imm := field w 16 5
    let szLog? : Option UInt32 :=
      if (imm &&& (1 : UInt32)) != 0 then some 0
      else if (imm &&& (2 : UInt32)) != 0 then some 1
      else if (imm &&& (4 : UInt32)) != 0 then some 2
      else if (imm &&& (8 : UInt32)) != 0 then some 3
      else none
    match szLog? with
    | some l =>
        let bits : UInt32 := if l == 0 then 8 else if l == 1 then 16
          else if l == 2 then 32 else 64
        let index := imm >>> (l + 1)
        some (.vFp (.misc (.sveDupLane bits (regField w 0) (regField w 5) index)))
    | none => none
  else if (w &&& 0xFFE0E000) = 0x05200000 then
    let index := (field w 10 3) ||| (field w 16 5 <<< 3)
    some (.vFp (.misc (.sveExt (regField w 0) (regField w 5) index)))
  else if (w &&& 0xFFE0FC00) = 0x04203800 then
    some (.vFp (.misc (.sveEor3 (regField w 0) (regField w 16) (regField w 5))))
  else if (w &&& 0xFFE0FC00) = 0x04203C00 then
    some (.vFp (.misc (.sveBitwise .bsl (regField w 0) (regField w 16) (regField w 5))))
  else if (w &&& 0xFFE0FC00) = 0x04603C00 then
    some (.vFp (.misc (.sveBitwise .bsl1n (regField w 0) (regField w 16) (regField w 5))))
  else if (w &&& 0xFFE0FC00) = 0x04A03C00 then
    some (.vFp (.misc (.sveBitwise .bsl2n (regField w 0) (regField w 16) (regField w 5))))
  else if (w &&& 0xFFE0FC00) = 0x04E03C00 then
    some (.vFp (.misc (.sveBitwise .nbsl (regField w 0) (regField w 16) (regField w 5))))
  else if (w &&& 0xFFE0FC00) = 0x04603800 then
    some (.vFp (.misc (.sveBitwise .bcax (regField w 0) (regField w 16) (regField w 5))))
  else if (w &&& 0xFF3EE000) = 0x04102000 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    some (.vFp (.misc (.sveMovprfx bits (field w 10 3) (((w >>> 16) &&& 1) != 0)
      (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFFFC00) = 0x0420BC00 then
    some (.vFp (.misc (.sveMovprfxUnpred (regField w 0) (regField w 5))))
  else if (w &&& 0xFF20C000) = 0x04000000 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    let opc := field w 16 5
    let op? : Option SvePredBinKind :=
      if opc = 0 then some .add
      else if opc = 1 then some .sub
      else if opc = 8 then some .smax
      else if opc = 9 then some .umax
      else if opc = 0xA then some .smin
      else if opc = 0xB then some .umin
      else if opc = 0x18 then some .orr
      else if opc = 0x19 then some .eor
      else if opc = 0x1A then some .and
      else none
    if opc == 3 then
      some (.vFp (.misc (.smeZtOp (.svePredSubr bits (field w 10 4)
        (regField w 0) (regField w 5)))))
    else
      match op? with
      | some op => some (.vFp (.misc (.svePredBin (field w 10 4) bits op
          (regField w 0) (regField w 5))))
      | none => none
  else if (w &&& 0xFF3EC000) = 0x2520C000 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    let isSub := ((w >>> 16) &&& 1) != 0
    let shift8 := ((w >>> 13) &&& 1) != 0
    some (.vFp (.misc (.sveImmArith isSub shift8 bits
      (regField w 0) (field w 5 8))))
  else if (w &&& 0xFFFFC21F) = 0x2550C000 then
    some (.vFp (.misc (.svePtest (field w 10 4) (field w 5 4))))
  else if (w &&& 0xFF20F400) = 0x25201400 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    let signed := ((w >>> 11) &&& 1) == 0
    let orEqual := ((w >>> 4) &&& 1) != 0
    some (.vFp (.misc (.sveWhile signed orEqual bits
      (field w 0 4) (regField w 5) (regField w 16))))
  else if (w &&& 0xFF20FC00) = 0x04204C00 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    some (.vFp (.misc (.sveIndex bits
      (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFF20E000) = 0x4500E000 then
    let op := field w 10 3
    if op != 2 && op != 3 && op != 4 && op != 5 then none
    else
      let szField := field w 22 2
      let decoded? : Option (UInt32 × UInt32) :=
        if szField == 0 then
          if ((w >>> 20) &&& (1 : UInt32)) != 0 then
            some (16, (w >>> 16) &&& (0xF : UInt32))
          else some (8, (w >>> 16) &&& (0x7 : UInt32))
        else if szField == 1 then some (32, (w >>> 16) &&& (0x1F : UInt32))
        else if (szField &&& (2 : UInt32)) != 0 then
          some (64, ((w >>> 16) &&& (0x1F : UInt32)) |||
            (((w >>> 22) &&& (1 : UInt32)) <<< 5))
        else none
      match decoded? with
      | none => none
      | some (bits, encAmt) =>
          if op == 5 then
            some (.vFp (.misc (.sveShiftInsert true bits
              (regField w 0) (regField w 5) encAmt)))
          else
            let amount := bits - encAmt
            if op == 4 then
              some (.vFp (.misc (.sveShiftInsert false bits
                (regField w 0) (regField w 5) amount)))
            else
              some (.vFp (.misc (.sveShiftAcc (op == 3) bits
                (regField w 0) (regField w 5) amount)))
  else if (w &&& 0xFF20F000) = 0x04209000 then
    let op := field w 10 2
    let kind? : Option SveShiftKind :=
      if op == 0 then some .asr else if op == 1 then some .lsr
      else if op == 3 then some .lsl else none
    let szField := field w 22 2
    let decoded? : Option (UInt32 × UInt32) :=
      if szField == 0 then
        if ((w >>> 20) &&& (1 : UInt32)) != 0 then
          some (16, (w >>> 16) &&& (0xF : UInt32))
        else some (8, (w >>> 16) &&& (0x7 : UInt32))
      else if szField == 1 then some (32, (w >>> 16) &&& (0x1F : UInt32))
      else if (szField &&& (2 : UInt32)) != 0 then
        some (64, ((w >>> 16) &&& (0x1F : UInt32)) |||
          (((w >>> 22) &&& (1 : UInt32)) <<< 5))
      else none
    match kind?, decoded? with
    | some kind, some (bits, encAmt) =>
        let amount := if kind == .lsl then encAmt else bits - encAmt
        some (.vFp (.misc (.sveShift kind bits (regField w 0) (regField w 5) amount)))
    | _, _ => none
  else if (w &&& 0xFF20F000) = 0x04206000 then
    let mulOp := field w 10 2
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    if mulOp == 0 then
      some (.vFp (.misc (.sveMul bits (regField w 0) (regField w 5) (regField w 16))))
    else if mulOp == 2 then
      some (.vFp (.misc (.sveMulh true bits
        (regField w 0) (regField w 5) (regField w 16))))
    else if mulOp == 3 then
      some (.vFp (.misc (.sveMulh false bits
        (regField w 0) (regField w 5) (regField w 16))))
    else none
  else if (w &&& 0xFF20F800) = 0x45006000 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let bits : UInt32 := if sz == 1 then 16 else if sz == 2 then 32 else 64
      let top := ((w >>> 10) &&& 1) != 0
      some (.vFp (.misc (.sveSqdmull top bits
        (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFF20F000) = 0x44006000 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let bits : UInt32 := if sz == 1 then 16 else if sz == 2 then 32 else 64
      let top := ((w >>> 10) &&& 1) != 0
      let subtract := ((w >>> 11) &&& 1) != 0
      some (.vFp (.misc (.sveSqdmlal subtract top bits
        (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFF20F000) = 0x45007000 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let bits : UInt32 := if sz == 1 then 16 else if sz == 2 then 32 else 64
      let top := ((w >>> 10) &&& 1) != 0
      let unsigned := ((w >>> 11) &&& 1) != 0
      some (.vFp (.misc (.sveMull unsigned top bits
        (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFF20F000) = 0x04207000 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    let rounding := ((w >>> 10) &&& 1) != 0
    some (.vFp (.misc (.sveSqdmulh rounding bits
      (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFF20E000) = 0x44004000 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let bits : UInt32 := if sz == 1 then 16 else if sz == 2 then 32 else 64
      let top := ((w >>> 10) &&& 1) != 0
      let unsigned := ((w >>> 11) &&& 1) != 0
      let subtract := ((w >>> 12) &&& 1) != 0
      some (.vFp (.misc (.sveMlal unsigned subtract top bits
        (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFF20F000) = 0x44007000 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    let isSub := ((w >>> 10) &&& 1) != 0
    some (.vFp (.misc (.sveSqrdml isSub bits
      (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFFE0F000) = 0x65400000 ||
      (w &&& 0xFFE0F000) = 0x65800000 || (w &&& 0xFFE0F000) = 0x65C00000 then
    let sz := field w 22 2
    let size : VecSize := if sz == 1 then .h8 else if sz == 3 then .d2 else .s4
    let opBits := field w 10 2
    let op? : Option VecFpBinKind :=
      if opBits == 0 then some .fadd
      else if opBits == 1 then some .fsub
      else if opBits == 2 then some .fmul
      else none
    match op? with
    | some op => some (.vFp (.misc (.sveFpBin size op
        (regField w 0) (regField w 5) (regField w 16))))
    | none => none
  else if (w &&& 0xFF3FE000) = 0x650C8000 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let bits : UInt32 := if sz == 1 then 16 else if sz == 2 then 32 else 64
      some (.vFp (.misc (.sveFdivr bits (field w 10 3)
        (regField w 0) (regField w 5))))
  else if (w &&& 0xFF3FE000) = 0x650A8000 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let bits : UInt32 := if sz == 1 then 16 else if sz == 2 then 32 else 64
      some (.vFp (.misc (.sveFmulx bits (field w 10 3)
        (regField w 0) (regField w 5))))
  else if (w &&& 0xFF3FE000) = 0x65088000 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let bits : UInt32 := if sz == 1 then 16 else if sz == 2 then 32 else 64
      some (.vFp (.misc (.sveFabd bits (field w 10 3)
        (regField w 0) (regField w 5))))
  else if (w &&& 0xFF20E000) = 0x65008000 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let opBits := field w 16 5
      let op? : Option VecFpBinKind :=
        if opBits == 0 then some .fadd
        else if opBits == 1 then some .fsub
        else if opBits == 2 then some .fmul
        else if opBits == 13 then some .fdiv
        else if opBits == 6 then some .fmax
        else if opBits == 7 then some .fmin
        else if opBits == 4 then some .fmaxnm
        else if opBits == 5 then some .fminnm
        else none
      match op? with
      | none => none
      | some op =>
          let size : VecSize := if sz == 1 then .h8 else if sz == 3 then .d2 else .s4
          some (.vFp (.misc (.sveFpPredBin size op
            (field w 10 3) (regField w 0) (regField w 5))))
  else if (w &&& 0xFF20E000) = 0x64008000 then
    let sz := field w 22 2
    if sz == 0 then none
    else
      let opBits := field w 16 5
      let op? : Option VecFpBinKind :=
        if opBits == 0x10 then some .fadd
        else if opBits == 0x14 then some .fmaxnm
        else if opBits == 0x15 then some .fminnm
        else if opBits == 0x16 then some .fmax
        else if opBits == 0x17 then some .fmin
        else none
      match op? with
      | none => none
      | some op =>
          let size : VecSize := if sz == 1 then .h8 else if sz == 3 then .d2 else .s4
          some (.vFp (.misc (.sveFpPair op size
            (field w 10 3) (regField w 0) (regField w 5))))
  else if (w &&& 0xFF200000) = 0x24200000 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    let opHi := ((w >>> 13) &&& (1 : UInt32)) != 0
    let strict := ((w >>> 4) &&& (1 : UInt32)) != 0
    let kind : SveCmpKind :=
      if !opHi && !strict then .hs
      else if !opHi && strict then .hi
      else if opHi && !strict then .lo
      else .ls
    some (.vFp (.misc (.sveCmpImm kind true bits (field w 0 4)
      (field w 10 3) (regField w 5) (field w 14 7))))
  else if (w &&& 0xFF200000) = 0x25000000 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    let op := field w 13 3
    let strict := ((w >>> 4) &&& (1 : UInt32)) != 0
    let kind? : Option SveCmpKind :=
      if op == 0 then some (if strict then .gt else .ge)
      else if op == 1 then some (if strict then .le else .lt)
      else if op == 4 then some (if strict then .ne else .eq)
      else none
    match kind? with
    | none => none
    | some kind =>
        some (.vFp (.misc (.sveCmpImm kind false bits (field w 0 4)
          (field w 10 3) (regField w 5) (field w 16 5))))
  else if (w &&& 0xFF20E010) = 0x2400A000 || (w &&& 0xFF20E010) = 0x2400A010
      || (w &&& 0xFF20E010) = 0x24008000 || (w &&& 0xFF20E010) = 0x24008010
      || (w &&& 0xFF20E010) = 0x24000000 || (w &&& 0xFF20E010) = 0x24000010 then
    let fixed := w &&& 0xFF20E010
    let kind? : Option SveCmpKind :=
      if fixed = 0x2400A000 then some .eq
      else if fixed = 0x2400A010 then some .ne
      else if fixed = 0x24008000 then some .ge
      else if fixed = 0x24008010 then some .gt
      else if fixed = 0x24000000 then some .hs
      else if fixed = 0x24000010 then some .hi
      else none
    match kind? with
    | some kind =>
        let sz := field w 22 2
        let bits : UInt32 :=
          if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
        some (.vFp (.misc (.sveCmp kind bits (field w 0 4) (field w 10 3)
          (regField w 5) (regField w 16))))
    | none => none
  else if (w &&& 0xFF200000) = 0x24000000 then
    let sz := field w 22 2
    if sz == 3 then none
    else
      let bits : UInt32 := if sz == 0 then 8 else if sz == 1 then 16 else 32
      let op := field w 13 3
      let strict := ((w >>> 4) &&& (1 : UInt32)) != 0
      let kind? : Option SveCmpKind :=
        if op == 1 then some (if strict then .ne else .eq)
        else if op == 2 then some (if strict then .gt else .ge)
        else if op == 3 then some (if strict then .le else .lt)
        else if op == 6 then some (if strict then .hi else .hs)
        else if op == 7 then some (if strict then .ls else .lo)
        else none
      match kind? with
      | none => none
      | some kind =>
          some (.vFp (.misc (.sveCmpWide kind bits (field w 0 4)
            (field w 10 3) (regField w 5) (regField w 16))))
  else if (w &&& 0xFFFF9FF8) = 0xC00C0000 then
    let wv := x (8 + (field w 13 2).toNat)
    let offset := field w 0 3
    some (.vFp (.misc (.smeZtOp (.zeroZa 1 2 wv offset))))
  else if (w &&& 0xFFFF9FF8) = 0xC00E0000 then
    let wv := x (8 + (field w 13 2).toNat)
    let offset := field w 0 3
    some (.vFp (.misc (.smeZtOp (.zeroZa 1 4 wv offset))))
  else if (w &&& 0xFFFF9FF8) = 0xC00C8000 then
    let wv := x (8 + (field w 13 2).toNat)
    let offset := (field w 0 3) <<< 1
    some (.vFp (.misc (.smeZtOp (.zeroZa 2 1 wv offset))))
  else if (w &&& 0xFFFF9FFC) = 0xC00D0000 then
    let wv := x (8 + (field w 13 2).toNat)
    let offset := (field w 0 2) <<< 1
    some (.vFp (.misc (.smeZtOp (.zeroZa 2 2 wv offset))))
  else if (w &&& 0xFFFF9FFC) = 0xC00D8000 then
    let wv := x (8 + (field w 13 2).toNat)
    let offset := (field w 0 2) <<< 1
    some (.vFp (.misc (.smeZtOp (.zeroZa 2 4 wv offset))))
  else if (w &&& 0xFFFF9FFC) = 0xC00E8000 then
    let wv := x (8 + (field w 13 2).toNat)
    let offset := (field w 0 2) <<< 2
    some (.vFp (.misc (.smeZtOp (.zeroZa 4 1 wv offset))))
  else if (w &&& 0xFFFF9FFE) = 0xC00F0000 then
    let wv := x (8 + (field w 13 2).toNat)
    let offset := (field w 0 1) <<< 2
    some (.vFp (.misc (.smeZtOp (.zeroZa 4 2 wv offset))))
  else if (w &&& 0xFFFF9FFE) = 0xC00F8000 then
    let wv := x (8 + (field w 13 2).toNat)
    let offset := (field w 0 1) <<< 2
    some (.vFp (.misc (.smeZtOp (.zeroZa 4 4 wv offset))))
  else if (w &&& 0xFFFF9F01) = 0xC0060A00 then
    let wv := x (8 + (field w 13 2).toNat)
    let offset := field w 5 3
    let zBase := x ((field w 1 4).toNat * 2)
    some (.vFp (.misc (.smeZtOp (.movazArray 2 wv offset zBase))))
  else if (w &&& 0xFFFF9F03) = 0xC0060E00 then
    let wv := x (8 + (field w 13 2).toNat)
    let offset := field w 5 3
    let zBase := x ((field w 2 3).toNat * 4)
    some (.vFp (.misc (.smeZtOp (.movazArray 4 wv offset zBase))))
  else if (w &&& 0xFFFF9F01) = 0xC0060800 then
    let wv := x (8 + (field w 13 2).toNat)
    let offset := field w 5 3
    let zBase := x ((field w 1 4).toNat * 2)
    some (.vFp (.misc (.smeZtOp (.movaArray false 2 wv offset zBase))))
  else if (w &&& 0xFFFF9F03) = 0xC0060C00 then
    let wv := x (8 + (field w 13 2).toNat)
    let offset := field w 5 3
    let zBase := x ((field w 2 3).toNat * 4)
    some (.vFp (.misc (.smeZtOp (.movaArray false 4 wv offset zBase))))
  else if (w &&& 0xFFFF9C38) = 0xC0040800 then
    let wv := x (8 + (field w 13 2).toNat)
    let offset := field w 0 3
    let zBase := x ((field w 6 4).toNat * 2)
    some (.vFp (.misc (.smeZtOp (.movaArray true 2 wv offset zBase))))
  else if (w &&& 0xFFFF9C78) = 0xC0040C00 then
    let wv := x (8 + (field w 13 2).toNat)
    let offset := field w 0 3
    let zBase := x ((field w 7 3).toNat * 4)
    some (.vFp (.misc (.smeZtOp (.movaArray true 4 wv offset zBase))))
  else if (w &&& 0xFF3F1C38) = 0xC0040000 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    let immBits := 3 - sz.toNat
    let comb := field w 0 3
    let tile := comb >>> UInt32.ofNat immBits
    let immMask : UInt32 := ((1 : UInt32) <<< UInt32.ofNat immBits) - 1
    let offset := (comb &&& immMask) <<< 1
    let vertical := ((w >>> 15) &&& (1 : UInt32)) != 0
    let wv := x (12 + (field w 13 2).toNat)
    let zBase := x ((field w 6 4).toNat * 2)
    some (.vFp (.misc (.smeZtOp (.movaMulti true 2 bits vertical tile wv offset zBase))))
  else if (w &&& 0xFF3F1C78) = 0xC0040400 then
    let sz := field w 22 2
    if sz != 3 && ((w >>> 2) &&& (1 : UInt32)) != 0 then none
    else
      let bits : UInt32 :=
        if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
      let combWidth : Nat := if sz == 3 then 3 else 2
      let comb := field w 0 combWidth
      let immBits : Nat := if sz.toNat >= 2 then 0 else 2 - sz.toNat
      let tile := comb >>> UInt32.ofNat immBits
      let immMask : UInt32 := ((1 : UInt32) <<< UInt32.ofNat immBits) - 1
      let offset := (comb &&& immMask) <<< 2
      let vertical := ((w >>> 15) &&& (1 : UInt32)) != 0
      let wv := x (12 + (field w 13 2).toNat)
      let zBase := x ((field w 7 3).toNat * 4)
      some (.vFp (.misc (.smeZtOp (.movaMulti true 4 bits vertical tile wv offset zBase))))
  else if (w &&& 0xFF3F1F01) = 0xC0060000 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    let immBits := 3 - sz.toNat
    let comb := field w 5 3
    let tile := comb >>> UInt32.ofNat immBits
    let immMask : UInt32 := ((1 : UInt32) <<< UInt32.ofNat immBits) - 1
    let offset := (comb &&& immMask) <<< 1
    let vertical := ((w >>> 15) &&& (1 : UInt32)) != 0
    let wv := x (12 + (field w 13 2).toNat)
    let zBase := x ((field w 1 4).toNat * 2)
    some (.vFp (.misc (.smeZtOp (.movaMulti false 2 bits vertical tile wv offset zBase))))
  else if (w &&& 0xFF3F1F03) = 0xC0060400 then
    let sz := field w 22 2
    if sz != 3 && ((w >>> 7) &&& (1 : UInt32)) != 0 then none
    else
      let bits : UInt32 :=
        if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
      let combWidth : Nat := if sz == 3 then 3 else 2
      let comb := field w 5 combWidth
      let immBits : Nat := if sz.toNat >= 2 then 0 else 2 - sz.toNat
      let tile := comb >>> UInt32.ofNat immBits
      let immMask : UInt32 := ((1 : UInt32) <<< UInt32.ofNat immBits) - 1
      let offset := (comb &&& immMask) <<< 2
      let vertical := ((w >>> 15) &&& (1 : UInt32)) != 0
      let wv := x (12 + (field w 13 2).toNat)
      let zBase := x ((field w 2 3).toNat * 4)
      some (.vFp (.misc (.smeZtOp (.movaMulti false 4 bits vertical tile wv offset zBase))))
  else if (w &&& 0xFF3F0000) = 0xC0020000 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    let immBits := 4 - sz.toNat
    let comb := field w 5 4
    let tile := comb >>> UInt32.ofNat immBits
    let immMask : UInt32 := ((1 : UInt32) <<< UInt32.ofNat immBits) - 1
    let imm := comb &&& immMask
    let vertical := ((w >>> 15) &&& (1 : UInt32)) != 0
    let wv := x (12 + (field w 13 2).toNat)
    if ((w >>> 9) &&& (1 : UInt32)) != 0 then
      some (.vFp (.misc (.smeMovaz bits vertical tile wv imm (regField w 0))))
    else
      some (.vFp (.misc (.smeMova false bits vertical tile wv imm
        (field w 10 3) (regField w 0))))
  else if (w &&& 0xFF3F0000) = 0xC0000000 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    let immBits := 4 - sz.toNat
    let comb := field w 0 4
    let tile := comb >>> UInt32.ofNat immBits
    let immMask : UInt32 := ((1 : UInt32) <<< UInt32.ofNat immBits) - 1
    let imm := comb &&& immMask
    let vertical := ((w >>> 15) &&& (1 : UInt32)) != 0
    let wv := x (12 + (field w 13 2).toNat)
    some (.vFp (.misc (.smeMova true bits vertical tile wv imm
      (field w 10 3) (regField w 5))))
  else if (w &&& 0xFFE00010) = 0xE0000000 then
    decodeSmeZaMem? w true 8
  else if (w &&& 0xFFE00010) = 0xE0200000 then
    decodeSmeZaMem? w false 8
  else if (w &&& 0xFFE00010) = 0xE0400000 then
    decodeSmeZaMem? w true 16
  else if (w &&& 0xFFE00010) = 0xE0600000 then
    decodeSmeZaMem? w false 16
  else if (w &&& 0xFFE00010) = 0xE0800000 then
    decodeSmeZaMem? w true 32
  else if (w &&& 0xFFE00010) = 0xE0A00000 then
    decodeSmeZaMem? w false 32
  else if (w &&& 0xFFE00010) = 0xE0C00000 then
    decodeSmeZaMem? w true 64
  else if (w &&& 0xFFE00010) = 0xE0E00000 then
    decodeSmeZaMem? w false 64
  else if (w &&& 0xFFE00010) = 0xE1C00000 then
    decodeSmeZaMem? w true 128
  else if (w &&& 0xFFE00010) = 0xE1E00000 then
    decodeSmeZaMem? w false 128
  else if (w &&& 0xFFFF9C10) = 0xE1000000 then
    decodeSmeArrayMem? w false
  else if (w &&& 0xFFFF9C10) = 0xE1200000 then
    decodeSmeArrayMem? w true
  else if (w &&& 0xFF20F800) = 0x0420E000 then
    let sz := field w 22 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    let isIncDec := ((w >>> 20) &&& 1) != 0
    let isDec := ((w >>> 10) &&& 1) != 0
    some (.vFp (.misc (.sveCount isIncDec isDec bits (regField w 0)
      (field w 5 5) (field w 16 4))))
  else if (w &&& 0xFFE0E000) = 0xA4004000 then
    some (.vFp (.misc (.sveContigScalar false 8 (regField w 0) (regField w 5)
      (regField w 16) (field w 10 3))))
  else if (w &&& 0xFFE0E000) = 0xA4A04000 then
    some (.vFp (.misc (.sveContigScalar false 16 (regField w 0) (regField w 5)
      (regField w 16) (field w 10 3))))
  else if (w &&& 0xFFE0E000) = 0xA5404000 then
    some (.vFp (.misc (.sveContigScalar false 32 (regField w 0) (regField w 5)
      (regField w 16) (field w 10 3))))
  else if (w &&& 0xFFE0E000) = 0xA5E04000 then
    some (.vFp (.misc (.sveContigScalar false 64 (regField w 0) (regField w 5)
      (regField w 16) (field w 10 3))))
  else if (w &&& 0xFFE0E000) = 0xE4004000 then
    some (.vFp (.misc (.sveContigScalar true 8 (regField w 0) (regField w 5)
      (regField w 16) (field w 10 3))))
  else if (w &&& 0xFFE0E000) = 0xE4A04000 then
    some (.vFp (.misc (.sveContigScalar true 16 (regField w 0) (regField w 5)
      (regField w 16) (field w 10 3))))
  else if (w &&& 0xFFE0E000) = 0xE5404000 then
    some (.vFp (.misc (.sveContigScalar true 32 (regField w 0) (regField w 5)
      (regField w 16) (field w 10 3))))
  else if (w &&& 0xFFE0E000) = 0xE5E04000 then
    some (.vFp (.misc (.sveContigScalar true 64 (regField w 0) (regField w 5)
      (regField w 16) (field w 10 3))))
  else if (w &&& 0xFFA00000) = 0x65A00000 ||
      (w &&& 0xFFA00000) = 0x65200000 then
    let op := field w 13 3
    let kind? : Option SveFpFmaKind :=
      if op == 0 then some .fmla else if op == 1 then some .fmls
      else if op == 2 then some .fnmla else if op == 3 then some .fnmls
      else if op == 4 then some .fmad else if op == 5 then some .fmsb
      else if op == 6 then some .fnmad else if op == 7 then some .fnmsb
      else none
    match kind? with
    | none => none
    | some kind =>
        let sz := field w 22 2
        let bits : UInt32 := if sz == 1 then 16 else if sz == 3 then 64 else 32
        some (.vFp (.misc (.sveFpFma kind bits
          (field w 10 3) (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFFA04000) = 0x65804000 then
    let opbits := (if ((w >>> 4) &&& 1) != 0 then (1 : UInt32) else 0) |||
      (if ((w >>> 13) &&& 1) != 0 then (2 : UInt32) else 0) |||
      (if ((w >>> 15) &&& 1) != 0 then (4 : UInt32) else 0)
    let kind? : Option SveFpCmpKind :=
      if opbits == 0 then some .ge else if opbits == 1 then some .gt
      else if opbits == 2 then some .eq else if opbits == 3 then some .ne
      else if opbits == 4 then some .uo
      else if opbits == 5 then some .acge else if opbits == 7 then some .acgt
      else none
    match kind? with
    | none => none
    | some kind =>
        let isDouble := ((w >>> 22) &&& 1) != 0
        some (.vFp (.misc (.sveFpCmp kind (if isDouble then 64 else 32)
          (field w 0 4) (field w 10 3) (regField w 5) (regField w 16))))
  else if (w &&& 0xFFF0E000) = 0xA400A000 then
    decodeSveContig? false 8 w
  else if (w &&& 0xFFF0E000) = 0xA4A0A000 then
    decodeSveContig? false 16 w
  else if (w &&& 0xFFF0E000) = 0xA540A000 then
    decodeSveContig? false 32 w
  else if (w &&& 0xFFF0E000) = 0xA5E0A000 then
    decodeSveContig? false 64 w
  else if (w &&& 0xFFF0E000) = 0xE400E000 then
    decodeSveContig? true 8 w
  else if (w &&& 0xFFF0E000) = 0xE4A0E000 then
    decodeSveContig? true 16 w
  else if (w &&& 0xFFF0E000) = 0xE540E000 then
    decodeSveContig? true 32 w
  else if (w &&& 0xFFF0E000) = 0xE5E0E000 then
    decodeSveContig? true 64 w
  else if (w &&& 0xFFF0E000) = 0xA400E000 then
    decodeSveContigNt? false 8 w
  else if (w &&& 0xFFF0E000) = 0xA480E000 then
    decodeSveContigNt? false 16 w
  else if (w &&& 0xFFF0E000) = 0xA500E000 then
    decodeSveContigNt? false 32 w
  else if (w &&& 0xFFF0E000) = 0xA580E000 then
    decodeSveContigNt? false 64 w
  else if (w &&& 0xFFF0E000) = 0xE410E000 then
    decodeSveContigNt? true 8 w
  else if (w &&& 0xFFF0E000) = 0xE490E000 then
    decodeSveContigNt? true 16 w
  else if (w &&& 0xFFF0E000) = 0xE510E000 then
    decodeSveContigNt? true 32 w
  else if (w &&& 0xFFF0E000) = 0xE590E000 then
    decodeSveContigNt? true 64 w
  else if (w &&& 0xFE10E000) = 0xA400E000 && field w 21 2 != 0 then
    let nreg := field w 21 2 + 1
    let sz := ((w >>> 23) &&& (1 : UInt32)) ||| (((w >>> 24) &&& (1 : UInt32)) <<< 1)
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    some (.vFp (.misc (.sveContigMulti 0 nreg bits (regField w 0) (regField w 5)
      (field w 10 3) false (x 0) (field w 16 4))))
  else if (w &&& 0xFE00E000) = 0xA400C000 && field w 21 2 != 0 then
    if field w 16 5 == 31 then none
    else
      let nreg := field w 21 2 + 1
      let sz := ((w >>> 23) &&& (1 : UInt32)) ||| (((w >>> 24) &&& (1 : UInt32)) <<< 1)
      let bits : UInt32 :=
        if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
      some (.vFp (.misc (.sveContigMulti 0 nreg bits (regField w 0) (regField w 5)
        (field w 10 3) true (regField w 16) 0)))
  else if (w &&& 0xFE10E000) = 0xE410E000 && field w 21 2 != 0 then
    let nreg := field w 21 2 + 1
    let sz := ((w >>> 23) &&& (1 : UInt32)) ||| (((w >>> 24) &&& (1 : UInt32)) <<< 1)
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    some (.vFp (.misc (.sveContigMulti 1 nreg bits (regField w 0) (regField w 5)
      (field w 10 3) false (x 0) (field w 16 4))))
  else if (w &&& 0xFE00E000) = 0xE4006000 && field w 21 2 != 0 then
    if field w 16 5 == 31 then none
    else
      let nreg := field w 21 2 + 1
      let sz := ((w >>> 23) &&& (1 : UInt32)) ||| (((w >>> 24) &&& (1 : UInt32)) <<< 1)
      let bits : UInt32 :=
        if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
      some (.vFp (.misc (.sveContigMulti 1 nreg bits (regField w 0) (regField w 5)
        (field w 10 3) true (regField w 16) 0)))
  else if (w &&& 0xFFE0E000) = 0xA400C000 then
    some (.vFp (.misc (.sveContigNtScalar false 8 (regField w 0) (regField w 5)
      (regField w 16) (field w 10 3))))
  else if (w &&& 0xFFE0E000) = 0xA480C000 then
    some (.vFp (.misc (.sveContigNtScalar false 16 (regField w 0) (regField w 5)
      (regField w 16) (field w 10 3))))
  else if (w &&& 0xFFE0E000) = 0xA500C000 then
    some (.vFp (.misc (.sveContigNtScalar false 32 (regField w 0) (regField w 5)
      (regField w 16) (field w 10 3))))
  else if (w &&& 0xFFE0E000) = 0xA580C000 then
    some (.vFp (.misc (.sveContigNtScalar false 64 (regField w 0) (regField w 5)
      (regField w 16) (field w 10 3))))
  else if (w &&& 0xFFE0E000) = 0xE4006000 then
    some (.vFp (.misc (.sveContigNtScalar true 8 (regField w 0) (regField w 5)
      (regField w 16) (field w 10 3))))
  else if (w &&& 0xFFE0E000) = 0xE4806000 then
    some (.vFp (.misc (.sveContigNtScalar true 16 (regField w 0) (regField w 5)
      (regField w 16) (field w 10 3))))
  else if (w &&& 0xFFE0E000) = 0xE5006000 then
    some (.vFp (.misc (.sveContigNtScalar true 32 (regField w 0) (regField w 5)
      (regField w 16) (field w 10 3))))
  else if (w &&& 0xFFE0E000) = 0xE5806000 then
    some (.vFp (.misc (.sveContigNtScalar true 64 (regField w 0) (regField w 5)
      (regField w 16) (field w 10 3))))
  else if (w &&& 0xFF800000) = 0xD2800000 then
    some (.movz (regField w 0) (field w 5 16) (field w 21 2))
  else if (w &&& 0xFF800000) = 0xF2800000 then
    some (.movk (regField w 0) (field w 5 16) (field w 21 2))
  else if (w &&& 0xFF800000) = 0x92800000 then
    some (.movn (regField w 0) (field w 5 16) (field w 21 2))
  else if (w &&& 0xFF800000) = 0x52800000 then
    some (.movzW (regField w 0) (field w 5 16) (field w 21 2))
  else if (w &&& 0xFF800000) = 0x72800000 then
    some (.movkW (regField w 0) (field w 5 16) (field w 21 2))
  else if (w &&& 0xFF800000) = 0x12800000 then
    some (.movnW (regField w 0) (field w 5 16) (field w 21 2))
  else if (w &&& 0xFF800000) = 0x12000000 then
    let n := field w 22 1
    let immr := field w 16 6
    let imms := field w 10 6
    if n = 0 && (bitMaskImm? 0 immr imms).isSome then
      some (.vFp (.misc (.logicImmW .and (regField w 0) (regField w 5) 0 immr imms)))
    else none
  else if (w &&& 0xFF800000) = 0x32000000 then
    let n := field w 22 1
    let immr := field w 16 6
    let imms := field w 10 6
    if n = 0 && (bitMaskImm? 0 immr imms).isSome then
      some (.vFp (.misc (.logicImmW .orr (regField w 0) (regField w 5) 0 immr imms)))
    else none
  else if (w &&& 0xFF800000) = 0x52000000 then
    let n := field w 22 1
    let immr := field w 16 6
    let imms := field w 10 6
    if n = 0 && (bitMaskImm? 0 immr imms).isSome then
      some (.vFp (.misc (.logicImmW .eor (regField w 0) (regField w 5) 0 immr imms)))
    else none
  else if (w &&& 0xFF800000) = 0x72000000 then
    let n := field w 22 1
    let immr := field w 16 6
    let imms := field w 10 6
    if n = 0 && (bitMaskImm? 0 immr imms).isSome then
      some (.vFp (.misc (.logicImmW .ands (regField w 0) (regField w 5) 0 immr imms)))
    else none
  else if (w &&& 0xFF800000) = 0x92000000 then
    let n := field w 22 1
    let immr := field w 16 6
    let imms := field w 10 6
    if (bitMaskImm? n immr imms).isSome then
      some (.andImm (regField w 0) (regField w 5) n immr imms)
    else none
  else if (w &&& 0xFF800000) = 0xB2000000 then
    let n := field w 22 1
    let immr := field w 16 6
    let imms := field w 10 6
    if (bitMaskImm? n immr imms).isSome then
      some (.orrImm (regField w 0) (regField w 5) n immr imms)
    else none
  else if (w &&& 0xFF800000) = 0xD2000000 then
    let n := field w 22 1
    let immr := field w 16 6
    let imms := field w 10 6
    if (bitMaskImm? n immr imms).isSome then
      some (.eorImm (regField w 0) (regField w 5) n immr imms)
    else none
  else if (w &&& 0xFF800000) = 0xF2000000 then
    let n := field w 22 1
    let immr := field w 16 6
    let imms := field w 10 6
    if (bitMaskImm? n immr imms).isSome then
      some (.andsImm (regField w 0) (regField w 5) n immr imms)
    else none
  else if (w &&& 0x9F000000) = 0x10000000 then
    some (.adr (regField w 0) (((field w 5 19) <<< 2) ||| field w 29 2))
  else if (w &&& 0x9F000000) = 0x90000000 then
    some (.adrp (regField w 0) (((field w 5 19) <<< 2) ||| field w 29 2))
  else if (w &&& 0xFFC00000) = 0xD3400000 then
    some (.ubfm (regField w 0) (regField w 5) (field w 16 6) (field w 10 6))
  else if (w &&& 0xFFC00000) = 0x93400000 then
    some (.sbfm (regField w 0) (regField w 5) (field w 16 6) (field w 10 6))
  else if (w &&& 0xFFC00000) = 0x53000000 then
    some (.ubfmW (regField w 0) (regField w 5) (field w 16 6) (field w 10 6))
  else if (w &&& 0xFFC00000) = 0x13000000 then
    some (.sbfmW (regField w 0) (regField w 5) (field w 16 6) (field w 10 6))
  else if (w &&& 0xFFC00000) = 0xB3400000 then
    some (.vFp (.misc (.smeZtOp (.bfm (regField w 0) (regField w 5)
      (field w 16 6) (field w 10 6)))))
  else if (w &&& 0xFFC00000) = 0x33000000 then
    some (.vFp (.misc (.smeZtOp (.bfmW (regField w 0) (regField w 5)
      (field w 16 6) (field w 10 6)))))
  else if (w &&& 0xFFE00C00) = 0x1EE00C00 then
    match condOfNat? (field w 12 4).toNat with
    | some cond =>
        some (.vFp (.misc (.smeZtOp (.vFpScalarHFcsel
          (regField w 0) (regField w 5) (regField w 16) cond))))
    | none => none
  else if (w &&& 0xFFE01FE0) = 0x1EE01000 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarHFmovImm
      (field w 13 8) (regField w 0)))))
  else if (w &&& 0xFFE00C00) = 0x1E200C00 || (w &&& 0xFFE00C00) = 0x1E600C00 then
    match condOfNat? (field w 12 4).toNat with
    | some cond =>
        some (.vFp (.misc (.fcsel ((w &&& 0xFFE00C00) = 0x1E600C00)
          (regField w 0) (regField w 5) (regField w 16) cond)))
    | none => none
  else if (w &&& 0xFFE01FE0) = 0x1E201000 || (w &&& 0xFFE01FE0) = 0x1E601000 then
    some (.vFp (.misc (.fmovScalarImm ((w &&& 0xFFE01FE0) = 0x1E601000)
      (field w 13 8) (regField w 0))))
  else if (w &&& 0xFFBFFC00) = 0x1E200000 then
    decodeScalarCvtW w .ns
  else if (w &&& 0xFFBFFC00) = 0x1E210000 then
    decodeScalarCvtW w .nu
  else if (w &&& 0xFFBFFC00) = 0x1E240000 then
    decodeScalarCvtW w .as
  else if (w &&& 0xFFBFFC00) = 0x1E250000 then
    decodeScalarCvtW w .au
  else if (w &&& 0xFFBFFC00) = 0x1E280000 then
    decodeScalarCvtW w .ps
  else if (w &&& 0xFFBFFC00) = 0x1E290000 then
    decodeScalarCvtW w .pu
  else if (w &&& 0xFFBFFC00) = 0x1E300000 then
    decodeScalarCvtW w .ms
  else if (w &&& 0xFFBFFC00) = 0x1E310000 then
    decodeScalarCvtW w .mu
  else if (w &&& 0xFFBFFC00) = 0x1E380000 then
    decodeScalarCvtW w .zs
  else if (w &&& 0xFFBFFC00) = 0x1E390000 then
    decodeScalarCvtW w .zu
  else if (w &&& 0xFFFFFC00) = 0x1E220000 then
    some (.vFp (.misc (.scalarCvtW false false (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFFFC00) = 0x1E230000 then
    some (.vFp (.misc (.scalarCvtW true false (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFFFC00) = 0x1E620000 then
    some (.vFp (.misc (.scalarCvtW false true (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFFFC00) = 0x1E630000 then
    some (.vFp (.misc (.scalarCvtW true true (regField w 0) (regField w 5))))
  else if (w &&& 0xFFE0FC00) = 0x1E202800 then
    some (.faddS (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFE0FC00) = 0x1E203800 then
    some (.fsubS (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFE0FC00) = 0x1E200800 then
    some (.fmulS (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFE0FC00) = 0x1E208800 then
    some (.vFp (.misc (.smeZtOp (.fnmul 32
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0FC00) = 0x1E201800 then
    some (.fdivS (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFE0FC00) = 0x1E204800 then
    some (.fminmaxS .fmax (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFE0FC00) = 0x1E205800 then
    some (.fminmaxS .fmin (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFE0FC00) = 0x1E206800 then
    some (.fminmaxS .fmaxnm (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFE0FC00) = 0x1E207800 then
    some (.fminmaxS .fminnm (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFFFFC00) = 0x1E270000 then
    some (.fmovGprToS (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x1E260000 then
    some (.fmovSToGpr (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x1EE60000 then
    some (.vFp (.misc (.fmovHToGpr false (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFFFC00) = 0x9EE60000 then
    some (.vFp (.misc (.fmovHToGpr true (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFFFC00) = 0x1EE70000 then
    some (.vFp (.misc (.fmovGprToH false (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFFFC00) = 0x9EE70000 then
    some (.vFp (.misc (.fmovGprToH true (regField w 0) (regField w 5))))
  else if (w &&& 0xFFBE7C00) = 0x1E284000 then
    let isDouble := ((w >>> 22) &&& 1) != 0
    let wide := ((w >>> 16) &&& 1) != 0
    let roundingX := ((w >>> 15) &&& 1) != 0
    some (.vFp (.vFrintWide wide roundingX true
      (if isDouble then .d2 else .s2) (regField w 0) (regField w 5)))
  else if (w &&& 0x9FBFEC00) = 0x0E21E800 then
    let isDouble := ((w >>> 22) &&& 1) != 0
    let q := ((w >>> 30) &&& 1) != 0
    if isDouble && !q then none
    else
      let wide := ((w >>> 12) &&& 1) != 0
      let roundingX := ((w >>> 29) &&& 1) != 0
      let size : VecSize :=
        if isDouble then .d2
        else if q then .s4 else .s2
      some (.vFp (.vFrintWide wide roundingX false size
        (regField w 0) (regField w 5)))
  else if (w &&& 0xFFFFFC00) = 0x1E244000 then
    some (.frintS .n (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x1E24C000 then
    some (.frintS .p (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x1E254000 then
    some (.frintS .m (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x1E25C000 then
    some (.frintS .z (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x1E264000 then
    some (.frintS .a (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x1E274000 then
    some (.frintS .x (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x1E27C000 then
    some (.frintS .i (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x9E200000 then
    some (.fcvtIntS .ns (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x9E210000 then
    some (.fcvtIntS .nu (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x9E280000 then
    some (.fcvtIntS .ps (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x9E290000 then
    some (.fcvtIntS .pu (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x9E300000 then
    some (.fcvtIntS .ms (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x9E310000 then
    some (.fcvtIntS .mu (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x9E240000 then
    some (.fcvtIntS .as (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x9E250000 then
    some (.fcvtIntS .au (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x1E20C000 then
    some (.fabsS (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x1E214000 then
    some (.fnegS (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x1E21C000 then
    some (.fsqrtS (regField w 0) (regField w 5))
  else if (w &&& 0xFFE00C00) = 0x1E200400 then
    match condOfNat? (field w 12 4).toNat with
    | none => none
    | some c =>
        some (.vFp (.fccmp false (((w >>> 4) &&& (1 : UInt32)) != 0)
          (regField w 5) (regField w 16) (field w 0 4) c))
  else if (w &&& 0xFFFFFC1F) = 0x1E202018 then
    some (.vFp (.fcmpE false true (regField w 5) (x 0)))
  else if (w &&& 0xFFE0FC1F) = 0x1E202010 then
    some (.vFp (.fcmpE false false (regField w 5) (regField w 16)))
  else if (w &&& 0xFFFFFC1F) = 0x1E202008 then
    some (.fcmpZeroS (regField w 5))
  else if (w &&& 0xFFE0FC1F) = 0x1E202000 then
    some (.fcmpS (regField w 5) (regField w 16))
  else if (w &&& 0xFFFFFC00) = 0x9E220000 then
    some (.scvtfS (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x9E380000 then
    some (.fcvtzsS (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x9E390000 then
    some (.fcvtzuS (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x1E22C000 then
    some (.fcvtsd (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x1E624000 then
    some (.fcvtds (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x1E23C000 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarHCvt .hFromS
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFFC00) = 0x1E63C000 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarHCvt .hFromD
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFFC00) = 0x1E644000 then
    some (.frintN (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x1E64C000 then
    some (.frintP (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x1E654000 then
    some (.frintM (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x1E65C000 then
    some (.frintZ (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x1E664000 then
    some (.frintA (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x1E674000 then
    some (.frintX (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x1E67C000 then
    some (.frintI (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x9E600000 then
    some (.fcvtns (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x9E610000 then
    some (.fcvtnu (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x9E680000 then
    some (.fcvtps (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x9E690000 then
    some (.fcvtpu (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x9E700000 then
    some (.fcvtms (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x9E710000 then
    some (.fcvtmu (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x9E640000 then
    some (.fcvtas (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x9E650000 then
    some (.fcvtau (regField w 0) (regField w 5))
  else if (w &&& 0xFFE0FC00) = 0x1E602800 then
    some (.fadd (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFE0FC00) = 0x1E603800 then
    some (.fsub (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFE0FC00) = 0x1E600800 then
    some (.fmul (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFE0FC00) = 0x1E608800 then
    some (.vFp (.misc (.smeZtOp (.fnmul 64
      (regField w 0) (regField w 5) (regField w 16)))))
  else if (w &&& 0xFFE0FC00) = 0x1E601800 then
    some (.fdiv (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFFFFC00) = 0x1E60C000 then
    some (.fabs (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x1E614000 then
    some (.fneg (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x1E61C000 then
    some (.fsqrt (regField w 0) (regField w 5))
  else if (w &&& 0xFFE0FC00) = 0x1E604800 then
    some (.fmax (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFE0FC00) = 0x1E605800 then
    some (.fmin (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFE0FC00) = 0x1E606800 then
    some (.fmaxnm (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFE0FC00) = 0x1E607800 then
    some (.fminnm (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFE08000) = 0x1F400000 then
    some (.fmadd (regField w 0) (regField w 5) (regField w 16) (regField w 10))
  else if (w &&& 0xFFE08000) = 0x1F408000 then
    some (.fmsub (regField w 0) (regField w 5) (regField w 16) (regField w 10))
  else if (w &&& 0xFFE08000) = 0x1F600000 then
    some (.fnmadd (regField w 0) (regField w 5) (regField w 16) (regField w 10))
  else if (w &&& 0xFFE08000) = 0x1F608000 then
    some (.fnmsub (regField w 0) (regField w 5) (regField w 16) (regField w 10))
  else if (w &&& 0xFFE08000) = 0x1F000000 then
    some (.fmaddS (regField w 0) (regField w 5) (regField w 16) (regField w 10))
  else if (w &&& 0xFFE08000) = 0x1F008000 then
    some (.fmsubS (regField w 0) (regField w 5) (regField w 16) (regField w 10))
  else if (w &&& 0xFFE08000) = 0x1F200000 then
    some (.fnmaddS (regField w 0) (regField w 5) (regField w 16) (regField w 10))
  else if (w &&& 0xFFE08000) = 0x1F208000 then
    some (.fnmsubS (regField w 0) (regField w 5) (regField w 16) (regField w 10))
  else if (w &&& 0xFFE00C00) = 0x1E600400 then
    match condOfNat? (field w 12 4).toNat with
    | none => none
    | some c =>
        some (.vFp (.fccmp true (((w >>> 4) &&& (1 : UInt32)) != 0)
          (regField w 5) (regField w 16) (field w 0 4) c))
  else if (w &&& 0xFFFFFC1F) = 0x1E602018 then
    some (.vFp (.fcmpE true true (regField w 5) (x 0)))
  else if (w &&& 0xFFE0FC1F) = 0x1E602010 then
    some (.vFp (.fcmpE true false (regField w 5) (regField w 16)))
  else if (w &&& 0xFFFFFC1F) = 0x1E602008 then
    some (.fcmpZero (regField w 5))
  else if (w &&& 0xFFE0FC1F) = 0x1E602000 then
    some (.fcmp (regField w 5) (regField w 16))
  else if (w &&& 0xFFFFFC00) = 0x1E604000 then
    some (.fmovReg (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x9E670000 then
    some (.fmovGprToFp (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x9E660000 then
    some (.fmovFpToGpr (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x9E620000 then
    some (.scvtf (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x9E780000 then
    some (.fcvtzs (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x9E790000 then
    some (.fcvtzu (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x1E7E0000 then
    some (.vFp (.misc (.smeZtOp (.vFjcvtzs
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFFC00) = 0x1EE20000 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarHIntCvt .scvtfW
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFFC00) = 0x9EE20000 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarHIntCvt .scvtfX
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFFC00) = 0x1EE30000 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarHIntCvt .ucvtfW
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFFC00) = 0x9EE30000 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarHIntCvt .ucvtfX
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFFC00) = 0x1EF80000 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarHIntCvt .fcvtzsW
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFFC00) = 0x9EF80000 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarHIntCvt .fcvtzsX
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFFC00) = 0x1EF90000 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarHIntCvt .fcvtzuW
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFFC00) = 0x9EF90000 then
    some (.vFp (.misc (.smeZtOp (.vFpScalarHIntCvt .fcvtzuX
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFC00000) = 0x1EC00000 ||
      (w &&& 0xFFC00000) = 0x1FC00000 ||
      (w &&& 0xFFC00000) = 0x9EC00000 then
    decodeScalarH? w
  else if (w &&& 0xBF200000) = 0x0D000000 &&
      ((field w 13 3) == 0 || (field w 13 3) == 2 || (field w 13 3) == 4) then
    let sizeCode := field w 13 3
    let bit10 := ((w >>> 10) &&& (1 : UInt32)) != 0
    let size? : Option VecSize :=
      if sizeCode == 0 then some .b8
      else if sizeCode == 2 then some .h4
      else if sizeCode == 4 then (if bit10 then some .d2 else some .s2)
      else none
    match size? with
    | none => none
    | some size =>
        let q := field w 30 1
        let lane : UInt32 :=
          if size == .b8 then (q <<< 3) ||| field w 10 3
          else if size == .h4 then (q <<< 2) ||| field w 11 2
          else if size == .s2 then (q <<< 1) ||| field w 12 1
          else q
        let isLoad := ((w >>> 22) &&& (1 : UInt32)) != 0
        let isPost := ((w >>> 23) &&& (1 : UInt32)) != 0
        let rm := regField w 16
        let rt := regField w 0
        let rn := regField w 5
        some (.vFp (.misc (.structSingle isLoad 1 true lane size isPost rm rt rn)))
  else if (w &&& 0xBF200000) = 0x0C000000 then
    let q := field w 30 1
    let sz := field w 10 2
    match vecSizeOf? q sz with
    | none => none
    | some vs =>
        let opcode := field w 12 4
        let isLoad := ((w >>> 22) &&& 1) != 0
        let isPost := ((w >>> 23) &&& 1) != 0
        let rm := regField w 16
        let rt := regField w 0
        let rn := regField w 5
        if opcode = 7 then
          some (.vFp (.misc (.structSingle isLoad 1 false 0 vs isPost rm rt rn)))
        else if opcode = 10 then
          some (.vFp (.misc (.structSingle isLoad 2 false 0 vs isPost rm rt rn)))
        else if opcode = 6 then
          some (.vFp (.misc (.structSingle isLoad 3 false 0 vs isPost rm rt rn)))
        else if opcode = 2 then
          some (.vFp (.misc (.structSingle isLoad 4 false 0 vs isPost rm rt rn)))
        else if opcode = 8 then
          some (.vFp (.misc (.structPair isLoad vs isPost rm rt rn)))
        else if opcode = 4 then
          some (.vFp (.misc (.structGroup isLoad 3 vs isPost rm rt rn)))
        else if opcode = 0 then
          some (.vFp (.misc (.structGroup isLoad 4 vs isPost rm rt rn)))
        else none
  else if (w &&& 0xBF400000) = 0x0D400000 then
    let q := field w 30 1
    let sz := field w 10 2
    match vecSizeOf? q sz with
    | none => none
    | some vs =>
        let opcode := field w 12 4
        let even := ((w >>> 21) &&& 1) != 0
        let numRegs : UInt32 :=
          if opcode = 12 then (if even then 2 else 1)
          else if opcode = 14 then (if even then 4 else 3)
          else 0
        if numRegs = 0 then none
        else
          let isPost := ((w >>> 23) &&& 1) != 0
          let rm := regField w 16
          let rt := regField w 0
          let rn := regField w 5
          some (.vFp (.misc (.structReplicate numRegs vs isPost rm rt rn)))
  else if (w &&& 0x9F3FFC00) = 0x0E202800 || (w &&& 0x9F3FFC00) = 0x0E206800 then
    let sz := field w 22 2
    if sz != 3 then
      let srcBits : UInt32 := if sz == 0 then 8 else if sz == 1 then 16 else 32
      let isQ := ((w >>> 30) &&& 1) != 0
      let isU := ((w >>> 29) &&& 1) != 0
      let isAcc := ((w &&& 0x9F3FFC00) = 0x0E206800)
      some (.vFp (.misc (.pairwiseLong isU isAcc srcBits isQ (regField w 0) (regField w 5))))
    else none
  else if (w &&& 0xBFFFFC00) = 0x2E605800 then
    let size := if ((w >>> 30) &&& 1) != 0 then .b16 else .b8
    some (.vUnary size .rbit (regField w 0) (regField w 5))
  else if (w &&& 0xBFE0FC00) = 0x0E205800 then
    let size := if ((w >>> 30) &&& 1) != 0 then .b16 else .b8
    some (.vFp (.misc (.cnt size (regField w 0) (regField w 5))))
  else if (w &&& 0x9F3FFC00) = 0x0E200800 || (w &&& 0x9F3FFC00) = 0x0E201800 then
    let sz := field w 22 2
    let base := w &&& 0x9F3FFC00
    let blk : UInt32 :=
      if base = 0x0E201800 then 16
      else if ((w >>> 29) &&& 1) != 0 then 32 else 64
    let valid :=
      if blk = 64 then sz != 3
      else if blk = 32 then sz != 2 && sz != 3
      else sz == 0
    if valid then
      match vecSizeOf? (field w 30 1) sz with
      | some vs => some (.vFp (.misc (.revBlock blk vs (regField w 0) (regField w 5))))
      | none => none
    else none
  else if (w &&& 0x9F20FC00) = 0x0E200C00 || (w &&& 0x9F20FC00) = 0x0E202C00
      || (w &&& 0x9F20FC00) = 0x0E207400 || (w &&& 0x9F20FC00) = 0x0E207C00 then
    let op := field w 11 5
    let isU := ((w >>> 29) &&& 1) != 0
    let sz := field w 22 2
    match vecSizeOf? (field w 30 1) sz with
    | none => none
    | some vs =>
        if op = 1 then
          some (.vFp (.misc (.satBin vs (if isU then .uqadd else .sqadd)
            (regField w 0) (regField w 5) (regField w 16))))
        else if op = 5 then
          some (.vFp (.misc (.satBin vs (if isU then .uqsub else .sqsub)
            (regField w 0) (regField w 5) (regField w 16))))
        else if op = 14 && sz != 3 then
          some (.vFp (.misc (.satBin vs (if isU then .uabd else .sabd)
            (regField w 0) (regField w 5) (regField w 16))))
        else if op = 15 && sz != 3 then
          some (.vFp (.misc (.smeZtOp (.vAba isU vs
            (regField w 0) (regField w 5) (regField w 16)))))
        else none
  else if (w &&& 0xFFE0FC00) = 0x4E208400 then
    some (.vadd16b (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFE0FC00) = 0x6E208400 then
    some (.vsub16b (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFE0FC00) = 0x0E208400 then
    some (.vadd8b (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFE0FC00) = 0x2E208400 then
    some (.vsub8b (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFE0FC00) = 0x4EA08400 then
    some (.vadd4s (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFE0FC00) = 0x6EA08400 then
    some (.vsub4s (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFE0FC00) = 0x4EA09C00 then
    some (.vmul4s (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFE0FC00) = 0x4EE08400 then
    some (.vadd2d (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFE0FC00) = 0x6EE08400 then
    some (.vsub2d (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFFFFC00) = 0x5EF1B800 then
    some (.addpD (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x4E010C00 then
    some (.vdup16b (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x4E040C00 then
    some (.vdup4s (regField w 0) (regField w 5))
  else if (w &&& 0xBF3FFC00) = 0x2E213800 then
    let high := ((w >>> 30) &&& (1 : UInt32)) != 0
    let sz := field w 22 2
    let srcBits? : Option UInt32 :=
      if sz == 0 then some 8 else if sz == 1 then some 16
      else if sz == 2 then some 32 else none
    match srcBits? with
    | some srcBits =>
        some (.vFp (.misc (.vshll high srcBits (regField w 0) (regField w 5))))
    | none => none
  else if isVecSatNarrowKey (w &&& 0xBF3FFC00) then
    decodeVecSatNarrow? w
  else if isVecSatUnaryKey (w &&& 0xBF3FFC00) then
    decodeVecSatUnary? w
  else if isVecAddhnKey (w &&& 0xBF20FC00) then
    decodeVecAddhn? w
  else if (w &&& 0xBF3FFC00) = 0x0E212800 then
    let high := ((w >>> 30) &&& (1 : UInt32)) != 0
    let sz := field w 22 2
    let bits? : Option UInt32 :=
      if sz == 0 then some 8 else if sz == 1 then some 16 else if sz == 2 then some 32 else none
    match bits? with
    | some bits => some (.vFp (.misc (.vxtn high bits (regField w 0) (regField w 5))))
    | none => none
  else if (w &&& 0x9F20FC00) = 0x0E204C00
      || (w &&& 0x9F20FC00) = 0x0E205C00 then
    let base := w &&& 0x9F20FC00
    let size := field w 22 2
    let isU := ((w >>> 29) &&& 1) != 0
    let rounding := base == 0x0E205C00
    match vecSizeOf? (field w 30 1) size with
    | some vs =>
        some (.vFp (.misc (.smeZtOp (.vShiftSat isU rounding vs
          (regField w 0) (regField w 5) (regField w 16)))))
    | none => none
  else if (w &&& 0x9F20FC00) = 0x0E204400 then
    let q := ((w >>> 30) &&& (1 : UInt32)) != 0
    let size := field w 22 2
    let unsigned := ((w >>> 29) &&& (1 : UInt32)) != 0
    match vecSizeOf? (if q then 1 else 0) size with
    | some vs => some (.vFp (.misc (.vShiftVec unsigned vs (regField w 0) (regField w 5) (regField w 16))))
    | none => none
  else if (w &&& 0x9F20FC00) = 0x0E205400 then
    let q := ((w >>> 30) &&& (1 : UInt32)) != 0
    let size := field w 22 2
    let unsigned := ((w >>> 29) &&& (1 : UInt32)) != 0
    match vecSizeOf? (if q then 1 else 0) size with
    | some vs => some (.vFp (.misc (.smeZtOp (.vShiftVecRound unsigned vs
      (regField w 0) (regField w 5) (regField w 16)))))
    | none => none
  else if (w &&& 0xFFE0FC00) = 0x4E000C00 then
    let imm5 := field w 16 5
    let bits? : Option UInt32 :=
      if imm5 == 1 then some 8 else if imm5 == 2 then some 16
      else if imm5 == 4 then some 32 else if imm5 == 8 then some 64 else none
    match bits? with
    | some bits => some (.vFp (.misc (.vdupGpr bits (regField w 0) (regField w 5))))
    | none => none
  else if (w &&& 0xFFFFFC00) = 0x4F00E400 then
    some (.vzero16b (regField w 0))
  else if (w &&& 0xFFFFFFE0) = 0x6F00E400 then
    some (.vzero2d (regField w 0))
  else if (w &&& 0xFFE0FC00) = 0x4E201C00 then
    some (.vand16b (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFE0FC00) = 0x4E601C00 then
    some (.vbic16b (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFE0FC00) = 0x6E201C00 then
    some (.veor (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFE0FC00) = 0x4EA01C00 then
    some (.vorr (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFE0FC00) = 0x0E201C00 then
    some (.vFp (.misc (.vBitwiseQ0 0 (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFFE0FC00) = 0x0EA01C00 then
    some (.vFp (.misc (.vBitwiseQ0 1 (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFFE0FC00) = 0x2E201C00 then
    some (.vFp (.misc (.vBitwiseQ0 2 (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFFE0FC00) = 0x0E601C00 then
    some (.vFp (.misc (.vBitwiseQ0 3 (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFFE0FC00) = 0x6E601C00 then
    some (.vFp (.misc (.bitSelect .bsl (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFFE0FC00) = 0x6EA01C00 then
    some (.vFp (.misc (.bitSelect .bit (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFFE0FC00) = 0x6EE01C00 then
    some (.vFp (.misc (.bitSelect .bif (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xBFE0FC00) = 0x0E003C00 then
    decodeReadLane? w false
  else if (w &&& 0xBFE0FC00) = 0x0E002C00 then
    decodeReadLane? w true
  else if (w &&& 0xFFE0FC00) = 0x4E001C00 then
    decodeInsGpr? w
  else if (w &&& 0xFFE00400) = 0x6E000400 then
    decodeInsVec? w
  else if (w &&& 0x3F20FC00) = 0x0E001800 || (w &&& 0x3F20FC00) = 0x0E005800
      || (w &&& 0x3F20FC00) = 0x0E003800 || (w &&& 0x3F20FC00) = 0x0E007800
      || (w &&& 0x3F20FC00) = 0x0E002800 || (w &&& 0x3F20FC00) = 0x0E006800 then
    decodePerm? w
  else if (w &&& 0xFFFFFC00) = 0x0E217800 then
    some (.vFp (.misc (.smeZtOp (.vFpHWiden false
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFFC00) = 0x4E217800 then
    some (.vFp (.misc (.smeZtOp (.vFpHWiden true
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFFC00) = 0x0E216800 then
    some (.vFp (.misc (.smeZtOp (.vFpHNarrow false
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFFC00) = 0x4E216800 then
    some (.vFp (.misc (.smeZtOp (.vFpHNarrow true
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFFFFC00) = 0x0E617800 then
    some (.vFp (.misc (.fcvtl false (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFFFC00) = 0x4E617800 then
    some (.vFp (.misc (.fcvtl true (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFFFC00) = 0x7E616800 then
    some (.vFp (.vFcvtXN false true (regField w 0) (regField w 5)))
  else if (w &&& 0xBFFFFC00) = 0x2E616800 then
    let high := ((w >>> 30) &&& 1) != 0
    some (.vFp (.vFcvtXN high false (regField w 0) (regField w 5)))
  else if (w &&& 0xFFFFFC00) = 0x0E616800 then
    some (.vFp (.misc (.fcvtn false (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFFFC00) = 0x4E616800 then
    some (.vFp (.misc (.fcvtn true (regField w 0) (regField w 5))))
  else if ((w &&& 0xBF80FC00) = 0x0F00A400 || (w &&& 0xBF80FC00) = 0x2F00A400)
      && (w &&& 0x00380000) != 0 then
    decodeWidenShift? w
  else if (w &&& 0xFFFFFC00) = 0x5E21D800 || (w &&& 0xFFFFFC00) = 0x7E21D800
      || (w &&& 0xFFFFFC00) = 0x5EA1B800 || (w &&& 0xFFFFFC00) = 0x7EA1B800
      || (w &&& 0xFFFFFC00) = 0x5E61D800 || (w &&& 0xFFFFFC00) = 0x7E61D800
      || (w &&& 0xFFFFFC00) = 0x5EE1B800 || (w &&& 0xFFFFFC00) = 0x7EE1B800 then
    decodeSimdScalarCvt? w
  else if (w &&& 0xFFC00000) = 0xACC00000 then
    some (.vFp (.misc (.pairQLoad 128 .post (regField w 0) (regField w 10) (regField w 5) (field w 15 7))))
  else if (w &&& 0xFFC00000) = 0xAC800000 then
    some (.vFp (.misc (.pairQStore 128 .post (regField w 0) (regField w 10) (regField w 5) (field w 15 7))))
  else if (w &&& 0xFFC00000) = 0xADC00000 then
    some (.vFp (.misc (.pairQLoad 128 .pre (regField w 0) (regField w 10) (regField w 5) (field w 15 7))))
  else if (w &&& 0xFFC00000) = 0xAD800000 then
    some (.vFp (.misc (.pairQStore 128 .pre (regField w 0) (regField w 10) (regField w 5) (field w 15 7))))
  else if (w &&& 0x3F20FC00) = 0x0E20BC00 then
    match vecSizeOf? (field w 30 1) (field w 22 2) with
    | some vs => some (.vFp (.misc (.addp vs (regField w 0) (regField w 5) (regField w 16))))
    | none => none
  else if isFpPairKey (w &&& 0xBFE0FC00) then
    decodeFpPair? w
  else if isVecFpHBinKey (w &&& 0xBFE0FC00) then
    decodeVecFpHBin? w
  else if isVecFpHUnaryKey (w &&& 0xBFFFFC00) then
    decodeVecFpHUnary? w
  else if isVecFHCompareKey (w &&& 0xBFE0FC00) then
    decodeVecFHCompare? w
  else if isVecFHUnaryCvtKey (w &&& 0xBFFFFC00) then
    decodeVecFHUnaryCvt? w
  else if isVecFpCmpZeroKey (w &&& 0xBFFFFC00) then
    decodeVecFpCmpZero? w
  else if (w &&& 0xBFE00400) = 0x2E000000 then
    let q := field w 30 1
    let idx := field w 11 4
    let bytes := if q != 0 then 16 else 8
    if idx.toNat < bytes then
      some (.vFp (.misc (.ext (if q != 0 then .b16 else .b8) idx
        (regField w 0) (regField w 5) (regField w 16))))
    else none
  else if (w &&& 0xFFE0FC00) = 0x2F00E400 then
    let imm8 := (field w 16 3 <<< 5) ||| field w 5 5
    some (.vFp (.misc (.moviScalarD imm8 (regField w 0))))
  else if (w &&& 0x3F200800) = 0x3C200800 then
    let sz := field w 30 2
    let isQ := ((w >>> 23) &&& 1) != 0
    let bits? : Option UInt32 :=
      if isQ then
        if sz == 0 then some 128 else none
      else if sz == 2 then some 32
      else if sz == 3 then some 64
      else none
    match bits? with
    | none => none
    | some bits =>
        let isLoad := ((w >>> 22) &&& 1) != 0
        some (.vFp (.misc (.fpRegOffset bits isLoad (regField w 0) (regField w 5)
          (regField w 16) (field w 13 3) (((w >>> 12) &&& 1) != 0))))
  else if (w &&& 0xBFE00C00) = 0xBC400000 || (w &&& 0xBFE00C00) = 0xBC000000
      || (w &&& 0xBFE00C00) = 0xBC400400 || (w &&& 0xBFE00C00) = 0xBC000400
      || (w &&& 0xBFE00C00) = 0xBC400C00 || (w &&& 0xBFE00C00) = 0xBC000C00 then
    decodeFpMem? w
  else if (w &&& 0xBFFFFC00) = 0x0E30F800 then
    let q := field w 30 1
    some (.vFp (.misc (.reduce .fmaxv (if q != 0 then .h8 else .h4)
      (regField w 0) (regField w 5))))
  else if (w &&& 0xBFFFFC00) = 0x0EB0F800 then
    let q := field w 30 1
    some (.vFp (.misc (.reduce .fminv (if q != 0 then .h8 else .h4)
      (regField w 0) (regField w 5))))
  else if (w &&& 0xBFFFFC00) = 0x0E30C800 then
    let q := field w 30 1
    some (.vFp (.misc (.reduce .fmaxnmv (if q != 0 then .h8 else .h4)
      (regField w 0) (regField w 5))))
  else if (w &&& 0xBFFFFC00) = 0x0EB0C800 then
    let q := field w 30 1
    some (.vFp (.misc (.reduce .fminnmv (if q != 0 then .h8 else .h4)
      (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFFFC00) = 0x6E30F800 then
    some (.vFp (.misc (.reduce .fmaxv .s4 (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFFFC00) = 0x6EB0F800 then
    some (.vFp (.misc (.reduce .fminv .s4 (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFFFC00) = 0x6E30C800 then
    some (.vFp (.misc (.reduce .fmaxnmv .s4 (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFFFC00) = 0x6EB0C800 then
    some (.vFp (.misc (.reduce .fminnmv .s4 (regField w 0) (regField w 5))))
  else if (w &&& 0x9F3E0000) = 0x0E300000 then
    decodeReduce? w
  else if (w &&& 0xBFE0FC00) = 0x0E000400 then
    decodeDupLane? w
  else if (w &&& 0x9FF8FC00) = 0x0F00F400 then
    decodeFmovVecImm? w
  else if (w &&& 0xBFA0FC00) = 0x0E20D400 then
    vecFpBinDecode w .fadd
  else if (w &&& 0xBFA0FC00) = 0x0EA0D400 then
    vecFpBinDecode w .fsub
  else if (w &&& 0xBFA0FC00) = 0x2E20DC00 then
    vecFpBinDecode w .fmul
  else if (w &&& 0xBFA0FC00) = 0x2E20FC00 then
    vecFpBinDecode w .fdiv
  else if (w &&& 0xBFA0FC00) = 0x0EA0DC00 then
    match vecFpSizeOf? (field w 30 1) (field w 22 1) with
    | some vs => some (.vFp (.famaxMin true vs
        (regField w 0) (regField w 5) (regField w 16)))
    | none => none
  else if (w &&& 0xBFA0FC00) = 0x2EA0DC00 then
    match vecFpSizeOf? (field w 30 1) (field w 22 1) with
    | some vs => some (.vFp (.famaxMin false vs
        (regField w 0) (regField w 5) (regField w 16)))
    | none => none
  else if (w &&& 0xBFA0FC00) = 0x0E20F400 then
    vecFpBinDecode w .fmax
  else if (w &&& 0xBFA0FC00) = 0x0EA0F400 then
    vecFpBinDecode w .fmin
  else if (w &&& 0xBFA0FC00) = 0x0E20C400 then
    vecFpBinDecode w .fmaxnm
  else if (w &&& 0xBFA0FC00) = 0x0EA0C400 then
    vecFpBinDecode w .fminnm
  else if (w &&& 0xBFA0FC00) = 0x0E20CC00 then
    match vecFpSizeOf? (field w 30 1) (field w 22 1) with
    | some vs => some (.vFp (.mla vs false (regField w 0) (regField w 5) (regField w 16)))
    | none => none
  else if (w &&& 0xBFA0FC00) = 0x0EA0CC00 then
    match vecFpSizeOf? (field w 30 1) (field w 22 1) with
    | some vs => some (.vFp (.mla vs true (regField w 0) (regField w 5) (regField w 16)))
    | none => none
  else if (w &&& 0xBFA0FC00) = 0x0E20E400 then
    vecFpCmpDecode w .fcmeq
  else if (w &&& 0xBFA0FC00) = 0x2EA0E400 then
    vecFpCmpDecode w .fcmgt
  else if (w &&& 0xBFA0FC00) = 0x2E20E400 then
    vecFpCmpDecode w .fcmge
  else if (w &&& 0xBFA0FC00) = 0x2E20EC00 then
    vecFpCmpDecode w .facge
  else if (w &&& 0xBFA0FC00) = 0x2EA0EC00 then
    vecFpCmpDecode w .facgt
  else if (w &&& 0xBFA1FC00) = 0x0EA0F800 then
    vecFpUnaryDecode w (fun vs rd rn => .unary vs .fabs rd rn)
  else if (w &&& 0xBFA1FC00) = 0x2EA0F800 then
    vecFpUnaryDecode w (fun vs rd rn => .unary vs .fneg rd rn)
  else if (w &&& 0xBFA1FC00) = 0x2EA1F800 then
    vecFpUnaryDecode w (fun vs rd rn => .unary vs .fsqrt rd rn)
  else if (w &&& 0xBFA1FC00) = 0x0E21D800 then
    vecFpUnaryDecode w (fun vs rd rn => .cvt vs .scvtf rd rn)
  else if (w &&& 0xBFA1FC00) = 0x2E21D800 then
    vecFpUnaryDecode w (fun vs rd rn => .cvt vs .ucvtf rd rn)
  else if (w &&& 0xBFA1FC00) = 0x0EA1B800 then
    vecFpUnaryDecode w (fun vs rd rn => .cvt vs .fcvtzs rd rn)
  else if (w &&& 0xBFA1FC00) = 0x2EA1B800 then
    vecFpUnaryDecode w (fun vs rd rn => .cvt vs .fcvtzu rd rn)
  else if (w &&& 0xBFA1FC00) = 0x0E218800 then
    vecFpUnaryDecode w (fun vs rd rn => .rint vs .n rd rn)
  else if (w &&& 0xBFA1FC00) = 0x0EA18800 then
    vecFpUnaryDecode w (fun vs rd rn => .rint vs .p rd rn)
  else if (w &&& 0xBFA1FC00) = 0x0E219800 then
    vecFpUnaryDecode w (fun vs rd rn => .rint vs .m rd rn)
  else if (w &&& 0xBFA1FC00) = 0x0EA19800 then
    vecFpUnaryDecode w (fun vs rd rn => .rint vs .z rd rn)
  else if (w &&& 0xBFA1FC00) = 0x2E218800 then
    vecFpUnaryDecode w (fun vs rd rn => .rint vs .a rd rn)
  else if (w &&& 0xBFA1FC00) = 0x2E219800 then
    vecFpUnaryDecode w (fun vs rd rn => .rint vs .x rd rn)
  else if (w &&& 0xBFA1FC00) = 0x2EA19800 then
    vecFpUnaryDecode w (fun vs rd rn => .rint vs .i rd rn)
  else if (w &&& 0xBFA1FC00) = 0x0E21A800 then
    vecFpUnaryDecode w (fun vs rd rn => .cvtInt vs .ns rd rn)
  else if (w &&& 0xBFA1FC00) = 0x2E21A800 then
    vecFpUnaryDecode w (fun vs rd rn => .cvtInt vs .nu rd rn)
  else if (w &&& 0xBFA1FC00) = 0x0EA1A800 then
    vecFpUnaryDecode w (fun vs rd rn => .cvtInt vs .ps rd rn)
  else if (w &&& 0xBFA1FC00) = 0x2EA1A800 then
    vecFpUnaryDecode w (fun vs rd rn => .cvtInt vs .pu rd rn)
  else if (w &&& 0xBFA1FC00) = 0x0E21B800 then
    vecFpUnaryDecode w (fun vs rd rn => .cvtInt vs .ms rd rn)
  else if (w &&& 0xBFA1FC00) = 0x2E21B800 then
    vecFpUnaryDecode w (fun vs rd rn => .cvtInt vs .mu rd rn)
  else if (w &&& 0xBFA1FC00) = 0x0E21C800 then
    vecFpUnaryDecode w (fun vs rd rn => .cvtInt vs .as rd rn)
  else if (w &&& 0xBFA1FC00) = 0x2E21C800 then
    vecFpUnaryDecode w (fun vs rd rn => .cvtInt vs .au rd rn)
  else if (w &&& 0x3F20FC00) = 0x0E208400 then
    match vecSizeOf? (field w 30 1) (field w 22 2) with
    | some vs => some (.vAddSize vs (regField w 0) (regField w 5) (regField w 16))
    | none => none
  else if (w &&& 0x3F20FC00) = 0x2E208400 then
    match vecSizeOf? (field w 30 1) (field w 22 2) with
    | some vs => some (.vSubSize vs (regField w 0) (regField w 5) (regField w 16))
    | none => none
  else if (w &&& 0x3F20FC00) = 0x0E209C00 then
    match vecSizeOf? (field w 30 1) (field w 22 2) with
    | some vs => some (.vMulSize vs (regField w 0) (regField w 5) (regField w 16))
    | none => none
  else if (w &&& 0x3F20FC00) = 0x0E20A400 then
    match vecSizeOf? (field w 30 1) (field w 22 2) with
    | some vs => some (.vFp (.vMinMaxP vs .smax (regField w 0) (regField w 5) (regField w 16)))
    | none => none
  else if (w &&& 0x3F20FC00) = 0x0E20AC00 then
    match vecSizeOf? (field w 30 1) (field w 22 2) with
    | some vs => some (.vFp (.vMinMaxP vs .smin (regField w 0) (regField w 5) (regField w 16)))
    | none => none
  else if (w &&& 0x3F20FC00) = 0x2E20A400 then
    match vecSizeOf? (field w 30 1) (field w 22 2) with
    | some vs => some (.vFp (.vMinMaxP vs .umax (regField w 0) (regField w 5) (regField w 16)))
    | none => none
  else if (w &&& 0x3F20FC00) = 0x2E20AC00 then
    match vecSizeOf? (field w 30 1) (field w 22 2) with
    | some vs => some (.vFp (.vMinMaxP vs .umin (regField w 0) (regField w 5) (regField w 16)))
    | none => none
  else if (w &&& 0x3F20FC00) = 0x0E200400 then
    match vecSizeOf? (field w 30 1) (field w 22 2) with
    | some vs => some (.vFp (.vHAddSub .shadd vs (regField w 0) (regField w 5) (regField w 16)))
    | none => none
  else if (w &&& 0x3F20FC00) = 0x2E200400 then
    match vecSizeOf? (field w 30 1) (field w 22 2) with
    | some vs => some (.vFp (.vHAddSub .uhadd vs (regField w 0) (regField w 5) (regField w 16)))
    | none => none
  else if (w &&& 0x3F20FC00) = 0x0E201400 then
    match vecSizeOf? (field w 30 1) (field w 22 2) with
    | some vs => some (.vFp (.vHAddSub .srhadd vs (regField w 0) (regField w 5) (regField w 16)))
    | none => none
  else if (w &&& 0x3F20FC00) = 0x2E201400 then
    match vecSizeOf? (field w 30 1) (field w 22 2) with
    | some vs => some (.vFp (.vHAddSub .urhadd vs (regField w 0) (regField w 5) (regField w 16)))
    | none => none
  else if (w &&& 0x3F20FC00) = 0x0E202400 then
    match vecSizeOf? (field w 30 1) (field w 22 2) with
    | some vs => some (.vFp (.vHAddSub .shsub vs (regField w 0) (regField w 5) (regField w 16)))
    | none => none
  else if (w &&& 0x3F20FC00) = 0x2E202400 then
    match vecSizeOf? (field w 30 1) (field w 22 2) with
    | some vs => some (.vFp (.vHAddSub .uhsub vs (regField w 0) (regField w 5) (regField w 16)))
    | none => none
  else if (w &&& 0x3F20FC00) = 0x0E206400 then
    match vecSizeOf? (field w 30 1) (field w 22 2) with
    | some vs => some (.vMinMax vs .smax (regField w 0) (regField w 5) (regField w 16))
    | none => none
  else if (w &&& 0x3F20FC00) = 0x0E206C00 then
    match vecSizeOf? (field w 30 1) (field w 22 2) with
    | some vs => some (.vMinMax vs .smin (regField w 0) (regField w 5) (regField w 16))
    | none => none
  else if (w &&& 0x3F20FC00) = 0x2E206400 then
    match vecSizeOf? (field w 30 1) (field w 22 2) with
    | some vs => some (.vMinMax vs .umax (regField w 0) (regField w 5) (regField w 16))
    | none => none
  else if (w &&& 0x3F20FC00) = 0x2E206C00 then
    match vecSizeOf? (field w 30 1) (field w 22 2) with
    | some vs => some (.vMinMax vs .umin (regField w 0) (regField w 5) (regField w 16))
    | none => none
  else if (w &&& 0x3F20FC00) = 0x2E208C00 then
    match vecSizeOf? (field w 30 1) (field w 22 2) with
    | some vs => some (.vCmp vs .cmeq (regField w 0) (regField w 5) (regField w 16))
    | none => none
  else if (w &&& 0x3F20FC00) = 0x0E208C00 then
    match vecSizeOf? (field w 30 1) (field w 22 2) with
    | some vs => some (.vCmp vs .cmtst (regField w 0) (regField w 5) (regField w 16))
    | none => none
  else if (w &&& 0x3F20FC00) = 0x0E203400 then
    match vecSizeOf? (field w 30 1) (field w 22 2) with
    | some vs => some (.vCmp vs .cmgt (regField w 0) (regField w 5) (regField w 16))
    | none => none
  else if (w &&& 0x3F20FC00) = 0x0E203C00 then
    match vecSizeOf? (field w 30 1) (field w 22 2) with
    | some vs => some (.vCmp vs .cmge (regField w 0) (regField w 5) (regField w 16))
    | none => none
  else if (w &&& 0x3F20FC00) = 0x2E203400 then
    match vecSizeOf? (field w 30 1) (field w 22 2) with
    | some vs => some (.vCmp vs .cmhi (regField w 0) (regField w 5) (regField w 16))
    | none => none
  else if (w &&& 0x3F20FC00) = 0x2E203C00 then
    match vecSizeOf? (field w 30 1) (field w 22 2) with
    | some vs => some (.vCmp vs .cmhs (regField w 0) (regField w 5) (regField w 16))
    | none => none
  else if (w &&& 0x3F20FC00) = 0x0E209400 then
    match vecSizeOf? (field w 30 1) (field w 22 2) with
    | some vs => some (.vMla vs false (regField w 0) (regField w 5) (regField w 16))
    | none => none
  else if (w &&& 0x3F20FC00) = 0x2E209400 then
    match vecSizeOf? (field w 30 1) (field w 22 2) with
    | some vs => some (.vMla vs true (regField w 0) (regField w 5) (regField w 16))
    | none => none
  else if (w &&& 0x3F21FC00) = 0x0E20B800 then
    match vecSizeOf? (field w 30 1) (field w 22 2) with
    | some vs => some (.vUnary vs .abs (regField w 0) (regField w 5))
    | none => none
  else if (w &&& 0x3F21FC00) = 0x2E20B800 then
    match vecSizeOf? (field w 30 1) (field w 22 2) with
    | some vs => some (.vUnary vs .neg (regField w 0) (regField w 5))
    | none => none
  else if (w &&& 0x3F21FC00) = 0x2E205800 then
    match vecSizeOf? (field w 30 1) (field w 22 2) with
    | some vs => some (.vUnary vs .not (regField w 0) (regField w 5))
    | none => none
  else if (w &&& 0x9FF80C00) = 0x0F000400 then
    decodeModImm? w
  else if isVecNarrowShiftKey (w &&& 0x3F00FC00) then
    decodeVecNarrowShift? w
  else if (w &&& 0x3F00FC00) = 0x0F005400 || (w &&& 0x3F00FC00) = 0x0F000400 || (w &&& 0x3F00FC00) = 0x2F000400
      || (w &&& 0x3F00FC00) = 0x0F001400 || (w &&& 0x3F00FC00) = 0x2F001400
      || (w &&& 0x3F00FC00) = 0x0F003400 || (w &&& 0x3F00FC00) = 0x2F003400
      || (w &&& 0x3F00FC00) = 0x0F002400 || (w &&& 0x3F00FC00) = 0x2F002400
      || (w &&& 0x3F00FC00) = 0x0F007400 || (w &&& 0x3F00FC00) = 0x2F007400
      || (w &&& 0x3F00FC00) = 0x2F006400
      || (w &&& 0x3F00FC00) = 0x2F004400 || (w &&& 0x3F00FC00) = 0x2F005400 then
    match decodeVecShift? w with
    | some (op, vs, sh) => some (.vShiftImm vs op sh (regField w 0) (regField w 5))
    | none => none
  else if (w &&& 0xFF800000) = 0x91000000 then
    some (.addImm (regField w 0) (regField w 5) (field w 10 12) ((w >>> 22) &&& 1 != 0))
  else if (w &&& 0xFF800000) = 0xB1000000 then
    some (.addsImm (regField w 0) (regField w 5) (field w 10 12) ((w >>> 22) &&& 1 != 0))
  else if (w &&& 0xFF800000) = 0xD1000000 then
    some (.subImm (regField w 0) (regField w 5) (field w 10 12) ((w >>> 22) &&& 1 != 0))
  else if (w &&& 0xFF800000) = 0xF1000000 then
    if (field w 0 5) = 31 then
      some (.cmpImm (regField w 5) (field w 10 12) ((w >>> 22) &&& 1 != 0))
    else
      some (.subsImm (regField w 0) (regField w 5) (field w 10 12) ((w >>> 22) &&& 1 != 0))
  else if (w &&& 0xFF800000) = 0x11000000 then
    some (.addWImm (regField w 0) (regField w 5) (field w 10 12) ((w >>> 22) &&& 1 != 0))
  else if (w &&& 0xFF800000) = 0x31000000 then
    some (.addsWImm (regField w 0) (regField w 5) (field w 10 12) ((w >>> 22) &&& 1 != 0))
  else if (w &&& 0xFF800000) = 0x51000000 then
    some (.subWImm (regField w 0) (regField w 5) (field w 10 12) ((w >>> 22) &&& 1 != 0))
  else if (w &&& 0xFF800000) = 0x71000000 then
    if (field w 0 5) = 31 then
      some (.cmpWImm (regField w 5) (field w 10 12) ((w >>> 22) &&& 1 != 0))
    else
      some (.subsWImm (regField w 0) (regField w 5) (field w 10 12) ((w >>> 22) &&& 1 != 0))
  else if (w &&& 0x1FE00000) = 0x0B200000 then
    let is64 := ((w >>> 31) &&& 1) != 0
    let isSub := ((w >>> 30) &&& 1) != 0
    let setFlags := ((w >>> 29) &&& 1) != 0
    some (.vFp (.misc (.addExt is64 isSub setFlags (regField w 0) (regField w 5)
      (regField w 16) (field w 13 3) (field w 10 3))))
  else if (w &&& 0xFF200000) = 0x8B000000 then
    some (.addReg (regField w 0) (regField w 5) (regField w 16) (packedShiftField w))
  else if (w &&& 0xFF200000) = 0xAB000000 then
    some (.addsReg (regField w 0) (regField w 5) (regField w 16) (packedShiftField w))
  else if (w &&& 0xFF200000) = 0xCB000000 then
    some (.subReg (regField w 0) (regField w 5) (regField w 16) (packedShiftField w))
  else if (w &&& 0xFF200000) = 0xEB000000 then
    if (field w 0 5) = 31 then
      some (.cmpReg (regField w 5) (regField w 16) (packedShiftField w))
    else
      some (.subsReg (regField w 0) (regField w 5) (regField w 16) (packedShiftField w))
  else if (w &&& 0xFF200000) = 0x0B000000 then
    some (.addWReg (regField w 0) (regField w 5) (regField w 16) (packedShiftField w))
  else if (w &&& 0xFF200000) = 0x2B000000 then
    some (.addsWReg (regField w 0) (regField w 5) (regField w 16) (packedShiftField w))
  else if (w &&& 0xFF200000) = 0x4B000000 then
    some (.subWReg (regField w 0) (regField w 5) (regField w 16) (packedShiftField w))
  else if (w &&& 0xFF200000) = 0x6B000000 then
    if (field w 0 5) = 31 then
      some (.cmpWReg (regField w 5) (regField w 16) (packedShiftField w))
    else
      some (.subsWReg (regField w 0) (regField w 5) (regField w 16) (packedShiftField w))
  else if (w &&& 0xFFE0FFE0) = 0xAA0003E0 then
    some (.movReg (regField w 0) (regField w 16))
  else if (w &&& 0xFFE0FFE0) = 0x2A0003E0 then
    some (.movWReg (regField w 0) (regField w 16))
  else if (w &&& 0xFF000000) = 0x8A000000 then
    match shiftKindOfNat? (field w 22 2).toNat with
    | some sk =>
        if (field w 21 1) = 0 then
          some (.andReg (regField w 0) (regField w 5) (regField w 16) sk (field w 10 6))
        else
          some (.bicReg (regField w 0) (regField w 5) (regField w 16) sk (field w 10 6))
    | none => none
  else if (w &&& 0xFF000000) = 0xAA000000 then
    match shiftKindOfNat? (field w 22 2).toNat with
    | some sk =>
        if (field w 21 1) = 0 then
          some (.orrReg (regField w 0) (regField w 5) (regField w 16) sk (field w 10 6))
        else
          some (.ornReg (regField w 0) (regField w 5) (regField w 16) sk (field w 10 6))
    | none => none
  else if (w &&& 0xFF000000) = 0xCA000000 then
    match shiftKindOfNat? (field w 22 2).toNat with
    | some sk =>
        if (field w 21 1) = 0 then
          some (.eorReg (regField w 0) (regField w 5) (regField w 16) sk (field w 10 6))
        else
          some (.eonReg (regField w 0) (regField w 5) (regField w 16) sk (field w 10 6))
    | none => none
  else if (w &&& 0xFF000000) = 0xEA000000 then
    match shiftKindOfNat? (field w 22 2).toNat with
    | some sk =>
        if (field w 21 1) = 0 then
          some (.andsReg (regField w 0) (regField w 5) (regField w 16) sk (field w 10 6))
        else
          some (.bicsReg (regField w 0) (regField w 5) (regField w 16) sk (field w 10 6))
    | none => none
  else if (w &&& 0xFF000000) = 0x0A000000 then
    match shiftKindOfNat? (field w 22 2).toNat with
    | some sk =>
        if (field w 21 1) = 0 then some (.andWReg (regField w 0) (regField w 5) (regField w 16) sk (field w 10 6))
        else some (.bicWReg (regField w 0) (regField w 5) (regField w 16) sk (field w 10 6))
    | none => none
  else if (w &&& 0xFF000000) = 0x2A000000 then
    match shiftKindOfNat? (field w 22 2).toNat with
    | some sk =>
        if (field w 21 1) = 0 then some (.orrWReg (regField w 0) (regField w 5) (regField w 16) sk (field w 10 6))
        else some (.ornWReg (regField w 0) (regField w 5) (regField w 16) sk (field w 10 6))
    | none => none
  else if (w &&& 0xFF000000) = 0x4A000000 then
    match shiftKindOfNat? (field w 22 2).toNat with
    | some sk =>
        if (field w 21 1) = 0 then some (.eorWReg (regField w 0) (regField w 5) (regField w 16) sk (field w 10 6))
        else some (.eonWReg (regField w 0) (regField w 5) (regField w 16) sk (field w 10 6))
    | none => none
  else if (w &&& 0xFF000000) = 0x6A000000 then
    match shiftKindOfNat? (field w 22 2).toNat with
    | some sk =>
        if (field w 21 1) = 0 then some (.andsWReg (regField w 0) (regField w 5) (regField w 16) sk (field w 10 6))
        else some (.bicsWReg (regField w 0) (regField w 5) (regField w 16) sk (field w 10 6))
    | none => none
  else if (w &&& 0xFFE00000) = 0x9AC00000 then
    let op := field w 10 6
    let rd := regField w 0
    let rn := regField w 5
    let rm := regField w 16
    if op = 2 then some (.udiv rd rn rm)
    else if op = 3 then some (.sdiv rd rn rm)
    else if op = 8 then some (.lslv rd rn rm)
    else if op = 9 then some (.lsrv rd rn rm)
    else if op = 10 then some (.asrv rd rn rm)
    else if op = 11 then some (.rorv rd rn rm)
    else if op = 24 then some (.vFp (.scalarMinMaxReg true .smax rd rn rm))
    else if op = 25 then some (.vFp (.scalarMinMaxReg true .umax rd rn rm))
    else if op = 26 then some (.vFp (.scalarMinMaxReg true .smin rd rn rm))
    else if op = 27 then some (.vFp (.scalarMinMaxReg true .umin rd rn rm))
    else if op = 19 then some (.vFp (.crc32 .crc32x rd rn rm))
    else if op = 23 then some (.vFp (.crc32 .crc32cx rd rn rm))
    else none
  else if (w &&& 0xFFE00000) = 0x1AC00000 then
    let op := field w 10 6
    let rd := regField w 0
    let rn := regField w 5
    let rm := regField w 16
    let wrap (kind : Dp2WKind) := some (.vFp (.dp2W kind rd rn rm))
    if op = 2 then wrap .udiv
    else if op = 3 then wrap .sdiv
    else if op = 8 then wrap .lslv
    else if op = 9 then wrap .lsrv
    else if op = 10 then wrap .asrv
    else if op = 11 then wrap .rorv
    else if op = 24 then some (.vFp (.scalarMinMaxReg false .smax rd rn rm))
    else if op = 25 then some (.vFp (.scalarMinMaxReg false .umax rd rn rm))
    else if op = 26 then some (.vFp (.scalarMinMaxReg false .smin rd rn rm))
    else if op = 27 then some (.vFp (.scalarMinMaxReg false .umin rd rn rm))
    else if op = 16 then some (.vFp (.crc32 .crc32b rd rn rm))
    else if op = 17 then some (.vFp (.crc32 .crc32h rd rn rm))
    else if op = 18 then some (.vFp (.crc32 .crc32w rd rn rm))
    else if op = 20 then some (.vFp (.crc32 .crc32cb rd rn rm))
    else if op = 21 then some (.vFp (.crc32 .crc32ch rd rn rm))
    else if op = 22 then some (.vFp (.crc32 .crc32cw rd rn rm))
    else none
  else if (w &&& 0xFFF00000) = 0x91C00000 ||
      (w &&& 0xFFF00000) = 0x11C00000 then
    let is64 := (w &&& 0xFFF00000) = 0x91C00000
    let opc := field w 18 2
    let rd := regField w 0
    let rn := regField w 5
    let imm8 := field w 10 8
    let mk (op : VMinMaxKind) :=
      some (.vFp (.scalarMinMaxImm is64 op rd rn imm8))
    if opc = 0 then mk .smax
    else if opc = 1 then mk .umax
    else if opc = 2 then mk .smin
    else mk .umin
  else if (w &&& 0xFFFFFC00) = 0xDAC00000 then
    some (.rbit (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0xDAC00400 then
    some (.rev16 (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0xDAC00800 then
    some (.rev32 (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0xDAC00C00 then
    some (.rev (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0xDAC01000 then
    some (.clz (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0xDAC01400 then
    some (.vFp (.misc (.bitsOp true .cls (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFFFC00) = 0xDAC01800 then
    some (.vFp (.misc (.bitsOp true .ctz (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFFFC00) = 0xDAC01C00 then
    some (.vFp (.misc (.bitsOp true .cnt (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFFFC00) = 0xDAC02000 then
    some (.vFp (.misc (.bitsOp true .abs (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFFFC00) = 0x5AC00000 then
    some (.vFp (.misc (.bitsOp false .rbit (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFFFC00) = 0x5AC00400 then
    some (.vFp (.misc (.bitsOp false .rev16 (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFFFC00) = 0x5AC00800 then
    some (.vFp (.misc (.bitsOp false .rev (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFFFC00) = 0x5AC01000 then
    some (.vFp (.misc (.bitsOp false .clz (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFFFC00) = 0x5AC01400 then
    some (.vFp (.misc (.bitsOp false .cls (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFFFC00) = 0x5AC01800 then
    some (.vFp (.misc (.bitsOp false .ctz (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFFFC00) = 0x5AC01C00 then
    some (.vFp (.misc (.bitsOp false .cnt (regField w 0) (regField w 5))))
  else if (w &&& 0xFFFFFC00) = 0x5AC02000 then
    some (.vFp (.misc (.bitsOp false .abs (regField w 0) (regField w 5))))
  else if (w &&& 0xFFE0FC00) = 0x9BC07C00 then
    some (.umulh (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFE0FC00) = 0x9B407C00 then
    some (.smulh (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFE00000) = 0x93C00000 then
    some (.extr (regField w 0) (regField w 5) (regField w 16) (field w 10 6))
  else if (w &&& 0xFFE00000) = 0x13800000 then
    some (.extrW (regField w 0) (regField w 5) (regField w 16) (field w 10 6))
  else if (w &&& 0xFFE08000) = 0x9B200000 then
    some (.vFp (.misc (.mulLong true false (regField w 0) (regField w 5)
      (regField w 16) (regField w 10))))
  else if (w &&& 0xFFE08000) = 0x9B208000 then
    some (.vFp (.misc (.mulLong true true (regField w 0) (regField w 5)
      (regField w 16) (regField w 10))))
  else if (w &&& 0xFFE08000) = 0x9BA00000 then
    some (.vFp (.misc (.mulLong false false (regField w 0) (regField w 5)
      (regField w 16) (regField w 10))))
  else if (w &&& 0xFFE08000) = 0x9BA08000 then
    some (.vFp (.misc (.mulLong false true (regField w 0) (regField w 5)
      (regField w 16) (regField w 10))))
  else if (w &&& 0xFFE08000) = 0x9B000000 then
    some (.madd (regField w 0) (regField w 5) (regField w 16) (regField w 10))
  else if (w &&& 0xFFE08000) = 0x9B008000 then
    some (.msub (regField w 0) (regField w 5) (regField w 16) (regField w 10))
  else if (w &&& 0xFFE08000) = 0x1B000000 then
    some (.madd32 (regField w 0) (regField w 5) (regField w 16) (regField w 10))
  else if (w &&& 0xFFE08000) = 0x1B008000 then
    some (.msub32 (regField w 0) (regField w 5) (regField w 16) (regField w 10))
  else if (w &&& 0x3FE00410) = 0x3A400000 then
    let cond := condOfNat? (field w 12 4).toNat
    match cond with
    | none => none
    | some c =>
        let is64 := ((w >>> 31) &&& 1) != 0
        let isCmn := ((w >>> 30) &&& 1) == 0
        let isImm := ((w >>> 11) &&& 1) != 0
        let nzcv := field w 0 4
        let rn := regField w 5
        if isImm then
          some (.vFp (.misc (.ccmpImm is64 isCmn rn (field w 16 5) nzcv c)))
        else
          some (.vFp (.misc (.ccmpReg is64 isCmn rn (regField w 16) nzcv c)))
  else if (w &&& 0xBFE00000) = 0x9A800000 then
    let cond := condOfNat? (field w 12 4).toNat
    let op := (w >>> 30) &&& 1
    let op2 := field w 10 2
    match cond with
    | none => none
    | some c =>
        if op = 0 && op2 = 0 then some (.csel (regField w 0) (regField w 5) (regField w 16) c)
        else if op = 0 && op2 = 1 then some (.csinc (regField w 0) (regField w 5) (regField w 16) c)
        else if op = 1 && op2 = 0 then some (.csinv (regField w 0) (regField w 5) (regField w 16) c)
        else if op = 1 && op2 = 1 then some (.csneg (regField w 0) (regField w 5) (regField w 16) c)
        else none
  else if (w &&& 0xBFE00000) = 0x1A800000 then
    let cond := condOfNat? (field w 12 4).toNat
    let op := (w >>> 30) &&& 1
    let op2 := field w 10 2
    match cond with
    | none => none
    | some c =>
        let kind? : Option CondSelKind :=
          if op = 0 && op2 = 0 then some .csel
          else if op = 0 && op2 = 1 then some .csinc
          else if op = 1 && op2 = 0 then some .csinv
          else if op = 1 && op2 = 1 then some .csneg
          else none
        match kind? with
        | some k => some (.vFp (.misc (.condSelW k (regField w 0) (regField w 5) (regField w 16) c)))
        | none => none
  else if (w &&& 0x7E000000) = 0x36000000 then
    let bitLo := field w 19 5
    let bit5 := field w 31 1
    let bit := bitLo ||| (bit5 <<< 5)
    some (.vFp (.misc (.tbz ((w &&& 0x01000000) != 0) (regField w 0) bit (field w 5 14))))
  else if (w &&& 0x1FE00000) = 0x1A000000 then
    let sf := field w 31 1
    let op := field w 30 1
    let setFlags := field w 29 1
    some (.vFp (.misc (.addCarry (op != 0) (setFlags != 0) (sf != 0)
      (regField w 0) (regField w 5) (regField w 16))))
  else if (w &&& 0xFC000000) = 0x14000000 then
    some (.b (field w 0 26))
  else if (w &&& 0xFC000000) = 0x94000000 then
    some (.bl (field w 0 26))
  else if (w &&& 0xFFFFFC1F) = 0xD61F0000 then
    some (.br (regField w 5))
  else if (w &&& 0xFFFFFC1F) = 0xD63F0000 then
    some (.blr (regField w 5))
  else if (w &&& 0xFF000010) = 0x54000010 then
    match condOfNat? (field w 0 4).toNat with
    | some c => some (.bCond c (field w 5 19) true)
    | none => none
  else if (w &&& 0xFF000010) = 0x54000000 then
    match condOfNat? (field w 0 4).toNat with
    | some c => some (.bCond c (field w 5 19) false)
    | none => none
  else if (w &&& 0xFF000000) = 0xB4000000 then
    some (.cbz (regField w 0) (field w 5 19))
  else if (w &&& 0xFF000000) = 0xB5000000 then
    some (.cbnz (regField w 0) (field w 5 19))
  else if (w &&& 0xFF000000) = 0x34000000 then
    some (.cbz32 (regField w 0) (field w 5 19))
  else if (w &&& 0xFF000000) = 0x35000000 then
    some (.cbnz32 (regField w 0) (field w 5 19))
  else if (w &&& 0x7F004000) = 0x75000000 then
    let cc := field w 21 3
    if cc == 4 || cc == 5 then none
    else
      some (.vFp (.misc (.smeZtOp (.cmpBrImm
        (((w >>> 31) &&& 1) != 0) cc (field w 15 6)
        (field w 5 9) (regField w 0)))))
  else if (w &&& 0x7F00C000) = 0x74000000 then
    let cc := field w 21 3
    if cc == 4 || cc == 5 then none
    else
      some (.vFp (.misc (.smeZtOp (.cmpBrReg
        (((w >>> 31) &&& 1) != 0) cc (regField w 16)
        (field w 5 9) (regField w 0)))))
  else if (w &&& 0xFF008000) = 0x74008000 then
    let cc := field w 21 3
    if cc == 4 || cc == 5 then none
    else
      some (.vFp (.misc (.smeZtOp (.cmpBrSmall
        (((w >>> 14) &&& 1) != 0) cc (regField w 16)
        (field w 5 9) (regField w 0)))))
  else if (w &&& 0xFF000000) = 0xD8000000 then
    some (.vFp (.misc (.smeZtOp (.prefetchLiteral
      (field w 0 5) (field w 5 19)))))
  else if (w &&& 0xFFC00000) = 0xF9800000 then
    some (.vFp (.misc (.smeZtOp (.prefetchImm
      (field w 0 5) (regField w 5) (field w 10 12)))))
  else if (w &&& 0xFFE00C00) = 0xF8800000 then
    some (.vFp (.misc (.smeZtOp (.prefetchUnscaled
      (field w 0 5) (regField w 5) (field w 12 9)))))
  else if (w &&& 0xFFE0CC18) = 0xF8A04818 then
    let prfop : UInt32 :=
      (((w >>> 12) &&& 3) <<< 3) ||| (w &&& 7)
    some (.vFp (.misc (.smeZtOp (.rprfm prfop
      (regField w 16) (regField w 5)))))
  else if (w &&& 0xFFE00C00) = 0xF8A00800 then
    let option := field w 13 3
    let scaled := ((w >>> 12) &&& 1) != 0
    some (.vFp (.misc (.smeZtOp (.prefetchReg
      (field w 0 5) (regField w 5) (regField w 16) option scaled))))
  else if (w &&& 0xFF000000) = 0x98000000 then
    some (.vFp (.misc (.smeZtOp (.ldrLiteralSw
      (regField w 0) (field w 5 19)))))
  else if (w &&& 0xFF000000) = 0x1C000000 then
    some (.vFp (.misc (.smeZtOp (.ldrLiteralFp 32
      (regField w 0) (field w 5 19)))))
  else if (w &&& 0xFF000000) = 0x5C000000 then
    some (.vFp (.misc (.smeZtOp (.ldrLiteralFp 64
      (regField w 0) (field w 5 19)))))
  else if (w &&& 0xFF000000) = 0x9C000000 then
    some (.vFp (.misc (.smeZtOp (.ldrLiteralFp 128
      (regField w 0) (field w 5 19)))))
  else if (w &&& 0xFF000000) = 0x58000000 then
    some (.ldrLiteral64 (regField w 0) (field w 5 19))
  else if (w &&& 0xFF000000) = 0x18000000 then
    some (.ldrLiteral32 (regField w 0) (field w 5 19))
  else if (w &&& 0xFFC00000) = 0x3DC00000 then
    some (.ldrQ (regField w 0) (regField w 5) (field w 10 12))
  else if (w &&& 0xFFC00000) = 0xFD400000 then
    some (.ldrD (regField w 0) (regField w 5) (field w 10 12))
  else if (w &&& 0xFFC00000) = 0xFD000000 then
    some (.strD (regField w 0) (regField w 5) (field w 10 12))
  else if (w &&& 0xFFC00000) = 0xBD400000 then
    some (.ldrS (regField w 0) (regField w 5) (field w 10 12))
  else if (w &&& 0xFFC00000) = 0xBD000000 then
    some (.strS (regField w 0) (regField w 5) (field w 10 12))
  else if (w &&& 0xFFC00000) = 0x3D800000 then
    some (.strQ (regField w 0) (regField w 5) (field w 10 12))
  else if (w &&& 0xFFC00000) = 0xF9400000 then
    some (.ldr64 (regField w 0) (regField w 5) (field w 10 12))
  else if (w &&& 0xFFC00000) = 0xF9000000 then
    some (.str64 (regField w 0) (regField w 5) (field w 10 12))
  else if (w &&& 0xFFC00000) = 0xB9400000 then
    some (.ldr32 (regField w 0) (regField w 5) (field w 10 12))
  else if (w &&& 0xFFC00000) = 0xB9000000 then
    some (.str32 (regField w 0) (regField w 5) (field w 10 12))
  else if (w &&& 0xFFC00000) = 0x39400000 then
    some (.ldrb (regField w 0) (regField w 5) (field w 10 12))
  else if (w &&& 0xFFC00000) = 0x39000000 then
    some (.strb (regField w 0) (regField w 5) (field w 10 12))
  else if (w &&& 0xFFC00000) = 0x79400000 then
    some (.ldrh (regField w 0) (regField w 5) (field w 10 12))
  else if (w &&& 0xFFC00000) = 0x79000000 then
    some (.strh (regField w 0) (regField w 5) (field w 10 12))
  else if (w &&& 0xFFC00000) = 0x39C00000 then
    some (.vFp (.misc (.byteMemIndexed true true false 8 .offset
      (regField w 0) (regField w 5) (field w 10 12))))
  else if (w &&& 0xFFC00000) = 0x39800000 then
    some (.ldrsb64 (regField w 0) (regField w 5) (field w 10 12))
  else if (w &&& 0xFFC00000) = 0x79C00000 then
    some (.vFp (.misc (.byteMemIndexed true true false 16 .offset
      (regField w 0) (regField w 5) (field w 10 12))))
  else if (w &&& 0xFFC00000) = 0x79800000 then
    some (.ldrsh64 (regField w 0) (regField w 5) (field w 10 12))
  else if (w &&& 0xFFC00000) = 0xB9800000 then
    some (.ldrsw (regField w 0) (regField w 5) (field w 10 12))
  else if (w &&& 0xFFE00000) = 0xB8800000 && (w &&& 0xC00) = 0x400 then
    some (.ldrswPost (regField w 0) (regField w 5) (field w 12 9))
  else if (w &&& 0xFFE00000) = 0xB8800000 && (w &&& 0xC00) = 0xC00 then
    some (.ldrswPre (regField w 0) (regField w 5) (field w 12 9))
  else if (w &&& 0xFFE0FC00) = 0xF8606800 then
    some (.ldr64Reg (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFE0FC00) = 0xF8206800 then
    some (.str64Reg (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFE0FC00) = 0xB8606800 then
    some (.ldr32Reg (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFE0FC00) = 0xB8206800 then
    some (.str32Reg (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFE0FC00) = 0x38606800 then
    some (.ldrbReg (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFE0FC00) = 0x38206800 then
    some (.strbReg (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFE0FC00) = 0x78606800 then
    some (.ldrhReg (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0x3FA00C00) = 0x38200800 then
    let sz := field w 30 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    let isLoad := ((w >>> 22) &&& (1 : UInt32)) != 0
    let option := field w 13 3
    let scaled := ((w >>> 12) &&& (1 : UInt32)) != 0
    some (.vFp (.misc (.memRegOffset bits isLoad false false (regField w 0) (regField w 5)
      (regField w 16) option scaled)))
  else if (w &&& 0xFFE0FC00) = 0x78206800 then
    some (.strhReg (regField w 0) (regField w 5) (regField w 16))
  else if (w &&& 0xFFFFFC00) = 0xC8DFFC00 then
    some (.ldar64 (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0xC89FFC00 then
    some (.stlr64 (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0xC85F7C00 then
    some (.ldxr64 (regField w 0) (regField w 5))
  else if (w &&& 0xFFE0FC00) = 0xC8007C00 then
    some (.stxr64 (regField w 16) (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x88DFFC00 then
    some (.ldar32 (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x889FFC00 then
    some (.stlr32 (regField w 0) (regField w 5))
  else if (w &&& 0xFFFFFC00) = 0x885F7C00 then
    some (.ldxr32 (regField w 0) (regField w 5))
  else if (w &&& 0xFFE0FC00) = 0x88007C00 then
    some (.stxr32 (regField w 16) (regField w 0) (regField w 5))
  else if (w &&& 0x3FFFFC00) = 0x08DFFC00 then
    let sz := field w 30 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    some (.vFp (.misc (.atomicLoad bits false (regField w 0) (regField w 5))))
  else if (w &&& 0x3FFFFC00) = 0x089FFC00 then
    let sz := field w 30 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    some (.vFp (.misc (.atomicStore bits false (regField w 0) (regField w 5))))
  else if (w &&& 0x3FFFFC00) = 0x08DF7C00 then
    let sz := field w 30 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    some (.vFp (.misc (.atomicLoad bits true (regField w 0) (regField w 5))))
  else if (w &&& 0x3FFFFC00) = 0x089F7C00 then
    let sz := field w 30 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    some (.vFp (.misc (.atomicStore bits true (regField w 0) (regField w 5))))
  else if (w &&& 0x3FFF7C00) = 0x085F7C00 then
    let sz := field w 30 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    let acquire := ((w >>> 15) &&& 1) != 0
    some (.vFp (.misc (.atomicExclLoad bits acquire (regField w 0) (regField w 5))))
  else if (w &&& 0x3FE07C00) = 0x08007C00 then
    let sz := field w 30 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    let release := ((w >>> 15) &&& 1) != 0
    some (.vFp (.misc (.atomicExclStore bits release
      (regField w 16) (regField w 0) (regField w 5))))
  else if (w &&& 0xBFFFFC00) = 0x895FFC00 then
    let bits : UInt32 := if ((w >>> 30) &&& 1) != 0 then 64 else 32
    some (.vFp (.misc (.smeZtOp (.unprivExclLoad bits
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xBFFFFC00) = 0x895F7C00 then
    let bits : UInt32 := if ((w >>> 30) &&& 1) != 0 then 64 else 32
    some (.vFp (.misc (.smeZtOp (.unprivExclLoadPlain bits
      (regField w 0) (regField w 5)))))
  else if (w &&& 0xBFE07C00) = 0x89007C00 then
    let bits : UInt32 := if ((w >>> 30) &&& 1) != 0 then 64 else 32
    let release := ((w >>> 15) &&& 1) != 0
    some (.vFp (.misc (.smeZtOp (.unprivExclStore bits release
      (regField w 16) (regField w 0) (regField w 5)))))
  else if (w &&& 0xFFE0FC00) = 0xF8200000 then
    some (.ldadd64 (regField w 16) (regField w 0) (regField w 5))
  else if (w &&& 0xFFE0FC00) = 0xB8200000 then
    some (.ldadd32 (regField w 16) (regField w 0) (regField w 5))
  else if (w &&& 0xFFE0FC00) = 0xC8A07C00 then
    some (.cas64 (regField w 16) (regField w 0) (regField w 5))
  else if (w &&& 0xFFE0FC00) = 0x88A07C00 then
    some (.cas32 (regField w 16) (regField w 0) (regField w 5))
  else if (w &&& 0xBFA0EC00) = 0x99000800 then
    let is64 := ((w >>> 30) &&& 1) != 0
    let isLoad := ((w >>> 22) &&& 1) != 0
    let wb := ((w >>> 12) &&& 1) == 0
    let rt2 := regField w 16
    let rn := regField w 5
    let rt := regField w 0
    if isLoad then
      some (.vFp (.misc (.smeZtOp (.ldiapp is64 wb rt rt2 rn))))
    else
      some (.vFp (.misc (.smeZtOp (.stilp is64 wb rt rt2 rn))))
  else if (w &&& 0x3F200C00) = 0x38200000 &&
      (let opc := field w 12 4; opc >= 9 && opc <= 11) then
    let opc := field w 12 4
    let op? : Option RcwOp :=
      if opc == 9 then some .clr
      else if opc == 10 then some .swp
      else if opc == 11 then some .set
      else none
    match op? with
    | none => none
    | some op =>
        let rs := regField w 16
        let rt := regField w 0
        let rn := regField w 5
        let soft := ((w >>> 30) &&& 1) != 0
        let acquire := ((w >>> 23) &&& 1) != 0 && rt.val != 31
        let release := ((w >>> 22) &&& 1) != 0
        some (.vFp (.misc (.smeZtOp (.rcw op false soft acquire release
          rs rt (x 0) rn))))
  else if (w &&& 0xBF20F800) = 0x19200800 then
    let is128 := ((w >>> 10) &&& 1) != 0
    let rs := regField w 16
    let rt := regField w 0
    let rn := regField w 5
    if is128 && ((rs.val % 2) != 0 || (rt.val % 2) != 0) then none
    else
      let soft := ((w >>> 30) &&& 1) != 0
      let acquire := ((w >>> 23) &&& 1) != 0 &&
        (if is128 then true else rt.val != 31)
      let release := ((w >>> 22) &&& 1) != 0
      some (.vFp (.misc (.smeZtOp (.rcw .cas is128 soft acquire release
        rs rt (x 0) rn))))
  else if (w &&& 0xBF20FC00) = 0x1920B000 ||
      (w &&& 0xBF20FC00) = 0x19209000 ||
      (w &&& 0xBF20FC00) = 0x1920A000 then
    let opc := field w 12 4
    let rt := regField w 0
    let rt2 := regField w 16
    if rt.val == 31 || rt2.val == 31 then none
    else
      let op? : Option RcwOp :=
        if opc == 9 then some .clr
        else if opc == 10 then some .swp
        else if opc == 11 then some .set
        else none
      match op? with
      | none => none
      | some op =>
          let rn := regField w 5
          let soft := ((w >>> 30) &&& 1) != 0
          let acquire := ((w >>> 23) &&& 1) != 0
          let release := ((w >>> 22) &&& 1) != 0
          some (.vFp (.misc (.smeZtOp (.rcw op true soft acquire release
            (x 0) rt rt2 rn))))
  else if (w &&& 0xBF20FC00) = 0x19208400 then
    let bits : UInt32 := if ((w >>> 30) &&& 1) == 0 then 32 else 64
    let rt := regField w 0
    let acquire := ((w >>> 23) &&& 1) != 0 && rt.val != 31
    let release := ((w >>> 22) &&& 1) != 0
    some (.vFp (.misc (.smeZtOp (.unprivAtomicOp bits .swp acquire release
      (regField w 16) rt (regField w 5)))))
  else if (w &&& 0xBF20CC00) = 0x19200400 then
    let bits : UInt32 := if ((w >>> 30) &&& 1) == 0 then 32 else 64
    let opbits := field w 12 2
    let op? : Option AtomicOp :=
      if opbits = 0 then some .ldadd
      else if opbits = 1 then some .ldclr
      else if opbits = 3 then some .ldset
      else none
    match op? with
    | none => none
    | some op =>
        let acquire := ((w >>> 23) &&& 1) != 0
        let release := ((w >>> 22) &&& 1) != 0
        some (.vFp (.misc (.smeZtOp (.unprivAtomicOp bits op acquire release
          (regField w 16) (regField w 0) (regField w 5)))))
  else if (w &&& 0x3F200C00) = 0x3C200000 then
    let sz := field w 30 2
    let isBf := sz == 0
    let isStore := ((w >>> 15) &&& 1) != 0
    let opc := field w 12 3
    let op? : Option FpAtomicOp :=
      if isBf then
        if opc == 0 then some .bfadd
        else if opc == 4 then some .bfmax
        else if opc == 5 then some .bfmin
        else if opc == 6 then some .bfmaxnm
        else if opc == 7 then some .bfminnm
        else none
      else
        if opc == 0 then some .fadd
        else if opc == 4 then some .fmax
        else if opc == 5 then some .fmin
        else if opc == 6 then some .fmaxnm
        else if opc == 7 then some .fminnm
        else none
    let bits : UInt32 :=
      if isBf then 16 else if sz == 1 then 16
      else if sz == 2 then 32 else 64
    let acquire := ((w >>> 23) &&& 1) != 0
    let release := ((w >>> 22) &&& 1) != 0
    let rt := regField w 0
    if isStore && (acquire || rt.val != 31) then none
    else
      match op? with
      | none => none
      | some op =>
          some (.vFp (.misc (.smeZtOp (.smeExt (.atomicFp isStore op bits
            acquire release (regField w 16) rt (regField w 5))))))
  else if (w &&& 0x3F200C00) = 0x38200000 then
    let sz := field w 30 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    let opc := field w 12 4
    let op? : Option AtomicOp :=
      if opc = 0 then some .ldadd
      else if opc = 1 then some .ldclr
      else if opc = 2 then some .ldeor
      else if opc = 3 then some .ldset
      else if opc = 4 then some .ldsmax
      else if opc = 5 then some .ldsmin
      else if opc = 6 then some .ldumax
      else if opc = 7 then some .ldumin
      else if opc = 8 then some .swp
      else none
    match op? with
    | none => none
    | some op =>
        let acquire := ((w >>> 23) &&& 1) != 0
        let release := ((w >>> 22) &&& 1) != 0
        some (.vFp (.misc (.atomicOp bits op acquire release
          (regField w 16) (regField w 0) (regField w 5))))
  else if (w &&& 0x3FA07C00) = 0x08A07C00 then
    let sz := field w 30 2
    let bits : UInt32 :=
      if sz == 0 then 8 else if sz == 1 then 16 else if sz == 2 then 32 else 64
    let acquire := ((w >>> 22) &&& 1) != 0
    let release := ((w >>> 15) &&& 1) != 0
    some (.vFp (.misc (.atomicCas bits acquire release
      (regField w 16) (regField w 0) (regField w 5))))
  else if (w &&& 0xFFA07C00) = 0xC9807C00 ||
      (w &&& 0xFFA07C00) = 0x49807C00 then
    let isPair := ((w >>> 31) &&& 1) == 0
    let rs := regField w 16
    let rt := regField w 0
    if isPair && (rs.val % 2 != 0 || rt.val % 2 != 0) then none
    else
      let acquire := ((w >>> 22) &&& 1) != 0
      let release := ((w >>> 15) &&& 1) != 0
      some (.vFp (.misc (.smeZtOp (.unprivCas isPair acquire release
        rs rt (regField w 5)))))
  else if (w &&& 0xFF200400) = 0xF8200400 then
    let keyB := ((w >>> 23) &&& (1 : UInt32)) != 0
    let wb := ((w >>> 11) &&& (1 : UInt32)) != 0
    let signBit := field w 22 1
    let low9 := field w 12 9
    let raw := (signBit <<< 9) ||| low9
    some (.vFp (.misc (.smeZtOp (.unprivMem true 64 false true true keyB wb
      (regField w 0) (regField w 5) raw))))
  else if (w &&& 0xFFE00C00) = 0xF8400800 then
    some (.vFp (.misc (.smeZtOp (.unprivMem true 64 false true false false false
      (regField w 0) (regField w 5) (field w 12 9)))))
  else if (w &&& 0xFFE00C00) = 0xF8000800 then
    some (.vFp (.misc (.smeZtOp (.unprivMem false 64 false true false false false
      (regField w 0) (regField w 5) (field w 12 9)))))
  else if (w &&& 0xFFE00C00) = 0xB8400800 then
    some (.vFp (.misc (.smeZtOp (.unprivMem true 32 false false false false false
      (regField w 0) (regField w 5) (field w 12 9)))))
  else if (w &&& 0xFFE00C00) = 0xB8000800 then
    some (.vFp (.misc (.smeZtOp (.unprivMem false 32 false false false false false
      (regField w 0) (regField w 5) (field w 12 9)))))
  else if (w &&& 0xFFE00C00) = 0x38400800 then
    some (.vFp (.misc (.smeZtOp (.unprivMem true 8 false false false false false
      (regField w 0) (regField w 5) (field w 12 9)))))
  else if (w &&& 0xFFE00C00) = 0x38000800 then
    some (.vFp (.misc (.smeZtOp (.unprivMem false 8 false false false false false
      (regField w 0) (regField w 5) (field w 12 9)))))
  else if (w &&& 0xFFE00C00) = 0x78400800 then
    some (.vFp (.misc (.smeZtOp (.unprivMem true 16 false false false false false
      (regField w 0) (regField w 5) (field w 12 9)))))
  else if (w &&& 0xFFE00C00) = 0x78000800 then
    some (.vFp (.misc (.smeZtOp (.unprivMem false 16 false false false false false
      (regField w 0) (regField w 5) (field w 12 9)))))
  else if (w &&& 0xFFE00C00) = 0x38800800 then
    some (.vFp (.misc (.smeZtOp (.unprivMem true 8 true true false false false
      (regField w 0) (regField w 5) (field w 12 9)))))
  else if (w &&& 0xFFE00C00) = 0x38C00800 then
    some (.vFp (.misc (.smeZtOp (.unprivMem true 8 true false false false false
      (regField w 0) (regField w 5) (field w 12 9)))))
  else if (w &&& 0xFFE00C00) = 0x78800800 then
    some (.vFp (.misc (.smeZtOp (.unprivMem true 16 true true false false false
      (regField w 0) (regField w 5) (field w 12 9)))))
  else if (w &&& 0xFFE00C00) = 0x78C00800 then
    some (.vFp (.misc (.smeZtOp (.unprivMem true 16 true false false false false
      (regField w 0) (regField w 5) (field w 12 9)))))
  else if (w &&& 0xFFE00C00) = 0xB8800800 then
    some (.vFp (.misc (.smeZtOp (.unprivMem true 32 true true false false false
      (regField w 0) (regField w 5) (field w 12 9)))))
  else if (w &&& 0xFFE00000) = 0xF8400000 && (w &&& 0xC00) != 0 then
    if (field w 10 2) = 1 then some (.ldr64Post (regField w 0) (regField w 5) (field w 12 9))
    else if (field w 10 2) = 3 then some (.ldr64Pre (regField w 0) (regField w 5) (field w 12 9))
    else none
  else if (w &&& 0xFFE00000) = 0xF8000000 && (w &&& 0xC00) != 0 then
    if (field w 10 2) = 1 then some (.str64Post (regField w 0) (regField w 5) (field w 12 9))
    else if (field w 10 2) = 3 then some (.str64Pre (regField w 0) (regField w 5) (field w 12 9))
    else none
  else if (w &&& 0xFFE00000) = 0xB8400000 && (w &&& 0xC00) != 0 then
    if (field w 10 2) = 1 then some (.ldr32Post (regField w 0) (regField w 5) (field w 12 9))
    else if (field w 10 2) = 3 then some (.ldr32Pre (regField w 0) (regField w 5) (field w 12 9))
    else none
  else if (w &&& 0xFFE00000) = 0xB8000000 && (w &&& 0xC00) != 0 then
    if (field w 10 2) = 1 then some (.str32Post (regField w 0) (regField w 5) (field w 12 9))
    else if (field w 10 2) = 3 then some (.str32Pre (regField w 0) (regField w 5) (field w 12 9))
    else none
  else if (w &&& 0xFFE00C00) = 0x3CC00000 then
    some (.vFp (.misc (.qUnscaled true (regField w 0) (regField w 5) (field w 12 9))))
  else if (w &&& 0xFFE00C00) = 0x3C800000 then
    some (.vFp (.misc (.qUnscaled false (regField w 0) (regField w 5) (field w 12 9))))
  else if (w &&& 0xFFE00C00) = 0xF8400000 then
    some (.ldur64 (regField w 0) (regField w 5) (field w 12 9))
  else if (w &&& 0xFFE00C00) = 0xF8000000 then
    some (.stur64 (regField w 0) (regField w 5) (field w 12 9))
  else if (w &&& 0xFFE00C00) = 0xB8400000 then
    some (.ldur32 (regField w 0) (regField w 5) (field w 12 9))
  else if (w &&& 0xFFE00C00) = 0xB8000000 then
    some (.stur32 (regField w 0) (regField w 5) (field w 12 9))
  else if (w &&& 0xFFE00C00) = 0x38800000 then
    some (.vFp (.misc (.ldurSigned 8 (regField w 0) (regField w 5) (field w 12 9))))
  else if (w &&& 0xFFE00C00) = 0x78800000 then
    some (.vFp (.misc (.ldurSigned 16 (regField w 0) (regField w 5) (field w 12 9))))
  else if (w &&& 0xFFE00C00) = 0xB8800000 then
    some (.vFp (.misc (.ldurSigned 32 (regField w 0) (regField w 5) (field w 12 9))))
  else if (w &&& 0xFFE00C00) = 0x38000000 then
    some (.vFp (.misc (.sturSized 8 (regField w 0) (regField w 5) (field w 12 9))))
  else if (w &&& 0xFFE00C00) = 0x78000000 then
    some (.vFp (.misc (.sturSized 16 (regField w 0) (regField w 5) (field w 12 9))))
  else if (w &&& 0x3FA00C00) = 0x38A00800 then
    let sz := field w 30 2
    let opc := field w 22 2
    if sz < 3 && (opc == 2 || (opc == 3 && sz < 2)) then
      let bits : UInt32 := if sz == 0 then 8 else if sz == 1 then 16 else 32
      let option := field w 13 3
      let scaled := ((w >>> 12) &&& (1 : UInt32)) != 0
      some (.vFp (.misc (.memRegOffset bits true true (opc == 2)
        (regField w 0) (regField w 5) (regField w 16) option scaled)))
    else none
  else if ((w &&& 0x3F200000) = 0x38000000) &&
      (((w >>> 30) &&& (3 : UInt32)) < (2 : UInt32)) then
    let bits : UInt32 := if ((w >>> 30) &&& (1 : UInt32)) == 0 then 8 else 16
    let opBits := field w 22 2
    let isLoad := opBits != 0
    let isUnsigned := opBits == 1
    let signed := isLoad && !isUnsigned
    let dest64 := opBits == 2
    let modeBits := field w 10 2
    let mode? : Option FpMemMode :=
      if modeBits == 0 then some .unscaled
      else if modeBits == 1 then some .post
      else if modeBits == 3 then some .pre
      else none
    match mode? with
    | some mode =>
        some (.vFp (.misc (.byteMemIndexed isLoad signed dest64 bits mode
          (regField w 0) (regField w 5) (field w 12 9))))
    | none => none
  else if (w &&& 0xFFC00000) = 0x69400000 then
    some (.vFp (.misc (.ldpsw .offset (regField w 0) (regField w 10) (regField w 5) (field w 15 7))))
  else if (w &&& 0xFFC00000) = 0x69C00000 then
    some (.vFp (.misc (.ldpsw .pre (regField w 0) (regField w 10) (regField w 5) (field w 15 7))))
  else if (w &&& 0xFFC00000) = 0x68C00000 then
    some (.vFp (.misc (.ldpsw .post (regField w 0) (regField w 10) (regField w 5) (field w 15 7))))
  else if (w &&& 0xFFC00000) = 0x28000000 then
    some (.vFp (.misc (.stp32 .noAlloc (regField w 0) (regField w 10) (regField w 5) (field w 15 7))))
  else if (w &&& 0xFFC00000) = 0x28400000 then
    some (.vFp (.misc (.ldp32 .noAlloc (regField w 0) (regField w 10) (regField w 5) (field w 15 7))))
  else if (w &&& 0xFFC00000) = 0x29000000 then
    some (.vFp (.misc (.stp32 .offset (regField w 0) (regField w 10) (regField w 5) (field w 15 7))))
  else if (w &&& 0xFFC00000) = 0x29400000 then
    some (.vFp (.misc (.ldp32 .offset (regField w 0) (regField w 10) (regField w 5) (field w 15 7))))
  else if (w &&& 0xFFC00000) = 0x29800000 then
    some (.vFp (.misc (.stp32 .pre (regField w 0) (regField w 10) (regField w 5) (field w 15 7))))
  else if (w &&& 0xFFC00000) = 0x29C00000 then
    some (.vFp (.misc (.ldp32 .pre (regField w 0) (regField w 10) (regField w 5) (field w 15 7))))
  else if (w &&& 0xFFC00000) = 0x28800000 then
    some (.vFp (.misc (.stp32 .post (regField w 0) (regField w 10) (regField w 5) (field w 15 7))))
  else if (w &&& 0xFFC00000) = 0x28C00000 then
    some (.vFp (.misc (.ldp32 .post (regField w 0) (regField w 10) (regField w 5) (field w 15 7))))
  else if (w &&& 0x3E000000) = 0x2C000000 &&
      (((w >>> 30) &&& (3 : UInt32)) < 2 || (w &&& 0x01800000) = 0) then
    let sz := field w 30 2
    let bits : UInt32 := if sz == 0 then 32 else if sz == 1 then 64 else 128
    let modeBits := field w 23 2
    let mode : FpMemMode :=
      if modeBits == 0 then .noAlloc
      else if modeBits == 1 then .post
      else if modeBits == 2 then .offset
      else .pre
    let isLoad := ((w >>> 22) &&& (1 : UInt32)) != 0
    let rt := regField w 0
    let rt2 := regField w 10
    let rn := regField w 5
    let imm7 := field w 15 7
    if isLoad then
      some (.vFp (.misc (.pairQLoad bits mode rt rt2 rn imm7)))
    else
      some (.vFp (.misc (.pairQStore bits mode rt rt2 rn imm7)))
  else if (w &&& 0xFFC00000) = 0xAD400000 then
    some (.ldpQ (regField w 0) (regField w 10) (regField w 5) (field w 15 7))
  else if (w &&& 0xFFC00000) = 0xAD000000 then
    some (.stpQ (regField w 0) (regField w 10) (regField w 5) (field w 15 7))
  else if (w &&& 0xFFC00000) = 0xA9C00000 then
    some (.ldp64Pre (regField w 0) (regField w 10) (regField w 5) (field w 15 7))
  else if (w &&& 0xFFC00000) = 0xA9800000 then
    some (.stp64Pre (regField w 0) (regField w 10) (regField w 5) (field w 15 7))
  else if (w &&& 0xFFC00000) = 0xA8C00000 then
    some (.ldp64Post (regField w 0) (regField w 10) (regField w 5) (field w 15 7))
  else if (w &&& 0xFFC00000) = 0xA8800000 then
    some (.stp64Post (regField w 0) (regField w 10) (regField w 5) (field w 15 7))
  else if (w &&& 0xFFC00000) = 0xA9400000 then
    some (.ldp64 .offset (regField w 0) (regField w 10) (regField w 5) (field w 15 7))
  else if (w &&& 0xFFC00000) = 0xA9000000 then
    some (.stp64 .offset (regField w 0) (regField w 10) (regField w 5) (field w 15 7))
  else if (w &&& 0xFFC00000) = 0xA8400000 then
    some (.ldp64 .noAlloc (regField w 0) (regField w 10) (regField w 5) (field w 15 7))
  else if (w &&& 0xFFC00000) = 0xA8000000 then
    some (.stp64 .noAlloc (regField w 0) (regField w 10) (regField w 5) (field w 15 7))
  else if (w &&& 0xFFC00000) = 0xE9C00000 then
    some (.vFp (.misc (.smeZtOp (.unprivPair true .pre
      (regField w 0) (regField w 10) (regField w 5) (field w 15 7)))))
  else if (w &&& 0xFFC00000) = 0xE8C00000 then
    some (.vFp (.misc (.smeZtOp (.unprivPair true .post
      (regField w 0) (regField w 10) (regField w 5) (field w 15 7)))))
  else if (w &&& 0xFFC00000) = 0xE9400000 then
    some (.vFp (.misc (.smeZtOp (.unprivPair true .offset
      (regField w 0) (regField w 10) (regField w 5) (field w 15 7)))))
  else if (w &&& 0xFFC00000) = 0xE8400000 then
    some (.vFp (.misc (.smeZtOp (.unprivPair true .noAlloc
      (regField w 0) (regField w 10) (regField w 5) (field w 15 7)))))
  else if (w &&& 0xFFC00000) = 0xE9800000 then
    some (.vFp (.misc (.smeZtOp (.unprivPair false .pre
      (regField w 0) (regField w 10) (regField w 5) (field w 15 7)))))
  else if (w &&& 0xFFC00000) = 0xE8800000 then
    some (.vFp (.misc (.smeZtOp (.unprivPair false .post
      (regField w 0) (regField w 10) (regField w 5) (field w 15 7)))))
  else if (w &&& 0xFFC00000) = 0xE9000000 then
    some (.vFp (.misc (.smeZtOp (.unprivPair false .offset
      (regField w 0) (regField w 10) (regField w 5) (field w 15 7)))))
  else if (w &&& 0xFFC00000) = 0xE8000000 then
    some (.vFp (.misc (.smeZtOp (.unprivPair false .noAlloc
      (regField w 0) (regField w 10) (regField w 5) (field w 15 7)))))
  else if (w &&& 0xFFE0001F) = 0xD4000001 then
    some (.svc (field w 5 16))
  else if (w &&& 0xFFE0001F) = 0xD4000002 then
    some (.vFp (.misc (.hvc (field w 5 16))))
  else if (w &&& 0xFFE0001F) = 0xD4000003 then
    some (.vFp (.misc (.smc (field w 5 16))))
  else if (w &&& 0xFFFFFC1F) = 0xD65F0000 then
    some (.ret (regField w 5))
  else
    none

end Arm64