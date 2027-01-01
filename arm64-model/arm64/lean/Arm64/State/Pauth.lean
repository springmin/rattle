-- SPDX-License-Identifier: Apache-2.0
import Arm64.Syntax.Instr

namespace Arm64

/-! Pointer-authentication state and deterministic signing helpers.

    The repository models the observable PAuth contract (key selection,
    pointer-PAC field insertion/removal, TBI/MTX tag preservation,
    authentication failure corruption or FPAC/PACFail exceptions, enable
    gating and traps).  The cryptographic `ComputePAC` step is a deterministic
    in-model mixing function rather than a bit-exact QARMA implementation; it
    depends on the pointer, modifier and selected key and is stable across
    Lean and the examples. -/

/-- Feature/memory-tag configuration for PAuth: FEAT_FPAC / FPACCOMBINE
    failure exceptions, FEAT_PAuth2 XOR authentication, and the effective
    TCR TBI/TBID/MTX bits for the current two-range/single-range regime. -/
structure PauthMode where
  fpac : Bool := false
  fpacCombine : Bool := false
  pauth2 : Bool := false
  tbi0 : Bool := false
  tbi1 : Bool := false
  tbid0 : Bool := false
  tbid1 : Bool := false
  mtx0 : Bool := false
  mtx1 : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- APIA/APIB/APDA/APDB/APGA 128-bit keys (split into Lo/Hi words), the
    translated SCTLR_ELx.EnIA/EnIB/EnDA/EnDB enable bits, and PAuth mode. -/
structure PauthState where
  apiaLo : UInt64 := 0
  apiaHi : UInt64 := 0
  apibLo : UInt64 := 0
  apibHi : UInt64 := 0
  apdaLo : UInt64 := 0
  apdaHi : UInt64 := 0
  apdbLo : UInt64 := 0
  apdbHi : UInt64 := 0
  apgaLo : UInt64 := 0
  apgaHi : UInt64 := 0
  enIA : Bool := false
  enIB : Bool := false
  enDA : Bool := false
  enDB : Bool := false
  mode : PauthMode := {}
deriving DecidableEq, Repr, Inhabited

/-- Modeled PAC field placement for a 48-bit canonical VA (4 KiB granule,
    T0SZ = 16): logical address tags occupy bits [47:0], the PAC is placed in
    bits [63:56] and [54:48], and bit 55 preserves the upper/lower range. -/
def pauthBottomPacBit : Nat := 48
def pauthLow48Mask : UInt64 := 0x0000FFFFFFFFFFFF
def pauthPacTopByteMask : UInt64 := 0xFF00000000000000
def pauthPacMidMask : UInt64 := 0x007F000000000000
def pauthRangeBit : UInt64 := (1 : UInt64) <<< 55
def pauthErrorBitsMask : UInt64 := 0x6000000000000000
def pauthTopNibbleMask : UInt64 := 0xF000000000000000
def pauthTagNibbleMask : UInt64 := 0x0F00000000000000
def pauthExt55Mask : UInt64 := 0x00FF000000000000
def pauthLow53Mask : UInt64 := 0x001FFFFFFFFFFFFF
def pauthErrHighMask : UInt64 := 0xFF80000000000000

/-- Address[55] selects TBI1/TBID1/MTX1 versus TBI0/TBID0/MTX0. -/
def PauthMode.selectedHi (_m : PauthMode) (ptr : UInt64) : Bool :=
  ((ptr >>> 55) &&& (1 : UInt64)) != 0

/-- EffectiveTBI for a data pointer (`isInstr=false`) or instruction pointer
    (`isInstr=true`).  With FEAT_PAuth, instruction pointers require TBID=0
    in addition to TBI=1. -/
def PauthMode.effectiveTbi (m : PauthMode) (ptr : UInt64) (isInstr : Bool) : Bool :=
  let hi := m.selectedHi ptr
  let tbi := if hi then m.tbi1 else m.tbi0
  let tbid := if hi then m.tbid1 else m.tbid0
  tbi && (!isInstr || !tbid)

/-- EffectiveMTX is zero for instruction pointers and selects MTX0/1 for
    data pointers using address[55]. -/
def PauthMode.effectiveMtx (m : PauthMode) (ptr : UInt64) (isInstr : Bool) : Bool :=
  if isInstr then false
  else if m.selectedHi ptr then m.mtx1 else m.mtx0

/-- A deterministic 64-bit mixing primitive used by the modeled PAC
    computation (splitmix64-style finalizer). -/
def pauthMix64 (x : UInt64) : UInt64 :=
  let a := (x ^^^ (x >>> 30)) * (0xBF58476D1CE4E5B9 : UInt64)
  let b := (a ^^^ (a >>> 27)) * (0x94D049BB133111EB : UInt64)
  b ^^^ (b >>> 31)

/-- Deterministic keyed PAC value for `(data, modifier)` with the 128-bit key
    `keyHi:keyLo`.  The output's bits are consumed by the architectural
    insert/auth logic below. -/
def pauthComputePac (data modifier keyHi keyLo : UInt64) : UInt64 :=
  let h0 := pauthMix64 (data ^^^ keyLo)
  let h1 := pauthMix64 (h0 ^^^ keyHi)
  let h2 := pauthMix64 (h1 ^^^ modifier)
  let h3 := pauthMix64 (h2 + (0x9E3779B97F4A7C15 : UInt64))
  pauthMix64 h3

def pauthCanonicalHigh (signBit : UInt64) : UInt64 :=
  if signBit == 0 then 0 else (0xFFFF000000000000 : UInt64)

/-- Combine two modifiers for FEAT_PAuth_LR ComputePAC2: the QARMA
    implementation concatenates modifier2[36:5] with modifier1[35:4]. -/
def pauthCombineModifiers (modifier1 modifier2 : UInt64) : UInt64 :=
  (((modifier2 >>> 5) &&& (0xFFFFFFFF : UInt64)) <<< 32) |||
    ((modifier1 >>> 4) &&& (0xFFFFFFFF : UInt64))

/-- Sign `ptr` with `modifier`, key and PAuth mode (non-PAuth2 replacement or
    PAuth2 XOR insertion, with TBI top-byte and MTX tag-nibble preservation). -/
def pauthAddPacMode (mode : PauthMode) (data : Bool)
    (ptr modifier keyHi keyLo : UInt64) : UInt64 :=
  let isInstr := !data
  let tbi := mode.effectiveTbi ptr isInstr
  let mtx := mode.effectiveMtx ptr isInstr
  let bit55 := (ptr >>> 55) &&& (1 : UInt64)
  let bit63 := (ptr >>> 63) &&& (1 : UInt64)
  let selbit : UInt64 :=
    if tbi then bit55
    else if !isInstr then
      if mode.tbi0 || mode.tbi1 then bit55 else bit63
    else
      if (mode.tbi1 && !mode.tbid1) || (mode.tbi0 && !mode.tbid0) then
        bit55
      else bit63
  let ext55 : UInt64 := if selbit == 1 then pauthExt55Mask else 0
  let extPtr : UInt64 :=
    if tbi then
      (ptr &&& pauthPacTopByteMask) ||| ext55 ||| (ptr &&& pauthLow48Mask)
    else if mtx then
      (if selbit == 1 then pauthTopNibbleMask else 0) |||
        (ptr &&& pauthTagNibbleMask) ||| ext55 ||| (ptr &&& pauthLow48Mask)
    else
      pauthCanonicalHigh selbit ||| (ptr &&& pauthLow48Mask)
  let pac0 := pauthComputePac extPtr modifier keyHi keyLo
  if !mode.pauth2 then
    let topBit : Nat := if tbi then 55 else 63
    let segMask : UInt64 :=
      if tbi then pauthExt55Mask else (0xFFFF000000000000 : UInt64)
    let seg := ptr &&& segMask
    let noncanonical := seg != (0 : UInt64) && seg != segMask
    let flipBit : Nat := topBit - 1
    let pac :=
      if noncanonical then pac0 ^^^ ((1 : UInt64) <<< UInt64.ofNat flipBit) else pac0
    if tbi then
      (ptr &&& pauthPacTopByteMask) ||| (selbit <<< 55) |||
        (pac &&& pauthPacMidMask) ||| (ptr &&& pauthLow48Mask)
    else
      (pac &&& pauthPacTopByteMask) ||| (selbit <<< 55) |||
        (pac &&& pauthPacMidMask) ||| (ptr &&& pauthLow48Mask)
  else
    if tbi then
      (ptr &&& pauthPacTopByteMask) ||| (selbit <<< 55) |||
        ((ptr &&& pauthPacMidMask) ^^^ (pac0 &&& pauthPacMidMask)) |||
        (ptr &&& pauthLow48Mask)
    else if mtx then
      ((ptr &&& pauthTopNibbleMask) ^^^ (pac0 &&& pauthTopNibbleMask)) |||
        (ptr &&& pauthTagNibbleMask) ||| (selbit <<< 55) |||
        ((ptr &&& pauthPacMidMask) ^^^ (pac0 &&& pauthPacMidMask)) |||
        (ptr &&& pauthLow48Mask)
    else
      ((ptr &&& pauthPacTopByteMask) ^^^ (pac0 &&& pauthPacTopByteMask)) |||
        (selbit <<< 55) |||
        ((ptr &&& pauthPacMidMask) ^^^ (pac0 &&& pauthPacMidMask)) |||
        (ptr &&& pauthLow48Mask)

/-- FEAT_PAuth_LR two-modifier signing: CombinePAC2(data, modifier1,
    modifier2) maps to the modeled deterministic PAC using the concatenated
    modifier. -/
def pauthAddPacMode2 (mode : PauthMode) (data : Bool)
    (ptr modifier1 modifier2 keyHi keyLo : UInt64) : UInt64 :=
  pauthAddPacMode mode data ptr
    (pauthCombineModifiers modifier1 modifier2) keyHi keyLo

/-- Compatibility wrapper using the default non-TBI/non-PAuth2 mode. -/
def pauthAddPac (ptr modifier keyHi keyLo : UInt64) : UInt64 :=
  pauthAddPacMode {} false ptr modifier keyHi keyLo

/-- Authentication result: the restored/corrupted pointer and whether the
    check failed (for FPAC/PACFail enforcement by the caller). -/
structure PauthAuthResult where
  value : UInt64
  failed : Bool
deriving DecidableEq, Repr, Inhabited

/-- Authenticate `ptr` with `modifier`, key and PAuth mode.  In FEAT_PAuth
    failure corrupts pointer bits; in FEAT_PAuth2 the PAC bits are XORed and
    `failed` reports a canonicality/authentication failure. -/
def pauthAuthPointerMode (mode : PauthMode) (data : Bool)
    (ptr modifier keyHi keyLo keyNumber : UInt64) : PauthAuthResult :=
  let isInstr := !data
  let tbi := mode.effectiveTbi ptr isInstr
  let mtx := mode.effectiveMtx ptr isInstr
  let signBit := (ptr >>> 55) &&& (1 : UInt64)
  let ext55 : UInt64 := if signBit == 1 then pauthExt55Mask else 0
  let original : UInt64 :=
    if tbi then
      (ptr &&& pauthPacTopByteMask) ||| ext55 ||| (ptr &&& pauthLow48Mask)
    else if mtx then
      (if signBit == 1 then pauthTopNibbleMask else 0) |||
        (ptr &&& pauthTagNibbleMask) ||| ext55 ||| (ptr &&& pauthLow48Mask)
    else
      pauthCanonicalHigh signBit ||| (ptr &&& pauthLow48Mask)
  let pac := pauthComputePac original modifier keyHi keyLo
  let errorCode :=
    (keyNumber <<< 1) ||| ((keyNumber ^^^ (1 : UInt64)) &&& (1 : UInt64))
  if !mode.pauth2 then
    if tbi then
      let ok := (pac &&& pauthPacMidMask) == (ptr &&& pauthPacMidMask)
      if ok then { value := original, failed := false }
      else
        { value :=
            (original &&& pauthErrHighMask) |||
            ((errorCode &&& (3 : UInt64)) <<< 53) |||
            (original &&& pauthLow53Mask),
          failed := true }
    else
      let ok :=
        ((pac &&& pauthPacTopByteMask) == (ptr &&& pauthPacTopByteMask)) &&
        ((pac &&& pauthPacMidMask) == (ptr &&& pauthPacMidMask))
      if ok then { value := original, failed := false }
      else
        { value :=
            (original &&& (0x8000000000000000 : UInt64)) |||
            ((errorCode &&& (3 : UInt64)) <<< 61) |||
            (original &&& (0x1FFFFFFFFFFFFFFF : UInt64)),
          failed := true }
  else
    let result : UInt64 :=
      if tbi then
        (ptr &&& pauthPacTopByteMask) ||| (ptr &&& pauthRangeBit) |||
          ((ptr &&& pauthPacMidMask) ^^^ (pac &&& pauthPacMidMask)) |||
          (ptr &&& pauthLow48Mask)
      else if mtx then
        ((ptr &&& pauthTopNibbleMask) ^^^ (pac &&& pauthTopNibbleMask)) |||
          (ptr &&& pauthTagNibbleMask) ||| (ptr &&& pauthRangeBit) |||
          ((ptr &&& pauthPacMidMask) ^^^ (pac &&& pauthPacMidMask)) |||
          (ptr &&& pauthLow48Mask)
      else
        ((ptr &&& pauthPacTopByteMask) ^^^ (pac &&& pauthPacTopByteMask)) |||
          (ptr &&& pauthRangeBit) |||
          ((ptr &&& pauthPacMidMask) ^^^ (pac &&& pauthPacMidMask)) |||
          (ptr &&& pauthLow48Mask)
    let sign55 := (result >>> 55) &&& (1 : UInt64)
    let expectedMid : UInt64 := if sign55 == 1 then pauthPacMidMask else 0
    let expectedTop : UInt64 := if sign55 == 1 then pauthTopNibbleMask else 0
    let canonical : Bool :=
      if tbi then (result &&& pauthPacMidMask) == expectedMid
      else if mtx then
        ((result &&& pauthPacMidMask) == expectedMid) &&
          ((result &&& pauthTopNibbleMask) == expectedTop)
      else
        (result &&& (0xFFFF000000000000 : UInt64)) ==
          (if sign55 == 1 then (0xFFFF000000000000 : UInt64) else 0)
    { value := result, failed := !canonical }

/-- FEAT_PAuth_LR two-modifier authentication. -/
def pauthAuthPointerMode2 (mode : PauthMode) (data : Bool)
    (ptr modifier1 modifier2 keyHi keyLo keyNumber : UInt64) : PauthAuthResult :=
  pauthAuthPointerMode mode data ptr
    (pauthCombineModifiers modifier1 modifier2) keyHi keyLo keyNumber

/-- Compatibility wrapper using the default non-TBI/non-PAuth2 mode. -/
def pauthAuthPointer (ptr modifier keyHi keyLo keyNumber : UInt64) : UInt64 :=
  (pauthAuthPointerMode {} false ptr modifier keyHi keyLo keyNumber).value

/-- Strip the PAC field for a specific PAuth mode (preserving TBI top byte or
    MTX tag nibble where enabled). -/
def pauthStripPointerMode (mode : PauthMode) (data : Bool) (ptr : UInt64) : UInt64 :=
  let isInstr := !data
  let tbi := mode.effectiveTbi ptr isInstr
  let mtx := mode.effectiveMtx ptr isInstr
  let signBit := (ptr >>> 55) &&& (1 : UInt64)
  let ext55 : UInt64 := if signBit == 1 then pauthExt55Mask else 0
  if tbi then
    (ptr &&& pauthPacTopByteMask) ||| ext55 ||| (ptr &&& pauthLow48Mask)
  else if mtx then
    (if signBit == 1 then pauthTopNibbleMask else 0) |||
      (ptr &&& pauthTagNibbleMask) ||| ext55 ||| (ptr &&& pauthLow48Mask)
  else
    pauthCanonicalHigh signBit ||| (ptr &&& pauthLow48Mask)

def pauthStripPointer (ptr : UInt64) : UInt64 :=
  pauthStripPointerMode {} false ptr

/-- PACFail syndrome: `data::key_number` in ISS[1:0]. -/
def pauthFailSyndrome (data : Bool) (keyNumber : UInt64) : UInt32 :=
  (if data then (2 : UInt32) else 0) ||| (keyNumber.toUInt32 &&& 3)

/-- Key kind selected by an instruction. -/
def PauthOp.keyKind? : PauthOp → Option PauthKeyKind
  | .pacia | .autia | .paciza | .autiza
  | .pacia1716 | .autia1716 | .paciasp | .autiasp | .paciaz | .autiaz
  | .pacia171615 | .autia171615 | .paciasppc | .pacnbiasppc
  | .autiasppc | .autiasppcr => some .ia
  | .pacib | .autib | .pacizb | .autizb
  | .pacib1716 | .autib1716 | .pacibsp | .autibsp | .pacibz | .autibz
  | .pacib171615 | .autib171615 | .pacibsppc | .pacnbibsppc
  | .autibsppc | .autibsppcr => some .ib
  | .pacda | .autda | .pacdza | .autdza => some .da
  | .pacdb | .autdb | .pacdzb | .autdzb => some .db
  | .pacga => some .ga
  | .xpaci | .xpacd | .xpaclri => none

def PauthOp.isAuth : PauthOp → Bool
  | .autia | .autib | .autda | .autdb
  | .autiza | .autizb | .autdza | .autdzb
  | .autia1716 | .autib1716 | .autiasp | .autibsp
  | .autiaz | .autibz
  | .autia171615 | .autib171615 | .autiasppc | .autibsppc
  | .autiasppcr | .autibsppcr => true
  | _ => false

def PauthOp.isZeroModifier : PauthOp → Bool
  | .paciza | .pacizb | .pacdza | .pacdzb
  | .autiza | .autizb | .autdza | .autdzb
  | .paciaz | .pacibz | .autiaz | .autibz => true
  | _ => false

def PauthKeyKind.keyNumber : PauthKeyKind → UInt64
  | .ib | .db => 1
  | _ => 0

def PauthKeyKind.isData : PauthKeyKind → Bool
  | .da | .db => true
  | _ => false

def PauthState.keyHi (p : PauthState) : PauthKeyKind → UInt64
  | .ia => p.apiaHi
  | .ib => p.apibHi
  | .da => p.apdaHi
  | .db => p.apdbHi
  | .ga => p.apgaHi

def PauthState.keyLo (p : PauthState) : PauthKeyKind → UInt64
  | .ia => p.apiaLo
  | .ib => p.apibLo
  | .da => p.apdaLo
  | .db => p.apdbLo
  | .ga => p.apgaLo

def PauthState.keyEnabled (p : PauthState) : PauthKeyKind → Bool
  | .ia => p.enIA
  | .ib => p.enIB
  | .da => p.enDA
  | .db => p.enDB
  | .ga => true

/-- Authenticate a branch target for BRAA/BLRAA/RETAA/ERETAA-style
    instructions.  Branch authentication is a combined operation for FPAC
    purposes; the raw pointer is returned when the key class is disabled. -/
def PauthState.branchAuthTargetResult (p : PauthState) (keyB : Bool)
    (ptr modifier : UInt64) : PauthAuthResult :=
  let k : PauthKeyKind := if keyB then .ib else .ia
  if !p.keyEnabled k then { value := ptr, failed := false }
  else
    pauthAuthPointerMode p.mode false ptr modifier
      (p.keyHi k) (p.keyLo k) k.keyNumber

def PauthState.branchAuthTarget (p : PauthState) (keyB : Bool)
    (ptr modifier : UInt64) : UInt64 :=
  (p.branchAuthTargetResult keyB ptr modifier).value

/-- Two-modifier branch authentication for RETAASPPC/RETABSPPC forms. -/
def PauthState.branchAuthTargetResult2 (p : PauthState) (keyB : Bool)
    (ptr modifier1 modifier2 : UInt64) : PauthAuthResult :=
  let k : PauthKeyKind := if keyB then .ib else .ia
  if !p.keyEnabled k then { value := ptr, failed := false }
  else
    pauthAuthPointerMode2 p.mode false ptr modifier1 modifier2
      (p.keyHi k) (p.keyLo k) k.keyNumber

def PauthState.branchAuthTarget2 (p : PauthState) (keyB : Bool)
    (ptr modifier1 modifier2 : UInt64) : UInt64 :=
  (p.branchAuthTargetResult2 keyB ptr modifier1 modifier2).value

inductive PauthResult where
  | ok (value : UInt64)
  | pacFail (syndrome : UInt32)
deriving DecidableEq, Repr, Inhabited

/-- Sign or authenticate the pointer in `X[rd]` for PAC/AUT/XPAC/PACGA.
    Disabled key classes make PAC/AUT instructions behave as a NOP; FPAC
    turns failed AUT authentication into a PACFail result. -/
def PauthState.execPauthResult (p : PauthState) (op : PauthOp)
    (rdVal rnVal rmVal : UInt64) : PauthResult :=
  let modifier := if op.isZeroModifier then 0 else rnVal
  match op with
  | .xpaci | .xpaclri =>
      .ok (pauthStripPointerMode p.mode false rdVal)
  | .xpacd =>
      .ok (pauthStripPointerMode p.mode true rdVal)
  | .pacga =>
      let pac := pauthComputePac rnVal rmVal p.apgaHi p.apgaLo
      .ok (pac &&& (0xFFFFFFFF00000000 : UInt64))
  | _ =>
      match op.keyKind? with
      | some k =>
          if !p.keyEnabled k then .ok rdVal
          else
            let data := k.isData
            let keyHi := p.keyHi k
            let keyLo := p.keyLo k
            if op.isAuth then
              let res := pauthAuthPointerMode p.mode data rdVal modifier
                keyHi keyLo k.keyNumber
              if res.failed && (p.mode.fpacCombine || p.mode.fpac) then
                .pacFail (pauthFailSyndrome data k.keyNumber)
              else .ok res.value
            else
              .ok (pauthAddPacMode p.mode data rdVal modifier keyHi keyLo)
      | none => .ok rdVal

/-- FEAT_PAuth_LR two-modifier PAC/AUT execution using the same key
    enable, deterministic QARMA-modeled PAC and FPAC failure rules. -/
def PauthState.execPauthTwoResult (p : PauthState) (op : PauthOp)
    (rdVal modifier1 modifier2 : UInt64) : PauthResult :=
  match op.keyKind? with
  | some k =>
      if !p.keyEnabled k then .ok rdVal
      else
        let data := k.isData
        let keyHi := p.keyHi k
        let keyLo := p.keyLo k
        if op.isAuth then
          let res := pauthAuthPointerMode2 p.mode data rdVal
            modifier1 modifier2 keyHi keyLo k.keyNumber
          if res.failed && (p.mode.fpacCombine || p.mode.fpac) then
            .pacFail (pauthFailSyndrome data k.keyNumber)
          else .ok res.value
        else
          .ok (pauthAddPacMode2 p.mode data rdVal
            modifier1 modifier2 keyHi keyLo)
  | none => .ok rdVal

/-- Value-only compatibility wrapper for `execPauthResult`. -/
def PauthState.execPauth (p : PauthState) (op : PauthOp)
    (rdVal rnVal rmVal : UInt64) : UInt64 :=
  match p.execPauthResult op rdVal rnVal rmVal with
  | .ok v => v
  | .pacFail _ => rdVal

end Arm64
