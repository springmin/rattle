-- SPDX-License-Identifier: Apache-2.0
import Arm64.Syntax.Instr

namespace Arm64

/-! Pointer-authentication state and deterministic signing helpers.

    The repository models the observable PAuth contract (key selection,
    pointer-PAC field insertion/removal, authentication failure corruption,
    enable gating and traps).  The cryptographic `ComputePAC` step is a
    deterministic in-model mixing function rather than a bit-exact QARMA
    implementation; it depends on the pointer, modifier and selected key and
    is stable across Lean and the examples. -/

/-- APIA/APIB/APDA/APDB/APGA 128-bit keys (split into Lo/Hi words) and the
    translated SCTLR_ELx.EnIA/EnIB/EnDA/EnDB enable bits. -/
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

/-- Sign `ptr` with `modifier` and the selected key, returning the tagged
    pointer with the PAC inserted into its modeled top field. -/
def pauthAddPac (ptr modifier keyHi keyLo : UInt64) : UInt64 :=
  let sel := (ptr >>> 63) &&& (1 : UInt64)
  let extPtr := pauthCanonicalHigh sel ||| (ptr &&& pauthLow48Mask)
  let pac := pauthComputePac extPtr modifier keyHi keyLo
  (pac &&& pauthPacTopByteMask) ||| (sel <<< 55) |||
    (pac &&& pauthPacMidMask) ||| (ptr &&& pauthLow48Mask)

/-- Authenticate `ptr` with `modifier` and the selected key.  On mismatch
    bits [62:61] are overwritten with `keyNumber :: NOT(keyNumber)` and the
    remaining pointer is preserved, matching the FEAT_PAuth failure model. -/
def pauthAuthPointer (ptr modifier keyHi keyLo keyNumber : UInt64) : UInt64 :=
  let signBit := (ptr >>> 55) &&& (1 : UInt64)
  let original := pauthCanonicalHigh signBit ||| (ptr &&& pauthLow48Mask)
  let pac := pauthComputePac original modifier keyHi keyLo
  let ok :=
    ((pac &&& pauthPacTopByteMask) == (ptr &&& pauthPacTopByteMask)) &&
    ((pac &&& pauthPacMidMask) == (ptr &&& pauthPacMidMask))
  if ok then original
  else
    let errorCode := (keyNumber <<< 1) ||| ((keyNumber ^^^ (1 : UInt64)) &&& (1 : UInt64))
    (original &&& (0x8000000000000000 : UInt64)) |||
      ((errorCode &&& (3 : UInt64)) <<< 61) |||
      (original &&& (0x1FFFFFFFFFFFFFFF : UInt64))

/-- Strip the PAC field, restoring extension bits from bit 55. -/
def pauthStripPointer (ptr : UInt64) : UInt64 :=
  let signBit := (ptr >>> 55) &&& (1 : UInt64)
  pauthCanonicalHigh signBit ||| (ptr &&& pauthLow48Mask)

/-- Key kind selected by an instruction. -/
def PauthOp.keyKind? : PauthOp → Option PauthKeyKind
  | .pacia | .autia | .paciza | .autiza
  | .pacia1716 | .autia1716 | .paciasp | .autiasp | .paciaz | .autiaz => some .ia
  | .pacib | .autib | .pacizb | .autizb
  | .pacib1716 | .autib1716 | .pacibsp | .autibsp | .pacibz | .autibz => some .ib
  | .pacda | .autda | .pacdza | .autdza => some .da
  | .pacdb | .autdb | .pacdzb | .autdzb => some .db
  | .pacga => some .ga
  | .xpaci | .xpacd | .xpaclri => none

def PauthOp.isAuth : PauthOp → Bool
  | .autia | .autib | .autda | .autdb
  | .autiza | .autizb | .autdza | .autdzb
  | .autia1716 | .autib1716 | .autiasp | .autibsp
  | .autiaz | .autibz => true
  | _ => false

def PauthOp.isZeroModifier : PauthOp → Bool
  | .paciza | .pacizb | .pacdza | .pacdzb
  | .autiza | .autizb | .autdza | .autdzb
  | .paciaz | .pacibz | .autiaz | .autibz => true
  | _ => false

def PauthKeyKind.keyNumber : PauthKeyKind → UInt64
  | .ib | .db => 1
  | _ => 0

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
    instructions, returning the raw pointer when the key class is disabled. -/
def PauthState.branchAuthTarget (p : PauthState) (keyB : Bool)
    (ptr modifier : UInt64) : UInt64 :=
  let k : PauthKeyKind := if keyB then .ib else .ia
  if !p.keyEnabled k then ptr
  else pauthAuthPointer ptr modifier (p.keyHi k) (p.keyLo k) k.keyNumber

/-- Sign or authenticate the pointer in `X[rd]` for PAC/AUT/XPAC/PACGA.
    `rdVal`, `rnVal` and `rmVal` are the source register values supplied by the
    caller (with Rn read via SP semantics where applicable).  Disabled key
    classes make PAC/AUT instructions behave as a NOP. -/
def PauthState.execPauth (p : PauthState) (op : PauthOp)
    (rdVal rnVal rmVal : UInt64) : UInt64 :=
  let modifier := if op.isZeroModifier then 0 else rnVal
  match op with
  | .xpaci | .xpacd | .xpaclri => pauthStripPointer rdVal
  | .pacga =>
      let pac := pauthComputePac rnVal rmVal p.apgaHi p.apgaLo
      (pac &&& (0xFFFFFFFF00000000 : UInt64))
  | _ =>
      match op.keyKind? with
      | some k =>
          if !p.keyEnabled k then rdVal
          else
            let keyHi := p.keyHi k
            let keyLo := p.keyLo k
            if op.isAuth then
              pauthAuthPointer rdVal modifier keyHi keyLo k.keyNumber
            else
              pauthAddPac rdVal modifier keyHi keyLo
      | none => rdVal

end Arm64
