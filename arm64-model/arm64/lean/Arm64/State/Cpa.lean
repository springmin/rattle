-- SPDX-License-Identifier: Apache-2.0
import Arm64.Syntax.Instr

namespace Arm64

/-! FEAT_CPA / FEAT_CPA2 checked pointer arithmetic helpers.

    PointerCheckAtEL poisons the top bits of a pointer result when the
    checked-pointer control (CPTA/CPTM) is active and either the result's top
    byte differs from the base pointer's top byte, the base already has a
    corrupt bit-55/bit-54 canonical relationship, or a signed multiplication
    overflow was detected with CPTM enabled. -/

def cpaTopByteMask : UInt64 := 0xFF00000000000000
def cpaTop9Mask : UInt64 := 0xFF80000000000000
def cpaBit54Mask : UInt64 := (1 : UInt64) <<< 54
def cpaTwoPow63 : Int := 9223372036854775808
def cpaTwoPow64 : Int := 18446744073709551616

def cpaU64ToSigned (v : UInt64) : Int :=
  let n : Int := v.toNat
  if v >= (0x8000000000000000 : UInt64) then n - cpaTwoPow64 else n

def cpaIntToU64 (i : Int) : UInt64 :=
  let r := i % cpaTwoPow64
  let r' := if r < 0 then r + cpaTwoPow64 else r
  UInt64.ofNat r'.toNat

/-- Signed 64-bit multiply returning the low 64 bits and whether the full
    signed product is not representable as a signed 64-bit integer. -/
def cpaMulSigned64 (a b : UInt64) : UInt64 × Bool :=
  let prod := cpaU64ToSigned a * cpaU64ToSigned b
  let lo := cpaIntToU64 prod
  (lo, prod != cpaU64ToSigned lo)

/-- PointerCheckAtEL: poison result bits [63:54] when a changed top byte,
    pre-existing non-canonical base, or detected multiply overflow triggers
    the active CPTA/CPTM control. -/
def cpaPointerCheck (cpta cptm : Bool) (result base : UInt64)
    (cptmDetected : Bool) : UInt64 :=
  let baseBit55 := (base >>> 55) &&& (1 : UInt64)
  let baseBit54 := (base >>> 54) &&& (1 : UInt64)
  let previousDetection := baseBit55 != baseBit54
  let resultTop := result &&& cpaTopByteMask
  let baseTop := base &&& cpaTopByteMask
  let cptaDetected := (resultTop != baseTop) || previousDetection
  if (cptaDetected && cpta) || (cptmDetected && cptm) then
    let rv := (result &&& ~~~cpaTop9Mask) ||| (base &&& cpaTop9Mask)
    let bit55 := (rv >>> 55) &&& (1 : UInt64)
    let bit54 := if bit55 == 0 then (1 : UInt64) else 0
    (rv &&& ~~~cpaBit54Mask) ||| (bit54 <<< 54)
  else result

def cpaAdd (cpta cptm : Bool) (a b : UInt64) : UInt64 :=
  cpaPointerCheck cpta cptm (a + b) a false

def cpaSub (cpta cptm : Bool) (a b : UInt64) : UInt64 :=
  cpaPointerCheck cpta cptm (a - b) a false

def cpaMultiplyAdd (cpta cptm : Bool) (isSub : Bool)
    (op1 op2 addend : UInt64) : UInt64 :=
  let (lo, overflow) := cpaMulSigned64 op1 op2
  let result := if isSub then addend - lo else addend + lo
  cpaPointerCheck cpta cptm result addend overflow

end Arm64
