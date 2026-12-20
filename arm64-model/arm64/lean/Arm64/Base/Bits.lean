-- SPDX-License-Identifier: Apache-2.0
namespace Arm64

/-- Low `n` bits set; `n >= 64` gives all ones. -/
def maskBits (n : Nat) : UInt64 :=
  if n >= 64 then ~~~(0 : UInt64)
  else ((1 : UInt64) <<< UInt64.ofNat n) - 1

def rorNat (x : Nat) (width r : Nat) : Nat :=
  if width == 0 || r == 0 then x
  else
    let mask := (1 <<< width) - 1
    ((x >>> r) ||| (x <<< (width - r))) &&& mask

private def replicateBits (elem esize : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => replicateBits elem esize k (acc ||| (elem <<< (k * esize)))

/-- AArch64 `DecodeBitMasks` for logical (immediate) instructions, 64-bit variant. -/
def bitMaskImm? (n : UInt32) (immr imms : UInt32) : Option UInt64 :=
  let nbit := n &&& 1
  let invImms := (63 - (imms.toNat &&& 63))
  let need := (if nbit != 0 then 64 else 0) + invImms
  if need == 0 then none
  else
    let len := Nat.log2 need
    let esize := 1 <<< len
    let levels := esize - 1
    let s := imms.toNat &&& levels
    let r := immr.toNat &&& levels
    if s == levels then none
    else
      let welem := (1 <<< (s + 1)) - 1
      let elem := rorNat welem esize r
      let reps := 64 / esize
      let all := replicateBits elem esize reps 0
      some (UInt64.ofNat all)

theorem bitmask_ff : bitMaskImm? 1 0 7 = some 0xFF := by native_decide
theorem bitmask_ff00 : bitMaskImm? 0 8 39 = some 0xFF00FF00FF00FF00 := by native_decide
theorem bitmask_0f : bitMaskImm? 0 0 51 = some 0x0F0F0F0F0F0F0F0F := by native_decide
theorem bitmask_fff0 : bitMaskImm? 1 60 59 = some 0xFFFFFFFFFFFFFFF0 := by native_decide
theorem bitmask_reserved : bitMaskImm? 1 0 63 = none := by native_decide

end Arm64
