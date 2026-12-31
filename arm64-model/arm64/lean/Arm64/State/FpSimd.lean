-- SPDX-License-Identifier: Apache-2.0
import Arm64.Syntax.Instr

namespace Arm64

/-- A 128-bit SIMD/FP register (two 64-bit halves). -/
structure VReg where
  lo : UInt64 := 0
  hi : UInt64 := 0
deriving DecidableEq, Repr, Inhabited

structure FpRegFile where
  v : Fin 32 → VReg

def FpRegFile.zero : FpRegFile := ⟨fun _ => {}⟩

def FpRegFile.get (rf : FpRegFile) (r : Reg) : VReg := rf.v r

def FpRegFile.set (rf : FpRegFile) (r : Reg) (x : VReg) : FpRegFile :=
  ⟨fun j => if j = r then x else rf.v j⟩

/-- Scalar FP/SIMD architectural state: V0-V31, FPCR and FPSR. -/
structure FpState where
  regs : FpRegFile := FpRegFile.zero
  fpcr : UInt64 := 0
  fpsr : UInt32 := 0
deriving Inhabited

/-- FEAT_AFP FPCR control bits FIZ/AH/NEP (bits [2:0]). -/
def fpcrFizBit : UInt64 := 1
def fpcrAhBit : UInt64 := 2
def fpcrNepBit : UInt64 := 4
def fpcrAfpMask : UInt64 := 7

/-- Writable/implemented FPCR fields (FIZ/AH/NEP, exception enables,
    EBF, IDE, FZ16, RMode, FZ/DN/AHP). -/
def fpcrWritableMask : UInt64 := 0x07C8BF07

/-- FPCR writable mask with FEAT_AFP bits [2:0] RES0 when AFP is absent. -/
def fpcrWritableMaskFor (afp : Bool) : UInt64 :=
  if afp then fpcrWritableMask else fpcrWritableMask &&& ~~~fpcrAfpMask

/-- Writable FPSR fields: NZCV, QC, cumulative exception flags. -/
def fpsrWritableMask : UInt32 := 0xF800009F

def FpState.getS (s : FpState) (r : Reg) : UInt32 := (s.regs.get r).lo.toUInt32

def FpState.setS (s : FpState) (r : Reg) (x : UInt32) : FpState :=
  let old := s.regs.get r
  { s with regs := s.regs.set r { old with lo := x.toUInt64, hi := 0 } }

def FpState.getH (s : FpState) (r : Reg) : UInt32 :=
  (s.regs.get r).lo.toUInt32 &&& 0xFFFF

def FpState.setH (s : FpState) (r : Reg) (x : UInt32) : FpState :=
  let old := s.regs.get r
  { s with regs := s.regs.set r { old with lo := (x &&& 0xFFFF).toUInt64, hi := 0 } }

def FpState.getD (s : FpState) (r : Reg) : UInt64 := (s.regs.get r).lo

def FpState.setD (s : FpState) (r : Reg) (x : UInt64) : FpState :=
  let old := s.regs.get r
  { s with regs := s.regs.set r { old with lo := x } }

def FpState.getV (s : FpState) (r : Reg) : VReg := s.regs.get r

def FpState.setV (s : FpState) (r : Reg) (x : VReg) : FpState :=
  { s with regs := s.regs.set r x }

def float32Bits (x : UInt32) : Float32 := Float32.ofBits x

def bitsFloat32 (x : Float32) : UInt32 := Float32.toBits x

def floatBits (x : UInt64) : Float := Float.ofBits x

def bitsFloat (x : Float) : UInt64 := Float.toBits x

def fpAddBits (a b : UInt64) : UInt64 := bitsFloat (floatBits a + floatBits b)
def fpSubBits (a b : UInt64) : UInt64 := bitsFloat (floatBits a - floatBits b)
def fpMulBits (a b : UInt64) : UInt64 := bitsFloat (floatBits a * floatBits b)
def fpDivBits (a b : UInt64) : UInt64 := bitsFloat (floatBits a / floatBits b)

structure FpFlags where
  n : Bool := false
  z : Bool := false
  c : Bool := false
  v : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- AArch64 FCMP condition-code result for two double-precision bit patterns. -/
def fpCompareFlags (a b : UInt64) : FpFlags :=
  let fa := floatBits a
  let fb := floatBits b
  if Float.isNaN fa || Float.isNaN fb then
    { n := false, z := false, c := true, v := true }
  else if fa == fb then
    { n := false, z := true, c := true, v := false }
  else if fa < fb then
    { n := true, z := false, c := false, v := false }
  else
    { n := false, z := false, c := true, v := false }

/-- Byte-wise addition of two 64-bit halves without carry propagation between bytes. -/
def addBytesAux (a b : UInt64) : Nat → Nat → UInt64 → UInt64
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
      let ai := (a >>> UInt64.ofNat (8 * i)) &&& 0xFF
      let bi := (b >>> UInt64.ofNat (8 * i)) &&& 0xFF
      let si := (ai + bi) &&& 0xFF
      addBytesAux a b fuel (i + 1) (acc ||| (si <<< UInt64.ofNat (8 * i)))

def addBytes8 (a b : UInt64) : UInt64 := addBytesAux a b 8 0 0

def addBytes16 (a b : VReg) : VReg :=
  { lo := addBytes8 a.lo b.lo, hi := addBytes8 a.hi b.hi }


/-! Generic AdvSIMD lane helpers shared by vector arithmetic, compare and shift operations. -/

def vecSizeBits : VecSize → Nat
  | .b16 | .b8 => 8
  | .h8 | .h4 => 16
  | .s4 | .s2 => 32
  | .d2 => 64

def vecSizeIsQ : VecSize → Bool
  | .b16 | .h8 | .s4 | .d2 => true
  | .b8 | .h4 | .s2 => false

def laneMaskN (bits : Nat) : UInt64 :=
  if bits >= 64 then 0xFFFFFFFFFFFFFFFF
  else ((1 : UInt64) <<< UInt64.ofNat bits) - 1

def laneGetN (half : UInt64) (bits idx : Nat) : UInt64 :=
  (half >>> UInt64.ofNat (bits * idx)) &&& laneMaskN bits

def laneSignedN (x : UInt64) (bits : Nat) : Int :=
  let m := laneMaskN bits
  let v := x &&& m
  if bits >= 64 then
    if (v >>> 63) != 0 then (v.toNat : Int) - (2 : Int) ^ 64 else (v.toNat : Int)
  else if ((v >>> UInt64.ofNat (bits - 1)) &&& 1) != 0 then
    (v.toNat : Int) - (2 : Int) ^ bits
  else (v.toNat : Int)

def signExtendN (x : UInt64) (bits : Nat) : UInt64 :=
  let m := laneMaskN bits
  let v := x &&& m
  if bits < 64 && ((v >>> UInt64.ofNat (bits - 1)) &&& 1) != 0 then v ||| ~~~m else v

def mapLanesAux (bits : Nat) (f : UInt64 → UInt64 → UInt64) (a b : UInt64) :
    Nat → Nat → UInt64 → UInt64
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
      let x := laneGetN a bits i
      let y := laneGetN b bits i
      let r := (f x y) &&& laneMaskN bits
      mapLanesAux bits f a b fuel (i + 1) (acc ||| (r <<< UInt64.ofNat (bits * i)))

def mapLanes3Aux (bits : Nat) (f : UInt64 → UInt64 → UInt64 → UInt64)
    (a b c : UInt64) : Nat → Nat → UInt64 → UInt64
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
      let x := laneGetN a bits i
      let y := laneGetN b bits i
      let z := laneGetN c bits i
      let r := (f x y z) &&& laneMaskN bits
      mapLanes3Aux bits f a b c fuel (i + 1) (acc ||| (r <<< UInt64.ofNat (bits * i)))

def vecMap3 (size : VecSize) (f : UInt64 → UInt64 → UInt64 → UInt64)
    (a b c : VReg) : VReg :=
  let bits := vecSizeBits size
  let lanes := 64 / bits
  let lo := mapLanes3Aux bits f a.lo b.lo c.lo lanes 0 0
  let hi := if vecSizeIsQ size then mapLanes3Aux bits f a.hi b.hi c.hi lanes 0 0 else 0
  { lo := lo, hi := hi }

def vecMap2 (size : VecSize) (f : UInt64 → UInt64 → UInt64) (a b : VReg) : VReg :=
  let bits := vecSizeBits size
  let lanes := 64 / bits
  let lo := mapLanesAux bits f a.lo b.lo lanes 0 0
  let hi := if vecSizeIsQ size then mapLanesAux bits f a.hi b.hi lanes 0 0 else 0
  { lo := lo, hi := hi }

def mapLane1Aux (bits : Nat) (f : UInt64 → UInt64) (a : UInt64) :
    Nat → Nat → UInt64 → UInt64
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
      let x := laneGetN a bits i
      let r := (f x) &&& laneMaskN bits
      mapLane1Aux bits f a fuel (i + 1) (acc ||| (r <<< UInt64.ofNat (bits * i)))

def vecMap1 (size : VecSize) (f : UInt64 → UInt64) (a : VReg) : VReg :=
  let bits := vecSizeBits size
  let lanes := 64 / bits
  let lo := mapLane1Aux bits f a.lo lanes 0 0
  let hi := if vecSizeIsQ size then mapLane1Aux bits f a.hi lanes 0 0 else 0
  { lo := lo, hi := hi }


/-- Saturating signed/unsigned AdvSIMD arithmetic helpers. -/
def clampSignedLane (v : Int) (bits : Nat) : Int :=
  let hi := (2 : Int) ^ (bits - 1) - 1
  let lo := -((2 : Int) ^ (bits - 1))
  if v > hi then hi else if v < lo then lo else v

def signedLaneToBits (v : Int) (bits : Nat) : UInt64 :=
  if v >= 0 then UInt64.ofNat v.toNat
  else UInt64.ofNat ((v + (2 : Int) ^ bits).toNat)

def satAddUnsignedLane (x y : UInt64) (bits : Nat) : UInt64 :=
  let m := (1 <<< bits) - 1
  let s := x.toNat + y.toNat
  UInt64.ofNat (if s > m then m else s)

def satSubUnsignedLane (x y : UInt64) (bits : Nat) : UInt64 :=
  if x.toNat >= y.toNat then UInt64.ofNat (x.toNat - y.toNat) else 0

def satAddSignedLane (x y : UInt64) (bits : Nat) : UInt64 :=
  let a := laneSignedN x bits
  let b := laneSignedN y bits
  signedLaneToBits (clampSignedLane (a + b) bits) bits

def satSubSignedLane (x y : UInt64) (bits : Nat) : UInt64 :=
  let a := laneSignedN x bits
  let b := laneSignedN y bits
  signedLaneToBits (clampSignedLane (a - b) bits) bits

def absDiffSignedLane (x y : UInt64) (bits : Nat) : UInt64 :=
  let d := laneSignedN x bits - laneSignedN y bits
  UInt64.ofNat (if d < 0 then (-d).toNat else d.toNat)

def absDiffUnsignedLane (x y : UInt64) : UInt64 :=
  if x >= y then x - y else y - x

def satLane (op : VSatKind) (x y : UInt64) (bits : Nat) : UInt64 :=
  match op with
  | .sqadd => satAddSignedLane x y bits
  | .uqadd => satAddUnsignedLane x y bits
  | .sqsub => satSubSignedLane x y bits
  | .uqsub => satSubUnsignedLane x y bits
  | .sabd => absDiffSignedLane x y bits
  | .uabd => absDiffUnsignedLane x y

def vecSatBin (size : VecSize) (op : VSatKind) (a b : VReg) : VReg :=
  let bits := vecSizeBits size
  vecMap2 size (fun x y => satLane op x y bits) a b

def bitMaskBytesAux (imm8 : UInt64) : Nat → Nat → UInt64 → UInt64
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
      let b : UInt64 := if ((imm8 >>> UInt64.ofNat i) &&& 1) != 0 then 0xFF else 0
      bitMaskBytesAux imm8 fuel (i + 1) (acc ||| (b <<< UInt64.ofNat (8 * i)))

def expandBitsToBytes (imm8 : UInt64) : UInt64 :=
  bitMaskBytesAux imm8 8 0 0

theorem addBytes8_example : addBytes8 0x0102030405060708 0x0101010101010101 =
    0x0203040506070809 := by native_decide

theorem fcmp_equal_flags :
    fpCompareFlags (bitsFloat 1.0) (bitsFloat 1.0) =
      { n := false, z := true, c := true, v := false } := by decide

end Arm64
