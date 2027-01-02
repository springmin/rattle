-- SPDX-License-Identifier: Apache-2.0
import Arm64.Base.Bits
import Arm64.State.State
import Arm64.Decode.Decode
import Arm64.Crypto.Aes
import Arm64.Crypto.Sm4

namespace Arm64

inductive WaitKind where
  | wfi | wfe
  | wfit (rt : Reg) | wfet (rt : Reg)
deriving DecidableEq, Repr, Inhabited

def WaitKind.isWfe : WaitKind → Bool
  | .wfe | .wfet _ => true
  | _ => false

def WaitKind.rn? : WaitKind → Option Reg
  | .wfit rt | .wfet rt => some rt
  | _ => none

inductive Outcome where
  | running (s : State)
  | halted (code : Int)
  | fault (reason : String)
  | svc (s : State) (imm : UInt32)
  | hvc (s : State) (imm : UInt32)
  | smc (s : State) (imm : UInt32)
  | eret (s : State)
  | eretPac (s : State) (keyB : Bool)
  | pacFail (s : State) (syndrome : UInt32)
  | sysRead (s : State) (rd : Reg) (id : SysRegId)
  | sysWrite (s : State) (id : SysRegId) (rn : Reg)
  | sysRead128 (s : State) (rd : Reg) (id : SysRegId)
  | sysWrite128 (s : State) (id : SysRegId) (rn : Reg)
  | tlbi (s : State) (isVa isInner : Bool) (rt : Reg)
  | tlbiOp (s : State) (op2 : UInt32) (isInner : Bool) (rt : Reg)
  | tlbip (s : State) (isVa isInner : Bool) (rt rt2 : Reg)
  | tlbipOp (s : State) (op2 : UInt32) (isInner : Bool) (rt rt2 : Reg)
  | dcZva (s : State) (rt : Reg)
  | dcSetWay (s : State) (op : UInt32) (rt : Reg)
  | atOp (s : State) (op : AtOp) (rt : Reg)
  | wait (s : State) (kind : WaitKind) (timeout : UInt64)
  | gcs (s : State) (op : GcsOp)
  | rcw (s : State) (op : RcwOp) (is128 soft acquire release : Bool)
      (rs rt rt2 rn : Reg)

/-- Default DC ZVA block size (DCZID_EL0.BS = 4 gives 64 bytes). -/
def dcZvaBlockBytes : Nat := 64

/-- Translate DCZID_EL0.BS into the DC ZVA block size in bytes. -/
def dcZvaBlockBytesOf (dczid : UInt64) : Nat :=
  4 <<< ((dczid &&& 0xF).toNat)

/-- Translate GMID_EL1.BS into the LDGM/STGM block size in bytes. -/
def gmidBlockBytesOf (gmid : UInt64) : Nat :=
  4 <<< ((gmid &&& 0xF).toNat)

/-- Apply DC ZVA with an explicit block size to a CPU state. -/
def dcZvaStateWith (blockBytes : Nat) (s : State) (rt : Reg) : State :=
  let alignMask : UInt64 := ~~~(UInt64.ofNat (blockBytes - 1))
  let addr := s.getReg rt &&& alignMask
  { s with mem := Memory.zeroBytes s.mem addr blockBytes }

/-- Apply DC ZVA to a user CPU state using the default 64-byte block. -/
def dcZvaState (s : State) (rt : Reg) : State :=
  dcZvaStateWith dcZvaBlockBytes s rt

/-- Apply DC GVA with an explicit block size: set allocation tags for the block
    to the address tag of Xt, without modifying data. -/
def dcGvaStateWith (blockBytes : Nat) (s : State) (rt : Reg) : State :=
  let raw := s.getReg rt
  let clean := raw &&& 0x00FFFFFFFFFFFFFF
  let alignMask : UInt64 := ~~~(UInt64.ofNat (blockBytes - 1))
  let addr := clean &&& alignMask
  let tag := mteTagOfAddress raw
  s.setMteBlockTags addr tag (blockBytes / 16)

def dcGvaState (s : State) (rt : Reg) : State :=
  dcGvaStateWith dcZvaBlockBytes s rt

/-- Apply DC GZVA: zero the DC ZVA block and set its allocation tags to the
    address tag of Xt. -/
def dcGzvaStateWith (blockBytes : Nat) (s : State) (rt : Reg) : State :=
  let raw := s.getReg rt
  let clean := raw &&& 0x00FFFFFFFFFFFFFF
  let alignMask : UInt64 := ~~~(UInt64.ofNat (blockBytes - 1))
  let addr := clean &&& alignMask
  let zeroed := { s with mem := Memory.zeroBytes s.mem addr blockBytes }
  let tag := mteTagOfAddress raw
  zeroed.setMteBlockTags addr tag (blockBytes / 16)

def dcGzvaState (s : State) (rt : Reg) : State :=
  dcGzvaStateWith dcZvaBlockBytes s rt

def lsl64 (x : UInt64) (n : Nat) : UInt64 := x <<< UInt64.ofNat n

def lsr64 (x : UInt64) (n : Nat) : UInt64 := x >>> UInt64.ofNat n

def asr64 (x : UInt64) (n : Nat) : UInt64 :=
  if n == 0 then x
  else if (x >>> 63) != 0 then
    lsr64 x n ||| ~~~(((1 : UInt64) <<< UInt64.ofNat (64 - n)) - 1)
  else
    lsr64 x n

def ror64 (x : UInt64) (n : Nat) : UInt64 :=
  if n == 0 then x
  else lsr64 x n ||| lsl64 x (64 - n)

def ror32 (x : UInt32) (n : Nat) : UInt32 :=
  let k := n % 32
  if k == 0 then x
  else (x >>> UInt32.ofNat k) ||| (x <<< UInt32.ofNat (32 - k))

def crc32Step (poly : UInt32) (crc : UInt32) (data : UInt64) (bits : Nat) : UInt32 :=
  let rec go : Nat → UInt32 → UInt64 → UInt32
    | 0, c, _ => c
    | n + 1, c, d =>
        let mix := c ^^^ d.toUInt32
        let shifted := c >>> 1
        let c' := if (mix &&& 1) != 0 then shifted ^^^ poly else shifted
        go n c' (d >>> 1)
  go bits crc data

def asr32 (x : UInt32) (n : Nat) : UInt32 :=
  let k := n % 32
  if k == 0 then x
  else if (x >>> 31) != 0 then
    (x >>> UInt32.ofNat k) ||| ~~~(((1 : UInt32) <<< UInt32.ofNat (32 - k)) - 1)
  else x >>> UInt32.ofNat k

def shiftValue32 (kind : ShiftKind) (x : UInt64) (amount : Nat) : UInt32 :=
  let v := x.toUInt32
  let n := amount % 32
  match kind with
  | .lsl => v <<< UInt32.ofNat n
  | .lsr => v >>> UInt32.ofNat n
  | .asr => asr32 v n
  | .ror => ror32 v n

def packedShiftKind (shift : UInt32) : ShiftKind :=
  match ((shift >>> 8) &&& 3) with
  | 0 => .lsl | 1 => .lsr | 2 => .asr | _ => .ror

def packedShiftAmount (shift : UInt32) : Nat :=
  (shift &&& 0x3F).toNat

def shiftValue (kind : ShiftKind) (x : UInt64) (amount : Nat) : UInt64 :=
  let n := amount % 64
  match kind with
  | .lsl => lsl64 x n
  | .lsr => lsr64 x n
  | .asr => asr64 x n
  | .ror => ror64 x n

def branchTarget (pc : UInt64) (imm : UInt32) (bits : Nat) : UInt64 :=
  pc + UInt64.ofInt (sextBits imm bits * 4)

def loadLiteralTarget (pc : UInt64) (imm19 : UInt32) : UInt64 :=
  pc + UInt64.ofInt (sextBits imm19 19 * 4)

def pairAddress (base : UInt64) (imm7 : UInt32) : UInt64 :=
  base + UInt64.ofInt (sextBits imm7 7 * 8)

def pairAddressQ (base : UInt64) (imm7 : UInt32) : UInt64 :=
  base + UInt64.ofInt (sextBits imm7 7 * 16)

def pairAddressBits (base : UInt64) (bits : UInt32) (imm7 : UInt32) : UInt64 :=
  let scale : Int :=
    if bits == 32 then 4 else if bits == 64 then 8 else 16
  base + UInt64.ofInt (sextBits imm7 7 * scale)

def flagsOfNzcv (nzcv : UInt32) : Flags :=
  { n := ((nzcv >>> 3) &&& 1) != 0
    z := ((nzcv >>> 2) &&& 1) != 0
    c := ((nzcv >>> 1) &&& 1) != 0
    v := (nzcv &&& 1) != 0 }

def pairAddress32 (base : UInt64) (imm7 : UInt32) : UInt64 :=
  base + UInt64.ofInt (sextBits imm7 7 * 4)

def cmpBrInt (bits : Nat) (unsigned : Bool) (x : UInt64) : Int :=
  let mask : UInt64 :=
    if bits == 64 then 0xFFFFFFFFFFFFFFFF
    else ((1 : UInt64) <<< UInt64.ofNat bits) - 1
  let v := x &&& mask
  if unsigned then (v.toNat : Int)
  else
    let signBit : UInt64 := (1 : UInt64) <<< UInt64.ofNat (bits - 1)
    if (v &&& signBit) != 0 then
      (v.toNat : Int) - (2 ^ bits : Int)
    else (v.toNat : Int)

def cmpBrImmHolds (cc : UInt32) (is64 : Bool) (x : UInt64)
    (imm : UInt32) : Bool :=
  let a := cmpBrInt (if is64 then 64 else 32) (cc >= 2) x
  let b : Int := ((imm &&& 0x3F).toNat : Int)
  if cc == 0 then a > b
  else if cc == 1 then a < b
  else if cc == 2 then a > b
  else if cc == 3 then a < b
  else if cc == 6 then a == b
  else if cc == 7 then a != b
  else false

def cmpBrRegHolds (cc : UInt32) (bits : Nat) (x y : UInt64) : Bool :=
  let unsigned := cc >= 2
  let a := cmpBrInt bits unsigned x
  let b := cmpBrInt bits unsigned y
  if cc == 0 then a > b
  else if cc == 1 then a >= b
  else if cc == 2 then a > b
  else if cc == 3 then a >= b
  else if cc == 6 then a == b
  else if cc == 7 then a != b
  else false

def se9Address (base : UInt64) (imm9 : UInt32) : UInt64 :=
  base + UInt64.ofInt (sextBits imm9 9)

def writeBytes64 (m : Memory) (a v : UInt64) : Memory := m.write64 a v


def u64ToInt (x : UInt64) : Int :=
  if (x >>> 63) != 0 then (x.toNat : Int) - 2 ^ 64 else (x.toNat : Int)

def intToU64 (i : Int) : UInt64 := UInt64.ofInt i

def ubfmValue (src : UInt64) (immr imms : UInt32) : UInt64 :=
  let r := immr.toNat &&& 63
  let s := imms.toNat &&& 63
  if s >= r then
    let width := s - r + 1
    (src >>> UInt64.ofNat r) &&& maskBits width
  else
    let lsb := 64 - r
    let width := s + 1
    (src &&& maskBits width) <<< UInt64.ofNat lsb

def sbfmValue (src : UInt64) (immr imms : UInt32) : UInt64 :=
  let r := immr.toNat &&& 63
  let s := imms.toNat &&& 63
  if s >= r then
    let width := s - r + 1
    let val := (src >>> UInt64.ofNat r) &&& maskBits width
    if ((src >>> UInt64.ofNat s) &&& 1) != 0 then val ||| ~~~(maskBits width) else val
  else
    let lsb := 64 - r
    let width := s + 1
    let val := (src &&& maskBits width) <<< UInt64.ofNat lsb
    if ((src >>> UInt64.ofNat s) &&& 1) != 0 then val ||| ~~~(maskBits (lsb + width)) else val

/-- BFM bitfield move: insert a bitfield from src into dst while preserving
    destination bits outside the affected field. -/
def bfmValue (dst src : UInt64) (immr imms : UInt32) : UInt64 :=
  let r := immr.toNat &&& 63
  let s := imms.toNat &&& 63
  if s >= r then
    let m := maskBits (s - r + 1)
    (dst &&& ~~~m) ||| ((src >>> UInt64.ofNat r) &&& m)
  else
    let lsb := 64 - r
    let m := maskBits (s + 1) <<< UInt64.ofNat lsb
    (dst &&& ~~~m) ||| ((src <<< UInt64.ofNat lsb) &&& m)

def clzAux (x : UInt64) : Nat → Nat → UInt64
  | 0, i => UInt64.ofNat i
  | fuel + 1, i =>
      if ((x >>> UInt64.ofNat (63 - i)) &&& 1) != 0 then UInt64.ofNat i
      else clzAux x fuel (i + 1)

def clz64 (x : UInt64) : UInt64 := clzAux x 64 0

/-- Scalar floating-point compare flags for D or S operands. -/
def fpScalarCompareFlags (isDouble : Bool) (a b : UInt64) : Flags :=
  if isDouble then
    let f := fpCompareFlags a b
    { n := f.n, z := f.z, c := f.c, v := f.v }
  else
    let aBits := float32Bits a.toUInt32
    let bBits := float32Bits b.toUInt32
    let fa := Float32.toFloat aBits
    let fb := Float32.toFloat bBits
    if Float32.isNaN aBits || Float32.isNaN bBits then
      { n := false, z := false, c := true, v := true }
    else if fa == fb then { n := false, z := true, c := true, v := false }
    else if fa < fb then { n := true, z := false, c := false, v := false }
    else { n := false, z := false, c := true, v := false }

def fpScalarIsNaN (isDouble : Bool) (x : UInt64) : Bool :=
  if isDouble then Float.isNaN (floatBits x)
  else Float32.isNaN (float32Bits x.toUInt32)

def ctzAux (x : UInt64) (width : Nat) : Nat → Nat → UInt64
  | 0, i => UInt64.ofNat width
  | fuel + 1, i =>
      if ((x >>> UInt64.ofNat i) &&& 1) != 0 then UInt64.ofNat i
      else ctzAux x width fuel (i + 1)

def ctz64Val (x : UInt64) : UInt64 := ctzAux x 64 64 0

def ctz32Val (x : UInt32) : UInt64 :=
  if x == 0 then 32 else ctzAux x.toUInt64 32 32 0

def clz32Val (x : UInt32) : UInt64 :=
  if x == 0 then 32 else clz64 (x.toUInt64 <<< 32)

def clzLaneN (x : UInt64) (bits : Nat) : Nat :=
  let rec go (fuel i : Nat) : Nat :=
    match fuel with
    | 0 => bits
    | fuel + 1 =>
        if ((x >>> UInt64.ofNat (bits - 1 - i)) &&& 1) != 0 then i
        else go fuel (i + 1)
  go bits 0

def cls64Val (x : UInt64) : UInt64 :=
  let y := if (x >>> 63) != 0 then ~~~x else x
  if y == 0 then 63 else clz64 y - 1

def cls32Val (x : UInt32) : UInt64 :=
  let y := if (x >>> 31) != 0 then ~~~x else x
  if y == 0 then 31 else clz32Val y - 1

def rbitAux (x : UInt64) : Nat → Nat → UInt64 → UInt64
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
      let bit := (x >>> UInt64.ofNat i) &&& 1
      rbitAux x fuel (i + 1) ((acc <<< 1) ||| bit)

def rbit64 (x : UInt64) : UInt64 := rbitAux x 64 0 0

def revBytesAux (x : UInt64) : Nat → Nat → UInt64 → UInt64
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
      revBytesAux x fuel (i + 1)
        ((acc <<< 8) ||| ((x >>> UInt64.ofNat (i * 8)) &&& 0xFF))

def rev64 (x : UInt64) : UInt64 := revBytesAux x 8 0 0

def rev32_64 (x : UInt64) : UInt64 :=
  revBytesAux x 4 0 0 ||| (revBytesAux x 4 4 0 <<< 32)

def rev16_64 (x : UInt64) : UInt64 :=
  ((x &&& 0x00FF00FF00FF00FF) <<< 8) ||| ((x >>> 8) &&& 0x00FF00FF00FF00FF)


def signExtend8 (x : UInt64) : UInt64 := if (x &&& 0x80) != 0 then x ||| 0xFFFFFFFFFFFFFF00 else x &&& 0xFF
def signExtend16 (x : UInt64) : UInt64 := if (x &&& 0x8000) != 0 then x ||| 0xFFFFFFFFFFFF0000 else x &&& 0xFFFF
def signExtend32 (x : UInt64) : UInt64 := if (x &&& 0x80000000) != 0 then x ||| 0xFFFFFFFF00000000 else x &&& 0xFFFFFFFF

def extendRegValue (v : UInt64) (option : UInt32) : UInt64 :=
  match option &&& 7 with
  | 0 => v &&& 0xFF
  | 1 => v &&& 0xFFFF
  | 2 => v &&& 0xFFFFFFFF
  | 3 => v
  | 4 => signExtend8 (v &&& 0xFF)
  | 5 => signExtend16 (v &&& 0xFFFF)
  | 6 => signExtend32 (v &&& 0xFFFFFFFF)
  | _ => v

def umulh64 (a b : UInt64) : UInt64 :=
  let a0 := a &&& 0xFFFFFFFF
  let a1 := a >>> 32
  let b0 := b &&& 0xFFFFFFFF
  let b1 := b >>> 32
  let p0 := a0 * b0
  let p1 := a0 * b1
  let p2 := a1 * b0
  let p3 := a1 * b1
  let mid := (p0 >>> 32) + (p1 &&& 0xFFFFFFFF) + (p2 &&& 0xFFFFFFFF)
  p3 + (p1 >>> 32) + (p2 >>> 32) + (mid >>> 32)

def smulh64 (a b : UInt64) : UInt64 :=
  let hi := umulh64 a b
  let sa := a >>> 63 != 0
  let sb := b >>> 63 != 0
  let r := if sa then hi - b else hi
  let r := if sb then r - a else r
  r


def fpRoundEven (x : Float) : Float :=
  let neg := (bitsFloat x >>> 63) != 0
  let r := Float.round x
  let r :=
    if Float.abs (x - r) == 0.5 then
      let ri := (Float.toInt64 r).toInt
      if (ri % 2) == 0 then r
      else if x >= 0.0 then r - 1.0 else r + 1.0
    else r
  if neg && r == 0.0 then -0.0 else r

def fpTruncZero (x : Float) : Float :=
  if x >= 0.0 then Float.floor x else Float.ceil x

def fpToSignedBits (x : Float) : UInt64 :=
  UInt64.ofInt (Float.toInt64 x).toInt



def addLanes32 (a b : UInt64) : UInt64 :=
  let lo := (a &&& (0xFFFFFFFF : UInt64)) + (b &&& (0xFFFFFFFF : UInt64))
  let hi := ((a >>> 32) &&& (0xFFFFFFFF : UInt64)) + ((b >>> 32) &&& (0xFFFFFFFF : UInt64))
  (lo &&& (0xFFFFFFFF : UInt64)) ||| ((hi &&& (0xFFFFFFFF : UInt64)) <<< 32)

def subLanes32 (a b : UInt64) : UInt64 :=
  let lo := (a &&& (0xFFFFFFFF : UInt64)) - (b &&& (0xFFFFFFFF : UInt64))
  let hi := ((a >>> 32) &&& (0xFFFFFFFF : UInt64)) - ((b >>> 32) &&& (0xFFFFFFFF : UInt64))
  (lo &&& (0xFFFFFFFF : UInt64)) ||| ((hi &&& (0xFFFFFFFF : UInt64)) <<< 32)

def mulLanes32 (a b : UInt64) : UInt64 :=
  let lo := ((a &&& (0xFFFFFFFF : UInt64)) * (b &&& (0xFFFFFFFF : UInt64))) &&& (0xFFFFFFFF : UInt64)
  let hi := (((a >>> 32) &&& (0xFFFFFFFF : UInt64)) * ((b >>> 32) &&& (0xFFFFFFFF : UInt64))) &&& (0xFFFFFFFF : UInt64)
  lo ||| (hi <<< 32)

def repByte8 (b : UInt64) : UInt64 :=
  let x := b &&& (0xFF : UInt64)
  x ||| (x <<< 8) ||| (x <<< 16) ||| (x <<< 24) ||| (x <<< 32) ||| (x <<< 40) ||| (x <<< 48) ||| (x <<< 56)

def repWord2 (w : UInt64) : UInt64 :=
  let x := w &&& (0xFFFFFFFF : UInt64)
  x ||| (x <<< 32)



def flagsAdd32 (a b : UInt32) : Flags :=
  let r := a + b
  { n := (r >>> 31) != 0, z := r == 0, c := r < a,
    v := ((a ^^^ b) >>> 31) == 0 && ((a ^^^ r) >>> 31) != 0 }

def flagsSub32 (a b : UInt32) : Flags :=
  let r := a - b
  { n := (r >>> 31) != 0, z := r == 0, c := a >= b,
    v := ((a ^^^ b) >>> 31) != 0 && ((a ^^^ r) >>> 31) != 0 }



def maskBits32 (n : Nat) : UInt32 :=
  if n >= 32 then ~~~(0 : UInt32)
  else ((1 : UInt32) <<< UInt32.ofNat n) - 1

def ubfmValue32 (src : UInt32) (immr imms : UInt32) : UInt32 :=
  let r := immr.toNat &&& 31
  let s := imms.toNat &&& 31
  if s >= r then
    ((src >>> UInt32.ofNat r) &&& maskBits32 (s - r + 1))
  else
    let lsb := 32 - r
    let width := s + 1
    ((src &&& maskBits32 width) <<< UInt32.ofNat lsb)

def sbfmValue32 (src : UInt32) (immr imms : UInt32) : UInt32 :=
  let r := immr.toNat &&& 31
  let s := imms.toNat &&& 31
  if s >= r then
    let width := s - r + 1
    let val := (src >>> UInt32.ofNat r) &&& maskBits32 width
    if ((src >>> UInt32.ofNat s) &&& 1) != 0 then val ||| ~~~(maskBits32 width) else val
  else
    let lsb := 32 - r
    let width := s + 1
    let val := (src &&& maskBits32 width) <<< UInt32.ofNat lsb
    if ((src >>> UInt32.ofNat s) &&& 1) != 0 then val ||| ~~~(maskBits32 (lsb + width)) else val



/-- 32-bit BFM bitfield move. -/
def bfmValue32 (dst src : UInt32) (immr imms : UInt32) : UInt32 :=
  let r := immr.toNat &&& 31
  let s := imms.toNat &&& 31
  if s >= r then
    let m := maskBits32 (s - r + 1)
    (dst &&& ~~~m) ||| ((src >>> UInt32.ofNat r) &&& m)
  else
    let lsb := 32 - r
    let m := maskBits32 (s + 1) <<< UInt32.ofNat lsb
    (dst &&& ~~~m) ||| ((src <<< UInt32.ofNat lsb) &&& m)

def f32ToFp16Bits (x : UInt32) : UInt32 :=
  let sign := (x >>> 16) &&& 0x8000
  let exp32 := ((x >>> 23) &&& 0xFF).toNat
  let frac32 := (x &&& 0x7FFFFF).toNat
  if exp32 == 0xFF then
    if frac32 == 0 then sign ||| 0x7C00 else sign ||| 0x7E00
  else if exp32 == 0 then sign
  else
    let e : Int := (exp32 : Int) - 127
    let mant : Nat := ((1 : Nat) <<< 23) + frac32
    if e > 15 then sign ||| 0x7C00
    else if e >= -14 then
      let lsb := (mant >>> 13) &&& 1
      let rounded := (mant + 0xFFF + lsb) >>> 13
      if rounded == 0x800 then
        if e + 1 > 15 then sign ||| 0x7C00
        else
          let biased : UInt32 := UInt32.ofNat ((e + 1) + 15).toNat
          sign ||| (biased <<< 10)
      else
        let biased : UInt32 := UInt32.ofNat (e + 15).toNat
        sign ||| (biased <<< 10) ||| UInt32.ofNat (rounded - 0x400)
    else
      let shift := (-(e + 1)).toNat
      let q : Nat :=
        if shift >= 25 then 0
        else
          let denom := (1 : Nat) <<< shift
          let qv := mant / denom
          let rem := mant % denom
          let half := denom / 2
          if rem > half || (rem == half && qv % 2 == 1) then qv + 1 else qv
      if q >= 0x400 then sign ||| 0x0400
      else sign ||| UInt32.ofNat q

def f32ToFp16BitsNaN (x : UInt32) : UInt32 :=
  let sign : UInt32 := (x >>> 16) &&& (0x8000 : UInt32)
  let exp32 : UInt32 := (x >>> 23) &&& (0xFF : UInt32)
  let frac32 : UInt32 := x &&& (0x7FFFFF : UInt32)
  if exp32 == (0xFF : UInt32) && frac32 != (0 : UInt32) then
    let payload : UInt32 := (frac32 >>> 13) &&& (0x1FF : UInt32)
    sign ||| (0x7E00 : UInt32) ||| payload
  else f32ToFp16Bits x

def fp16ToFloat32Bits (x : UInt32) : UInt32 :=
  let sign := (x &&& 0x8000) <<< 16
  let exp := (x >>> 10) &&& 0x1F
  let frac := x &&& 0x3FF
  if exp == 0 then
    if frac == 0 then sign
    else
      let k : Nat :=
        if frac >= 0x200 then 9
        else if frac >= 0x100 then 8
        else if frac >= 0x80 then 7
        else if frac >= 0x40 then 6
        else if frac >= 0x20 then 5
        else if frac >= 0x10 then 4
        else if frac >= 0x8 then 3
        else if frac >= 0x4 then 2
        else if frac >= 0x2 then 1
        else 0
      let e32 := UInt32.ofNat (k + 103)
      let m32 := (frac <<< UInt32.ofNat (23 - k)) &&& 0x7FFFFF
      sign ||| (e32 <<< 23) ||| m32
  else if exp == 0x1F then
    if frac == 0 then sign ||| 0x7F800000
    else sign ||| 0x7FC00000
  else
    let e32 := (exp - 15 + 127) &&& 0xFF
    sign ||| (e32 <<< 23) ||| (frac <<< 13)


private def fpMaxMinNumeric (bits : Nat) (op : VecFpBinKind)
    (x y : UInt64) : UInt64 :=
  let fullMask :=
    if bits >= 64 then 0xFFFFFFFFFFFFFFFF
    else ((1 : UInt64) <<< UInt64.ofNat bits) - 1
  let x := x &&& fullMask
  let y := y &&& fullMask
  let signBit := (1 : UInt64) <<< UInt64.ofNat (bits - 1)
  let magMask := signBit - 1
  let xZero := (x &&& magMask) == 0
  let yZero := (y &&& magMask) == 0
  let isMax := op == .fmax || op == .fmaxnm
  if xZero && yZero then
    let xNeg := (x &&& signBit) != 0
    let yNeg := (y &&& signBit) != 0
    if isMax then
      if xNeg && yNeg then signBit else 0
    else
      if xNeg || yNeg then signBit else 0
  else if bits == 16 then
    let fx := float32Bits (fp16ToFloat32Bits x.toUInt32)
    let fy := float32Bits (fp16ToFloat32Bits y.toUInt32)
    let r : Float32 :=
      if isMax then
        Float.toFloat32 (max (Float32.toFloat fx) (Float32.toFloat fy))
      else
        Float.toFloat32 (min (Float32.toFloat fx) (Float32.toFloat fy))
    (f32ToFp16Bits (bitsFloat32 r)).toUInt64
  else if bits == 32 then
    let fx := float32Bits x.toUInt32
    let fy := float32Bits y.toUInt32
    let r : Float32 :=
      if isMax then
        Float.toFloat32 (max (Float32.toFloat fx) (Float32.toFloat fy))
      else
        Float.toFloat32 (min (Float32.toFloat fx) (Float32.toFloat fy))
    (bitsFloat32 r).toUInt64
  else
    let fx := floatBits x
    let fy := floatBits y
    let r : Float := if isMax then max fx fy else min fx fy
    bitsFloat r

private def fpArithNaN? (bits : Nat) (x y : UInt64) : Option UInt64 :=
  let fracBits := if bits == 16 then 10 else if bits == 32 then 23 else 52
  let expBits := if bits == 16 then 5 else if bits == 32 then 8 else 11
  let fullMask :=
    if bits >= 64 then 0xFFFFFFFFFFFFFFFF
    else ((1 : UInt64) <<< UInt64.ofNat bits) - 1
  let x := x &&& fullMask
  let y := y &&& fullMask
  let expMask := ((1 : UInt64) <<< UInt64.ofNat expBits) - 1
  let fracMask := ((1 : UInt64) <<< UInt64.ofNat fracBits) - 1
  let isNaN (v : UInt64) : Bool :=
    ((v >>> UInt64.ofNat fracBits) &&& expMask) == expMask &&
      (v &&& fracMask) != 0
  let isSNaN (v : UInt64) : Bool :=
    isNaN v && (((v >>> UInt64.ofNat (fracBits - 1)) &&& 1) == 0)
  let quietBit := (1 : UInt64) <<< UInt64.ofNat (fracBits - 1)
  if isSNaN x then some ((x ||| quietBit) &&& fullMask)
  else if isSNaN y then some ((y ||| quietBit) &&& fullMask)
  else if isNaN x then some x
  else if isNaN y then some y
  else none

private def fpMaxMinLane (bits : Nat) (op : VecFpBinKind)
    (x y : UInt64) : UInt64 :=
  let fracBits := if bits == 16 then 10 else if bits == 32 then 23 else 52
  let expBits := if bits == 16 then 5 else if bits == 32 then 8 else 11
  let fullMask :=
    if bits >= 64 then 0xFFFFFFFFFFFFFFFF
    else ((1 : UInt64) <<< UInt64.ofNat bits) - 1
  let x := x &&& fullMask
  let y := y &&& fullMask
  let expMask := ((1 : UInt64) <<< UInt64.ofNat expBits) - 1
  let fracMask := ((1 : UInt64) <<< UInt64.ofNat fracBits) - 1
  let expOf (v : UInt64) : UInt64 :=
    (v >>> UInt64.ofNat fracBits) &&& expMask
  let fracOf (v : UInt64) : UInt64 := v &&& fracMask
  let isNaN (v : UInt64) : Bool := expOf v == expMask && fracOf v != 0
  let isSNaN (v : UInt64) : Bool :=
    isNaN v && (((v >>> UInt64.ofNat (fracBits - 1)) &&& 1) == 0)
  let quietBit := (1 : UInt64) <<< UInt64.ofNat (fracBits - 1)
  let quiet (v : UInt64) : UInt64 := (v ||| quietBit) &&& fullMask
  if isSNaN x then quiet x
  else if isSNaN y then quiet y
  else if op == .fmax || op == .fmin then
    if isNaN x then quiet x
    else if isNaN y then quiet y
    else fpMaxMinNumeric bits op x y
  else
    if isNaN x then
      if isNaN y then quiet x else y
    else if isNaN y then x
    else fpMaxMinNumeric bits op x y

private def fpFamaxMinLane (bits : Nat) (isMax : Bool) (x y : UInt64) : UInt64 :=
  let fullMask :=
    if bits >= 64 then 0xFFFFFFFFFFFFFFFF
    else ((1 : UInt64) <<< UInt64.ofNat bits) - 1
  let x := x &&& fullMask
  let y := y &&& fullMask
  let expBits := if bits == 16 then 5 else if bits == 32 then 8 else 11
  let fracBits := if bits == 16 then 10 else if bits == 32 then 23 else 52
  let expMask := ((1 : UInt64) <<< UInt64.ofNat expBits) - 1
  let fracMask := ((1 : UInt64) <<< UInt64.ofNat fracBits) - 1
  let isNaN (v : UInt64) : Bool :=
    ((v >>> UInt64.ofNat fracBits) &&& expMask) == expMask &&
      (v &&& fracMask) != 0
  if isNaN x || isNaN y then
    (if bits == 16 then 0x7E00
     else if bits == 32 then 0x7FC00000
     else 0x7FF8000000000000) &&& fullMask
  else
    let signMask := (1 : UInt64) <<< UInt64.ofNat (bits - 1)
    let ax := x &&& ~~~signMask
    let ay := y &&& ~~~signMask
    (if isMax then (if ax > ay then ax else ay)
     else (if ax < ay then ax else ay)) &&& fullMask

def vecFamaxMinLane (size : VecSize) (isMax : Bool)
    (x y : UInt64) : UInt64 :=
  match size with
  | .h4 | .h8 => fpFamaxMinLane 16 isMax x y
  | .d2 => fpFamaxMinLane 64 isMax x y
  | _ => fpFamaxMinLane 32 isMax x y

def vecFpBinLane (size : VecSize) (op : VecFpBinKind) (x y : UInt64) : UInt64 :=
  match size with
  | .s4 | .s2 =>
      match op with
      | .fadd =>
          let fx := float32Bits x.toUInt32
          let fy := float32Bits y.toUInt32
          (bitsFloat32 (fx + fy)).toUInt64
      | .fsub =>
          let fx := float32Bits x.toUInt32
          let fy := float32Bits y.toUInt32
          (bitsFloat32 (fx - fy)).toUInt64
      | .fmul =>
          let fx := float32Bits x.toUInt32
          let fy := float32Bits y.toUInt32
          (bitsFloat32 (fx * fy)).toUInt64
      | .fdiv =>
          let fx := float32Bits x.toUInt32
          let fy := float32Bits y.toUInt32
          (bitsFloat32 (fx / fy)).toUInt64
      | .fmax | .fmin | .fmaxnm | .fminnm =>
          fpMaxMinLane 32 op x y
  | .d2 =>
      match op with
      | .fadd =>
          let fx := floatBits x
          let fy := floatBits y
          bitsFloat (fx + fy)
      | .fsub =>
          let fx := floatBits x
          let fy := floatBits y
          bitsFloat (fx - fy)
      | .fmul =>
          let fx := floatBits x
          let fy := floatBits y
          bitsFloat (fx * fy)
      | .fdiv =>
          let fx := floatBits x
          let fy := floatBits y
          bitsFloat (fx / fy)
      | .fmax | .fmin | .fmaxnm | .fminnm =>
          fpMaxMinLane 64 op x y
  | .h8 | .h4 =>
      match op with
      | .fadd =>
          match fpArithNaN? 16 x y with
          | some n => n
          | none =>
              let fx := float32Bits (fp16ToFloat32Bits x.toUInt32)
              let fy := float32Bits (fp16ToFloat32Bits y.toUInt32)
              (f32ToFp16Bits (bitsFloat32 (fx + fy))).toUInt64
      | .fsub =>
          match fpArithNaN? 16 x y with
          | some n => n
          | none =>
              let fx := float32Bits (fp16ToFloat32Bits x.toUInt32)
              let fy := float32Bits (fp16ToFloat32Bits y.toUInt32)
              (f32ToFp16Bits (bitsFloat32 (fx - fy))).toUInt64
      | .fmul =>
          match fpArithNaN? 16 x y with
          | some n => n
          | none =>
              let fx := float32Bits (fp16ToFloat32Bits x.toUInt32)
              let fy := float32Bits (fp16ToFloat32Bits y.toUInt32)
              (f32ToFp16Bits (bitsFloat32 (fx * fy))).toUInt64
      | .fdiv =>
          match fpArithNaN? 16 x y with
          | some n => n
          | none =>
              let fx := float32Bits (fp16ToFloat32Bits x.toUInt32)
              let fy := float32Bits (fp16ToFloat32Bits y.toUInt32)
              (f32ToFp16Bits (bitsFloat32 (fx / fy))).toUInt64
      | .fmax | .fmin | .fmaxnm | .fminnm =>
          fpMaxMinLane 16 op x y
  | _ => 0

private def fpTreePair (xs : List UInt64) (f : UInt64 → UInt64 → UInt64) : List UInt64 :=
  match xs with
  | [] => []
  | [x] => [x]
  | x :: y :: rest => f x y :: fpTreePair rest f

private def fpTreeReduceAux (xs : List UInt64) (f : UInt64 → UInt64 → UInt64)
    (fuel : Nat) : UInt64 :=
  match fuel with
  | 0 => xs.headD 0
  | fuel + 1 =>
      match xs with
      | [] => 0
      | [x] => x
      | _ => fpTreeReduceAux (fpTreePair xs f) f fuel

structure FmaParts where
  cls : Nat
  sign : Bool
  mant : Nat
  exp : Int

def fpFmaExpBits (bits : Nat) : Nat :=
  if bits == 16 then 5 else if bits == 32 then 8 else 11

def fpFmaFracBits (bits : Nat) : Nat :=
  bits - 1 - fpFmaExpBits bits

def fpFmaBias (bits : Nat) : Nat :=
  ((1 : Nat) <<< (fpFmaExpBits bits - 1)) - 1

def fpFmaInfBits (bits : Nat) : UInt64 :=
  if bits == 16 then 0x7C00 else if bits == 32 then 0x7F800000
  else 0x7FF0000000000000

def fpFmaQnanBits (bits : Nat) : UInt64 :=
  if bits == 16 then 0x7E00 else if bits == 32 then 0x7FC00000
  else 0x7FF8000000000000

def unpackFmaPart (bits : Nat) (x : UInt64) : FmaParts :=
  let mask := laneMaskN bits
  let x := x &&& mask
  let ebits := fpFmaExpBits bits
  let fbits := fpFmaFracBits bits
  let bias := fpFmaBias bits
  let signBit : UInt64 := (1 : UInt64) <<< UInt64.ofNat (bits - 1)
  let sign := (x &&& signBit) != 0
  let expMask : UInt64 := ((1 : UInt64) <<< UInt64.ofNat ebits) - 1
  let fracMask : UInt64 := ((1 : UInt64) <<< UInt64.ofNat fbits) - 1
  let ef := ((x >>> UInt64.ofNat fbits) &&& expMask).toNat
  let frac := (x &&& fracMask).toNat
  if ef == expMask.toNat then
    if frac == 0 then { cls := 2, sign := sign, mant := 0, exp := 0 }
    else { cls := 3, sign := sign, mant := 0, exp := 0 }
  else if ef == 0 && frac == 0 then
    { cls := 1, sign := sign, mant := 0, exp := 0 }
  else if ef == 0 then
    { cls := 0, sign := sign, mant := frac,
      exp := (1 : Int) - (bias : Int) - (fbits : Int) }
  else
    { cls := 0, sign := sign, mant := ((1 : Nat) <<< fbits) + frac,
      exp := (ef : Int) - (bias : Int) - (fbits : Int) }

def fmaRoundShift (m s : Nat) : Nat :=
  if s == 0 then m
  else
    let div := (1 : Nat) <<< s
    let q := m / div
    let rem := m % div
    let half := (1 : Nat) <<< (s - 1)
    if rem > half || (rem == half && q % 2 == 1) then q + 1 else q

def roundFmaMag (bits : Nat) (sign : Bool) (mag : Nat) (exp : Int) : UInt64 :=
  let signBit : UInt64 := (1 : UInt64) <<< UInt64.ofNat (bits - 1)
  let sbit := if sign then signBit else 0
  if mag == 0 then sbit
  else
    let ebits := fpFmaExpBits bits
    let fbits := fpFmaFracBits bits
    let bias := fpFmaBias bits
    let minExp : Int := (1 : Int) - (bias : Int)
    let maxExp : Int := (bias : Int)
    let k := Nat.log2 mag
    let eLead : Int := (k : Int) + exp
    if eLead > maxExp then
      sbit ||| fpFmaInfBits bits
    else if eLead >= minExp then
      let q0 : Nat :=
        if k >= fbits then fmaRoundShift mag (k - fbits)
        else mag <<< (fbits - k)
      let lim := (1 : Nat) <<< (fbits + 1)
      let q1 : Nat := if q0 == lim then ((1 : Nat) <<< fbits) else q0
      let e1 : Int := if q0 == lim then eLead + 1 else eLead
      if e1 > maxExp then sbit ||| fpFmaInfBits bits
      else
        let expField : UInt64 := UInt64.ofNat ((e1 + (bias : Int)).toNat)
        let frac : UInt64 := UInt64.ofNat (q1 - ((1 : Nat) <<< fbits))
        sbit ||| (expField <<< UInt64.ofNat fbits) ||| frac
    else
      let shiftSub : Int := exp - minExp + (fbits : Int)
      let q : Nat :=
        if shiftSub >= 0 then mag <<< shiftSub.toNat
        else fmaRoundShift mag (-shiftSub).toNat
      if q >= ((1 : Nat) <<< fbits) then
        sbit ||| ((1 : UInt64) <<< UInt64.ofNat fbits)
      else
        sbit ||| UInt64.ofNat q

def fmaBits (bits : Nat) (addend x y : UInt64) : UInt64 :=
  let mask := laneMaskN bits
  let signBit : UInt64 := (1 : UInt64) <<< UInt64.ofNat (bits - 1)
  let a := unpackFmaPart bits x
  let b := unpackFmaPart bits y
  let c := unpackFmaPart bits addend
  let qnan := fpFmaQnanBits bits
  if a.cls == 3 || b.cls == 3 || c.cls == 3 then qnan
  else
    let prodSign := a.sign != b.sign
    let prodZero := a.cls == 1 || b.cls == 1
    let prodInf := a.cls == 2 || b.cls == 2
    if prodInf && prodZero then qnan
    else if prodInf && c.cls == 2 then
      if prodSign != c.sign then qnan
      else (if prodSign then signBit else 0) ||| fpFmaInfBits bits
    else if prodInf then
      (if prodSign then signBit else 0) ||| fpFmaInfBits bits
    else if c.cls == 2 then
      (if c.sign then signBit else 0) ||| fpFmaInfBits bits
    else if prodZero && c.cls == 1 then
      if prodSign && c.sign then signBit else 0
    else if prodZero then addend &&& mask
    else
      let pMant := a.mant * b.mant
      let pExp := a.exp + b.exp
      if c.cls == 1 then
        roundFmaMag bits prodSign pMant pExp
      else
        let eMin := min pExp c.exp
        let pMag := pMant <<< (pExp - eMin).toNat
        let cMag := c.mant <<< (c.exp - eMin).toNat
        if prodSign == c.sign then
          roundFmaMag bits prodSign (pMag + cMag) eMin
        else if pMag > cMag then
          roundFmaMag bits prodSign (pMag - cMag) eMin
        else if cMag > pMag then
          roundFmaMag bits c.sign (cMag - pMag) eMin
        else 0

def fpQuietBitOf (bits : Nat) : UInt64 :=
  (1 : UInt64) <<< UInt64.ofNat (fpFmaFracBits bits - 1)

def fpIsSNaNBits (bits : Nat) (x : UInt64) : Bool :=
  let u := unpackFmaPart bits x
  if u.cls != 3 then false
  else
    let fracMask : UInt64 :=
      ((1 : UInt64) <<< UInt64.ofNat (fpFmaFracBits bits)) - 1
    ((x &&& fracMask) &&& fpQuietBitOf bits) == 0

def fpProcessNaNs? (bits : Nat) (x y : UInt64) : Option UInt64 :=
  let mask := laneMaskN bits
  let quiet := fpQuietBitOf bits
  if fpIsSNaNBits bits x then some (((x &&& mask) ||| quiet))
  else if fpIsSNaNBits bits y then some (((y &&& mask) ||| quiet))
  else if (unpackFmaPart bits x).cls == 3 then some (x &&& mask)
  else if (unpackFmaPart bits y).cls == 3 then some (y &&& mask)
  else none

def fpFabdLane (bits : Nat) (x y : UInt64) : UInt64 :=
  let mask := laneMaskN bits
  let x := x &&& mask
  let y := y &&& mask
  let signBit : UInt64 := (1 : UInt64) <<< UInt64.ofNat (bits - 1)
  match fpProcessNaNs? bits x y with
  | some n => n &&& ~~~signBit
  | none =>
      let oneBits : UInt64 :=
        if bits == 16 then 0x3C00
        else if bits == 32 then 0x3F800000
        else 0x3FF0000000000000
      let negY := (y ^^^ signBit) &&& mask
      let r := fmaBits bits x oneBits negY
      r &&& ~~~signBit

def fpHalfBits (bits : Nat) (x : UInt64) : UInt64 :=
  let mask := laneMaskN bits
  let x := x &&& mask
  let a := unpackFmaPart bits x
  if a.cls == 1 || a.cls == 2 || a.cls == 3 then x
  else
    let signBit : UInt64 := (1 : UInt64) <<< UInt64.ofNat (bits - 1)
    let sbit := if a.sign then signBit else 0
    let ebits := fpFmaExpBits bits
    let fbits := fpFmaFracBits bits
    let expMask : UInt64 := ((1 : UInt64) <<< UInt64.ofNat ebits) - 1
    let fracMask : UInt64 := ((1 : UInt64) <<< UInt64.ofNat fbits) - 1
    let ef := ((x >>> UInt64.ofNat fbits) &&& expMask).toNat
    let frac := x &&& fracMask
    if ef == 0 then
      let f := frac.toNat
      let q := f / 2
      let rem := f % 2
      let r := if rem == 1 && (q % 2 == 1) then q + 1 else q
      sbit ||| UInt64.ofNat r
    else if ef == 1 then
      let m := ((1 : Nat) <<< fbits) + frac.toNat
      let q := m / 2
      let rem := m % 2
      let r := if rem == 1 && (q % 2 == 1) then q + 1 else q
      if r >= ((1 : Nat) <<< fbits) then
        sbit ||| ((1 : UInt64) <<< UInt64.ofNat fbits)
      else sbit ||| UInt64.ofNat r
    else
      let ef2 := ef - 1
      sbit ||| (UInt64.ofNat ef2 <<< UInt64.ofNat fbits) ||| frac

def vecFpMulxLane (bits : Nat) (x y : UInt64) : UInt64 :=
  let mask := laneMaskN bits
  let x := x &&& mask
  let y := y &&& mask
  match fpProcessNaNs? bits x y with
  | some n => n
  | none =>
      let a := unpackFmaPart bits x
      let b := unpackFmaPart bits y
      let signBit : UInt64 := (1 : UInt64) <<< UInt64.ofNat (bits - 1)
      let sbit := if a.sign != b.sign then signBit else 0
      let twoBits : UInt64 :=
        if bits == 16 then 0x4000
        else if bits == 32 then 0x40000000
        else 0x4000000000000000
      if (a.cls == 1 && b.cls == 2) || (a.cls == 2 && b.cls == 1) then
        sbit ||| twoBits
      else if a.cls == 1 || b.cls == 1 then sbit
      else if a.cls == 2 || b.cls == 2 then sbit ||| fpFmaInfBits bits
      else fmaBits bits 0 x y

def vecFpRecpStepLane (bits : Nat) (isSqrt : Bool)
    (x y : UInt64) : UInt64 :=
  let mask := laneMaskN bits
  let x := x &&& mask
  let y := y &&& mask
  let signBit : UInt64 := (1 : UInt64) <<< UInt64.ofNat (bits - 1)
  let xr := x ^^^ signBit
  match fpProcessNaNs? bits xr y with
  | some n => n
  | none =>
      let a := unpackFmaPart bits x
      let b := unpackFmaPart bits y
      let twoBits : UInt64 :=
        if bits == 16 then 0x4000
        else if bits == 32 then 0x40000000
        else 0x4000000000000000
      let halfBits : UInt64 :=
        if bits == 16 then 0x3E00
        else if bits == 32 then 0x3FC00000
        else 0x3FF8000000000000
      let threeBits : UInt64 :=
        if bits == 16 then 0x4200
        else if bits == 32 then 0x40400000
        else 0x4008000000000000
      if (a.cls == 1 && b.cls == 2) || (a.cls == 2 && b.cls == 1) then
        if isSqrt then halfBits else twoBits
      else
        let addend := if isSqrt then threeBits else twoBits
        let r := fmaBits bits addend xr y
        if isSqrt then fpHalfBits bits r else r

def fpProcessNaNs3? (bits : Nat) (x y z : UInt64) : Option UInt64 :=
  let mask := laneMaskN bits
  let quiet := fpQuietBitOf bits
  if fpIsSNaNBits bits x then some (((x &&& mask) ||| quiet))
  else if fpIsSNaNBits bits y then some (((y &&& mask) ||| quiet))
  else if fpIsSNaNBits bits z then some (((z &&& mask) ||| quiet))
  else if (unpackFmaPart bits x).cls == 3 then some (x &&& mask)
  else if (unpackFmaPart bits y).cls == 3 then some (y &&& mask)
  else if (unpackFmaPart bits z).cls == 3 then some (z &&& mask)
  else none

def fp16AddSubLane (isSub : Bool) (x y : UInt64) : UInt64 :=
  let x := x &&& 0xFFFF
  let y0 := y &&& 0xFFFF
  let y := if isSub then ((y0 ^^^ (0x8000 : UInt64)) &&& 0xFFFF) else y0
  match fpProcessNaNs? 16 x y with
  | some n => n
  | none => fmaBits 16 x 0x3C00 y &&& 0xFFFF

def fp16MulLane (x y : UInt64) : UInt64 :=
  let x := x &&& 0xFFFF
  let y := y &&& 0xFFFF
  match fpProcessNaNs? 16 x y with
  | some n => n
  | none =>
      let a := unpackFmaPart 16 x
      let b := unpackFmaPart 16 y
      let sbit : UInt64 := if a.sign != b.sign then 0x8000 else 0
      if (a.cls == 1 && b.cls == 2) || (a.cls == 2 && b.cls == 1) then
        0x7E00
      else if a.cls == 1 || b.cls == 1 then sbit
      else if a.cls == 2 || b.cls == 2 then sbit ||| 0x7C00
      else fmaBits 16 0 x y &&& 0xFFFF

def fp16DivLane (x y : UInt64) : UInt64 :=
  let x := x &&& 0xFFFF
  let y := y &&& 0xFFFF
  match fpProcessNaNs? 16 x y with
  | some n => n
  | none =>
      let fx := float32Bits (fp16ToFloat32Bits x.toUInt32)
      let fy := float32Bits (fp16ToFloat32Bits y.toUInt32)
      let r32 := bitsFloat32 (fx / fy)
      if (unpackFmaPart 32 r32.toUInt64).cls == 3 then 0x7E00
      else (f32ToFp16Bits r32).toUInt64 &&& 0xFFFF

def fp16MaxMinLane (isMax isNum : Bool) (x y : UInt64) : UInt64 :=
  let x := x &&& 0xFFFF
  let y := y &&& 0xFFFF
  let xNaN := (unpackFmaPart 16 x).cls == 3
  let yNaN := (unpackFmaPart 16 y).cls == 3
  let chooseNaN : UInt64 :=
    match fpProcessNaNs? 16 x y with
    | some n => n
    | none => 0x7E00
  let numeric : UInt64 :=
    let a := unpackFmaPart 16 x
    let b := unpackFmaPart 16 y
    if a.cls == 1 && b.cls == 1 then
      if isMax then (if a.sign && b.sign then 0x8000 else 0)
      else (if a.sign || b.sign then 0x8000 else 0)
    else
      let fx := Float32.toFloat (float32Bits (fp16ToFloat32Bits x.toUInt32))
      let fy := Float32.toFloat (float32Bits (fp16ToFloat32Bits y.toUInt32))
      if isMax then (if fx >= fy then x else y)
      else (if fx <= fy then x else y)
  if isNum then
    if fpIsSNaNBits 16 x || fpIsSNaNBits 16 y then chooseNaN
    else if xNaN && yNaN then chooseNaN
    else if xNaN then y
    else if yNaN then x
    else numeric
  else
    if xNaN || yNaN then chooseNaN else numeric

def fp16SqrtLane (x : UInt64) : UInt64 :=
  let x := x &&& 0xFFFF
  if (unpackFmaPart 16 x).cls == 3 then
    if fpIsSNaNBits 16 x then (x ||| fpQuietBitOf 16) &&& 0xFFFF else x
  else
    let r32 := bitsFloat32 (Float32.sqrt
      (float32Bits (fp16ToFloat32Bits x.toUInt32)))
    if (unpackFmaPart 32 r32.toUInt64).cls == 3 then 0x7E00
    else (f32ToFp16Bits r32).toUInt64 &&& 0xFFFF

def fp16FmaLane (negA negN : Bool) (ra rn rm : UInt64) : UInt64 :=
  let ra0 := ra &&& 0xFFFF
  let rn0 := rn &&& 0xFFFF
  let rm0 := rm &&& 0xFFFF
  let ra' := if negA then ((ra0 ^^^ (0x8000 : UInt64)) &&& 0xFFFF) else ra0
  let rn' := if negN then ((rn0 ^^^ (0x8000 : UInt64)) &&& 0xFFFF) else rn0
  match fpProcessNaNs3? 16 ra' rn' rm0 with
  | some n => n
  | none => fmaBits 16 ra' rn' rm0 &&& 0xFFFF

def fp16ToF32BitsNaN (x : UInt32) : UInt32 :=
  let x := x &&& (0xFFFF : UInt32)
  let sign : UInt32 := (x &&& (0x8000 : UInt32)) <<< 16
  let exp : UInt32 := (x >>> 10) &&& (0x1F : UInt32)
  let frac : UInt32 := x &&& (0x3FF : UInt32)
  if exp == (0x1F : UInt32) && frac != 0 then
    sign ||| (0x7FC00000 : UInt32) ||| (frac <<< 13)
  else fp16ToFloat32Bits x

def fp16ToF64BitsNaN (x : UInt32) : UInt64 :=
  let x16 := x &&& (0xFFFF : UInt32)
  let sign : UInt64 := (x16 &&& (0x8000 : UInt32)).toUInt64 <<< 48
  let exp : UInt32 := (x16 >>> 10) &&& (0x1F : UInt32)
  let frac : UInt32 := x16 &&& (0x3FF : UInt32)
  if exp == (0x1F : UInt32) && frac != 0 then
    sign ||| (0x7FF8000000000000 : UInt64) |||
      (frac.toUInt64 <<< 42)
  else
    bitsFloat (Float32.toFloat (float32Bits (fp16ToFloat32Bits x16)))

def fpIntToHBits (kind : FpHIntCvtKind) (raw : UInt64) : UInt64 :=
  let (isSigned, is64) : Bool × Bool :=
    match kind with
    | .scvtfW => (true, false)
    | .scvtfX => (true, true)
    | .ucvtfW => (false, false)
    | .ucvtfX => (false, true)
    | _ => (false, false)
  let v : Int :=
    if is64 then
      if isSigned then u64ToInt raw else Int.ofNat raw.toNat
    else
      let w := raw &&& (0xFFFFFFFF : UInt64)
      if isSigned then laneSignedN w 32 else Int.ofNat w.toNat
  let f := Float.toFloat32 (Float.ofInt v)
  (f32ToFp16Bits (bitsFloat32 f)).toUInt64 &&& 0xFFFF

def fp16ToIntResult (isSigned is64 : Bool) (x : UInt64) : UInt64 :=
  let x := x &&& (0xFFFF : UInt64)
  let u := unpackFmaPart 16 x
  if u.cls == 3 then 0
  else if u.cls == 2 then
    if isSigned then
      if is64 then
        if u.sign then (0x8000000000000000 : UInt64)
        else 0x7FFFFFFFFFFFFFFF
      else
        if u.sign then (0x80000000 : UInt64) else 0x7FFFFFFF
    else
      if u.sign then 0
      else if is64 then 0xFFFFFFFFFFFFFFFF else 0xFFFFFFFF
  else
    let f := Float32.toFloat
      (float32Bits (fp16ToF32BitsNaN x.toUInt32))
    if isSigned then
      let v := Float.toInt64 f
      let res := UInt64.ofInt v.toInt
      if is64 then res else res &&& 0xFFFFFFFF
    else if f <= 0.0 then 0
    else
      let res := Float.toUInt64 f
      if is64 then res else res &&& 0xFFFFFFFF

def fp64Fjcvtzs (x : UInt64) : UInt32 × Bool :=
  let sign := ((x >>> 63) &&& 1) != 0
  let exp := ((x >>> 52) &&& 0x7FF).toNat
  let frac := x &&& 0xFFFFFFFFFFFFF
  if exp == 0x7FF then (0, false)
  else if exp == 0 && frac == 0 then (0, !sign)
  else if exp == 0 then (0, false)
  else if exp < 1023 then (0, false)
  else
    let e := exp - 1023
    let mant : UInt64 := ((1 : UInt64) <<< 52) ||| frac
    if e >= 52 then
      let shift := e - 52
      let low : UInt32 :=
        if shift >= 32 then 0
        else (((mant &&& 0xFFFFFFFF) <<< UInt64.ofNat shift) &&&
          0xFFFFFFFF).toUInt32
      let inRange : Bool :=
        if !sign then e <= 30
        else (e < 31) || (e == 31 && frac == 0)
      let res : UInt32 := if sign then (0 : UInt32) - low else low
      (res, inRange)
    else
      let fshift := 52 - e
      let intpart : UInt64 := mant >>> UInt64.ofNat fshift
      let remMask : UInt64 :=
        ((1 : UInt64) <<< UInt64.ofNat fshift) - 1
      let exact := (mant &&& remMask) == 0
      let low := (intpart &&& 0xFFFFFFFF).toUInt32
      let inRange : Bool :=
        if !sign then intpart <= 0x7FFFFFFF
        else intpart <= 0x80000000
      let res : UInt32 := if sign then (0 : UInt32) - low else low
      (res, exact && inRange)

def fp16ToIntRounded (mode : FCvtIntSKind) (is64 : Bool)
    (x : UInt64) : UInt64 :=
  let x := x &&& (0xFFFF : UInt64)
  let isUnsigned :=
    mode == .nu || mode == .pu || mode == .mu || mode == .au
  let u := unpackFmaPart 16 x
  if u.cls == 3 then 0
  else if u.cls == 2 then
    if isUnsigned then
      if u.sign then 0 else if is64 then 0xFFFFFFFFFFFFFFFF else 0xFFFFFFFF
    else
      if is64 then
        if u.sign then (0x8000000000000000 : UInt64)
        else 0x7FFFFFFFFFFFFFFF
      else
        if u.sign then (0x80000000 : UInt64) else 0x7FFFFFFF
  else
    let f := Float32.toFloat
      (float32Bits (fp16ToF32BitsNaN x.toUInt32))
    let r : Float :=
      match mode with
      | .ns | .nu => fpRoundEven f
      | .ps | .pu => Float.ceil f
      | .ms | .mu => Float.floor f
      | .as | .au => Float.round f
    if isUnsigned then
      if r <= 0.0 then 0
      else
        let res := Float.toUInt64 r
        if is64 then res else res &&& 0xFFFFFFFF
    else
      let v := Float.toInt64 r
      let res := UInt64.ofInt v.toInt
      if is64 then res else res &&& 0xFFFFFFFF

private def fp16RecipTableWords : List UInt64 :=
[
    0xF1F3F5F7F9FBFDFF, 0xE3E5E6E8EAECEEF0, 0xD5D7D8DADCDDDFE1, 0xC8C9CBCDCED0D2D3,
    0xBCBDBFC0C2C3C5C6, 0xB0B1B3B4B6B7B9BA, 0xA5A6A7A9AAACADAE, 0x9A9C9D9E9FA1A2A3,
    0x9091939495969899, 0x8788898A8B8D8E8F, 0x7E7F808182838486, 0x75767778797A7B7C,
    0x6D6E6F7071727374, 0x65666768696A6B6C, 0x5D5E5F6061626364, 0x56575858595A5B5C,
    0x4F50515152535455, 0x48494A4B4B4C4D4E, 0x4242434445464647, 0x3B3C3D3E3F3F4041,
    0x3536373838393A3B, 0x3030313233333435, 0x2A2B2C2C2D2E2E2F, 0x252626272828292A,
    0x2020212222232424, 0x1B1B1C1D1D1E1E1F, 0x1617171818191A1A, 0x1112121314141515,
    0x0D0D0E0F0F101011, 0x09090A0A0B0B0C0C, 0x0405050606070708, 0x0001010202030304,
  ]

private def fp16RsqrtOddTableWords : List UInt64 :=
[
    0xF2F3F5F7F9FBFDFF, 0xE4E5E7E9EAECEEF0, 0xD7D8DADBDDDFE0E2, 0xCBCCCECFD1D2D4D5,
    0xC0C1C2C4C5C6C8C9, 0xB5B7B8B9BABCBDBE, 0xACADAEAFB0B2B3B4, 0xA3A4A5A6A7A8A9AA,
    0x9A9B9C9D9E9FA0A2, 0x9293949596979899, 0x8B8C8C8D8E8F9091, 0x838485868788898A,
    0x7D7E7E7F80818283, 0x76777879797A7B7C, 0x7071727273747576, 0x6A6B6C6D6D6E6F6F,
  ]

private def fp16RsqrtEvenTableWords : List UInt64 :=
[
    0x6061636465676869, 0x5657585A5B5C5D5F, 0x4D4E4F5051525455, 0x44454647484A4B4C,
    0x3C3D3E3F40414243, 0x35363738393A3B3C, 0x2E2F303132333334, 0x28292A2A2B2C2D2E,
    0x2223232425262627, 0x1C1D1E1E1F202121, 0x171818191A1A1B1C, 0x1213131414151616,
    0x0D0E0E0F10101111, 0x09090A0A0B0B0C0D, 0x0405050606070808, 0x0001010202030304,
  ]

private def fp16TableByte (words : List UInt64) (idx : Nat) : UInt64 :=
  let w := words.getD (idx / 8) 0
  (w >>> UInt64.ofNat ((idx % 8) * 8)) &&& 0xFF

private def fp16HighBit (frac : UInt64) : Nat :=
  if frac >= 512 then 9
  else if frac >= 256 then 8
  else if frac >= 128 then 7
  else if frac >= 64 then 6
  else if frac >= 32 then 5
  else if frac >= 16 then 4
  else if frac >= 8 then 3
  else if frac >= 4 then 2
  else if frac >= 2 then 1
  else 0

private def fp16NormalizeEstimate (exp frac : UInt64) : Int × UInt64 :=
  if exp == 0 then
    let k := fp16HighBit frac
    (((k : Int) - 9), (frac <<< UInt64.ofNat (10 - k)) &&& 0x3FF)
  else
    ((exp.toNat : Int), frac)

/-- FP16 FRECPE: exact ARM reciprocal estimate matching FRECPE Hd, Hn. -/
def fp16RecipEstimate (x : UInt64) : UInt64 :=
  let x := x &&& 0xFFFF
  let sign := x &&& 0x8000
  let exp := (x >>> 10) &&& 0x1F
  let frac := x &&& 0x3FF
  if exp == 31 then
    if frac == 0 then sign
    else (x ||| 0x0200) &&& 0xFFFF
  else if exp == 0 && frac == 0 then
    sign ||| 0x7C00
  else
    let (ne, f) := fp16NormalizeEstimate exp frac
    let fout := fp16TableByte fp16RecipTableWords ((f >>> 2).toNat) * 4
    let oe := 29 - ne
    if oe >= 31 then sign ||| 0x7C00
    else if oe >= 1 then
      sign ||| (oe.toNat.toUInt64 <<< 10) ||| fout
    else if oe == 0 then sign ||| (512 + fout / 2)
    else if oe == -1 then sign ||| (256 + fout / 4)
    else sign

/-- FP16 FRSQRTE: exact ARM reciprocal-square-root estimate. -/
def fp16RsqrtEstimate (x : UInt64) : UInt64 :=
  let x := x &&& 0xFFFF
  let sign := x &&& 0x8000
  let exp := (x >>> 10) &&& 0x1F
  let frac := x &&& 0x3FF
  if exp == 31 then
    if frac == 0 then
      if sign != 0 then 0x7E00 else 0
    else (x ||| 0x0200) &&& 0xFFFF
  else if exp == 0 && frac == 0 then
    if sign != 0 then 0xFC00 else 0x7C00
  else if sign != 0 then 0x7E00
  else
    let (ne, f) := fp16NormalizeEstimate exp frac
    let table :=
      if ne % 2 == 0 then fp16RsqrtEvenTableWords else fp16RsqrtOddTableWords
    let fout := fp16TableByte table ((f >>> 3).toNat) * 4
    let oe := (44 - ne) / 2
    (oe.toNat.toUInt64 <<< 10) ||| fout

/-- FP32/FP64 FRECPE: exact ARM reciprocal estimate for an IEEE binary format. -/
def fpRecipEstimateN (fracBits expBits bias : Nat) (x : UInt64) : UInt64 :=
  let fracMask := ((1 : UInt64) <<< UInt64.ofNat fracBits) - 1
  let expMask := ((1 : UInt64) <<< UInt64.ofNat expBits) - 1
  let signShift := fracBits + expBits
  let signPart := ((x >>> UInt64.ofNat signShift) &&& 1) <<< UInt64.ofNat signShift
  let exp := (x >>> UInt64.ofNat fracBits) &&& expMask
  let frac := x &&& fracMask
  let quietBit := (1 : UInt64) <<< UInt64.ofNat (fracBits - 1)
  let infBits := expMask <<< UInt64.ofNat fracBits
  if exp == expMask then
    if frac == 0 then signPart
    else signPart ||| (exp <<< UInt64.ofNat fracBits) ||| frac ||| quietBit
  else if exp == 0 && frac == 0 then
    signPart ||| infBits
  else
    let (ne, f) :=
      if exp == 0 then
        let k := Nat.log2 frac.toNat
        let ne : Int := (k : Int) - ((fracBits - 1 : Nat) : Int)
        let f := (frac <<< UInt64.ofNat (fracBits - k)) &&& fracMask
        (ne, f)
      else ((exp.toNat : Int), frac)
    let idx := (f >>> UInt64.ofNat (fracBits - 8)).toNat
    let fout := fp16TableByte fp16RecipTableWords idx <<<
      UInt64.ofNat (fracBits - 8)
    let oe := 2 * (bias : Int) - 1 - ne
    if oe >= (expMask.toNat : Int) then
      signPart ||| infBits
    else if oe >= 1 then
      signPart ||| (UInt64.ofNat oe.toNat <<< UInt64.ofNat fracBits) ||| fout
    else if oe == 0 then
      signPart ||| ((1 : UInt64) <<< UInt64.ofNat (fracBits - 1)) |||
        (fout >>> 1)
    else if oe == -1 then
      signPart ||| ((1 : UInt64) <<< UInt64.ofNat (fracBits - 2)) |||
        (fout >>> 2)
    else signPart

/-- FP32/FP64 FRSQRTE: exact ARM reciprocal-square-root estimate. -/
def fpRsqrtEstimateN (fracBits expBits bias : Nat) (x : UInt64) : UInt64 :=
  let fracMask := ((1 : UInt64) <<< UInt64.ofNat fracBits) - 1
  let expMask := ((1 : UInt64) <<< UInt64.ofNat expBits) - 1
  let signShift := fracBits + expBits
  let signPart := ((x >>> UInt64.ofNat signShift) &&& 1) <<< UInt64.ofNat signShift
  let exp := (x >>> UInt64.ofNat fracBits) &&& expMask
  let frac := x &&& fracMask
  let quietBit := (1 : UInt64) <<< UInt64.ofNat (fracBits - 1)
  let infBits := expMask <<< UInt64.ofNat fracBits
  let defaultNaN := infBits ||| quietBit
  if exp == expMask then
    if frac == 0 then
      if signPart != 0 then defaultNaN else 0
    else signPart ||| (exp <<< UInt64.ofNat fracBits) ||| frac ||| quietBit
  else if exp == 0 && frac == 0 then
    signPart ||| infBits
  else if signPart != 0 then
    defaultNaN
  else
    let (ne, f) :=
      if exp == 0 then
        let k := Nat.log2 frac.toNat
        let ne : Int := (k : Int) - ((fracBits - 1 : Nat) : Int)
        let f := (frac <<< UInt64.ofNat (fracBits - k)) &&& fracMask
        (ne, f)
      else ((exp.toNat : Int), frac)
    let table :=
      if ne % 2 == 0 then fp16RsqrtEvenTableWords else fp16RsqrtOddTableWords
    let idx := (f >>> UInt64.ofNat (fracBits - 7)).toNat
    let fout := fp16TableByte table idx <<< UInt64.ofNat (fracBits - 8)
    let oe := (3 * (bias : Int) - 1 - ne) / 2
    (UInt64.ofNat oe.toNat <<< UInt64.ofNat fracBits) ||| fout

def unsignedRecipEstimateTable : List UInt32 := [
  0xFF800000, 0xFE800000, 0xFD800000, 0xFC800000, 0xFB800000, 0xFA800000, 0xF9800000, 0xF8800000,
  0xF8000000, 0xF7000000, 0xF6000000, 0xF5000000, 0xF4000000, 0xF3000000, 0xF2800000, 0xF1800000,
  0xF0800000, 0xEF800000, 0xEE800000, 0xEE000000, 0xED000000, 0xEC000000, 0xEB800000, 0xEA800000,
  0xE9800000, 0xE9000000, 0xE8000000, 0xE7000000, 0xE6800000, 0xE5800000, 0xE4800000, 0xE4000000,
  0xE3000000, 0xE2800000, 0xE1800000, 0xE1000000, 0xE0000000, 0xDF800000, 0xDE800000, 0xDE000000,
  0xDD000000, 0xDC800000, 0xDB800000, 0xDB000000, 0xDA000000, 0xD9800000, 0xD8800000, 0xD8000000,
  0xD7000000, 0xD6800000, 0xD6000000, 0xD5000000, 0xD4800000, 0xD3800000, 0xD3000000, 0xD2800000,
  0xD1800000, 0xD1000000, 0xD0800000, 0xCF800000, 0xCF000000, 0xCE800000, 0xCE000000, 0xCD000000,
  0xCC800000, 0xCC000000, 0xCB000000, 0xCA800000, 0xCA000000, 0xC9800000, 0xC8800000, 0xC8000000,
  0xC7800000, 0xC7000000, 0xC6800000, 0xC5800000, 0xC5000000, 0xC4800000, 0xC4000000, 0xC3800000,
  0xC3000000, 0xC2000000, 0xC1800000, 0xC1000000, 0xC0800000, 0xC0000000, 0xBF800000, 0xBF000000,
  0xBE000000, 0xBD800000, 0xBD000000, 0xBC800000, 0xBC000000, 0xBB800000, 0xBB000000, 0xBA800000,
  0xBA000000, 0xB9800000, 0xB9000000, 0xB8800000, 0xB8000000, 0xB7800000, 0xB7000000, 0xB6800000,
  0xB6000000, 0xB5800000, 0xB5000000, 0xB4800000, 0xB4000000, 0xB3800000, 0xB3000000, 0xB2800000,
  0xB2000000, 0xB1800000, 0xB1000000, 0xB0800000, 0xB0000000, 0xAF800000, 0xAF000000, 0xAE800000,
  0xAE000000, 0xAD800000, 0xAD000000, 0xAC800000, 0xAC000000, 0xAC000000, 0xAB800000, 0xAB000000,
  0xAA800000, 0xAA000000, 0xA9800000, 0xA9000000, 0xA8800000, 0xA8800000, 0xA8000000, 0xA7800000,
  0xA7000000, 0xA6800000, 0xA6000000, 0xA5800000, 0xA5800000, 0xA5000000, 0xA4800000, 0xA4000000,
  0xA3800000, 0xA3000000, 0xA3000000, 0xA2800000, 0xA2000000, 0xA1800000, 0xA1000000, 0xA1000000,
  0xA0800000, 0xA0000000, 0x9F800000, 0x9F800000, 0x9F000000, 0x9E800000, 0x9E000000, 0x9D800000,
  0x9D800000, 0x9D000000, 0x9C800000, 0x9C000000, 0x9C000000, 0x9B800000, 0x9B000000, 0x9A800000,
  0x9A800000, 0x9A000000, 0x99800000, 0x99800000, 0x99000000, 0x98800000, 0x98000000, 0x98000000,
  0x97800000, 0x97000000, 0x97000000, 0x96800000, 0x96000000, 0x96000000, 0x95800000, 0x95000000,
  0x95000000, 0x94800000, 0x94000000, 0x94000000, 0x93800000, 0x93000000, 0x93000000, 0x92800000,
  0x92000000, 0x92000000, 0x91800000, 0x91000000, 0x91000000, 0x90800000, 0x90000000, 0x90000000,
  0x8F800000, 0x8F000000, 0x8F000000, 0x8E800000, 0x8E800000, 0x8E000000, 0x8D800000, 0x8D800000,
  0x8D000000, 0x8D000000, 0x8C800000, 0x8C000000, 0x8C000000, 0x8B800000, 0x8B800000, 0x8B000000,
  0x8A800000, 0x8A800000, 0x8A000000, 0x8A000000, 0x89800000, 0x89000000, 0x89000000, 0x88800000,
  0x88800000, 0x88000000, 0x88000000, 0x87800000, 0x87800000, 0x87000000, 0x86800000, 0x86800000,
  0x86000000, 0x86000000, 0x85800000, 0x85800000, 0x85000000, 0x85000000, 0x84800000, 0x84800000,
  0x84000000, 0x83800000, 0x83800000, 0x83000000, 0x83000000, 0x82800000, 0x82800000, 0x82000000,
  0x82000000, 0x81800000, 0x81800000, 0x81000000, 0x81000000, 0x80800000, 0x80800000, 0x80000000
]

def unsignedRsqrtEstimateLowTable : List UInt32 := [
  0xFF800000, 0xFE800000, 0xFD800000, 0xFC800000, 0xFB800000, 0xFA800000, 0xF9800000, 0xF9000000,
  0xF8000000, 0xF7000000, 0xF6000000, 0xF5000000, 0xF4800000, 0xF3800000, 0xF2800000, 0xF2000000,
  0xF1000000, 0xF0000000, 0xEF800000, 0xEE800000, 0xED800000, 0xED000000, 0xEC000000, 0xEB800000,
  0xEA800000, 0xEA000000, 0xE9000000, 0xE8800000, 0xE7800000, 0xE7000000, 0xE6000000, 0xE5800000,
  0xE4800000, 0xE4000000, 0xE3000000, 0xE2800000, 0xE2000000, 0xE1000000, 0xE0800000, 0xE0000000,
  0xDF000000, 0xDE800000, 0xDE000000, 0xDD000000, 0xDC800000, 0xDC000000, 0xDB800000, 0xDA800000,
  0xDA000000, 0xD9800000, 0xD9000000, 0xD8000000, 0xD7800000, 0xD7000000, 0xD6800000, 0xD6000000,
  0xD5000000, 0xD4800000, 0xD4000000, 0xD3800000, 0xD3000000, 0xD2800000, 0xD2000000, 0xD1800000,
  0xD1000000, 0xD0000000, 0xCF800000, 0xCF000000, 0xCE800000, 0xCE000000, 0xCD800000, 0xCD000000,
  0xCC800000, 0xCC000000, 0xCB800000, 0xCB000000, 0xCA800000, 0xCA000000, 0xC9800000, 0xC9000000,
  0xC8800000, 0xC8000000, 0xC7800000, 0xC7000000, 0xC6800000, 0xC6000000, 0xC6000000, 0xC5800000,
  0xC5000000, 0xC4800000, 0xC4000000, 0xC3800000, 0xC3000000, 0xC2800000, 0xC2000000, 0xC1800000,
  0xC1800000, 0xC1000000, 0xC0800000, 0xC0000000, 0xBF800000, 0xBF000000, 0xBF000000, 0xBE800000,
  0xBE000000, 0xBD800000, 0xBD000000, 0xBC800000, 0xBC800000, 0xBC000000, 0xBB800000, 0xBB000000,
  0xBB000000, 0xBA800000, 0xBA000000, 0xB9800000, 0xB9000000, 0xB9000000, 0xB8800000, 0xB8000000,
  0xB7800000, 0xB7800000, 0xB7000000, 0xB6800000, 0xB6800000, 0xB6000000, 0xB5800000, 0xB5000000
]

def unsignedRsqrtEstimateHighTable : List UInt32 := [
  0xB4800000, 0xB4800000, 0xB4000000, 0xB4000000, 0xB3800000, 0xB3800000, 0xB2800000, 0xB2800000,
  0xB2000000, 0xB2000000, 0xB1800000, 0xB1800000, 0xB0800000, 0xB0800000, 0xB0000000, 0xB0000000,
  0xAF800000, 0xAF800000, 0xAE800000, 0xAE800000, 0xAE000000, 0xAE000000, 0xAD800000, 0xAD800000,
  0xAD000000, 0xAD000000, 0xAC000000, 0xAC000000, 0xAB800000, 0xAB800000, 0xAB000000, 0xAB000000,
  0xAA800000, 0xAA800000, 0xAA000000, 0xAA000000, 0xA9000000, 0xA9000000, 0xA8800000, 0xA8800000,
  0xA8000000, 0xA8000000, 0xA7800000, 0xA7800000, 0xA7000000, 0xA7000000, 0xA6800000, 0xA6800000,
  0xA6000000, 0xA6000000, 0xA5800000, 0xA5800000, 0xA5000000, 0xA5000000, 0xA4000000, 0xA4000000,
  0xA3800000, 0xA3800000, 0xA3000000, 0xA3000000, 0xA2800000, 0xA2800000, 0xA2000000, 0xA2000000,
  0xA1800000, 0xA1800000, 0xA1000000, 0xA1000000, 0xA0800000, 0xA0800000, 0xA0000000, 0xA0000000,
  0x9F800000, 0x9F800000, 0x9F000000, 0x9F000000, 0x9E800000, 0x9E800000, 0x9E000000, 0x9E000000,
  0x9E000000, 0x9E000000, 0x9D800000, 0x9D800000, 0x9D000000, 0x9D000000, 0x9C800000, 0x9C800000,
  0x9C000000, 0x9C000000, 0x9B800000, 0x9B800000, 0x9B000000, 0x9B000000, 0x9A800000, 0x9A800000,
  0x9A000000, 0x9A000000, 0x99800000, 0x99800000, 0x99800000, 0x99800000, 0x99000000, 0x99000000,
  0x98800000, 0x98800000, 0x98000000, 0x98000000, 0x97800000, 0x97800000, 0x97000000, 0x97000000,
  0x97000000, 0x97000000, 0x96800000, 0x96800000, 0x96000000, 0x96000000, 0x95800000, 0x95800000,
  0x95000000, 0x95000000, 0x95000000, 0x95000000, 0x94800000, 0x94800000, 0x94000000, 0x94000000,
  0x93800000, 0x93800000, 0x93000000, 0x93000000, 0x93000000, 0x93000000, 0x92800000, 0x92800000,
  0x92000000, 0x92000000, 0x91800000, 0x91800000, 0x91800000, 0x91800000, 0x91000000, 0x91000000,
  0x90800000, 0x90800000, 0x90800000, 0x90800000, 0x90000000, 0x90000000, 0x8F800000, 0x8F800000,
  0x8F000000, 0x8F000000, 0x8F000000, 0x8F000000, 0x8E800000, 0x8E800000, 0x8E000000, 0x8E000000,
  0x8E000000, 0x8E000000, 0x8D800000, 0x8D800000, 0x8D000000, 0x8D000000, 0x8D000000, 0x8D000000,
  0x8C800000, 0x8C800000, 0x8C000000, 0x8C000000, 0x8C000000, 0x8C000000, 0x8B800000, 0x8B800000,
  0x8B000000, 0x8B000000, 0x8B000000, 0x8B000000, 0x8A800000, 0x8A800000, 0x8A000000, 0x8A000000,
  0x8A000000, 0x8A000000, 0x89800000, 0x89800000, 0x89800000, 0x89800000, 0x89000000, 0x89000000,
  0x88800000, 0x88800000, 0x88800000, 0x88800000, 0x88000000, 0x88000000, 0x88000000, 0x88000000,
  0x87800000, 0x87800000, 0x87000000, 0x87000000, 0x87000000, 0x87000000, 0x86800000, 0x86800000,
  0x86800000, 0x86800000, 0x86000000, 0x86000000, 0x85800000, 0x85800000, 0x85800000, 0x85800000,
  0x85000000, 0x85000000, 0x85000000, 0x85000000, 0x84800000, 0x84800000, 0x84800000, 0x84800000,
  0x84000000, 0x84000000, 0x84000000, 0x84000000, 0x83800000, 0x83800000, 0x83000000, 0x83000000,
  0x83000000, 0x83000000, 0x82800000, 0x82800000, 0x82800000, 0x82800000, 0x82000000, 0x82000000,
  0x82000000, 0x82000000, 0x81800000, 0x81800000, 0x81800000, 0x81800000, 0x81000000, 0x81000000,
  0x81000000, 0x81000000, 0x80800000, 0x80800000, 0x80800000, 0x80800000, 0x80000000, 0x80000000
]

/-- Arm UnsignedRecipEstimate (URECPE): 256-entry top-byte indexed table
    returned as 9-bit significand in bits [31:23], with low x bits set to
    the table entry and values below 0x80000000 saturating to 0xFFFFFFFF. -/
def unsignedRecipEstimate (x : UInt32) : UInt32 :=
  if (x &&& (0x80000000 : UInt32)) == 0 then
    (0xFFFFFFFF : UInt32)
  else
    let idx : Nat := ((x >>> 23) &&& (0xFF : UInt32)).toNat
    unsignedRecipEstimateTable.getD idx (0xFFFFFFFF : UInt32)

/-- Arm UnsignedRSqrtEstimate (URSQRTE): bit-30 exponent range uses the
    128-entry low table, bit-31 range uses the 256-entry high table, and
    smaller values saturate to 0xFFFFFFFF. -/
def unsignedRsqrtEstimate (x : UInt32) : UInt32 :=
  if (x &&& (0x80000000 : UInt32)) != 0 then
    let idx : Nat := ((x >>> 23) &&& (0xFF : UInt32)).toNat
    unsignedRsqrtEstimateHighTable.getD idx (0xFFFFFFFF : UInt32)
  else if (x &&& (0x40000000 : UInt32)) != 0 then
    let idx : Nat := ((x >>> 23) &&& (0x7F : UInt32)).toNat
    unsignedRsqrtEstimateLowTable.getD idx (0xFFFFFFFF : UInt32)
  else (0xFFFFFFFF : UInt32)

def vUnsignedEstimateResult (isSqrt q : Bool) (vd vn : Reg)
    (fp : FpState) : FpState :=
  let size : VecSize := if q then .s4 else .s2
  let f : UInt64 → UInt64 := fun x =>
    let r := if isSqrt then unsignedRsqrtEstimate x.toUInt32
      else unsignedRecipEstimate x.toUInt32
    r.toUInt64
  fp.setV vd (vecMap1 size f (fp.getV vn))

def fp32RecipEstimate (x : UInt64) : UInt64 :=
  fpRecipEstimateN 23 8 127 (x &&& 0xFFFFFFFF)

def fp32RsqrtEstimate (x : UInt64) : UInt64 :=
  fpRsqrtEstimateN 23 8 127 (x &&& 0xFFFFFFFF)

def fp64RecipEstimate (x : UInt64) : UInt64 :=
  fpRecipEstimateN 52 11 1023 x

def fp64RsqrtEstimate (x : UInt64) : UInt64 :=
  fpRsqrtEstimateN 52 11 1023 x

/-- FEAT_RPRES 12-bit reciprocal estimate for scaled in [2048,4095].
    `DIVRM` in the ARM pseudocode is floor division for positive operands. -/
def recipEstimate12 (a : Nat) : Nat :=
  let b := (2 ^ 26 : Nat) / (a * 2 + 1)
  (b + 1) / 2

private def recipSqrtEstimate12Aux (a : Nat) : Nat → Nat → Nat
  | 0, b => b
  | fuel + 1, b =>
      if a * (b + 1) * (b + 1) < (2 ^ 39 : Nat) then
        recipSqrtEstimate12Aux a fuel (b + 1)
      else b

/-- FEAT_RPRES 12-bit reciprocal-square-root estimate for scaled in
    [1024,4095]. -/
def recipSqrtEstimate12 (aIn : Nat) : Nat :=
  let a :=
    if aIn < 2048 then aIn * 2 + 1
    else (((aIn / 2) * 2) + 1) * 2
  let b := recipSqrtEstimate12Aux a 8200 8192
  (b + 1) / 2

/-- FP32 FRECPE with FEAT_AFP FPCR.AH behavior: denormals and tiny results
    flush to zero without exceptions, and FEAT_RPRES selects a 12-bit estimate
    when `increasedPrecision` is true. -/
def fp32RecipEstimateAlt (increasedPrecision : Bool) (x : UInt64) : UInt64 :=
  let x := x &&& 0xFFFFFFFF
  let signPart := x &&& 0x80000000
  let exp := (x >>> 23) &&& 0xFF
  let frac := x &&& 0x7FFFFF
  if exp == 0xFF then
    if frac == 0 then signPart
    else x ||| 0x00400000
  else if exp == 0 then
    signPart ||| 0x7F800000
  else if exp >= 253 then
    signPart
  else
    let re := UInt64.ofNat (253 - exp.toNat)
    if increasedPrecision then
      let scaled : Nat := 2048 + (frac >>> 12).toNat
      let est := recipEstimate12 scaled
      signPart ||| (re <<< 23) |||
        ((UInt64.ofNat est &&& 0xFFF) <<< 11)
    else
      let fout := fp16TableByte fp16RecipTableWords (frac >>> 15).toNat <<< 15
      signPart ||| (re <<< 23) ||| fout

/-- FP32 FRSQRTE with FEAT_AFP FPCR.AH behavior and optional FEAT_RPRES
    increased precision. -/
def fp32RsqrtEstimateAlt (increasedPrecision : Bool) (x : UInt64) : UInt64 :=
  let x := x &&& 0xFFFFFFFF
  let signPart := x &&& 0x80000000
  let exp := (x >>> 23) &&& 0xFF
  let frac := x &&& 0x7FFFFF
  if exp == 0xFF then
    if frac == 0 then
      if signPart != 0 then 0x7FC00000 else 0
    else x ||| 0x00400000
  else if exp == 0 then
    signPart ||| 0x7F800000
  else if signPart != 0 then
    0x7FC00000
  else
    let oe := UInt64.ofNat ((380 - exp.toNat) / 2)
    if increasedPrecision then
      let scaled : Nat :=
        if exp % 2 == 0 then 2048 + (frac >>> 12).toNat
        else 1024 + (frac >>> 13).toNat
      let est := recipSqrtEstimate12 scaled
      (oe <<< 23) ||| ((UInt64.ofNat est &&& 0xFFF) <<< 11)
    else
      let table :=
        if exp % 2 == 0 then fp16RsqrtEvenTableWords else fp16RsqrtOddTableWords
      let fout := fp16TableByte table (frac >>> 16).toNat <<< 15
      (oe <<< 23) ||| fout

/-- FP64 FRECPE with FEAT_AFP FPCR.AH behavior. -/
def fp64RecipEstimateAlt (x : UInt64) : UInt64 :=
  let signPart := x &&& 0x8000000000000000
  let exp := (x >>> 52) &&& 0x7FF
  let frac := x &&& 0xFFFFFFFFFFFFF
  if exp == 0x7FF then
    if frac == 0 then signPart
    else x ||| 0x0008000000000000
  else if exp == 0 then
    signPart ||| 0x7FF0000000000000
  else if exp >= 2045 then
    signPart
  else
    let fout := fp16TableByte fp16RecipTableWords (frac >>> 44).toNat <<< 44
    let re := UInt64.ofNat (2045 - exp.toNat)
    signPart ||| (re <<< 52) ||| fout

/-- FP64 FRSQRTE with FEAT_AFP FPCR.AH behavior. -/
def fp64RsqrtEstimateAlt (x : UInt64) : UInt64 :=
  let signPart := x &&& 0x8000000000000000
  let exp := (x >>> 52) &&& 0x7FF
  let frac := x &&& 0xFFFFFFFFFFFFF
  if exp == 0x7FF then
    if frac == 0 then
      if signPart != 0 then 0x7FF8000000000000 else 0
    else x ||| 0x0008000000000000
  else if exp == 0 then
    signPart ||| 0x7FF0000000000000
  else if signPart != 0 then
    0x7FF8000000000000
  else
    let table :=
      if exp % 2 == 0 then fp16RsqrtEvenTableWords else fp16RsqrtOddTableWords
    let fout := fp16TableByte table (frac >>> 45).toNat <<< 44
    let oe := UInt64.ofNat ((3068 - exp.toNat) / 2)
    (oe <<< 52) ||| fout

def fp16ToInt16Rounded (mode : FCvtIntSKind) (x : UInt64) : UInt64 :=
  let x := x &&& (0xFFFF : UInt64)
  let isUnsigned :=
    mode == .nu || mode == .pu || mode == .mu || mode == .au
  let u := unpackFmaPart 16 x
  if u.cls == 3 then 0
  else if u.cls == 2 then
    if isUnsigned then (if u.sign then 0 else 0xFFFF)
    else (if u.sign then 0x8000 else 0x7FFF)
  else
    let f := Float32.toFloat
      (float32Bits (fp16ToF32BitsNaN x.toUInt32))
    let r : Float :=
      match mode with
      | .ns | .nu => fpRoundEven f
      | .ps | .pu => Float.ceil f
      | .ms | .mu => Float.floor f
      | .as | .au => Float.round f
    if isUnsigned then
      if r <= 0.0 then 0
      else
        let v := Float.toInt64 r
        let clamped : Int :=
          if v > 65535 then 65535
          else if v < 0 then 0
          else v.toInt
        UInt64.ofInt clamped &&& 0xFFFF
    else
      let v := Float.toInt64 r
      let clamped : Int :=
        if v > 32767 then 32767
        else if v < -32768 then -32768
        else v.toInt
      UInt64.ofInt clamped &&& 0xFFFF

def fp16ToInt16Trunc (isUnsigned : Bool) (x : UInt64) : UInt64 :=
  let x := x &&& (0xFFFF : UInt64)
  let u := unpackFmaPart 16 x
  if u.cls == 3 then 0
  else if u.cls == 2 then
    if isUnsigned then (if u.sign then 0 else 0xFFFF)
    else (if u.sign then 0x8000 else 0x7FFF)
  else
    let f := Float32.toFloat
      (float32Bits (fp16ToF32BitsNaN x.toUInt32))
    let r := fpTruncZero f
    if isUnsigned then
      if r <= 0.0 then 0
      else
        let v := Float.toInt64 r
        let clamped : Int :=
          if v > 65535 then 65535 else if v < 0 then 0 else v.toInt
        UInt64.ofInt clamped &&& 0xFFFF
    else
      let v := Float.toInt64 r
      let clamped : Int :=
        if v > 32767 then 32767 else if v < -32768 then -32768 else v.toInt
      UInt64.ofInt clamped &&& 0xFFFF

def fp16RintLane (mode : FRintSKind) (x : UInt64) : UInt64 :=
  let x := x &&& (0xFFFF : UInt64)
  if (unpackFmaPart 16 x).cls == 3 then
    if fpIsSNaNBits 16 x then (x ||| fpQuietBitOf 16) &&& 0xFFFF else x
  else
    let a := float32Bits (fp16ToFloat32Bits x.toUInt32)
    let v : Float32 :=
      match mode with
      | .n => Float.toFloat32 (fpRoundEven (Float32.toFloat a))
      | .p => Float32.ceil a
      | .m => Float32.floor a
      | .z => if Float32.toFloat a >= 0.0 then Float32.floor a else Float32.ceil a
      | .a => Float32.round a
      | .x => Float.toFloat32 (fpRoundEven (Float32.toFloat a))
      | .i => Float.toFloat32 (fpRoundEven (Float32.toFloat a))
    (f32ToFp16Bits (bitsFloat32 v)).toUInt64 &&& 0xFFFF

def fpCompareHFlags (x y : UInt64) : Flags :=
  let bx := float32Bits (fp16ToF32BitsNaN (x &&& (0xFFFF : UInt64)).toUInt32)
  let fy := float32Bits (fp16ToF32BitsNaN (y &&& (0xFFFF : UInt64)).toUInt32)
  let a := Float32.toFloat bx
  let b := Float32.toFloat fy
  if Float32.isNaN bx || Float32.isNaN fy then
    { n := false, z := false, c := true, v := true }
  else if a == b then
    { n := false, z := true, c := true, v := false }
  else if a < b then
    { n := true, z := false, c := false, v := false }
  else
    { n := false, z := false, c := true, v := false }

def vecFpFmaLane (size : VecSize) (addend x y : UInt64) : UInt64 :=
  match size with
  | .h8 | .h4 =>
      match fpProcessNaNs3? 16 addend x y with
      | some n => n
      | none => fmaBits 16 addend x y &&& 0xFFFF
  | .s4 | .s2 => fmaBits 32 addend x y
  | .d2 => fmaBits 64 addend x y
  | _ => 0

/-- FPDot for two half-precision products: single-rounded sum of products in FP32. -/
def fpDotF16Lane (a b c d : UInt64) : UInt64 :=
  let a32 := (fp16ToFloat32Bits (a &&& 0xFFFF).toUInt32).toUInt64
  let b32 := (fp16ToFloat32Bits (b &&& 0xFFFF).toUInt32).toUInt64
  let c32 := (fp16ToFloat32Bits (c &&& 0xFFFF).toUInt32).toUInt64
  let d32 := (fp16ToFloat32Bits (d &&& 0xFFFF).toUInt32).toUInt64
  let pa := unpackFmaPart 32 a32
  let pb := unpackFmaPart 32 b32
  let pc := unpackFmaPart 32 c32
  let pd := unpackFmaPart 32 d32
  let qnan := fpFmaQnanBits 32
  let signBit : UInt64 := (0x80000000 : UInt64)
  if pa.cls == 3 || pb.cls == 3 || pc.cls == 3 || pd.cls == 3 then qnan
  else
    let z1 := pa.cls == 1 || pc.cls == 1
    let i1 := pa.cls == 2 || pc.cls == 2
    let s1 := pa.sign != pc.sign
    let z2 := pb.cls == 1 || pd.cls == 1
    let i2 := pb.cls == 2 || pd.cls == 2
    let s2 := pb.sign != pd.sign
    if (i1 && z1) || (i2 && z2) then qnan
    else if i1 && i2 then
      if s1 != s2 then qnan
      else (if s1 then signBit else 0) ||| fpFmaInfBits 32
    else if i1 then
      (if s1 then signBit else 0) ||| fpFmaInfBits 32
    else if i2 then
      (if s2 then signBit else 0) ||| fpFmaInfBits 32
    else if z1 && z2 then
      if s1 && s2 then signBit else 0
    else if z1 then
      roundFmaMag 32 s2 (pb.mant * pd.mant) (pb.exp + pd.exp)
    else if z2 then
      roundFmaMag 32 s1 (pa.mant * pc.mant) (pa.exp + pc.exp)
    else
      let m1 := pa.mant * pc.mant
      let e1 := pa.exp + pc.exp
      let m2 := pb.mant * pd.mant
      let e2 := pb.exp + pd.exp
      let eMin := min e1 e2
      let mag1 := m1 <<< (e1 - eMin).toNat
      let mag2 := m2 <<< (e2 - eMin).toNat
      if s1 == s2 then
        roundFmaMag 32 s1 (mag1 + mag2) eMin
      else if mag1 > mag2 then
        roundFmaMag 32 s1 (mag1 - mag2) eMin
      else if mag2 > mag1 then
        roundFmaMag 32 s2 (mag2 - mag1) eMin
      else 0

def f32ToBf16Bits (x : UInt32) : UInt32 :=
  let sign := (x >>> 16) &&& 0x8000
  let exp := (x >>> 23) &&& 0xFF
  let frac := x &&& 0x7FFFFF
  if exp == 0xFF then
    if frac == 0 then sign ||| 0x7F80
    else sign ||| 0x7FC0
  else
    let lsb := (x >>> 16) &&& 1
    ((x + 0x7FFF + lsb) >>> 16) &&& 0xFFFF

def sveBfCvtZ (nt : Bool) (vl : Nat) (pred : PReg) (zd zn : ZReg) : ZReg :=
  let lanes := vl / 32
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if pred.getBit (i * 4) then
          let src := (zn.getLane 32 i).toUInt32
          let c := (f32ToBf16Bits src).toUInt64 &&& (0xFFFF : UInt64)
          let old := acc.getLane 32 i
          let v : UInt64 :=
            if nt then (old &&& (0xFFFF : UInt64)) ||| (c <<< 16) else c
          go fuel (i + 1) (acc.setLane 32 i v)
        else go fuel (i + 1) acc
  go lanes 0 zd

def bf16ToFloat32Bits (x : UInt32) : UInt32 :=
  (x &&& 0xFFFF) <<< 16

/-- Convert binary64 bits to binary32 bits using round-to-odd (FCVTX). -/
def f64ToF32RoundOddBits (x : UInt64) : UInt32 :=
  let sign : UInt32 := (((x >>> 63) &&& 1).toUInt32) <<< 31
  let exp64 : Nat := ((x >>> 52) &&& 0x7FF).toNat
  let frac64 : UInt64 := x &&& 0xFFFFFFFFFFFFF
  if exp64 == 0x7FF then
    if frac64 == 0 then sign ||| 0x7F800000 else sign ||| 0x7FC00000
  else if exp64 == 0 && frac64 == 0 then sign
  else
    let m2 : UInt64 :=
      if exp64 == 0 then frac64 else ((1 : UInt64) <<< 52) ||| frac64
    let e2 : Int := if exp64 == 0 then -1074 else (exp64 : Int) - 1075
    let k : Nat := 63 - (clz64 m2).toNat
    let eVal : Int := (k : Int) + e2
    if eVal > 127 then
      sign ||| 0x7F7FFFFF
    else if eVal >= -126 then
      let sigRaw : UInt64 :=
        if k >= 23 then
          let sh := k - 23
          let base := m2 >>> UInt64.ofNat sh
          let remMask : UInt64 :=
            if sh >= 64 then 0xFFFFFFFFFFFFFFFF
            else ((1 : UInt64) <<< UInt64.ofNat sh) - 1
          let rem := m2 &&& remMask
          if rem != 0 then base ||| 1 else base
        else
          m2 <<< UInt64.ofNat (23 - k)
      let expField : UInt32 := UInt32.ofNat (eVal + 127).toNat
      sign ||| (expField <<< 23) ||| (sigRaw.toUInt32 &&& 0x7FFFFF)
    else
      let shiftInt : Int := e2 + 149
      let q : UInt64 :=
        if shiftInt >= 0 then
          m2 <<< UInt64.ofNat shiftInt.toNat
        else
          let sh := (-shiftInt).toNat
          if sh >= 64 then 0 else m2 >>> UInt64.ofNat sh
      let remNZ : Bool :=
        if shiftInt >= 0 then false
        else
          let sh := (-shiftInt).toNat
          let remMask : UInt64 :=
            if sh >= 64 then 0xFFFFFFFFFFFFFFFF
            else ((1 : UInt64) <<< UInt64.ofNat sh) - 1
          (m2 &&& remMask) != 0
      let q1 := if remNZ then q ||| 1 else q
      sign ||| q1.toUInt32

/-- SVE2 narrowing FP conversion writing the upper (odd) narrow lane. -/
def sveFpCvtNtZ (narrowBits vl : Nat) (pred : PReg)
    (zd zn : ZReg) : ZReg :=
  let srcBits := narrowBits * 2
  let lanes := vl / srcBits
  let eb := srcBits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if pred.getBit (i * eb) then
          if narrowBits == 16 then
            let src := zn.getLane 32 i
            let c := (f32ToFp16Bits src.toUInt32).toUInt64 &&& 0xFFFF
            go fuel (i + 1) (acc.setLane 16 (2 * i + 1) c)
          else
            let src := zn.getLane 64 i
            let c := (bitsFloat32 (Float.toFloat32 (floatBits src))).toUInt64 &&& 0xFFFFFFFF
            go fuel (i + 1) (acc.setLane 32 (2 * i + 1) c)
        else go fuel (i + 1) acc
  go lanes 0 zd

/-- SVE2 widening FP conversion reading the upper (odd) narrow lane. -/
def sveFpCvtLtZ (wideBits vl : Nat) (pred : PReg)
    (zd zn : ZReg) : ZReg :=
  let srcBits := wideBits / 2
  let lanes := vl / wideBits
  let eb := wideBits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if pred.getBit (i * eb) then
          if wideBits == 32 then
            let src := (zn.getLane 16 (2 * i + 1)).toUInt32
            let c := (fp16ToFloat32Bits src).toUInt64 &&& 0xFFFFFFFF
            go fuel (i + 1) (acc.setLane 32 i c)
          else
            let src := (zn.getLane 32 (2 * i + 1)).toUInt32
            let c := bitsFloat (Float32.toFloat (float32Bits src))
            go fuel (i + 1) (acc.setLane 64 i c)
        else go fuel (i + 1) acc
  go lanes 0 zd

/-- SVE2 FCVTX: binary64 to binary32 round-to-odd, zero-extending each 64-bit lane. -/
def sveFpCvtXZ (vl : Nat) (pred : PReg) (zd zn : ZReg) : ZReg :=
  let lanes := vl / 64
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if pred.getBit (i * 8) then
          let src := zn.getLane 64 i
          let c := (f64ToF32RoundOddBits src).toUInt64
          go fuel (i + 1) (acc.setLane 64 i c)
        else go fuel (i + 1) acc
  go lanes 0 zd

/-- SVE2p2 FCVTXNT: double-to-single round-to-odd conversion writing the odd
    32-bit half element, with merging or zeroing predication. -/
def sveFpCvtXntZ (vl : Nat) (zeroing : Bool) (pred : PReg)
    (zd zn : ZReg) : ZReg :=
  let lanes := vl / 64
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if pred.getBit (i * 8) then
          let src := zn.getLane 64 i
          let c := (f64ToF32RoundOddBits src).toUInt64 &&& 0xFFFFFFFF
          go fuel (i + 1) (acc.setLane 32 (2 * i + 1) c)
        else if zeroing then
          go fuel (i + 1) (acc.setLane 32 (2 * i + 1) 0)
        else go fuel (i + 1) acc
  go lanes 0 zd

def sveFcaddZ (rot270 : Bool) (bits vl : Nat) (pred : PReg)
    (zd zm : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if pred.getBit (i * eb) then
          let aRaw := zd.getLane bits i
          let neighbor := if i % 2 == 0 then i + 1 else i - 1
          let bRaw := zm.getLane bits neighbor
          let isAdd := if i % 2 == 0 then rot270 else !rot270
          let r : UInt64 :=
            if bits == 16 then
              let aF := float32Bits (fp16ToFloat32Bits aRaw.toUInt32)
              let bF := float32Bits (fp16ToFloat32Bits bRaw.toUInt32)
              let v : Float32 := if isAdd then aF + bF else aF - bF
              (f32ToFp16Bits (bitsFloat32 v)).toUInt64 &&& mask
            else if bits == 32 then
              let aF := float32Bits aRaw.toUInt32
              let bF := float32Bits bRaw.toUInt32
              let v : Float32 := if isAdd then aF + bF else aF - bF
              (bitsFloat32 v).toUInt64 &&& mask
            else
              let aF := floatBits aRaw
              let bF := floatBits bRaw
              let v : Float := if isAdd then aF + bF else aF - bF
              bitsFloat v
          go fuel (i + 1) (acc.setLane bits i r)
        else go fuel (i + 1) acc
  go lanes 0 zd


/-- BFloat16 unpack with fixed flush-to-zero and NaN classification.
    `bits` is 16 for BFloat16 sources and 32 for intermediate single values. -/
def unpackBfPart (bits : Nat) (x : UInt64) : FmaParts :=
  let mask : UInt64 := if bits == 16 then 0xFFFF else 0xFFFFFFFF
  let x := x &&& mask
  let signBit : UInt64 := (1 : UInt64) <<< UInt64.ofNat (bits - 1)
  let fbits : Nat := bits - 9
  let sign := (x &&& signBit) != 0
  let ef := ((x >>> UInt64.ofNat fbits) &&& (0xFF : UInt64)).toNat
  let fracMask : UInt64 := ((1 : UInt64) <<< UInt64.ofNat fbits) - 1
  let frac := (x &&& fracMask).toNat
  if ef == 0xFF then
    if frac == 0 then { cls := 2, sign := sign, mant := 0, exp := 0 }
    else { cls := 3, sign := sign, mant := 0, exp := 0 }
  else if ef == 0 then
    { cls := 1, sign := sign, mant := 0, exp := 0 }
  else
    { cls := 0, sign := sign, mant := ((1 : Nat) <<< fbits) + frac,
      exp := (ef : Int) - 127 - (fbits : Int) }

/-- Non-IEEE BFloat16 computation rounding to FP32 with Round-to-Odd and
    fixed flush-to-zero behavior. -/
def bfRoundOdd32 (sign : Bool) (mag : Nat) (exp : Int) : UInt64 :=
  let signBit : UInt64 := (0x80000000 : UInt64)
  let sbit := if sign then signBit else 0
  if mag == 0 then sbit
  else
    let k := Nat.log2 mag
    let e : Int := (k : Int) + exp
    if e < -126 then sbit
    else if e >= 128 then sbit ||| (0x7F800000 : UInt64)
    else
      let q : Nat :=
        if k <= 23 then mag <<< (23 - k)
        else
          let sh := k - 23
          let base := mag >>> sh
          let remMask := ((1 : Nat) <<< sh) - 1
          let inexact := (mag &&& remMask) != 0
          if inexact && base % 2 == 0 then base + 1 else base
      let biased : UInt64 := UInt64.ofNat ((e + 127).toNat)
      sbit ||| (biased <<< 23) ||| (UInt64.ofNat q &&& (0x7FFFFF : UInt64))

/-- BFloat16 fused multiply-add (BFMulAdd_ZA/BFMulAdd) with single rounding
    to BFloat16 and default-NaN handling. -/
def bfUnpackFmaPart (x : UInt64) : FmaParts :=
  let x := x &&& (0xFFFF : UInt64)
  let sign := (x &&& (0x8000 : UInt64)) != 0
  let ef := ((x >>> 7) &&& 0xFF).toNat
  let frac := (x &&& 0x7F).toNat
  if ef == 0xFF then
    if frac == 0 then { cls := 2, sign := sign, mant := 0, exp := 0 }
    else { cls := 3, sign := sign, mant := 0, exp := 0 }
  else if ef == 0 && frac == 0 then
    { cls := 1, sign := sign, mant := 0, exp := 0 }
  else if ef == 0 then
    { cls := 0, sign := sign, mant := frac,
      exp := (1 : Int) - 127 - 7 }
  else
    { cls := 0, sign := sign, mant := 128 + frac,
      exp := (ef : Int) - 127 - 7 }

def bfFmaRoundMag (sign : Bool) (mag : Nat) (exp : Int) : UInt64 :=
  let signBit : UInt64 := (0x8000 : UInt64)
  let sbit := if sign then signBit else 0
  if mag == 0 then sbit
  else
    let k := Nat.log2 mag
    let eLead : Int := (k : Int) + exp
    if eLead > 127 then sbit ||| (0x7F80 : UInt64)
    else if eLead >= -126 then
      let q0 : Nat :=
        if k >= 7 then fmaRoundShift mag (k - 7)
        else mag <<< (7 - k)
      let lim := (1 : Nat) <<< 8
      let q1 : Nat := if q0 == lim then ((1 : Nat) <<< 7) else q0
      let e1 : Int := if q0 == lim then eLead + 1 else eLead
      if e1 > 127 then sbit ||| (0x7F80 : UInt64)
      else
        let expField : UInt64 := UInt64.ofNat ((e1 + 127).toNat)
        let frac : UInt64 := UInt64.ofNat (q1 - ((1 : Nat) <<< 7))
        sbit ||| (expField <<< 7) ||| frac
    else
      let shiftSub : Int := exp - (-126 : Int) + 7
      let q : Nat :=
        if shiftSub >= 0 then mag <<< shiftSub.toNat
        else fmaRoundShift mag (-shiftSub).toNat
      if q >= ((1 : Nat) <<< 7) then
        sbit ||| ((1 : UInt64) <<< 7)
      else
        sbit ||| UInt64.ofNat q

def bfFmaBits (addend x y : UInt64) : UInt64 :=
  let signBit : UInt64 := (0x8000 : UInt64)
  let infBits : UInt64 := (0x7F80 : UInt64)
  let a := bfUnpackFmaPart x
  let b := bfUnpackFmaPart y
  let c := bfUnpackFmaPart addend
  let qnan : UInt64 := 0x7FC0
  if a.cls == 3 || b.cls == 3 || c.cls == 3 then qnan
  else
    let prodSign := a.sign != b.sign
    let prodZero := a.cls == 1 || b.cls == 1
    let prodInf := a.cls == 2 || b.cls == 2
    if prodInf && prodZero then qnan
    else if prodInf && c.cls == 2 then
      if prodSign != c.sign then qnan
      else (if prodSign then signBit else 0) ||| infBits
    else if prodInf then
      (if prodSign then signBit else 0) ||| infBits
    else if c.cls == 2 then
      (if c.sign then signBit else 0) ||| infBits
    else if prodZero && c.cls == 1 then
      if prodSign && c.sign then signBit else 0
    else if prodZero then addend &&& (0xFFFF : UInt64)
    else
      let pMant := a.mant * b.mant
      let pExp := a.exp + b.exp
      if c.cls == 1 then
        bfFmaRoundMag prodSign pMant pExp
      else
        let eMin := min pExp c.exp
        let pMag := pMant <<< (pExp - eMin).toNat
        let cMag := c.mant <<< (c.exp - eMin).toNat
        if prodSign == c.sign then
          bfFmaRoundMag prodSign (pMag + cMag) eMin
        else if pMag > cMag then
          bfFmaRoundMag prodSign (pMag - cMag) eMin
        else if cMag > pMag then
          bfFmaRoundMag c.sign (cMag - pMag) eMin
        else 0

/-- BF16 multiplication producing a non-IEEE FP32 result (BFMulH). -/
def bfMulH (x y : UInt64) : UInt64 :=
  let a := unpackBfPart 16 x
  let b := unpackBfPart 16 y
  let qnan : UInt64 := 0x7FC00000
  let infBits : UInt64 := 0x7F800000
  let signBit : UInt64 := 0x80000000
  let sign := a.sign != b.sign
  if a.cls == 3 || b.cls == 3 then qnan
  else if (a.cls == 2 && b.cls == 1) || (a.cls == 1 && b.cls == 2) then qnan
  else if a.cls == 2 || b.cls == 2 then
    (if sign then signBit else 0) ||| infBits
  else if a.cls == 1 || b.cls == 1 then
    if sign then signBit else 0
  else bfRoundOdd32 sign (a.mant * b.mant) (a.exp + b.exp)

/-- BFloat16 addition over FP32 intermediates (FPAdd_BF16). -/
def bfAdd32 (x y : UInt64) : UInt64 :=
  let a := unpackBfPart 32 x
  let b := unpackBfPart 32 y
  let qnan : UInt64 := 0x7FC00000
  let infBits : UInt64 := 0x7F800000
  let signBit : UInt64 := 0x80000000
  if a.cls == 3 || b.cls == 3 then qnan
  else if a.cls == 2 && b.cls == 2 then
    if a.sign != b.sign then qnan
    else (if a.sign then signBit else 0) ||| infBits
  else if a.cls == 2 then
    (if a.sign then signBit else 0) ||| infBits
  else if b.cls == 2 then
    (if b.sign then signBit else 0) ||| infBits
  else if a.cls == 1 && b.cls == 1 then
    if a.sign && b.sign then signBit else 0
  else if a.cls == 1 then y &&& (0xFFFFFFFF : UInt64)
  else if b.cls == 1 then x &&& (0xFFFFFFFF : UInt64)
  else
    let eMin := min a.exp b.exp
    let ma := a.mant <<< (a.exp - eMin).toNat
    let mb := b.mant <<< (b.exp - eMin).toNat
    if a.sign == b.sign then
      bfRoundOdd32 a.sign (ma + mb) eMin
    else if ma > mb then
      bfRoundOdd32 a.sign (ma - mb) eMin
    else if mb > ma then
      bfRoundOdd32 b.sign (mb - ma) eMin
    else 0

/-- BFDotAdd: accumulate a pair of BF16 products into an FP32 element. -/
def bfDotAdd (addend a b c d : UInt64) : UInt64 :=
  bfAdd32 addend (bfAdd32 (bfMulH a c) (bfMulH b d))

def sveBfDotIndexedZ (index vl : Nat) (zd zn zm : ZReg) : ZReg :=
  let lanes := vl / 32
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let s := (i - i % 4) + index
        let b0 := zm.getLane 16 (2 * s)
        let b1 := zm.getLane 16 (2 * s + 1)
        let d := acc.getLane 32 i &&& (0xFFFFFFFF : UInt64)
        let r := bfDotAdd d
          (zn.getLane 16 (2 * i)) (zn.getLane 16 (2 * i + 1)) b0 b1
        go fuel (i + 1) (acc.setLane 32 i r)
  go lanes 0 zd

def sveBfDotZ (vl : Nat) (zd zn zm : ZReg) : ZReg :=
  let lanes := vl / 32
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let idx := 2 * i
        let d := acc.getLane 32 i &&& (0xFFFFFFFF : UInt64)
        let r := bfDotAdd d
          (zn.getLane 16 idx) (zn.getLane 16 (idx + 1))
          (zm.getLane 16 idx) (zm.getLane 16 (idx + 1))
        go fuel (i + 1) (acc.setLane 32 i r)
  go lanes 0 zd

def sveBfMmlaZ (vl : Nat) (zd zn zm : ZReg) : ZReg :=
  let blocks := vl / 128
  let rec goBlock : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, b, acc =>
        let base : Nat := b * 8
        let rec goLane : Nat → Nat → ZReg → ZReg
          | 0, _, a => a
          | f + 1, lane, a =>
              let row := lane / 2
              let col := lane % 2
              let nBase := base + row * 4
              let mBase := base + col * 4
              let outIdx := b * 4 + lane
              let s0 := a.getLane 32 outIdx &&& (0xFFFFFFFF : UInt64)
              let s1 := bfDotAdd s0
                (zn.getLane 16 nBase) (zn.getLane 16 (nBase + 1))
                (zm.getLane 16 mBase) (zm.getLane 16 (mBase + 1))
              let s2 := bfDotAdd s1
                (zn.getLane 16 (nBase + 2)) (zn.getLane 16 (nBase + 3))
                (zm.getLane 16 (mBase + 2)) (zm.getLane 16 (mBase + 3))
              goLane f (lane + 1) (a.setLane 32 outIdx s2)
        goBlock fuel (b + 1) (goLane 4 0 acc)
  goBlock blocks 0 zd

def sveFpWideningFmaZ (bf16 top : Bool) (vl : Nat)
    (zd zn zm : ZReg) : ZReg :=
  let lanes := vl / 32
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let idx := 2 * i + (if top then 1 else 0)
        let a16 := (zn.getLane 16 idx &&& 0xFFFF).toUInt32
        let b16 := (zm.getLane 16 idx &&& 0xFFFF).toUInt32
        let faBits := if bf16 then bf16ToFloat32Bits a16
          else fp16ToFloat32Bits a16
        let fbBits := if bf16 then bf16ToFloat32Bits b16
          else fp16ToFloat32Bits b16
        let fdBits := (acc.getLane 32 i) &&& (0xFFFFFFFF : UInt64)
        let r := vecFpFmaLane .s4 fdBits faBits.toUInt64 fbBits.toUInt64
        go fuel (i + 1) (acc.setLane 32 i (r &&& (0xFFFFFFFF : UInt64)))
  go lanes 0 zd

def sveFpWideningFmsZ (bf16 top : Bool) (vl : Nat)
    (zd zn zm : ZReg) : ZReg :=
  let lanes := vl / 32
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let idx := 2 * i + (if top then 1 else 0)
        let a16 := (zn.getLane 16 idx &&& 0xFFFF).toUInt32
        let b16 := (zm.getLane 16 idx &&& 0xFFFF).toUInt32
        let faBits := if bf16 then bf16ToFloat32Bits a16
          else fp16ToFloat32Bits a16
        let fbBits := if bf16 then bf16ToFloat32Bits b16
          else fp16ToFloat32Bits b16
        let fdBits := (acc.getLane 32 i) &&& (0xFFFFFFFF : UInt64)
        let negA := faBits ^^^ (0x80000000 : UInt32)
        let r := vecFpFmaLane .s4 fdBits negA.toUInt64 fbBits.toUInt64
        go fuel (i + 1) (acc.setLane 32 i (r &&& (0xFFFFFFFF : UInt64)))
  go lanes 0 zd

def frecpxBits (bits : Nat) (x : UInt64) : UInt64 :=
  let mask := laneMaskN bits
  let x := x &&& mask
  let expBits : Nat := if bits == 16 then 5 else if bits == 32 then 8 else 11
  let fracBits : Nat := bits - 1 - expBits
  let signBit : UInt64 := (1 : UInt64) <<< UInt64.ofNat (bits - 1)
  let expMask : UInt64 := ((1 : UInt64) <<< UInt64.ofNat expBits) - 1
  let fracMask : UInt64 := ((1 : UInt64) <<< UInt64.ofNat fracBits) - 1
  let sign := x &&& signBit
  let exp := (x >>> UInt64.ofNat fracBits) &&& expMask
  let frac := x &&& fracMask
  let maxExp : UInt64 := expMask - 1
  let quietBit : UInt64 := (1 : UInt64) <<< UInt64.ofNat (fracBits - 1)
  if exp == expMask then
    if frac == 0 then sign
    else sign ||| (expMask <<< UInt64.ofNat fracBits) ||| frac ||| quietBit
  else if exp == 0 then
    sign ||| (maxExp <<< UInt64.ofNat fracBits)
  else
    let outExp : UInt64 := expMask - exp
    sign ||| (outExp <<< UInt64.ofNat fracBits)

def vecFpUnaryLane (size : VecSize) (op : VecFpUnaryKind) (x : UInt64) : UInt64 :=
  match size, op with
  | .s4, .fabs | .s2, .fabs => x &&& 0x7FFFFFFF
  | .s4, .fneg | .s2, .fneg => x ^^^ 0x80000000
  | .s4, .fsqrt | .s2, .fsqrt =>
      (bitsFloat32 (Float32.sqrt (float32Bits x.toUInt32))).toUInt64
  | .d2, .fabs => x &&& 0x7FFFFFFFFFFFFFFF
  | .d2, .fneg => x ^^^ 0x8000000000000000
  | .d2, .fsqrt => bitsFloat (Float.sqrt (floatBits x))
  | .h8, .fabs | .h4, .fabs => x &&& 0x7FFF
  | .h8, .fneg | .h4, .fneg => x ^^^ 0x8000
  | .h8, .fsqrt | .h4, .fsqrt =>
      match fpArithNaN? 16 x 0 with
      | some n => n
      | none =>
          (f32ToFp16Bits (bitsFloat32 (Float32.sqrt
            (float32Bits (fp16ToFloat32Bits x.toUInt32))))).toUInt64
  | _, _ => 0

def vecFpCvtLane (size : VecSize) (op : VecFpCvtKind) (x : UInt64) : UInt64 :=
  match size with
  | .s4 | .s2 =>
      match op with
      | .scvtf =>
          (bitsFloat32 (Float.toFloat32 (Float.ofInt (laneSignedN x 32)))).toUInt64
      | .ucvtf =>
          (bitsFloat32 (Float.toFloat32 (Float.ofInt ((x &&& 0xFFFFFFFF).toNat : Int)))).toUInt64
      | .fcvtzs =>
          let f := Float32.toFloat (float32Bits x.toUInt32)
          fpToSignedBits f &&& 0xFFFFFFFF
      | .fcvtzu =>
          let f := Float32.toFloat (float32Bits x.toUInt32)
          Float.toUInt64 f &&& 0xFFFFFFFF
  | .d2 =>
      match op with
      | .scvtf => bitsFloat (Float.ofInt (laneSignedN x 64))
      | .ucvtf => bitsFloat (Float.ofInt (x.toNat : Int))
      | .fcvtzs => fpToSignedBits (floatBits x)
      | .fcvtzu => Float.toUInt64 (floatBits x)
  | .h8 | .h4 =>
      match op with
      | .scvtf =>
          let i := laneSignedN x 16
          (f32ToFp16Bits (bitsFloat32 (Float.toFloat32 (Float.ofInt i)))).toUInt64
      | .ucvtf =>
          let i : Int := ((x &&& 0xFFFF).toNat : Int)
          (f32ToFp16Bits (bitsFloat32 (Float.toFloat32 (Float.ofInt i)))).toUInt64
      | .fcvtzs =>
          let f := Float32.toFloat (float32Bits (fp16ToFloat32Bits x.toUInt32))
          if Float.isNaN f then 0
          else if f >= 32767.0 then 0x7FFF
          else if f <= -32768.0 then 0x8000
          else
            let r := fpTruncZero f
            UInt64.ofInt (Float.toInt64 r).toInt &&& 0xFFFF
      | .fcvtzu =>
          let f := Float32.toFloat (float32Bits (fp16ToFloat32Bits x.toUInt32))
          if Float.isNaN f then 0
          else if f <= 0.0 then 0
          else if f >= 65535.0 then 0xFFFF
          else
            let r := fpTruncZero f
            Float.toUInt64 r &&& 0xFFFF
  | _ => 0

def vecFpRintLane (size : VecSize) (mode : FRintSKind) (x : UInt64) : UInt64 :=
  match size with
  | .s4 | .s2 =>
      let a := float32Bits x.toUInt32
      let v : Float32 :=
        match mode with
        | .n => Float.toFloat32 (fpRoundEven (Float32.toFloat a))
        | .p => Float32.ceil a
        | .m => Float32.floor a
        | .z => if Float32.toFloat a >= 0.0 then Float32.floor a else Float32.ceil a
        | .a => Float32.round a
        | .x => Float.toFloat32 (fpRoundEven (Float32.toFloat a))
        | .i => Float.toFloat32 (fpRoundEven (Float32.toFloat a))
      (bitsFloat32 v).toUInt64
  | .d2 =>
      let a := floatBits x
      let v : Float :=
        match mode with
        | .n => fpRoundEven a
        | .p => Float.ceil a
        | .m => Float.floor a
        | .z => fpTruncZero a
        | .a => Float.round a
        | .x => fpRoundEven a
        | .i => fpRoundEven a
      bitsFloat v
  | .h8 | .h4 =>
      match fpArithNaN? 16 x 0 with
      | some n => n
      | none =>
          let a := float32Bits (fp16ToFloat32Bits x.toUInt32)
          let v : Float32 :=
            match mode with
            | .n => Float.toFloat32 (fpRoundEven (Float32.toFloat a))
            | .p => Float32.ceil a
            | .m => Float32.floor a
            | .z => if Float32.toFloat a >= 0.0 then Float32.floor a else Float32.ceil a
            | .a => Float32.round a
            | .x => Float.toFloat32 (fpRoundEven (Float32.toFloat a))
            | .i => Float.toFloat32 (fpRoundEven (Float32.toFloat a))
          (f32ToFp16Bits (bitsFloat32 v)).toUInt64
  | _ => 0

def vecFpCvtIntLane (size : VecSize) (mode : FCvtIntSKind) (x : UInt64) : UInt64 :=
  match size with
  | .h8 | .h4 => fp16ToInt16Rounded mode (x &&& 0xFFFF)
  | _ =>
      let f : Float :=
        match size with
        | .s4 | .s2 => Float32.toFloat (float32Bits x.toUInt32)
        | _ => floatBits x
      let r : UInt64 :=
        match mode with
        | .ns => fpToSignedBits (fpRoundEven f)
        | .nu => Float.toUInt64 (fpRoundEven f)
        | .ps => fpToSignedBits (Float.ceil f)
        | .pu => Float.toUInt64 (Float.ceil f)
        | .ms => fpToSignedBits (Float.floor f)
        | .mu => Float.toUInt64 (Float.floor f)
        | .as => fpToSignedBits (Float.round f)
        | .au => Float.toUInt64 (Float.round f)
      match size with
      | .s4 | .s2 => r &&& 0xFFFFFFFF
      | _ => r

def vecFpCmpLane (size : VecSize) (op : VecFpCmpKind) (x y : UInt64) : UInt64 :=
  match size with
  | .s4 | .s2 =>
      let fx := Float32.toFloat (float32Bits x.toUInt32)
      let fy := Float32.toFloat (float32Bits y.toUInt32)
      let nan := Float32.isNaN (float32Bits x.toUInt32) || Float32.isNaN (float32Bits y.toUInt32)
      let cond :=
        match op with
        | .fcmeq => !nan && fx == fy
        | .fcmgt => !nan && fx > fy
        | .fcmge => !nan && fx >= fy
        | .facge => !nan && Float.abs fx >= Float.abs fy
        | .facgt => !nan && Float.abs fx > Float.abs fy
        | .fcmle => !nan && fx <= fy
        | .fcmlt => !nan && fx < fy
      if cond then 0xFFFFFFFF else 0
  | .d2 =>
      let fx := floatBits x
      let fy := floatBits y
      let nan := Float.isNaN fx || Float.isNaN fy
      let cond :=
        match op with
        | .fcmeq => !nan && fx == fy
        | .fcmgt => !nan && fx > fy
        | .fcmge => !nan && fx >= fy
        | .facge => !nan && Float.abs fx >= Float.abs fy
        | .facgt => !nan && Float.abs fx > Float.abs fy
        | .fcmle => !nan && fx <= fy
        | .fcmlt => !nan && fx < fy
      if cond then 0xFFFFFFFFFFFFFFFF else 0
  | .h8 | .h4 =>
      let fx := float32Bits (fp16ToFloat32Bits x.toUInt32)
      let fy := float32Bits (fp16ToFloat32Bits y.toUInt32)
      let nan := Float32.isNaN fx || Float32.isNaN fy
      let fa := Float32.toFloat fx
      let fb := Float32.toFloat fy
      let cond :=
        match op with
        | .fcmeq => !nan && fa == fb
        | .fcmgt => !nan && fa > fb
        | .fcmge => !nan && fa >= fb
        | .facge => !nan && Float.abs fa >= Float.abs fb
        | .facgt => !nan && Float.abs fa > Float.abs fb
        | .fcmle => !nan && fa <= fb
        | .fcmlt => !nan && fa < fb
      if cond then 0xFFFF else 0
  | _ => 0


def fpImmUnbiasedExp (imm8 : UInt32) : Int :=
  let e := ((imm8 >>> 4) &&& 7).toNat
  let signed : Int := if e >= 4 then (e : Int) - 8 else (e : Int)
  signed + 1

def fpImmBits16 (imm8 : UInt32) : UInt32 :=
  let imm := imm8 &&& 0xFF
  let sign := (imm &&& 0x80) <<< 8
  let frac := (imm &&& 0xF) <<< 6
  let biased := (fpImmUnbiasedExp imm + 15).toNat.toUInt32
  sign ||| (biased <<< 10) ||| frac

def fpImmBits32 (imm8 : UInt32) : UInt32 :=
  let imm := imm8 &&& 0xFF
  let sign := (imm &&& 0x80) <<< 24
  let frac := (imm &&& 0xF) <<< 19
  let biased := (fpImmUnbiasedExp imm + 127).toNat.toUInt32
  sign ||| (biased <<< 23) ||| frac

def fpImmBits64 (imm8 : UInt32) : UInt64 :=
  let imm := (imm8 &&& 0xFF).toUInt64
  let sign := (imm &&& 0x80) <<< 56
  let frac := (imm &&& 0xF) <<< 48
  let biased := (fpImmUnbiasedExp (imm8 &&& 0xFF) + 1023).toNat.toUInt64
  sign ||| (biased <<< 52) ||| frac

def scalarCvtIntValue (mode : ScalarIntCvtKind) (f : Float) : UInt64 :=
  match mode with
  | .ns => fpToSignedBits (fpRoundEven f)
  | .nu => Float.toUInt64 (fpRoundEven f)
  | .ps => fpToSignedBits (Float.ceil f)
  | .pu => Float.toUInt64 (Float.ceil f)
  | .ms => fpToSignedBits (Float.floor f)
  | .mu => Float.toUInt64 (Float.floor f)
  | .as => fpToSignedBits (Float.round f)
  | .au => Float.toUInt64 (Float.round f)
  | .zs => fpToSignedBits f
  | .zu => Float.toUInt64 f


def setVecLane (v : VReg) (bits idx : Nat) (value : UInt64) : VReg :=
  let mask := laneMaskN bits
  let val := value &&& mask
  let half := 64 / bits
  if idx < half then
    let shift := bits * idx
    let shiftedMask := mask <<< UInt64.ofNat shift
    { v with lo := (v.lo &&& ~~~shiftedMask) ||| (val <<< UInt64.ofNat shift) }
  else
    let idx2 := idx - half
    let shift := bits * idx2
    let shiftedMask := mask <<< UInt64.ofNat shift
    { v with hi := (v.hi &&& ~~~shiftedMask) ||| (val <<< UInt64.ofNat shift) }

def vecLaneFlat (v : VReg) (bits idx : Nat) : UInt64 :=
  let half := 64 / bits
  if idx < half then laneGetN v.lo bits idx else laneGetN v.hi bits (idx - half)

def reduceVecAux (v : VReg) (bits : Nat) (f : UInt64 → UInt64 → UInt64) :
    Nat → Nat → UInt64 → UInt64
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
      reduceVecAux v bits f fuel (i + 1) (f acc (vecLaneFlat v bits i))

def reduceVec (v : VReg) (bits lanes : Nat) (f : UInt64 → UInt64 → UInt64) : UInt64 :=
  if lanes == 0 then 0
  else reduceVecAux v bits f (lanes - 1) 1 (vecLaneFlat v bits 0)

def reduceVecApply (fp : FpState) (kind : VReduceKind) (size : VecSize)
    (rd rn : Reg) : FpState :=
  let bits := vecSizeBits size
  let lanes := if vecSizeIsQ size then 128 / bits else 64 / bits
  let v := fp.getV rn
  let mask := laneMaskN bits
  match kind with
  | .addv =>
      let r := reduceVec v bits lanes (fun acc x => (acc + x) &&& mask)
      fp.setV rd { lo := r &&& mask, hi := 0 }
  | .smaxv =>
      let r := reduceVec v bits lanes (fun acc x =>
        if laneSignedN x bits > laneSignedN acc bits then x else acc)
      fp.setV rd { lo := r &&& mask, hi := 0 }
  | .sminv =>
      let r := reduceVec v bits lanes (fun acc x =>
        if laneSignedN x bits < laneSignedN acc bits then x else acc)
      fp.setV rd { lo := r &&& mask, hi := 0 }
  | .umaxv =>
      let r := reduceVec v bits lanes (fun acc x => if x > acc then x else acc)
      fp.setV rd { lo := r &&& mask, hi := 0 }
  | .uminv =>
      let r := reduceVec v bits lanes (fun acc x => if x < acc then x else acc)
      fp.setV rd { lo := r &&& mask, hi := 0 }
  | .fmaxv | .fminv | .fmaxnmv | .fminnmv =>
      let op : VecFpBinKind :=
        match kind with
        | .fmaxv => .fmax
        | .fminv => .fmin
        | .fmaxnmv => .fmaxnm
        | _ => .fminnm
      let xs := (List.range lanes).map (fun i => vecLaneFlat v bits i)
      let r := fpTreeReduceAux xs (fun a b => vecFpBinLane size op a b) lanes
      fp.setV rd { lo := r &&& mask, hi := 0 }


def frintWideBits (bits : Nat) (wide roundingX : Bool) (x : UInt64) : UInt64 :=
  let f : Float :=
    if bits == 32 then Float32.toFloat (float32Bits x.toUInt32) else floatBits x
  let minBits : UInt64 :=
    if bits == 32 then
      (if wide then 0xDF000000 else 0xCF000000)
    else if wide then 0xC3E0000000000000 else 0xC1E0000000000000
  let minF : Float :=
    if wide then floatBits 0xC3E0000000000000 else floatBits 0xC1E0000000000000
  let maxF : Float :=
    if wide then floatBits 0x43E0000000000000 else floatBits 0x41E0000000000000
  if Float.isNaN f || Float.isInf f then minBits &&& laneMaskN bits
  else
    let r := if roundingX then fpRoundEven f else fpTruncZero f
    if r >= minF && r < maxF then
      let out : UInt64 :=
        if bits == 32 then (Float32.toBits (Float.toFloat32 r)).toUInt64
        else bitsFloat r
      out &&& laneMaskN bits
    else minBits &&& laneMaskN bits

def vFrintWideResult (wide roundingX : Bool) (size : VecSize) (vn : VReg) : VReg :=
  let bits := vecSizeBits size
  let lanes := (if vecSizeIsQ size then 128 else 64) / bits
  let rec go (fuel i : Nat) (acc : VReg) : VReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let x := vecLaneFlat vn bits i
        let y := frintWideBits bits wide roundingX x
        go f (i + 1) (setVecLane acc bits i y)
  go lanes 0 {}

def vModImmPattern (msl : Bool) (size : VecSize) (imm8 shift : UInt32) : VReg :=
  let imm := (imm8 &&& 0xFF).toUInt64
  let sh := (shift &&& 0x1F).toNat
  match size with
  | .h8 | .h4 =>
      let h := (imm <<< UInt64.ofNat sh) &&& 0xFFFF
      let x := h ||| (h <<< 16) ||| (h <<< 32) ||| (h <<< 48)
      { lo := x, hi := if vecSizeIsQ size then x else 0 }
  | .s4 | .s2 =>
      let lowOnes : UInt64 :=
        if msl then ((1 : UInt64) <<< UInt64.ofNat sh) - 1 else 0
      let w := ((imm <<< UInt64.ofNat sh) ||| lowOnes) &&& 0xFFFFFFFF
      let x := repWord2 w
      { lo := x, hi := if vecSizeIsQ size then x else 0 }
  | _ => {}

def vecAddLongReduceApply (unsigned : Bool) (size : VecSize)
    (rd rn : Reg) (fp : FpState) : FpState :=
  let srcBits := vecSizeBits size
  let destBits := srcBits * 2
  let lanes := (if vecSizeIsQ size then 128 else 64) / srcBits
  let v := fp.getV rn
  let srcMask := laneMaskN srcBits
  let laneAt (i : Nat) : Int :=
    let raw := vecLaneFlat v srcBits i &&& srcMask
    if unsigned then (raw.toNat : Int) else laneSignedN raw srcBits
  let rec go : Nat → Nat → Int → Int
    | 0, _, acc => acc
    | fuel + 1, i, acc => go fuel (i + 1) (acc + laneAt i)
  let sum := go lanes 0 0
  let res := signedLaneToBits sum destBits &&& laneMaskN destBits
  fp.setV rd { lo := res, hi := 0 }

def packLanesAux (bits : Nat) (f : Nat → UInt64) :
    Nat → Nat → UInt64 → UInt64
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
      let mask := laneMaskN bits
      let v := (f i) &&& mask
      packLanesAux bits f fuel (i + 1) (acc ||| (v <<< UInt64.ofNat (bits * i)))

def vecFromLanes (size : VecSize) (f : Nat → UInt64) : VReg :=
  let bits := vecSizeBits size
  let half := 64 / bits
  let lo := packLanesAux bits f half 0 0
  let hi := if vecSizeIsQ size then packLanesAux bits (fun i => f (half + i)) half 0 0 else 0
  { lo := lo, hi := hi }

def vecPairwise (size : VecSize) (f : UInt64 → UInt64 → UInt64) (n m : VReg) : VReg :=
  let bits := vecSizeBits size
  let total := if vecSizeIsQ size then 128 / bits else 64 / bits
  let halfOut := total / 2
  vecFromLanes size (fun j =>
    let (src, pidx) := if j < halfOut then (n, j) else (m, j - halfOut)
    let a := vecLaneFlat src bits (2 * pidx)
    let b := vecLaneFlat src bits (2 * pidx + 1)
    f a b)


def vecPermute (kind : VPermKind) (size : VecSize) (n m : VReg) : VReg :=
  let bits := vecSizeBits size
  let total := if vecSizeIsQ size then 128 / bits else 64 / bits
  let half := total / 2
  vecFromLanes size (fun j =>
    match kind with
    | .uzp1 =>
        if j < half then vecLaneFlat n bits (2 * j)
        else vecLaneFlat m bits (2 * (j - half))
    | .uzp2 =>
        if j < half then vecLaneFlat n bits (2 * j + 1)
        else vecLaneFlat m bits (2 * (j - half) + 1)
    | .zip1 =>
        let p := j / 2
        if j % 2 == 0 then vecLaneFlat n bits p else vecLaneFlat m bits p
    | .zip2 =>
        let p := half + j / 2
        if j % 2 == 0 then vecLaneFlat n bits p else vecLaneFlat m bits p
    | .trn1 =>
        let p := 2 * (j / 2)
        if j % 2 == 0 then vecLaneFlat n bits p else vecLaneFlat m bits p
    | .trn2 =>
        let p := 2 * (j / 2) + 1
        if j % 2 == 0 then vecLaneFlat n bits p else vecLaneFlat m bits p)

def widenShiftApply (fp : FpState) (unsigned high : Bool) (srcBits shift : UInt32)
    (rd rn : Reg) : FpState :=
  let sb := srcBits.toNat
  let destBits := 2 * sb
  let destSize : VecSize :=
    if sb == 8 then .h8 else if sb == 16 then .s4 else .d2
  let src := fp.getV rn
  let srcHalf := 64 / sb
  let start := if high then srcHalf else 0
  let laneVal (j : Nat) : UInt64 :=
    let raw := vecLaneFlat src sb (start + j)
    let ext := if unsigned then raw &&& laneMaskN sb else signExtendN raw sb
    (ext <<< UInt64.ofNat shift.toNat) &&& laneMaskN destBits
  fp.setV rd (vecFromLanes destSize laneVal)

def packFlatLanes (bits total : Nat) (f : Nat → UInt64) : VReg :=
  let half := 64 / bits
  let loCount := if total < half then total else half
  let hiCount := if total > half then total - half else 0
  let lo := packLanesAux bits f loCount 0 0
  let hi := packLanesAux bits (fun i => f (half + i)) hiCount 0 0
  { lo := lo, hi := hi }

def vecPairwiseLongApply (unsigned accumulate : Bool) (srcBits : UInt32)
    (isQ : Bool) (n accV : VReg) : VReg :=
  let sb := srcBits.toNat
  let db := 2 * sb
  let lanes := (if isQ then 128 else 64) / sb
  let pairs := lanes / 2
  packFlatLanes db pairs (fun idx =>
    let a := vecLaneFlat n sb (2 * idx)
    let b := vecLaneFlat n sb (2 * idx + 1)
    let ea := if unsigned then a &&& laneMaskN sb else signExtendN a sb
    let eb := if unsigned then b &&& laneMaskN sb else signExtendN b sb
    let sum := (ea + eb) &&& laneMaskN db
    if accumulate then (vecLaneFlat accV db idx + sum) &&& laneMaskN db else sum)

def popcount8Aux (x : UInt64) : Nat → UInt64 → UInt64
  | 0, acc => acc
  | n + 1, acc =>
      popcount8Aux x n (acc + ((x >>> UInt64.ofNat n) &&& 1))

def popcount8 (x : UInt64) : UInt64 := popcount8Aux (x &&& 0xFF) 8 0

def popcount64Val (x : UInt64) : UInt64 :=
  popcount8 x + popcount8 (x >>> 8) + popcount8 (x >>> 16) +
  popcount8 (x >>> 24) + popcount8 (x >>> 32) + popcount8 (x >>> 40) +
  popcount8 (x >>> 48) + popcount8 (x >>> 56)

def popcount32Val (x : UInt32) : UInt64 :=
  popcount64Val (x.toUInt64 &&& 0xFFFFFFFF)

/-- Scalar SMAX/SMIN/UMAX/UMIN operation for CSSC register and immediate forms. -/
def scalarMinMaxValue (is64 : Bool) (op : VMinMaxKind) (a b : UInt64) : UInt64 :=
  if is64 then
    match op with
    | .smax => if u64ToInt a >= u64ToInt b then a else b
    | .smin => if u64ToInt a <= u64ToInt b then a else b
    | .umax => if a >= b then a else b
    | .umin => if a <= b then a else b
  else
    let a32 := a &&& 0xFFFFFFFF
    let b32 := b &&& 0xFFFFFFFF
    let sa := u64ToInt (signExtend32 a32)
    let sb := u64ToInt (signExtend32 b32)
    let r :=
      match op with
      | .smax => if sa >= sb then a32 else b32
      | .smin => if sa <= sb then a32 else b32
      | .umax => if a32 >= b32 then a32 else b32
      | .umin => if a32 <= b32 then a32 else b32
    r &&& 0xFFFFFFFF

def vecCntApply (size : VecSize) (v : VReg) : VReg :=
  vecMap1 size (fun x => popcount8 x) v

def vecReverseBlocksApply (blockBits : UInt32) (size : VecSize) (v : VReg) : VReg :=
  let bits := vecSizeBits size
  let total := (if vecSizeIsQ size then 128 else 64) / bits
  let per := blockBits.toNat / bits
  if per == 0 then v
  else
    packFlatLanes bits total (fun j =>
      let block := j / per
      let within := j % per
      vecLaneFlat v bits (block * per + (per - 1 - within)))

def readLeAux (m : Memory) (addr : UInt64) : Nat → Nat → UInt64
  | 0, _ => 0
  | n + 1, i =>
      (m.read8 (addr + UInt64.ofNat i)).toUInt64
        ||| (readLeAux m addr n (i + 1) <<< 8)

def writeLeAux (m : Memory) (addr : UInt64) (v : UInt64) : Nat → Nat → Memory
  | 0, _ => m
  | n + 1, i =>
      let b := UInt8.ofNat ((v >>> UInt64.ofNat (8 * i)) &&& 0xFF).toNat
      writeLeAux (m.write8 (addr + UInt64.ofNat i) b) addr v n (i + 1)

def structLoadSingle (fp : FpState) (mem : Memory) (addr : UInt64)
    (size : VecSize) (numRegs : Nat) (rt : Reg) : FpState :=
  let q := vecSizeIsQ size
  let regBytes := if q then 16 else 8
  let rec go : Nat → Nat → FpState → UInt64 → FpState
    | 0, _, acc, _ => acc
    | fuel + 1, j, acc, cur =>
        let lo := readLeAux mem cur 8 0
        let hi := if q then readLeAux mem (cur + 8) 8 0 else 0
        let r := x (rt.val + j)
        go fuel (j + 1) (acc.setV r { lo := lo, hi := hi })
          (cur + UInt64.ofNat regBytes)
  go numRegs 0 fp addr

def structStoreSingle (fp : FpState) (mem : Memory) (addr : UInt64)
    (size : VecSize) (numRegs : Nat) (rt : Reg) : Memory :=
  let q := vecSizeIsQ size
  let regBytes := if q then 16 else 8
  let rec go : Nat → Nat → Memory → UInt64 → Memory
    | 0, _, acc, _ => acc
    | fuel + 1, j, acc, cur =>
        let v := fp.getV (x (rt.val + j))
        let m1 := writeLeAux acc cur v.lo 8 0
        let m2 := if q then writeLeAux m1 (cur + 8) v.hi 8 0 else m1
        go fuel (j + 1) m2 (cur + UInt64.ofNat regBytes)
  go numRegs 0 mem addr

def structLoadPair (fp : FpState) (mem : Memory) (addr : UInt64)
    (size : VecSize) (rt : Reg) : FpState :=
  let eb := vecSizeBits size
  let ebBytes := eb / 8
  let lanes := (if vecSizeIsQ size then 128 else 64) / eb
  let r0 := x rt.val
  let r1 := x (rt.val + 1)
  let init := (fp.setV r0 { }).setV r1 { }
  let rec go : Nat → Nat → FpState → UInt64 → FpState
    | 0, _, acc, _ => acc
    | fuel + 1, i, acc, cur =>
        let v0 := readLeAux mem cur ebBytes 0
        let v1 := readLeAux mem (cur + UInt64.ofNat ebBytes) ebBytes 0
        let acc1 := acc.setV r0 (setVecLane (acc.getV r0) eb i v0)
        let acc2 := acc1.setV r1 (setVecLane (acc1.getV r1) eb i v1)
        go fuel (i + 1) acc2 (cur + UInt64.ofNat (2 * ebBytes))
  go lanes 0 init addr

def structStorePair (fp : FpState) (mem : Memory) (addr : UInt64)
    (size : VecSize) (rt : Reg) : Memory :=
  let eb := vecSizeBits size
  let ebBytes := eb / 8
  let lanes := (if vecSizeIsQ size then 128 else 64) / eb
  let v0 := fp.getV (x rt.val)
  let v1 := fp.getV (x (rt.val + 1))
  let rec go : Nat → Nat → Memory → UInt64 → Memory
    | 0, _, acc, _ => acc
    | fuel + 1, i, acc, cur =>
        let a := vecLaneFlat v0 eb i
        let b := vecLaneFlat v1 eb i
        let m1 := writeLeAux acc cur a ebBytes 0
        let m2 := writeLeAux m1 (cur + UInt64.ofNat ebBytes) b ebBytes 0
        go fuel (i + 1) m2 (cur + UInt64.ofNat (2 * ebBytes))
  go lanes 0 mem addr

def structLoadGroup (fp : FpState) (mem : Memory) (addr : UInt64)
    (size : VecSize) (numRegs : Nat) (rt : Reg) : FpState :=
  let eb := vecSizeBits size
  let ebBytes := eb / 8
  let lanes := (if vecSizeIsQ size then 128 else 64) / eb
  let regAt (j : Nat) : VReg :=
    packFlatLanes eb lanes (fun lane =>
      readLeAux mem
        (addr + UInt64.ofNat ((lane * numRegs + j) * ebBytes)) ebBytes 0)
  let rec go : Nat → Nat → FpState → FpState
    | 0, _, acc => acc
    | fuel + 1, j, acc =>
        go fuel (j + 1) (acc.setV (x (rt.val + j)) (regAt j))
  go numRegs 0 fp

def structStoreGroup (fp : FpState) (mem : Memory) (addr : UInt64)
    (size : VecSize) (numRegs : Nat) (rt : Reg) : Memory :=
  let eb := vecSizeBits size
  let ebBytes := eb / 8
  let lanes := (if vecSizeIsQ size then 128 else 64) / eb
  let rec goLanes : Nat → Nat → Memory → UInt64 → Memory
    | 0, _, acc, _ => acc
    | fuel + 1, i, acc, cur =>
        let rec writeAt : Nat → Nat → Memory → UInt64 → Memory
          | 0, _, m, _ => m
          | f + 1, j, m, a =>
              let v := vecLaneFlat (fp.getV (x (rt.val + j))) eb i
              writeAt f (j + 1) (writeLeAux m a v ebBytes 0)
                (a + UInt64.ofNat ebBytes)
        let m' := writeAt numRegs 0 acc cur
        goLanes fuel (i + 1) m' (cur + UInt64.ofNat (numRegs * ebBytes))
  goLanes lanes 0 mem addr

def structLoadReplicate (fp : FpState) (mem : Memory) (addr : UInt64)
    (size : VecSize) (numRegs : Nat) (rt : Reg) : FpState :=
  let eb := vecSizeBits size
  let ebBytes := eb / 8
  let lanes := (if vecSizeIsQ size then 128 else 64) / eb
  let rec go : Nat → Nat → FpState → UInt64 → FpState
    | 0, _, acc, _ => acc
    | fuel + 1, j, acc, cur =>
        let v := readLeAux mem cur ebBytes 0
        let reg := packFlatLanes eb lanes (fun _ => v)
        go fuel (j + 1) (acc.setV (x (rt.val + j)) reg)
          (cur + UInt64.ofNat ebBytes)
  go numRegs 0 fp addr

def svePredLane (p : PReg) (elemBytes idx : Nat) : Bool :=
  p.getBit (idx * elemBytes)

/-- Largest power of two less than or equal to `n` (0 for n = 0). -/
def largestPow2Le (n : Nat) : Nat :=
  if n == 0 then 0
  else
    let rec go : Nat → Nat → Nat
      | 0, p => p
      | fuel + 1, p => if p * 2 <= n then go fuel (p * 2) else p
    go n 1

/-- Architectural PTRUE element-count pattern semantics. The low 5-bit
    pattern field selects POW2, VL1..VL8, VL16..VL256 (1..13), MUL4 (29),
    MUL3 (30), or ALL (31); reserved encodings 14..28 activate no elements. -/
def svePtrueActive (pattern : UInt32) (lanes : Nat) : Nat :=
  if pattern == 31 then lanes
  else if pattern == 0 then largestPow2Le lanes
  else if pattern >= 1 && pattern <= 8 then
    if pattern.toNat <= lanes then pattern.toNat else 0
  else if pattern == 9 then if 16 <= lanes then 16 else 0
  else if pattern == 10 then if 32 <= lanes then 32 else 0
  else if pattern == 11 then if 64 <= lanes then 64 else 0
  else if pattern == 12 then if 128 <= lanes then 128 else 0
  else if pattern == 13 then if 256 <= lanes then 256 else 0
  else if pattern == 29 then (lanes / 4) * 4
  else if pattern == 30 then (lanes / 3) * 3
  else 0

def svePtrueMask (pattern : UInt32) (bits vl : Nat) : PReg :=
  let lanes := vl / bits
  let elemBytes := bits / 8
  let active := svePtrueActive pattern lanes
  let rec go : Nat → Nat → PReg → PReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let acc' := if i < active then acc.setBit (i * elemBytes) else acc
        go fuel (i + 1) acc'
  go lanes 0 PReg.zero

def sveReplicateZ (bits vl : Nat) (v : UInt64) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        go fuel (i + 1) (acc.setLane bits i (v &&& mask))
  go lanes 0 ZReg.zero

def sveArithZ (isSub : Bool) (bits vl : Nat) (zn zm : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let a := zn.getLane bits i
        let b := zm.getLane bits i
        let r := if isSub then (a - b) &&& mask else (a + b) &&& mask
        go fuel (i + 1) (acc.setLane bits i r)
  go lanes 0 ZReg.zero

def sveCpaAddZ (cpta cptm isSub predicated : Bool) (vl : Nat)
    (pred : PReg) (zdn zm : ZReg) : ZReg :=
  let lanes := vl / 64
  let acc0 := if predicated then zdn else ZReg.zero
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if predicated && !svePredLane pred 8 i then go fuel (i + 1) acc
        else
          let a := zdn.getLane 64 i
          let b := zm.getLane 64 i
          let raw := if isSub then a - b else a + b
          let r := cpaPointerCheck cpta cptm raw a false
          go fuel (i + 1) (acc.setLane 64 i r)
  go lanes 0 acc0

def sveCpaMulZ (cpta cptm isLapt : Bool) (vl : Nat)
    (zd zn zm : ZReg) : ZReg :=
  let lanes := vl / 64
  let zMul := if isLapt then zn else zd
  let zAdd := if isLapt then zd else zn
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let r := cpaMultiplyAdd cpta cptm false
          (zMul.getLane 64 i) (zm.getLane 64 i) (zAdd.getLane 64 i)
        go fuel (i + 1) (acc.setLane 64 i r)
  go lanes 0 ZReg.zero

def sveLogicZ (kind : SveLogicKind) (a b : ZReg) : ZReg :=
  ⟨fun i =>
    match kind with
    | .and => a.words i &&& b.words i
    | .orr => a.words i ||| b.words i
    | .eor => a.words i ^^^ b.words i⟩

def sveStoreExtendMem (z : ZReg) (mem : Memory) (addr : UInt64) (pred : PReg)
    (srcBits bits vl : Nat) : Memory :=
  let srcBytes := srcBits / 8
  let destBytes := bits / 8
  let lanes := vl / bits
  let mask := laneMaskN srcBits
  let rec go : Nat → Nat → Memory → Memory
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred destBytes i then
          let v := z.getLane bits i &&& mask
          let a := addr + UInt64.ofNat (i * srcBytes)
          go fuel (i + 1) (writeLeAux acc a v srcBytes 0)
        else go fuel (i + 1) acc
  go lanes 0 mem

def sveLoadExtendZ (mem : Memory) (addr : UInt64) (pred : PReg)
    (srcBits bits vl : Nat) (signed : Bool) : ZReg :=
  let srcBytes := srcBits / 8
  let destBytes := bits / 8
  let lanes := vl / bits
  let mask := laneMaskN bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred destBytes i then
          let raw := readLeAux mem (addr + UInt64.ofNat (i * srcBytes)) srcBytes 0
          let v := if signed then signExtendN raw srcBits else raw &&& mask
          go fuel (i + 1) (acc.setLane bits i (v &&& mask))
        else go fuel (i + 1) acc
  go lanes 0 ZReg.zero

def clearPredLaneBits (p : PReg) (eb idx : Nat) : PReg :=
  let rec go : Nat → PReg → PReg
    | 0, acc => acc
    | n + 1, acc =>
        go n (acc.bitAndNot (PReg.zero.setBit (idx * eb + n)))
  go eb p

/-- Execute LDFF1/LDNF1 with read-range fault detection and FFR updates.
    Returns `none` only for an unsuppressed first-active fault in LDFF1. -/
def sveFaultLoadZ (s : State) (nonFault signed : Bool)
    (srcBits bits vl : Nat) (pred : PReg) (base : UInt64) :
    Option (ZReg × PReg) :=
  let srcBytes := srcBits / 8
  let destBytes := bits / 8
  let lanes := vl / bits
  let mask := laneMaskN bits
  let rec go : Nat → Nat → ZReg → PReg → Bool → Bool → Option (ZReg × PReg)
    | 0, _, zacc, ffr, _, _ => some (zacc, ffr)
    | fuel + 1, i, zacc, ffr, firstPending, faulted =>
        let active := svePredLane pred destBytes i
        let addr := base + UInt64.ofNat (i * srcBytes)
        if active then
          let readable := s.memReadable addr srcBytes
          if !readable && firstPending then none
          else
            let faulted' := faulted || !readable
            let ffr' := if faulted' then clearPredLaneBits ffr destBytes i else ffr
            let zacc' :=
              if faulted' then zacc
              else
                let raw := readLeAux s.mem addr srcBytes 0
                let v := if signed then signExtendN raw srcBits else raw &&& mask
                zacc.setLane bits i (v &&& mask)
            go fuel (i + 1) zacc' ffr' false faulted'
        else
          let ffr' := if faulted then clearPredLaneBits ffr destBytes i else ffr
          go fuel (i + 1) zacc ffr' firstPending faulted
  go lanes 0 ZReg.zero s.sve.ffr (not nonFault) false

def sveFpDupImmZ (predicated : Bool) (bits vl : Nat) (pred : PReg)
    (zd : ZReg) (imm8 : UInt32) : ZReg :=
  let v : UInt64 :=
    if bits == 16 then (fpImmBits16 imm8).toUInt64
    else if bits == 32 then (fpImmBits32 imm8).toUInt64
    else fpImmBits64 imm8
  let eb := bits / 8
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if !predicated || pred.getBit (i * eb) then
          go fuel (i + 1) (acc.setLane bits i v)
        else go fuel (i + 1) acc
  go lanes 0 (if predicated then zd else ZReg.zero)

def sveAdclZ (subtract top : Bool) (bits vl : Nat)
    (zda zn zm : ZReg) : ZReg :=
  if bits == 32 then
    let pairs := vl / 64
    let rec go : Nat → Nat → ZReg → ZReg
      | 0, _, acc => acc
      | fuel + 1, k, acc =>
          let i0 := 2 * k
          let i1 := i0 + 1
          let a := zda.getLane 32 i0
          let b := zn.getLane 32 (i0 + if top then 1 else 0)
          let c := (zm.getLane 32 i1) &&& 1
          let e2 := if subtract then (b ^^^ 0xFFFFFFFF) &&& 0xFFFFFFFF else b
          let sum := c + a + e2
          let acc := acc.setLane 32 i0 (sum &&& 0xFFFFFFFF)
          let acc := acc.setLane 32 i1 ((sum >>> 32) &&& 0xFFFFFFFF)
          go fuel (k + 1) acc
    go pairs 0 ZReg.zero
  else
    let pairs := vl / 128
    let rec go64 : Nat → Nat → ZReg → ZReg
      | 0, _, acc => acc
      | fuel + 1, k, acc =>
          let i0 := 2 * k
          let i1 := i0 + 1
          let a := zda.getLane 64 i0
          let b := zn.getLane 64 (i0 + if top then 1 else 0)
          let c := (zm.getLane 64 i1) &&& 1
          let e2 := if subtract then ~~~b else b
          let lo1 := a + e2
          let carryA : UInt64 := if lo1 < a then 1 else 0
          let lo2 := lo1 + c
          let carryB : UInt64 := if lo2 < lo1 then 1 else 0
          let acc := acc.setLane 64 i0 lo2
          let acc := acc.setLane 64 i1 (carryA + carryB)
          go64 fuel (k + 1) acc
    go64 pairs 0 ZReg.zero

def sveLoadReplicateQuadZ (mem : Memory) (addr : UInt64) (pred : PReg)
    (bits vl : Nat) : ZReg :=
  let lo := readLeAux mem addr 8 0
  let hi := readLeAux mem (addr + 8) 8 0
  let eb := bits / 8
  let perBlock := 16 / eb
  let blocks := vl / 128
  let mask := laneMaskN bits
  let rec goBlock : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, b, acc =>
        let rec goLane : Nat → Nat → ZReg → ZReg
          | 0, _, a => a
          | f + 1, j, a =>
              let bitOff := j * bits
              let word := if bitOff < 64 then lo else hi
              let raw := (word >>> UInt64.ofNat (bitOff % 64)) &&& mask
              let v := if svePredLane pred eb j then raw else 0
              goLane f (j + 1) (a.setLane bits (b * perBlock + j) v)
        goBlock fuel (b + 1) (goLane perBlock 0 acc)
  goBlock blocks 0 ZReg.zero

def sveLoadReplicateOctaZ (mem : Memory) (addr : UInt64) (pred : PReg)
    (bits vl : Nat) : ZReg :=
  if vl < 256 then ZReg.zero else
  let eb := bits / 8
  let perBlock := 256 / bits
  let lanes := vl / bits
  let liveLanes := (vl / 256) * perBlock
  let mask := laneMaskN bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let v :=
          if i >= liveLanes then 0
          else
            let j := i % perBlock
            let raw := readLeAux mem (addr + UInt64.ofNat (j * eb)) eb 0
            if svePredLane pred eb j then raw &&& mask else 0
        go fuel (i + 1) (acc.setLane bits i v)
  go lanes 0 ZReg.zero

def sveLoadReplicateExtZ (mem : Memory) (addr : UInt64) (pred : PReg)
    (srcBits bits vl : Nat) (signed : Bool) : ZReg :=
  let srcBytes := srcBits / 8
  let destBytes := bits / 8
  let lanes := vl / bits
  let mask := laneMaskN bits
  let raw := readLeAux mem addr srcBytes 0
  let v := if signed then signExtendN raw srcBits else raw &&& mask
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred destBytes i then
          go fuel (i + 1) (acc.setLane bits i (v &&& mask))
        else go fuel (i + 1) acc
  go lanes 0 ZReg.zero

def sveLoadReplicateZ (mem : Memory) (addr : UInt64) (pred : PReg)
    (bits vl : Nat) : ZReg :=
  let eb := bits / 8
  let lanes := vl / bits
  let v := readLeAux mem addr eb 0
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          go fuel (i + 1) (acc.setLane bits i v)
        else go fuel (i + 1) acc
  go lanes 0 ZReg.zero

def sveLoadContigZ (mem : Memory) (addr : UInt64) (pred : PReg)
    (bits vl : Nat) : ZReg :=
  let eb := bits / 8
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let v := readLeAux mem (addr + UInt64.ofNat (i * eb)) eb 0
          go fuel (i + 1) (acc.setLane bits i v)
        else go fuel (i + 1) acc
  go lanes 0 ZReg.zero

def sveContigMultiLoadRegZ (mem : Memory) (addr : UInt64) (pred : PReg)
    (bits nreg vl r : Nat) : ZReg :=
  let eb := bits / 8
  let lanes := vl / bits
  let mask := laneMaskN bits
  let rec go : Nat → Nat → UInt64 → ZReg → ZReg
    | 0, _, _, acc => acc
    | fuel + 1, i, cur, acc =>
        let nextCur := cur + UInt64.ofNat (nreg * eb)
        if svePredLane pred eb i then
          let v := readLeAux mem (cur + UInt64.ofNat (r * eb)) eb 0
          go fuel (i + 1) nextCur (acc.setLane bits i (v &&& mask))
        else go fuel (i + 1) nextCur acc
  go lanes 0 addr ZReg.zero

def sveContigMultiStoreMem (z : ZReg) (mem : Memory) (addr : UInt64) (pred : PReg)
    (bits nreg vl r : Nat) : Memory :=
  let eb := bits / 8
  let lanes := vl / bits
  let rec go : Nat → Nat → UInt64 → Memory → Memory
    | 0, _, _, acc => acc
    | fuel + 1, i, cur, acc =>
        let nextCur := cur + UInt64.ofNat (nreg * eb)
        if svePredLane pred eb i then
          let v := z.getLane bits i
          go fuel (i + 1) nextCur
            (writeLeAux acc (cur + UInt64.ofNat (r * eb)) v eb 0)
        else go fuel (i + 1) nextCur acc
  go lanes 0 addr mem

def sveContigMultiLoadState (mem : Memory) (addr : UInt64) (pred : PReg)
    (bits nreg vl zt : Nat) (st : SveState) : SveState :=
  let rec go : Nat → Nat → SveState → SveState
    | 0, _, acc => acc
    | fuel + 1, r, acc =>
        let z := sveContigMultiLoadRegZ mem addr pred bits nreg vl r
        go fuel (r + 1) (acc.setZ (x (zt + r)) z)
  go nreg 0 st

def sveContigMultiStoreState (st : SveState) (mem : Memory) (addr : UInt64)
    (pred : PReg) (bits nreg vl zt : Nat) : Memory :=
  let rec go : Nat → Nat → Memory → Memory
    | 0, _, acc => acc
    | fuel + 1, r, acc =>
        let z := st.getZ (x (zt + r))
        go fuel (r + 1) (sveContigMultiStoreMem z acc addr pred bits nreg vl r)
  go nreg 0 mem

def sveStoreContigMem (z : ZReg) (mem : Memory) (addr : UInt64) (pred : PReg)
    (bits vl : Nat) : Memory :=
  let eb := bits / 8
  let lanes := vl / bits
  let rec go : Nat → Nat → Memory → Memory
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let v := z.getLane bits i
          let a := addr + UInt64.ofNat (i * eb)
          go fuel (i + 1) (writeLeAux acc a v eb 0)
        else go fuel (i + 1) acc
  go lanes 0 mem

def svePredBinZ (bits vl : Nat) (op : SvePredBinKind)
    (pred : PReg) (zd zm : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let a := zd.getLane bits i
          let b := zm.getLane bits i
          let r :=
            match op with
            | .add => (a + b) &&& mask
            | .sub => (a - b) &&& mask
            | .and => (a &&& b) &&& mask
            | .orr => (a ||| b) &&& mask
            | .eor => (a ^^^ b) &&& mask
            | .smax =>
                if laneSignedN a bits >= laneSignedN b bits then a &&& mask else b &&& mask
            | .smin =>
                if laneSignedN a bits <= laneSignedN b bits then a &&& mask else b &&& mask
            | .umax => if (a &&& mask) >= (b &&& mask) then a &&& mask else b &&& mask
            | .umin => if (a &&& mask) <= (b &&& mask) then a &&& mask else b &&& mask
          go fuel (i + 1) (acc.setLane bits i r)
        else go fuel (i + 1) acc
  go lanes 0 zd

def sveImmArithZ (isSub shift8 : Bool) (bits vl : Nat) (imm8 : UInt32)
    (z : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let imm := ((imm8 &&& 0xFF).toUInt64) <<< UInt64.ofNat (if shift8 then 8 else 0)
  let immMasked := imm &&& mask
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let a := z.getLane bits i
        let r := if isSub then (a - immMasked) &&& mask
                 else (a + immMasked) &&& mask
        go fuel (i + 1) (acc.setLane bits i r)
  go lanes 0 ZReg.zero

def svePredSubrZ (bits vl : Nat) (pred : PReg)
    (zd zm : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let a := zd.getLane bits i
          let b := zm.getLane bits i
          go fuel (i + 1) (acc.setLane bits i ((b - a) &&& mask))
        else go fuel (i + 1) acc
  go lanes 0 zd

def sveImmSubrZ (shift8 : Bool) (bits vl : Nat) (imm8 : UInt32)
    (zd : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let imm := ((imm8 &&& 0xFF).toUInt64) <<< UInt64.ofNat (if shift8 then 8 else 0)
  let immMasked := imm &&& mask
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let a := zd.getLane bits i
        go fuel (i + 1) (acc.setLane bits i ((immMasked - a) &&& mask))
  go lanes 0 zd

def sveSatSubrZ (unsigned : Bool) (bits vl : Nat) (pred : PReg)
    (zd zm : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let r : UInt64 :=
            if unsigned then
              let a := (zd.getLane bits i &&& mask).toNat
              let b := (zm.getLane bits i &&& mask).toNat
              UInt64.ofNat (if b >= a then b - a else 0) &&& mask
            else
              let a := laneSignedN (zd.getLane bits i) bits
              let b := laneSignedN (zm.getLane bits i) bits
              signedLaneToBits (clampSignedLane (b - a) bits) bits &&& mask
          go fuel (i + 1) (acc.setLane bits i r)
        else go fuel (i + 1) acc
  go lanes 0 zd

def sveDupImmZ (vl : Nat) (imm : UInt64) : ZReg :=
  let words := vl / 64
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc => go fuel (i + 1) (acc.setWord i imm)
  go words 0 ZReg.zero

def sveDupMZ (vl : Nat) (n immr imms : UInt32) : Option ZReg :=
  match bitMaskImm? (n &&& 1) immr imms with
  | none => none
  | some imm => some (sveDupImmZ vl imm)

def svePopcountLaneAux (a : UInt64) : Nat → UInt64
  | 0 => 0
  | n + 1 => svePopcountLaneAux (a >>> 1) n + (a &&& 1)

def svePopcountLane (a : UInt64) (bits : Nat) : UInt64 :=
  svePopcountLaneAux a bits

def sveClzLane (a : UInt64) (bits : Nat) : UInt64 :=
  let mask := laneMaskN bits
  let v := a &&& mask
  if v == 0 then UInt64.ofNat bits
  else clz64 (v <<< UInt64.ofNat (64 - bits))

def sveClsLane (a : UInt64) (bits : Nat) : UInt64 :=
  let mask := laneMaskN bits
  let v := a &&& mask
  let y :=
    if ((v >>> UInt64.ofNat (bits - 1)) &&& 1) != 0 then ~~~v &&& mask else v
  if y == 0 then UInt64.ofNat (bits - 1)
  else sveClzLane y bits - 1

def sveRbitLane (a : UInt64) (bits : Nat) : UInt64 :=
  let mask := laneMaskN bits
  rbit64 ((a &&& mask) <<< UInt64.ofNat (64 - bits)) &&& mask

def sveExtendZ (unsigned : Bool) (srcBits bits vl : Nat) (pred : PReg)
    (zd zn : ZReg) : ZReg :=
  let lanes := vl / bits
  let srcMask := laneMaskN srcBits
  let eb := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let x := zn.getLane bits i &&& srcMask
          let r : UInt64 := if unsigned then x else signExtendN x srcBits
          go fuel (i + 1) (acc.setLane bits i r)
        else go fuel (i + 1) acc
  go lanes 0 zd

def sveUnaryIntZ (op : SveUnaryKind) (bits vl : Nat) (pred : PReg)
    (zd zn : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let a := zn.getLane bits i &&& mask
          let r : UInt64 :=
            match op with
            | .sabs =>
                let sa := laneSignedN a bits
                if sa < 0 then signedLaneToBits (-sa) bits &&& mask else a
            | .sneg => (0 - a) &&& mask
            | .scls => sveClsLane a bits
            | .sclz => sveClzLane a bits
            | .scnt => svePopcountLane a bits
            | .snot => (~~~a) &&& mask
            | .srbit => sveRbitLane a bits
          go fuel (i + 1) (acc.setLane bits i r)
        else go fuel (i + 1) acc
  go lanes 0 zd

def sveFpUnaryZ (bits vl : Nat) (op : VecFpUnaryKind) (pred : PReg)
    (zd zn : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let eb := bits / 8
  let size : VecSize :=
    if bits == 16 then .h8 else if bits == 32 then .s4 else .d2
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let a := zn.getLane bits i &&& mask
          let r := (vecFpUnaryLane size op a) &&& mask
          go fuel (i + 1) (acc.setLane bits i r)
        else go fuel (i + 1) acc
  go lanes 0 zd

def flogbLane (bits : Nat) (x : UInt64) : UInt64 :=
  let mask := laneMaskN bits
  let x := x &&& mask
  let expBits : Nat := if bits == 16 then 5 else if bits == 32 then 8 else 11
  let fracBits : Nat := bits - 1 - expBits
  let bias : Nat := ((1 : Nat) <<< (expBits - 1)) - 1
  let signBit : UInt64 := (1 : UInt64) <<< UInt64.ofNat (bits - 1)
  let expMask : UInt64 := ((1 : UInt64) <<< UInt64.ofNat expBits) - 1
  let fracMask : UInt64 := ((1 : UInt64) <<< UInt64.ofNat fracBits) - 1
  let sign := x &&& signBit
  let exp := (x >>> UInt64.ofNat fracBits) &&& expMask
  let frac := x &&& fracMask
  let quietBit : UInt64 := (1 : UInt64) <<< UInt64.ofNat (fracBits - 1)
  let posInf : UInt64 := expMask <<< UInt64.ofNat fracBits
  let negInf : UInt64 := signBit ||| posInf
  if exp == expMask then
    if frac == 0 then posInf else posInf ||| quietBit
  else if exp == 0 then
    if frac == 0 then negInf
    else
      let k : Nat := 63 - (clz64 frac).toNat
      let e : Int := (k : Int) - (fracBits : Int) - (bias : Int) + 1
      if bits == 16 then
        (f32ToFp16Bits (bitsFloat32 (Float.toFloat32 (Float.ofInt e)))).toUInt64
      else if bits == 32 then
        (bitsFloat32 (Float.toFloat32 (Float.ofInt e))).toUInt64
      else
        bitsFloat (Float.ofInt e)
  else
    let e : Int := (exp.toNat : Int) - (bias : Int)
    if bits == 16 then
      (f32ToFp16Bits (bitsFloat32 (Float.toFloat32 (Float.ofInt e)))).toUInt64
    else if bits == 32 then
      (bitsFloat32 (Float.toFloat32 (Float.ofInt e))).toUInt64
    else
      bitsFloat (Float.ofInt e)

def sveFlogbZ (bits vl : Nat) (pred : PReg) (zd zn : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let a := zn.getLane bits i &&& mask
          let r := flogbLane bits a &&& mask
          go fuel (i + 1) (acc.setLane bits i r)
        else go fuel (i + 1) acc
  go lanes 0 zd

def fscaleLane (bits : Nat) (x : UInt64) (scaleBits : UInt64) : UInt64 :=
  let mask := laneMaskN bits
  let x := x &&& mask
  let scaleBits := scaleBits &&& mask
  let expBits : Nat := if bits == 16 then 5 else if bits == 32 then 8 else 11
  let fracBits : Nat := bits - 1 - expBits
  let bias : Nat := ((1 : Nat) <<< (expBits - 1)) - 1
  let signBit : UInt64 := (1 : UInt64) <<< UInt64.ofNat (bits - 1)
  let expMask : UInt64 := ((1 : UInt64) <<< UInt64.ofNat expBits) - 1
  let fracMask : UInt64 := ((1 : UInt64) <<< UInt64.ofNat fracBits) - 1
  let sign := x &&& signBit
  let exp := (x >>> UInt64.ofNat fracBits) &&& expMask
  let frac := x &&& fracMask
  let quietBit : UInt64 := (1 : UInt64) <<< UInt64.ofNat (fracBits - 1)
  let posInf : UInt64 := expMask <<< UInt64.ofNat fracBits
  if exp == expMask then
    if frac == 0 then x else x ||| quietBit
  else if exp == 0 && frac == 0 then x
  else
    let scale : Int := laneSignedN scaleBits bits
    let mRaw : UInt64 :=
      if exp == 0 then frac else ((1 : UInt64) <<< UInt64.ofNat fracBits) ||| frac
    let unitExp : Int :=
      ((if exp == 0 then 1 else exp.toNat) : Int) - (bias : Int) - (fracBits : Int)
    let k : Nat := 63 - (clz64 mRaw).toNat
    let ev : Int := (k : Int) + unitExp + scale
    if ev > (bias : Int) then
      sign ||| posInf
    else if ev >= 1 - (bias : Int) then
      let sig : UInt64 := mRaw <<< UInt64.ofNat (fracBits - k)
      let expField : UInt64 := UInt64.ofNat ((ev + (bias : Int)).toNat)
      sign ||| (expField <<< UInt64.ofNat fracBits) ||| (sig &&& fracMask)
    else
      let minNorm : Int := 1 - (bias : Int)
      let shift : Int := unitExp + scale + (fracBits : Int) - minNorm
      let q : Nat :=
        if shift >= 0 then
          (mRaw <<< UInt64.ofNat shift.toNat).toNat
        else
          let k2 : Nat := (-shift).toNat
          if k2 == 0 then mRaw.toNat
          else if k2 >= 64 then 0
          else
            let q0 : Nat := (mRaw >>> UInt64.ofNat k2).toNat
            let rem : Nat := (mRaw &&& (((1 : UInt64) <<< UInt64.ofNat k2) - 1)).toNat
            let half : Nat := (1 : Nat) <<< (k2 - 1)
            if rem > half || (rem == half && q0 % 2 == 1) then q0 + 1 else q0
      if q >= ((1 : Nat) <<< fracBits) then
        sign ||| ((1 : UInt64) <<< UInt64.ofNat fracBits)
      else
        sign ||| UInt64.ofNat q

def sveVecSizeOfBits (bits : Nat) : VecSize :=
  if bits == 16 then .h8 else if bits == 32 then .s4 else .d2

def fpLaneIsNaN (bits : Nat) (x : UInt64) : Bool :=
  let expBits : Nat := if bits == 16 then 5 else if bits == 32 then 8 else 11
  let fracBits : Nat := bits - 1 - expBits
  let expMask : UInt64 := ((1 : UInt64) <<< UInt64.ofNat expBits) - 1
  let fracMask : UInt64 := ((1 : UInt64) <<< UInt64.ofNat fracBits) - 1
  let exp := (x >>> UInt64.ofNat fracBits) &&& expMask
  let frac := x &&& fracMask
  exp == expMask && frac != 0

def ftsmulLane (bits : Nat) (x y : UInt64) : UInt64 :=
  let mask := laneMaskN bits
  let signBit : UInt64 := (1 : UInt64) <<< UInt64.ofNat (bits - 1)
  let r := (vecFpBinLane (sveVecSizeOfBits bits) .fmul (x &&& mask) (x &&& mask)) &&& mask
  if fpLaneIsNaN bits r then r
  else
    let rc := r &&& ~~~signBit
    if (y &&& 1) != 0 then rc ||| signBit else rc

def ftsselLane (bits : Nat) (x y : UInt64) : UInt64 :=
  let mask := laneMaskN bits
  let signBit : UInt64 := (1 : UInt64) <<< UInt64.ofNat (bits - 1)
  let one : UInt64 :=
    if bits == 16 then 0x3C00 else if bits == 32 then 0x3F800000
    else 0x3FF0000000000000
  if (y &&& 1) != 0 then
    let s := if (y &&& 2) != 0 then signBit else 0
    one ||| s
  else if (y &&& 2) != 0 then (x ^^^ signBit) &&& mask
  else x &&& mask

def ftmadCoeff (bits : Nat) (idx : Nat) : UInt64 :=
  if bits == 16 then
    match idx with
    | 0 => 0x3C00
    | 1 => 0xB155
    | 2 => 0x2030
    | 3 => 0x0000
    | 4 => 0x0000
    | 5 => 0x0000
    | 6 => 0x0000
    | 7 => 0x0000
    | 8 => 0x3C00
    | 9 => 0xB800
    | 10 => 0x293A
    | _ => 0x0000
  else if bits == 32 then
    match idx with
    | 0 => 0x3F800000
    | 1 => 0xBE2AAAAB
    | 2 => 0x3C088886
    | 3 => 0xB95008B9
    | 4 => 0x36369D6D
    | 5 => 0x00000000
    | 6 => 0x00000000
    | 7 => 0x00000000
    | 8 => 0x3F800000
    | 9 => 0xBF000000
    | 10 => 0x3D2AAAA6
    | 11 => 0xBAB60705
    | 12 => 0x37CD37CC
    | _ => 0x00000000
  else
    match idx with
    | 0 => 0x3FF0000000000000
    | 1 => 0xBFC5555555555543
    | 2 => 0x3F8111111110F30C
    | 3 => 0xBF2A01A019B92FC6
    | 4 => 0x3EC71DE351F3D22B
    | 5 => 0xBE5AE5E2B60F7B91
    | 6 => 0x3DE5D8408868552F
    | 7 => 0x0000000000000000
    | 8 => 0x3FF0000000000000
    | 9 => 0xBFE0000000000000
    | 10 => 0x3FA5555555555536
    | 11 => 0xBF56C16C16C13A0B
    | 12 => 0x3EFA01A019B1E8D8
    | 13 => 0xBE927E4F7282F468
    | 14 => 0x3E21EE96D2641B13
    | 15 => 0xBDA8F76380FBB401
    | _ => 0x0000000000000000

def ftmadLane (bits imm : Nat) (x y : UInt64) : UInt64 :=
  let mask := laneMaskN bits
  let signBit : UInt64 := (1 : UInt64) <<< UInt64.ofNat (bits - 1)
  let idx : Nat := imm + (if (y &&& signBit) != 0 then 8 else 0)
  let coeff := ftmadCoeff bits idx
  let absY := y &&& ~~~signBit &&& mask
  vecFpFmaLane (sveVecSizeOfBits bits) coeff (x &&& mask) absY &&& mask

def sveFtsmulZ (bits vl : Nat) (zn zm : ZReg) : ZReg :=
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        go fuel (i + 1)
          (acc.setLane bits i (ftsmulLane bits (zn.getLane bits i) (zm.getLane bits i)))
  go lanes 0 ZReg.zero

def sveFtsselZ (bits vl : Nat) (zn zm : ZReg) : ZReg :=
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        go fuel (i + 1)
          (acc.setLane bits i (ftsselLane bits (zn.getLane bits i) (zm.getLane bits i)))
  go lanes 0 ZReg.zero

def sveFtmadZ (bits imm vl : Nat) (zdn zm : ZReg) : ZReg :=
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let r := ftmadLane bits imm (acc.getLane bits i) (zm.getLane bits i)
        go fuel (i + 1) (acc.setLane bits i r)
  go lanes 0 zdn

def bfscaleLane (x scaleBits : UInt64) : UInt64 :=
  let x := x &&& (0xFFFF : UInt64)
  let scaleBits := scaleBits &&& (0xFFFF : UInt64)
  let sign := x &&& (0x8000 : UInt64)
  let exp := (x >>> 7) &&& (0xFF : UInt64)
  let frac := x &&& (0x7F : UInt64)
  let scale : Int := laneSignedN scaleBits 16
  if exp == 0xFF then
    if frac == 0 then x else x ||| (0x40 : UInt64)
  else if exp == 0 && frac == 0 then x
  else
    let mRaw : UInt64 :=
      if exp == 0 then frac else (0x80 : UInt64) ||| frac
    let unitExp : Int :=
      ((if exp == 0 then 1 else exp.toNat) : Int) - 127 - 7
    let k : Nat := 63 - (clz64 mRaw).toNat
    let ev : Int := (k : Int) + unitExp + scale
    if ev > 127 then sign ||| (0x7F80 : UInt64)
    else if ev >= -126 then
      let sig : UInt64 := mRaw <<< UInt64.ofNat (7 - k)
      let expField : UInt64 := UInt64.ofNat ((ev + 127).toNat)
      sign ||| (expField <<< 7) ||| (sig &&& (0x7F : UInt64))
    else
      let shift : Int := unitExp + scale + 133
      let q : Nat :=
        if shift >= 0 then (mRaw <<< UInt64.ofNat shift.toNat).toNat
        else
          let k2 : Nat := (-shift).toNat
          if k2 == 0 then mRaw.toNat
          else if k2 >= 64 then 0
          else
            let q0 : Nat := (mRaw >>> UInt64.ofNat k2).toNat
            let rem : Nat := (mRaw &&& (((1 : UInt64) <<< UInt64.ofNat k2) - 1)).toNat
            let half : Nat := (1 : Nat) <<< (k2 - 1)
            if rem > half || (rem == half && q0 % 2 == 1) then q0 + 1 else q0
      if q >= 128 then sign ||| (0x0080 : UInt64)
      else sign ||| UInt64.ofNat q

def sveBfscaleZ (vl : Nat) (pred : PReg) (zd zm : ZReg) : ZReg :=
  let lanes := vl / 16
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred 2 i then
          let r := bfscaleLane (acc.getLane 16 i) (zm.getLane 16 i)
          go fuel (i + 1) (acc.setLane 16 i r)
        else go fuel (i + 1) acc
  go lanes 0 zd

def sveFscaleZ (bits vl : Nat) (pred : PReg) (zd zm : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let a := acc.getLane bits i
          let s := zm.getLane bits i
          go fuel (i + 1) (acc.setLane bits i (fscaleLane bits a s &&& mask))
        else go fuel (i + 1) acc
  go lanes 0 zd

def sveFrecpxZ (bits vl : Nat) (pred : PReg) (zd zn : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let a := zn.getLane bits i &&& mask
          let r := frecpxBits bits a &&& mask
          go fuel (i + 1) (acc.setLane bits i r)
        else go fuel (i + 1) acc
  go lanes 0 zd

/-- SVE unpredicated FRECPE/FRSQRTE over all VL lanes, sharing the
    FPCR.AH/FEAT_AFP and FEAT_RPRES behavior with AdvSIMD. -/
def sveFrecpZ (isSqrt : Bool) (bits vl : Nat) (altfp rpres : Bool)
    (zn : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let fn : UInt64 → UInt64 :=
    if bits == 64 then
      if altfp then
        if isSqrt then fp64RsqrtEstimateAlt else fp64RecipEstimateAlt
      else
        if isSqrt then fp64RsqrtEstimate else fp64RecipEstimate
    else if bits == 32 then
      if altfp then
        if isSqrt then fp32RsqrtEstimateAlt rpres else fp32RecipEstimateAlt rpres
      else
        if isSqrt then fp32RsqrtEstimate else fp32RecipEstimate
    else
      if isSqrt then fp16RsqrtEstimate else fp16RecipEstimate
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let a := zn.getLane bits i
        let r := fn a &&& mask
        go fuel (i + 1) (acc.setLane bits i r)
  go lanes 0 ZReg.zero

def sveFpRintZ (bits vl : Nat) (mode : FRintSKind) (pred : PReg)
    (zd zn : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let eb := bits / 8
  let size : VecSize :=
    if bits == 16 then .h8 else if bits == 32 then .s4 else .d2
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let a := zn.getLane bits i &&& mask
          let r := (vecFpRintLane size mode a) &&& mask
          go fuel (i + 1) (acc.setLane bits i r)
        else go fuel (i + 1) acc
  go lanes 0 zd

def sveFpCvtZ (bits vl : Nat) (kind : VecFpCvtKind) (pred : PReg)
    (zd zn : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let eb := bits / 8
  let size : VecSize :=
    if bits == 16 then .h8 else if bits == 32 then .s4 else .d2
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let a := zn.getLane bits i &&& mask
          let r := (vecFpCvtLane size kind a) &&& mask
          go fuel (i + 1) (acc.setLane bits i r)
        else go fuel (i + 1) acc
  go lanes 0 zd

def sveMovPredImmZ (bits vl : Nat) (imm8 : UInt32) (shift8 : Bool)
    (pred : PReg) (zd : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let raw := sextBits (imm8 &&& 0xFF) 8
  let value := if shift8 then raw * 256 else raw
  let v := signedLaneToBits value bits &&& mask
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          go fuel (i + 1) (acc.setLane bits i v)
        else go fuel (i + 1) acc
  go lanes 0 zd

def sveMovPredGprZ (bits vl : Nat) (pred : PReg) (zd : ZReg)
    (value : UInt64) : ZReg :=
  let mask := laneMaskN bits
  let v := value &&& mask
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          go fuel (i + 1) (acc.setLane bits i v)
        else go fuel (i + 1) acc
  go lanes 0 zd

def sveGatherOffset (raw : UInt64) (bits : Nat) (signedIdx scaled : Bool) : Int :=
  let off : Int :=
    if bits == 32 then
      if signedIdx then laneSignedN raw 32
      else ((raw &&& 0xFFFFFFFF).toNat : Int)
    else (raw &&& 0xFFFFFFFFFFFFFFFF).toNat
  if scaled then off * Int.ofNat (bits / 8) else off

def sveGatherZ (mem : Memory) (base : UInt64) (idx : ZReg) (pred : PReg)
    (bits vl : Nat) (signedIdx scaled : Bool) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let raw := idx.getLane bits i
          let off := sveGatherOffset raw bits signedIdx scaled
          let addr := base + UInt64.ofInt off
          let v := readLeAux mem addr eb 0 &&& mask
          go fuel (i + 1) (acc.setLane bits i v)
        else go fuel (i + 1) acc
  go lanes 0 ZReg.zero

def sveScatterMem (mem : Memory) (base : UInt64) (idx : ZReg) (pred : PReg)
    (bits vl : Nat) (signedIdx scaled : Bool) (z : ZReg) : Memory :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → Memory → Memory
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let raw := idx.getLane bits i
          let off := sveGatherOffset raw bits signedIdx scaled
          let addr := base + UInt64.ofInt off
          let v := z.getLane bits i &&& mask
          go fuel (i + 1) (writeLeAux acc addr v eb 0)
        else go fuel (i + 1) acc
  go lanes 0 mem

def sveLast (isAfter : Bool) (bits vl : Nat) (pred : PReg) (zn : ZReg) : UInt64 :=
  let lanes := vl / bits
  let eb := bits / 8
  let rec findLast : Nat → Nat → Option Nat → Option Nat
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        findLast fuel (i + 1) (if svePredLane pred eb i then some i else acc)
  if lanes == 0 then 0
  else
    let lastIdx :=
      match findLast lanes 0 none with
      | some i => i
      | none => lanes - 1
    let idx := if isAfter then (lastIdx + 1) % lanes else lastIdx
    zn.getLane bits idx

def sveBitReduce (kind : SveLogicKind) (bits vl : Nat) (pred : PReg)
    (zn : ZReg) : UInt64 :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → Option UInt64 → UInt64
    | 0, _, acc =>
        match acc with
        | some v => v &&& mask
        | none => if kind == .and then mask else 0
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let v := zn.getLane bits i &&& mask
          match acc with
          | none => go fuel (i + 1) (some v)
          | some a =>
              let r :=
                match kind with
                | .and => a &&& v
                | .orr => a ||| v
                | .eor => a ^^^ v
              go fuel (i + 1) (some r)
        else go fuel (i + 1) acc
  go lanes 0 none

def sveFpAddAcc (bits vl : Nat) (acc : UInt64) (pred : PReg)
    (zm : ZReg) : UInt64 :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let eb := bits / 8
  let size : VecSize :=
    if bits == 16 then .h8 else if bits == 32 then .s4 else .d2
  let rec go : Nat → Nat → UInt64 → UInt64
    | 0, _, a => a &&& mask
    | fuel + 1, i, a =>
        if svePredLane pred eb i then
          let v := zm.getLane bits i &&& mask
          go fuel (i + 1) ((vecFpBinLane size .fadd a v) &&& mask)
        else go fuel (i + 1) a
  go lanes 0 (acc &&& mask)

def sveIntReduce (signed isMax : Bool) (bits vl : Nat) (pred : PReg)
    (zn : ZReg) : UInt64 :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → Option UInt64 → UInt64
    | 0, _, acc => match acc with | some v => v &&& mask | none => 0
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let v := zn.getLane bits i &&& mask
          match acc with
          | none => go fuel (i + 1) (some v)
          | some a =>
              let better :=
                if signed then
                  if isMax then laneSignedN v bits > laneSignedN a bits
                  else laneSignedN v bits < laneSignedN a bits
                else
                  if isMax then v > a else v < a
              go fuel (i + 1) (some (if better then v else a))
        else go fuel (i + 1) acc
  go lanes 0 none

def sveFpReduce (op : VecFpBinKind) (bits vl : Nat) (pred : PReg) (zn : ZReg) : UInt64 :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let eb := bits / 8
  let size : VecSize :=
    if bits == 16 then .h8 else if bits == 32 then .s4 else .d2
  let rec go : Nat → Nat → Option UInt64 → UInt64
    | 0, _, acc => match acc with | some v => v | none => 0
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let v := zn.getLane bits i &&& mask
          match acc with
          | none => go fuel (i + 1) (some v)
          | some a => go fuel (i + 1) (some ((vecFpBinLane size op a v) &&& mask))
        else go fuel (i + 1) acc
  go lanes 0 none

def sveQvIsFloat : SveQvKind → Bool
  | .fadd | .fmax | .fmin | .fmaxnm | .fminnm => true
  | _ => false

def sveQvInit (kind : SveQvKind) (bits : Nat) : UInt64 :=
  match kind with
  | .bitAnd => laneMaskN bits
  | .smax => (1 : UInt64) <<< UInt64.ofNat (bits - 1)
  | .smin => laneMaskN bits >>> 1
  | .umin => laneMaskN bits
  | _ => 0

def sveQvStep (kind : SveQvKind) (bits : Nat) (acc v : UInt64) : UInt64 :=
  let mask := laneMaskN bits
  let v := v &&& mask
  let acc := acc &&& mask
  match kind with
  | .add => (acc + v) &&& mask
  | .bitAnd => acc &&& v
  | .bitOr => acc ||| v
  | .bitEor => acc ^^^ v
  | .smax =>
      if laneSignedN v bits > laneSignedN acc bits then v else acc
  | .smin =>
      if laneSignedN v bits < laneSignedN acc bits then v else acc
  | .umax => if v > acc then v else acc
  | .umin => if v < acc then v else acc
  | _ => acc

def sveQvFoldSegs (kind : SveQvKind) (bits e segments : Nat)
    (pred : PReg) (zn : ZReg) : UInt64 :=
  let elemsPerSeg := 128 / bits
  let eb := bits / 8
  let rec go (s fuel : Nat) (acc : UInt64) : UInt64 :=
    match fuel with
    | 0 => acc &&& laneMaskN bits
    | f + 1 =>
        let idx := s * elemsPerSeg + e
        let acc' :=
          if svePredLane pred eb idx then
            sveQvStep kind bits acc (zn.getLane bits idx)
          else acc
        go (s + 1) f acc'
  go 0 segments (sveQvInit kind bits)

def sveQvIntZ (kind : SveQvKind) (bits vl : Nat)
    (pred : PReg) (zn : ZReg) : ZReg :=
  let elemsPerSeg := 128 / bits
  let segments := vl / 128
  let rec goE (e fuel : Nat) (acc : ZReg) : ZReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let v := sveQvFoldSegs kind bits e segments pred zn
        goE (e + 1) f (acc.setLane bits e v)
  goE 0 elemsPerSeg ZReg.zero

def sveQvFpIdentity (kind : SveQvKind) (bits : Nat) : UInt64 :=
  match kind with
  | .fadd => 0
  | .fmax =>
      if bits == 16 then 0xFC00
      else if bits == 32 then 0xFF800000
      else 0xFFF0000000000000
  | .fmin =>
      if bits == 16 then 0x7C00
      else if bits == 32 then 0x7F800000
      else 0x7FF0000000000000
  | .fmaxnm | .fminnm =>
      if bits == 16 then 0x7E00
      else if bits == 32 then 0x7FC00000
      else 0x7FF8000000000000
  | _ => 0

def sveQvFpOp (kind : SveQvKind) : VecFpBinKind :=
  match kind with
  | .fmax => .fmax
  | .fmin => .fmin
  | .fmaxnm => .fmaxnm
  | .fminnm => .fminnm
  | _ => .fadd

def sveQvPairUp (size : VecSize) (op : VecFpBinKind) (bits : Nat) :
    List UInt64 → List UInt64
  | [] => []
  | [x] => [x &&& laneMaskN bits]
  | x :: y :: rest =>
      (vecFpBinLane size op (x &&& laneMaskN bits) (y &&& laneMaskN bits) &&&
        laneMaskN bits) :: sveQvPairUp size op bits rest

def sveQvFpReduceList (size : VecSize) (op : VecFpBinKind) (bits : Nat) :
    Nat → List UInt64 → UInt64
  | _, [] => 0
  | _, [x] => x &&& laneMaskN bits
  | 0, _ => 0
  | fuel + 1, xs =>
      sveQvFpReduceList size op bits fuel (sveQvPairUp size op bits xs)

def sveQvFpFoldSegs (kind : SveQvKind) (bits e segments : Nat)
    (pred : PReg) (zn : ZReg) : UInt64 :=
  let elemsPerSeg := 128 / bits
  let eb := bits / 8
  let ident := sveQvFpIdentity kind bits
  let size : VecSize :=
    if bits == 16 then .h8 else if bits == 32 then .s4 else .d2
  let op := sveQvFpOp kind
  let rec go (s fuel : Nat) (xs : List UInt64) : List UInt64 :=
    match fuel with
    | 0 => xs.reverse
    | f + 1 =>
        let idx := s * elemsPerSeg + e
        let v := if svePredLane pred eb idx then zn.getLane bits idx else ident
        go (s + 1) f (v :: xs)
  let vals := go 0 segments []
  sveQvFpReduceList size op bits segments vals

def sveQvFpZ (kind : SveQvKind) (bits vl : Nat)
    (pred : PReg) (zn : ZReg) : ZReg :=
  let elemsPerSeg := 128 / bits
  let segments := vl / 128
  let rec goE (e fuel : Nat) (acc : ZReg) : ZReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let v := sveQvFpFoldSegs kind bits e segments pred zn
        goE (e + 1) f (acc.setLane bits e v)
  goE 0 elemsPerSeg ZReg.zero

def sveQvZ (kind : SveQvKind) (bits vl : Nat)
    (pred : PReg) (zn : ZReg) : ZReg :=
  if sveQvIsFloat kind then sveQvFpZ kind bits vl pred zn
  else sveQvIntZ kind bits vl pred zn

def sveDupqZ (bits index vl : Nat) (zn : ZReg) : ZReg :=
  let elements := 128 / bits
  let total := vl / bits
  let rec go (i fuel : Nat) (acc : ZReg) : ZReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let s := i / elements
        let v := zn.getLane bits (s * elements + index)
        go (i + 1) f (acc.setLane bits i v)
  go 0 total ZReg.zero

def sveExtqZ (imm4 vl : Nat) (dn zm : ZReg) : ZReg :=
  let bytes := vl / 8
  let rec go (i fuel : Nat) (acc : ZReg) : ZReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let s := i / 16
        let j := i % 16
        let pos := imm4 + j
        let v :=
          if pos < 16 then dn.getLane 8 (s * 16 + pos)
          else zm.getLane 8 (s * 16 + (pos - 16))
        go (i + 1) f (acc.setLane 8 i v)
  go 0 bytes ZReg.zero

def sveQvZipZ (part bits vl : Nat) (zn zm : ZReg) : ZReg :=
  let elements := 128 / bits
  let pairs := elements / 2
  let total := vl / bits
  let rec go (i fuel : Nat) (acc : ZReg) : ZReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let s := i / elements
        let loc := i % elements
        let p := loc / 2
        let srcLane := s * elements + part * pairs + p
        let v :=
          if loc % 2 == 1 then zm.getLane bits srcLane
          else zn.getLane bits srcLane
        go (i + 1) f (acc.setLane bits i v)
  go 0 total ZReg.zero

def sveQvUzpZ (part bits vl : Nat) (zn zm : ZReg) : ZReg :=
  let elements := 128 / bits
  let pairs := elements / 2
  let total := vl / bits
  let rec go (i fuel : Nat) (acc : ZReg) : ZReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let s := i / elements
        let loc := i % elements
        let fromFirst := loc < pairs
        let p := if fromFirst then loc else loc - pairs
        let srcLane := s * elements + 2 * p + part
        let v :=
          if fromFirst then zn.getLane bits srcLane
          else zm.getLane bits srcLane
        go (i + 1) f (acc.setLane bits i v)
  go 0 total ZReg.zero

def sveQvTblZ (isTbx : Bool) (bits vl : Nat)
    (zd zn zm : ZReg) : ZReg :=
  let elements := 128 / bits
  let total := vl / bits
  let rec go (i fuel : Nat) (acc : ZReg) : ZReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let s := i / elements
        let idx := (zm.getLane bits i).toNat
        let acc' : ZReg :=
          if idx < elements then
            acc.setLane bits i (zn.getLane bits (s * elements + idx))
          else if isTbx then acc
          else acc.setLane bits i 0
        go (i + 1) f acc'
  go 0 total (if isTbx then zd else ZReg.zero)

def sveQvPermZ (kind : SveQvPermKind) (bits vl : Nat)
    (zd zn zm : ZReg) : ZReg :=
  match kind with
  | .zipq1 => sveQvZipZ 0 bits vl zn zm
  | .zipq2 => sveQvZipZ 1 bits vl zn zm
  | .uzpq1 => sveQvUzpZ 0 bits vl zn zm
  | .uzpq2 => sveQvUzpZ 1 bits vl zn zm
  | .tblq => sveQvTblZ false bits vl zd zn zm
  | .tbxq => sveQvTblZ true bits vl zd zn zm

def sveQMemVecLoad (mem : Memory) (base : ZReg) (offset : UInt64)
    (pred : PReg) (vl : Nat) : ZReg :=
  let elements := vl / 128
  let rec go (e fuel : Nat) (acc : ZReg) : ZReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        if svePredLane pred 16 e then
          let addr := base.getWord (2 * e) + offset
          let lo := readLeAux mem addr 8 0
          let hi := readLeAux mem (addr + 8) 8 0
          go (e + 1) f (((acc.setWord (2 * e) lo).setWord (2 * e + 1) hi))
        else go (e + 1) f acc
  go 0 elements ZReg.zero

def sveQMemVecStore (z : ZReg) (mem : Memory) (base : ZReg)
    (offset : UInt64) (pred : PReg) (vl : Nat) : Memory :=
  let elements := vl / 128
  let rec go (e fuel : Nat) (acc : Memory) : Memory :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        if svePredLane pred 16 e then
          let addr := base.getWord (2 * e) + offset
          let acc := writeLeAux acc addr (z.getWord (2 * e)) 8 0
          let acc := writeLeAux acc (addr + 8) (z.getWord (2 * e + 1)) 8 0
          go (e + 1) f acc
        else go (e + 1) f acc
  go 0 elements mem

def sveQContigLoadReg (mem : Memory) (addr : UInt64) (pred : PReg)
    (nreg vl r : Nat) : ZReg :=
  let elements := vl / 128
  let rec go (e fuel : Nat) (acc : ZReg) : ZReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        if svePredLane pred 16 e then
          let a := addr + UInt64.ofNat ((e * nreg + r) * 16)
          let lo := readLeAux mem a 8 0
          let hi := readLeAux mem (a + 8) 8 0
          go (e + 1) f (((acc.setWord (2 * e) lo).setWord (2 * e + 1) hi))
        else go (e + 1) f acc
  go 0 elements ZReg.zero

def sveQContigStoreReg (z : ZReg) (mem : Memory) (addr : UInt64)
    (pred : PReg) (nreg vl r : Nat) : Memory :=
  let elements := vl / 128
  let rec go (e fuel : Nat) (acc : Memory) : Memory :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        if svePredLane pred 16 e then
          let a := addr + UInt64.ofNat ((e * nreg + r) * 16)
          let acc := writeLeAux acc a (z.getWord (2 * e)) 8 0
          let acc := writeLeAux acc (a + 8) (z.getWord (2 * e + 1)) 8 0
          go (e + 1) f acc
        else go (e + 1) f acc
  go 0 elements mem

def sveQContigLoadState (mem : Memory) (addr : UInt64) (pred : PReg)
    (nreg vl zt : Nat) (st : SveState) : SveState :=
  let rec go (r fuel : Nat) (acc : SveState) : SveState :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let z := sveQContigLoadReg mem addr pred nreg vl r
        go (r + 1) f (acc.setZ (x (zt + r)) z)
  go 0 nreg st

def sveQContigStoreState (st : SveState) (mem : Memory) (addr : UInt64)
    (pred : PReg) (nreg vl zt : Nat) : Memory :=
  let rec go (r fuel : Nat) (acc : Memory) : Memory :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let z := st.getZ (x (zt + r))
        go (r + 1) f (sveQContigStoreReg z acc addr pred nreg vl r)
  go 0 nreg mem

def sveContigNtVecLoad (mem : Memory) (base : ZReg) (offset : UInt64)
    (pred : PReg) (esize msize vl : Nat) (signed : Bool) : ZReg :=
  let eb := esize / 8
  let mbytes := msize / 8
  let elements := vl / esize
  let mask := laneMaskN esize
  let rec go (e fuel : Nat) (acc : ZReg) : ZReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        if svePredLane pred eb e then
          let baddr := base.getLane esize e
          let raw := readLeAux mem (baddr + offset) mbytes 0
          let v :=
            if signed then signExtendN raw msize else raw &&& laneMaskN msize
          go (e + 1) f (acc.setLane esize e (v &&& mask))
        else go (e + 1) f acc
  go 0 elements ZReg.zero

def sveContigNtVecStore (z : ZReg) (mem : Memory) (base : ZReg)
    (offset : UInt64) (pred : PReg) (esize msize vl : Nat) : Memory :=
  let eb := esize / 8
  let mbytes := msize / 8
  let elements := vl / esize
  let msizeMask := laneMaskN msize
  let rec go (e fuel : Nat) (acc : Memory) : Memory :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        if svePredLane pred eb e then
          let baddr := base.getLane esize e
          let v := z.getLane esize e &&& msizeMask
          go (e + 1) f (writeLeAux acc (baddr + offset) v mbytes 0)
        else go (e + 1) f acc
  go 0 elements mem

def sveZBit (z : ZReg) (i : Nat) : Bool :=
  ((z.getWord (i / 64) >>> UInt64.ofNat (i % 64)) &&& 1) != 0

def sveZWriteBit (z : ZReg) (i : Nat) (v : Bool) : ZReg :=
  let wi := i / 64
  let bi := i % 64
  let m := (1 : UInt64) <<< UInt64.ofNat bi
  let w := z.getWord wi
  z.setWord wi (if v then w ||| m else w &&& ~~~m)

def svePmovToPredZ (esize imm vl : Nat) (zn : ZReg) : PReg :=
  let elements := vl / esize
  let psize := esize / 8
  let rec go (e fuel : Nat) (acc : PReg) : PReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let bit := sveZBit zn (elements * imm + e)
        let acc := if bit then acc.setBit (e * psize) else acc
        go (e + 1) f acc
  go 0 elements PReg.zero

def svePmovToVecZ (esize imm vl : Nat) (zd : ZReg) (pn : PReg) : ZReg :=
  let elements := vl / esize
  let psize := esize / 8
  let rec go (e fuel : Nat) (acc : ZReg) : ZReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let bit := svePredLane pn psize e
        let acc := sveZWriteBit acc (elements * imm + e) bit
        go (e + 1) f acc
  go 0 elements (if imm == 0 then ZReg.zero else zd)

def svePselMask (esize imm vl : Nat) (wv : UInt64)
    (pn pm : PReg) : PReg :=
  let elements := vl / esize
  let eb := esize / 8
  let idx := (wv.toUInt32.toNat + imm) % elements
  if svePredLane pm eb idx then pn else PReg.zero

def sveRevdZ (zeroing : Bool) (vl : Nat) (pred : PReg)
    (zd zn : ZReg) : ZReg :=
  let elements := vl / 128
  let rec go (e fuel : Nat) (acc : ZReg) : ZReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        if svePredLane pred 16 e then
          let lo := zn.getWord (2 * e)
          let hi := zn.getWord (2 * e + 1)
          let acc := (acc.setWord (2 * e) hi).setWord (2 * e + 1) lo
          go (e + 1) f acc
        else go (e + 1) f acc
  go 0 elements (if zeroing then ZReg.zero else zd)

def sveFirstActiveIdxPred (pred : PReg) (psize elements : Nat) : Nat :=
  let rec go (e fuel : Nat) : Nat :=
    match fuel with
    | 0 => elements
    | f + 1 =>
        if svePredLane pred psize e then e else go (e + 1) f
  go 0 elements

def sveLastActiveIdxPred (pred : PReg) (psize elements : Nat) : Option Nat :=
  let rec go (e fuel : Nat) (acc : Option Nat) : Option Nat :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        go (e + 1) f (if svePredLane pred psize e then some e else acc)
  go 0 elements none

def svePredFirstActiveBit (mask result : PReg)
    (psize elements : Nat) : Bool :=
  let rec go (e fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | f + 1 =>
        if svePredLane mask psize e then svePredLane result psize e
        else go (e + 1) f
  go 0 elements

def svePredNoneActiveBoth (mask result : PReg)
    (psize elements : Nat) : Bool :=
  let rec go (e fuel : Nat) : Bool :=
    match fuel with
    | 0 => true
    | f + 1 =>
        if svePredLane mask psize e && svePredLane result psize e then false
        else go (e + 1) f
  go 0 elements

def svePredLastActiveBit (mask result : PReg)
    (psize elements : Nat) : Bool :=
  let rec go (e fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | f + 1 =>
        if svePredLane mask psize e then svePredLane result psize e
        else go (e - 1) f
  if elements == 0 then false else go (elements - 1) elements

def svePredTestFlags (mask result : PReg) (esize vl : Nat) : Flags :=
  let psize := esize / 8
  let elements := vl / esize
  { n := svePredFirstActiveBit mask result psize elements
    z := svePredNoneActiveBoth mask result psize elements
    c := !svePredLastActiveBit mask result psize elements
    v := false }

def svePfirstMask (vl : Nat) (pg pdn : PReg) : PReg :=
  let elements := vl / 8
  let first := sveFirstActiveIdxPred pg 1 elements
  if first < elements then pdn.setBit first else pdn

def svePnextMask (bits vl : Nat) (pv pdn : PReg) : PReg :=
  let elements := vl / bits
  let psize := bits / 8
  let start :=
    match sveLastActiveIdxPred pdn psize elements with
    | none => 0
    | some i => i + 1
  let rec find (i fuel : Nat) : Nat :=
    match fuel with
    | 0 => elements
    | f + 1 =>
        if i >= elements then elements
        else if svePredLane pv psize i then i
        else find (i + 1) f
  let next := find start elements
  if next < elements then (PReg.zero.setBit (next * psize)) else PReg.zero

def sveFloorDivPos (a : Int) (b : Nat) : Int :=
  if a >= 0 then a / Int.ofNat b
  else - (((-a) + Int.ofNat b - 1) / Int.ofNat b)

def sveWhileMemMask (isRead : Bool) (bits vl : Nat)
    (rnVal rmVal : UInt64) : PReg :=
  let elements := vl / bits
  let psize := bits / 8
  if isRead then
    let a := rnVal.toNat
    let b := rmVal.toNat
    let diff := (if b >= a then b - a else a - b) / psize
    let rec goRead (e fuel : Nat) (acc : PReg) : PReg :=
      match fuel with
      | 0 => acc
      | f + 1 =>
          let acc' :=
            if diff == 0 || e < diff then acc.setBit (e * psize) else acc
          goRead (e + 1) f acc'
    goRead 0 elements PReg.zero
  else
    let delta : Int := (rmVal.toNat : Int) - (rnVal.toNat : Int)
    let diff := sveFloorDivPos delta psize
    let rec goWrite (e fuel : Nat) (acc : PReg) : PReg :=
      match fuel with
      | 0 => acc
      | f + 1 =>
          let acc' :=
            if diff <= 0 || (e : Int) < diff then acc.setBit (e * psize)
            else acc
          goWrite (e + 1) f acc'
    goWrite 0 elements PReg.zero


def vPolyMul128 (a b : UInt64) : UInt64 × UInt64 :=
  let rec go (fuel : Nat) (aHi aLo bAcc lo hi : UInt64) : UInt64 × UInt64 :=
    match fuel with
    | 0 => (lo, hi)
    | f + 1 =>
        let set := (bAcc &&& 1) != 0
        let lo' := if set then lo ^^^ aLo else lo
        let hi' := if set then hi ^^^ aHi else hi
        let aLo' := aLo <<< 1
        let aHi' := (aHi <<< 1) ||| (aLo >>> 63)
        go f aHi' aLo' (bAcc >>> 1) lo' hi'
  go 64 0 a b 0 0

def vPmullResult (q wide : Bool) (vn vm : VReg) : VReg :=
  if wide then
    let a := if q then vn.hi else vn.lo
    let b := if q then vm.hi else vm.lo
    let p := vPolyMul128 a b
    { lo := p.1, hi := p.2 }
  else
    let a := if q then vn.hi else vn.lo
    let b := if q then vm.hi else vm.lo
    let rec go (e fuel : Nat) (lo hi : UInt64) : UInt64 × UInt64 :=
      match fuel with
      | 0 => (lo, hi)
      | f + 1 =>
          let ea := (a >>> UInt64.ofNat (8 * e)) &&& (0xFF : UInt64)
          let eb := (b >>> UInt64.ofNat (8 * e)) &&& (0xFF : UInt64)
          let p := (vPolyMul128 ea eb).1 &&& (0xFFFF : UInt64)
          let lo' :=
            if e < 4 then lo ||| (p <<< UInt64.ofNat (16 * e)) else lo
          let hi' :=
            if e >= 4 then hi ||| (p <<< UInt64.ofNat (16 * (e - 4))) else hi
          go (e + 1) f lo' hi'
    let r := go 0 8 0 0
    { lo := r.1, hi := r.2 }

def vregToZreg (v : VReg) : ZReg :=
  (ZReg.zero.setWord 0 v.lo).setWord 1 v.hi

def zregToVreg (z : ZReg) : VReg :=
  { lo := z.getWord 0, hi := z.getWord 1 }
def vWord32 (v : VReg) (i : Nat) : UInt64 :=
  (vregToZreg v).getLane 32 i &&& (0xFFFFFFFF : UInt64)

def vFromWords32 (w0 w1 w2 w3 : UInt64) : VReg :=
  let z := (((ZReg.zero.setLane 32 0 w0).setLane 32 1 w1).setLane 32 2 w2).setLane 32 3 w3
  zregToVreg z

def rotl32 (x : UInt64) (n : Nat) : UInt64 :=
  let v := x &&& (0xFFFFFFFF : UInt64)
  ((v <<< UInt64.ofNat n) ||| (v >>> UInt64.ofNat (32 - n))) &&&
    (0xFFFFFFFF : UInt64)

def rotr32 (x : UInt64) (n : Nat) : UInt64 :=
  let v := x &&& (0xFFFFFFFF : UInt64)
  ((v >>> UInt64.ofNat n) ||| (v <<< UInt64.ofNat (32 - n))) &&&
    (0xFFFFFFFF : UInt64)

def shaChoose (x y z : UInt64) : UInt64 :=
  ((((y ^^^ z) &&& x) ^^^ z)) &&& (0xFFFFFFFF : UInt64)

def shaMajority (x y z : UInt64) : UInt64 :=
  ((x &&& y) ||| ((x ||| y) &&& z)) &&& (0xFFFFFFFF : UInt64)

def shaParity (x y z : UInt64) : UInt64 :=
  (x ^^^ y ^^^ z) &&& (0xFFFFFFFF : UInt64)

def sha256Sigma0 (x : UInt64) : UInt64 :=
  (rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22) &&& (0xFFFFFFFF : UInt64)

def sha256Sigma1 (x : UInt64) : UInt64 :=
  (rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25) &&& (0xFFFFFFFF : UInt64)

def sha256Sigma0Small (x : UInt64) : UInt64 :=
  (rotr32 x 7 ^^^ rotr32 x 18 ^^^
    ((x &&& (0xFFFFFFFF : UInt64)) >>> 3)) &&& (0xFFFFFFFF : UInt64)

def sha256Sigma1Small (x : UInt64) : UInt64 :=
  (rotr32 x 17 ^^^ rotr32 x 19 ^^^
    ((x &&& (0xFFFFFFFF : UInt64)) >>> 10)) &&& (0xFFFFFFFF : UInt64)

def vSha1RoundResult (kind : VSha1Kind) (vd vn vm : VReg) : VReg :=
  let mask := (0xFFFFFFFF : UInt64)
  let x0 := vWord32 vd 0
  let x1 := vWord32 vd 1
  let x2 := vWord32 vd 2
  let x3 := vWord32 vd 3
  let y := vWord32 vn 0
  let rec go (e fuel : Nat) (a b c d eee : UInt64) : VReg :=
    match fuel with
    | 0 => vFromWords32 a b c d
    | f + 1 =>
        let t :=
          match kind with
          | .sha1c => shaChoose b c d
          | .sha1p => shaParity b c d
          | .sha1m => shaMajority b c d
        let y' := (eee + rotl32 a 5 + t + vWord32 vm e) &&& mask
        let b' := rotl32 b 30
        go (e + 1) f y' a b' c d
  go 0 4 x0 x1 x2 x3 y

def vSha1HResult (vn : VReg) : VReg :=
  { lo := rotl32 (vWord32 vn 0) 30, hi := 0 }

def vSha1Su0Result (vd vn vm : VReg) : VReg :=
  { lo := vd.hi ^^^ vd.lo ^^^ vm.lo
    hi := vn.lo ^^^ vd.hi ^^^ vm.hi }

def vSha1Su1Result (vd vn : VReg) : VReg :=
  let mask := (0xFFFFFFFF : UInt64)
  let newLo := (vn.lo >>> 32) ||| (vn.hi <<< 32)
  let newHi := vn.hi >>> 32
  let tLo := vd.lo ^^^ newLo
  let tHi := vd.hi ^^^ newHi
  let t0 := tLo &&& mask
  let t1 := (tLo >>> 32) &&& mask
  let t2 := tHi &&& mask
  let t3 := (tHi >>> 32) &&& mask
  vFromWords32 (rotl32 t0 1) (rotl32 t1 1) (rotl32 t2 1)
    (rotl32 t3 1 ^^^ rotl32 t0 2)

def vSha256Hash (x y w : VReg) (part1 : Bool) : VReg :=
  let mask := (0xFFFFFFFF : UInt64)
  let x0 := vWord32 x 0
  let x1 := vWord32 x 1
  let x2 := vWord32 x 2
  let x3 := vWord32 x 3
  let y0 := vWord32 y 0
  let y1 := vWord32 y 1
  let y2 := vWord32 y 2
  let y3 := vWord32 y 3
  let rec go (e fuel : Nat)
      (a b c d u v z t : UInt64) : VReg :=
    match fuel with
    | 0 =>
        if part1 then vFromWords32 a b c d else vFromWords32 u v z t
    | f + 1 =>
        let chs := shaChoose u v z
        let maj := shaMajority a b c
        let tt := (t + sha256Sigma1 u + chs + vWord32 w e) &&& mask
        let d' := (tt + d) &&& mask
        let t' := (tt + sha256Sigma0 a + maj) &&& mask
        go (e + 1) f t' a b c d' u v z
  go 0 4 x0 x1 x2 x3 y0 y1 y2 y3

def vSha256Su0Result (vd vn : VReg) : VReg :=
  let mask := (0xFFFFFFFF : UInt64)
  let d0 := vWord32 vd 0
  let d1 := vWord32 vd 1
  let d2 := vWord32 vd 2
  let d3 := vWord32 vd 3
  let n0 := vWord32 vn 0
  vFromWords32
    ((sha256Sigma0Small d1 + d0) &&& mask)
    ((sha256Sigma0Small d2 + d1) &&& mask)
    ((sha256Sigma0Small d3 + d2) &&& mask)
    ((sha256Sigma0Small n0 + d3) &&& mask)

def vSha256Su1Result (vd vn vm : VReg) : VReg :=
  let mask := (0xFFFFFFFF : UInt64)
  let d0 := vWord32 vd 0
  let d1 := vWord32 vd 1
  let d2 := vWord32 vd 2
  let d3 := vWord32 vd 3
  let n1 := vWord32 vn 1
  let n2 := vWord32 vn 2
  let n3 := vWord32 vn 3
  let m0 := vWord32 vm 0
  let m2 := vWord32 vm 2
  let m3 := vWord32 vm 3
  let r0 := (sha256Sigma1Small m2 + d0 + n1) &&& mask
  let r1 := (sha256Sigma1Small m3 + d1 + n2) &&& mask
  let r2 := (sha256Sigma1Small r0 + d2 + n3) &&& mask
  let r3 := (sha256Sigma1Small r1 + d3 + m0) &&& mask
  vFromWords32 r0 r1 r2 r3

def vSm3Ss1Result (vn vm va : VReg) : VReg :=
  let mask := (0xFFFFFFFF : UInt64)
  let r := rotl32 ((rotl32 (vWord32 vn 3) 12 + vWord32 vm 3 +
      vWord32 va 3) &&& mask) 7
  vFromWords32 0 0 0 r

def vSm3TtResult (kind : VSm3TtKind) (imm2 : Nat)
    (vd vn vm : VReg) : VReg :=
  let mask := (0xFFFFFFFF : UInt64)
  let d0 := vWord32 vd 0
  let d1 := vWord32 vd 1
  let d2 := vWord32 vd 2
  let d3 := vWord32 vd 3
  let vn3 := vWord32 vn 3
  let w := vWord32 vm imm2
  let ss2 := (vn3 ^^^ rotl32 d3 12) &&& mask
  match kind with
  | .tt1a =>
      let t0 := (d1 ^^^ (d3 ^^^ d2)) &&& mask
      let tt1 := (t0 + d0 + ss2 + w) &&& mask
      vFromWords32 d1 (rotl32 d2 9) d3 tt1
  | .tt1b =>
      let t0 := ((d3 &&& d1) ||| (d3 &&& d2) ||| (d1 &&& d2)) &&& mask
      let tt1 := (t0 + d0 + ss2 + w) &&& mask
      vFromWords32 d1 (rotl32 d2 9) d3 tt1
  | .tt2a =>
      let t0 := (d1 ^^^ (d3 ^^^ d2)) &&& mask
      let tt2 := (t0 + d0 + vn3 + w) &&& mask
      let r3 := (tt2 ^^^ rotl32 tt2 9 ^^^ rotl32 tt2 17) &&& mask
      vFromWords32 d1 (rotl32 d2 19) d3 r3
  | .tt2b =>
      let t0 := ((d3 &&& d2) ||| ((~~~d3 &&& mask) &&& d1)) &&& mask
      let tt2 := (t0 + d0 + vn3 + w) &&& mask
      let r3 := (tt2 ^^^ rotl32 tt2 9 ^^^ rotl32 tt2 17) &&& mask
      vFromWords32 d1 (rotl32 d2 19) d3 r3

def vSm3PartWResult (isPart2 : Bool) (vd vn vm : VReg) : VReg :=
  let mask := (0xFFFFFFFF : UInt64)
  let d0 := vWord32 vd 0
  let d1 := vWord32 vd 1
  let d2 := vWord32 vd 2
  let d3 := vWord32 vd 3
  let n0 := vWord32 vn 0
  let n1 := vWord32 vn 1
  let n2 := vWord32 vn 2
  let n3 := vWord32 vn 3
  let m1 := vWord32 vm 1
  let m2 := vWord32 vm 2
  let m3 := vWord32 vm 3
  if isPart2 then
    let m0 := vWord32 vm 0
    let t0 := (n0 ^^^ rotl32 m0 7) &&& mask
    let t1 := (n1 ^^^ rotl32 m1 7) &&& mask
    let t2 := (n2 ^^^ rotl32 m2 7) &&& mask
    let t3 := (n3 ^^^ rotl32 m3 7) &&& mask
    let r0 := (d0 ^^^ t0) &&& mask
    let r1 := (d1 ^^^ t1) &&& mask
    let r2 := (d2 ^^^ t2) &&& mask
    let r3 := (d3 ^^^ t3) &&& mask
    let tmp2 := rotl32 t0 15
    let tmp2 := (tmp2 ^^^ rotl32 tmp2 15 ^^^ rotl32 tmp2 23) &&& mask
    vFromWords32 r0 r1 r2 (r3 ^^^ tmp2)
  else
    let x0 := (d0 ^^^ n0 ^^^ rotl32 m1 15) &&& mask
    let x1 := (d1 ^^^ n1 ^^^ rotl32 m2 15) &&& mask
    let x2 := (d2 ^^^ n2 ^^^ rotl32 m3 15) &&& mask
    let r0 := (x0 ^^^ rotl32 x0 15 ^^^ rotl32 x0 23) &&& mask
    let r1 := (x1 ^^^ rotl32 x1 15 ^^^ rotl32 x1 23) &&& mask
    let r2 := (x2 ^^^ rotl32 x2 15 ^^^ rotl32 x2 23) &&& mask
    let x3 := (d3 ^^^ n3 ^^^ rotl32 r0 15) &&& mask
    let r3 := (x3 ^^^ rotl32 x3 15 ^^^ rotl32 x3 23) &&& mask
    vFromWords32 r0 r1 r2 r3


def rotl64 (x : UInt64) (n : Nat) : UInt64 :=
  if n == 0 then x
  else (x <<< UInt64.ofNat n) ||| (x >>> UInt64.ofNat (64 - n))

def rotr64 (x : UInt64) (n : Nat) : UInt64 :=
  if n == 0 then x
  else (x >>> UInt64.ofNat n) ||| (x <<< UInt64.ofNat (64 - n))

def shaMajority64 (x y z : UInt64) : UInt64 :=
  (x &&& y) ||| ((x ||| y) &&& z)

def vSha512HResult (isH2 : Bool) (qd qn vm : VReg) : VReg :=
  let x := qn
  let y := vm
  let w := qd
  if isH2 then
    let ns0 := rotr64 y.lo 28 ^^^ rotr64 y.lo 34 ^^^ rotr64 y.lo 39
    let vhi := shaMajority64 x.lo y.hi y.lo + ns0 + w.hi
    let ns1 := rotr64 vhi 28 ^^^ rotr64 vhi 34 ^^^ rotr64 vhi 39
    let vlo := shaMajority64 vhi y.lo y.hi + ns1 + w.lo
    { lo := vlo, hi := vhi }
  else
    let ms1 := rotr64 y.hi 14 ^^^ rotr64 y.hi 18 ^^^ rotr64 y.hi 41
    let vhi := ((y.hi &&& x.lo) ^^^ (~~~y.hi &&& x.hi)) + ms1 + w.hi
    let tmp := vhi + y.lo
    let ms1b := rotr64 tmp 14 ^^^ rotr64 tmp 18 ^^^ rotr64 tmp 41
    let vlo := ((tmp &&& y.hi) ^^^ (~~~tmp &&& x.lo)) + ms1b + w.lo
    { lo := vlo, hi := vhi }

def vSha512Su0Result (vd vn : VReg) : VReg :=
  let w := vd
  let x := vn
  let sigW := rotr64 w.hi 1 ^^^ rotr64 w.hi 8 ^^^ (w.hi >>> 7)
  let sigX := rotr64 x.lo 1 ^^^ rotr64 x.lo 8 ^^^ (x.lo >>> 7)
  { lo := w.lo + sigW, hi := w.hi + sigX }

def vSha512Su1Result (vd vn vm : VReg) : VReg :=
  let w := vd
  let x := vn
  let y := vm
  let sigHi := rotr64 x.hi 19 ^^^ rotr64 x.hi 61 ^^^ (x.hi >>> 6)
  let sigLo := rotr64 x.lo 19 ^^^ rotr64 x.lo 61 ^^^ (x.lo >>> 6)
  { lo := w.lo + sigLo + y.lo, hi := w.hi + sigHi + y.hi }

def vEor3Result (vn vm va : VReg) : VReg :=
  { lo := vn.lo ^^^ vm.lo ^^^ va.lo, hi := vn.hi ^^^ vm.hi ^^^ va.hi }

def vBcaxResult (vn vm va : VReg) : VReg :=
  { lo := vn.lo ^^^ (vm.lo &&& ~~~va.lo)
    hi := vn.hi ^^^ (vm.hi &&& ~~~va.hi) }

def vRax1Result (vn vm : VReg) : VReg :=
  { lo := vn.lo ^^^ rotl64 vm.lo 1
    hi := vn.hi ^^^ rotl64 vm.hi 1 }

def vXarResult (imm6 : Nat) (vn vm : VReg) : VReg :=
  { lo := rotr64 (vn.lo ^^^ vm.lo) (imm6 % 64)
    hi := rotr64 (vn.hi ^^^ vm.hi) (imm6 % 64) }

def vTblResult (isTbx q : Bool) (numTables : Nat) (fp : FpState)
    (rn : Reg) (vd vm : VReg) : VReg :=
  let bytes := if q then 16 else 8
  let maxIdx := numTables * 16
  let rec go (i fuel : Nat) (acc : VReg) : VReg :=
    match fuel with
    | 0 => if q then acc else { acc with hi := 0 }
    | f + 1 =>
        let idx := (vecLaneFlat vm 8 i).toNat
        let v : UInt64 :=
          if idx < maxIdx then
            let tbl := idx / 16
            let off := idx % 16
            vecLaneFlat (fp.getV (x ((rn.val + tbl) % 32))) 8 off
          else if isTbx then vecLaneFlat vd 8 i
          else 0
        go (i + 1) f (setVecLane acc 8 i v)
  go 0 bytes (if isTbx then vd else {})

def satSignedInt (v : Int) (bits : Nat) : Int :=
  let half : Int := (2 : Int) ^ (bits - 1)
  max (-half) (min (half - 1) v)

def satSignedBits (v : Int) (bits : Nat) : UInt64 :=
  signedLaneToBits (satSignedInt v bits) bits &&& laneMaskN bits

def vFcaddResult (bits : Nat) (q rot270 : Bool) (vn vm : VReg) : VReg :=
  let lanes := (if q then 128 else 64) / bits
  let pairs := lanes / 2
  let size : VecSize :=
    if bits == 16 then (if q then .h8 else .h4)
    else if bits == 32 then (if q then .s4 else .s2)
    else .d2
  let rec go (fuel p idx : Nat) (acc : VReg) : VReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let a0 := vecLaneFlat vn bits idx
        let a1 := vecLaneFlat vn bits (idx + 1)
        let b0 := vecLaneFlat vm bits idx
        let b1 := vecLaneFlat vm bits (idx + 1)
        let (r0, r1) :=
          if rot270 then
            (vecFpBinLane size .fadd a0 b1, vecFpBinLane size .fsub a1 b0)
          else
            (vecFpBinLane size .fsub a0 b1, vecFpBinLane size .fadd a1 b0)
        let acc := setVecLane (setVecLane acc bits idx r0) bits (idx + 1) r1
        go f (p + 1) (idx + 2) acc
  go pairs 0 0 {}

def vFcmlaResult (bits : Nat) (q : Bool) (rot : Nat)
    (vd vn vm : VReg) : VReg :=
  let mask := laneMaskN bits
  let lanes := (if q then 128 else 64) / bits
  let pairs := lanes / 2
  let size : VecSize := if bits == 16 then .h8 else .s4
  let selA : Nat := rot % 2
  let selB : Nat := 1 - selA
  let negI : Bool := (rot &&& 2) != 0
  let negR : Bool := ((rot &&& 1) != 0) != ((rot &&& 2) != 0)
  let rec go (fuel p idx : Nat) (acc : VReg) : VReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let a := vecLaneFlat vn bits (idx + selA) &&& mask
        let bRealRaw := vecLaneFlat vm bits (idx + selA) &&& mask
        let bImagRaw := vecLaneFlat vm bits (idx + selB) &&& mask
        let bReal :=
          if negR then vecFpUnaryLane size .fneg bRealRaw &&& mask else bRealRaw
        let bImag :=
          if negI then vecFpUnaryLane size .fneg bImagRaw &&& mask else bImagRaw
        let addendR := vecLaneFlat acc bits idx &&& mask
        let addendI := vecLaneFlat acc bits (idx + 1) &&& mask
        let r0 := vecFpFmaLane size addendR a bReal &&& mask
        let r1 := vecFpFmaLane size addendI a bImag &&& mask
        let acc' := setVecLane (setVecLane acc bits idx r0) bits (idx + 1) r1
        go f (p + 1) (idx + 2) acc'
  let acc0 : VReg := if q then vd else { lo := vd.lo, hi := 0 }
  go pairs 0 0 acc0

def vFabdResult (bits : Nat) (q : Bool) (vd vn vm : VReg) : VReg :=
  let size : VecSize :=
    if bits == 16 then (if q then .h8 else .h4)
    else if bits == 32 then (if q then .s4 else .s2)
    else .d2
  vecMap2 size (fpFabdLane bits) vn vm

def vFabdScalarResult (bits : Nat) (hd sn sm : Reg)
    (fp : FpState) : FpState :=
  let read (r : Reg) : UInt64 :=
    if bits == 16 then (fp.getH r).toUInt64
    else if bits == 32 then (fp.getS r).toUInt64
    else fp.getD r
  let res := fpFabdLane bits (read sn) (read sm)
  let out : VReg :=
    if bits == 16 then { lo := res &&& (0xFFFF : UInt64), hi := 0 }
    else if bits == 32 then
      { lo := res &&& (0xFFFFFFFF : UInt64), hi := 0 }
    else { lo := res, hi := 0 }
  fp.setV hd out

def vFpRecpScalarResult (kind : VFpRecpKind) (bits : Nat)
    (hd sn sm : Reg) (fp : FpState) : FpState :=
  let read (r : Reg) : UInt64 :=
    if bits == 16 then (fp.getH r).toUInt64
    else if bits == 32 then (fp.getS r).toUInt64
    else fp.getD r
  let x := read sn
  let y := read sm
  let res : UInt64 :=
    match kind with
    | .fmulx => vecFpMulxLane bits x y
    | .frecps => vecFpRecpStepLane bits false x y
    | .frsqrts => vecFpRecpStepLane bits true x y
  let out : VReg :=
    if bits == 16 then { lo := res &&& (0xFFFF : UInt64), hi := 0 }
    else if bits == 32 then
      { lo := res &&& (0xFFFFFFFF : UInt64), hi := 0 }
    else { lo := res, hi := 0 }
  fp.setV hd out

def vFpRecpStepResult (kind : VFpRecpKind) (bits : Nat) (q : Bool)
    (vd vn vm : VReg) : VReg :=
  let size : VecSize :=
    if bits == 16 then (if q then .h8 else .h4)
    else if bits == 32 then (if q then .s4 else .s2)
    else .d2
  match kind with
  | .fmulx => vecMap2 size (vecFpMulxLane bits) vn vm
  | .frecps => vecMap2 size (vecFpRecpStepLane bits false) vn vm
  | .frsqrts => vecMap2 size (vecFpRecpStepLane bits true) vn vm

def vFpByElemResult (kind : VFpByElemKind) (bits : Nat) (q : Bool)
    (index : Nat) (vd vn vm : VReg) : VReg :=
  let size : VecSize :=
    if bits == 16 then (if q then .h8 else .h4)
    else if bits == 32 then (if q then .s4 else .s2)
    else .d2
  let m := vecLaneFlat vm bits index
  match kind with
  | .fmla =>
      vecMap2 size (fun a n =>
        vecFpFmaLane size a n m) vd vn
  | .fmls =>
      vecMap2 size (fun a n =>
        vecFpFmaLane size a (vecFpUnaryLane size .fneg n) m) vd vn
  | .fmul =>
      vecMap1 size (fun n => vecFpBinLane size .fmul n m) vn
  | .fmulx =>
      vecMap1 size (fun n => vecFpMulxLane bits n m) vn

def vFpScalarHResult (op : FpScalarHKind) (rd rn rm ra : Reg)
    (fp : FpState) : FpState :=
  let x := (fp.getH rn).toUInt64
  let y := (fp.getH rm).toUInt64
  let z := (fp.getH ra).toUInt64
  let out : UInt64 :=
    match op with
    | .fadd => fp16AddSubLane false x y
    | .fsub => fp16AddSubLane true x y
    | .fmul => fp16MulLane x y
    | .fdiv => fp16DivLane x y
    | .fmax => fp16MaxMinLane true false x y
    | .fmin => fp16MaxMinLane false false x y
    | .fmaxnm => fp16MaxMinLane true true x y
    | .fminnm => fp16MaxMinLane false true x y
    | .fabs => (vecFpUnaryLane .h8 .fabs x) &&& 0xFFFF
    | .fneg => (vecFpUnaryLane .h8 .fneg x) &&& 0xFFFF
    | .fsqrt => fp16SqrtLane x
    | .fmadd => fp16FmaLane false false z x y
    | .fmsub => fp16FmaLane false true z x y
    | .fnmadd => fp16FmaLane true true z x y
    | .fnmsub => fp16FmaLane true false z x y
  fp.setV rd { lo := out &&& 0xFFFF, hi := 0 }

def vFpScalarHRintResult (mode : FRintSKind) (rd rn : Reg)
    (fp : FpState) : FpState :=
  let out := fp16RintLane mode (fp.getH rn).toUInt64
  fp.setV rd { lo := out &&& 0xFFFF, hi := 0 }

def vFpScalarHMoveResult (rd rn : Reg) (fp : FpState) : FpState :=
  fp.setV rd { lo := (fp.getH rn).toUInt64 &&& 0xFFFF, hi := 0 }

def vFpScalarHCvtResult (kind : FpHalfCvtKind) (rd rn : Reg)
    (fp : FpState) : FpState :=
  let out : UInt64 :=
    match kind with
    | .hFromS =>
        (f32ToFp16Bits (fp.getS rn)).toUInt64 &&& 0xFFFF
    | .hFromD =>
        let s32 := bitsFloat32 (Float.toFloat32 (floatBits (fp.getD rn)))
        (f32ToFp16Bits s32).toUInt64 &&& 0xFFFF
    | .sFromH =>
        (fp16ToF32BitsNaN (fp.getH rn)).toUInt64 &&& 0xFFFFFFFF
    | .dFromH =>
        fp16ToF64BitsNaN (fp.getH rn)
  let hi : UInt64 := 0
  fp.setV rd { lo := out, hi := hi }

def vFpByElemScalarResult (kind : VFpByElemKind) (bits index : Nat)
    (hd sn vm : Reg) (fp : FpState) : FpState :=
  let read (r : Reg) : UInt64 :=
    if bits == 16 then (fp.getH r).toUInt64
    else if bits == 32 then (fp.getS r).toUInt64
    else fp.getD r
  let dst := read hd
  let src := read sn
  let elem := vecLaneFlat (fp.getV vm) bits index
  let size : VecSize :=
    if bits == 16 then .h8 else if bits == 32 then .s4 else .d2
  let res : UInt64 :=
    match kind with
    | .fmla => vecFpFmaLane size dst src elem
    | .fmls => vecFpFmaLane size dst (vecFpUnaryLane size .fneg src) elem
    | .fmul => vecFpBinLane size .fmul src elem
    | .fmulx => vecFpMulxLane bits src elem
  let out : VReg :=
    if bits == 16 then { lo := res &&& (0xFFFF : UInt64), hi := 0 }
    else if bits == 32 then
      { lo := res &&& (0xFFFFFFFF : UInt64), hi := 0 }
    else { lo := res, hi := 0 }
  fp.setV hd out

def vFcmlaIdxResult (bits : Nat) (q : Bool) (index rot : Nat)
    (vd vn vm : VReg) : VReg :=
  let mask := laneMaskN bits
  let lanes := (if q then 128 else 64) / bits
  let pairs := lanes / 2
  let size : VecSize := if bits == 16 then .h8 else .s4
  let selA : Nat := rot % 2
  let selB : Nat := 1 - selA
  let negI : Bool := (rot &&& 2) != 0
  let negR : Bool := ((rot &&& 1) != 0) != ((rot &&& 2) != 0)
  let mBase := 2 * index
  let rec go (fuel p idx : Nat) (acc : VReg) : VReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let a := vecLaneFlat vn bits (idx + selA) &&& mask
        let bRealRaw := vecLaneFlat vm bits (mBase + selA) &&& mask
        let bImagRaw := vecLaneFlat vm bits (mBase + selB) &&& mask
        let bReal :=
          if negR then vecFpUnaryLane size .fneg bRealRaw &&& mask else bRealRaw
        let bImag :=
          if negI then vecFpUnaryLane size .fneg bImagRaw &&& mask else bImagRaw
        let addendR := vecLaneFlat acc bits idx &&& mask
        let addendI := vecLaneFlat acc bits (idx + 1) &&& mask
        let r0 := vecFpFmaLane size addendR a bReal &&& mask
        let r1 := vecFpFmaLane size addendI a bImag &&& mask
        let acc' := setVecLane (setVecLane acc bits idx r0) bits (idx + 1) r1
        go f (p + 1) (idx + 2) acc'
  let acc0 : VReg := if q then vd else { lo := vd.lo, hi := 0 }
  go pairs 0 0 acc0

def vBfDotResult (indexed q : Bool) (index : Nat) (vd vn vm : VReg) : VReg :=
  let bf (v : VReg) (i : Nat) : UInt64 := vecLaneFlat v 16 i &&& 0xFFFF
  let lane (i : Nat) : UInt64 :=
    let nBase := 2 * i
    let mBase := if indexed then 2 * index else 2 * i
    let acc := vWord32 vd i
    bfDotAdd acc (bf vn nBase) (bf vn (nBase + 1))
      (bf vm mBase) (bf vm (mBase + 1)) &&& 0xFFFFFFFF
  vFromWords32 (lane 0) (lane 1)
    (if q then lane 2 else 0) (if q then lane 3 else 0)

def vBfMmlaResult (vd vn vm : VReg) : VReg :=
  let bf (v : VReg) (i : Nat) : UInt64 := vecLaneFlat v 16 i &&& 0xFFFF
  let lane (i : Nat) : UInt64 :=
    let row := i / 2
    let col := i % 2
    let nBase := row * 4
    let mBase := col * 4
    let acc := vWord32 vd i
    let s1 := bfDotAdd acc (bf vn nBase) (bf vn (nBase + 1))
      (bf vm mBase) (bf vm (mBase + 1))
    let s2 := bfDotAdd s1 (bf vn (nBase + 2)) (bf vn (nBase + 3))
      (bf vm (mBase + 2)) (bf vm (mBase + 3))
    s2 &&& 0xFFFFFFFF
  vFromWords32 (lane 0) (lane 1) (lane 2) (lane 3)

def vBfCvtScalarResult (hd sn : VReg) : VReg :=
  let src := (sn.lo &&& 0xFFFFFFFF).toUInt32
  let c := (f32ToBf16Bits src).toUInt64 &&& (0xFFFF : UInt64)
  { lo := c, hi := 0 }

def vBfCvtNResult (isN2 : Bool) (vd vn : VReg) : VReg :=
  let lane (i : Nat) : UInt64 :=
    let src := (vecLaneFlat vn 32 i &&& 0xFFFFFFFF).toUInt32
    (f32ToBf16Bits src).toUInt64 &&& (0xFFFF : UInt64)
  let packed := (lane 0) ||| (lane 1 <<< 16) ||| (lane 2 <<< 32) |||
    (lane 3 <<< 48)
  if isN2 then { vd with hi := packed } else { lo := packed, hi := 0 }

def vMmlaResult (kind : SveMmlaKind) (vd vn vm : VReg) : VReg :=
  let signedN := kind == .smmla
  let signedM := kind == .smmla || kind == .usmmla
  let byteVal (signed : Bool) (v : VReg) (i : Nat) : Int :=
    let b := vecLaneFlat v 8 i &&& 0xFF
    if signed then laneSignedN b 8 else Int.ofNat b.toNat
  let dot8 (zBase mBase : Nat) : Int :=
    let rec go (fuel k : Nat) (acc : Int) : Int :=
      match fuel with
      | 0 => acc
      | f + 1 =>
          let a := byteVal signedN vn (zBase + k)
          let b := byteVal signedM vm (mBase + k)
          go f (k + 1) (acc + a * b)
    go 8 0 0
  let lane (idx : Nat) : UInt64 :=
    let row := idx / 2
    let col := idx % 2
    let oldWord := vWord32 vd idx
    let sum := dot8 (8 * row) (8 * col)
    signedLaneToBits (Int.ofNat oldWord.toNat + sum) 32 &&& (0xFFFFFFFF : UInt64)
  vFromWords32 (lane 0) (lane 1) (lane 2) (lane 3)

def vFmlalResult (isSub isUpper q : Bool) (vd vn vm : VReg) : VReg :=
  let lanes := if q then 4 else 2
  let baseIdx := if isUpper then lanes else 0
  let rec go (fuel i : Nat) (acc : VReg) : VReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let a16 := vecLaneFlat vn 16 (baseIdx + i)
        let b16 := vecLaneFlat vm 16 (baseIdx + i)
        let a32 := (fp16ToFloat32Bits (a16 &&& 0xFFFF).toUInt32).toUInt64
        let b32 := (fp16ToFloat32Bits (b16 &&& 0xFFFF).toUInt32).toUInt64
        let bOp := if isSub then b32 ^^^ (0x80000000 : UInt64) else b32
        let acc32 := vecLaneFlat vd 32 i &&& 0xFFFFFFFF
        let r := fmaBits 32 acc32 a32 bOp &&& 0xFFFFFFFF
        go f (i + 1) (setVecLane acc 32 i r)
  go lanes 0 {}

def vSqdmullResult (kind : VSqdmullKind) (isHigh : Bool) (srcBits : Nat)
    (vd vn vm : VReg) : VReg :=
  let dstBits := srcBits * 2
  let lanes := 128 / dstBits
  let rec go (fuel i : Nat) (acc : VReg) : VReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let idx := i + (if isHigh then lanes else 0)
        let sa := laneSignedN (vecLaneFlat vn srcBits idx) srcBits
        let sb := laneSignedN (vecLaneFlat vm srcBits idx) srcBits
        let prod := satSignedInt (2 * sa * sb) dstBits
        let val : Int :=
          match kind with
          | .sqdmull => prod
          | .sqdmlal =>
              satSignedInt (laneSignedN (vecLaneFlat vd dstBits i) dstBits + prod)
                dstBits
          | .sqdmlsl =>
              satSignedInt (laneSignedN (vecLaneFlat vd dstBits i) dstBits - prod)
                dstBits
        go f (i + 1) (setVecLane acc dstBits i (satSignedBits val dstBits))
  go lanes 0 {}

def vAddWideResult (isUnsigned subtract high : Bool) (srcBits : Nat)
    (vd vn vm : VReg) : VReg :=
  let dstBits := srcBits * 2
  let lanes := 128 / dstBits
  let srcMask := laneMaskN srcBits
  let dstMask := laneMaskN dstBits
  let rec go (fuel i : Nat) (acc : VReg) : VReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let idx := i + (if high then lanes else 0)
        let raw := vecLaneFlat vm srcBits idx &&& srcMask
        let wide := if isUnsigned then raw else signExtendN raw srcBits
        let accBits := vecLaneFlat vn dstBits i &&& dstMask
        let val :=
          if subtract then (accBits - wide) &&& dstMask
          else (accBits + wide) &&& dstMask
        go f (i + 1) (setVecLane acc dstBits i val)
  go lanes 0 vd

def vMulLongResult (isUnsigned isSub isHigh : Bool) (srcBits : Nat)
    (vd vn vm : VReg) : VReg :=
  let dstBits := srcBits * 2
  let lanes := 128 / dstBits
  let srcMask := laneMaskN srcBits
  let dstMask := laneMaskN dstBits
  let rec go (fuel i : Nat) (acc : VReg) : VReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let idx := i + (if isHigh then lanes else 0)
        let aRaw := vecLaneFlat vn srcBits idx &&& srcMask
        let bRaw := vecLaneFlat vm srcBits idx &&& srcMask
        let a := if isUnsigned then aRaw else signExtendN aRaw srcBits
        let b := if isUnsigned then bRaw else signExtendN bRaw srcBits
        let prod := (a * b) &&& dstMask
        let accBits := vecLaneFlat vd dstBits i &&& dstMask
        let val :=
          if isSub then (accBits - prod) &&& dstMask
          else (accBits + prod) &&& dstMask
        go f (i + 1) (setVecLane acc dstBits i val)
  go lanes 0 {}

def vSqdmulhIdxResult (kind : VSqdmulhKind) (bits : Nat) (q : Bool)
    (index : Nat) (vd vn vm : VReg) : VReg :=
  let totalBits := if q then 128 else 64
  let lanes := totalBits / bits
  let denom : Int := (2 : Int) ^ bits
  let half : Int := (2 : Int) ^ (bits - 1)
  let rounding := kind != .sqdmulh
  let b := vecLaneFlat vm bits index
  let rec go (fuel i : Nat) (acc : VReg) : VReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let a := vecLaneFlat vn bits i
        let prod := 2 * laneSignedN a bits * laneSignedN b bits
        let qv := (prod + (if rounding then half else 0)) / denom
        let val : Int :=
          match kind with
          | .sqdmulh | .sqrdmulh => qv
          | .sqrdmlah => laneSignedN (vecLaneFlat vd bits i) bits + qv
          | .sqrdmlsh => laneSignedN (vecLaneFlat vd bits i) bits - qv
        go f (i + 1) (setVecLane acc bits i (satSignedBits val bits))
  go lanes 0 {}

def vIntByElemResult (kind : VIntByElemKind) (bits : Nat) (q : Bool)
    (index : Nat) (vd vn vm : VReg) : VReg :=
  let lanes := (if q then 128 else 64) / bits
  let mask := laneMaskN bits
  let b := vecLaneFlat vm bits index &&& mask
  let rec go (fuel i : Nat) (acc : VReg) : VReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let a := vecLaneFlat vn bits i &&& mask
        let accBits := vecLaneFlat vd bits i &&& mask
        let prod := (a * b) &&& mask
        let val : UInt64 :=
          match kind with
          | .mul => prod
          | .mla => (accBits + prod) &&& mask
          | .mls => (accBits - prod) &&& mask
        go f (i + 1) (setVecLane acc bits i val)
  go lanes 0 {}

def vAddLongResult (isUnsigned subtract high : Bool) (srcBits : Nat)
    (vn vm : VReg) : VReg :=
  let dstBits := srcBits * 2
  let lanes := 128 / dstBits
  let srcMask := laneMaskN srcBits
  let dstMask := laneMaskN dstBits
  let rec go (fuel i : Nat) (acc : VReg) : VReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let idx := i + (if high then lanes else 0)
        let aRaw := vecLaneFlat vn srcBits idx &&& srcMask
        let bRaw := vecLaneFlat vm srcBits idx &&& srcMask
        let a := if isUnsigned then aRaw else signExtendN aRaw srcBits
        let b := if isUnsigned then bRaw else signExtendN bRaw srcBits
        let val :=
          if subtract then (a - b) &&& dstMask
          else (a + b) &&& dstMask
        go f (i + 1) (setVecLane acc dstBits i val)
  go lanes 0 {}

def vAbsDiffLongResult (isUnsigned accumulate high : Bool) (srcBits : Nat)
    (vd vn vm : VReg) : VReg :=
  let dstBits := srcBits * 2
  let lanes := 128 / dstBits
  let srcMask := laneMaskN srcBits
  let dstMask := laneMaskN dstBits
  let rec go (fuel i : Nat) (acc : VReg) : VReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let idx := i + (if high then lanes else 0)
        let aRaw := vecLaneFlat vn srcBits idx &&& srcMask
        let bRaw := vecLaneFlat vm srcBits idx &&& srcMask
        let diff : UInt64 :=
          if isUnsigned then
            if aRaw >= bRaw then aRaw - bRaw else bRaw - aRaw
          else
            let a := laneSignedN aRaw srcBits
            let b := laneSignedN bRaw srcBits
            UInt64.ofNat ((if a >= b then a - b else b - a).toNat)
        let accBits := vecLaneFlat vd dstBits i &&& dstMask
        let val :=
          if accumulate then (accBits + diff) &&& dstMask
          else diff &&& dstMask
        go f (i + 1) (setVecLane acc dstBits i val)
  go lanes 0 vd

def vSqdmulhResult (kind : VSqdmulhKind) (bits : Nat) (q : Bool)
    (vd vn vm : VReg) : VReg :=
  let totalBits := if q then 128 else 64
  let lanes := totalBits / bits
  let denom : Int := (2 : Int) ^ bits
  let half : Int := (2 : Int) ^ (bits - 1)
  let rounding := kind != .sqdmulh
  let rec go (fuel i : Nat) (acc : VReg) : VReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let a := vecLaneFlat vn bits i
        let b := vecLaneFlat vm bits i
        let prod := 2 * laneSignedN a bits * laneSignedN b bits
        let qv := (prod + (if rounding then half else 0)) / denom
        let val : Int :=
          match kind with
          | .sqdmulh | .sqrdmulh => qv
          | .sqrdmlah =>
              laneSignedN (vecLaneFlat vd bits i) bits + qv
          | .sqrdmlsh =>
              laneSignedN (vecLaneFlat vd bits i) bits - qv
        go f (i + 1) (setVecLane acc bits i (satSignedBits val bits))
  go lanes 0 {}

def vDotProdResult (isSigned indexed q : Bool) (index : Nat)
    (vd vn vm : VReg) : VReg :=
  let conv (b : UInt64) : UInt64 :=
    if isSigned then signExtendN b 8 else b
  let byte (v : VReg) (i : Nat) : UInt64 := vecLaneFlat v 8 i
  let lane (i : Nat) : UInt64 :=
    let base := i * 4
    let vmBase := if indexed then index * 4 else base
    let a0 := conv (byte vn base)
    let a1 := conv (byte vn (base + 1))
    let a2 := conv (byte vn (base + 2))
    let a3 := conv (byte vn (base + 3))
    let b0 := conv (byte vm vmBase)
    let b1 := conv (byte vm (vmBase + 1))
    let b2 := conv (byte vm (vmBase + 2))
    let b3 := conv (byte vm (vmBase + 3))
    let acc := vWord32 vd i
    (acc + a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) &&& 0xFFFFFFFF
  let w0 := lane 0
  let w1 := lane 1
  let w2 := if q then lane 2 else 0
  let w3 := if q then lane 3 else 0
  vFromWords32 w0 w1 w2 w3

def vUsdotResult (indexed q : Bool) (index : Nat)
    (vd vn vm : VReg) : VReg :=
  let byte (v : VReg) (i : Nat) : UInt64 := vecLaneFlat v 8 i &&& 0xFF
  let lane (i : Nat) : UInt64 :=
    let base := i * 4
    let vmBase := if indexed then index * 4 else base
    let a0 := byte vn base
    let a1 := byte vn (base + 1)
    let a2 := byte vn (base + 2)
    let a3 := byte vn (base + 3)
    let b0 := signExtendN (byte vm vmBase) 8
    let b1 := signExtendN (byte vm (vmBase + 1)) 8
    let b2 := signExtendN (byte vm (vmBase + 2)) 8
    let b3 := signExtendN (byte vm (vmBase + 3)) 8
    let acc := vWord32 vd i
    (acc + a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) &&& 0xFFFFFFFF
  vFromWords32 (lane 0) (lane 1)
    (if q then lane 2 else 0) (if q then lane 3 else 0)

def mteTagExcluded (exclude tag : UInt64) : Bool :=
  ((exclude >>> UInt64.ofNat (tag &&& 0xF).toNat) &&& 1) != 0

def mteNextAllowedTag (exclude tag : UInt64) : UInt64 :=
  let rec go (fuel : Nat) (t : UInt64) : UInt64 :=
    match fuel with
    | 0 => t &&& 0xF
    | f + 1 =>
        if mteTagExcluded exclude (t &&& 0xF) then go f ((t + 1) &&& 0xF)
        else t &&& 0xF
  go 16 (tag &&& 0xF)

def mteChooseNonExcludedTag (tag offset exclude0 : UInt64) : UInt64 :=
  let exclude := exclude0 &&& 0xFFFF
  if exclude == 0xFFFF then 0
  else
    let rec go (fuel : Nat) (t off : UInt64) : UInt64 :=
      match fuel with
      | 0 => t &&& 0xF
      | f + 1 =>
          if off == 0 then mteNextAllowedTag exclude t
          else
            go f (mteNextAllowedTag exclude ((t + 1) &&& 0xF))
              ((off - 1) &&& 0xF)
    go 16 (tag &&& 0xF) (offset &&& 0xF)

def mteChooseTagOrZero (s : State) (exclude0 : UInt64) :
    UInt64 × State :=
  let exclude := exclude0 &&& 0xFFFF
  if !s.mteEnabled || exclude == 0xFFFF then (0, s)
  else
    let rtag := mteChooseNonExcludedTag ((s.rgsrEl1Tag + 1) &&& 0xF) 0 exclude
    (rtag, { s with rgsrEl1Tag := rtag })

def ls64LoadRegisters (st : State) (addr : UInt64) (mem : Memory)
    (rt : Reg) : State :=
  let rec go : Nat → State → State
    | 0, acc => acc
    | n + 1, acc =>
        let acc' := go n acc
        acc'.setReg (x (rt.val + n))
          (mem.read64 (addr + UInt64.ofNat (8 * n)))
  go 8 st

def ls64StoreMemory (mem : Memory) (addr : UInt64)
    (wordAt : Nat → UInt64) : Memory :=
  let rec go : Nat → Memory → Memory
    | 0, m => m
    | n + 1, m =>
        let m' := go n m
        m'.write64 (addr + UInt64.ofNat (8 * n)) (wordAt n)
  go 8 mem

def mopsCopyMemForward (mem : Memory) (dst src : UInt64) (count : Nat) : Memory :=
  let rec go : Nat → UInt64 → Memory → Memory
    | 0, _, m => m
    | fuel + 1, off, m =>
        let d := dst + off
        let sv := src + off
        go fuel (off + 1) (m.write8 d (m.read8 sv))
  go count 0 mem

def mopsCopyMemBackward (mem : Memory) (dst src : UInt64) (count : Nat) : Memory :=
  let rec go : Nat → Memory → Memory
    | 0, m => m
    | fuel + 1, m =>
        let d := dst + UInt64.ofNat fuel
        let sv := src + UInt64.ofNat fuel
        go fuel (m.write8 d (m.read8 sv))
  go count mem

def mopsSetMem (mem : Memory) (dst : UInt64) (b : UInt8) (count : Nat) : Memory :=
  let rec go : Nat → UInt64 → Memory → Memory
    | 0, _, m => m
    | fuel + 1, off, m => go fuel (off + 1) (m.write8 (dst + off) b)
  go count 0 mem

/-- SETG* writes the allocation tag derived from the logical address tag of
    each written granule (bits [59:56] of the address). -/
def mopsSetTags (st : State) (dst : UInt64) (count : Nat) : State :=
  let granules := count / 16
  let rec go : Nat → UInt64 → State → State
    | 0, _, acc => acc
    | fuel + 1, off, acc =>
        let addr := dst + off
        go fuel (off + 16) (acc.setMteTag addr (mteTagOfAddress addr))
  go granules 0 st

/-- Decoded FEAT_MOPS execution plan for the selected Option A or Option B
    implementation (64-byte prologue/epilogue block granularity). -/
structure MopsPlan where
  kind : MopsKind
  stage : MopsStage
  options : UInt32
  rd : Reg
  rs : Reg
  rn : Reg
  forward : Bool
  /-- Clamped total size for prologue; remaining magnitude for main/epilogue. -/
  size : UInt64
  /-- Bytes touched by this stage (0..64 for prologue/epilogue, full 64-byte
      blocks for main). -/
  stageBytes : Nat
  /-- Lowest logical address of the destination/source stage range. -/
  memDst : UInt64
  memSrc : UInt64
  /-- True selects FEAT_MOPS Option A register/stage semantics; false selects
      Option B. -/
  optionA : Bool := true
deriving DecidableEq, Repr, Inhabited

inductive MopsParamResult where
  | ok (plan : MopsPlan)
  | mismatch (wrongOption : Bool)
  | alignment (far : UInt64)
deriving DecidableEq, Repr, Inhabited

/-- Validate FEAT_MOPS parameters and build the execution plan for the chosen
    implementation option. Implementation choices: a 64-byte block,
    prologue stage = min(size, 64), main stage = all full 64-byte blocks,
    epilogue stage = remaining < 64, MemStage*ZeroSizeCheck = true and
    Mem*ZeroSizeCheck = false. Option A stores remaining sizes as negative
    values (except backwards copy) and leaves Xd/Xs formatted at the end
    after the prologue; Option B keeps positive remaining counts, advances
    Xd/Xs each stage, and encodes backward copy direction in PSTATE.N. -/
def mopsBuildPlan (kind : MopsKind) (stage : MopsStage) (options : UInt32)
    (rd rs rn : Reg) (rdv rsv rnv : UInt64) (flags : Flags)
    (optionA : Bool := true) :
    MopsParamResult :=
  if stage == .prologue then
    let size :=
      match kind with
      | .cpy => mopsClampCpySize true rnv
      | .cpyf => mopsClampCpySize false rnv
      | .set => mopsClampSetSize false rnv
      | .setg => mopsClampSetSize true rnv
    if kind == .setg && mopsSetGAlignmentBad rdv size then
      .alignment rdv
    else
      let forward :=
        match kind with
        | .cpy => mopsCpyForwardDirection rdv rsv size
        | _ => true
      let stageBytes := min size.toNat mopsBlockBytes
      let memDst :=
        match kind with
        | .cpy | .cpyf =>
            if forward then rdv
            else rdv + size - UInt64.ofNat stageBytes
        | .set | .setg => rdv
      let memSrc :=
        match kind with
        | .cpy | .cpyf =>
            if forward then rsv
            else rsv + size - UInt64.ofNat stageBytes
        | .set | .setg => 0
      .ok { kind := kind, stage := stage, options := options,
            rd := rd, rs := rs, rn := rn, forward := forward,
            size := size, stageBytes := stageBytes,
            memDst := memDst, memSrc := memSrc, optionA := optionA }
  else if rnv == 0 then
    .ok { kind := kind, stage := stage, options := options,
          rd := rd, rs := rs, rn := rn, forward := true,
          size := 0, stageBytes := 0, memDst := rdv, memSrc := rsv,
          optionA := optionA }
  else if (if optionA then flags.c else !flags.c) then
    .mismatch true
  else
    let neg := (rnv >>> 63) != 0
    let mag := if neg then (0 : UInt64) - rnv else rnv
    let maxSize :=
      match kind with
      | .cpy => mopsMaxCpySize
      | .cpyf => mopsMaxBlockSize
      | .set => mopsMaxBlockSize
      | .setg => mopsMaxSetGSize
    let malformed :=
      (if optionA then
         (match kind with
          | .cpy => false
          | .cpyf => true
          | .set => true
          | .setg => true) && !neg
       else neg) ||
      mag > maxSize ||
      (stage == .epilogue && mag >= UInt64.ofNat mopsBlockBytes)
    if malformed then
      .mismatch false
    else if kind == .setg && ((rdv &&& 0xF) != 0 || (rnv &&& 0xF) != 0) then
      .alignment (if optionA then rdv + rnv else rdv)
    else
      let block := UInt64.ofNat mopsBlockBytes
      let forward :=
        match kind with
        | .cpy => if optionA then neg else !flags.n
        | .cpyf => true
        | _ => true
      let stageBytes :=
        if stage == .epilogue then mag.toNat
        else mag.toNat - (mag % block).toNat
      let memDst :=
        if optionA then
          match kind with
          | .cpy | .cpyf =>
              if forward then rdv + rnv
              else if stage == .main then rdv + UInt64.ofNat ((mag % block).toNat)
              else rdv
          | .set | .setg => rdv + rnv
        else
          match kind with
          | .cpy | .cpyf =>
              if forward then rdv
              else rdv - UInt64.ofNat stageBytes
          | .set | .setg => rdv
      let memSrc :=
        if optionA then
          match kind with
          | .cpy | .cpyf =>
              if forward then rsv + rnv
              else if stage == .main then rsv + UInt64.ofNat ((mag % block).toNat)
              else rsv
          | .set | .setg => 0
        else
          match kind with
          | .cpy | .cpyf =>
              if forward then rsv
              else rsv - UInt64.ofNat stageBytes
          | .set | .setg => 0
      .ok { kind := kind, stage := stage, options := options,
            rd := rd, rs := rs, rn := rn, forward := forward,
            size := mag, stageBytes := stageBytes,
            memDst := memDst, memSrc := memSrc, optionA := optionA }

def mopsCommitCpySuccess (s : State) (plan : MopsPlan)
    (rdv rsv rnv : UInt64) : State :=
  if !plan.optionA then
    let k := UInt64.ofNat plan.stageBytes
    match plan.stage with
    | .prologue =>
        let remaining := plan.size - k
        if plan.forward then
          let st1 :=
            (s.setReg plan.rd (rdv + k)).setReg plan.rs (rsv + k)
          { (st1.setReg plan.rn remaining) with flags := { c := true } }
        else
          let st1 :=
            (s.setReg plan.rd (rdv + plan.size - k)).setReg
              plan.rs (rsv + plan.size - k)
          { (st1.setReg plan.rn remaining) with flags := { n := true, c := true } }
    | .main | .epilogue =>
        let st1 :=
          if plan.forward then
            (s.setReg plan.rd (rdv + k)).setReg plan.rs (rsv + k)
          else
            (s.setReg plan.rd (rdv - k)).setReg plan.rs (rsv - k)
        st1.setReg plan.rn (rnv - k)
  else
    match plan.stage with
    | .prologue =>
        let remaining := plan.size - UInt64.ofNat plan.stageBytes
        if plan.forward then
          let st1 :=
            (s.setReg plan.rd (rdv + plan.size)).setReg plan.rs (rsv + plan.size)
          { (st1.setReg plan.rn ((0 : UInt64) - remaining)) with flags := {} }
        else
          { (s.setReg plan.rn remaining) with flags := {} }
    | .main | .epilogue =>
        let rnNew :=
          if plan.forward then rnv + UInt64.ofNat plan.stageBytes
          else rnv - UInt64.ofNat plan.stageBytes
        s.setReg plan.rn rnNew

/-- UpdateCpyRegisters(fault=TRUE) for Option A/B. Prologue faults undo the
    formatting so re-execution resumes at the first byte not copied. -/
def mopsCommitCpyFault (s : State) (plan : MopsPlan)
    (rdv rsv rnv : UInt64) (copied : Nat) : State :=
  let k := UInt64.ofNat copied
  if !plan.optionA then
    match plan.stage with
    | .prologue =>
        if plan.forward then
          let st1 :=
            (s.setReg plan.rd (rdv + k)).setReg plan.rs (rsv + k)
          st1.setReg plan.rn (plan.size - k)
        else
          s.setReg plan.rn (plan.size - k)
    | .main | .epilogue =>
        let st1 :=
          if plan.forward then
            (s.setReg plan.rd (rdv + k)).setReg plan.rs (rsv + k)
          else
            (s.setReg plan.rd (rdv - k)).setReg plan.rs (rsv - k)
        st1.setReg plan.rn (rnv - k)
  else
    match plan.stage with
    | .prologue =>
        if plan.forward then
          let st1 :=
            (s.setReg plan.rd (rdv + k)).setReg plan.rs (rsv + k)
          st1.setReg plan.rn (plan.size - k)
        else
          s.setReg plan.rn (plan.size - k)
    | .main | .epilogue =>
        let rnNew :=
          if plan.forward then rnv + k
          else rnv - k
        s.setReg plan.rn rnNew

def mopsCommitSetSuccess (s : State) (plan : MopsPlan)
    (rdv rnv : UInt64) : State :=
  if !plan.optionA then
    let k := UInt64.ofNat plan.stageBytes
    match plan.stage with
    | .prologue =>
        let remaining := plan.size - k
        let st1 := s.setReg plan.rd (rdv + k)
        { (st1.setReg plan.rn remaining) with flags := { c := true } }
    | .main | .epilogue =>
        let st1 := s.setReg plan.rd (rdv + k)
        st1.setReg plan.rn (rnv - k)
  else
    match plan.stage with
    | .prologue =>
        let remaining := plan.size - UInt64.ofNat plan.stageBytes
        let st1 := s.setReg plan.rd (rdv + plan.size)
        { (st1.setReg plan.rn ((0 : UInt64) - remaining)) with flags := {} }
    | .main | .epilogue =>
        s.setReg plan.rn (rnv + UInt64.ofNat plan.stageBytes)

/-- UpdateSetRegisters(fault=TRUE) for Option A/B. -/
def mopsCommitSetFault (s : State) (plan : MopsPlan)
    (rdv rnv : UInt64) (copied : Nat) : State :=
  let k := UInt64.ofNat copied
  if !plan.optionA then
    let st1 := s.setReg plan.rd (rdv + k)
    match plan.stage with
    | .prologue =>
        st1.setReg plan.rn (plan.size - k)
    | .main | .epilogue =>
        st1.setReg plan.rn (rnv - k)
  else
    match plan.stage with
    | .prologue =>
        let st1 := s.setReg plan.rd (rdv + k)
        st1.setReg plan.rn (plan.size - k)
    | .main | .epilogue =>
        s.setReg plan.rn (rnv + k)

/-- Update the deterministic FEAT_MOPS cache timing model for a completed
    stage. Copy reads precede writes in the architectural block sequence;
    options bit[3]/bit[2] mark non-temporal copy reads/writes and bit[1] marks
    non-temporal set writes. -/
def MopsPlan.updateCache (plan : MopsPlan) (c : MopsCacheState) :
    MopsCacheState :=
  if plan.stageBytes == 0 then c
  else
    let readTemporal :=
      match plan.kind with
      | .cpy | .cpyf => (plan.options &&& mopsCpyReadNtBit) == 0
      | .set | .setg => true
    let writeTemporal :=
      match plan.kind with
      | .cpy | .cpyf => (plan.options &&& mopsCpyWriteNtBit) == 0
      | .set | .setg => (plan.options &&& mopsSetNtBit) == 0
    let c1 :=
      match plan.kind with
      | .cpy | .cpyf =>
          c.accessRange plan.memSrc plan.stageBytes plan.forward
            readTemporal false
      | .set | .setg => c
    c1.accessRange plan.memDst plan.stageBytes plan.forward writeTemporal true

def mopsExecPlan (s : State) (plan : MopsPlan) : State :=
  let rdv := s.getReg plan.rd
  let rsv := s.getReg plan.rs
  let rnv := s.getReg plan.rn
  let cache' := plan.updateCache s.mopsCache
  match plan.kind with
  | .cpy | .cpyf =>
      let mem' :=
        if plan.forward then
          mopsCopyMemForward s.mem plan.memDst plan.memSrc plan.stageBytes
        else
          mopsCopyMemBackward s.mem plan.memDst plan.memSrc plan.stageBytes
      mopsCommitCpySuccess { s with mem := mem', mopsCache := cache' }
        plan rdv rsv rnv
  | .set =>
      let dataByte := UInt8.ofNat ((s.getReg plan.rs &&& 0xFF).toNat)
      let mem' := mopsSetMem s.mem plan.memDst dataByte plan.stageBytes
      mopsCommitSetSuccess { s with mem := mem', mopsCache := cache' }
        plan rdv rnv
  | .setg =>
      let dataByte := UInt8.ofNat ((s.getReg plan.rs &&& 0xFF).toNat)
      let mem' := mopsSetMem s.mem plan.memDst dataByte plan.stageBytes
      let st1 := mopsSetTags { s with mem := mem', mopsCache := cache' }
        plan.memDst plan.stageBytes
      mopsCommitSetSuccess st1 plan rdv rnv

def mopsExecCpyStage (s : State) (isMove : Bool) (stage : MopsStage)
    (rd rs rn : Reg) : State :=
  let kind := if isMove then MopsKind.cpy else MopsKind.cpyf
  match mopsBuildPlan kind stage 0 rd rs rn
      (s.getReg rd) (s.getReg rs) (s.getReg rn) s.flags s.mopsOptionA with
  | .ok plan => mopsExecPlan s plan
  | _ => s

def mopsExecSetStage (s : State) (isSetG : Bool) (stage : MopsStage)
    (rd rs rn : Reg) : State :=
  let kind := if isSetG then MopsKind.setg else MopsKind.set
  match mopsBuildPlan kind stage 0 rd rs rn
      (s.getReg rd) (s.getReg rs) (s.getReg rn) s.flags s.mopsOptionA with
  | .ok plan => mopsExecPlan s plan
  | _ => s

def sveFpCrossZ (vl : Nat) (op : SveFpCrossOp) (sFromD : Bool)
    (pred : PReg) (zd zn : ZReg) : ZReg :=
  let lanes := vl / 64
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred 8 i then
          if sFromD then
            let src64 := zn.getLane 64 i
            let r : UInt64 :=
              match op with
              | .fcvt =>
                  (bitsFloat32 (Float.toFloat32 (floatBits src64))).toUInt64
              | .scvtf =>
                  (bitsFloat32 (Float.toFloat32
                    (Float.ofInt (laneSignedN src64 64)))).toUInt64
              | .ucvtf =>
                  (bitsFloat32 (Float.toFloat32
                    (Float.ofInt (src64.toNat : Int)))).toUInt64
              | .fcvtzs => fpToSignedBits (floatBits src64)
              | .fcvtzu => Float.toUInt64 (floatBits src64) &&& 0xFFFFFFFF
            go fuel (i + 1) (acc.setLane 64 i r)
          else
            let src32 := zn.getLane 64 i &&& 0xFFFFFFFF
            let r : UInt64 :=
              match op with
              | .fcvt =>
                  bitsFloat (Float32.toFloat (float32Bits src32.toUInt32))
              | .scvtf =>
                  bitsFloat (Float.ofInt (laneSignedN src32 32))
              | .ucvtf =>
                  bitsFloat (Float.ofInt (src32.toNat : Int))
              | .fcvtzs =>
                  fpToSignedBits (Float32.toFloat (float32Bits src32.toUInt32))
              | .fcvtzu =>
                  Float.toUInt64 (Float32.toFloat (float32Bits src32.toUInt32))
            go fuel (i + 1) (acc.setLane 64 i r)
        else go fuel (i + 1) acc
  go lanes 0 zd

def sveImmMinMaxZ (signed isMax : Bool) (bits vl : Nat) (imm8 : UInt32)
    (zn : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let immBits : UInt64 :=
    if signed then
      signedLaneToBits (sextBits (imm8 &&& 0xFF) 8) bits &&& mask
    else (imm8 &&& 0xFF).toUInt64 &&& mask
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let a := zn.getLane bits i
        let r :=
          if signed then
            let sa := laneSignedN a bits
            let sb := laneSignedN immBits bits
            if isMax then
              (if sa >= sb then a &&& mask else immBits)
            else
              (if sa <= sb then a &&& mask else immBits)
          else
            let ua := a &&& mask
            let ub := immBits
            if isMax then (if ua >= ub then ua else ub)
            else (if ua <= ub then ua else ub)
        go fuel (i + 1) (acc.setLane bits i r)
  go lanes 0 ZReg.zero

def sveMovImmZ (bits vl : Nat) (imm8 : UInt32) (shift8 : Bool) : ZReg :=
  let mask := laneMaskN bits
  let raw := sextBits (imm8 &&& 0xFF) 8
  let value := if shift8 then raw * 256 else raw
  sveReplicateZ bits vl (signedLaneToBits value bits &&& mask)

def svePredLogicApply (op : SvePredLogicKind) (pg pn pm : PReg) (vl : Nat) : PReg :=
  let full := svePtrueMask 31 8 vl
  let g := full.bitAnd pg
  let n := full.bitAnd pn
  let m := full.bitAnd pm
  let r :=
    match op with
    | .and => n.bitAnd m
    | .orr => n.bitOr m
    | .eor => n.bitXor m
    | .bic => n.bitAndNot m
    | .nand => full.bitAndNot (n.bitAnd m)
    | .nor => full.bitAndNot (n.bitOr m)
    | .orn => n.bitOr (full.bitAndNot m)
  g.bitAnd r

def svePredCopyGroup (src acc : PReg) (eb srcGroup dstGroup : Nat) : PReg :=
  let rec go : Nat → Nat → PReg → PReg
    | 0, _, a => a
    | fuel + 1, j, a =>
        let a' :=
          if src.getBit (srcGroup * eb + j) then
            a.setBit (dstGroup * eb + j)
          else a
        go fuel (j + 1) a'
  go eb 0 acc

def svePredPermute (kind : SvePermKind) (bits vl : Nat)
    (pn pm : PReg) : PReg :=
  let lanes := vl / bits
  let half := lanes / 2
  let eb := bits / 8
  let rec go : Nat → Nat → PReg → PReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let srcGroup : Nat :=
          match kind with
          | .zip1 => if i % 2 == 0 then i / 2 else i / 2
          | .zip2 => half + i / 2
          | .uzp1 => if i < half then 2 * i else 2 * (i - half)
          | .uzp2 => if i < half then 2 * i + 1 else 2 * (i - half) + 1
          | .trn1 => if i % 2 == 0 then i else i - 1
          | .trn2 => if i % 2 == 0 then i + 1 else i
        let src : PReg :=
          match kind with
          | .zip1 => if i % 2 == 0 then pn else pm
          | .zip2 => if i % 2 == 0 then pn else pm
          | .uzp1 => if i < half then pn else pm
          | .uzp2 => if i < half then pn else pm
          | .trn1 => if i % 2 == 0 then pn else pm
          | .trn2 => if i % 2 == 0 then pn else pm
        go fuel (i + 1) (svePredCopyGroup src acc eb srcGroup i)
  go lanes 0 PReg.zero

def svePredRev (bits vl : Nat) (pn : PReg) : PReg :=
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → PReg → PReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        go fuel (i + 1) (svePredCopyGroup pn acc eb (lanes - 1 - i) i)
  go lanes 0 PReg.zero

def sveReduceAddZ (unsigned : Bool) (bits vl : Nat) (pred : PReg)
    (z : ZReg) : UInt64 :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let eb := bits / 8
  if unsigned then
    let rec goU : Nat → Nat → UInt64 → UInt64
      | 0, _, acc => acc
      | fuel + 1, i, acc =>
          if svePredLane pred eb i then
            goU fuel (i + 1) (acc + (z.getLane bits i &&& mask))
          else goU fuel (i + 1) acc
    goU lanes 0 0
  else
    let rec goS : Nat → Nat → Int → Int
      | 0, _, acc => acc
      | fuel + 1, i, acc =>
          if svePredLane pred eb i then
            goS fuel (i + 1) (acc + laneSignedN (z.getLane bits i) bits)
          else goS fuel (i + 1) acc
    signedLaneToBits (goS lanes 0 0) 64

def sveBrkMask (isAfter : Bool) (vl : Nat) (pg pn : PReg) : PReg :=
  let rec go : Nat → Nat → Bool → PReg → PReg
    | 0, _, _, acc => acc
    | fuel + 1, i, broken, acc =>
        if svePredLane pg 1 i then
          if broken then go fuel (i + 1) true acc
          else if svePredLane pn 1 i then
            if isAfter then go fuel (i + 1) true (acc.setBit i)
            else go fuel (i + 1) true acc
          else go fuel (i + 1) false (acc.setBit i)
        else go fuel (i + 1) broken acc
  go vl 0 false PReg.zero

/-- BRKPA/BRKPB: break propagation across active predicate elements. -/
def svePredBreakPropMask (excludeFirst : Bool) (vl : Nat)
    (pg pn pm : PReg) : PReg :=
  let elements := vl / 8
  if !svePredLastActiveBit pg pn 1 elements then PReg.zero
  else
    let rec go : Nat → Nat → Bool → PReg → PReg
      | 0, _, _, acc => acc
      | fuel + 1, i, active, acc =>
          if svePredLane pg 1 i then
            let nextActive := active && !svePredLane pm 1 i
            let setHere := if excludeFirst then nextActive else active
            go fuel (i + 1) nextActive (if setHere then acc.setBit i else acc)
          else go fuel (i + 1) active acc
    go elements 0 true PReg.zero

/-- BRKN: propagate the last active predicate bit to the destination predicate. -/
def svePredBreakNextMask (vl : Nat) (pg pn pd : PReg) : PReg :=
  let elements := vl / 8
  if svePredLastActiveBit pg pn 1 elements then pd else PReg.zero

/-- Apply a predicate break variant, returning the result predicate and an
    optional PredTest flag mask when the instruction sets PSTATE flags. -/
def svePredBreakApply (kind : SvePredBreakKind) (vl : Nat)
    (pd pg pn pm : PReg) : PReg × Option PReg :=
  match kind with
  | .brkas => (sveBrkMask true vl pg pn, some pg)
  | .brkbs => (sveBrkMask false vl pg pn, some pg)
  | .brkpa => (svePredBreakPropMask false vl pg pn pm, none)
  | .brkpb => (svePredBreakPropMask true vl pg pn pm, none)
  | .brkpas => (svePredBreakPropMask false vl pg pn pm, some pg)
  | .brkpbs => (svePredBreakPropMask true vl pg pn pm, some pg)
  | .brkn => (svePredBreakNextMask vl pg pn pd, none)
  | .brkns =>
      (svePredBreakNextMask vl pg pn pd, some (svePtrueMask 31 8 vl))

/-- SVE LASTP: index of the last active and true predicate element, or -1. -/
def sveLastpIndex (bits vl : Nat) (pg pn : PReg) : Int :=
  let eb := bits / 8
  let elements := vl / bits
  let rec go : Nat → Int
    | 0 => -1
    | n + 1 =>
        if svePredLane pg eb n && svePredLane pn eb n then (n : Int)
        else go n
  go elements

/-- SVE2p2 FIRSTP: index of the first active and true predicate element. -/
def sveFirstpIndex (bits vl : Nat) (pg pn : PReg) : Int :=
  let eb := bits / 8
  let elements := vl / bits
  let rec go : Nat → Nat → Int
    | 0, _ => -1
    | n + 1, idx =>
        if svePredLane pg eb idx && svePredLane pn eb idx then (idx : Int)
        else go n (idx + 1)
  go elements 0

/-- SVE PUNPKLO/PUNPKHI: unpack low/high half of a B predicate into even
    bit positions of a wider predicate element layout. -/
def svePredUnpkMask (hi : Bool) (vl : Nat) (pn : PReg) : PReg :=
  let elements := vl / 16
  let rec go : Nat → Nat → PReg → PReg
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
        let srcIdx := if hi then e + elements else e
        let acc' := if svePredLane pn 1 srcIdx then acc.setBit (2 * e)
          else acc
        go fuel (e + 1) acc'
  go elements 0 PReg.zero

/-- SVE CNOT boolean inversion with merging or zeroing predication. -/
def sveCnotZ (merging : Bool) (bits vl : Nat) (pred : PReg)
    (zd zn : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let eb := bits / 8
  let acc0 := if merging then zd else ZReg.zero
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let src := zn.getLane bits i &&& mask
          let r : UInt64 := if src == 0 then 1 else 0
          go fuel (i + 1) (acc.setLane bits i r)
        else go fuel (i + 1) acc
  go lanes 0 acc0

def sveShiftZ (kind : SveShiftKind) (bits vl : Nat) (amount : UInt32)
    (zn : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let sh := amount.toNat
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let v := zn.getLane bits i
        let r :=
          match kind with
          | .lsl => if sh >= bits then 0 else (v <<< UInt64.ofNat sh) &&& mask
          | .lsr => if sh >= bits then 0 else (v >>> UInt64.ofNat sh) &&& mask
          | .asr =>
              if sh >= bits then
                if ((v >>> UInt64.ofNat (bits - 1)) &&& 1) != 0 then mask else 0
              else (asr64 (signExtendN v bits) sh) &&& mask
        go fuel (i + 1) (acc.setLane bits i r)
  go lanes 0 ZReg.zero

def sveAbdZ (unsigned : Bool) (bits vl : Nat) (pred : PReg)
    (zd zm : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let a := zd.getLane bits i &&& mask
          let b := zm.getLane bits i &&& mask
          let r : UInt64 :=
            if unsigned then
              if a >= b then a - b else b - a
            else
              let sa := laneSignedN a bits
              let sb := laneSignedN b bits
              UInt64.ofInt (if sa >= sb then sa - sb else sb - sa) &&& mask
          go fuel (i + 1) (acc.setLane bits i r)
        else go fuel (i + 1) acc
  go lanes 0 zd

def svePmulByteAux (a b : UInt64) : Nat → Nat → UInt64 → UInt64
  | 0, _, acc => acc &&& 0xFF
  | n + 1, i, acc =>
      let acc' :=
        if ((b >>> UInt64.ofNat i) &&& 1) != 0 then
          acc ^^^ (a <<< UInt64.ofNat i)
        else acc
      svePmulByteAux a b n (i + 1) acc'

def svePmulByte (a b : UInt64) : UInt64 :=
  svePmulByteAux (a &&& 0xFF) (b &&& 0xFF) 8 0 0

def sveTblZ (vl : Nat) (numTables : UInt32) (zn zn2 zm : ZReg) : ZReg :=
  let lanes := vl / 8
  let maxIdx := numTables.toNat * 16
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let idx := (zm.getLane 8 i).toNat
        let v : UInt64 :=
          if idx < 16 then zn.getLane 8 idx
          else if idx < maxIdx && numTables >= 2 then zn2.getLane 8 (idx - 16)
          else 0
        go fuel (i + 1) (acc.setLane 8 i v)
  go lanes 0 ZReg.zero

def svePmulZ (vl : Nat) (zn zm : ZReg) : ZReg :=
  let lanes := vl / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let a := zn.getLane 8 i
        let b := zm.getLane 8 i
        go fuel (i + 1) (acc.setLane 8 i (svePmulByte a b))
  go lanes 0 ZReg.zero

def floorDivIntNat (v : Int) (d : Nat) : Int :=
  if v >= 0 then v / (d : Int)
  else -((-v + (d : Int) - 1) / (d : Int))

def vShiftVecRoundLane (unsigned : Bool) (bits : Nat) (x y : UInt64) : UInt64 :=
  let sh := laneSignedN y bits
  let mask := laneMaskN bits
  if sh >= 0 then
    if sh.toNat >= bits then 0 else lsl64 x sh.toNat &&& mask
  else
    let n := (-sh).toNat
    if n >= bits then
      if unsigned && n == bits then (x >>> UInt64.ofNat (bits - 1)) &&& 1
      else 0
    else
      let roundAdd : Nat := (1 : Nat) <<< (n - 1)
      let denom : Nat := (1 : Nat) <<< n
      if unsigned then
        let sum : Nat := (x &&& mask).toNat + roundAdd
        UInt64.ofNat (sum / denom) &&& mask
      else
        let v := laneSignedN x bits
        let r := floorDivIntNat (v + (roundAdd : Int)) denom
        signedLaneToBits r bits &&& mask

def vShiftVecRoundResult (unsigned : Bool) (size : VecSize)
    (rn rm : VReg) : VReg :=
  let bits := vecSizeBits size
  vecMap2 size (vShiftVecRoundLane unsigned bits) rn rm

def vHAddSubLane (kind : VHAddSubKind) (bits : Nat) (x y : UInt64) : UInt64 :=
  let isUnsigned : Bool :=
    kind == .uhadd || kind == .urhadd || kind == .uhsub
  let isSub : Bool := kind == .shsub || kind == .uhsub
  let rounding : Bool := kind == .srhadd || kind == .urhadd
  let a : Int :=
    if isUnsigned then ((x &&& laneMaskN bits).toNat : Int)
    else laneSignedN x bits
  let b : Int :=
    if isUnsigned then ((y &&& laneMaskN bits).toNat : Int)
    else laneSignedN y bits
  let raw := if isSub then a - b else a + b
  let adj := if rounding then raw + 1 else raw
  signedLaneToBits (floorDivIntNat adj 2) bits &&& laneMaskN bits

def sveRoundShiftZ (unsigned : Bool) (bits vl : Nat) (pred : PReg)
    (zd : ZReg) (amount : Nat) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let eb := bits / 8
  let half : Nat := if amount == 0 then 0 else (1 : Nat) <<< (amount - 1)
  let denom : Nat := (1 : Nat) <<< amount
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let a := zd.getLane bits i &&& mask
          let r : UInt64 :=
            if unsigned then
              let ua := a.toNat
              UInt64.ofNat ((ua + half) / denom) &&& mask
            else
              let sa := laneSignedN a bits
              signedLaneToBits (floorDivIntNat (sa + (half : Int)) denom) bits &&& mask
          go fuel (i + 1) (acc.setLane bits i r)
        else go fuel (i + 1) acc
  go lanes 0 zd

def sveRoundShiftAccZ (unsigned : Bool) (bits vl : Nat)
    (zd zn : ZReg) (amount : Nat) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let half : Nat := if amount == 0 then 0 else (1 : Nat) <<< (amount - 1)
  let denom : Nat := (1 : Nat) <<< amount
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let d := zd.getLane bits i &&& mask
        let a := zn.getLane bits i &&& mask
        let shifted : UInt64 :=
          if unsigned then
            UInt64.ofNat ((a.toNat + half) / denom) &&& mask
          else
            let sa := laneSignedN a bits
            signedLaneToBits (floorDivIntNat (sa + (half : Int)) denom) bits &&& mask
        let r := (d + shifted) &&& mask
        go fuel (i + 1) (acc.setLane bits i r)
  go lanes 0 zd

def sveShiftInsertZ (isSli : Bool) (bits vl : Nat)
    (zd zn : ZReg) (amount : Nat) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let d := zd.getLane bits i &&& mask
        let s := zn.getLane bits i &&& mask
        let r : UInt64 :=
          if isSli then
            let lowMask := laneMaskN amount
            ((d &&& lowMask) ||| ((s <<< UInt64.ofNat amount) &&& mask)) &&& mask
          else
            let keepBits := bits - amount
            let replaceMask := laneMaskN keepBits
            let keepMask := mask &&& ~~~replaceMask
            let shifted :=
              if amount >= bits then 0 else (s >>> UInt64.ofNat amount) &&& replaceMask
            ((d &&& keepMask) ||| shifted) &&& mask
        go fuel (i + 1) (acc.setLane bits i r)
  go lanes 0 zd

def sveRshlZ (unsigned : Bool) (bits vl : Nat) (pred : PReg)
    (zd zm : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let a := zd.getLane bits i &&& mask
          let s := laneSignedN (zm.getLane bits i) bits
          let r : UInt64 :=
            if s >= 0 then
              let k := s.toNat
              if k >= bits then 0 else (a <<< UInt64.ofNat k) &&& mask
            else
              let k := (-s).toNat
              if unsigned then
                if k > bits then 0
                else
                  let half : Nat := (1 : Nat) <<< (k - 1)
                  let q := ((a &&& mask).toNat + half) / ((1 : Nat) <<< k)
                  UInt64.ofNat q &&& mask
              else
                if k >= bits then 0
                else
                  let half : Nat := (1 : Nat) <<< (k - 1)
                  let q := floorDivIntNat
                    (laneSignedN a bits + (half : Int)) ((1 : Nat) <<< k)
                  signedLaneToBits q bits &&& mask
          go fuel (i + 1) (acc.setLane bits i r)
        else go fuel (i + 1) acc
  go lanes 0 zd

def sveVarShiftZ (kind : SveShiftKind) (bits vl : Nat) (pred : PReg)
    (zd zm : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let a := zd.getLane bits i &&& mask
          let b := zm.getLane bits i
          let sh := b.toNat
          let r : UInt64 :=
            match kind with
            | .lsl => if sh >= bits then 0 else (a <<< UInt64.ofNat sh) &&& mask
            | .lsr => if sh >= bits then 0 else (a >>> UInt64.ofNat sh) &&& mask
            | .asr =>
                if sh >= bits then
                  if ((a >>> UInt64.ofNat (bits - 1)) &&& 1) != 0 then mask else 0
                else (asr64 (signExtendN a bits) sh) &&& mask
          go fuel (i + 1) (acc.setLane bits i r)
        else go fuel (i + 1) acc
  go lanes 0 zd

def sveTbxZ (bits vl : Nat) (zd zn zm : ZReg) : ZReg :=
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let idx := (zm.getLane bits i).toNat
        let v : UInt64 :=
          if idx < lanes then zn.getLane bits idx else zd.getLane bits i
        go fuel (i + 1) (acc.setLane bits i v)
  go lanes 0 zd

def sveMulZ (bits vl : Nat) (zn zm : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let a := zn.getLane bits i
        let b := zm.getLane bits i
        let r := (a * b) &&& mask
        go fuel (i + 1) (acc.setLane bits i r)
  go lanes 0 ZReg.zero

def sveFpBinZ (bits vl : Nat) (op : VecFpBinKind) (zn zm : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let size : VecSize :=
    if bits == 16 then .h8 else if bits == 32 then .s4 else .d2
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let a := zn.getLane bits i
        let b := zm.getLane bits i
        let r := (vecFpBinLane size op a b) &&& mask
        go fuel (i + 1) (acc.setLane bits i r)
  go lanes 0 ZReg.zero

def sveCmpMask (kind : SveCmpKind) (bits vl : Nat) (pred : PReg)
    (zn zm : ZReg) : PReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → PReg → PReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let a := zn.getLane bits i &&& mask
          let b := zm.getLane bits i &&& mask
          let cond :=
            match kind with
            | .eq => a == b
            | .ne => a != b
            | .gt => laneSignedN a bits > laneSignedN b bits
            | .ge => laneSignedN a bits >= laneSignedN b bits
            | .hi => a > b
            | .hs => a >= b
            | .lt => laneSignedN a bits < laneSignedN b bits
            | .le => laneSignedN a bits <= laneSignedN b bits
            | .lo => a < b
            | .ls => a <= b
          go fuel (i + 1) (if cond then acc.setBit (i * eb) else acc)
        else go fuel (i + 1) acc
  go lanes 0 PReg.zero

def sveCmpImmMask (kind : SveCmpKind) (unsigned : Bool) (bits vl : Nat)
    (pred : PReg) (zn : ZReg) (imm : UInt32) : PReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let eb := bits / 8
  let uimm : UInt64 := UInt64.ofNat ((imm &&& 0x7F).toNat)
  let simm : Int := sextBits (imm &&& 0x1F) 5
  let rec go : Nat → Nat → PReg → PReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let a := zn.getLane bits i &&& mask
          let cond :=
            if unsigned then
              match kind with
              | .eq => a == uimm
              | .ne => a != uimm
              | .ge => a >= uimm
              | .gt => a > uimm
              | .lt => a < uimm
              | .le => a <= uimm
              | .hi => a > uimm
              | .hs => a >= uimm
              | .lo => a < uimm
              | .ls => a <= uimm
            else
              let s := laneSignedN a bits
              match kind with
              | .eq => s == simm
              | .ne => s != simm
              | .ge => s >= simm
              | .gt => s > simm
              | .lt => s < simm
              | .le => s <= simm
              | .hi => s > simm
              | .hs => s >= simm
              | .lo => s < simm
              | .ls => s <= simm
          go fuel (i + 1) (if cond then acc.setBit (i * eb) else acc)
        else go fuel (i + 1) acc
  go lanes 0 PReg.zero

def sveCmpWideMask (kind : SveCmpKind) (bits vl : Nat)
    (pred : PReg) (zn zm : ZReg) : PReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let eb := bits / 8
  let perWide := 64 / bits
  let rec go : Nat → Nat → PReg → PReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let a := zn.getLane bits i &&& mask
          let wide := zm.getLane 64 (i / perWide)
          let cond :=
            match kind with
            | .eq => signExtendN a bits == wide
            | .ne => signExtendN a bits != wide
            | .ge => laneSignedN a bits >= laneSignedN wide 64
            | .gt => laneSignedN a bits > laneSignedN wide 64
            | .lt => laneSignedN a bits < laneSignedN wide 64
            | .le => laneSignedN a bits <= laneSignedN wide 64
            | .hi => a > wide
            | .hs => a >= wide
            | .lo => a < wide
            | .ls => a <= wide
          go fuel (i + 1) (if cond then acc.setBit (i * eb) else acc)
        else go fuel (i + 1) acc
  go lanes 0 PReg.zero

def sveFpCmpZeroMask (kind : SveFpCmpKind) (bits vl : Nat)
    (pred : PReg) (zn : ZReg) : PReg :=
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → PReg → PReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let a := zn.getLane bits i
          let cond :=
            if bits == 64 then
              let fa := floatBits a
              let nan := Float.isNaN fa
              match kind with
              | .eq => !nan && fa == 0
              | .ne => nan || fa != 0
              | .ge => !nan && fa >= 0
              | .gt => !nan && fa > 0
              | .lt => !nan && fa < 0
              | .le => !nan && fa <= 0
              | .uo => nan
              | _ => false
            else
              let fbits := if bits == 16 then fp16ToFloat32Bits a.toUInt32 else a.toUInt32
              let fa := float32Bits fbits
              let nan := Float32.isNaN fa
              let x := Float32.toFloat fa
              match kind with
              | .eq => !nan && x == 0
              | .ne => nan || x != 0
              | .ge => !nan && x >= 0
              | .gt => !nan && x > 0
              | .lt => !nan && x < 0
              | .le => !nan && x <= 0
              | .uo => nan
              | _ => false
          go fuel (i + 1) (if cond then acc.setBit (i * eb) else acc)
        else go fuel (i + 1) acc
  go lanes 0 PReg.zero

def sveSignedQuot (a b : Int) : Int :=
  if b == 0 then 0
  else
    let q := Int.ofNat (a.natAbs / b.natAbs)
    if (a < 0) != (b < 0) then -q else q

def sveDivLane (unsigned : Bool) (bits : Nat) (a b : UInt64) : UInt64 :=
  let mask := laneMaskN bits
  if unsigned then
    let ua := a &&& mask
    let ub := b &&& mask
    if ub == 0 then 0 else (ua / ub) &&& mask
  else
    let sa := laneSignedN a bits
    let sb := laneSignedN b bits
    if sb == 0 then 0
    else (signedLaneToBits (sveSignedQuot sa sb) bits) &&& mask

def sveDivZ (unsigned : Bool) (bits vl : Nat) (pred : PReg)
    (zd zm : ZReg) : ZReg :=
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let a := acc.getLane bits i
          let b := zm.getLane bits i
          go fuel (i + 1) (acc.setLane bits i (sveDivLane unsigned bits a b))
        else go fuel (i + 1) acc
  go lanes 0 zd

/-- SVE reversed variable shifts: first source is the shift count,
    second source is the value shifted, result overwrites first source. -/
def sveVarShiftRevZ (kind : SveShiftKind) (bits vl : Nat) (pred : PReg)
    (zd zm : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let sh := (zd.getLane bits i &&& mask).toNat
          let a := zm.getLane bits i &&& mask
          let r : UInt64 :=
            match kind with
            | .lsl => if sh >= bits then 0 else (a <<< UInt64.ofNat sh) &&& mask
            | .lsr => if sh >= bits then 0 else (a >>> UInt64.ofNat sh) &&& mask
            | .asr =>
                if sh >= bits then
                  if ((a >>> UInt64.ofNat (bits - 1)) &&& 1) != 0 then mask else 0
                else (asr64 (signExtendN a bits) sh) &&& mask
          go fuel (i + 1) (acc.setLane bits i r)
        else go fuel (i + 1) acc
  go lanes 0 zd

/-- SVE reversed division: first source is the divisor, second source is
    the dividend. -/
def sveDivRevZ (unsigned : Bool) (bits vl : Nat) (pred : PReg)
    (zd zm : ZReg) : ZReg :=
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let divisor := zd.getLane bits i
          let dividend := zm.getLane bits i
          go fuel (i + 1)
            (acc.setLane bits i (sveDivLane unsigned bits dividend divisor))
        else go fuel (i + 1) acc
  go lanes 0 zd

/-- SVE ASRD: signed arithmetic shift right with rounding toward zero. -/
def sveAsrdZ (bits vl : Nat) (pred : PReg) (zd : ZReg)
    (amount : Nat) : ZReg :=
  let lanes := vl / bits
  let eb := bits / 8
  let mask := laneMaskN bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let sx := laneSignedN (acc.getLane bits i) bits
          let q := sveSignedQuot sx (Int.ofNat ((1 : Nat) <<< amount))
          go fuel (i + 1)
            (acc.setLane bits i (signedLaneToBits q bits &&& mask))
        else go fuel (i + 1) acc
  go lanes 0 zd

def sveCdotTermAt (srcBits : Nat) (rot : UInt32) (zn zm : ZReg)
    (base i : Nat) : Int :=
  let selA : Nat := (rot &&& (1 : UInt32)).toNat
  let selB : Nat := 1 - selA
  let idx := base + 2 * i
  let r := laneSignedN (zn.getLane srcBits idx) srcBits
  let im := laneSignedN (zn.getLane srcBits (idx + 1)) srcBits
  let a := laneSignedN (zm.getLane srcBits (idx + selA)) srcBits
  let b := laneSignedN (zm.getLane srcBits (idx + selB)) srcBits
  let subI := (rot &&& (1 : UInt32)) == ((rot >>> 1) &&& (1 : UInt32))
  if subI then r * a - im * b else r * a + im * b

/-- SVE2 CDOT (vectors) complex integer dot product. -/
def sveCdotZ (bits vl : Nat) (rot : UInt32)
    (zda zn zm : ZReg) : ZReg :=
  let srcBits := bits / 4
  let lanes := vl / bits
  let mask := laneMaskN bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
        let base := laneSignedN (zda.getLane bits e) bits
        let res := base + sveCdotTermAt srcBits rot zn zm (4 * e) 0 +
          sveCdotTermAt srcBits rot zn zm (4 * e) 1
        go fuel (e + 1)
          (acc.setLane bits e (signedLaneToBits res bits &&& mask))
  go lanes 0 zda

/-- SVE2 CDOT (indexed) complex integer dot product. -/
def sveCdotIdxZ (bits vl : Nat) (index rot : UInt32)
    (zda zn zm : ZReg) : ZReg :=
  let srcBits := bits / 4
  let lanes := vl / bits
  let seg := 128 / bits
  let mask := laneMaskN bits
  let idxN := index.toNat
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
        let s := (e - (e % seg)) + idxN
        let base := laneSignedN (zda.getLane bits e) bits
        let res := base + sveCdotTermAt srcBits rot zn zm (4 * s) 0 +
          sveCdotTermAt srcBits rot zn zm (4 * s) 1
        go fuel (e + 1)
          (acc.setLane bits e (signedLaneToBits res bits &&& mask))
  go lanes 0 zda

/-- SVE2 CMLA (indexed) complex integer multiply-add. -/
def sveCmlaIdxZ (bits vl : Nat) (index rot : UInt32)
    (zda zn zm : ZReg) : ZReg :=
  let pairs := vl / (2 * bits)
  let seg := 128 / (2 * bits)
  let mask := laneMaskN bits
  let idxN := index.toNat
  let selA : Nat := (rot &&& (1 : UInt32)).toNat
  let selB : Nat := 1 - selA
  let rot0 := (rot &&& (1 : UInt32)) != 0
  let rot1 := ((rot >>> 1) &&& (1 : UInt32)) != 0
  let subR := rot0 != rot1
  let subI := rot1
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, p, acc =>
        let p1 := 2 * p
        let s := (p - (p % seg)) + idxN
        let s1 := 2 * s
        let elt1 := laneSignedN (zn.getLane bits (p1 + selA)) bits
        let elt2a := laneSignedN (zm.getLane bits (s1 + selA)) bits
        let elt2b := laneSignedN (zm.getLane bits (s1 + selB)) bits
        let baseR := laneSignedN (zda.getLane bits p1) bits
        let baseI := laneSignedN (zda.getLane bits (p1 + 1)) bits
        let prodR := elt1 * elt2a
        let prodI := elt1 * elt2b
        let r := if subR then baseR - prodR else baseR + prodR
        let i := if subI then baseI - prodI else baseI + prodI
        let acc := acc.setLane bits p1 (signedLaneToBits r bits &&& mask)
        let acc := acc.setLane bits (p1 + 1)
          (signedLaneToBits i bits &&& mask)
        go fuel (p + 1) acc
  go pairs 0 zda

def sveDupLaneZ (bits vl : Nat) (zn : ZReg) (index : UInt32) : ZReg :=
  let lanes := vl / bits
  let v := zn.getLane bits index.toNat
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc => go fuel (i + 1) (acc.setLane bits i v)
  go lanes 0 ZReg.zero

def sveMadZ (isSub : Bool) (bits vl : Nat) (pred : PReg)
    (zdn zm za : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let product := (acc.getLane bits i * zm.getLane bits i) &&& mask
          let addend := za.getLane bits i
          let r := if isSub then (addend - product) &&& mask else (addend + product) &&& mask
          go fuel (i + 1) (acc.setLane bits i r)
        else go fuel (i + 1) acc
  go lanes 0 zdn

def sveMlaZ (isSub : Bool) (bits vl : Nat) (pred : PReg)
    (zd zn zm : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let a := acc.getLane bits i
          let prod := (zn.getLane bits i * zm.getLane bits i) &&& mask
          let r := if isSub then (a - prod) &&& mask else (a + prod) &&& mask
          go fuel (i + 1) (acc.setLane bits i r)
        else go fuel (i + 1) acc
  go lanes 0 zd

def sveMulhLane (signed : Bool) (bits : Nat) (a b : UInt64) : UInt64 :=
  let mask := laneMaskN bits
  if bits >= 64 then
    if signed then smulh64 a b else umulh64 a b
  else if signed then
    let p : Int := laneSignedN a bits * laneSignedN b bits
    (UInt64.ofInt p >>> UInt64.ofNat bits) &&& mask
  else
    let p : UInt64 := (a &&& mask) * (b &&& mask)
    (p >>> UInt64.ofNat bits) &&& mask

def sveMulhZ (signed : Bool) (bits vl : Nat) (zn zm : ZReg) : ZReg :=
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let r := sveMulhLane signed bits (zn.getLane bits i) (zm.getLane bits i)
        go fuel (i + 1) (acc.setLane bits i r)
  go lanes 0 ZReg.zero

def sveClampSignedInt (v : Int) (bits : Nat) : Int :=
  let maxV : Int := (((1 : Nat) <<< (bits - 1)) - 1 : Nat)
  let minV : Int := -((((1 : Nat) <<< (bits - 1)) : Nat) : Int)
  if v > maxV then maxV else if v < minV then minV else v

def sveClampSigned (v : Int) (bits : Nat) : UInt64 :=
  signedLaneToBits (sveClampSignedInt v bits) bits

/-- SVE2 SQRDCMLAH (indexed) saturating rounding doubling complex integer
    multiply-add high by indexed element. -/
def sveSqrdcmlaIdxZ (bits vl : Nat) (index rot : UInt32)
    (zda zn zm : ZReg) : ZReg :=
  let pairs := vl / (2 * bits)
  let seg := 128 / (2 * bits)
  let mask := laneMaskN bits
  let idxN := index.toNat
  let selA : Nat := (rot &&& (1 : UInt32)).toNat
  let selB : Nat := 1 - selA
  let rot0 := (rot &&& (1 : UInt32)) != 0
  let rot1 := ((rot >>> 1) &&& (1 : UInt32)) != 0
  let subR := rot0 != rot1
  let subI := rot1
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, p, acc =>
        let p1 := 2 * p
        let s := (p - (p % seg)) + idxN
        let s1 := 2 * s
        let elt1 := laneSignedN (zn.getLane bits (p1 + selA)) bits
        let elt2a := laneSignedN (zm.getLane bits (s1 + selA)) bits
        let elt2b := laneSignedN (zm.getLane bits (s1 + selB)) bits
        let dr := laneSignedN (zda.getLane bits p1) bits
        let di := laneSignedN (zda.getLane bits (p1 + 1)) bits
        let prodR := elt1 * elt2a
        let prodI := elt1 * elt2b
        let termR := if subR then -2 * prodR else 2 * prodR
        let termI := if subI then -2 * prodI else 2 * prodI
        let hr := floorDivIntNat (termR + ((2 : Int) ^ (bits - 1)))
          (2 ^ bits)
        let hi := floorDivIntNat (termI + ((2 : Int) ^ (bits - 1)))
          (2 ^ bits)
        let r := sveClampSigned (dr + hr) bits &&& mask
        let i := sveClampSigned (di + hi) bits &&& mask
        let acc := acc.setLane bits p1 r
        let acc := acc.setLane bits (p1 + 1) i
        go fuel (p + 1) acc
  go pairs 0 zda

def svePredShiftLane (kind : SveImmShiftKind) (bits : Nat) (x : UInt64)
    (amount : Nat) : UInt64 :=
  let mask := laneMaskN bits
  let xm := x &&& mask
  match kind with
  | .lsl => (xm <<< UInt64.ofNat amount) &&& mask
  | .lsr => xm >>> UInt64.ofNat amount
  | .asr => asr64 (signExtendN xm bits) amount &&& mask
  | .sqshl =>
      let v := laneSignedN xm bits * ((2 : Int) ^ amount)
      sveClampSigned v bits
  | .uqshl =>
      let v : Nat := xm.toNat <<< amount
      let hi : Nat := ((1 : Nat) <<< bits) - 1
      UInt64.ofNat (if v > hi then hi else v) &&& mask
  | .sqshlu =>
      let v := laneSignedN xm bits * ((2 : Int) ^ amount)
      let hi : Int := (((1 : Nat) <<< bits) - 1 : Nat)
      let c := if v < 0 then 0 else if v > hi then hi else v
      UInt64.ofNat c.toNat &&& mask

def svePredShiftZ (kind : SveImmShiftKind) (bits vl : Nat) (pred : PReg)
    (zd : ZReg) (amount : Nat) : ZReg :=
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let r := svePredShiftLane kind bits (zd.getLane bits i) amount
          go fuel (i + 1) (acc.setLane bits i r)
        else go fuel (i + 1) acc
  go lanes 0 zd

def sveQshlLane (unsigned : Bool) (bits : Nat) (x shiftRaw : UInt64) : UInt64 :=
  let mask := laneMaskN bits
  let xm := x &&& mask
  let sh := laneSignedN shiftRaw bits
  if unsigned then
    if sh >= 0 then
      if sh.toNat >= bits then
        if xm == 0 then 0 else mask
      else
        let v : Nat := xm.toNat <<< sh.toNat
        let hi : Nat := ((1 : Nat) <<< bits) - 1
        UInt64.ofNat (if v > hi then hi else v) &&& mask
    else
      let n := (-sh).toNat
      if n >= bits then 0 else xm >>> UInt64.ofNat n
  else
    let sx := laneSignedN xm bits
    if sh >= 0 then
      if sx == 0 then 0
      else if sh.toNat >= bits then
        sveClampSigned ((if sx > 0 then (1 : Int) else -1) * ((2 : Int) ^ bits)) bits
      else
        sveClampSigned (sx * ((2 : Int) ^ sh.toNat)) bits
    else
      let n := (-sh).toNat
      if n >= bits then
        if sx < 0 then mask else 0
      else
        asr64 (signExtendN xm bits) n &&& mask

def sveQshlZ (unsigned : Bool) (bits vl : Nat) (pred : PReg)
    (zd zm : ZReg) : ZReg :=
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let r := sveQshlLane unsigned bits (zd.getLane bits i) (zm.getLane bits i)
          go fuel (i + 1) (acc.setLane bits i r)
        else go fuel (i + 1) acc
  go lanes 0 zd

def sveQrshlLane (unsigned : Bool) (bits : Nat) (x shiftRaw : UInt64) : UInt64 :=
  let mask := laneMaskN bits
  let xm := x &&& mask
  let sh := laneSignedN shiftRaw bits
  if sh >= 0 then
    sveQshlLane unsigned bits x shiftRaw
  else
    let k := (-sh).toNat
    if unsigned then
      if k > bits then 0
      else
        let half : Nat := (1 : Nat) <<< (k - 1)
        let q := (xm.toNat + half) / ((1 : Nat) <<< k)
        UInt64.ofNat q &&& mask
    else
      if k >= bits then 0
      else
        let half : Nat := (1 : Nat) <<< (k - 1)
        let q := floorDivIntNat
          (laneSignedN xm bits + (half : Int)) ((1 : Nat) <<< k)
        signedLaneToBits q bits &&& mask

def sveQrshlZ (unsigned : Bool) (bits vl : Nat) (pred : PReg)
    (zd zm : ZReg) : ZReg :=
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let r := sveQrshlLane unsigned bits (zd.getLane bits i) (zm.getLane bits i)
          go fuel (i + 1) (acc.setLane bits i r)
        else go fuel (i + 1) acc
  go lanes 0 zd

/-- SVE reversed rounding/saturating shifts: shift count is in the first
    source/destination, value is from the second source. -/
def sveRshlRevZ (unsigned : Bool) (bits vl : Nat) (pred : PReg)
    (zd zm : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let a := zm.getLane bits i &&& mask
          let s := laneSignedN (zd.getLane bits i) bits
          let r : UInt64 :=
            if s >= 0 then
              let k := s.toNat
              if k >= bits then 0 else (a <<< UInt64.ofNat k) &&& mask
            else
              let k := (-s).toNat
              if unsigned then
                if k > bits then 0
                else
                  let half : Nat := (1 : Nat) <<< (k - 1)
                  let q := ((a &&& mask).toNat + half) / ((1 : Nat) <<< k)
                  UInt64.ofNat q &&& mask
              else
                if k >= bits then 0
                else
                  let half : Nat := (1 : Nat) <<< (k - 1)
                  let q := floorDivIntNat
                    (laneSignedN a bits + (half : Int)) ((1 : Nat) <<< k)
                  signedLaneToBits q bits &&& mask
          go fuel (i + 1) (acc.setLane bits i r)
        else go fuel (i + 1) acc
  go lanes 0 zd

def sveQshlRevZ (unsigned : Bool) (bits vl : Nat) (pred : PReg)
    (zd zm : ZReg) : ZReg :=
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let r := sveQshlLane unsigned bits
            (zm.getLane bits i) (zd.getLane bits i)
          go fuel (i + 1) (acc.setLane bits i r)
        else go fuel (i + 1) acc
  go lanes 0 zd

def sveQrshlRevZ (unsigned : Bool) (bits vl : Nat) (pred : PReg)
    (zd zm : ZReg) : ZReg :=
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let r := sveQrshlLane unsigned bits
            (zm.getLane bits i) (zd.getLane bits i)
          go fuel (i + 1) (acc.setLane bits i r)
        else go fuel (i + 1) acc
  go lanes 0 zd

def sveSqdmRaw (rounding : Bool) (bits : Nat) (a b : UInt64) : Int :=
  let sa := laneSignedN a bits
  let sb := laneSignedN b bits
  let p : Int := 2 * sa * sb
  if rounding then
    floorDivIntNat (p + ((2 : Int) ^ (bits - 1))) (2 ^ bits)
  else
    floorDivIntNat p (2 ^ bits)

def sveSqdmulhZ (rounding : Bool) (bits vl : Nat) (zn zm : ZReg) : ZReg :=
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let q := sveSqdmRaw rounding bits (zn.getLane bits i) (zm.getLane bits i)
        go fuel (i + 1) (acc.setLane bits i (sveClampSigned q bits))
  go lanes 0 ZReg.zero

def sveSqrdmlZ (isSub : Bool) (bits vl : Nat) (zd zn zm : ZReg) : ZReg :=
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let a := zn.getLane bits i
        let b := zm.getLane bits i
        let prod : Int := 2 * laneSignedN a bits * laneSignedN b bits
        let p : Int := if isSub then -prod else prod
        let r :=
          floorDivIntNat (p + ((2 : Int) ^ (bits - 1))) (2 ^ bits)
        let d := laneSignedN (zd.getLane bits i) bits
        go fuel (i + 1) (acc.setLane bits i (sveClampSigned (d + r) bits))
  go lanes 0 zd

def sveMlalZ (unsigned subtract top : Bool) (bits vl : Nat)
    (zd zn zm : ZReg) : ZReg :=
  let srcBits := bits / 2
  let srcMask := laneMaskN srcBits
  let mask := laneMaskN bits
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let idx := 2 * i + (if top then 1 else 0)
        let aRaw := zn.getLane srcBits idx &&& srcMask
        let bRaw := zm.getLane srcBits idx &&& srcMask
        let dRaw := zd.getLane bits i &&& mask
        let r : UInt64 :=
          if unsigned then
            let prod : Int := (aRaw.toNat : Int) * (bRaw.toNat : Int)
            let d : Int := dRaw.toNat
            let s := if subtract then d - prod else d + prod
            signedLaneToBits s bits
          else
            let prod : Int := laneSignedN aRaw srcBits * laneSignedN bRaw srcBits
            let d := laneSignedN dRaw bits
            signedLaneToBits (if subtract then d - prod else d + prod) bits
        go fuel (i + 1) (acc.setLane bits i r)
  go lanes 0 zd

def sveMullZ (unsigned top : Bool) (bits vl : Nat)
    (zn zm : ZReg) : ZReg :=
  let srcBits := bits / 2
  let srcMask := laneMaskN srcBits
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let idx := 2 * i + (if top then 1 else 0)
        let aRaw := zn.getLane srcBits idx &&& srcMask
        let bRaw := zm.getLane srcBits idx &&& srcMask
        let r : UInt64 :=
          if unsigned then
            UInt64.ofNat (aRaw.toNat * bRaw.toNat)
          else
            signedLaneToBits
              (laneSignedN aRaw srcBits * laneSignedN bRaw srcBits) bits
        go fuel (i + 1) (acc.setLane bits i r)
  go lanes 0 ZReg.zero

/-- SVE2 SSUBLTB: signed subtract long (odd first source - even second
    source). -/
def sveSubLtbZ (bits vl : Nat) (zn zm : ZReg) : ZReg :=
  let srcBits := bits / 2
  let srcMask := laneMaskN srcBits
  let mask := laneMaskN bits
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let aRaw := zn.getLane srcBits (2 * i + 1) &&& srcMask
        let bRaw := zm.getLane srcBits (2 * i) &&& srcMask
        let v := laneSignedN aRaw srcBits - laneSignedN bRaw srcBits
        let r := signedLaneToBits v bits &&& mask
        go fuel (i + 1) (acc.setLane bits i r)
  go lanes 0 ZReg.zero

def sveSqdmlalZ (subtract top : Bool) (bits vl : Nat)
    (zd zn zm : ZReg) : ZReg :=
  let srcBits := bits / 2
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let idx := 2 * i + (if top then 1 else 0)
        let a := laneSignedN (zn.getLane srcBits idx) srcBits
        let b := laneSignedN (zm.getLane srcBits idx) srcBits
        let prod := sveClampSignedInt (2 * a * b) bits
        let d := laneSignedN (zd.getLane bits i) bits
        let sum := if subtract then d - prod else d + prod
        go fuel (i + 1) (acc.setLane bits i (sveClampSigned sum bits))
  go lanes 0 zd

/-- SVE2 SQDMLALBT/SQDMLSLBT signed saturating doubling multiply-add/sub
    (bottom from first source, top from second source). -/
def sveSqdmLongBTZ (subtract : Bool) (bits vl : Nat)
    (zda zn zm : ZReg) : ZReg :=
  let srcBits := bits / 2
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let a := laneSignedN (zn.getLane srcBits (2 * i)) srcBits
        let b := laneSignedN (zm.getLane srcBits (2 * i + 1)) srcBits
        let prod := sveClampSignedInt (2 * a * b) bits
        let d := laneSignedN (zda.getLane bits i) bits
        let sum := if subtract then d - prod else d + prod
        go fuel (i + 1) (acc.setLane bits i (sveClampSigned sum bits))
  go lanes 0 zda

/-- SVE2 indexed multiply long accumulate/subtract forms. -/
def sveMlalIdxZ (unsigned subtract top : Bool) (bits vl : Nat)
    (index : UInt32) (zda zn zm : ZReg) : ZReg :=
  let srcBits := bits / 2
  let srcMask := laneMaskN srcBits
  let mask := laneMaskN bits
  let lanes := vl / bits
  let seg := 128 / bits
  let idxN := index.toNat
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let s := i - (i % seg)
        let idx1 := 2 * i + (if top then 1 else 0)
        let idx2 := 2 * s + idxN
        let aRaw := zn.getLane srcBits idx1 &&& srcMask
        let bRaw := zm.getLane srcBits idx2 &&& srcMask
        let dRaw := zda.getLane bits i &&& mask
        let r : UInt64 :=
          if unsigned then
            let prod : Int := (aRaw.toNat : Int) * (bRaw.toNat : Int)
            let d : Int := dRaw.toNat
            signedLaneToBits (if subtract then d - prod else d + prod) bits
          else
            let prod : Int := laneSignedN aRaw srcBits * laneSignedN bRaw srcBits
            let d := laneSignedN dRaw bits
            signedLaneToBits (if subtract then d - prod else d + prod) bits
        go fuel (i + 1) (acc.setLane bits i r)
  go lanes 0 zda

def sveSqdmlalIdxZ (subtract top : Bool) (bits vl : Nat)
    (index : UInt32) (zda zn zm : ZReg) : ZReg :=
  let srcBits := bits / 2
  let lanes := vl / bits
  let seg := 128 / bits
  let idxN := index.toNat
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let s := i - (i % seg)
        let idx1 := 2 * i + (if top then 1 else 0)
        let idx2 := 2 * s + idxN
        let a := laneSignedN (zn.getLane srcBits idx1) srcBits
        let b := laneSignedN (zm.getLane srcBits idx2) srcBits
        let prod := sveClampSignedInt (2 * a * b) bits
        let d := laneSignedN (zda.getLane bits i) bits
        let sum := if subtract then d - prod else d + prod
        go fuel (i + 1) (acc.setLane bits i (sveClampSigned sum bits))
  go lanes 0 zda

def sveSqrdmlIdxZ (subtract : Bool) (bits vl : Nat)
    (index : UInt32) (zda zn zm : ZReg) : ZReg :=
  let lanes := vl / bits
  let seg := 128 / bits
  let idxN := index.toNat
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let s := (i - (i % seg)) + idxN
        let a := zn.getLane bits i
        let b := zm.getLane bits s
        let prod : Int := 2 * laneSignedN a bits * laneSignedN b bits
        let p : Int := if subtract then -prod else prod
        let r := floorDivIntNat (p + ((2 : Int) ^ (bits - 1))) (2 ^ bits)
        let d := laneSignedN (zda.getLane bits i) bits
        go fuel (i + 1)
          (acc.setLane bits i (sveClampSigned (d + r) bits))
  go lanes 0 zda

def sveSqdmullZ (top : Bool) (bits vl : Nat) (zn zm : ZReg) : ZReg :=
  let srcBits := bits / 2
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let idx := 2 * i + (if top then 1 else 0)
        let a := laneSignedN (zn.getLane srcBits idx) srcBits
        let b := laneSignedN (zm.getLane srcBits idx) srcBits
        let prod := sveClampSigned (2 * a * b) bits
        go fuel (i + 1) (acc.setLane bits i prod)
  go lanes 0 ZReg.zero

def sveDotZ (signed : Bool) (vl : Nat) (zda zn zm : ZReg) : ZReg :=
  let lanes := vl / 32
  let rec sum4 (base : Nat) : Nat → Nat → Int → Int
    | 0, _, acc => acc
    | n + 1, k, acc =>
        let ba := zn.getLane 8 (base + k)
        let bb := zm.getLane 8 (base + k)
        let prod : Int :=
          if signed then laneSignedN ba 8 * laneSignedN bb 8
          else (ba.toNat : Int) * (bb.toNat : Int)
        sum4 base n (k + 1) (acc + prod)
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let part := sum4 (i * 4) 4 0 0
        let r : UInt64 := ((UInt64.ofInt part) + acc.getLane 32 i) &&& 0xFFFFFFFF
        go fuel (i + 1) (acc.setLane 32 i r)
  go lanes 0 zda

def sveNarrowShiftZ (round top : Bool) (bits vl : Nat) (zd zn : ZReg)
    (amount : UInt32) : ZReg :=
  let narrowBits := bits
  let wideBits := bits * 2
  let lanes := vl / wideBits
  let shift := amount.toNat
  let qdiv := (1 : Nat) <<< shift
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let src := (zn.getLane wideBits i).toNat
        let q :=
          if shift == 0 then src
          else if round then (src + ((1 : Nat) <<< (shift - 1))) / qdiv
          else src / qdiv
        let narrow := (UInt64.ofNat q) &&& laneMaskN narrowBits
        let chunk :=
          if top then
            (zd.getLane wideBits i &&& laneMaskN narrowBits) |||
              (narrow <<< UInt64.ofNat narrowBits)
          else narrow
        go fuel (i + 1) (acc.setLane wideBits i chunk)
  go lanes 0 zd

def sveSatNarrowShiftZ (unsigned round top : Bool) (bits vl : Nat)
    (zd zn : ZReg) (amount : UInt32) : ZReg :=
  let narrowBits := bits
  let wideBits := bits * 2
  let lanes := vl / wideBits
  let shift := amount.toNat
  let narrowMask := laneMaskN narrowBits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let raw := zn.getLane wideBits i
        let narrow : UInt64 :=
          if unsigned then
            let v : Nat := (raw &&& laneMaskN wideBits).toNat
            let q : Nat :=
              if shift == 0 then v
              else if round then
                (v + ((1 : Nat) <<< (shift - 1))) / ((1 : Nat) <<< shift)
              else v / ((1 : Nat) <<< shift)
            let hi : Nat := ((1 : Nat) <<< narrowBits) - 1
            UInt64.ofNat (if q > hi then hi else q) &&& narrowMask
          else
            let v := laneSignedN raw wideBits
            let q : Int :=
              if shift == 0 then v
              else if round then
                floorDivIntNat (v + ((2 : Int) ^ (shift - 1))) (2 ^ shift)
              else floorDivIntNat v (2 ^ shift)
            sveClampSigned q narrowBits
        let chunk :=
          if top then
            (zd.getLane wideBits i &&& narrowMask) |||
              (narrow <<< UInt64.ofNat narrowBits)
          else narrow
        go fuel (i + 1) (acc.setLane wideBits i chunk)
  go lanes 0 zd

def sveClampUnsigned (v : Int) (bits : Nat) : UInt64 :=
  let maxV : Int := (((1 : Nat) <<< bits) - 1 : Nat)
  let c := if v < 0 then 0 else if v > maxV then maxV else v
  UInt64.ofNat c.toNat

def vSatShiftLane (isUnsigned isRounding : Bool) (bits : Nat)
    (x y : UInt64) : UInt64 :=
  let mask := laneMaskN bits
  let xm := x &&& mask
  let sh := laneSignedN y bits
  if sh >= 0 then
    let n := sh.toNat
    if isUnsigned then
      if n >= bits then
        if (xm &&& mask) == 0 then 0 else mask
      else
        let v : Nat := xm.toNat <<< n
        if v > mask.toNat then mask else UInt64.ofNat v
    else
      let v := laneSignedN xm bits
      if n >= bits then
        if v > 0 then sveClampSigned ((2 : Int) ^ (bits - 1) - 1) bits
        else if v < 0 then sveClampSigned (-((2 : Int) ^ (bits - 1))) bits
        else 0
      else
        sveClampSigned (v * ((2 : Int) ^ n)) bits
  else
    let n := (-sh).toNat
    if isRounding then
      if n > bits then 0
      else
        let half : Nat := (1 : Nat) <<< (n - 1)
        let denom : Nat := (1 : Nat) <<< n
        if isUnsigned then
          UInt64.ofNat ((xm.toNat + half) / denom) &&& mask
        else
          if n == bits then 0
          else
            let v := laneSignedN xm bits
            signedLaneToBits (floorDivIntNat (v + (half : Int)) denom) bits &&&
              mask
    else
      if n >= bits then
        if isUnsigned then 0
        else if ((xm >>> UInt64.ofNat (bits - 1)) &&& 1) != 0 then mask else 0
      else if isUnsigned then
        (xm >>> UInt64.ofNat n) &&& mask
      else
        asr64 (signExtendN xm bits) n &&& mask

def vNarrowShiftResult (kind : VNarrowShiftKind) (high : Bool)
    (destBits shift : Nat) (vd vn : VReg) : VReg :=
  let db := destBits
  let sb := db * 2
  let srcPerHalf := 64 / sb
  let lanes := 64 / db
  let src := vn
  let roundAdd : Nat := if shift == 0 then 0 else (1 : Nat) <<< (shift - 1)
  let denom : Nat := (1 : Nat) <<< shift
  let narrowMask := laneMaskN db
  let rec goN : Nat → Nat → UInt64 → UInt64
    | 0, _, acc => acc
    | fuel + 1, j, acc =>
        let halfIdx := j / srcPerHalf
        let laneInHalf := j % srcPerHalf
        let srcHalf := if halfIdx == 0 then src.lo else src.hi
        let raw := laneGetN srcHalf sb laneInHalf
        let srcU := raw.toNat
        let srcS := laneSignedN raw sb
        let v : UInt64 :=
          match kind with
          | .sqshrn =>
              let s := floorDivIntNat srcS denom
              sveClampSigned s db
          | .uqshrn =>
              let u := srcU >>> shift
              let uMask : Nat := narrowMask.toNat
              UInt64.ofNat (if u > uMask then uMask else u)
          | .sqrshrn =>
              let s := floorDivIntNat (srcS + (roundAdd : Int)) denom
              sveClampSigned s db
          | .uqrshrn =>
              let u := (srcU + roundAdd) / denom
              let uMask : Nat := narrowMask.toNat
              UInt64.ofNat (if u > uMask then uMask else u)
          | .sqshrun =>
              let s := floorDivIntNat srcS denom
              sveClampUnsigned s db
          | .sqrshrun =>
              let s := floorDivIntNat (srcS + (roundAdd : Int)) denom
              sveClampUnsigned s db
          | .shrn =>
              UInt64.ofNat (srcU >>> shift) &&& narrowMask
          | .rshrn =>
              UInt64.ofNat ((srcU + roundAdd) / denom) &&& narrowMask
        goN fuel (j + 1)
          (acc ||| ((v &&& narrowMask) <<< UInt64.ofNat (db * j)))
  let resHalf := goN lanes 0 0
  if high then { lo := vd.lo, hi := resHalf } else { lo := resHalf, hi := 0 }

def sveSqshrunZ (round top : Bool) (bits vl : Nat) (zd zn : ZReg)
    (amount : UInt32) : ZReg :=
  let narrowBits := bits
  let wideBits := bits * 2
  let lanes := vl / wideBits
  let shift := amount.toNat
  let narrowMask := laneMaskN narrowBits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let v := laneSignedN (zn.getLane wideBits i) wideBits
        let q : Int :=
          if shift == 0 then v
          else if round then
            floorDivIntNat (v + ((2 : Int) ^ (shift - 1))) (2 ^ shift)
          else floorDivIntNat v (2 ^ shift)
        let narrow := sveClampUnsigned q narrowBits
        let chunk :=
          if top then
            (zd.getLane wideBits i &&& narrowMask) |||
              (narrow <<< UInt64.ofNat narrowBits)
          else narrow
        go fuel (i + 1) (acc.setLane wideBits i chunk)
  go lanes 0 zd

def sveSqxtnZ (kind : SveSqxtnKind) (top : Bool) (bits vl : Nat)
    (zd zn : ZReg) : ZReg :=
  let narrowBits := bits
  let wideBits := bits * 2
  let lanes := vl / wideBits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let raw := zn.getLane wideBits i
        let src : Int :=
          match kind with
          | .uqxtn => (raw.toNat : Int)
          | .sqxtn | .sqxtun => laneSignedN raw wideBits
        let narrow : UInt64 :=
          match kind with
          | .sqxtun | .uqxtn => sveClampUnsigned src narrowBits
          | .sqxtn => sveClampSigned src narrowBits
        let chunk :=
          if top then
            (zd.getLane wideBits i &&& laneMaskN narrowBits) |||
              (narrow <<< UInt64.ofNat narrowBits)
          else narrow
        go fuel (i + 1) (acc.setLane wideBits i chunk)
  go lanes 0 zd

def sveAddhnZ (round top : Bool) (bits vl : Nat) (zd zn zm : ZReg) : ZReg :=
  let narrowBits := bits
  let wideBits := bits * 2
  let lanes := vl / wideBits
  let wideMask := laneMaskN wideBits
  let narrowMask := laneMaskN narrowBits
  let roundAdd : UInt64 :=
    if round then (1 : UInt64) <<< UInt64.ofNat (narrowBits - 1) else 0
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let a := zn.getLane wideBits i &&& wideMask
        let b := zm.getLane wideBits i &&& wideMask
        let sum := (a + b + roundAdd) &&& wideMask
        let narrow := (sum >>> UInt64.ofNat narrowBits) &&& narrowMask
        let chunk :=
          if top then
            (zd.getLane wideBits i &&& narrowMask) |||
              (narrow <<< UInt64.ofNat narrowBits)
          else narrow
        go fuel (i + 1) (acc.setLane wideBits i chunk)
  go lanes 0 zd

def sveSubhnZ (round top : Bool) (bits vl : Nat) (zd zn zm : ZReg) : ZReg :=
  let narrowBits := bits
  let wideBits := bits * 2
  let lanes := vl / wideBits
  let wideMask := laneMaskN wideBits
  let narrowMask := laneMaskN narrowBits
  let roundAdd : UInt64 :=
    if round then (1 : UInt64) <<< UInt64.ofNat (narrowBits - 1) else 0
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let a := zn.getLane wideBits i &&& wideMask
        let b := zm.getLane wideBits i &&& wideMask
        let sum := (a - b + roundAdd) &&& wideMask
        let narrow := (sum >>> UInt64.ofNat narrowBits) &&& narrowMask
        let chunk :=
          if top then
            (zd.getLane wideBits i &&& narrowMask) |||
              (narrow <<< UInt64.ofNat narrowBits)
          else narrow
        go fuel (i + 1) (acc.setLane wideBits i chunk)
  go lanes 0 zd

def sveSatAccZ (usqadd : Bool) (bits vl : Nat) (pred : PReg) (zd zm : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let a := zd.getLane bits i &&& mask
          let b := zm.getLane bits i &&& mask
          let r : UInt64 :=
            if usqadd then
              let ua : Int := (a.toNat : Int)
              let sb := laneSignedN b bits
              sveClampUnsigned (ua + sb) bits
            else
              let sa := laneSignedN a bits
              let ub : Int := (b.toNat : Int)
              sveClampSigned (sa + ub) bits
          go fuel (i + 1) (acc.setLane bits i r)
        else go fuel (i + 1) acc
  go lanes 0 zd

def sveSqUnaryZ (negate : Bool) (bits vl : Nat) (pred : PReg) (zd zn : ZReg) : ZReg :=
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let x := laneSignedN (zn.getLane bits i) bits
          let r : UInt64 :=
            if negate then sveClampSigned (-x) bits
            else sveClampSigned (if x < 0 then -x else x) bits
          go fuel (i + 1) (acc.setLane bits i r)
        else go fuel (i + 1) acc
  go lanes 0 zd

def sveHaddZ (signed round : Bool) (bits vl : Nat) (pred : PReg) (zd zm : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let a := zd.getLane bits i &&& mask
          let b := zm.getLane bits i &&& mask
          let r : UInt64 :=
            if signed then
              let sa := laneSignedN a bits
              let sb := laneSignedN b bits
              let s := sa + sb + (if round then (1 : Int) else 0)
              signedLaneToBits (floorDivIntNat s 2) bits
            else
              let s := a.toNat + b.toNat + (if round then 1 else 0)
              UInt64.ofNat (s / 2)
          go fuel (i + 1) (acc.setLane bits i r)
        else go fuel (i + 1) acc
  go lanes 0 zd

def sveHsubZ (signed reversed : Bool) (bits vl : Nat) (pred : PReg) (zd zm : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let aRaw := zd.getLane bits i &&& mask
          let bRaw := zm.getLane bits i &&& mask
          let a : Int := if signed then laneSignedN aRaw bits else (aRaw.toNat : Int)
          let b : Int := if signed then laneSignedN bRaw bits else (bRaw.toNat : Int)
          let diff := if reversed then b - a else a - b
          let q := floorDivIntNat diff 2
          let r : UInt64 := signedLaneToBits q bits
          go fuel (i + 1) (acc.setLane bits i r)
        else go fuel (i + 1) acc
  go lanes 0 zd

def svePairLane (kind : SvePairKind) (bits : Nat) (x y : UInt64) : UInt64 :=
  let mask := laneMaskN bits
  match kind with
  | .add => (x + y) &&& mask
  | .smax =>
      if laneSignedN x bits >= laneSignedN y bits then x &&& mask else y &&& mask
  | .smin =>
      if laneSignedN x bits <= laneSignedN y bits then x &&& mask else y &&& mask
  | .umax => if (x &&& mask) >= (y &&& mask) then x &&& mask else y &&& mask
  | .umin => if (x &&& mask) <= (y &&& mask) then x &&& mask else y &&& mask

def svePairZ (kind : SvePairKind) (bits vl : Nat) (pred : PReg)
    (zd zm : ZReg) : ZReg :=
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let (x, y) :=
            if i % 2 == 0 then
              (zd.getLane bits i, zd.getLane bits (i + 1))
            else
              (zm.getLane bits (i - 1), zm.getLane bits i)
          let r := svePairLane kind bits x y
          go fuel (i + 1) (acc.setLane bits i r)
        else go fuel (i + 1) acc
  go lanes 0 zd

def sveAddLongPairZ (unsigned : Bool) (bits vl : Nat) (pred : PReg)
    (zd zn : ZReg) : ZReg :=
  let srcBits := bits / 2
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let x := zn.getLane srcBits (2 * i)
          let y := zn.getLane srcBits (2 * i + 1)
          let r : UInt64 :=
            if unsigned then
              let d := zd.getLane bits i &&& laneMaskN bits
              UInt64.ofNat (d.toNat + x.toNat + y.toNat)
            else
              let d := laneSignedN (zd.getLane bits i) bits
              let a := laneSignedN x srcBits
              let b := laneSignedN y srcBits
              signedLaneToBits (d + a + b) bits
          go fuel (i + 1) (acc.setLane bits i r)
        else go fuel (i + 1) acc
  go lanes 0 zd

def clmul64 (a b : UInt64) : UInt64 :=
  let rec go : Nat → UInt64 → UInt64 → UInt64 → UInt64
    | 0, _, _, acc => acc
    | fuel + 1, b, a, acc =>
        if b == 0 then acc
        else
          let acc' := if (b &&& 1) != 0 then acc ^^^ a else acc
          go fuel (b >>> 1) (a <<< 1) acc'
  go 64 b a 0

def clmul128 (a b : UInt64) : UInt64 × UInt64 :=
  let rec go (n : Nat) (bb mLo mHi lo hi : UInt64) : UInt64 × UInt64 :=
    match n with
    | 0 => (lo, hi)
    | n + 1 =>
        if bb == 0 then (lo, hi)
        else
          let (lo1, hi1) :=
            if (bb &&& (1 : UInt64)) != 0 then (lo ^^^ mLo, hi ^^^ mHi)
            else (lo, hi)
          let mHi' := (mHi <<< 1) ||| (mLo >>> 63)
          let mLo' := mLo <<< 1
          go n (bb >>> 1) mLo' mHi' lo1 hi1
  go 64 b a 0 0 0

/-- SVE2 PMLAL multi-vector polynomial multiply long accumulate. -/
def svePmlalZ (vl : Nat) (zda1 zda2 zn zm : ZReg) : ZReg × ZReg :=
  let chunks := vl / 128
  let rec go : Nat → Nat → ZReg → ZReg → ZReg × ZReg
    | 0, _, a, b => (a, b)
    | n + 1, e, a, b =>
        let (loLo, loHi) := clmul128 (zn.getWord (2 * e)) (zm.getWord (2 * e))
        let (hiLo, hiHi) :=
          clmul128 (zn.getWord (2 * e + 1)) (zm.getWord (2 * e + 1))
        let a' := (a.setWord (2 * e) (a.getWord (2 * e) ^^^ loLo)).setWord
          (2 * e + 1) (a.getWord (2 * e + 1) ^^^ loHi)
        let b' := (b.setWord (2 * e) (b.getWord (2 * e) ^^^ hiLo)).setWord
          (2 * e + 1) (b.getWord (2 * e + 1) ^^^ hiHi)
        go n (e + 1) a' b'
  go chunks 0 zda1 zda2

def svePmullZ (top : Bool) (bits vl : Nat) (zd zn zm : ZReg) : ZReg :=
  let srcBits := bits / 2
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let idx := 2 * i + (if top then 1 else 0)
        let a := zn.getLane srcBits idx &&& laneMaskN srcBits
        let b := zm.getLane srcBits idx &&& laneMaskN srcBits
        let r := clmul64 a b &&& laneMaskN bits
        go fuel (i + 1) (acc.setLane bits i r)
  go lanes 0 zd

def sveAbaZ (unsigned : Bool) (bits vl : Nat) (zd zn zm : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let aRaw := zn.getLane bits i &&& mask
        let bRaw := zm.getLane bits i &&& mask
        let dRaw := zd.getLane bits i &&& mask
        let r : UInt64 :=
          if unsigned then
            let a := aRaw.toNat
            let b := bRaw.toNat
            let diff := if a >= b then a - b else b - a
            UInt64.ofNat (dRaw.toNat + diff)
          else
            let a := laneSignedN aRaw bits
            let b := laneSignedN bRaw bits
            let diff := if a >= b then a - b else b - a
            signedLaneToBits (laneSignedN dRaw bits + diff) bits
        go fuel (i + 1) (acc.setLane bits i r)
  go lanes 0 zd

def sveAbdlZ (unsigned top : Bool) (bits vl : Nat)
    (zn zm : ZReg) : ZReg :=
  let srcBits := bits / 2
  let srcMask := laneMaskN srcBits
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let idx := 2 * i + (if top then 1 else 0)
        let aRaw := zn.getLane srcBits idx &&& srcMask
        let bRaw := zm.getLane srcBits idx &&& srcMask
        let r : UInt64 :=
          if unsigned then
            let a := aRaw.toNat
            let b := bRaw.toNat
            let diff := if a >= b then a - b else b - a
            UInt64.ofNat diff
          else
            let a := laneSignedN aRaw srcBits
            let b := laneSignedN bRaw srcBits
            let diff := if a >= b then a - b else b - a
            signedLaneToBits diff bits
        go fuel (i + 1) (acc.setLane bits i r)
  go lanes 0 ZReg.zero

def sveAddSubLongZ (unsigned subtract top : Bool) (bits vl : Nat)
    (zn zm : ZReg) : ZReg :=
  let srcBits := bits / 2
  let srcMask := laneMaskN srcBits
  let mask := laneMaskN bits
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let idx := 2 * i + (if top then 1 else 0)
        let aRaw := zn.getLane srcBits idx &&& srcMask
        let bRaw := zm.getLane srcBits idx &&& srcMask
        let r : UInt64 :=
          if unsigned then
            let a : Int := aRaw.toNat
            let b : Int := bRaw.toNat
            let v := if subtract then a - b else a + b
            signedLaneToBits v bits &&& mask
          else
            let a := laneSignedN aRaw srcBits
            let b := laneSignedN bRaw srcBits
            let v := if subtract then a - b else a + b
            signedLaneToBits v bits &&& mask
        go fuel (i + 1) (acc.setLane bits i r)
  go lanes 0 ZReg.zero

def sveAddSubLongBTZ (subtract : Bool) (bits vl : Nat)
    (zn zm : ZReg) : ZReg :=
  let srcBits := bits / 2
  let srcMask := laneMaskN srcBits
  let mask := laneMaskN bits
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let aRaw := zn.getLane srcBits (2 * i) &&& srcMask
        let bRaw := zm.getLane srcBits (2 * i + 1) &&& srcMask
        let a := laneSignedN aRaw srcBits
        let b := laneSignedN bRaw srcBits
        let v := if subtract then a - b else a + b
        let r := signedLaneToBits v bits &&& mask
        go fuel (i + 1) (acc.setLane bits i r)
  go lanes 0 ZReg.zero

def sveAddSubWideZ (unsigned subtract top : Bool) (bits vl : Nat)
    (zn zm : ZReg) : ZReg :=
  let srcBits := bits / 2
  let srcMask := laneMaskN srcBits
  let mask := laneMaskN bits
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let aRaw := zn.getLane bits i &&& mask
        let bRaw := zm.getLane srcBits (2 * i + (if top then 1 else 0)) &&& srcMask
        let r : UInt64 :=
          if unsigned then
            let a : Int := aRaw.toNat
            let b : Int := bRaw.toNat
            let v := if subtract then a - b else a + b
            signedLaneToBits v bits &&& mask
          else
            let a := laneSignedN aRaw bits
            let b := laneSignedN bRaw srcBits
            let v := if subtract then a - b else a + b
            signedLaneToBits v bits &&& mask
        go fuel (i + 1) (acc.setLane bits i r)
  go lanes 0 ZReg.zero

def sveAbalZ (unsigned top : Bool) (bits vl : Nat) (zd zn zm : ZReg) : ZReg :=
  let srcBits := bits / 2
  let srcMask := laneMaskN srcBits
  let mask := laneMaskN bits
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let idx := 2 * i + (if top then 1 else 0)
        let aRaw := zn.getLane srcBits idx &&& srcMask
        let bRaw := zm.getLane srcBits idx &&& srcMask
        let dRaw := zd.getLane bits i &&& mask
        let r : UInt64 :=
          if unsigned then
            let a := aRaw.toNat
            let b := bRaw.toNat
            let diff := if a >= b then a - b else b - a
            UInt64.ofNat (dRaw.toNat + diff)
          else
            let a := laneSignedN aRaw srcBits
            let b := laneSignedN bRaw srcBits
            let diff := if a >= b then a - b else b - a
            signedLaneToBits (laneSignedN dRaw bits + diff) bits
        go fuel (i + 1) (acc.setLane bits i r)
  go lanes 0 zd

def sveMatchP (negate : Bool) (vl : Nat) (pg : PReg) (zn zm : ZReg) : PReg :=
  let lanes := vl / 8
  let rec go : Nat → Nat → PReg → PReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pg 1 i then
          let eq := (zn.getLane 8 i) == (zm.getLane 8 i)
          let res := if negate then !eq else eq
          go fuel (i + 1) (if res then acc.setBit i else acc)
        else go fuel (i + 1) acc
  go lanes 0 PReg.zero

def sveExtZ (vl : Nat) (zd zm : ZReg) (index : UInt32) : ZReg :=
  let n := vl / 8
  let idx := index.toNat
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if n == 0 then acc
        else
          let src := (idx + i) % (2 * n)
          let b := if src < n then zd.getLane 8 src else zm.getLane 8 (src - n)
          go fuel (i + 1) (acc.setLane 8 i b)
  go n 0 ZReg.zero

def sveEor3Z (a b c : ZReg) : ZReg :=
  ⟨fun i => a.words i ^^^ b.words i ^^^ c.words i⟩

def sveMovprfxZ (bits vl : Nat) (pred : PReg) (merge : Bool)
    (zd zn : ZReg) : ZReg :=
  let lanes := vl / bits
  let eb := bits / 8
  let start := if merge then zd else ZReg.zero
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          go fuel (i + 1) (acc.setLane bits i (zn.getLane bits i))
        else go fuel (i + 1) acc
  go lanes 0 start

def sveBitwiseZ (kind : SveBitwiseKind) (zd zm zk : ZReg) : ZReg :=
  ⟨fun i =>
    let a := zd.words i
    let b := zm.words i
    let c := zk.words i
    match kind with
    | .bsl => (a &&& c) ||| (b &&& ~~~c)
    | .bsl1n => ((~~~a) &&& c) ||| (b &&& ~~~c)
    | .bsl2n => (a &&& c) ||| ((~~~b) &&& ~~~c)
    | .nbsl => ((~~~a) &&& c) ||| ((~~~b) &&& ~~~c)
    | .bcax => a ^^^ (b &&& ~~~c)⟩

def sveEorBTZ (top : Bool) (bits vl : Nat) (zd zn zm : ZReg) : ZReg :=
  let lanes := vl / bits
  let mask := laneMaskN bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let update := if top then i % 2 == 1 else i % 2 == 0
        if update then
          let peer := if i % 2 == 0 then i + 1 else i - 1
          let v := (zn.getLane bits i ^^^ zm.getLane bits peer) &&& mask
          go fuel (i + 1) (acc.setLane bits i v)
        else go fuel (i + 1) acc
  go lanes 0 zd

def sveHistcntCount (bits eb : Nat) (pred : PReg) (zn zm : ZReg) (i : Nat) : UInt64 :=
  let mask := laneMaskN bits
  let needle := zn.getLane bits i &&& mask
  let rec go : Nat → Nat → UInt64 → UInt64
    | 0, _, acc => acc
    | fuel + 1, j, acc =>
        let acc' :=
          if svePredLane pred eb j && ((zm.getLane bits j &&& mask) == needle) then
            acc + 1
          else acc
        go fuel (j + 1) acc'
  go (i + 1) 0 0

def sveHistcntZ (bits vl : Nat) (pred : PReg) (zn zm : ZReg) : ZReg :=
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let c := sveHistcntCount bits eb pred zn zm i
          go fuel (i + 1) (acc.setLane bits i c)
        else go fuel (i + 1) acc
  go lanes 0 ZReg.zero

def sveHistsegCount (zm : ZReg) (base len : Nat) (needle : UInt64) : UInt64 :=
  let rec go : Nat → Nat → UInt64 → UInt64
    | 0, _, acc => acc
    | fuel + 1, j, acc =>
        let acc' := if zm.getLane 8 j == needle then acc + 1 else acc
        go fuel (j + 1) acc'
  go len base 0

def sveHistsegZ (vl : Nat) (zn zm : ZReg) : ZReg :=
  let lanes := vl / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let base := (i / 16) * 16
        let len := min 16 (lanes - base)
        let c := sveHistsegCount zm base len (zn.getLane 8 i)
        go fuel (i + 1) (acc.setLane 8 i c)
  go lanes 0 ZReg.zero

def sveFexpaTableS : Nat → UInt64
  | 0 => 0x0
  | 1 => 0x164D2
  | 2 => 0x2CD87
  | 3 => 0x43A29
  | 4 => 0x5AAC3
  | 5 => 0x71F62
  | 6 => 0x8980F
  | 7 => 0xA14D5
  | 8 => 0xB95C2
  | 9 => 0xD1ADF
  | 10 => 0xEA43A
  | 11 => 0x1031DC
  | 12 => 0x11C3D3
  | 13 => 0x135A2B
  | 14 => 0x14F4F0
  | 15 => 0x16942D
  | 16 => 0x1837F0
  | 17 => 0x19E046
  | 18 => 0x1B8D3A
  | 19 => 0x1D3EDA
  | 20 => 0x1EF532
  | 21 => 0x20B051
  | 22 => 0x227043
  | 23 => 0x243516
  | 24 => 0x25FED7
  | 25 => 0x27CD94
  | 26 => 0x29A15B
  | 27 => 0x2B7A3A
  | 28 => 0x2D583F
  | 29 => 0x2F3B79
  | 30 => 0x3123F6
  | 31 => 0x3311C4
  | 32 => 0x3504F3
  | 33 => 0x36FD92
  | 34 => 0x38FBAF
  | 35 => 0x3AFF5B
  | 36 => 0x3D08A4
  | 37 => 0x3F179A
  | 38 => 0x412C4D
  | 39 => 0x4346CD
  | 40 => 0x45672A
  | 41 => 0x478D75
  | 42 => 0x49B9BE
  | 43 => 0x4BEC15
  | 44 => 0x4E248C
  | 45 => 0x506334
  | 46 => 0x52A81E
  | 47 => 0x54F35B
  | 48 => 0x5744FD
  | 49 => 0x599D16
  | 50 => 0x5BFBB8
  | 51 => 0x5E60F5
  | 52 => 0x60CCDF
  | 53 => 0x633F89
  | 54 => 0x65B907
  | 55 => 0x68396A
  | 56 => 0x6AC0C7
  | 57 => 0x6D4F30
  | 58 => 0x6FE4BA
  | 59 => 0x728177
  | 60 => 0x75257D
  | 61 => 0x77D0DF
  | 62 => 0x7A83B3
  | 63 => 0x7D3E0C
  | _ => 0
def sveFexpaTableD : Nat → UInt64
  | 0 => 0x0
  | 1 => 0x2C9A3E778061
  | 2 => 0x59B0D3158574
  | 3 => 0x874518759BC8
  | 4 => 0xB5586CF9890F
  | 5 => 0xE3EC32D3D1A2
  | 6 => 0x11301D0125B51
  | 7 => 0x1429AAEA92DE0
  | 8 => 0x172B83C7D517B
  | 9 => 0x1A35BEB6FCB75
  | 10 => 0x1D4873168B9AA
  | 11 => 0x2063B88628CD6
  | 12 => 0x2387A6E756238
  | 13 => 0x26B4565E27CDD
  | 14 => 0x29E9DF51FDEE1
  | 15 => 0x2D285A6E4030B
  | 16 => 0x306FE0A31B715
  | 17 => 0x33C08B26416FF
  | 18 => 0x371A7373AA9CB
  | 19 => 0x3A7DB34E59FF7
  | 20 => 0x3DEA64C123422
  | 21 => 0x4160A21F72E2A
  | 22 => 0x44E086061892D
  | 23 => 0x486A2B5C13CD0
  | 24 => 0x4BFDAD5362A27
  | 25 => 0x4F9B2769D2CA7
  | 26 => 0x5342B569D4F82
  | 27 => 0x56F4736B527DA
  | 28 => 0x5AB07DD485429
  | 29 => 0x5E76F15AD2148
  | 30 => 0x6247EB03A5585
  | 31 => 0x6623882552225
  | 32 => 0x6A09E667F3BCD
  | 33 => 0x6DFB23C651A2F
  | 34 => 0x71F75E8EC5F74
  | 35 => 0x75FEB564267C9
  | 36 => 0x7A11473EB0187
  | 37 => 0x7E2F336CF4E62
  | 38 => 0x82589994CCE13
  | 39 => 0x868D99B4492ED
  | 40 => 0x8ACE5422AA0DB
  | 41 => 0x8F1AE99157736
  | 42 => 0x93737B0CDC5E5
  | 43 => 0x97D829FDE4E50
  | 44 => 0x9C49182A3F090
  | 45 => 0xA0C667B5DE565
  | 46 => 0xA5503B23E255D
  | 47 => 0xA9E6B5579FDBF
  | 48 => 0xAE89F995AD3AD
  | 49 => 0xB33A2B84F15FB
  | 50 => 0xB7F76F2FB5E47
  | 51 => 0xBCC1E904BC1D2
  | 52 => 0xC199BDD85529C
  | 53 => 0xC67F12E57D14B
  | 54 => 0xCB720DCEF9069
  | 55 => 0xD072D4A07897C
  | 56 => 0xD5818DCFBA487
  | 57 => 0xDA9E603DB3285
  | 58 => 0xDFC97337B9B5F
  | 59 => 0xE502EE78B3FF6
  | 60 => 0xEA4AFA2A490DA
  | 61 => 0xEFA1BEE615A27
  | 62 => 0xF50765B6E4540
  | 63 => 0xFA7C1819E90D8
  | _ => 0

def sveFexpaZ (bits vl : Nat) (zn : ZReg) : ZReg :=
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let v := zn.getLane bits i
        let r : UInt64 :=
          if bits == 32 then
            let idx := (v &&& (0x3F : UInt64)).toNat
            let hi := ((v >>> UInt64.ofNat 6) &&& (0xFF : UInt64)) <<< UInt64.ofNat 23
            (hi + sveFexpaTableS idx) &&& (0xFFFFFFFF : UInt64)
          else
            let idx := (v &&& (0x3F : UInt64)).toNat
            let hi := ((v >>> UInt64.ofNat 6) &&& (0x7FF : UInt64)) <<< UInt64.ofNat 52
            hi + sveFexpaTableD idx
        go fuel (i + 1) (acc.setLane bits i r)
  go lanes 0 ZReg.zero

def sveLastActive (pred : PReg) (eb lanes : Nat) : Option Nat :=
  let rec go : Nat → Nat → Option Nat → Option Nat
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        go fuel (i + 1) (if svePredLane pred eb i then some i else acc)
  go lanes 0 none

def sveCompactZ (bits vl : Nat) (pred : PReg) (zn : ZReg) : ZReg :=
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → Nat → ZReg → ZReg
    | 0, _, _, acc => acc
    | fuel + 1, i, outIdx, acc =>
        if svePredLane pred eb i then
          go fuel (i + 1) (outIdx + 1) (acc.setLane bits outIdx (zn.getLane bits i))
        else go fuel (i + 1) outIdx acc
  go lanes 0 0 ZReg.zero

def sveExpandZ (bits vl : Nat) (pred : PReg) (zn : ZReg) : ZReg :=
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → Nat → ZReg → ZReg
    | 0, _, _, acc => acc
    | fuel + 1, i, x, acc =>
        if svePredLane pred eb i then
          go fuel (i + 1) (x + 1) (acc.setLane bits i (zn.getLane bits x))
        else go fuel (i + 1) x acc
  go lanes 0 0 ZReg.zero

def sveSpliceZ (bits vl : Nat) (pred : PReg) (zd zm : ZReg) : ZReg :=
  let lanes := vl / bits
  let eb := bits / 8
  match sveLastActive pred eb lanes with
  | none => zm
  | some last =>
      let rec go : Nat → Nat → ZReg → ZReg
        | 0, _, acc => acc
        | fuel + 1, i, acc =>
            let v :=
              if i <= last then zd.getLane bits i
              else zm.getLane bits (i - last - 1)
            go fuel (i + 1) (acc.setLane bits i v)
      go lanes 0 ZReg.zero

def sveIncDecPVal (isDec : Bool) (old : UInt64) (count : Nat) : UInt64 :=
  let delta := UInt64.ofNat count
  if isDec then old - delta else old + delta

def sveIncDecPSatVal (unsigned isDec : Bool) (old : UInt64) (count : Nat) : UInt64 :=
  if unsigned then
    let delta := UInt64.ofNat count
    if isDec then (if old < delta then 0 else old - delta)
    else (if old > (0xFFFFFFFFFFFFFFFF : UInt64) - delta then 0xFFFFFFFFFFFFFFFF else old + delta)
  else
    let delta : Int := Int.ofNat count
    let oldI := u64ToInt old
    let v := if isDec then oldI - delta else oldI + delta
    sveClampSigned v 64

def svePredConstCount (bits vl pattern : Nat) : Nat :=
  let lanes := vl / bits
  if pattern == 31 then lanes
  else if pattern == 0 then min lanes 1
  else min lanes pattern

def sveCountVecZ (isDec : Bool) (bits vl imm4 pattern : Nat)
    (zd : ZReg) : ZReg :=
  let lanes := vl / bits
  let count := svePredConstCount bits vl pattern
  let delta := UInt64.ofNat (count * (imm4 + 1))
  let mask := laneMaskN bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
        let old := zd.getLane bits e
        let v := if isDec then old - delta else old + delta
        go fuel (e + 1) (acc.setLane bits e (v &&& mask))
  go lanes 0 ZReg.zero

def svePredCount (bits vl : Nat) (pred : PReg) : Nat :=
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        go fuel (i + 1) (if svePredLane pred eb i then acc + 1 else acc)
  go lanes 0 0

def sveIncDecPVecSatZ (unsigned isDec : Bool) (bits vl : Nat)
    (pred : PReg) (zd : ZReg) : ZReg :=
  let count := svePredCount bits vl pred
  let lanes := vl / bits
  let mask := laneMaskN bits
  let delta : UInt64 := UInt64.ofNat count
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let old := zd.getLane bits i &&& mask
        let v :=
          if unsigned then
            if isDec then (if old < delta then 0 else old - delta)
            else if old > mask - delta then mask else old + delta
          else
            let oldI := laneSignedN old bits
            let deltaI : Int := Int.ofNat count
            let nv := if isDec then oldI - deltaI else oldI + deltaI
            sveClampSigned nv bits
        go fuel (i + 1) (acc.setLane bits i (v &&& mask))
  go lanes 0 zd

/-- SVE2 scalar saturating increment/decrement by predicate-constraint
    element count times immediate multiplier. -/
def sveSatIncDecScalarVal (unsigned isDec : Bool) (esize : Nat)
    (sf64 : Bool) (vl : Nat) (old : UInt64) (imm4 pattern : UInt32) : UInt64 :=
  let lanes := vl / esize
  let count := svePtrueActive pattern lanes * (imm4.toNat + 1)
  let ssize := if sf64 then 64 else 32
  let maskS := laneMaskN ssize
  let oldM := old &&& maskS
  let res : UInt64 :=
    if unsigned then
      let oldN := oldM.toNat
      let maxN := maskS.toNat
      if isDec then
        if oldN < count then 0 else UInt64.ofNat (oldN - count)
      else
        let s := oldN + count
        UInt64.ofNat (if s > maxN then maxN else s)
    else
      let oldI := laneSignedN oldM ssize
      let d : Int := Int.ofNat count
      let nv := if isDec then oldI - d else oldI + d
      signedLaneToBits (sveClampSignedInt nv ssize) ssize &&& maskS
  if unsigned then res &&& maskS else signExtendN res ssize

/-- SVE2 vector saturating increment/decrement by predicate-constraint
    element count times immediate multiplier. -/
def sveSatIncDecVecZ (unsigned isDec : Bool) (bits vl : Nat)
    (zd : ZReg) (imm4 pattern : UInt32) : ZReg :=
  let lanes := vl / bits
  let count := svePtrueActive pattern lanes * (imm4.toNat + 1)
  let mask := laneMaskN bits
  let maxN := mask.toNat
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let old := zd.getLane bits i &&& mask
        let v : UInt64 :=
          if unsigned then
            let oldN := old.toNat
            if isDec then
              if oldN < count then 0 else UInt64.ofNat (oldN - count)
            else
              let s := oldN + count
              UInt64.ofNat (if s > maxN then maxN else s)
          else
            let oldI := laneSignedN old bits
            let d : Int := Int.ofNat count
            let nv := if isDec then oldI - d else oldI + d
            sveClampSigned nv bits
        go fuel (i + 1) (acc.setLane bits i (v &&& mask))
  go lanes 0 zd

def sveClastZ (after : Bool) (bits vl : Nat) (pred : PReg)
    (zd zm : ZReg) : ZReg :=
  let lanes := vl / bits
  let eb := bits / 8
  match sveLastActive pred eb lanes with
  | none => zd
  | some last =>
      let idx := if after then (last + 1) % lanes else last
      let v := zm.getLane bits idx
      let rec go : Nat → Nat → ZReg → ZReg
        | 0, _, acc => acc
        | fuel + 1, i, acc => go fuel (i + 1) (acc.setLane bits i v)
      go lanes 0 ZReg.zero

def sveBitAt (v : UInt64) (i : Nat) : Bool :=
  ((v >>> UInt64.ofNat i) &&& (1 : UInt64)) != 0

def sveBitSet (v : UInt64) (i : Nat) : UInt64 :=
  v ||| ((1 : UInt64) <<< UInt64.ofNat i)

def svePopcountMask (bits : Nat) (mask : UInt64) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        go fuel (i + 1) (if sveBitAt mask i then acc + 1 else acc)
  go bits 0 0

def sveBextLane (bits : Nat) (zn zm : UInt64) : UInt64 :=
  let rec go : Nat → Nat → Nat → UInt64 → UInt64
    | 0, _, _, acc => acc
    | fuel + 1, i, outPos, acc =>
        if sveBitAt zm i then
          let acc' := if sveBitAt zn i then sveBitSet acc outPos else acc
          go fuel (i + 1) (outPos + 1) acc'
        else go fuel (i + 1) outPos acc
  go bits 0 0 0

def sveBdepLane (bits : Nat) (zn zm : UInt64) : UInt64 :=
  let rec go : Nat → Nat → Nat → UInt64 → UInt64
    | 0, _, _, acc => acc
    | fuel + 1, i, inPos, acc =>
        if sveBitAt zm i then
          let acc' := if sveBitAt zn inPos then sveBitSet acc i else acc
          go fuel (i + 1) (inPos + 1) acc'
        else go fuel (i + 1) inPos acc
  go bits 0 0 0

def sveBgrpLane (bits : Nat) (zn zm : UInt64) : UInt64 :=
  let ones := svePopcountMask bits zm
  let rec go : Nat → Nat → Nat → Nat → UInt64 → UInt64
    | 0, _, _, _, acc => acc
    | fuel + 1, i, pos1, pos0, acc =>
        let b := sveBitAt zn i
        if sveBitAt zm i then
          let acc' := if b then sveBitSet acc pos1 else acc
          go fuel (i + 1) (pos1 + 1) pos0 acc'
        else
          let acc' := if b then sveBitSet acc pos0 else acc
          go fuel (i + 1) pos1 (pos0 + 1) acc'
  go bits 0 0 ones 0

def sveBitpermZ (kind : SveBitpermKind) (bits vl : Nat)
    (zn zm : ZReg) : ZReg :=
  let lanes := vl / bits
  let laneMask := laneMaskN bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let a := zn.getLane bits i &&& laneMask
        let m := zm.getLane bits i &&& laneMask
        let r :=
          match kind with
          | .bext => sveBextLane bits a m
          | .bdep => sveBdepLane bits a m
          | .bgrp => sveBgrpLane bits a m
        go fuel (i + 1) (acc.setLane bits i (r &&& laneMask))
  go lanes 0 ZReg.zero

def sveComplexAddZ (saturate rot270 : Bool) (bits vl : Nat)
    (zd zm : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let pairs := vl / (bits * 2)
  let rec go : Nat → Nat → Nat → ZReg → ZReg
    | 0, _, _, acc => acc
    | fuel + 1, i, idx, acc =>
        let ar := laneSignedN (zd.getLane bits idx) bits
        let ai := laneSignedN (zd.getLane bits (idx + 1)) bits
        let br := laneSignedN (zm.getLane bits idx) bits
        let bi := laneSignedN (zm.getLane bits (idx + 1)) bits
        let rr := if rot270 then ar + bi else ar - bi
        let ri := if rot270 then ai - br else ai + br
        let r0 := (if saturate then sveClampSigned rr bits
          else signedLaneToBits rr bits) &&& mask
        let r1 := (if saturate then sveClampSigned ri bits
          else signedLaneToBits ri bits) &&& mask
        let acc' := (acc.setLane bits idx r0).setLane bits (idx + 1) r1
        go fuel (i + 1) (idx + 2) acc'
  go pairs 0 0 zd

def sveWrapIntToBits (v : Int) (bits : Nat) : UInt64 :=
  let d := 2 ^ bits
  let q := floorDivIntNat v d
  UInt64.ofNat ((v - q * ((d : Nat) : Int)).toNat)

def sveComplexMlaZ (saturate : Bool) (rot : UInt32) (bits vl : Nat)
    (zd zn zm : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let pairs := vl / (bits * 2)
  let rec go : Nat → Nat → Nat → ZReg → ZReg
    | 0, _, _, acc => acc
    | fuel + 1, i, idx, acc =>
        let ar := laneSignedN (zn.getLane bits idx) bits
        let ai := laneSignedN (zn.getLane bits (idx + 1)) bits
        let br := laneSignedN (zm.getLane bits idx) bits
        let bi := laneSignedN (zm.getLane bits (idx + 1)) bits
        let pr := ar * br - ai * bi
        let pi := ar * bi + ai * br
        let (rr, ri) :=
          match rot.toNat % 4 with
          | 0 => (pr, pi)
          | 1 => (-pi, pr)
          | 2 => (-pr, -pi)
          | _ => (pi, -pr)
        let dr := laneSignedN (zd.getLane bits idx) bits
        let di := laneSignedN (zd.getLane bits (idx + 1)) bits
        let (r0, r1) :=
          if saturate then
            let hr := floorDivIntNat (2 * rr + ((2 : Int) ^ (bits - 1))) (2 ^ bits)
            let hi := floorDivIntNat (2 * ri + ((2 : Int) ^ (bits - 1))) (2 ^ bits)
            (sveClampSigned (dr + hr) bits, sveClampSigned (di + hi) bits)
          else
            (sveWrapIntToBits (dr + rr) bits &&& mask,
             sveWrapIntToBits (di + ri) bits &&& mask)
        let acc' := (acc.setLane bits idx r0).setLane bits (idx + 1) r1
        go fuel (i + 1) (idx + 2) acc'
  go pairs 0 0 zd

def sveMmlaSignedByte (signed : Bool) (v : UInt64) : Int :=
  let b := v &&& (0xFF : UInt64)
  if signed then laneSignedN b 8 else Int.ofNat b.toNat

def sveMmlaDot4 (signedN signedM : Bool) (zn zm : ZReg)
    (zBase mBase : Nat) : Int :=
  let rec go : Nat → Nat → Int
    | 0, _ => 0
    | fuel + 1, j =>
        let a := sveMmlaSignedByte signedN (zn.getLane 8 (zBase + j))
        let b := sveMmlaSignedByte signedM (zm.getLane 8 (mBase + j))
        a * b + go fuel (j + 1)
  go 4 0

def sveMmlaZ (kind : SveMmlaKind) (vl : Nat)
    (zd zn zm : ZReg) : ZReg :=
  let signedN := kind == .smmla
  let signedM := kind == .smmla || kind == .usmmla
  let blocks := vl / 128
  let rec goBlock : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, b, acc =>
        let base := b * 16
        let rec goOut : Nat → Nat → ZReg → ZReg
          | 0, _, a => a
          | f + 1, lane, a =>
              let row := lane / 2
              let col := lane % 2
              let zBase := base + 8 * row
              let mBase := base + 8 * col
              let old := (zd.getLane 32 (b * 4 + lane)) &&& (0xFFFFFFFF : UInt64)
              let d0 := sveMmlaDot4 signedN signedM zn zm zBase mBase
              let d1 := sveMmlaDot4 signedN signedM zn zm (zBase + 4) (mBase + 4)
              let r := (signedLaneToBits (Int.ofNat old.toNat + d0 + d1) 32) &&&
                (0xFFFFFFFF : UInt64)
              goOut f (lane + 1) (a.setLane 32 (b * 4 + lane) r)
        goBlock fuel (b + 1) (goOut 4 0 acc)
  goBlock blocks 0 zd

def sveFcmlaZ (bits vl : Nat) (rot : UInt32) (pred : PReg)
    (zda zn zm : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let pairs := vl / (bits * 2)
  let eb := bits / 8
  let size : VecSize := if bits == 16 then .h8 else if bits == 32 then .s4 else .d2
  let selA : Nat := rot.toNat % 2
  let selB : Nat := 1 - selA
  let negI : Bool := (rot &&& 2) != 0
  let negR : Bool := ((rot &&& 1) != 0) != ((rot &&& 2) != 0)
  let rec go : Nat → Nat → Nat → ZReg → ZReg
    | 0, _, _, acc => acc
    | fuel + 1, p, idx, acc =>
        let a := zn.getLane bits (idx + selA) &&& mask
        let bRealRaw := zm.getLane bits (idx + selA) &&& mask
        let bImagRaw := zm.getLane bits (idx + selB) &&& mask
        let bReal :=
          if negR then (vecFpUnaryLane size .fneg bRealRaw) &&& mask else bRealRaw
        let bImag :=
          if negI then (vecFpUnaryLane size .fneg bImagRaw) &&& mask else bImagRaw
        let addendR := acc.getLane bits idx
        let addendI := acc.getLane bits (idx + 1)
        let r0 :=
          if svePredLane pred eb idx then
            vecFpFmaLane size addendR a bReal &&& mask
          else addendR
        let r1 :=
          if svePredLane pred eb (idx + 1) then
            vecFpFmaLane size addendI a bImag &&& mask
          else addendI
        let acc' := (acc.setLane bits idx r0).setLane bits (idx + 1) r1
        go fuel (p + 1) (idx + 2) acc'
  go pairs 0 0 zda

def sveFmmlaZ (isDouble : Bool) (vl : Nat)
    (zda zn zm : ZReg) : ZReg :=
  let elemBits := if isDouble then 64 else 32
  let groupBits := if isDouble then 256 else 128
  let groups := vl / groupBits
  let rec goGroup : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, g, acc =>
        let base := g * 4
        let compute (i j : Nat) : UInt64 :=
          let n0 := zn.getLane elemBits (base + i * 2)
          let n1 := zn.getLane elemBits (base + i * 2 + 1)
          let m0 := zm.getLane elemBits (base + j * 2)
          let m1 := zm.getLane elemBits (base + j * 2 + 1)
          let a := zda.getLane elemBits (base + i * 2 + j)
          if isDouble then
            let p0 := floatBits n0 * floatBits m0
            let p1 := floatBits n1 * floatBits m1
            let inner := p0 + p1
            bitsFloat (floatBits a + inner)
          else
            let p0 := float32Bits n0.toUInt32 * float32Bits m0.toUInt32
            let p1 := float32Bits n1.toUInt32 * float32Bits m1.toUInt32
            let inner := p0 + p1
            let r : Float32 := float32Bits a.toUInt32 + inner
            (bitsFloat32 r).toUInt64 &&& (0xFFFFFFFF : UInt64)
        let acc := acc.setLane elemBits (base + 0) (compute 0 0)
        let acc := acc.setLane elemBits (base + 1) (compute 0 1)
        let acc := acc.setLane elemBits (base + 2) (compute 1 0)
        let acc := acc.setLane elemBits (base + 3) (compute 1 1)
        goGroup fuel (g + 1) acc
  goGroup groups 0 zda

def sveFmmlaF16Z (vl : Nat) (zda zn zm : ZReg) : ZReg :=
  let segments := vl / 128
  let rec goSeg : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, s, acc =>
        let addBase := s * 4
        let halfBase := s * 8
        let compute (i j : Nat) : UInt64 :=
          let nBase := halfBase + i * 4
          let mBase := halfBase + j * 4
          let prod0 := fpDotF16Lane
            (zn.getLane 16 nBase) (zn.getLane 16 (nBase + 1))
            (zm.getLane 16 mBase) (zm.getLane 16 (mBase + 1))
          let prod1 := fpDotF16Lane
            (zn.getLane 16 (nBase + 2)) (zn.getLane 16 (nBase + 3))
            (zm.getLane 16 (mBase + 2)) (zm.getLane 16 (mBase + 3))
          let inner := vecFpBinLane .s4 .fadd prod0 prod1
          let addend := acc.getLane 32 (addBase + 2 * i + j)
          vecFpBinLane .s4 .fadd addend inner &&& (0xFFFFFFFF : UInt64)
        let acc := acc.setLane 32 (addBase + 0) (compute 0 0)
        let acc := acc.setLane 32 (addBase + 1) (compute 0 1)
        let acc := acc.setLane 32 (addBase + 2) (compute 1 0)
        let acc := acc.setLane 32 (addBase + 3) (compute 1 1)
        goSeg fuel (s + 1) acc
  goSeg segments 0 zda

def sveRax1Z (vl : Nat) (zn zm : ZReg) : ZReg :=
  let lanes := vl / 64
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let a := zn.getLane 64 i
        let b := zm.getLane 64 i
        let rot := (b <<< UInt64.ofNat 1) ||| (b >>> UInt64.ofNat 63)
        go fuel (i + 1) (acc.setLane 64 i (a ^^^ rot))
  go lanes 0 ZReg.zero

def svePermuteZ (kind : SvePermKind) (bits vl : Nat) (zn zm : ZReg) : ZReg :=
  let lanes := vl / bits
  let half := lanes / 2
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let v :=
          match kind with
          | .zip1 =>
              if i % 2 == 0 then zn.getLane bits (i / 2) else zm.getLane bits (i / 2)
          | .zip2 =>
              if i % 2 == 0 then zn.getLane bits (half + i / 2)
              else zm.getLane bits (half + i / 2)
          | .uzp1 =>
              if i < half then zn.getLane bits (2 * i)
              else zm.getLane bits (2 * (i - half))
          | .uzp2 =>
              if i < half then zn.getLane bits (2 * i + 1)
              else zm.getLane bits (2 * (i - half) + 1)
          | .trn1 =>
              if i % 2 == 0 then zn.getLane bits i else zm.getLane bits (i - 1)
          | .trn2 =>
              if i % 2 == 0 then zn.getLane bits (i + 1) else zm.getLane bits i
        go fuel (i + 1) (acc.setLane bits i v)
  go lanes 0 ZReg.zero

def sveRevZ (bits vl : Nat) (zn : ZReg) : ZReg :=
  let lanes := vl / bits
  if lanes == 0 then ZReg.zero
  else
    let rec go : Nat → Nat → ZReg → ZReg
      | 0, _, acc => acc
      | fuel + 1, i, acc =>
          go fuel (i + 1) (acc.setLane bits i (zn.getLane bits (lanes - 1 - i)))
    go lanes 0 ZReg.zero

/-- SVE REVB/REVH/REVW: reverse groups of swBits within active elements,
    with merging or zeroing predication. -/
def sveRevWithinZ (swBits bits vl : Nat) (zeroing : Bool) (pred : PReg)
    (zd zn : ZReg) : ZReg :=
  let lanes := vl / bits
  let eb := bits / 8
  let mask := laneMaskN bits
  let groups := bits / swBits
  let groupMask := laneMaskN swBits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let src := zn.getLane bits i &&& mask
          let rec rev : Nat → Nat → UInt64 → UInt64
            | 0, _, out => out &&& mask
            | n + 1, g, out =>
                let srcShift := UInt64.ofNat ((groups - 1 - g) * swBits)
                let dstShift := UInt64.ofNat (g * swBits)
                let chunk := (src >>> srcShift) &&& groupMask
                rev n (g + 1) (out ||| (chunk <<< dstShift))
          go fuel (i + 1) (acc.setLane bits i (rev groups 0 0))
        else go fuel (i + 1) acc
  go lanes 0 (if zeroing then ZReg.zero else zd)

/-- SVE2 shift left long by immediate (bottom/top), widening source
    elements to double width. -/
def sveShiftLongZ (unsigned top : Bool) (bits vl : Nat)
    (zd zn : ZReg) (amount : Nat) : ZReg :=
  let wideBits := 2 * bits
  let lanes := vl / wideBits
  let srcMask := laneMaskN bits
  let wideMask := laneMaskN wideBits
  let srcOff := if top then 1 else 0
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
        let raw := zn.getLane bits (2 * e + srcOff) &&& srcMask
        let v : Int :=
          if unsigned then (raw.toNat : Int) else laneSignedN raw bits
        let r := signedLaneToBits (v * ((2 : Int) ^ amount)) wideBits
          &&& wideMask
        go fuel (e + 1) (acc.setLane wideBits e r)
  go lanes 0 zd

def smeFloorLog2 (n : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | fuel + 1, m, acc =>
        if m < 2 then acc else go fuel (m / 2) (acc + 1)
  go 64 n 0

/-- Decode a 16-bit predicate-as-counter value into (count, log2(element
    bytes), invert), following Arm `CounterToPredicate`. -/
def smePredCountInfo (raw : UInt64) (vl : Nat) :
    Option (Nat × Nat × Bool) :=
  let low := (raw &&& 0xF).toNat
  if low == 0 then none
  else
    let pLog2 :=
      if low % 2 == 1 then 0
      else if (low / 2) % 2 == 1 then 1
      else if (low / 4) % 2 == 1 then 2
      else 3
    let maxbit := smeFloorLog2 ((vl / 8) * 4)
    let maxMask : UInt64 :=
      ((1 : UInt64) <<< UInt64.ofNat (maxbit + 1)) - 1
    let count :=
      ((raw &&& maxMask) >>> UInt64.ofNat (pLog2 + 1)).toNat
    let invert := ((raw >>> 15) &&& 1) != 0
    some (count, pLog2, invert)

def counterToPredicateActive (raw : UInt64) (vl elemBits idx : Nat) : Bool :=
  match smePredCountInfo raw vl with
  | none => false
  | some (count, pLog2, invert) =>
      let psize := 1 <<< pLog2
      let vpsize := max 1 (elemBits / 8)
      let cElem := (idx * vpsize) / psize
      let active := cElem < count
      if invert then !active else active

/-- Arm `EncodePredCount` for a predicate-as-counter value. -/
def encodePredCount (esizeBits elements count : Nat) (invert : Bool) : UInt64 :=
  if count == 0 then 0
  else
    let pLog2 :=
      if esizeBits == 8 then 0 else if esizeBits == 16 then 1
      else if esizeBits == 32 then 2 else 3
    let effInvert := invert || (!invert && count == elements)
    let c :=
      if invert then elements - count
      else if count == elements then 0 else count
    let pred :=
      ((((UInt64.ofNat c) <<< 1) ||| 1) <<< UInt64.ofNat pLog2) |||
        (if effInvert then (1 : UInt64) <<< 15 else 0)
    pred &&& 0xFFFF

def sveSelMultiReg (bits vl : Nat) (raw : UInt64) (r : Nat)
    (zn zm : ZReg) : ZReg :=
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let v :=
          if counterToPredicateActive raw vl bits (r * lanes + i)
          then zn.getLane bits i else zm.getLane bits i
        go fuel (i + 1) (acc.setLane bits i v)
  go lanes 0 ZReg.zero

def sveSelMultiState (bits nreg vl : Nat) (raw : UInt64)
    (zd zn zm : Reg) (sve : SveState) : SveState :=
  let rec go : Nat → SveState → SveState
    | 0, acc => acc
    | r + 1, acc =>
        let z := sveSelMultiReg bits vl raw r
          (sve.getZ (x (zn.val + r))) (sve.getZ (x (zm.val + r)))
        go r (acc.setZ (x (zd.val + r)) z)
  go nreg sve

def sveSelZ (bits vl : Nat) (pred : PReg) (zn zm : ZReg) : ZReg :=
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let v := if svePredLane pred eb i then zn.getLane bits i else zm.getLane bits i
        go fuel (i + 1) (acc.setLane bits i v)
  go lanes 0 ZReg.zero

def sveCntpVal (bits vl : Nat) (pg pn : PReg) : Nat :=
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pg eb i && svePredLane pn eb i then
          go fuel (i + 1) (acc + 1)
        else go fuel (i + 1) acc
  go lanes 0 0

def sveCntpCounterVal (bits vl width : Nat) (raw : UInt64) : Nat :=
  let total := width * (vl / bits)
  let rec go : Nat → Nat → Nat
    | 0, _ => 0
    | fuel + 1, i =>
        (if counterToPredicateActive raw vl bits i then 1 else 0) +
          go fuel (i + 1)
  go total 0

def svePextMask (bits vl part : Nat) (raw : UInt64) : PReg :=
  let lanes := vl / bits
  let eb := bits / 8
  let base := part * lanes
  let rec go : Nat → Nat → PReg → PReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let acc' :=
          if counterToPredicateActive raw vl bits (base + i)
          then acc.setBit (i * eb) else acc
        go fuel (i + 1) acc'
  go lanes 0 PReg.zero

def svePredCountFlags (elements count : Nat) (invert : Bool) : Flags :=
  let z := count == 0
  if !invert then
    { n := count != 0, z := z, c := count != elements, v := false }
  else
    { n := count == elements, z := z, c := count != 0, v := false }

def sveWhileCounterCount (signed orEqual lowToHigh : Bool)
    (start limit : UInt64) (elements : Nat) : Nat :=
  if lowToHigh then
    let rec goUp : Nat → Nat → Nat → Nat
      | 0, _, acc => acc
      | fuel + 1, k, acc =>
          let a := start + UInt64.ofNat k
          let cond :=
            if signed then
              let ai := laneSignedN a 64
              let bi := laneSignedN limit 64
              if orEqual then ai <= bi else ai < bi
            else if orEqual then a <= limit else a < limit
          if cond then goUp fuel (k + 1) (acc + 1) else acc
    goUp elements 0 0
  else
    let rec goDown : Nat → Nat → Nat → Nat
      | 0, _, acc => acc
      | fuel + 1, k, acc =>
          let a := start - UInt64.ofNat k
          let cond :=
            if signed then
              let ai := laneSignedN a 64
              let bi := laneSignedN limit 64
              if orEqual then ai >= bi else ai > bi
            else if orEqual then a >= limit else a > limit
          if cond then goDown fuel (k + 1) (acc + 1) else acc
    goDown elements 0 0

def sveClampInt (v lo hi : Int) : Int :=
  if v < lo then lo else if v > hi then hi else v

def sveSatArithLane (kind : SveSatKind) (bits : Nat) (a b : UInt64) : UInt64 :=
  let mask := laneMaskN bits
  match kind with
  | .sqadd | .sqsub =>
      let av := laneSignedN a bits
      let bv := laneSignedN b bits
      let raw := if kind == .sqsub then av - bv else av + bv
      let lim : Int := Int.ofNat (2 ^ (bits - 1))
      let r := sveClampInt raw (-lim) (lim - 1)
      signedLaneToBits r bits &&& mask
  | .uqadd | .uqsub =>
      let av : Int := Int.ofNat ((a &&& mask).toNat)
      let bv : Int := Int.ofNat ((b &&& mask).toNat)
      let raw := if kind == .uqsub then av - bv else av + bv
      let hi : Int := Int.ofNat ((2 ^ bits) - 1)
      let r := sveClampInt raw 0 hi
      UInt64.ofNat r.toNat &&& mask

def sveSatArithZ (kind : SveSatKind) (bits vl : Nat) (zn zm : ZReg) : ZReg :=
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let r := sveSatArithLane kind bits (zn.getLane bits i) (zm.getLane bits i)
        go fuel (i + 1) (acc.setLane bits i r)
  go lanes 0 ZReg.zero

def sveUnpkZ (signed high : Bool) (bits vl : Nat) (zn : ZReg) : ZReg :=
  let srcBits := bits / 2
  let lanes := vl / bits
  let start := if high then lanes else 0
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let v := zn.getLane srcBits (start + i)
        let w := if signed then signExtendN v srcBits else v &&& laneMaskN srcBits
        go fuel (i + 1) (acc.setLane bits i (w &&& laneMaskN bits))
  go lanes 0 ZReg.zero

def sveFpFmaZ (kind : SveFpFmaKind) (bits vl : Nat) (pred : PReg)
    (zd zn zm : ZReg) : ZReg :=
  let lanes := vl / bits
  let eb := bits / 8
  let size : VecSize :=
    if bits == 16 then .h8 else if bits == 32 then .s4 else .d2
  let mask := laneMaskN bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let d := acc.getLane bits i
          let a := zn.getLane bits i
          let b := zm.getLane bits i
          let negLane := fun v => vecFpUnaryLane size .fneg v
          let r :=
            match kind with
            | .fmla => vecFpFmaLane size d a b
            | .fmls => vecFpFmaLane size d (negLane a) b
            | .fmad => vecFpFmaLane size b d a
            | .fmsb => vecFpFmaLane size b (negLane d) a
            | .fnmla => vecFpFmaLane size (negLane d) (negLane a) b
            | .fnmls => vecFpFmaLane size (negLane d) a b
            | .fnmad => vecFpFmaLane size (negLane b) (negLane d) a
            | .fnmsb => vecFpFmaLane size (negLane b) d a
          go fuel (i + 1) (acc.setLane bits i (r &&& mask))
        else go fuel (i + 1) acc
  go lanes 0 zd

def sveFpPredBinZ (bits vl : Nat) (op : VecFpBinKind) (pred : PReg)
    (zd zm : ZReg) : ZReg :=
  let lanes := vl / bits
  let eb := bits / 8
  let size : VecSize :=
    if bits == 16 then .h8 else if bits == 32 then .s4 else .d2
  let mask := laneMaskN bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let d := acc.getLane bits i
          let b := zm.getLane bits i
          let r := vecFpBinLane size op d b
          go fuel (i + 1) (acc.setLane bits i (r &&& mask))
        else go fuel (i + 1) acc
  go lanes 0 zd

/-- SVE FSUBR (vectors): reversed subtract with merging predication. -/
def sveFpSubrZ (bits vl : Nat) (pred : PReg)
    (zd zm : ZReg) : ZReg :=
  let lanes := vl / bits
  let eb := bits / 8
  let size : VecSize :=
    if bits == 16 then .h8 else if bits == 32 then .s4 else .d2
  let mask := laneMaskN bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let a := zd.getLane bits i
          let b := zm.getLane bits i
          let r := vecFpBinLane size .fsub b a
          go fuel (i + 1) (acc.setLane bits i (r &&& mask))
        else go fuel (i + 1) acc
  go lanes 0 zd

/-- Floating-point immediate encoding used by the predicated SVE immediate
    forms: A/FMUL use 0.5/1.0 or 0.5/2.0; min/max use 0.0/1.0. -/
def sveFpImmBits (op : SveFpImmOp) (bits : Nat) (immOne : Bool) : UInt64 :=
  let half : UInt64 :=
    if bits == 16 then 0x3800
    else if bits == 32 then 0x3F000000
    else 0x3FE0000000000000
  let one : UInt64 :=
    if bits == 16 then 0x3C00
    else if bits == 32 then 0x3F800000
    else 0x3FF0000000000000
  let two : UInt64 :=
    if bits == 16 then 0x4000
    else if bits == 32 then 0x40000000
    else 0x4000000000000000
  match op with
  | .fadd | .fsub | .fsubr => if immOne then one else half
  | .fmul => if immOne then two else half
  | .fmaxnm | .fminnm | .fmax | .fmin => if immOne then one else 0

def sveFpImmBaseOp : SveFpImmOp → VecFpBinKind
  | .fadd => .fadd
  | .fsub => .fsub
  | .fsubr => .fsub
  | .fmul => .fmul
  | .fmaxnm => .fmaxnm
  | .fminnm => .fminnm
  | .fmax => .fmax
  | .fmin => .fmin

/-- SVE predicated floating-point immediate operations. -/
def sveFpPredImmZ (op : SveFpImmOp) (bits vl : Nat) (immOne : Bool)
    (pred : PReg) (zd : ZReg) : ZReg :=
  let lanes := vl / bits
  let eb := bits / 8
  let size : VecSize :=
    if bits == 16 then .h8 else if bits == 32 then .s4 else .d2
  let mask := laneMaskN bits
  let imm := sveFpImmBits op bits immOne
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let a := acc.getLane bits i
          let r :=
            match op with
            | .fsubr => vecFpBinLane size .fsub imm a
            | _ => vecFpBinLane size (sveFpImmBaseOp op) a imm
          go fuel (i + 1) (acc.setLane bits i (r &&& mask))
        else go fuel (i + 1) acc
  go lanes 0 zd

def sveFpPairZ (bits vl : Nat) (op : VecFpBinKind) (pred : PReg)
    (zd zm : ZReg) : ZReg :=
  let lanes := vl / bits
  let eb := bits / 8
  let size : VecSize :=
    if bits == 16 then .h8 else if bits == 32 then .s4 else .d2
  let mask := laneMaskN bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let src := if i % 2 == 0 then zd else zm
          let j := i / 2
          let a := src.getLane bits (2 * j)
          let b := src.getLane bits (2 * j + 1)
          let r := (vecFpBinLane size op a b) &&& mask
          go fuel (i + 1) (acc.setLane bits i r)
        else go fuel (i + 1) acc
  go lanes 0 zd

def fpBitsIsZeroInf (bits : Nat) (v : UInt64) : Bool × Bool :=
  let signInf : UInt64 := if bits == 16 then 0x7C00
    else if bits == 32 then 0x7F800000 else 0x7FF0000000000000
  let sign : UInt64 := if bits == 16 then 0x8000
    else if bits == 32 then 0x80000000 else 0x8000000000000000
  let mag := v &&& ~~~sign
  let exp := mag &&& signInf
  (mag == 0, exp == signInf)

def sveFmulxLane (bits : Nat) (a b : UInt64) : UInt64 :=
  let maskBits : Nat := bits - 1
  let (az, ai) := fpBitsIsZeroInf bits a
  let (bz, bi) := fpBitsIsZeroInf bits b
  if (az && bi) || (ai && bz) then
    let sa := (a >>> UInt64.ofNat maskBits) &&& 1
    let sb := (b >>> UInt64.ofNat maskBits) &&& 1
    let sign := (sa ^^^ sb) <<< UInt64.ofNat maskBits
    let two : UInt64 := if bits == 16 then 0x4000
      else if bits == 32 then 0x40000000 else 0x4000000000000000
    sign ||| two
  else if bits == 64 then
    bitsFloat (floatBits a * floatBits b)
  else if bits == 32 then
    (bitsFloat32 (float32Bits a.toUInt32 * float32Bits b.toUInt32)).toUInt64
  else
    let fa := float32Bits (fp16ToFloat32Bits a.toUInt32)
    let fb := float32Bits (fp16ToFloat32Bits b.toUInt32)
    (f32ToFp16Bits (bitsFloat32 (fa * fb))).toUInt64

def sveFdivrZ (bits vl : Nat) (pred : PReg) (zd zm : ZReg) : ZReg :=
  let lanes := vl / bits
  let eb := bits / 8
  let mask := laneMaskN bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let a := zd.getLane bits i
          let b := zm.getLane bits i
          let r : UInt64 :=
            if bits == 64 then
              bitsFloat (floatBits b / floatBits a)
            else if bits == 32 then
              (bitsFloat32 (float32Bits b.toUInt32 / float32Bits a.toUInt32)).toUInt64
            else
              let fa := float32Bits (fp16ToFloat32Bits a.toUInt32)
              let fb := float32Bits (fp16ToFloat32Bits b.toUInt32)
              (f32ToFp16Bits (bitsFloat32 (fb / fa))).toUInt64
          go fuel (i + 1) (acc.setLane bits i (r &&& mask))
        else go fuel (i + 1) acc
  go lanes 0 zd

def sveFmulxZ (bits vl : Nat) (pred : PReg) (zd zm : ZReg) : ZReg :=
  let lanes := vl / bits
  let eb := bits / 8
  let mask := laneMaskN bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let r := sveFmulxLane bits (zd.getLane bits i) (zm.getLane bits i)
          go fuel (i + 1) (acc.setLane bits i (r &&& mask))
        else go fuel (i + 1) acc
  go lanes 0 zd

def sveXarZ (bits vl : Nat) (zd zm : ZReg) (imm : UInt32) : ZReg :=
  let lanes := vl / bits
  let mask := laneMaskN bits
  let sh := imm.toNat % bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let t := (zd.getLane bits i ^^^ zm.getLane bits i) &&& mask
        let r :=
          if sh == 0 then t
          else ((t >>> UInt64.ofNat sh) |||
            (t <<< UInt64.ofNat (bits - sh))) &&& mask
        go fuel (i + 1) (acc.setLane bits i r)
  go lanes 0 ZReg.zero

def sveFabdZ (bits vl : Nat) (pred : PReg) (zd zm : ZReg) : ZReg :=
  let lanes := vl / bits
  let eb := bits / 8
  let mask := laneMaskN bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let a := zd.getLane bits i
          let b := zm.getLane bits i
          let r : UInt64 :=
            if bits == 64 then
              bitsFloat (floatBits a - floatBits b) &&& 0x7FFFFFFFFFFFFFFF
            else if bits == 32 then
              (bitsFloat32 (float32Bits a.toUInt32 - float32Bits b.toUInt32) &&&
                (0x7FFFFFFF : UInt32)).toUInt64
            else
              let fa := float32Bits (fp16ToFloat32Bits a.toUInt32)
              let fb := float32Bits (fp16ToFloat32Bits b.toUInt32)
              let diff := (bitsFloat32 (fa - fb)) &&& (0x7FFFFFFF : UInt32)
              (f32ToFp16Bits diff).toUInt64
          go fuel (i + 1) (acc.setLane bits i (r &&& mask))
        else go fuel (i + 1) acc
  go lanes 0 zd

def sveInsrZ (bits vl : Nat) (zd : ZReg) (v : UInt64) : ZReg :=
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        go fuel (i + 1) (acc.setLane bits i (zd.getLane bits (i - 1)))
  go (lanes - 1) 1 ZReg.zero |>.setLane bits 0 (v &&& laneMaskN bits)

def sveFpCmpMask (kind : SveFpCmpKind) (bits vl : Nat) (pred : PReg)
    (zn zm : ZReg) : PReg :=
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → PReg → PReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let a := zn.getLane bits i
          let b := zm.getLane bits i
          let cond :=
            if bits == 32 then
              let fa := float32Bits a.toUInt32
              let fb := float32Bits b.toUInt32
              let nan := Float32.isNaN fa || Float32.isNaN fb
              let x := Float32.toFloat fa
              let y := Float32.toFloat fb
              match kind with
              | .eq => !nan && x == y
              | .ne => nan || x != y
              | .ge => !nan && x >= y
              | .gt => !nan && x > y
              | .lt => !nan && x < y
              | .le => !nan && x <= y
              | .uo => nan
              | .acge => !nan && Float.abs x >= Float.abs y
              | .acgt => !nan && Float.abs x > Float.abs y
            else
              let fa := floatBits a
              let fb := floatBits b
              let nan := Float.isNaN fa || Float.isNaN fb
              match kind with
              | .eq => !nan && fa == fb
              | .ne => nan || fa != fb
              | .ge => !nan && fa >= fb
              | .gt => !nan && fa > fb
              | .lt => !nan && fa < fb
              | .le => !nan && fa <= fb
              | .uo => nan
              | .acge => !nan && Float.abs fa >= Float.abs fb
              | .acgt => !nan && Float.abs fa > Float.abs fb
          go fuel (i + 1) (if cond then acc.setBit (i * eb) else acc)
        else go fuel (i + 1) acc
  go lanes 0 PReg.zero

def smeGetRow (sme : SmeState) (row : Nat) : ZReg :=
  if h : row < 256 then sme.za ⟨row, h⟩ else ZReg.zero

def smeSetRow (sme : SmeState) (row : Nat) (v : ZReg) : SmeState :=
  if h : row < 256 then
    { sme with za := fun j => if j = ⟨row, h⟩ then v else sme.za j }
  else sme

def smeRowGetElem (row : ZReg) (e col : Nat) : UInt64 :=
  let rec go : Nat → Nat → UInt64
    | 0, _ => 0
    | n + 1, k =>
        let b := row.getLane 8 (col + k)
        (b <<< UInt64.ofNat (8 * k)) ||| go n (k + 1)
  go e 0

def smeRowSetElem (row : ZReg) (v : UInt64) (e col : Nat) : ZReg :=
  let rec go : Nat → Nat → ZReg
    | 0, _ => row
    | n + 1, k =>
        let b := (v >>> UInt64.ofNat (8 * k)) &&& 0xFF
        go n (k + 1) |>.setLane 8 (col + k) b
  go e 0

/-- Access one element of a ZA slice. The physical ZA row layout follows
    Arm ZAhslice: horizontal slice s of tile t is row t + s * (esize/8). -/
def SmeState.getSliceElem (sme : SmeState) (vertical : Bool) (bits vl : Nat)
    (tile slice lane : Nat) : UInt64 :=
  let e := bits / 8
  let lanes := vl / bits
  if lanes == 0 then 0
  else
    let sl := slice % lanes
    let row :=
      if vertical then tile + (lane % lanes) * e else tile + sl * e
    let col := if vertical then sl * e else lane * e
    smeRowGetElem (smeGetRow sme row) e col

def SmeState.setSliceElem (sme : SmeState) (vertical : Bool) (bits vl : Nat)
    (tile slice lane : Nat) (v : UInt64) : SmeState :=
  let e := bits / 8
  let lanes := vl / bits
  if lanes == 0 then sme
  else
    let sl := slice % lanes
    let row :=
      if vertical then tile + (lane % lanes) * e else tile + sl * e
    let col := if vertical then sl * e else lane * e
    let z := smeRowSetElem (smeGetRow sme row) v e col
    smeSetRow sme row z

def SmeState.getElem (sme : SmeState) (vertical : Bool) (bits vl : Nat)
    (tile wvVal imm lane : Nat) : UInt64 :=
  let lanes := vl / bits
  if lanes == 0 then 0
  else
    let idx := (wvVal + imm) % lanes
    sme.getSliceElem vertical bits vl tile idx lane

def SmeState.setElem (sme : SmeState) (vertical : Bool) (bits vl : Nat)
    (tile wvVal imm lane : Nat) (v : UInt64) : SmeState :=
  let lanes := vl / bits
  if lanes == 0 then sme
  else
    let idx := (wvVal + imm) % lanes
    sme.setSliceElem vertical bits vl tile idx lane v

/-- Write one complete ZA slice from a scalable vector. -/
def smeMovaMultiWriteSlice (vertical : Bool) (bits vl : Nat)
    (tile slice : Nat) (z : ZReg) (sme : SmeState) : SmeState :=
  let lanes := vl / bits
  let rec go : Nat → Nat → SmeState → SmeState
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let v := z.getLane bits i
        go fuel (i + 1) (acc.setSliceElem vertical bits vl tile slice i v)
  go lanes 0 sme

/-- Read one complete ZA slice into a scalable vector. -/
def smeMovaMultiReadSlice (vertical : Bool) (bits vl : Nat)
    (tile slice : Nat) (sme : SmeState) : ZReg :=
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let v := sme.getSliceElem vertical bits vl tile slice i
        go fuel (i + 1) (acc.setLane bits i v)
  go lanes 0 ZReg.zero

/-- SME2 multi-vector MOVA vector-to-tile: move 2 or 4 Z registers into
    consecutive ZA slices, rounding the slice index down to a group boundary. -/
def smeMovaMultiWrite (vertical : Bool) (bits vl nreg tile wvVal offset zBase : Nat)
    (sve : SveState) (sme : SmeState) : SmeState :=
  let slices := vl / bits
  if slices == 0 || nreg == 0 then sme
  else if nreg == 4 && bits == 64 && vl < 256 then sme
  else
    let base := ((wvVal - (wvVal % nreg)) + offset) % slices
    let rec go : Nat → SmeState → SmeState
      | 0, acc => acc
      | r + 1, acc =>
          let slice := (base + r) % slices
          let z := sve.getZ (x (zBase + r))
          go r (smeMovaMultiWriteSlice vertical bits vl tile slice z acc)
    go nreg sme

/-- SME2 multi-vector MOVA tile-to-vector: move 2 or 4 consecutive ZA slices
    into a Z register group. -/
def smeMovaMultiRead (vertical : Bool) (bits vl nreg tile wvVal offset zBase : Nat)
    (sve : SveState) (sme : SmeState) : SveState :=
  let slices := vl / bits
  if slices == 0 || nreg == 0 then sve
  else if nreg == 4 && bits == 64 && vl < 256 then sve
  else
    let base := ((wvVal - (wvVal % nreg)) + offset) % slices
    let rec go : Nat → SveState → SveState
      | 0, acc => acc
      | r + 1, acc =>
          let slice := (base + r) % slices
          let z := smeMovaMultiReadSlice vertical bits vl tile slice sme
          go r (acc.setZ (x (zBase + r)) z)
    go nreg sve

/-- Copy the low VL bits of a Z register into a row-sized ZReg (zero-extended). -/
def smeRowSliceVL (z : ZReg) (vl : Nat) : ZReg :=
  let bytes := vl / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | n + 1, i, acc => go n (i + 1) (acc.setLane 8 i (z.getLane 8 i))
  go bytes 0 ZReg.zero

/-- SME2 MOVA array form: move nreg consecutive Z registers into ZA single-vector
    groups spaced by vstride, selected by (Wv + offset) mod vstride. -/
def smeArrayMovaWrite (vl nreg wvVal offset zBase : Nat)
    (sve : SveState) (sme : SmeState) : SmeState :=
  let vectors := vl / 8
  if nreg == 0 || vectors == 0 then sme
  else
    let vstride := vectors / nreg
    if vstride == 0 then sme
    else
      let vec0 := (wvVal + offset) % vstride
      let rec go : Nat → Nat → Nat → SmeState → SmeState
        | 0, _, _, acc => acc
        | fuel + 1, r, vec, acc =>
            let z := sve.getZ (x (zBase + r))
            let row := smeRowSliceVL z vl
            go fuel (r + 1) ((vec + vstride) % vectors)
              (smeSetRow acc (vec % vectors) row)
      go nreg 0 vec0 sme

/-- SME2 MOVA array form: move ZA single-vector groups into nreg consecutive Z
    registers spaced by vstride. -/
def smeArrayMovaRead (vl nreg wvVal offset zBase : Nat)
    (sve : SveState) (sme : SmeState) : SveState :=
  let vectors := vl / 8
  if nreg == 0 || vectors == 0 then sve
  else
    let vstride := vectors / nreg
    if vstride == 0 then sve
    else
      let vec0 := (wvVal + offset) % vstride
      let rec go : Nat → Nat → Nat → SveState → SveState
        | 0, _, _, acc => acc
        | fuel + 1, r, vec, acc =>
            let row := smeGetRow sme (vec % vectors)
            let z := smeRowSliceVL row vl
            go fuel (r + 1) ((vec + vstride) % vectors)
              (acc.setZ (x (zBase + r)) z)
      go nreg 0 vec0 sve

/-- SME2/SME2.1 MOVAZ array form: move nreg ZA single-vector groups into nreg
    consecutive Z registers spaced by vstride, then zero each source ZA row. -/
def smeArrayMovaz (vl nreg wvVal offset zBase : Nat)
    (sve : SveState) (sme : SmeState) : SveState × SmeState :=
  let vectors := vl / 8
  if nreg == 0 || vectors == 0 then (sve, sme)
  else
    let vstride := vectors / nreg
    if vstride == 0 then (sve, sme)
    else
      let vec0 := (wvVal + offset) % vstride
      let rec go : Nat → Nat → Nat → SveState → SmeState → SveState × SmeState
        | 0, _, _, sacc, macc => (sacc, macc)
        | fuel + 1, r, vec, sacc, macc =>
            let row := smeGetRow macc (vec % vectors)
            let z := smeRowSliceVL row vl
            let sacc' := sacc.setZ (x (zBase + r)) z
            let macc' := smeSetRow macc (vec % vectors) ZReg.zero
            go fuel (r + 1) ((vec + vstride) % vectors) sacc' macc'
      go nreg 0 vec0 sve sme

/-- Address base for SME2 strided multi-vector LD1/ST1: immediate offsets are
    signed imm4 values scaled by nreg * VL bytes; scalar-register offsets are
    unsigned X[m] multiplied by the element byte size. -/
def smeStridedBaseAddr (s : State) (rn : Reg) (off : SmeStrideOffset)
    (bits nreg vl : Nat) : UInt64 :=
  let base := s.getReg rn true
  match off with
  | .imm imm4 =>
      let delta := sextBits imm4 4 * Int.ofNat (nreg * (vl / 8))
      base + UInt64.ofInt delta
  | .reg rm =>
      base + s.getReg rm * UInt64.ofNat (bits / 8)

/-- Load one vector of an SME2 strided multi-vector load. Elements selected by
    the CounterToPredicate expansion of PNg are read and zero-extended into
    their lanes; inactive elements are zero and do not touch memory. -/
def smeStridedLoadReg (mem : Memory) (baseAddr : UInt64) (raw : UInt64)
    (bits vl r : Nat) : ZReg :=
  let eb := bits / 8
  let lanes := vl / bits
  let start := baseAddr + UInt64.ofNat (r * lanes * eb)
  let rec go : Nat → Nat → UInt64 → ZReg → ZReg
    | 0, _, _, acc => acc
    | fuel + 1, e, cur, acc =>
        let v :=
          if counterToPredicateActive raw vl bits (r * lanes + e) then
            readLeAux mem cur eb 0 &&& laneMaskN bits
          else 0
        go fuel (e + 1) (cur + UInt64.ofNat eb) (acc.setLane bits e v)
  go lanes 0 start ZReg.zero

def smeStridedLoadState (mem : Memory) (baseAddr : UInt64) (raw : UInt64)
    (bits nreg vl rt : Nat) (sve : SveState) : SveState :=
  let tstride := if nreg == 2 then 8 else 4
  let rec go : Nat → Nat → SveState → SveState
    | 0, _, acc => acc
    | fuel + 1, r, acc =>
        let z := smeStridedLoadReg mem baseAddr raw bits vl r
        go fuel (r + 1) (acc.setZ (x (rt + r * tstride)) z)
  go nreg 0 sve

/-- Store one vector of an SME2 strided multi-vector store, writing only
    active predicate elements and incrementing the contiguous address on every
    element position. -/
def smeStridedStoreReg (z : ZReg) (mem : Memory) (baseAddr : UInt64)
    (raw : UInt64) (bits vl r : Nat) : Memory :=
  let eb := bits / 8
  let lanes := vl / bits
  let start := baseAddr + UInt64.ofNat (r * lanes * eb)
  let rec go : Nat → Nat → UInt64 → Memory → Memory
    | 0, _, _, acc => acc
    | fuel + 1, e, cur, acc =>
        if counterToPredicateActive raw vl bits (r * lanes + e) then
          let v := z.getLane bits e
          go fuel (e + 1) (cur + UInt64.ofNat eb) (writeLeAux acc cur v eb 0)
        else go fuel (e + 1) (cur + UInt64.ofNat eb) acc
  go lanes 0 start mem

def smeStridedStoreState (sve : SveState) (mem : Memory) (baseAddr : UInt64)
    (raw : UInt64) (bits nreg vl rt : Nat) : Memory :=
  let tstride := if nreg == 2 then 8 else 4
  let rec go : Nat → Nat → Memory → Memory
    | 0, _, acc => acc
    | fuel + 1, r, acc =>
        let z := sve.getZ (x (rt + r * tstride))
        go fuel (r + 1) (smeStridedStoreReg z acc baseAddr raw bits vl r)
  go nreg 0 mem

/-- Rounded variable right shift / left shift lane used by SME2 multi-vector
    SRSHL/URSHL, matching ShiftSat clamping to (esize+1) and rounded right shifts. -/
def smeMultiVecRshlLane (unsigned : Bool) (bits : Nat)
    (a b : UInt64) : UInt64 :=
  let mask := laneMaskN bits
  let av := a &&& mask
  let s := laneSignedN b bits
  if s >= 0 then
    let k := s.toNat
    if k >= bits then 0 else (av <<< UInt64.ofNat k) &&& mask
  else
    let k := (-s).toNat
    if unsigned then
      if k > bits then 0
      else
        let half : Nat := (1 : Nat) <<< (k - 1)
        let q := (av.toNat + half) / ((1 : Nat) <<< k)
        UInt64.ofNat q &&& mask
    else
      if k >= bits then 0
      else
        let half : Nat := (1 : Nat) <<< (k - 1)
        let q := floorDivIntNat
          (laneSignedN av bits + (half : Int)) ((1 : Nat) <<< k)
        signedLaneToBits q bits &&& mask

/-- BFloat16 binary operation via FP32 intermediates and BF16 rounding. -/
def bf16OpLane (op : VecFpBinKind) (a b : UInt64) : UInt64 :=
  let fa := bf16ToFloat32Bits (a &&& 0xFFFF).toUInt32
  let fb := bf16ToFloat32Bits (b &&& 0xFFFF).toUInt32
  let r32 := (vecFpBinLane .s4 op fa.toUInt64 fb.toUInt64).toUInt32
  (f32ToBf16Bits r32).toUInt64 &&& 0xFFFF

/-- FEAT_LSFE atomic floating-point operation lane semantics (default-NaN,
    FPCR-independent): FP16/FP32/FP64 add/min/max or BF16 add/min/max. -/
def fpAtomicOpLane (op : FpAtomicOp) (bits : Nat) (x y : UInt64) : UInt64 :=
  let mask := laneMaskN bits
  let r : UInt64 :=
    match op with
    | .fadd =>
        vecFpBinLane (sveVecSizeOfBits bits) .fadd (x &&& mask) (y &&& mask)
    | .fmax =>
        vecFpBinLane (sveVecSizeOfBits bits) .fmax (x &&& mask) (y &&& mask)
    | .fmin =>
        vecFpBinLane (sveVecSizeOfBits bits) .fmin (x &&& mask) (y &&& mask)
    | .fmaxnm =>
        vecFpBinLane (sveVecSizeOfBits bits) .fmaxnm (x &&& mask) (y &&& mask)
    | .fminnm =>
        vecFpBinLane (sveVecSizeOfBits bits) .fminnm (x &&& mask) (y &&& mask)
    | .bfadd => bf16OpLane .fadd x y
    | .bfmax => bf16OpLane .fmax x y
    | .bfmin => bf16OpLane .fmin x y
    | .bfmaxnm => bf16OpLane .fmaxnm x y
    | .bfminnm => bf16OpLane .fminnm x y
  r &&& mask

def sveBfArithLane (kind : SveBfArithKind) (a b : UInt64) : UInt64 :=
  match kind with
  | .add => bf16OpLane .fadd a b
  | .sub => bf16OpLane .fsub a b
  | .mul => bf16OpLane .fmul a b
  | .max => bf16OpLane .fmax a b
  | .maxnm => bf16OpLane .fmaxnm a b
  | .min => bf16OpLane .fmin a b
  | .minnm => bf16OpLane .fminnm a b

def sveBfUnpredZ (kind : SveBfArithKind) (vl : Nat)
    (zd zn zm : ZReg) : ZReg :=
  let lanes := vl / 16
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
        let r := sveBfArithLane kind (zn.getLane 16 e &&& 0xFFFF)
          (zm.getLane 16 e &&& 0xFFFF)
        go fuel (e + 1) (acc.setLane 16 e r)
  go lanes 0 ZReg.zero

def sveBfPredZ (kind : SveBfArithKind) (vl : Nat) (pred : PReg)
    (zdn zm : ZReg) : ZReg :=
  let lanes := vl / 16
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
        let a := zdn.getLane 16 e &&& 0xFFFF
        let r :=
          if svePredLane pred 2 e then
            sveBfArithLane kind a (zm.getLane 16 e &&& 0xFFFF)
          else a
        go fuel (e + 1) (acc.setLane 16 e r)
  go lanes 0 ZReg.zero

def sveBfFmaZ (isSub : Bool) (vl : Nat) (pred : PReg)
    (zda zn zm : ZReg) : ZReg :=
  let lanes := vl / 16
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
        let old := zda.getLane 16 e &&& 0xFFFF
        let r :=
          if svePredLane pred 2 e then
            let a := zn.getLane 16 e &&& 0xFFFF
            let an := if isSub then a ^^^ 0x8000 else a
            bfFmaBits old an (zm.getLane 16 e &&& 0xFFFF) &&& 0xFFFF
          else old
        go fuel (e + 1) (acc.setLane 16 e r)
  go lanes 0 ZReg.zero

def sveBfFmaIdxZ (isSub : Bool) (index vl : Nat)
    (zda zn zm : ZReg) : ZReg :=
  let lanes := vl / 16
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
        let segBase := e - (e % 8)
        let s := segBase + index
        let old := zda.getLane 16 e &&& 0xFFFF
        let a := zn.getLane 16 e &&& 0xFFFF
        let an := if isSub then a ^^^ 0x8000 else a
        let r := bfFmaBits old an (zm.getLane 16 s &&& 0xFFFF) &&& 0xFFFF
        go fuel (e + 1) (acc.setLane 16 e r)
  go lanes 0 ZReg.zero

/-- Element semantics of SME2 multi-vector integer arithmetic instructions. -/
def smeMultiVecLane (op : SmeMultiVecOp) (bits : Nat)
    (a b : UInt64) : UInt64 :=
  let mask := laneMaskN bits
  let av := a &&& mask
  let bv := b &&& mask
  match op with
  | .add => (av + bv) &&& mask
  | .smax =>
      if laneSignedN av bits >= laneSignedN bv bits then av else bv
  | .smin =>
      if laneSignedN av bits <= laneSignedN bv bits then av else bv
  | .umax => if av >= bv then av else bv
  | .umin => if av <= bv then av else bv
  | .sqdmulh =>
      sveClampSigned (sveSqdmRaw false bits av bv) bits &&& mask
  | .srshl => smeMultiVecRshlLane false bits av bv
  | .urshl => smeMultiVecRshlLane true bits av bv
  | .famax =>
      let signMask : UInt64 := (1 : UInt64) <<< UInt64.ofNat (bits - 1)
      let ax := av &&& ~~~signMask
      let ay := bv &&& ~~~signMask
      let px := unpackFmaPart bits av
      let py := unpackFmaPart bits bv
      if px.cls == 3 || py.cls == 3 then fpFmaQnanBits bits &&& mask
      else (if ax > ay then ax else ay) &&& mask
  | .famin =>
      let signMask : UInt64 := (1 : UInt64) <<< UInt64.ofNat (bits - 1)
      let ax := av &&& ~~~signMask
      let ay := bv &&& ~~~signMask
      let px := unpackFmaPart bits av
      let py := unpackFmaPart bits bv
      if px.cls == 3 || py.cls == 3 then fpFmaQnanBits bits &&& mask
      else (if ax < ay then ax else ay) &&& mask
  | .fmax => (vecFpBinLane (sveVecSizeOfBits bits) .fmax av bv) &&& mask
  | .fmin => (vecFpBinLane (sveVecSizeOfBits bits) .fmin av bv) &&& mask
  | .fmaxnm => (vecFpBinLane (sveVecSizeOfBits bits) .fmaxnm av bv) &&& mask
  | .fminnm => (vecFpBinLane (sveVecSizeOfBits bits) .fminnm av bv) &&& mask
  | .fscale => fscaleLane bits av bv &&& mask
  | .bfmax => bf16OpLane .fmax av bv &&& mask
  | .bfmin => bf16OpLane .fmin av bv &&& mask
  | .bfmaxnm => bf16OpLane .fmaxnm av bv &&& mask
  | .bfminnm => bf16OpLane .fminnm av bv &&& mask
  | .bfscale => bfscaleLane av bv &&& mask

/-- SME2 multi-vector clamp element semantics. The destination lane is the
    third operand: min(max(Zn, Zd), Zm) with FP no-NaN, signed/unsigned
    integer, or BFloat16 rules. -/
def smeClampLane (kind : SmeClampKind) (bits : Nat)
    (a b d : UInt64) : UInt64 :=
  let mask := laneMaskN bits
  let av := a &&& mask
  let bv := b &&& mask
  let dv := d &&& mask
  match kind with
  | .fclamp =>
      let size := sveVecSizeOfBits bits
      let hi := vecFpBinLane size .fmaxnm av dv
      (vecFpBinLane size .fminnm hi bv) &&& mask
  | .bfclamp =>
      let hi := bf16OpLane .fmaxnm av dv
      bf16OpLane .fminnm hi bv &&& mask
  | .sclamp =>
      let e1 := laneSignedN av bits
      let e2 := laneSignedN bv bits
      let e3 := laneSignedN dv bits
      signedLaneToBits (min (max e1 e3) e2) bits &&& mask
  | .uclamp =>
      let e1 := av.toNat
      let e2 := bv.toNat
      let e3 := dv.toNat
      UInt64.ofNat (min (max e1 e3) e2) &&& mask

def smeClampLaneZ (kind : SmeClampKind) (bits vl : Nat)
    (zn zm zd : ZReg) : ZReg :=
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let v := smeClampLane kind bits
          (zn.getLane bits i) (zm.getLane bits i) (zd.getLane bits i)
        go fuel (i + 1) (acc.setLane bits i v)
  go lanes 0 ZReg.zero

/-- Execute an SME2 multi-vector clamp over a 2/4-register destination group
    initialized from the old destination values, with single Zn and Zm. -/
def sveFamaxMinZ (isMax : Bool) (bits vl : Nat) (pred : PReg)
    (zdn zm : ZReg) : ZReg :=
  let lanes := vl / bits
  let eb := bits / 8
  let kind : SmeMultiVecOp := if isMax then .famax else .famin
  let rec go (i fuel : Nat) (acc : ZReg) : ZReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let v :=
          if svePredLane pred eb i then
            smeMultiVecLane kind bits (zdn.getLane bits i) (zm.getLane bits i)
          else zdn.getLane bits i
        go (i + 1) f (acc.setLane bits i v)
  go 0 lanes ZReg.zero


def smeClampState (kind : SmeClampKind) (bits nreg vl zd zn zm : Nat)
    (sve : SveState) : SveState :=
  let rec go : Nat → Nat → SveState → SveState
    | 0, _, acc => acc
    | fuel + 1, r, acc =>
        let op1 := sve.getZ (x zn)
        let op2 := sve.getZ (x zm)
        let op3 := sve.getZ (x (zd + r))
        let z := smeClampLaneZ kind bits vl op1 op2 op3
        go fuel (r + 1) (acc.setZ (x (zd + r)) z)
  go nreg 0 sve

/-- SME2 multi-vector 32-bit S element conversion/rounding semantics. -/
def smeCvtLane (kind : SmeCvtKind) (x : UInt64) : UInt64 :=
  let r : UInt64 :=
    match kind with
    | .fcvtzs => vecFpCvtLane .s4 .fcvtzs x
    | .fcvtzu => vecFpCvtLane .s4 .fcvtzu x
    | .scvtf => vecFpCvtLane .s4 .scvtf x
    | .ucvtf => vecFpCvtLane .s4 .ucvtf x
    | .frinta => vecFpRintLane .s4 .a x
    | .frintm => vecFpRintLane .s4 .m x
    | .frintn => vecFpRintLane .s4 .n x
    | .frintp => vecFpRintLane .s4 .p x
  r &&& 0xFFFFFFFF

def smeCvtZ (kind : SmeCvtKind) (vl : Nat) (zn : ZReg) : ZReg :=
  let lanes := vl / 32
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        go fuel (i + 1) (acc.setLane 32 i (smeCvtLane kind (zn.getLane 32 i)))
  go lanes 0 ZReg.zero

def smeCvtState (kind : SmeCvtKind) (nreg vl zd zn : Nat)
    (sve : SveState) : SveState :=
  let rec go : Nat → Nat → SveState → SveState
    | 0, _, acc => acc
    | fuel + 1, r, acc =>
        let z := smeCvtZ kind vl (sve.getZ (x (zn + r)))
        go fuel (r + 1) (acc.setZ (x (zd + r)) z)
  go nreg 0 sve

/-- Extend the low or high half of a source vector's elements into dest-size
    lanes for SME2 multi-vector SUNPK/UUNPK. -/
def smeUnpkHalfZ (unsigned : Bool) (bits vl : Nat)
    (z : ZReg) (high : Bool) : ZReg :=
  let hbits := bits / 2
  let lanes := vl / bits
  let mask := laneMaskN bits
  let base := if high then lanes else 0
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let raw := z.getLane hbits (base + i)
        let v := if unsigned then raw &&& laneMaskN hbits
          else signExtendN raw hbits
        go fuel (i + 1) (acc.setLane bits i (v &&& mask))
  go lanes 0 ZReg.zero

def smeUnpkState (unsigned : Bool) (bits nreg vl zd zn : Nat)
    (sve : SveState) : SveState :=
  let sreg := nreg / 2
  let rec go : Nat → Nat → SveState → SveState
    | 0, _, acc => acc
    | fuel + 1, r, acc =>
        let src := sve.getZ (x (zn + r))
        let lo := smeUnpkHalfZ unsigned bits vl src false
        let hi := smeUnpkHalfZ unsigned bits vl src true
        let acc1 := acc.setZ (x (zd + 2 * r)) lo
        let acc2 := acc1.setZ (x (zd + 2 * r + 1)) hi
        go fuel (r + 1) acc2
  go sreg 0 sve

/-- Copy one element between Z registers, supporting SME2 128-bit elements
    as pairs of 64-bit words as well as 8/16/32/64-bit lanes. -/
def smeCopyElem (dst src : ZReg) (bits dstIdx srcIdx : Nat) : ZReg :=
  if bits == 128 then
    let lo := src.getWord (2 * srcIdx)
    let hi := src.getWord (2 * srcIdx + 1)
    (dst.setWord (2 * dstIdx) lo).setWord (2 * dstIdx + 1) hi
  else
    dst.setLane bits dstIdx (src.getLane bits srcIdx)

def smeZip2Vec (bits vl : Nat) (z0 z1 : ZReg) (r : Nat) : ZReg :=
  let pairs := (vl / bits) / 2
  let base := r * pairs
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, p, acc =>
        let acc1 := smeCopyElem acc z0 bits (2 * p) (base + p)
        let acc2 := smeCopyElem acc1 z1 bits (2 * p + 1) (base + p)
        go fuel (p + 1) acc2
  go pairs 0 ZReg.zero

def smeUzp2Vec (bits vl : Nat) (z0 z1 : ZReg) (which : Nat) : ZReg :=
  let lanes := vl / bits
  let pairs := lanes / 2
  if pairs == 0 then ZReg.zero
  else
    let rec go : Nat → Nat → ZReg → ZReg
      | 0, _, acc => acc
      | fuel + 1, i, acc =>
          let r := i / pairs
          let p := i % pairs
          let src := if r == 0 then z0 else z1
          go fuel (i + 1) (smeCopyElem acc src bits i (2 * p + which))
    go lanes 0 ZReg.zero

def smeZip4Vec (bits vl : Nat) (s0 s1 s2 s3 : ZReg) (r : Nat) : ZReg :=
  let quads := (vl / bits) / 4
  let base := r * quads
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, q, acc =>
        let acc1 := smeCopyElem acc s0 bits (4 * q) (base + q)
        let acc2 := smeCopyElem acc1 s1 bits (4 * q + 1) (base + q)
        let acc3 := smeCopyElem acc2 s2 bits (4 * q + 2) (base + q)
        let acc4 := smeCopyElem acc3 s3 bits (4 * q + 3) (base + q)
        go fuel (q + 1) acc4
  go quads 0 ZReg.zero

def smeUzp4Vec (bits vl : Nat) (s0 s1 s2 s3 : ZReg) (which : Nat) : ZReg :=
  let lanes := vl / bits
  let quads := lanes / 4
  if quads == 0 then ZReg.zero
  else
    let sAt : Nat → ZReg := fun r =>
      if r == 0 then s0 else if r == 1 then s1
      else if r == 2 then s2 else s3
    let rec go : Nat → Nat → ZReg → ZReg
      | 0, _, acc => acc
      | fuel + 1, i, acc =>
          let r := i / quads
          let q := i % quads
          go fuel (i + 1) (smeCopyElem acc (sAt r) bits i (4 * q + which))
    go lanes 0 ZReg.zero

def smeZipUzpState (kind : SmeZipUzpKind) (bits nreg vl zd zn zm : Nat)
    (sve : SveState) : SveState :=
  if nreg == 2 then
    let z0 := sve.getZ (x zn)
    let z1 := sve.getZ (x zm)
    match kind with
    | .zip =>
        let r0 := smeZip2Vec bits vl z0 z1 0
        let r1 := smeZip2Vec bits vl z0 z1 1
        (sve.setZ (x zd) r0).setZ (x (zd + 1)) r1
    | .uzp =>
        let r0 := smeUzp2Vec bits vl z0 z1 0
        let r1 := smeUzp2Vec bits vl z0 z1 1
        (sve.setZ (x zd) r0).setZ (x (zd + 1)) r1
  else
    let s0 := sve.getZ (x zn)
    let s1 := sve.getZ (x (zn + 1))
    let s2 := sve.getZ (x (zn + 2))
    let s3 := sve.getZ (x (zn + 3))
    match kind with
    | .zip =>
        let r0 := smeZip4Vec bits vl s0 s1 s2 s3 0
        let r1 := smeZip4Vec bits vl s0 s1 s2 s3 1
        let r2 := smeZip4Vec bits vl s0 s1 s2 s3 2
        let r3 := smeZip4Vec bits vl s0 s1 s2 s3 3
        let a0 := sve.setZ (x zd) r0
        let a1 := a0.setZ (x (zd + 1)) r1
        let a2 := a1.setZ (x (zd + 2)) r2
        a2.setZ (x (zd + 3)) r3
    | .uzp =>
        let r0 := smeUzp4Vec bits vl s0 s1 s2 s3 0
        let r1 := smeUzp4Vec bits vl s0 s1 s2 s3 1
        let r2 := smeUzp4Vec bits vl s0 s1 s2 s3 2
        let r3 := smeUzp4Vec bits vl s0 s1 s2 s3 3
        let a0 := sve.setZ (x zd) r0
        let a1 := a0.setZ (x (zd + 1)) r1
        let a2 := a1.setZ (x (zd + 2)) r2
        a2.setZ (x (zd + 3)) r3

/-- Elementwise 32/64-bit integer ADD/SUB of two Z vectors for ZA updates. -/
def smeZaArithVec (isSub : Bool) (bits vl : Nat)
    (a b : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let x := a.getLane bits i
        let y := b.getLane bits i
        let r := (if isSub then x - y else x + y) &&& mask
        go fuel (i + 1) (acc.setLane bits i r)
  go lanes 0 ZReg.zero

/-- Execute SME2 multi-vector ZA single-vector ADD/SUB. The selected ZA
    rows start at (Wv + offset) mod (VL/8/nreg) and advance by that stride. -/
def smeZaArithState (isSub : Bool) (form : SmeZaArithForm)
    (bits nreg vl wvVal offset zn zm : Nat)
    (sve : SveState) (sme : SmeState) : SmeState :=
  let vectors := vl / 8
  let vstride := vectors / nreg
  if vstride == 0 then sme
  else
    let vec0 := (wvVal + offset) % vstride
    let rec go : Nat → Nat → SmeState → SmeState
      | 0, _, acc => acc
      | fuel + 1, r, acc =>
          let row := vec0 + r * vstride
          let (a, b) : ZReg × ZReg :=
            match form with
            | .zzv =>
                (sve.getZ (x ((zn + r) % 32)), sve.getZ (x zm))
            | .zzw =>
                (sve.getZ (x (zn + r)), sve.getZ (x (zm + r)))
            | .zw =>
                (smeGetRow sme row, sve.getZ (x (zm + r)))
          let res := smeZaArithVec isSub bits vl a b
          go fuel (r + 1) (smeSetRow acc row res)
    go nreg 0 sme

/-- Integer 4-way dot-product accumulation into ZA lanes for SDOT/UDOT. -/
def smeZaDotIntVec (signedA signedB : Bool) (bits vl : Nat)
    (a b old : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let subBits := bits / 4
  let subMask := laneMaskN subBits
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
        let oldBits := old.getLane bits e &&& mask
        let rec sum4 : Nat → Nat → Int → Int
          | 0, _, s => s
          | fuel + 1, i, s =>
              let pa := a.getLane subBits (4 * e + i) &&& subMask
              let pb := b.getLane subBits (4 * e + i) &&& subMask
              let va : Int :=
                if signedA then laneSignedN pa subBits else (pa.toNat : Int)
              let vb : Int :=
                if signedB then laneSignedN pb subBits else (pb.toNat : Int)
              sum4 fuel (i + 1) (s + va * vb)
        let total := sum4 4 0 (oldBits.toNat : Int)
        let res := signedLaneToBits total bits &&& mask
        go fuel (e + 1) (acc.setLane bits e res)
  go lanes 0 ZReg.zero

/-- BFloat16 pairwise dot-product accumulation into 32-bit ZA lanes. -/
def smeZaBfDotVec (vl : Nat) (a b old : ZReg) : ZReg :=
  let lanes := vl / 32
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
        let s := old.getLane 32 e &&& 0xFFFFFFFF
        let a0 := a.getLane 16 (2 * e) &&& 0xFFFF
        let a1 := a.getLane 16 (2 * e + 1) &&& 0xFFFF
        let b0 := b.getLane 16 (2 * e) &&& 0xFFFF
        let b1 := b.getLane 16 (2 * e + 1) &&& 0xFFFF
        let r := bfDotAdd s a0 a1 b0 b1 &&& 0xFFFFFFFF
        go fuel (e + 1) (acc.setLane 32 e r)
  go lanes 0 ZReg.zero

/-- FPMulAddH_ZA: single-rounded FP32 addend + FP16 elem1 * elem2. -/
def fpMulAddHLane (addend a b : UInt64) : UInt64 :=
  let a32 := (fp16ToFloat32Bits (a &&& 0xFFFF).toUInt32).toUInt64
  let b32 := (fp16ToFloat32Bits (b &&& 0xFFFF).toUInt32).toUInt64
  fmaBits 32 addend a32 b32 &&& 0xFFFFFFFF

/-- Execute SME2 ZA single-vector FP16 2-way dot-product FDOT over selected
    ZA rows: pair-of-Half products are fused then added to the FP32 lane. -/
def smeZaFdotVec (vl : Nat) (a b old : ZReg) : ZReg :=
  let lanes := vl / 32
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
        let a0 := a.getLane 16 (2 * e) &&& 0xFFFF
        let a1 := a.getLane 16 (2 * e + 1) &&& 0xFFFF
        let b0 := b.getLane 16 (2 * e) &&& 0xFFFF
        let b1 := b.getLane 16 (2 * e + 1) &&& 0xFFFF
        let oldBits := old.getLane 32 e &&& 0xFFFFFFFF
        let prod := fpDotF16Lane a0 a1 b0 b1 &&& 0xFFFFFFFF
        let r := vecFpBinLane .s4 .fadd oldBits prod &&& 0xFFFFFFFF
        go fuel (e + 1) (acc.setLane 32 e r)
  go lanes 0 ZReg.zero

inductive Fp8Format where
  | e5m2 | e4m3 | unsupported
deriving DecidableEq, Repr, Inhabited

def fp8DecodeFormat (f : UInt64) : Fp8Format :=
  if (f &&& 7) == 0 then .e5m2
  else if (f &&& 7) == 1 then .e4m3
  else .unsupported

def fp8UnpackPart (fmt : Fp8Format) (byte : UInt64) : FmaParts :=
  let b := byte &&& 0xFF
  let sign := (b &&& 0x80) != 0
  match fmt with
  | .e4m3 =>
      let exp : Nat := ((b >>> 3) &&& 0xF).toNat
      let frac : Nat := (b &&& 0x7).toNat
      if exp == 0 && frac == 0 then
        { cls := 1, sign := sign, mant := 0, exp := 0 }
      else if exp == 0 then
        { cls := 0, sign := sign, mant := frac, exp := (-9 : Int) }
      else if exp == 15 && frac == 7 then
        { cls := 3, sign := sign, mant := 0, exp := 0 }
      else
        { cls := 0, sign := sign, mant := 8 + frac,
          exp := (exp : Int) - 10 }
  | .e5m2 =>
      let exp : Nat := ((b >>> 2) &&& 0x1F).toNat
      let frac : Nat := (b &&& 0x3).toNat
      if exp == 0 && frac == 0 then
        { cls := 1, sign := sign, mant := 0, exp := 0 }
      else if exp == 0 then
        { cls := 0, sign := sign, mant := frac, exp := (-16 : Int) }
      else if exp == 31 then
        if frac == 0 then
          { cls := 2, sign := sign, mant := 0, exp := 0 }
        else
          { cls := 3, sign := sign, mant := 0, exp := 0 }
      else
        { cls := 0, sign := sign, mant := 4 + frac,
          exp := (exp : Int) - 17 }
  | .unsupported =>
      { cls := 3, sign := false, mant := 0, exp := 0 }

def fpFmaMaxFinite (bits : Nat) : UInt64 :=
  if bits == 16 then 0x7BFF
  else if bits == 32 then 0x7F7FFFFF
  else 0x7FEFFFFFFFFFFFFF

def roundFpDotMag (bits : Nat) (satoflo sign : Bool)
    (mag : Nat) (exp : Int) : UInt64 :=
  let signBit : UInt64 := (1 : UInt64) <<< UInt64.ofNat (bits - 1)
  let sbit := if sign then signBit else 0
  if mag == 0 then sbit
  else
    let ebits := fpFmaExpBits bits
    let fbits := fpFmaFracBits bits
    let bias := fpFmaBias bits
    let minExp : Int := (1 : Int) - (bias : Int)
    let maxExp : Int := (bias : Int)
    let k := Nat.log2 mag
    let eLead : Int := (k : Int) + exp
    let overVal : UInt64 :=
      sbit ||| (if satoflo then fpFmaMaxFinite bits else fpFmaInfBits bits)
    if eLead > maxExp then overVal
    else if eLead >= minExp then
      let q0 : Nat :=
        if k >= fbits then fmaRoundShift mag (k - fbits)
        else mag <<< (fbits - k)
      let lim := (1 : Nat) <<< (fbits + 1)
      let q1 : Nat := if q0 == lim then ((1 : Nat) <<< fbits) else q0
      let e1 : Int := if q0 == lim then eLead + 1 else eLead
      if e1 > maxExp then overVal
      else
        let expField : UInt64 := UInt64.ofNat ((e1 + (bias : Int)).toNat)
        let frac : UInt64 := UInt64.ofNat (q1 - ((1 : Nat) <<< fbits))
        sbit ||| (expField <<< UInt64.ofNat fbits) ||| frac
    else
      let shiftSub : Int := exp - minExp + (fbits : Int)
      let q : Nat :=
        if shiftSub >= 0 then mag <<< shiftSub.toNat
        else fmaRoundShift mag (-shiftSub).toNat
      if q >= ((1 : Nat) <<< fbits) then
        sbit ||| ((1 : UInt64) <<< UInt64.ofNat fbits)
      else sbit ||| UInt64.ofNat q

structure Fp8ProdInfo where
  signP : Bool
  infP : Bool
  zeroP : Bool
  nanP : Bool
  mulZeroInf : Bool
  finite : Option (Bool × Nat × Int)

def fp8ProdInfo (p1 p2 : FmaParts) (dscale : Int) : Fp8ProdInfo :=
  let inf1 := p1.cls == 2
  let zero1 := p1.cls == 1
  let inf2 := p2.cls == 2
  let zero2 := p2.cls == 1
  let signP := p1.sign != p2.sign
  { signP := signP
    infP := inf1 || inf2
    zeroP := zero1 || zero2
    nanP := p1.cls == 3 || p2.cls == 3
    mulZeroInf := (inf1 && zero2) || (zero1 && inf2)
    finite :=
      if p1.cls == 0 && p2.cls == 0 then
        some (signP, p1.mant * p2.mant, p1.exp + p2.exp - dscale)
      else none }

/-- FP8DotAddFP: E-way FP8 dot-product with FPMR format/scaling and
    single-rounded addition to an FP16/FP32 addend. -/
def fp8DotAddLane (M E : Nat) (addend op1 op2 fpmr : UInt64) : UInt64 :=
  let signBit : UInt64 := (1 : UInt64) <<< UInt64.ofNat (M - 1)
  let qnan := fpFmaQnanBits M
  let infBits := fpFmaInfBits M
  let c := unpackFmaPart M addend
  let fmt1 := fp8DecodeFormat (fpmr &&& 7)
  let fmt2 := fp8DecodeFormat ((fpmr >>> 3) &&& 7)
  let dscaleNum : UInt64 :=
    if M == 32 then (fpmr >>> 16) &&& 0x7F
    else (fpmr >>> 16) &&& 0xF
  let dscale : Int := (dscaleNum.toNat : Int)
  let satoflo := ((fpmr >>> 14) &&& 1) != 0
  let indices := List.range E
  let unpack1 (i : Nat) : FmaParts :=
    fp8UnpackPart fmt1 ((op1 >>> UInt64.ofNat (8 * i)) &&& 0xFF)
  let unpack2 (i : Nat) : FmaParts :=
    fp8UnpackPart fmt2 ((op2 >>> UInt64.ofNat (8 * i)) &&& 0xFF)
  let prods : List Fp8ProdInfo :=
    indices.map (fun i => fp8ProdInfo (unpack1 i) (unpack2 i) dscale)
  let anyNan := c.cls == 3 || prods.any (fun p => p.nanP)
  if anyNan then qnan
  else
    let infA := c.cls == 2
    let zeroA := c.cls == 1
    let anyPosInf := prods.any (fun p => p.infP && !p.signP)
    let anyNegInf := prods.any (fun p => p.infP && p.signP)
    let posInfR := (infA && !c.sign) || anyPosInf
    let negInfR := (infA && c.sign) || anyNegInf
    let zeroR := zeroA && prods.all (fun p => p.zeroP && (c.sign == p.signP))
    let invalidop :=
      prods.any (fun p => p.mulZeroInf) ||
      (infA && prods.any (fun p => p.infP && (c.sign != p.signP))) ||
      (anyPosInf && anyNegInf)
    if invalidop then qnan
    else if posInfR then infBits
    else if negInfR then signBit ||| infBits
    else if zeroR then (if c.sign then signBit else 0)
    else
      let addTerms : List (Bool × Nat × Int) :=
        if c.cls == 0 then [(c.sign, c.mant, c.exp)] else []
      let prodTerms : List (Bool × Nat × Int) :=
        prods.filterMap (fun p => p.finite)
      let terms := addTerms ++ prodTerms
      let eMin : Int :=
        match terms with
        | [] => 0
        | (_, _, e0) :: rest =>
            rest.foldl (fun em t =>
              match t with | (_, _, e) => min em e) e0
      let total : Int :=
        terms.foldl (fun acc t =>
          match t with
          | (neg, m, e) =>
              let v : Int := Int.ofNat (m <<< (e - eMin).toNat)
              if neg then acc - v else acc + v) 0
      if total == 0 then 0
      else
        let neg := total < 0
        let mag : Nat := if neg then (-total).toNat else total.toNat
        roundFpDotMag M satoflo neg mag eMin

/-- Read byte lane `i` (0..15) of a VReg. -/
def fp8VRegByte (v : VReg) (i : Nat) : UInt64 :=
  if i < 8 then (v.lo >>> UInt64.ofNat (8 * i)) &&& 0xFF
  else (v.hi >>> UInt64.ofNat (8 * (i - 8))) &&& 0xFF

/-- AdvSIMD FEAT_FP8FMA FMLALLBB/BT/TB/TT: select one byte of each 32-bit
    container of Vn (and either the same byte of Vm or the indexed byte of Vm)
    and perform FP8 multiply-add into the four FP32 destination lanes. -/
def vFp8FmlallResult (isElem : Bool) (sel index : Nat) (fpmr : UInt64)
    (vd vn vm : VReg) : VReg :=
  let lane (e : Nat) : UInt64 :=
    let k := 4 * e + sel
    let av := fp8VRegByte vn k
    let bv := if isElem then fp8VRegByte vm index else fp8VRegByte vm k
    let ov := vWord32 vd e
    fp8DotAddLane 32 1 ov av bv fpmr &&& 0xFFFFFFFF
  vFromWords32 (lane 0) (lane 1) (lane 2) (lane 3)

/-- AdvSIMD FEAT_FP8DOT2/FP8DOT4 FDOT: 2-way FP8 to FP16 and 4-way FP8 to
    FP32 vector and by-element forms. -/
def vFp8DotResult (is16 isElem q : Bool) (index : Nat) (fpmr : UInt64)
    (vd vn vm : VReg) : VReg :=
  let zda := vregToZreg vd
  let zn := vregToZreg vn
  let zm := vregToZreg vm
  let bits := if is16 then 16 else 32
  let lanes :=
    if is16 then (if q then 8 else 4) else (if q then 4 else 2)
  let mask := laneMaskN bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
        let oldBits := zda.getLane bits e &&& mask
        let op1 := zn.getLane bits e &&& mask
        let op2 :=
          if isElem then zm.getLane bits index &&& mask
          else zm.getLane bits e &&& mask
        let r := fp8DotAddLane bits (if is16 then 2 else 4)
          oldBits op1 op2 fpmr &&& mask
        go fuel (e + 1) (acc.setLane bits e r)
  let res := go lanes 0 ZReg.zero
  let out := zregToVreg res
  if q then out else { out with hi := 0 }

/-- SVE2 FP8-to-FP16 widening FMMLA: 64-bit segments, 2x2 matrix of four
    4-way FP8 dot products accumulating into FP16 lanes. -/
def sveFmmlaFp8F16Z (vl : Nat) (fpmr : UInt64)
    (zda zn zm : ZReg) : ZReg :=
  let segments := vl / 64
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, s, acc =>
        let op1 := zn.getWord s
        let op2 := zm.getWord s
        let addChunk := zda.getWord s
        let compute (i j : Nat) : UInt64 :=
          let elt1 := if i == 0 then op1 &&& 0xFFFFFFFF else op1 >>> 32
          let elt2 := if j == 0 then op2 &&& 0xFFFFFFFF else op2 >>> 32
          let add :=
            (addChunk >>> UInt64.ofNat (16 * (2 * i + j))) &&& 0xFFFF
          fp8DotAddLane 16 4 add elt1 elt2 fpmr &&& 0xFFFF
        let chunk :=
          (compute 0 0) ||| ((compute 0 1) <<< 16) |||
          ((compute 1 0) <<< 32) ||| ((compute 1 1) <<< 48)
        go fuel (s + 1) (acc.setWord s chunk)
  go segments 0 zda

/-- SVE2 FP8-to-FP32 widening FMMLA: 128-bit segments, 2x2 matrix of four
    8-way FP8 dot products accumulating into FP32 lanes. -/
def sveFmmlaFp8F32Z (vl : Nat) (fpmr : UInt64)
    (zda zn zm : ZReg) : ZReg :=
  let segments := vl / 128
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, s, acc =>
        let op10 := zn.getWord (2 * s)
        let op11 := zn.getWord (2 * s + 1)
        let op20 := zm.getWord (2 * s)
        let op21 := zm.getWord (2 * s + 1)
        let compute (i j : Nat) : UInt64 :=
          let elt1 := if i == 0 then op10 else op11
          let elt2 := if j == 0 then op20 else op21
          let lane := 4 * s + 2 * i + j
          let add := zda.getLane 32 lane &&& 0xFFFFFFFF
          fp8DotAddLane 32 8 add elt1 elt2 fpmr &&& 0xFFFFFFFF
        let acc := acc.setLane 32 (4 * s) (compute 0 0)
        let acc := acc.setLane 32 (4 * s + 1) (compute 0 1)
        let acc := acc.setLane 32 (4 * s + 2) (compute 1 0)
        let acc := acc.setLane 32 (4 * s + 3) (compute 1 1)
        go fuel (s + 1) acc
  go segments 0 zda

/-- SVE2 FDOT: FP16 2-way to FP32, FP8 2-way to FP16 and FP8 4-way to
    FP32, vector and indexed forms. -/
def sveFdotZ (kind : SveFdotKind) (indexed : Bool) (index vl : Nat)
    (fpmr : UInt64) (zda zn zm : ZReg) : ZReg :=
  match kind with
  | .f16 =>
      let lanes := vl / 32
      let rec goF16 : Nat → Nat → ZReg → ZReg
        | 0, _, acc => acc
        | fuel + 1, e, acc =>
            let a0 := zn.getLane 16 (2 * e) &&& 0xFFFF
            let a1 := zn.getLane 16 (2 * e + 1) &&& 0xFFFF
            let s :=
              if indexed then (e - (e % 4)) + index else e
            let b0 := zm.getLane 16 (2 * s) &&& 0xFFFF
            let b1 := zm.getLane 16 (2 * s + 1) &&& 0xFFFF
            let oldBits := zda.getLane 32 e &&& 0xFFFFFFFF
            let prod := fpDotF16Lane a0 a1 b0 b1 &&& 0xFFFFFFFF
            let r := vecFpBinLane .s4 .fadd oldBits prod &&& 0xFFFFFFFF
            goF16 fuel (e + 1) (acc.setLane 32 e r)
      goF16 lanes 0 ZReg.zero
  | .fp8ToFp16 =>
      let lanes := vl / 16
      let rec go8H : Nat → Nat → ZReg → ZReg
        | 0, _, acc => acc
        | fuel + 1, e, acc =>
            let s :=
              if indexed then (e - (e % 8)) + index else e
            let op1 := zn.getLane 16 e &&& 0xFFFF
            let op2 := zm.getLane 16 s &&& 0xFFFF
            let oldBits := zda.getLane 16 e &&& 0xFFFF
            let r := fp8DotAddLane 16 2 oldBits op1 op2 fpmr &&& 0xFFFF
            go8H fuel (e + 1) (acc.setLane 16 e r)
      go8H lanes 0 ZReg.zero
  | .fp8ToFp32 =>
      let lanes := vl / 32
      let rec go8S : Nat → Nat → ZReg → ZReg
        | 0, _, acc => acc
        | fuel + 1, e, acc =>
            let s :=
              if indexed then (e - (e % 4)) + index else e
            let op1 := zn.getLane 32 e &&& 0xFFFFFFFF
            let op2 := zm.getLane 32 s &&& 0xFFFFFFFF
            let oldBits := zda.getLane 32 e &&& 0xFFFFFFFF
            let r := fp8DotAddLane 32 4 oldBits op1 op2 fpmr &&& 0xFFFFFFFF
            go8S fuel (e + 1) (acc.setLane 32 e r)
      go8S lanes 0 ZReg.zero

/-- SVE2 indexed FP16/BF16 widening multiply-add/subtract FMLALB/FMLALT/
    FMLSLB/FMLSLT with per-128-bit-segment halfword selection from Zm. -/
def sveFpWideningFmaIdxZ (bf16 sub top : Bool) (index vl : Nat)
    (zda zn zm : ZReg) : ZReg :=
  let lanes := vl / 32
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
        let segBase := e - (e % 4)
        let s := 2 * segBase + index
        let idx := 2 * e + (if top then 1 else 0)
        let a16 := (zn.getLane 16 idx &&& 0xFFFF).toUInt32
        let b16 := (zm.getLane 16 s &&& 0xFFFF).toUInt32
        let faBits := if bf16 then bf16ToFloat32Bits a16
          else fp16ToFloat32Bits a16
        let fbBits := if bf16 then bf16ToFloat32Bits b16
          else fp16ToFloat32Bits b16
        let fdBits := zda.getLane 32 e &&& (0xFFFFFFFF : UInt64)
        let negA := faBits ^^^ (0x80000000 : UInt32)
        let r := vecFpFmaLane .s4 fdBits (if sub then negA else faBits).toUInt64
          fbBits.toUInt64
        go fuel (e + 1) (acc.setLane 32 e (r &&& 0xFFFFFFFF))
  go lanes 0 ZReg.zero

/-- SVE2 FP8FMA FMLALB/FMLALT vector and indexed forms: multiply one FP8
    byte per 16-bit container with one byte from Zm into FP16 lanes. -/
def sveFp8FmlalZ (top indexed : Bool) (index vl : Nat)
    (fpmr : UInt64) (zda zn zm : ZReg) : ZReg :=
  let lanes := vl / 16
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
        let k := 2 * e + (if top then 1 else 0)
        let av := zn.getLane 8 k &&& 0xFF
        let bv :=
          if indexed then
            let segBase := e - (e % 8)
            let s := 2 * segBase + index
            zm.getLane 8 s &&& 0xFF
          else zm.getLane 8 k &&& 0xFF
        let oldBits := zda.getLane 16 e &&& 0xFFFF
        let r := fp8DotAddLane 16 1 oldBits av bv fpmr &&& 0xFFFF
        go fuel (e + 1) (acc.setLane 16 e r)
  go lanes 0 ZReg.zero

def sveFp8FmlallZ (indexed : Bool) (sel index vl : Nat)
    (fpmr : UInt64) (zda zn zm : ZReg) : ZReg :=
  let lanes := vl / 32
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
        let k := 4 * e + sel
        let av := zn.getLane 8 k &&& 0xFF
        let bv :=
          if indexed then
            let segBase := e - (e % 4)
            let s := 4 * segBase + index
            zm.getLane 8 s &&& 0xFF
          else zm.getLane 8 k &&& 0xFF
        let ov := zda.getLane 32 e &&& 0xFFFFFFFF
        let r := fp8DotAddLane 32 1 ov av bv fpmr &&& 0xFFFFFFFF
        go fuel (e + 1) (acc.setLane 32 e r)
  go lanes 0 ZReg.zero

def fp8BitsOfFormat (fmt : Fp8Format) : Nat × Int :=
  match fmt with
  | .e4m3 => (3, -6)
  | _ => (2, -14)

def fp8SignByte (sign : Bool) : UInt64 :=
  if sign then 0x80 else 0

def fp8DefaultNaN (fmt : Fp8Format) : UInt64 :=
  match fmt with
  | .e4m3 => 0x7F
  | .e5m2 => 0x7E
  | .unsupported => 0xFF

def fp8InfinityBits (fmt : Fp8Format) (sign : Bool) : UInt64 :=
  fp8SignByte sign |||
    match fmt with
    | .e4m3 => 0x7F
    | .e5m2 => 0x7C
    | .unsupported => 0xFF

def fp8MaxNormalBits (fmt : Fp8Format) (sign : Bool) : UInt64 :=
  fp8SignByte sign |||
    match fmt with
    | .e4m3 => 0x7E
    | .e5m2 => 0x7B
    | .unsupported => 0xFF

/-- FP8Round: round an exact binary magnitude `mant * 2^exp` to an 8-bit
    floating-point format with round-to-nearest-even and OSC saturation. -/
def fp8RoundBits (fmt : Fp8Format) (sign : Bool) (mant : Nat) (exp : Int)
    (osc : Bool) : UInt64 :=
  let (F, minExp) : Nat × Int := fp8BitsOfFormat fmt
  let E : Nat := if fmt == .e4m3 then 4 else 5
  let k := Nat.log2 mant
  let exponent : Int := exp + (k : Int)
  let biasedRaw : Int := exponent - minExp + 1
  let biasedExp : Int := if biasedRaw < 0 then 0 else biasedRaw
  let roundShift (shift : Nat) : Nat :=
    if shift >= 64 then 0 else fmaRoundShift mant shift
  let q : Nat :=
    if biasedExp == 0 then
      let shift : Int := exp - minExp + (F : Int)
      if shift >= 0 then
        if shift.toNat > 64 then 0 else mant <<< shift.toNat
      else roundShift (-shift).toNat
    else
      let shift : Int := (F : Int) - (k : Int)
      if shift >= 0 then
        if shift.toNat > 64 then 0 else mant <<< shift.toNat
      else roundShift (-shift).toNat
  let (biasedExp1, q1) : Int × Nat :=
    if biasedExp == 0 then
      if q == ((1 : Nat) <<< F) then (1, q) else (biasedExp, q)
    else if q >= ((1 : Nat) <<< (F + 1)) then
      (biasedExp + 1, (1 : Nat) <<< F)
    else (biasedExp, q)
  let overflow : Bool :=
    if fmt == .e4m3 then
      biasedExp1 >= 16 || (biasedExp1 == 15 && q1 == 15)
    else biasedExp1 >= 31
  if overflow then
    if osc then fp8MaxNormalBits fmt sign else fp8InfinityBits fmt sign
  else
    let fracMask : Nat := ((1 : Nat) <<< F) - 1
    let expMask : Nat := ((1 : Nat) <<< E) - 1
    fp8SignByte sign |||
      (UInt64.ofNat (biasedExp1.toNat &&& expMask) <<< UInt64.ofNat F) |||
      UInt64.ofNat (q1 &&& fracMask)

/-- FPConvertFP8: convert FP16/FP32 to FP8 using FPMR.F8D, NSCALE and OSC. -/
def fp8ConvertFromBits (bits : Nat) (op fpmr : UInt64) : UInt64 :=
  let fmt := fp8DecodeFormat ((fpmr >>> 6) &&& 7)
  let osc := ((fpmr >>> 15) &&& 1) != 0
  let parts := unpackFmaPart bits op
  match fmt with
  | .unsupported => 0xFF
  | _ =>
      if parts.cls == 3 then fp8DefaultNaN fmt
      else if parts.cls == 2 then
        if osc then fp8MaxNormalBits fmt parts.sign
        else fp8InfinityBits fmt parts.sign
      else if parts.cls == 1 then fp8SignByte parts.sign
      else
        let raw := ((fpmr >>> 24) &&&
          (if bits == 16 then (0x1F : UInt64) else 0xFF)).toNat
        let scale : Int :=
          if bits == 16 then
            (if raw >= 16 then (raw : Int) - 32 else (raw : Int))
          else
            (if raw >= 128 then (raw : Int) - 256 else (raw : Int))
        fp8RoundBits fmt parts.sign parts.mant (parts.exp + scale) osc

/-- BFConvertFP8: BFloat16 to FP8 via FP32 container conversion. -/
def bfConvertFP8Bits (op16 fpmr : UInt64) : UInt64 :=
  fp8ConvertFromBits 32 (((op16 &&& 0xFFFF) <<< 16) &&& 0xFFFFFFFF) fpmr

/-- FP8ConvertFP{16}: convert FP8 to FP16 with F8S1/F8S2 format and
    LSCALE/LSCALE2 downscaling. -/
def fp8ConvertFPBits (isSrc2 : Bool) (op8 fpmr : UInt64) : UInt64 :=
  let fmt := fp8DecodeFormat
    (if isSrc2 then (fpmr >>> 3) &&& 7 else fpmr &&& 7)
  let p := fp8UnpackPart fmt (op8 &&& 0xFF)
  if p.cls == 3 then (0x7E00 : UInt64)
  else if p.cls == 2 then (if p.sign then (0xFC00 : UInt64) else 0x7C00)
  else if p.cls == 1 then (if p.sign then (0x8000 : UInt64) else 0)
  else
    let raw := (if isSrc2 then fpmr >>> 32 else fpmr >>> 16) &&& 0xF
    let dscale : Int := (raw.toNat : Int)
    roundFpDotMag 16 false p.sign p.mant (p.exp - dscale) &&& 0xFFFF

/-- FP8ConvertBF: convert FP8 to BFloat16 using F8S1/F8S2 and
    LSCALE/LSCALE2[5:0] downscaling with BFloat16 rounding. -/
def fp8ConvertBFBits (isSrc2 : Bool) (op8 fpmr : UInt64) : UInt64 :=
  let fmt := fp8DecodeFormat
    (if isSrc2 then (fpmr >>> 3) &&& 7 else fpmr &&& 7)
  let p := fp8UnpackPart fmt (op8 &&& 0xFF)
  if p.cls == 3 then (0x7FC0 : UInt64)
  else if p.cls == 2 then (if p.sign then (0xFF80 : UInt64) else 0x7F80)
  else if p.cls == 1 then (if p.sign then (0x8000 : UInt64) else 0)
  else
    let raw := (if isSrc2 then fpmr >>> 32 else fpmr >>> 16) &&& 0x3F
    let dscale : Int := (raw.toNat : Int)
    bfFmaRoundMag p.sign p.mant (p.exp - dscale) &&& 0xFFFF

def vFp8CvtWResult (bf16 src2 upper : Bool) (fpmr : UInt64)
    (vn : VReg) : VReg :=
  let src := if upper then vn.hi else vn.lo
  let conv (i : Nat) : UInt64 :=
    let byte := (src >>> UInt64.ofNat (8 * i)) &&& 0xFF
    if bf16 then fp8ConvertBFBits src2 byte fpmr
    else fp8ConvertFPBits src2 byte fpmr
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        go fuel (i + 1) (acc.setLane 16 i (conv i))
  zregToVreg (go 8 0 ZReg.zero)

def vFp8Narrow16Result (q : Bool) (fpmr : UInt64)
    (vn vm : VReg) : VReg :=
  let z1 := vregToZreg vn
  let z2 := vregToZreg vm
  let elements := if q then 8 else 4
  let conv (z : ZReg) (e : Nat) : UInt64 :=
    fp8ConvertFromBits 16 (z.getLane 16 e) fpmr &&& 0xFF
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
        let acc1 := acc.setLane 8 e (conv z1 e)
        go fuel (e + 1) (acc1.setLane 8 (elements + e) (conv z2 e))
  let out := zregToVreg (go elements 0 ZReg.zero)
  if q then out else { out with hi := 0 }

def vFp8Narrow32Result (q : Bool) (fpmr : UInt64)
    (vd vn vm : VReg) : VReg :=
  let z1 := vregToZreg vn
  let z2 := vregToZreg vm
  let conv (z : ZReg) (e : Nat) : UInt64 :=
    fp8ConvertFromBits 32 (z.getLane 32 e) fpmr &&& 0xFF
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
        let acc1 := acc.setLane 8 e (conv z1 e)
        go fuel (e + 1) (acc1.setLane 8 (4 + e) (conv z2 e))
  let packed := (go 4 0 ZReg.zero).getWord 0
  if q then { vd with hi := packed }
  else { lo := packed, hi := 0 }

def smeFp8Cvt2State (isBf : Bool) (vl zd zn : Nat)
    (fpmr : UInt64) (sve : SveState) : SveState :=
  let elements := vl / 16
  let a := sve.getZ (x zn)
  let b := sve.getZ (x (zn + 1))
  let conv (e : Nat) (op : ZReg) : UInt64 :=
    let v := op.getLane 16 e &&& 0xFFFF
    if isBf then bfConvertFP8Bits v fpmr else fp8ConvertFromBits 16 v fpmr
  let rec go (e fuel : Nat) (acc : ZReg) : ZReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let acc1 := acc.setLane 8 e (conv e a)
        let acc2 := acc1.setLane 8 (elements + e) (conv e b)
        go (e + 1) f acc2
  sve.setZ (x zd) (go 0 elements ZReg.zero)

def smeFp8Cvt4State (interleave : Bool) (vl zd zn : Nat)
    (fpmr : UInt64) (sve : SveState) : SveState :=
  let elements := vl / 32
  let ops : List ZReg :=
    [sve.getZ (x zn), sve.getZ (x (zn + 1)),
     sve.getZ (x (zn + 2)), sve.getZ (x (zn + 3))]
  let rec goK (e fuel k : Nat) (acc : ZReg) : ZReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let op := ops.getD k ZReg.zero
        let val := fp8ConvertFromBits 32 (op.getLane 32 e) fpmr
        let outIdx := if interleave then 4 * e + k else k * elements + e
        goK e f (k + 1) (acc.setLane 8 outIdx val)
  let rec goE (e fuel : Nat) (acc : ZReg) : ZReg :=
    match fuel with
    | 0 => acc
    | f + 1 => goE (e + 1) f (goK e 4 0 acc)
  sve.setZ (x zd) (goE 0 elements ZReg.zero)

/-- Execute SVE multi-vector FP8 narrowing FCVT/BFCVT/FCVTN. -/
def smeFp8CvtState (kind : SmeFp8CvtKind) (vl zd zn : Nat)
    (fpmr : UInt64) (sve : SveState) : SveState :=
  if kind == .fcvt16 || kind == .bfcvt16 then
    smeFp8Cvt2State (kind == .bfcvt16) vl zd zn fpmr sve
  else
    smeFp8Cvt4State (kind == .fcvtn32) vl zd zn fpmr sve

def smeFp8WidenIsSrc2 : SmeFp8WidenKind → Bool
  | .f2cvt | .f2cvtl | .bf2cvt | .bf2cvtl => true
  | _ => false

def smeFp8WidenIsBf : SmeFp8WidenKind → Bool
  | .bf1cvt | .bf2cvt | .bf1cvtl | .bf2cvtl => true
  | _ => false

def smeFp8WidenIsLong : SmeFp8WidenKind → Bool
  | .f1cvtl | .f2cvtl | .bf1cvtl | .bf2cvtl => true
  | _ => false

/-- Execute SME2.1 multi-vector FP8 widening conversions F1CVT/F2CVT,
    BF1CVT/BF2CVT (contiguous split) and F1CVTL/F2CVTL, BF1CVTL/BF2CVTL
    (two-way deinterleaved). -/
def smeFp8WidenState (kind : SmeFp8WidenKind) (vl zd zn : Nat)
    (fpmr : UInt64) (sve : SveState) : SveState :=
  let src := sve.getZ (x zn)
  let lanes := vl / 16
  let isSrc2 := smeFp8WidenIsSrc2 kind
  let isBf := smeFp8WidenIsBf kind
  let isLong := smeFp8WidenIsLong kind
  let conv (byte : UInt64) : UInt64 :=
    if isBf then fp8ConvertBFBits isSrc2 byte fpmr
    else fp8ConvertFPBits isSrc2 byte fpmr
  let rec go (i fuel : Nat) (a b : ZReg) : ZReg × ZReg :=
    match fuel with
    | 0 => (a, b)
    | f + 1 =>
        let idx1 := if isLong then 2 * i else i
        let idx2 := if isLong then 2 * i + 1 else lanes + i
        let a' := a.setLane 16 i (conv (src.getLane 8 idx1))
        let b' := b.setLane 16 i (conv (src.getLane 8 idx2))
        go (i + 1) f a' b'
  let (r1, r2) := go 0 lanes ZReg.zero ZReg.zero
  (sve.setZ (x zd) r1).setZ (x (zd + 1)) r2

def sveFp8CvtIsBf : SveFp8CvtKind → Bool
  | .bf1cvt | .bf2cvt | .bf1cvtlt | .bf2cvtlt | .bfcvtn => true
  | _ => false

def sveFp8CvtIsSrc2 : SveFp8CvtKind → Bool
  | .f2cvt | .f2cvtlt | .bf2cvt | .bf2cvtlt => true
  | _ => false

def sveFp8CvtIsTop : SveFp8CvtKind → Bool
  | .f1cvtlt | .f2cvtlt | .bf1cvtlt | .bf2cvtlt => true
  | _ => false

/-- SVE single-vector FP8 widening conversion (F1CVT/F2CVT/BF1CVT/BF2CVT
    from even bytes and F1CVTLT/F2CVTLT/BF1CVTLT/BF2CVTLT from odd bytes). -/
def sveFp8WidenState (kind : SveFp8CvtKind) (vl zd zn : Nat)
    (fpmr : UInt64) (sve : SveState) : SveState :=
  let src := sve.getZ (x zn)
  let lanes := vl / 16
  let isBf := sveFp8CvtIsBf kind
  let isSrc2 := sveFp8CvtIsSrc2 kind
  let isTop := sveFp8CvtIsTop kind
  let conv (byte : UInt64) : UInt64 :=
    if isBf then fp8ConvertBFBits isSrc2 byte fpmr
    else fp8ConvertFPBits isSrc2 byte fpmr
  let rec go (i fuel : Nat) (acc : ZReg) : ZReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let idx := 2 * i + (if isTop then 1 else 0)
        go (i + 1) f (acc.setLane 16 i (conv (src.getLane 8 idx)))
  sve.setZ (x zd) (go 0 lanes ZReg.zero)

/-- SVE single-vector FCVTN/BFCVTN: convert two FP16/BF16 source vectors
    into interleaved FP8 destination bytes. -/
def sveFp8NarrowHalfState (isBf : Bool) (vl zd zn : Nat)
    (fpmr : UInt64) (sve : SveState) : SveState :=
  let src1 := sve.getZ (x zn)
  let src2 := sve.getZ (x (zn + 1))
  let lanes := vl / 16
  let conv (x16 : UInt64) : UInt64 :=
    if isBf then bfConvertFP8Bits x16 fpmr
    else fp8ConvertFromBits 16 x16 fpmr
  let rec go (e fuel : Nat) (acc : ZReg) : ZReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let r1 := conv (src1.getLane 16 e)
        let r2 := conv (src2.getLane 16 e)
        go (e + 1) f
          ((acc.setLane 8 (2 * e) r1).setLane 8 (2 * e + 1) r2)
  sve.setZ (x zd) (go 0 lanes ZReg.zero)

/-- SVE single-vector FCVTNT: convert two FP32 source vectors into odd
    FP8 destination bytes while preserving even bytes of Zd. -/
def sveFp8NarrowTopState (vl zd zn : Nat)
    (fpmr : UInt64) (sve : SveState) : SveState :=
  let src1 := sve.getZ (x zn)
  let src2 := sve.getZ (x (zn + 1))
  let old := sve.getZ (x zd)
  let lanes := vl / 32
  let rec go (e fuel : Nat) (acc : ZReg) : ZReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let r1 := fp8ConvertFromBits 32 (src1.getLane 32 e) fpmr
        let r2 := fp8ConvertFromBits 32 (src2.getLane 32 e) fpmr
        go (e + 1) f
          ((acc.setLane 8 (4 * e + 1) r1).setLane 8 (4 * e + 3) r2)
  sve.setZ (x zd) (go 0 lanes old)

/-- SVE single-vector FCVTNB: convert two FP32 source vectors into even
    FP8 destination bytes and zero the odd bytes. -/
def sveFp8NarrowBottomState (vl zd zn : Nat)
    (fpmr : UInt64) (sve : SveState) : SveState :=
  let src1 := sve.getZ (x zn)
  let src2 := sve.getZ (x (zn + 1))
  let lanes := vl / 32
  let rec go (e fuel : Nat) (acc : ZReg) : ZReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let r1 := fp8ConvertFromBits 32 (src1.getLane 32 e) fpmr
        let r2 := fp8ConvertFromBits 32 (src2.getLane 32 e) fpmr
        go (e + 1) f
          ((acc.setLane 8 (4 * e) r1).setLane 8 (4 * e + 2) r2)
  sve.setZ (x zd) (go 0 lanes ZReg.zero)

/-- Execute SVE single-vector FP8 conversions F1CVT/F2CVT/BF1CVT/BF2CVT,
    F1CVTLT/F2CVTLT/BF1CVTLT/BF2CVTLT, FCVTN/BFCVTN and FCVTNB/FCVTNT. -/
def sveFp8CvtState (kind : SveFp8CvtKind) (vl zd zn : Nat)
    (fpmr : UInt64) (sve : SveState) : SveState :=
  match kind with
  | .f1cvt | .f2cvt | .f1cvtlt | .f2cvtlt
  | .bf1cvt | .bf2cvt | .bf1cvtlt | .bf2cvtlt =>
      sveFp8WidenState kind vl zd zn fpmr sve
  | .fcvtn => sveFp8NarrowHalfState false vl zd zn fpmr sve
  | .bfcvtn => sveFp8NarrowHalfState true vl zd zn fpmr sve
  | .fcvtnt => sveFp8NarrowTopState vl zd zn fpmr sve
  | .fcvtnb => sveFp8NarrowBottomState vl zd zn fpmr sve

/-- Execute SME2 multi-vector FP16-to-FP32 widening conversions FCVT
    (contiguous split) and FCVTL (two-way deinterleaved). -/
def smeFpCvtWidenState (kind : SmeFpCvtWidenKind) (vl zd zn : Nat)
    (sve : SveState) : SveState :=
  let src := sve.getZ (x zn)
  let lanes := vl / 32
  let conv (h : UInt64) : UInt64 :=
    (fp16ToFloat32Bits (h &&& 0xFFFF).toUInt32).toUInt64 &&& 0xFFFFFFFF
  let rec go (i fuel : Nat) (a b : ZReg) : ZReg × ZReg :=
    match fuel with
    | 0 => (a, b)
    | f + 1 =>
        let idx1 := if kind == .fcvtl then 2 * i else i
        let idx2 := if kind == .fcvtl then 2 * i + 1 else lanes + i
        let a' := a.setLane 32 i (conv (src.getLane 16 idx1))
        let b' := b.setLane 32 i (conv (src.getLane 16 idx2))
        go (i + 1) f a' b'
  let (r1, r2) := go 0 lanes ZReg.zero ZReg.zero
  (sve.setZ (x zd) r1).setZ (x (zd + 1)) r2

/-- Execute SME2 multi-vector FP32-to-FP16/BFloat16 narrowing conversions
    FCVTN (interleaved FP16), BFCVT (contiguous BF16) and BFCVTN
    (interleaved BF16). -/
def smeFpCvtNarrowState (kind : SmeFpCvtNarrowKind) (vl zd zn : Nat)
    (sve : SveState) : SveState :=
  let elements := vl / 32
  let a := sve.getZ (x zn)
  let b := sve.getZ (x (zn + 1))
  let isBf := kind == .bfcvt || kind == .bfcvtn
  let interleave := kind == .fcvtn || kind == .bfcvtn
  let conv (x : UInt64) : UInt64 :=
    if isBf then (f32ToBf16Bits x.toUInt32).toUInt64 &&& 0xFFFF
    else (f32ToFp16Bits x.toUInt32).toUInt64 &&& 0xFFFF
  let rec go (e fuel : Nat) (acc : ZReg) : ZReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let r1 := conv (a.getLane 32 e)
        let r2 := conv (b.getLane 32 e)
        let i1 := if interleave then 2 * e else e
        let i2 := if interleave then 2 * e + 1 else elements + e
        go (e + 1) f ((acc.setLane 16 i1 r1).setLane 16 i2 r2)
  sve.setZ (x zd) (go 0 elements ZReg.zero)

def smeSatNarrowSignedSrc : SmeSatNarrowKind → Bool
  | .uqcvt | .uqcvtn => false
  | _ => true

def smeSatNarrowUnsignedDst : SmeSatNarrowKind → Bool
  | .sqcvtu | .sqcvtun | .uqcvt | .uqcvtn => true
  | _ => false

def smeSatNarrowInterleaved : SmeSatNarrowKind → Bool
  | .sqcvtn | .sqcvtun | .uqcvtn => true
  | _ => false

/-- Execute SME2 saturating extract-narrow conversions SQCVT/SQCVTU/UQCVT
    (two or four source registers, contiguous split) and SQCVTN/SQCVTUN/
    UQCVTN (four source registers, four-way interleaved). -/
def smeSatNarrowState (kind : SmeSatNarrowKind) (nreg esize vl zd zn : Nat)
    (sve : SveState) : SveState :=
  let srcBits := nreg * esize
  let elements := vl / srcBits
  let signedSrc := smeSatNarrowSignedSrc kind
  let unsignedDst := smeSatNarrowUnsignedDst kind
  let interleave := smeSatNarrowInterleaved kind
  let conv (op : ZReg) (e : Nat) : UInt64 :=
    let raw := op.getLane srcBits e
    let v : Int :=
      if signedSrc then laneSignedN raw srcBits else (raw.toNat : Int)
    if unsignedDst then sveClampUnsigned v esize else sveClampSigned v esize
  let rec go (r fuel : Nat) (acc : ZReg) : ZReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let op := sve.getZ (x (zn + r))
        let rec goE (e fuelE : Nat) (accE : ZReg) : ZReg :=
          match fuelE with
          | 0 => accE
          | fe + 1 =>
              let outIdx :=
                if interleave then 4 * e + r else r * elements + e
              goE (e + 1) fe
                (accE.setLane esize outIdx (conv op e))
        go (r + 1) f (goE 0 elements acc)
  sve.setZ (x zd) (go 0 nreg ZReg.zero)

def smeSatShiftNarrowSignedSrc : SmeSatShiftNarrowKind → Bool
  | .uqrshr | .uqrshrn => false
  | _ => true

def smeSatShiftNarrowUnsignedDst : SmeSatShiftNarrowKind → Bool
  | .sqrshru | .sqrshrun | .uqrshr | .uqrshrn => true
  | _ => false

def smeSatShiftNarrowInterleaved : SmeSatShiftNarrowKind → Bool
  | .sqrshrn | .sqrshrun | .uqrshrn => true
  | _ => false

/-- Execute SME2 multi-vector saturating rounding shift-right narrow
    SQRSHR/SQRSHRU/UQRSHR (two/four registers, contiguous) and
    SQRSHRN/SQRSHRUN/UQRSHRN (four registers, four-way interleaved). -/
def smeSatShiftNarrowState (kind : SmeSatShiftNarrowKind)
    (nreg esize shift vl zd zn : Nat) (sve : SveState) : SveState :=
  let srcBits := nreg * esize
  let elements := vl / srcBits
  let signedSrc := smeSatShiftNarrowSignedSrc kind
  let unsignedDst := smeSatShiftNarrowUnsignedDst kind
  let interleave := smeSatShiftNarrowInterleaved kind
  let half : Nat := (1 : Nat) <<< (shift - 1)
  let denom : Nat := (1 : Nat) <<< shift
  let conv (op : ZReg) (e : Nat) : UInt64 :=
    let raw := op.getLane srcBits e
    let v : Int :=
      if signedSrc then laneSignedN raw srcBits else (raw.toNat : Int)
    let q : Int := floorDivIntNat (v + (half : Int)) denom
    if unsignedDst then sveClampUnsigned q esize else sveClampSigned q esize
  let rec go (r fuel : Nat) (acc : ZReg) : ZReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let op := sve.getZ (x (zn + r))
        let rec goE (e fuelE : Nat) (accE : ZReg) : ZReg :=
          match fuelE with
          | 0 => accE
          | fe + 1 =>
              let outIdx :=
                if interleave then 4 * e + r else r * elements + e
              goE (e + 1) fe
                (accE.setLane esize outIdx (conv op e))
        go (r + 1) f (goE 0 elements acc)
  sve.setZ (x zd) (go 0 nreg ZReg.zero)

/-- Execute SME2 ZA FP8 dot-product over selected ZA rows. -/
def smeZaFp8DotVec (bits vl : Nat) (fpmr : UInt64)
    (a b old : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let E := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
        let av := a.getLane bits e &&& mask
        let bv := b.getLane bits e &&& mask
        let ov := old.getLane bits e &&& mask
        let r := fp8DotAddLane bits E ov av bv fpmr &&& mask
        go fuel (e + 1) (acc.setLane bits e r)
  go lanes 0 ZReg.zero

/-- Execute SME2 ZA indexed FP8 dot-product over selected ZA rows. -/
def smeZaFp8DotIdxVec (bits vl index : Nat) (fpmr : UInt64)
    (a b old : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let E := bits / 8
  let eltPerSegment := 128 / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
        let segBase := e - (e % eltPerSegment)
        let s := segBase + index
        let av := a.getLane bits e &&& mask
        let bv := b.getLane bits s &&& mask
        let ov := old.getLane bits e &&& mask
        let r := fp8DotAddLane bits E ov av bv fpmr &&& mask
        go fuel (e + 1) (acc.setLane bits e r)
  go lanes 0 ZReg.zero

/-- Execute SME2 ZA indexed FP8 dot-product over 2/4 single-vector rows. -/
def smeZaFp8DotIdxState (bits nreg vl wvVal offset zn zm index : Nat)
    (fpmr : UInt64) (sve : SveState) (sme : SmeState) : SmeState :=
  let vectors := vl / 8
  let vstride := vectors / nreg
  if vstride == 0 then sme
  else
    let vec0 := (wvVal + offset) % vstride
    let rec go : Nat → Nat → SmeState → SmeState
      | 0, _, acc => acc
      | fuel + 1, r, acc =>
          let row := vec0 + r * vstride
          let a := sve.getZ (x (zn + r))
          let b := sve.getZ (x zm)
          let old := smeGetRow sme row
          let res := smeZaFp8DotIdxVec bits vl index fpmr a b old
          go fuel (r + 1) (smeSetRow acc row res)
    go nreg 0 sme

/-- FP8 FMLALL single-parity-row byte multiply-add into FP32 ZA lanes. -/
def smeZaFmlallVec (vl idx : Nat) (fpmr : UInt64)
    (a b old : ZReg) : ZReg :=
  let lanes := vl / 32
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
        let k : Nat := 4 * e + idx
        let av := a.getLane 8 k &&& 0xFF
        let bv := b.getLane 8 k &&& 0xFF
        let ov := old.getLane 32 e &&& 0xFFFFFFFF
        let r := fp8DotAddLane 32 1 ov av bv fpmr &&& 0xFFFFFFFF
        go fuel (e + 1) (acc.setLane 32 e r)
  go lanes 0 ZReg.zero

/-- Execute SME2 ZA FP8 FMLALL over 1/2/4 quad-vector groups (zzv) or
    2/4 quad-vector groups (zzw), aligned to 4-row boundaries. -/
def smeZaFmlallState (form : SmeZaDotForm)
    (nreg vl wvVal offset zn zm : Nat) (fpmr : UInt64)
    (sve : SveState) (sme : SmeState) : SmeState :=
  let vectors := vl / 8
  let vstride := vectors / nreg
  if vstride == 0 then sme
  else
    let vec0 := (wvVal + offset) % vstride
    let vecBase := vec0 - (vec0 % 4)
    let rec goR : Nat → Nat → SmeState → SmeState
      | 0, _, acc => acc
      | fuel + 1, r, acc =>
          let rowBase := vecBase + r * vstride
          let (a, b) : ZReg × ZReg :=
            match form with
            | .zzv =>
                (sve.getZ (x ((zn + r) % 32)), sve.getZ (x zm))
            | .zzw =>
                (sve.getZ (x (zn + r)), sve.getZ (x (zm + r)))
          let rec goI : Nat → Nat → SmeState → SmeState
            | 0, _, st => st
            | f + 1, i, st =>
                let row := rowBase + i
                let old := smeGetRow sme row
                let res := smeZaFmlallVec vl i fpmr a b old
                goI f (i + 1) (smeSetRow st row res)
          let acc' := goI 4 0 acc
          goR fuel (r + 1) acc'
    goR nreg 0 sme

/-- Indexed FP8 FMLALL: Zm supplies one indexed byte per 128-bit segment. -/
def smeZaFmlallIdxVec (vl idx index : Nat) (fpmr : UInt64)
    (a b old : ZReg) : ZReg :=
  let lanes := vl / 32
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
        let segBase := e - (e % 4)
        let s := 4 * segBase + index
        let k : Nat := 4 * e + idx
        let av := a.getLane 8 k &&& 0xFF
        let bv := b.getLane 8 s &&& 0xFF
        let ov := old.getLane 32 e &&& 0xFFFFFFFF
        let r := fp8DotAddLane 32 1 ov av bv fpmr &&& 0xFFFFFFFF
        go fuel (e + 1) (acc.setLane 32 e r)
  go lanes 0 ZReg.zero

/-- Execute SME2 ZA indexed FP8 FMLALL over 1/2/4 quad-vector groups. -/
def smeZaFmlallIdxState (nreg vl wvVal offset zn zm index : Nat)
    (fpmr : UInt64) (sve : SveState) (sme : SmeState) : SmeState :=
  let vectors := vl / 8
  let vstride := vectors / nreg
  if vstride == 0 then sme
  else
    let vec0 := (wvVal + offset) % vstride
    let vecBase := vec0 - (vec0 % 4)
    let rec goR : Nat → Nat → SmeState → SmeState
      | 0, _, acc => acc
      | fuel + 1, r, acc =>
          let rowBase := vecBase + r * vstride
          let a := sve.getZ (x (zn + r))
          let b := sve.getZ (x zm)
          let rec goI : Nat → Nat → SmeState → SmeState
            | 0, _, st => st
            | f + 1, i, st =>
                let row := rowBase + i
                let old := smeGetRow sme row
                let res := smeZaFmlallIdxVec vl i index fpmr a b old
                goI f (i + 1) (smeSetRow st row res)
          let acc' := goI 4 0 acc
          goR fuel (r + 1) acc'
    goR nreg 0 sme

/-- Execute SME2 ZA single-vector SDOT/UDOT/BFDOT/FDOT/FP8-FDOT over
    selected ZA rows. -/
def smeZaDotStateWithFpmr (fpmr : UInt64) (kind : SmeZaDotKind)
    (form : SmeZaDotForm)
    (bits nreg vl wvVal offset zn zm : Nat)
    (sve : SveState) (sme : SmeState) : SmeState :=
  let vectors := vl / 8
  let vstride := vectors / nreg
  if vstride == 0 then sme
  else
    let vec0 := (wvVal + offset) % vstride
    let rec go : Nat → Nat → SmeState → SmeState
      | 0, _, acc => acc
      | fuel + 1, r, acc =>
          let row := vec0 + r * vstride
          let (a, b) : ZReg × ZReg :=
            match form with
            | .zzv =>
                (sve.getZ (x ((zn + r) % 32)), sve.getZ (x zm))
            | .zzw =>
                (sve.getZ (x (zn + r)), sve.getZ (x (zm + r)))
          let old := smeGetRow sme row
          let res :=
            match kind with
            | .sdot => smeZaDotIntVec true true bits vl a b old
            | .udot => smeZaDotIntVec false false bits vl a b old
            | .sudot => smeZaDotIntVec true false bits vl a b old
            | .usdot => smeZaDotIntVec false true bits vl a b old
            | .bfdot => smeZaBfDotVec vl a b old
            | .fdot => smeZaFdotVec vl a b old
            | .fp8dot16 => smeZaFp8DotVec bits vl fpmr a b old
            | .fp8dot32 => smeZaFp8DotVec bits vl fpmr a b old
          go fuel (r + 1) (smeSetRow acc row res)
    go nreg 0 sme

/-- Mixed-sign indexed integer dot-product row body for SUDOT/USDOT. -/
def smeZaDotIntIdxVec (signedA signedB : Bool) (bits vl index : Nat)
    (a b old : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let subBits := bits / 4
  let subMask := laneMaskN subBits
  let lanes := vl / bits
  let eltPerSeg := 128 / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
        let segBase := e - (e % eltPerSeg)
        let s := segBase + index
        let oldBits := old.getLane bits e &&& mask
        let rec sum4 : Nat → Nat → Int → Int
          | 0, _, total => total
          | fuel + 1, i, total =>
              let pa := a.getLane subBits (4 * e + i) &&& subMask
              let pb := b.getLane subBits (4 * s + i) &&& subMask
              let va : Int :=
                if signedA then laneSignedN pa subBits else (pa.toNat : Int)
              let vb : Int :=
                if signedB then laneSignedN pb subBits else (pb.toNat : Int)
              sum4 fuel (i + 1) (total + va * vb)
        let total := sum4 4 0 (oldBits.toNat : Int)
        let res := signedLaneToBits total bits &&& mask
        go fuel (e + 1) (acc.setLane bits e res)
  go lanes 0 ZReg.zero

/-- Execute SME2 ZA indexed mixed-sign byte dot products SUDOT/USDOT over
    2/4 selected ZA rows. -/
def smeZaDotIdxState (kind : SmeZaDotKind) (bits nreg vl wvVal offset zn zm index : Nat)
    (sve : SveState) (sme : SmeState) : SmeState :=
  let vectors := vl / 8
  let vstride := vectors / nreg
  if vstride == 0 then sme
  else
    let vec0 := (wvVal + offset) % vstride
    let b := sve.getZ (x zm)
    let signedA : Bool := kind == .sudot
    let signedB : Bool := kind == .usdot
    let rec go : Nat → Nat → SmeState → SmeState
      | 0, _, acc => acc
      | fuel + 1, r, acc =>
          let row := vec0 + r * vstride
          let a := sve.getZ (x (zn + r))
          let old := smeGetRow sme row
          let res := smeZaDotIntIdxVec signedA signedB bits vl index a b old
          go fuel (r + 1) (smeSetRow acc row res)
    go nreg 0 sme

/-- Execute SME2 ZA single-vector SDOT/UDOT/BFDOT over selected ZA rows. -/
def smeZaDotState (kind : SmeZaDotKind) (form : SmeZaDotForm)
    (bits nreg vl wvVal offset zn zm : Nat)
    (sve : SveState) (sme : SmeState) : SmeState :=
  smeZaDotStateWithFpmr 0 kind form bits nreg vl wvVal offset zn zm sve sme

/-- Element-wise fused multiply-add into a ZA row for FMLA/FMLS
    (F16/F32/F64) and BFMLA/BFMLS. -/
def smeZaFmaVec (kind : SmeZaFmaKind) (bits vl : Nat)
    (a b old : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let signBit : UInt64 := (1 : UInt64) <<< UInt64.ofNat (bits - 1)
  let isBf : Bool :=
    match kind with
    | .bfmla | .bfmls => true
    | _ => false
  let isNeg : Bool :=
    match kind with
    | .fmls | .fmlsHalf | .bfmls => true
    | _ => false
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let av := a.getLane bits i &&& mask
        let bv := b.getLane bits i &&& mask
        let ov := old.getLane bits i &&& mask
        let an := if isNeg then av ^^^ signBit else av
        let r :=
          if isBf then bfFmaBits ov an bv
          else fmaBits bits ov an bv
        go fuel (i + 1) (acc.setLane bits i (r &&& mask))
  go lanes 0 ZReg.zero

/-- Execute SME2 ZA single-vector FMLA/FMLS/BFMLA/BFMLS over selected ZA rows. -/
def smeZaFmaState (kind : SmeZaFmaKind) (form : SmeZaDotForm)
    (bits nreg vl wvVal offset zn zm : Nat)
    (sve : SveState) (sme : SmeState) : SmeState :=
  let vectors := vl / 8
  let vstride := vectors / nreg
  if vstride == 0 then sme
  else
    let vec0 := (wvVal + offset) % vstride
    let rec go : Nat → Nat → SmeState → SmeState
      | 0, _, acc => acc
      | fuel + 1, r, acc =>
          let row := vec0 + r * vstride
          let (a, b) : ZReg × ZReg :=
            match form with
            | .zzv =>
                (sve.getZ (x ((zn + r) % 32)), sve.getZ (x zm))
            | .zzw =>
                (sve.getZ (x (zn + r)), sve.getZ (x (zm + r)))
          let old := smeGetRow sme row
          let res := smeZaFmaVec kind bits vl a b old
          go fuel (r + 1) (smeSetRow acc row res)
    go nreg 0 sme

/-- Element-wise floating-point addition/subtraction into a ZA row for
    FADD/FSUB (F32/F64) and BFADD (BFloat16) ZA instructions. -/
def smeZaFpArithVec (kind : SmeZaFpArithKind) (bits vl : Nat)
    (a b : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let lanes := vl / bits
  let size := sveVecSizeOfBits bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let av := a.getLane bits i &&& mask
        let bv := b.getLane bits i &&& mask
        let r :=
          match kind with
          | .fadd => vecFpBinLane size .fadd av bv
          | .fsub => vecFpBinLane size .fsub av bv
          | .bfadd => bf16OpLane .fadd av bv
          | .bfsub => bf16OpLane .fsub av bv
        go fuel (i + 1) (acc.setLane bits i (r &&& mask))
  go lanes 0 ZReg.zero

/-- Execute SME2 ZA single-vector FADD/FSUB/BFADD (zw): each selected ZA
    row is combined with the corresponding Z register of the source group. -/
def smeZaFpArithState (kind : SmeZaFpArithKind)
    (bits nreg vl wvVal offset zm : Nat)
    (sve : SveState) (sme : SmeState) : SmeState :=
  let vectors := vl / 8
  let vstride := vectors / nreg
  if vstride == 0 then sme
  else
    let vec0 := (wvVal + offset) % vstride
    let rec go : Nat → Nat → SmeState → SmeState
      | 0, _, acc => acc
      | fuel + 1, r, acc =>
          let row := vec0 + r * vstride
          let a := smeGetRow sme row
          let b := sve.getZ (x (zm + r))
          let res := smeZaFpArithVec kind bits vl a b
          go fuel (r + 1) (smeSetRow acc row res)
    go nreg 0 sme

/-- Widening 16-to-32-bit integer multiply-add/sub for one half of a ZA
    double-vector group; `idx` selects even (0) or odd (1) source halfwords. -/
def smeZaWideVec (kind : SmeZaWideKind) (vl idx : Nat)
    (a b old : ZReg) : ZReg :=
  let lanes := vl / 32
  let signedA : Bool :=
    match kind with
    | .smlal | .smlsl | .sumlal => true
    | _ => false
  let signedB : Bool :=
    match kind with
    | .smlal | .smlsl | .usmlal => true
    | _ => false
  let isSub : Bool :=
    match kind with
    | .smlsl | .umlsl => true
    | _ => false
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
        let k : Nat := 2 * e + idx
        let av := a.getLane 16 k &&& 0xFFFF
        let bv := b.getLane 16 k &&& 0xFFFF
        let va : Int :=
          if signedA then laneSignedN av 16 else (av.toNat : Int)
        let vb : Int :=
          if signedB then laneSignedN bv 16 else (bv.toNat : Int)
        let oldBits := old.getLane 32 e &&& 0xFFFFFFFF
        let prod := va * vb
        let oldInt : Int := (oldBits.toNat : Int)
        let total : Int := if isSub then oldInt - prod else oldInt + prod
        let res := signedLaneToBits total 32 &&& 0xFFFFFFFF
        go fuel (e + 1) (acc.setLane 32 e res)
  go lanes 0 ZReg.zero

/-- Execute SME2 ZA widening multiply-add/sub over 1/2/4 double-vector
    groups (2/4/8 ZA rows), aligned to even row boundaries. -/
def smeZaWideState (kind : SmeZaWideKind) (form : SmeZaDotForm)
    (nreg vl wvVal offset zn zm : Nat)
    (sve : SveState) (sme : SmeState) : SmeState :=
  let vectors := vl / 8
  let vstride := vectors / nreg
  if vstride == 0 then sme
  else
    let vec0 := (wvVal + offset) % vstride
    let vecBase := vec0 - (vec0 % 2)
    let rec goR : Nat → Nat → SmeState → SmeState
      | 0, _, acc => acc
      | fuel + 1, r, acc =>
          let rowBase := vecBase + r * vstride
          let (a, b) : ZReg × ZReg :=
            match form with
            | .zzv =>
                (sve.getZ (x ((zn + r) % 32)), sve.getZ (x zm))
            | .zzw =>
                (sve.getZ (x (zn + r)), sve.getZ (x (zm + r)))
          let rec goI : Nat → Nat → SmeState → SmeState
            | 0, _, st => st
            | f + 1, i, st =>
                let row := rowBase + i
                let old := smeGetRow sme row
                let res := smeZaWideVec kind vl i a b old
                goI f (i + 1) (smeSetRow st row res)
          let acc' := goI 2 0 acc
          goR fuel (r + 1) acc'
    goR nreg 0 sme

/-- Element-wise indexed fused multiply-add into a ZA row: the second source
    selects `index` within each 128-bit vector segment and is broadcast over
    the segment. -/
def smeZaFmaIdxVec (kind : SmeZaFmaKind) (bits vl index : Nat)
    (a b old : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let signBit : UInt64 := (1 : UInt64) <<< UInt64.ofNat (bits - 1)
  let isBf : Bool :=
    match kind with
    | .bfmla | .bfmls => true
    | _ => false
  let isNeg : Bool :=
    match kind with
    | .fmls | .fmlsHalf | .bfmls => true
    | _ => false
  let eltPerSegment := 128 / bits
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
        let segBase := e - (e % eltPerSegment)
        let s := segBase + index
        let av := a.getLane bits e &&& mask
        let bv := b.getLane bits s &&& mask
        let ov := old.getLane bits e &&& mask
        let an := if isNeg then av ^^^ signBit else av
        let r :=
          if isBf then bfFmaBits ov an bv
          else fmaBits bits ov an bv
        go fuel (e + 1) (acc.setLane bits e (r &&& mask))
  go lanes 0 ZReg.zero

/-- Execute SME2 ZA single-vector indexed FMLA/FMLS/BFMLA/BFMLS over
    selected ZA rows using a source group plus one indexed Zm vector. -/
def smeZaFmaIdxState (kind : SmeZaFmaKind)
    (bits nreg vl wvVal offset zn zm index : Nat)
    (sve : SveState) (sme : SmeState) : SmeState :=
  let vectors := vl / 8
  let vstride := vectors / nreg
  if vstride == 0 then sme
  else
    let vec0 := (wvVal + offset) % vstride
    let rec go : Nat → Nat → SmeState → SmeState
      | 0, _, acc => acc
      | fuel + 1, r, acc =>
          let row := vec0 + r * vstride
          let a := sve.getZ (x (zn + r))
          let b := sve.getZ (x zm)
          let old := smeGetRow sme row
          let res := smeZaFmaIdxVec kind bits vl index a b old
          go fuel (r + 1) (smeSetRow acc row res)
    go nreg 0 sme

/-- Widening FP16-to-FP32 FMLAL/FMLSL for one parity row of a ZA
    double-vector group. -/
def smeZaFmlalVec (kind : SmeZaFmlalKind) (vl idx : Nat)
    (a b old : ZReg) : ZReg :=
  let isSub :=
    match kind with | .fmlsl => true | _ => false
  let lanes := vl / 32
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
        let k : Nat := 2 * e + idx
        let av := a.getLane 16 k &&& 0xFFFF
        let bv := b.getLane 16 k &&& 0xFFFF
        let an := if isSub then av ^^^ 0x8000 else av
        let oldBits := old.getLane 32 e &&& 0xFFFFFFFF
        let r := fpMulAddHLane oldBits an bv
        go fuel (e + 1) (acc.setLane 32 e r)
  go lanes 0 ZReg.zero

/-- Execute SME2 ZA widening FP16-to-FP32 FMLAL/FMLSL over 1/2/4
    double-vector groups (2/4/8 ZA rows), aligned to even row boundaries. -/
def smeZaFmlalState (kind : SmeZaFmlalKind) (form : SmeZaDotForm)
    (nreg vl wvVal offset zn zm : Nat)
    (sve : SveState) (sme : SmeState) : SmeState :=
  let vectors := vl / 8
  let vstride := vectors / nreg
  if vstride == 0 then sme
  else
    let vec0 := (wvVal + offset) % vstride
    let vecBase := vec0 - (vec0 % 2)
    let rec goR : Nat → Nat → SmeState → SmeState
      | 0, _, acc => acc
      | fuel + 1, r, acc =>
          let rowBase := vecBase + r * vstride
          let (a, b) : ZReg × ZReg :=
            match form with
            | .zzv =>
                (sve.getZ (x ((zn + r) % 32)), sve.getZ (x zm))
            | .zzw =>
                (sve.getZ (x (zn + r)), sve.getZ (x (zm + r)))
          let rec goI : Nat → Nat → SmeState → SmeState
            | 0, _, st => st
            | f + 1, i, st =>
                let row := rowBase + i
                let old := smeGetRow sme row
                let res := smeZaFmlalVec kind vl i a b old
                goI f (i + 1) (smeSetRow st row res)
          let acc' := goI 2 0 acc
          goR fuel (r + 1) acc'
    goR nreg 0 sme

/-- Widening BF16-to-FP32 BFMLAL/BFMLSL for one parity row of a ZA
    double-vector group. -/
def smeZaBfmlalVec (isSub : Bool) (vl idx : Nat)
    (a b old : ZReg) : ZReg :=
  let lanes := vl / 32
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
        let k : Nat := 2 * e + idx
        let av := a.getLane 16 k &&& 0xFFFF
        let bv := b.getLane 16 k &&& 0xFFFF
        let an := if isSub then av ^^^ 0x8000 else av
        let oldBits := old.getLane 32 e &&& 0xFFFFFFFF
        let a32 := (an <<< 16) &&& 0xFFFFFFFF
        let b32 := (bv <<< 16) &&& 0xFFFFFFFF
        let r := fmaBits 32 oldBits a32 b32 &&& 0xFFFFFFFF
        go fuel (e + 1) (acc.setLane 32 e r)
  go lanes 0 ZReg.zero

def smeZaBfmlalState (isSub : Bool) (form : SmeZaDotForm)
    (nreg vl wvVal offset zn zm : Nat)
    (sve : SveState) (sme : SmeState) : SmeState :=
  let vectors := vl / 8
  let vstride := vectors / nreg
  if vstride == 0 then sme
  else
    let vec0 := (wvVal + offset) % vstride
    let vecBase := vec0 - (vec0 % 2)
    let rec goR : Nat → Nat → SmeState → SmeState
      | 0, _, acc => acc
      | fuel + 1, r, acc =>
          let rowBase := vecBase + r * vstride
          let (a, b) : ZReg × ZReg :=
            match form with
            | .zzv =>
                (sve.getZ (x ((zn + r) % 32)), sve.getZ (x zm))
            | .zzw =>
                (sve.getZ (x (zn + r)), sve.getZ (x (zm + r)))
          let rec goI : Nat → Nat → SmeState → SmeState
            | 0, _, st => st
            | f + 1, i, st =>
                let row := rowBase + i
                let old := smeGetRow sme row
                let res := smeZaBfmlalVec isSub vl i a b old
                goI f (i + 1) (smeSetRow st row res)
          let acc' := goI 2 0 acc
          goR fuel (r + 1) acc'
    goR nreg 0 sme

def smeZaBfmlalIdxVec (isSub : Bool) (vl idx index : Nat)
    (a b old : ZReg) : ZReg :=
  let lanes := vl / 32
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
        let segBase := e - (e % 4)
        let s := 2 * segBase + index
        let k : Nat := 2 * e + idx
        let av := a.getLane 16 k &&& 0xFFFF
        let bv := b.getLane 16 s &&& 0xFFFF
        let an := if isSub then av ^^^ 0x8000 else av
        let oldBits := old.getLane 32 e &&& 0xFFFFFFFF
        let a32 := (an <<< 16) &&& 0xFFFFFFFF
        let b32 := (bv <<< 16) &&& 0xFFFFFFFF
        let r := fmaBits 32 oldBits a32 b32 &&& 0xFFFFFFFF
        go fuel (e + 1) (acc.setLane 32 e r)
  go lanes 0 ZReg.zero

def smeZaBfmlalIdxState (isSub : Bool)
    (nreg vl wvVal offset zn zm index : Nat)
    (sve : SveState) (sme : SmeState) : SmeState :=
  let vectors := vl / 8
  let vstride := vectors / nreg
  if vstride == 0 then sme
  else
    let vec0 := (wvVal + offset) % vstride
    let vecBase := vec0 - (vec0 % 2)
    let rec goR : Nat → Nat → SmeState → SmeState
      | 0, _, acc => acc
      | fuel + 1, r, acc =>
          let rowBase := vecBase + r * vstride
          let a := sve.getZ (x (zn + r))
          let b := sve.getZ (x zm)
          let rec goI : Nat → Nat → SmeState → SmeState
            | 0, _, st => st
            | f + 1, i, st =>
                let row := rowBase + i
                let old := smeGetRow sme row
                let res := smeZaBfmlalIdxVec isSub vl i index a b old
                goI f (i + 1) (smeSetRow st row res)
          let acc' := goI 2 0 acc
          goR fuel (r + 1) acc'
    goR nreg 0 sme

/-- Widening indexed FP16-to-FP32 FMLAL/FMLSL for one parity row of a ZA
    double-vector group; one indexed halfword from Zm is selected per segment. -/
def smeZaFmlalIdxVec (kind : SmeZaFmlalKind) (vl idx index : Nat)
    (a b old : ZReg) : ZReg :=
  let isSub :=
    match kind with | .fmlsl => true | _ => false
  let lanes := vl / 32
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
        let segBase := e - (e % 4)
        let s := 2 * segBase + index
        let k : Nat := 2 * e + idx
        let av := a.getLane 16 k &&& 0xFFFF
        let bv := b.getLane 16 s &&& 0xFFFF
        let an := if isSub then av ^^^ 0x8000 else av
        let oldBits := old.getLane 32 e &&& 0xFFFFFFFF
        let r := fpMulAddHLane oldBits an bv
        go fuel (e + 1) (acc.setLane 32 e r)
  go lanes 0 ZReg.zero

/-- Execute SME2 ZA indexed widening FP16-to-FP32 FMLAL/FMLSL over 1/2/4
    double-vector groups aligned to even row boundaries. -/
def smeZaFmlalIdxState (kind : SmeZaFmlalKind)
    (nreg vl wvVal offset zn zm index : Nat)
    (sve : SveState) (sme : SmeState) : SmeState :=
  let vectors := vl / 8
  let vstride := vectors / nreg
  if vstride == 0 then sme
  else
    let vec0 := (wvVal + offset) % vstride
    let vecBase := vec0 - (vec0 % 2)
    let rec goR : Nat → Nat → SmeState → SmeState
      | 0, _, acc => acc
      | fuel + 1, r, acc =>
          let rowBase := vecBase + r * vstride
          let a := sve.getZ (x (zn + r))
          let b := sve.getZ (x zm)
          let rec goI : Nat → Nat → SmeState → SmeState
            | 0, _, st => st
            | f + 1, i, st =>
                let row := rowBase + i
                let old := smeGetRow sme row
                let res := smeZaFmlalIdxVec kind vl i index a b old
                goI f (i + 1) (smeSetRow st row res)
          let acc' := goI 2 0 acc
          goR fuel (r + 1) acc'
    goR nreg 0 sme

/-- Indexed FP16 2-way dot-product FDOT: Zm supplies one indexed 32-bit
    halfword pair per 128-bit segment, broadcast over the segment. -/
def smeZaFdotIdxVec (vl index : Nat) (a b old : ZReg) : ZReg :=
  let lanes := vl / 32
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
        let segBase := e - (e % 4)
        let s := segBase + index
        let a0 := a.getLane 16 (2 * e) &&& 0xFFFF
        let a1 := a.getLane 16 (2 * e + 1) &&& 0xFFFF
        let b0 := b.getLane 16 (2 * s) &&& 0xFFFF
        let b1 := b.getLane 16 (2 * s + 1) &&& 0xFFFF
        let oldBits := old.getLane 32 e &&& 0xFFFFFFFF
        let prod := fpDotF16Lane a0 a1 b0 b1 &&& 0xFFFFFFFF
        let r := vecFpBinLane .s4 .fadd oldBits prod &&& 0xFFFFFFFF
        go fuel (e + 1) (acc.setLane 32 e r)
  go lanes 0 ZReg.zero

/-- Execute SME2 ZA indexed FDOT over 2/4 selected single-vector ZA rows. -/
def smeZaFdotIdxState (nreg vl wvVal offset zn zm index : Nat)
    (sve : SveState) (sme : SmeState) : SmeState :=
  let vectors := vl / 8
  let vstride := vectors / nreg
  if vstride == 0 then sme
  else
    let vec0 := (wvVal + offset) % vstride
    let rec go : Nat → Nat → SmeState → SmeState
      | 0, _, acc => acc
      | fuel + 1, r, acc =>
          let row := vec0 + r * vstride
          let a := sve.getZ (x (zn + r))
          let b := sve.getZ (x zm)
          let old := smeGetRow sme row
          let res := smeZaFdotIdxVec vl index a b old
          go fuel (r + 1) (smeSetRow acc row res)
    go nreg 0 sme

/-- 4-way widening multiply-add/sub into one row of a ZA quad-vector group.
    Source elements are esize/4 bits (8 or 16) and output lanes esize bits. -/
def smeZaQuadVec (kind : SmeZaWideKind) (bits vl idx : Nat)
    (a b old : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let srcBits := bits / 4
  let srcMask := laneMaskN srcBits
  let signedA : Bool :=
    match kind with
    | .smlal | .smlsl | .sumlal => true
    | _ => false
  let signedB : Bool :=
    match kind with
    | .smlal | .smlsl | .usmlal => true
    | _ => false
  let isSub : Bool :=
    match kind with
    | .smlsl | .umlsl => true
    | _ => false
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
        let k : Nat := 4 * e + idx
        let av := a.getLane srcBits k &&& srcMask
        let bv := b.getLane srcBits k &&& srcMask
        let va : Int :=
          if signedA then laneSignedN av srcBits else (av.toNat : Int)
        let vb : Int :=
          if signedB then laneSignedN bv srcBits else (bv.toNat : Int)
        let oldBits := old.getLane bits e &&& mask
        let prod := va * vb
        let oldInt : Int := (oldBits.toNat : Int)
        let total : Int := if isSub then oldInt - prod else oldInt + prod
        let res := signedLaneToBits total bits &&& mask
        go fuel (e + 1) (acc.setLane bits e res)
  go lanes 0 ZReg.zero

/-- Execute SME2 ZA quad-vector-group widening multiply-add/sub over
    1/2/4 groups (4/8/16 ZA rows), aligned to 4-row boundaries. -/
def smeZaQuadState (kind : SmeZaWideKind) (form : SmeZaDotForm)
    (bits nreg vl wvVal offset zn zm : Nat)
    (sve : SveState) (sme : SmeState) : SmeState :=
  let vectors := vl / 8
  let vstride := vectors / nreg
  if vstride == 0 then sme
  else
    let vec0 := (wvVal + offset) % vstride
    let vecBase := vec0 - (vec0 % 4)
    let rec goR : Nat → Nat → SmeState → SmeState
      | 0, _, acc => acc
      | fuel + 1, r, acc =>
          let rowBase := vecBase + r * vstride
          let (a, b) : ZReg × ZReg :=
            match form with
            | .zzv =>
                (sve.getZ (x ((zn + r) % 32)), sve.getZ (x zm))
            | .zzw =>
                (sve.getZ (x (zn + r)), sve.getZ (x (zm + r)))
          let rec goI : Nat → Nat → SmeState → SmeState
            | 0, _, st => st
            | f + 1, i, st =>
                let row := rowBase + i
                let old := smeGetRow sme row
                let res := smeZaQuadVec kind bits vl i a b old
                goI f (i + 1) (smeSetRow st row res)
          let acc' := goI 4 0 acc
          goR fuel (r + 1) acc'
    goR nreg 0 sme

/-- Indexed 4-way widening multiply-add/sub into one row of a ZA
    quad-vector group. `index` selects one source element per 128-bit segment. -/
def smeZaQuadIdxVec (kind : SmeZaWideKind) (bits vl idx index : Nat)
    (a b old : ZReg) : ZReg :=
  let mask := laneMaskN bits
  let srcBits := bits / 4
  let srcMask := laneMaskN srcBits
  let eltPerSegment := 128 / bits
  let signedA : Bool :=
    match kind with
    | .smlal | .smlsl | .sumlal => true
    | _ => false
  let signedB : Bool :=
    match kind with
    | .smlal | .smlsl | .usmlal => true
    | _ => false
  let isSub : Bool :=
    match kind with
    | .smlsl | .umlsl => true
    | _ => false
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
        let segBase := e - (e % eltPerSegment)
        let s : Nat := 4 * segBase + index
        let k : Nat := 4 * e + idx
        let av := a.getLane srcBits k &&& srcMask
        let bv := b.getLane srcBits s &&& srcMask
        let va : Int :=
          if signedA then laneSignedN av srcBits else (av.toNat : Int)
        let vb : Int :=
          if signedB then laneSignedN bv srcBits else (bv.toNat : Int)
        let oldBits := old.getLane bits e &&& mask
        let prod := va * vb
        let oldInt : Int := (oldBits.toNat : Int)
        let total : Int := if isSub then oldInt - prod else oldInt + prod
        let res := signedLaneToBits total bits &&& mask
        go fuel (e + 1) (acc.setLane bits e res)
  go lanes 0 ZReg.zero

/-- Execute SME2 ZA indexed quad-vector-group widening multiply-add/sub over
    1/2/4 groups (4/8/16 rows) with one indexed source vector Zm. -/
def smeZaQuadIdxState (kind : SmeZaWideKind)
    (bits nreg vl wvVal offset zn zm index : Nat)
    (sve : SveState) (sme : SmeState) : SmeState :=
  let vectors := vl / 8
  let vstride := vectors / nreg
  if vstride == 0 then sme
  else
    let vec0 := (wvVal + offset) % vstride
    let vecBase := vec0 - (vec0 % 4)
    let rec goR : Nat → Nat → SmeState → SmeState
      | 0, _, acc => acc
      | fuel + 1, r, acc =>
          let rowBase := vecBase + r * vstride
          let a := sve.getZ (x (zn + r))
          let b := sve.getZ (x zm)
          let rec goI : Nat → Nat → SmeState → SmeState
            | 0, _, st => st
            | f + 1, i, st =>
                let row := rowBase + i
                let old := smeGetRow sme row
                let res := smeZaQuadIdxVec kind bits vl i index a b old
                goI f (i + 1) (smeSetRow st row res)
          let acc' := goI 4 0 acc
          goR fuel (r + 1) acc'
    goR nreg 0 sme

def smeMultiVecLaneZ (op : SmeMultiVecOp) (bits vl : Nat)
    (zn zm : ZReg) : ZReg :=
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let v := smeMultiVecLane op bits
          (zn.getLane bits i) (zm.getLane bits i)
        go fuel (i + 1) (acc.setLane bits i v)
  go lanes 0 ZReg.zero

/-- Execute an SME2 multi-vector arithmetic op over a 2/4-register group;
    `zzw` selects a matching second vector group instead of one shared Zm. -/
def smeMultiVecState (zzw : Bool) (op : SmeMultiVecOp)
    (bits nreg vl dn zm : Nat) (sve : SveState) : SveState :=
  let rec go : Nat → Nat → SveState → SveState
    | 0, _, acc => acc
    | fuel + 1, r, acc =>
        let a := sve.getZ (x (dn + r))
        let b := sve.getZ (x (if zzw then zm + r else zm))
        let z := smeMultiVecLaneZ op bits vl a b
        go fuel (r + 1) (acc.setZ (x (dn + r)) z)
  go nreg 0 sve

def smeMultiVec3Lane (op : SmeMultiVec3Op) (bits : Nat)
    (a b : UInt64) : UInt64 :=
  let mask := laneMaskN bits
  let av := a &&& mask
  let bv := b &&& mask
  match op with
  | .fmul => (vecFpBinLane (sveVecSizeOfBits bits) .fmul av bv) &&& mask
  | .bfmul => bf16OpLane .fmul av bv &&& mask

def smeMultiVec3LaneZ (op : SmeMultiVec3Op) (bits vl : Nat)
    (zn zm : ZReg) : ZReg :=
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let v := smeMultiVec3Lane op bits
          (zn.getLane bits i) (zm.getLane bits i)
        go fuel (i + 1) (acc.setLane bits i v)
  go lanes 0 ZReg.zero

/-- Execute an SME2p2 multi-vector FP op with distinct destination, first
    source and second source register groups. -/
def smeMultiVec3State (zzw : Bool) (op : SmeMultiVec3Op)
    (bits nreg vl zd zn zm : Nat) (sve : SveState) : SveState :=
  let rec go : Nat → Nat → SveState → SveState
    | 0, _, acc => acc
    | fuel + 1, r, acc =>
        let a := sve.getZ (x (zn + r))
        let b := sve.getZ (x (if zzw then zm + r else zm))
        let z := smeMultiVec3LaneZ op bits vl a b
        go fuel (r + 1) (acc.setZ (x (zd + r)) z)
  go nreg 0 sve

/-- SME2/SME2p1 ZERO (single/double/quad-vector groups). -/
def smeZeroZaGroups (vl nvec ngrp wvVal offset : Nat)
    (sme : SmeState) : SmeState :=
  let vectors := vl / 8
  if nvec == 0 || ngrp == 0 || vectors == 0 then sme
  else
    let vstride := vectors / ngrp
    if vstride == 0 then sme
    else
      let vec0 := (wvVal + offset) % vstride
      let vecBase := vec0 - (vec0 % nvec)
      let rec zeroN : Nat → Nat → SmeState → SmeState
        | 0, _, acc => acc
        | n + 1, row, acc =>
            zeroN n (row + 1) (smeSetRow acc row ZReg.zero)
      let rec go : Nat → Nat → SmeState → SmeState
        | 0, _, acc => acc
        | g + 1, vec, acc =>
            go g (vec + vstride) (zeroN nvec vec acc)
      go ngrp vecBase sme

def smeMovaReadZ (vertical : Bool) (bits vl : Nat) (tile wvVal imm : Nat)
    (pred : PReg) (sme : SmeState) (zd : ZReg) : ZReg :=
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let v := sme.getElem vertical bits vl tile wvVal imm i
          go fuel (i + 1) (acc.setLane bits i v)
        else go fuel (i + 1) acc
  go lanes 0 zd

def smeMovaWrite (vertical : Bool) (bits vl : Nat) (tile wvVal imm : Nat)
    (pred : PReg) (sme : SmeState) (zn : ZReg) : SmeState :=
  let lanes := vl / bits
  let eb := bits / 8
  let rec go : Nat → Nat → SmeState → SmeState
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        if svePredLane pred eb i then
          let v := zn.getLane bits i
          go fuel (i + 1) (acc.setElem vertical bits vl tile wvVal imm i v)
        else go fuel (i + 1) acc
  go lanes 0 sme

/-- Load a 128-bit-element ZA tile slice (LD1Q). Each element occupies two
    consecutive 64-bit ZA row words, matching the little-endian bit layout. -/
def smeLoadZaQ (vertical : Bool) (vl tile wvVal imm : Nat)
    (pred : PReg) (sme : SmeState) (mem : Memory) (addr : UInt64) : SmeState :=
  let lanes := vl / 128
  if lanes == 0 then sme
  else
    let sl := (wvVal + imm) % lanes
    let rec go : Nat → Nat → UInt64 → SmeState → SmeState
      | 0, _, _, acc => acc
      | fuel + 1, i, cur, acc =>
          let rowIdx := if vertical then tile + (i % lanes) * 16 else tile + sl * 16
          let colWord := (if vertical then sl * 16 else i * 16) / 8
          let oldRow := smeGetRow acc rowIdx
          let row :=
            if svePredLane pred 16 i then
              (oldRow.setWord colWord (mem.read64 cur)).setWord
                (colWord + 1) (mem.read64 (cur + 8))
            else
              (oldRow.setWord colWord 0).setWord (colWord + 1) 0
          go fuel (i + 1) (cur + UInt64.ofNat 16)
            (smeSetRow acc rowIdx row)
    go lanes 0 addr sme

/-- Store a 128-bit-element ZA tile slice (ST1Q). -/
def smeStoreZaQ (vertical : Bool) (vl tile wvVal imm : Nat)
    (pred : PReg) (sme : SmeState) (mem : Memory) (addr : UInt64) : Memory :=
  let lanes := vl / 128
  if lanes == 0 then mem
  else
    let sl := (wvVal + imm) % lanes
    let rec go : Nat → Nat → UInt64 → Memory → Memory
      | 0, _, _, acc => acc
      | fuel + 1, i, cur, acc =>
          let rowIdx := if vertical then tile + (i % lanes) * 16 else tile + sl * 16
          let colWord := (if vertical then sl * 16 else i * 16) / 8
          let acc' :=
            if svePredLane pred 16 i then
              let row := smeGetRow sme rowIdx
              let m1 := acc.write64 cur (row.getWord colWord)
              m1.write64 (cur + 8) (row.getWord (colWord + 1))
            else acc
          go fuel (i + 1) (cur + UInt64.ofNat 16) acc'
    go lanes 0 addr mem

def smeLoadZa (vertical : Bool) (bits vl : Nat) (tile wvVal imm : Nat)
    (pred : PReg) (sme : SmeState) (mem : Memory) (addr : UInt64) : SmeState :=
  if bits == 128 then
    smeLoadZaQ vertical vl tile wvVal imm pred sme mem addr
  else
    let lanes := vl / bits
    let ebytes := bits / 8
    let rec go : Nat → Nat → UInt64 → SmeState → SmeState
      | 0, _, _, acc => acc
      | fuel + 1, i, cur, acc =>
          if svePredLane pred ebytes i then
            let v := readLeAux mem cur ebytes 0
            go fuel (i + 1) (cur + UInt64.ofNat ebytes)
              (acc.setElem vertical bits vl tile wvVal imm i v)
          else
            go fuel (i + 1) (cur + UInt64.ofNat ebytes)
              (acc.setElem vertical bits vl tile wvVal imm i 0)
    go lanes 0 addr sme

def smeStoreZa (vertical : Bool) (bits vl : Nat) (tile wvVal imm : Nat)
    (pred : PReg) (sme : SmeState) (mem : Memory) (addr : UInt64) : Memory :=
  if bits == 128 then
    smeStoreZaQ vertical vl tile wvVal imm pred sme mem addr
  else
    let lanes := vl / bits
    let ebytes := bits / 8
    let rec go : Nat → Nat → UInt64 → Memory → Memory
      | 0, _, _, acc => acc
      | fuel + 1, i, cur, acc =>
          if svePredLane pred ebytes i then
            let v := sme.getElem vertical bits vl tile wvVal imm i
            go fuel (i + 1) (cur + UInt64.ofNat ebytes) (writeLeAux acc cur v ebytes 0)
          else go fuel (i + 1) (cur + UInt64.ofNat ebytes) acc
    go lanes 0 addr mem

/-- Load a ZA array vector (SVL/8 bytes) from contiguous memory. -/
def smeArrayLoadState (svl wvVal offset : Nat) (sme : SmeState)
    (mem : Memory) (base : UInt64) : SmeState :=
  let dim := svl / 8
  if dim == 0 then sme
  else
    let vec := (wvVal + offset) % dim
    let addr := base + UInt64.ofNat (offset * dim)
    let rec go : Nat → Nat → ZReg → SmeState
      | 0, _, row => smeSetRow sme vec row
      | n + 1, e, row =>
          let b := readLeAux mem (addr + UInt64.ofNat e) 1 0
          go n (e + 1) (row.setLane 8 e b)
    go dim 0 ZReg.zero

/-- Store a ZA array vector (SVL/8 bytes) to contiguous memory. -/
def smeArrayStoreMem (svl wvVal offset : Nat) (sme : SmeState)
    (mem : Memory) (base : UInt64) : Memory :=
  let dim := svl / 8
  if dim == 0 then mem
  else
    let vec := (wvVal + offset) % dim
    let addr := base + UInt64.ofNat (offset * dim)
    let row := smeGetRow sme vec
    let rec go : Nat → Nat → Memory → Memory
      | 0, _, m => m
      | n + 1, e, m =>
          let v := row.getLane 8 e &&& 0xFF
          go n (e + 1) (writeLeAux m (addr + UInt64.ofNat e) v 1 0)
    go dim 0 mem

def smeMovazZ (vertical : Bool) (bits vl : Nat) (tile wvVal imm : Nat)
    (sme : SmeState) : ZReg :=
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let v := sme.getElem vertical bits vl tile wvVal imm i
        go fuel (i + 1) (acc.setLane bits i v)
  go lanes 0 ZReg.zero

def smeLoadZt0Z (mem : Memory) (addr : UInt64) : ZReg :=
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let v := mem.read64 (addr + UInt64.ofNat (8 * i))
        go fuel (i + 1) (acc.setWord i v)
  go 8 0 ZReg.zero

def smeStoreZt0Mem (zt0 : ZReg) (mem : Memory) (addr : UInt64) : Memory :=
  let rec go : Nat → Nat → Memory → Memory
    | 0, _, acc => acc
    | fuel + 1, i, acc =>
        let v := zt0.getWord i
        go fuel (i + 1) (acc.write64 (addr + UInt64.ofNat (8 * i)) v)
  go 8 0 mem

def smeMovtVectorZ (zt0 z : ZReg) (imm vl : Nat) : ZReg :=
  let tsize := min vl 512
  if tsize == 0 then zt0
  else
    let offset := imm % (512 / tsize)
    let byteBase := offset * (tsize / 8)
    let count := tsize / 8
    let start := if imm == 0 then ZReg.zero else zt0
    let rec go : Nat → Nat → ZReg → ZReg
      | 0, _, acc => acc
      | n + 1, i, acc =>
          go n (i + 1) (acc.setLane 8 (byteBase + i) (z.getLane 8 i))
    go count 0 start

def smeMovtToTable (zt0 : ZReg) (off : Nat) (v : UInt64) : ZReg :=
  zt0.setWord (off % 8) v

def smeMovtFromTable (zt0 : ZReg) (off : Nat) : UInt64 :=
  zt0.getWord (off % 8)

def smeGetTileElem (sme : SmeState) (vl : Nat) (tile r c : Nat) : UInt64 :=
  let row := tile + r * 4
  smeRowGetElem (smeGetRow sme row) 4 (c * 4)

def smeSetTileElem (sme : SmeState) (vl : Nat) (tile r c : Nat) (v : UInt64) : SmeState :=
  let row := tile + r * 4
  let z := smeRowSetElem (smeGetRow sme row) v 4 (c * 4)
  smeSetRow sme row z

def smeAddVecToZa (vertical : Bool) (vl : Nat) (tile : Nat)
    (pred1 pred2 : PReg) (z : ZReg) (sme : SmeState) : SmeState :=
  let lanes := vl / 32
  if lanes == 0 then sme
  else
    let total := lanes * lanes
    let rec go : Nat → Nat → SmeState → SmeState
      | 0, _, acc => acc
      | fuel + 1, idx, acc =>
          let r := idx / lanes
          let c := idx % lanes
          if svePredLane pred1 4 r && svePredLane pred2 4 c then
            let add := if vertical then z.getLane 32 r else z.getLane 32 c
            let old := smeGetTileElem acc vl tile r c
            let nv := (old + add) &&& (0xFFFFFFFF : UInt64)
            go fuel (idx + 1) (smeSetTileElem acc vl tile r c nv)
          else go fuel (idx + 1) acc
    go total 0 sme

def smeMopaSum (signed1 signed2 : Bool) (srcBits k : Nat) (pred1 pred2 : PReg)
    (zn zm : ZReg) (row col : Nat) : Int :=
  let eb := srcBits / 8
  let rec go : Nat → Nat → Int → Int
    | 0, _, acc => acc
    | fuel + 1, kk, acc =>
        let i1 := row * k + kk
        let i2 := col * k + kk
        if svePredLane pred1 eb i1 && svePredLane pred2 eb i2 then
          let a := zn.getLane srcBits i1
          let b := zm.getLane srcBits i2
          let av : Int :=
            if signed1 then laneSignedN a srcBits else ((a &&& laneMaskN srcBits).toNat : Int)
          let bv : Int :=
            if signed2 then laneSignedN b srcBits else ((b &&& laneMaskN srcBits).toNat : Int)
          go fuel (kk + 1) (acc + av * bv)
        else go fuel (kk + 1) acc
  go k 0 0

def smeMopa (signed1 signed2 isSub : Bool) (srcBits bits vl tile : Nat)
    (pred1 pred2 : PReg) (zn zm : ZReg) (sme : SmeState) : SmeState :=
  let lanes := vl / bits
  let k := bits / srcBits
  let mask := laneMaskN bits
  let e := bits / 8
  let getElem (m : SmeState) (r c : Nat) : UInt64 :=
    smeRowGetElem (smeGetRow m (tile + r * e)) e (c * e)
  let setElem (m : SmeState) (r c : Nat) (v : UInt64) : SmeState :=
    let row := tile + r * e
    smeSetRow m row (smeRowSetElem (smeGetRow m row) v e (c * e))
  if lanes == 0 || k == 0 then sme
  else
    let total := lanes * lanes
    let rec go : Nat → Nat → SmeState → SmeState
      | 0, _, acc => acc
      | fuel + 1, idx, acc =>
          let row := idx / lanes
          let col := idx % lanes
          let sum := smeMopaSum signed1 signed2 srcBits k pred1 pred2 zn zm row col
          let old := getElem acc row col &&& mask
          let contrib := UInt64.ofInt sum &&& mask
          let nv := (if isSub then old - contrib else old + contrib) &&& mask
          go fuel (idx + 1) (setElem acc row col nv)
    go total 0 sme

/-- Execute SME2 bitwise XNOR-popcount outer products BMOPA/BMOPS over a
    32-bit ZA tile. -/
def smeBmopa (isSub : Bool) (vl tile : Nat)
    (pred1 pred2 : PReg) (zn zm : ZReg) (sme : SmeState) : SmeState :=
  let lanes := vl / 32
  let getElem (m : SmeState) (r c : Nat) : UInt64 :=
    smeRowGetElem (smeGetRow m (tile + r * 4)) 4 (c * 4)
  let setElem (m : SmeState) (r c : Nat) (v : UInt64) : SmeState :=
    let row := tile + r * 4
    smeSetRow m row (smeRowSetElem (smeGetRow m row) v 4 (c * 4))
  if lanes == 0 then sme
  else
    let total := lanes * lanes
    let rec go : Nat → Nat → SmeState → SmeState
      | 0, _, acc => acc
      | fuel + 1, idx, acc =>
          let row := idx / lanes
          let col := idx % lanes
          if svePredLane pred1 4 row && svePredLane pred2 4 col then
            let e1 := zn.getLane 32 row &&& 0xFFFFFFFF
            let e2 := zm.getLane 32 col &&& 0xFFFFFFFF
            let xnor := (~~~(e1 ^^^ e2)) &&& 0xFFFFFFFF
            let cnt := svePopcountLane xnor 32
            let old := getElem acc row col &&& 0xFFFFFFFF
            let nv := (if isSub then old - cnt else old + cnt) &&& 0xFFFFFFFF
            go fuel (idx + 1) (setElem acc row col nv)
          else go fuel (idx + 1) acc
    go total 0 sme

def smeFpMopa (isSub : Bool) (vl : Nat) (tile : Nat)
    (pred1 pred2 : PReg) (zn zm : ZReg) (sme : SmeState) : SmeState :=
  let lanes := vl / 32
  if lanes == 0 then sme
  else
    let total := lanes * lanes
    let rec go : Nat → Nat → SmeState → SmeState
      | 0, _, acc => acc
      | fuel + 1, idx, acc =>
          let row := idx / lanes
          let col := idx % lanes
          if svePredLane pred1 4 row && svePredLane pred2 4 col then
            let a := zn.getLane 32 row
            let b := zm.getLane 32 col
            let old := smeGetTileElem acc vl tile row col
            let prod := vecFpBinLane .s4 .fmul a b
            let nv := vecFpBinLane .s4 (if isSub then .fsub else .fadd) old prod
            go fuel (idx + 1) (smeSetTileElem acc vl tile row col (nv &&& 0xFFFFFFFF))
          else go fuel (idx + 1) acc
    go total 0 sme

def smeBfMopa (isSub : Bool) (vl : Nat) (tile : Nat)
    (pred1 pred2 : PReg) (zn zm : ZReg) (sme : SmeState) : SmeState :=
  let lanes := vl / 32
  if lanes == 0 then sme
  else
    let total := lanes * lanes
    let rec go : Nat → Nat → SmeState → SmeState
      | 0, _, acc => acc
      | fuel + 1, idx, acc =>
          let row := idx / lanes
          let col := idx % lanes
          let rec sumK : Nat → UInt64 → UInt64
            | 0, sum => sum
            | k + 1, sum =>
                let i1 := row * 2 + k
                let i2 := col * 2 + k
                if svePredLane pred1 2 i1 && svePredLane pred2 2 i2 then
                  let a := (zn.getLane 16 i1) <<< 16
                  let b := (zm.getLane 16 i2) <<< 16
                  let p := vecFpBinLane .s4 .fmul a b
                  sumK k (vecFpBinLane .s4 .fadd sum p)
                else sumK k sum
          let sum := sumK 2 0
          let old := smeGetTileElem acc vl tile row col
          let nv := vecFpBinLane .s4 (if isSub then .fsub else .fadd) old sum
          go fuel (idx + 1) (smeSetTileElem acc vl tile row col (nv &&& 0xFFFFFFFF))
    go total 0 sme

/-- General ZA tile element access for any element byte width. -/
def smeGetTileElemE (sme : SmeState) (esize tile r c : Nat) : UInt64 :=
  let e := esize / 8
  let row := tile + r * e
  smeRowGetElem (smeGetRow sme row) e (c * e)

def smeSetTileElemE (sme : SmeState) (esize tile r c : Nat)
    (v : UInt64) : SmeState :=
  let e := esize / 8
  let row := tile + r * e
  let z := smeRowSetElem (smeGetRow sme row) v e (c * e)
  smeSetRow sme row z

def smeMop4Sum (unsigned1 unsigned2 isSub : Bool) (srcBits k rowIdx colIdx : Nat)
    (a b : ZReg) : Int :=
  let mask := laneMaskN srcBits
  let rec go : Nat → Nat → Int
    | 0, _ => 0
    | n + 1, kk =>
        let x := a.getLane srcBits (k * rowIdx + kk) &&& mask
        let y := b.getLane srcBits (k * colIdx + kk) &&& mask
        let xv : Int :=
          if unsigned1 then (x.toNat : Int) else laneSignedN x srcBits
        let yv : Int :=
          if unsigned2 then (y.toNat : Int) else laneSignedN y srcBits
        let prod := xv * yv
        go n (kk + 1) + (if isSub then -prod else prod)
  go k 0

/-- Execute SME2 MOP4 integer quarter-tile outer products. -/
def smeMop4State (kind : SmeMop4Kind) (bits srcBits nreg mreg vl zn zm da : Nat)
    (sve : SveState) (sme : SmeState) : SmeState :=
  let hvsize := vl / 2
  let dim := hvsize / bits
  if dim == 0 then sme
  else
    let k := bits / srcBits
    let mask := laneMaskN bits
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
    let rec goOut (out fuel : Nat) (acc : SmeState) : SmeState :=
      match fuel with
      | 0 => acc
      | f + 1 =>
          let rowHv := out / 2
          let colHv := out % 2
          let rowBase := rowHv * dim
          let colBase := colHv * dim
          let z1 := sve.getZ (x (zn + (if nreg == 2 then colHv else 0)))
          let z2 := sve.getZ (x (zm + (if mreg == 2 then rowHv else 0)))
          let rec goRow (row fuelR : Nat) (accR : SmeState) : SmeState :=
            match fuelR with
            | 0 => accR
            | fr + 1 =>
                let rowIdx := rowBase + row
                let rec goCol (col fuelC : Nat) (accC : SmeState) : SmeState :=
                  match fuelC with
                  | 0 => accC
                  | fc + 1 =>
                      let colIdx := colBase + col
                      let old := smeGetTileElemE sme bits da rowIdx colIdx
                      let total : Int := (old.toNat : Int) +
                        smeMop4Sum u1 u2 isSub srcBits k rowIdx colIdx z1 z2
                      let res := signedLaneToBits total bits &&& mask
                      goCol (col + 1) fc
                        (smeSetTileElemE accC bits da rowIdx colIdx res)
                goRow (row + 1) fr (goCol 0 dim accR)
          goOut (out + 1) f (goRow 0 dim acc)
    goOut 0 4 sme

def zregBit (z : ZReg) (bit : Nat) : Bool :=
  (((z.getLane 8 (bit / 8)) >>> UInt64.ofNat (bit % 8)) &&& 1) != 0

/-- Select up to two elements from a 4-element control group (8-bit form). -/
def smeStmopaSel8 (ctrl op : ZReg) (rowBase ctrlBase : Nat) :
    UInt64 × UInt64 :=
  let rec go (fuel e k : Nat) (v1 v2 : UInt64) : UInt64 × UInt64 :=
    match fuel with
    | 0 => (v1, v2)
    | f + 1 =>
        if k >= 2 then (v1, v2)
        else if zregBit ctrl (ctrlBase + e) then
          let v := op.getLane 8 (rowBase + e) &&& 0xFF
          if k == 0 then go f (e + 1) 1 v v2
          else go f (e + 1) 2 v1 v
        else go f (e + 1) k v1 v2
  go 4 0 0 0 0

/-- Select up to two elements across r=0/1 and e=0/1 (16-bit form). -/
def smeStmopaSel16 (ctrl opA opB : ZReg) (rowBase ctrlBase : Nat) :
    UInt64 × UInt64 :=
  let rec go (fuel t k : Nat) (v1 v2 : UInt64) : UInt64 × UInt64 :=
    match fuel with
    | 0 => (v1, v2)
    | f + 1 =>
        if k >= 2 then (v1, v2)
        else
          let r := t / 2
          let e := t % 2
          if zregBit ctrl (ctrlBase + t) then
            let op := if r == 0 then opA else opB
            let v := op.getLane 16 (2 * rowBase + e) &&& 0xFFFF
            if k == 0 then go f (t + 1) 1 v v2
            else go f (t + 1) 2 v1 v
          else go f (t + 1) k v1 v2
  go 4 0 0 0 0

def smeStmopaVal (x : UInt64) (bits : Nat) (unsigned : Bool) : Int :=
  let m := laneMaskN bits
  let y := x &&& m
  if unsigned then (y.toNat : Int) else laneSignedN y bits

/-- One 32-bit output cell of 8-bit sparse TMOPA. -/
def smeStmopaCell8 (op1u op2u : Bool) (vl csize index row col : Nat)
    (ctrl op1a op1b op2 : ZReg) (old : UInt64) : UInt64 :=
  let base := index * csize + 8 * col
  let (a0, a1) := smeStmopaSel8 ctrl op1a (4 * row) base
  let (b0, b1) := smeStmopaSel8 ctrl op1b (4 * row) (base + 4)
  let e0 := op2.getLane 8 (4 * col)
  let e1 := op2.getLane 8 (4 * col + 1)
  let e2 := op2.getLane 8 (4 * col + 2)
  let e3 := op2.getLane 8 (4 * col + 3)
  let sum : Int :=
    smeStmopaVal a0 8 op1u * smeStmopaVal e0 8 op2u +
    smeStmopaVal a1 8 op1u * smeStmopaVal e1 8 op2u +
    smeStmopaVal b0 8 op1u * smeStmopaVal e2 8 op2u +
    smeStmopaVal b1 8 op1u * smeStmopaVal e3 8 op2u
  let total : Int := (old.toNat : Int) + sum
  signedLaneToBits total 32 &&& 0xFFFFFFFF

/-- One 32-bit output cell of widening 16-bit sparse TMOPA. -/
def smeStmopaCell16 (op1u op2u : Bool) (vl csize index row col : Nat)
    (ctrl op1a op1b op2 : ZReg) (old : UInt64) : UInt64 :=
  let (a0, a1) := smeStmopaSel16 ctrl op1a op1b row
    (index * csize + 4 * col)
  let e0 := op2.getLane 16 (2 * col)
  let e1 := op2.getLane 16 (2 * col + 1)
  let sum : Int :=
    smeStmopaVal a0 16 op1u * smeStmopaVal e0 16 op2u +
    smeStmopaVal a1 16 op1u * smeStmopaVal e1 16 op2u
  let total : Int := (old.toNat : Int) + sum
  signedLaneToBits total 32 &&& 0xFFFFFFFF

/-- Execute SME2 integer sparse TMOPA over a 32-bit ZA tile. -/
def smeStmopaState (kind : SmeStmopaKind) (srcBits vl zn zm zk index da : Nat)
    (sve : SveState) (sme : SmeState) : SmeState :=
  let dim := vl / 32
  if dim == 0 then sme
  else
    let csize := (vl * 2) / srcBits
    let ctrl := sve.getZ (x zk)
    let op1a := sve.getZ (x zn)
    let op1b := sve.getZ (x (zn + 1))
    let op2 := sve.getZ (x zm)
    let op1u : Bool :=
      match kind with | .utmopa | .ustmopa => true | _ => false
    let op2u : Bool :=
      match kind with | .utmopa | .sutmopa => true | _ => false
    let rec go (idx fuel : Nat) (acc : SmeState) : SmeState :=
      match fuel with
      | 0 => acc
      | f + 1 =>
          let row := idx / dim
          let col := idx % dim
          let old := smeGetTileElemE sme 32 da row col
          let res :=
            if srcBits == 8 then
              smeStmopaCell8 op1u op2u vl csize index row col
                ctrl op1a op1b op2 old
            else
              smeStmopaCell16 op1u op2u vl csize index row col
                ctrl op1a op1b op2 old
          go (idx + 1) f (smeSetTileElemE acc 32 da row col res)
    go 0 (dim * dim) sme

/-- Non-widening floating-point/BF16 sparse TMOPA over a ZA tile with
    1-in-2 control selection and fused multiply-add. -/
def smeTmopFpNonWide (isBf : Bool) (bits vl zn zm zk index da : Nat)
    (sve : SveState) (sme : SmeState) : SmeState :=
  let dim := vl / bits
  let csize := (vl * 2) / bits
  if dim == 0 then sme
  else
    let mask := laneMaskN bits
    let ctrl := sve.getZ (x zk)
    let op1a := sve.getZ (x zn)
    let op1b := sve.getZ (x (zn + 1))
    let op2 := sve.getZ (x zm)
    let rec go (idx fuel : Nat) (acc : SmeState) : SmeState :=
      match fuel with
      | 0 => acc
      | f + 1 =>
          let row := idx / dim
          let col := idx % dim
          let base := index * csize + 2 * col
          let elem1 :=
            if zregBit ctrl base then op1a.getLane bits row &&& mask
            else if zregBit ctrl (base + 1) then op1b.getLane bits row &&& mask
            else 0
          let elem2 := op2.getLane bits col &&& mask
          let old := smeGetTileElemE sme bits da row col &&& mask
          let res :=
            if isBf then bfFmaBits old elem1 elem2 &&& mask
            else fmaBits bits old elem1 elem2 &&& mask
          go (idx + 1) f (smeSetTileElemE acc bits da row col res)
    go 0 (dim * dim) sme

/-- Widening 2-way FP16/BF16 sparse TMOPA to FP32 ZA elements with
    2-in-4 control selection. -/
def smeTmopFpWide (isBf : Bool) (vl zn zm zk index da : Nat)
    (sve : SveState) (sme : SmeState) : SmeState :=
  let dim := vl / 32
  let csize := vl / 8
  if dim == 0 then sme
  else
    let ctrl := sve.getZ (x zk)
    let op1a := sve.getZ (x zn)
    let op1b := sve.getZ (x (zn + 1))
    let op2 := sve.getZ (x zm)
    let rec go (idx fuel : Nat) (acc : SmeState) : SmeState :=
      match fuel with
      | 0 => acc
      | f + 1 =>
          let row := idx / dim
          let col := idx % dim
          let (e0, e1) := smeStmopaSel16 ctrl op1a op1b row
            (index * csize + 4 * col)
          let f0 := op2.getLane 16 (2 * col) &&& 0xFFFF
          let f1 := op2.getLane 16 (2 * col + 1) &&& 0xFFFF
          let old := smeGetTileElemE sme 32 da row col &&& 0xFFFFFFFF
          let res :=
            if isBf then bfDotAdd old e0 e1 f0 f1 &&& 0xFFFFFFFF
            else
              let prod := fpDotF16Lane e0 e1 f0 f1 &&& 0xFFFFFFFF
              vecFpBinLane .s4 .fadd old prod &&& 0xFFFFFFFF
          go (idx + 1) f (smeSetTileElemE acc 32 da row col res)
    go 0 (dim * dim) sme

/-- Execute SME2 floating-point/BF16 sparse TMOP. -/
def smeTmopFpState (kind : SmeTmopFpKind) (vl zn zm zk index da : Nat)
    (sve : SveState) (sme : SmeState) : SmeState :=
  match kind with
  | .ftmopaH => smeTmopFpNonWide false 16 vl zn zm zk index da sve sme
  | .bftmopaH => smeTmopFpNonWide true 16 vl zn zm zk index da sve sme
  | .ftmopaS => smeTmopFpNonWide false 32 vl zn zm zk index da sve sme
  | .ftmopaW => smeTmopFpWide false vl zn zm zk index da sve sme
  | .bftmopaW => smeTmopFpWide true vl zn zm zk index da sve sme

/-- Non-widening FMOP4A/S and BFMOP4A/S quarter-tile outer products. -/
def smeFpMop4NonWide (isBf isSub : Bool) (bits vl nreg mreg zn zm da : Nat)
    (sve : SveState) (sme : SmeState) : SmeState :=
  let hvsize := vl / 2
  let dim := hvsize / bits
  if dim == 0 then sme
  else
    let mask := laneMaskN bits
    let signBit : UInt64 := (1 : UInt64) <<< UInt64.ofNat (bits - 1)
    let rec goOut (out fuel : Nat) (acc : SmeState) : SmeState :=
      match fuel with
      | 0 => acc
      | f + 1 =>
          let rowHv := out / 2
          let colHv := out % 2
          let rowBase := rowHv * dim
          let colBase := colHv * dim
          let op1 := sve.getZ (x (zn + (if nreg == 2 then colHv else 0)))
          let op2 := sve.getZ (x (zm + (if mreg == 2 then rowHv else 0)))
          let rec goRow (row fuelR : Nat) (accR : SmeState) : SmeState :=
            match fuelR with
            | 0 => accR
            | fr + 1 =>
                let rowIdx := rowBase + row
                let rec goCol (col fuelC : Nat) (accC : SmeState) : SmeState :=
                  match fuelC with
                  | 0 => accC
                  | fc + 1 =>
                      let colIdx := colBase + col
                      let elem1 := op1.getLane bits rowIdx &&& mask
                      let elem2 := op2.getLane bits colIdx &&& mask
                      let e1 := if isSub then elem1 ^^^ signBit else elem1
                      let old := smeGetTileElemE sme bits da rowIdx colIdx &&& mask
                      let res :=
                        if isBf then bfFmaBits old e1 elem2 &&& mask
                        else fmaBits bits old e1 elem2 &&& mask
                      goCol (col + 1) fc
                        (smeSetTileElemE accC bits da rowIdx colIdx res)
                goRow (row + 1) fr (goCol 0 dim accR)
          goOut (out + 1) f (goRow 0 dim acc)
    goOut 0 4 sme

/-- Widening 2-way FP16/BF16 FMOP4A/S quarter-tile outer products to FP32. -/
def smeFpMop4Wide (isBf isSub : Bool) (vl nreg mreg zn zm da : Nat)
    (sve : SveState) (sme : SmeState) : SmeState :=
  let hvsize := vl / 2
  let dim := hvsize / 32
  if dim == 0 then sme
  else
    let rec goOut (out fuel : Nat) (acc : SmeState) : SmeState :=
      match fuel with
      | 0 => acc
      | f + 1 =>
          let rowHv := out / 2
          let colHv := out % 2
          let rowBase := rowHv * dim
          let colBase := colHv * dim
          let op1 := sve.getZ (x (zn + (if nreg == 2 then colHv else 0)))
          let op2 := sve.getZ (x (zm + (if mreg == 2 then rowHv else 0)))
          let rec goRow (row fuelR : Nat) (accR : SmeState) : SmeState :=
            match fuelR with
            | 0 => accR
            | fr + 1 =>
                let rowIdx := rowBase + row
                let rec goCol (col fuelC : Nat) (accC : SmeState) : SmeState :=
                  match fuelC with
                  | 0 => accC
                  | fc + 1 =>
                      let colIdx := colBase + col
                      let e0a := op1.getLane 16 (2 * rowIdx) &&& 0xFFFF
                      let e1a := op1.getLane 16 (2 * rowIdx + 1) &&& 0xFFFF
                      let e0 := if isSub then e0a ^^^ (0x8000 : UInt64) else e0a
                      let e1 := if isSub then e1a ^^^ (0x8000 : UInt64) else e1a
                      let f0 := op2.getLane 16 (2 * colIdx) &&& 0xFFFF
                      let f1 := op2.getLane 16 (2 * colIdx + 1) &&& 0xFFFF
                      let old := smeGetTileElemE sme 32 da rowIdx colIdx &&& 0xFFFFFFFF
                      let res :=
                        if isBf then bfDotAdd old e0 e1 f0 f1 &&& 0xFFFFFFFF
                        else
                          let prod := fpDotF16Lane e0 e1 f0 f1 &&& 0xFFFFFFFF
                          vecFpBinLane .s4 .fadd old prod &&& 0xFFFFFFFF
                      goCol (col + 1) fc
                        (smeSetTileElemE accC 32 da rowIdx colIdx res)
                goRow (row + 1) fr (goCol 0 dim accR)
          goOut (out + 1) f (goRow 0 dim acc)
    goOut 0 4 sme

/-- Execute SME2 floating-point/BFloat16 MOP4 quarter-tile outer products. -/
def smeFpMop4State (isBf isSub widening : Bool) (srcBits bits nreg mreg vl
    zn zm da : Nat) (sve : SveState) (sme : SmeState) : SmeState :=
  if widening then
    smeFpMop4Wide isBf isSub vl nreg mreg zn zm da sve sme
  else
    smeFpMop4NonWide isBf isSub bits vl nreg mreg zn zm da sve sme

/-- Execute SME2 FP8 MOP4 quarter-tile outer products with FPMR-selected
    FP8 formats/scaling. -/
def smeFp8Mop4State (bits vl nreg mreg zn zm da : Nat) (fpmr : UInt64)
    (sve : SveState) (sme : SmeState) : SmeState :=
  let hvsize := vl / 2
  let dim := hvsize / bits
  if dim == 0 then sme
  else
    let mask := laneMaskN bits
    let E := bits / 8
    let rec goOut (out fuel : Nat) (acc : SmeState) : SmeState :=
      match fuel with
      | 0 => acc
      | f + 1 =>
          let rowHv := out / 2
          let colHv := out % 2
          let rowBase := rowHv * dim
          let colBase := colHv * dim
          let op1 := sve.getZ (x (zn + (if nreg == 2 then colHv else 0)))
          let op2 := sve.getZ (x (zm + (if mreg == 2 then rowHv else 0)))
          let rec goRow (row fuelR : Nat) (accR : SmeState) : SmeState :=
            match fuelR with
            | 0 => accR
            | fr + 1 =>
                let rowIdx := rowBase + row
                let rec goCol (col fuelC : Nat) (accC : SmeState) : SmeState :=
                  match fuelC with
                  | 0 => accC
                  | fc + 1 =>
                      let colIdx := colBase + col
                      let rowop := op1.getLane bits rowIdx &&& mask
                      let colop := op2.getLane bits colIdx &&& mask
                      let old := smeGetTileElemE sme bits da rowIdx colIdx &&& mask
                      let res := fp8DotAddLane bits E old rowop colop fpmr &&& mask
                      goCol (col + 1) fc
                        (smeSetTileElemE accC bits da rowIdx colIdx res)
                goRow (row + 1) fr (goCol 0 dim accR)
          goOut (out + 1) f (goRow 0 dim acc)
    goOut 0 4 sme

/-- Select up to two FP8 bytes across r=0/1 and e=0/1 (FTMOPA FP8->FP16). -/
def smeFp8TmopSel16 (ctrl opA opB : ZReg) (ctrlBase byteBase : Nat) : UInt64 :=
  let rec go (t k : Nat) (acc : UInt64) : UInt64 :=
    match t with
    | 0 => acc
    | t' + 1 =>
        let idx := 4 - t
        let r := idx / 2
        let e := idx % 2
        if k < 2 && zregBit ctrl (ctrlBase + idx) then
          let op := if r == 0 then opA else opB
          let b := op.getLane 8 (byteBase + e) &&& 0xFF
          go t' (k + 1) (acc ||| (b <<< UInt64.ofNat (8 * k)))
        else go t' k acc
  go 4 0 0

/-- Select up to two FP8 bytes from four positions e=0..3 (FTMOPA FP8->FP32). -/
def smeFp8TmopSel2 (ctrl op : ZReg) (ctrlBase byteBase : Nat) : UInt64 :=
  let rec go (t k : Nat) (acc : UInt64) : UInt64 :=
    match t with
    | 0 => acc
    | t' + 1 =>
        let e := 4 - t
        if k < 2 && zregBit ctrl (ctrlBase + e) then
          let b := op.getLane 8 (byteBase + e) &&& 0xFF
          go t' (k + 1) (acc ||| (b <<< UInt64.ofNat (8 * k)))
        else go t' k acc
  go 4 0 0

/-- Execute SME2 FP8 sparse TMOP (FTMOPA widening FP8->FP16 and 4-way
    FP8->FP32) with FPMR-selected formats/scaling. -/
def smeFp8TmopState (bits vl zn zm zk index da : Nat) (fpmr : UInt64)
    (sve : SveState) (sme : SmeState) : SmeState :=
  let dim := vl / bits
  let csize := vl / 4
  if dim == 0 then sme
  else
    let mask := laneMaskN bits
    let E := bits / 8
    let ctrl := sve.getZ (x zk)
    let op1a := sve.getZ (x zn)
    let op1b := sve.getZ (x (zn + 1))
    let op2 := sve.getZ (x zm)
    let rec go (idx fuel : Nat) (acc : SmeState) : SmeState :=
      match fuel with
      | 0 => acc
      | f + 1 =>
          let row := idx / dim
          let col := idx % dim
          let rowop :=
            if bits == 16 then
              smeFp8TmopSel16 ctrl op1a op1b
                (index * csize + 4 * col) (2 * row)
            else
              let base := index * csize + 8 * col
              let lo := smeFp8TmopSel2 ctrl op1a base (4 * row)
              let hi := smeFp8TmopSel2 ctrl op1b (base + 4) (4 * row)
              lo ||| (hi <<< 16)
          let colop := op2.getLane bits col &&& mask
          let old := smeGetTileElemE sme bits da row col &&& mask
          let res := fp8DotAddLane bits E old rowop colop fpmr &&& mask
          go (idx + 1) f (smeSetTileElemE acc bits da row col res)
    go 0 (dim * dim) sme

/-- Build E packed FP8 bytes from a Z register under per-byte predicates. -/
def smeFp8MopaMaskedBytes (pred : Nat → Bool) (op : ZReg)
    (byteBase E : Nat) : UInt64 :=
  let rec go : Nat → UInt64 → UInt64
    | 0, acc => acc
    | n + 1, acc =>
        let j := n
        let acc' :=
          if pred j then
            let b := op.getLane 8 (byteBase + j) &&& 0xFF
            acc ||| (b <<< UInt64.ofNat (8 * j))
          else acc
        go n acc'
  go E 0

/-- Execute SME2 FP8 outer products FMOPA (widening 2-way FP8->FP16 and
    widening 4-way FP8->FP32) with governing predicates and FPMR controls. -/
def smeFp8MopaState (bits vl tile pg1 pg2 zn zm : Nat) (fpmr : UInt64)
    (sve : SveState) (sme : SmeState) : SmeState :=
  let dim := vl / bits
  if dim == 0 then sme
  else
    let mask := laneMaskN bits
    let E := bits / 8
    let mask1 := sve.getP pg1
    let mask2 := sve.getP pg2
    let op1 := sve.getZ (x zn)
    let op2 := sve.getZ (x zm)
    let rec go (idx fuel : Nat) (acc : SmeState) : SmeState :=
      match fuel with
      | 0 => acc
      | f + 1 =>
          let row := idx / dim
          let col := idx % dim
          let prow : Nat → Bool := fun i => svePredLane mask1 1 (E * row + i)
          let pcol : Nat → Bool := fun i => svePredLane mask2 1 (E * col + i)
          let rec anyActive : Nat → Bool
            | 0 => false
            | n + 1 =>
                if prow n && pcol n then true else anyActive n
          if anyActive E then
            let rowop := smeFp8MopaMaskedBytes prow op1 (E * row) E
            let colop := smeFp8MopaMaskedBytes pcol op2 (E * col) E
            let old := smeGetTileElemE sme bits tile row col &&& mask
            let res := fp8DotAddLane bits E old rowop colop fpmr &&& mask
            go (idx + 1) f (smeSetTileElemE acc bits tile row col res)
          else go (idx + 1) f acc
    go 0 (dim * dim) sme

/-- FVDOT FP8->FP16 vector-row body with one indexed byte pair from Zm. -/
def smeFvdot16Vec (vl r index : Nat) (fpmr : UInt64)
    (a b c old : ZReg) : ZReg :=
  let lanes := vl / 16
  let rec go : Nat → ZReg → ZReg
    | 0, acc => acc
    | fuel + 1, acc =>
        let e := lanes - (fuel + 1)
        let segBase := e - (e % 8)
        let s := segBase + index
        let av := a.getLane 8 (2 * e + r) &&& 0xFF
        let bv := b.getLane 8 (2 * e + r) &&& 0xFF
        let op1 := av ||| (bv <<< 8)
        let op2 := c.getLane 16 s &&& 0xFFFF
        let oldBits := old.getLane 16 e &&& 0xFFFF
        let res := fp8DotAddLane 16 2 oldBits op1 op2 fpmr &&& 0xFFFF
        go fuel (acc.setLane 16 e res)
  go lanes ZReg.zero

/-- FVDOT FP16->FP32 vector-row body with one indexed FP16 pair from Zm. -/
def smeFvdotF16F32Vec (vl r index : Nat) (a b c old : ZReg) : ZReg :=
  let lanes := vl / 32
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
        let s := (e - (e % 4)) + index
        let e1a := a.getLane 16 (2 * e + r) &&& 0xFFFF
        let e1b := b.getLane 16 (2 * e + r) &&& 0xFFFF
        let e2a := c.getLane 16 (2 * s) &&& 0xFFFF
        let e2b := c.getLane 16 (2 * s + 1) &&& 0xFFFF
        let oldBits := old.getLane 32 e &&& 0xFFFFFFFF
        let prod := fpDotF16Lane e1a e1b e2a e2b &&& 0xFFFFFFFF
        let res := vecFpBinLane .s4 .fadd oldBits prod &&& 0xFFFFFFFF
        go fuel (e + 1) (acc.setLane 32 e res)
  go lanes 0 ZReg.zero

/-- FVDOTB/FVDOTT FP8->FP32 vector-row body selecting even/odd halfwords. -/
def smeFvdot32Vec (vl r index odd : Nat) (fpmr : UInt64)
    (a b c old : ZReg) : ZReg :=
  let lanes := vl / 32
  let rec go : Nat → ZReg → ZReg
    | 0, acc => acc
    | fuel + 1, acc =>
        let e := lanes - (fuel + 1)
        let segBase := e - (e % 4)
        let s := 2 * (segBase + index) + odd
        let av := a.getLane 8 (4 * e + r) &&& 0xFF
        let bv := b.getLane 8 (4 * e + r) &&& 0xFF
        let op1 := av ||| (bv <<< 8)
        let op2 := c.getLane 16 s &&& 0xFFFF
        let oldBits := old.getLane 32 e &&& 0xFFFFFFFF
        let res := fp8DotAddLane 32 2 oldBits op1 op2 fpmr &&& 0xFFFFFFFF
        go fuel (acc.setLane 32 e res)
  go lanes ZReg.zero

/-- Execute SME2 FP8 vertical dot products FVDOT/FVDOTB/FVDOTT. -/
def smeFvdotState (kind : SmeFvdotKind) (vl wvVal offset zn zm index : Nat)
    (fpmr : UInt64) (sve : SveState) (sme : SmeState) : SmeState :=
  let vectors := vl / 8
  let nrow :=
    match kind with | .f16 => 2 | .f16f32 => 2 | _ => 4
  let vstride := vectors / nrow
  if vstride == 0 then sme
  else
    let vec0 := (wvVal + offset) % vstride
    let a := sve.getZ (x zn)
    let b := sve.getZ (x (zn + 1))
    let c := sve.getZ (x zm)
    let rec go : Nat → Nat → SmeState → SmeState
      | 0, _, acc => acc
      | fuel + 1, r, acc =>
          let row := vec0 + r * vstride
          let old := smeGetRow sme row
          let res :=
            match kind with
            | .f16 => smeFvdot16Vec vl r index fpmr a b c old
            | .f16f32 => smeFvdotF16F32Vec vl r index a b c old
            | .b32 => smeFvdot32Vec vl r index 0 fpmr a b c old
            | .t32 => smeFvdot32Vec vl r index 1 fpmr a b c old
          go fuel (r + 1) (smeSetRow acc row res)
    go nrow 0 sme

/-- Vertical integer dot-product row body for SVDOT/UVDOT/SUVDOT/USVDOT. -/
def smeVdotIntVec (signedA signedB : Bool) (nrow esize vl r index : Nat)
    (sve : SveState) (zn : Nat) (b old : ZReg) : ZReg :=
  let srcBits := esize / nrow
  let elements := vl / esize
  let stride := 128 / esize
  let dstMask := laneMaskN esize
  let rec go (e fuel : Nat) (acc : ZReg) : ZReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let segBase := e - (e % stride)
        let s := segBase + index
        let oldBits := old.getLane esize e &&& dstMask
        let rec sumI (i fuelI : Nat) (sum : Int) : Int :=
          match fuelI with
          | 0 => sum
          | fi + 1 =>
              let op := sve.getZ (x (zn + i))
              let raw1 := op.getLane srcBits (nrow * e + r)
              let raw2 := b.getLane srcBits (nrow * s + i)
              let v1 : Int :=
                if signedA then laneSignedN raw1 srcBits else (raw1.toNat : Int)
              let v2 : Int :=
                if signedB then laneSignedN raw2 srcBits else (raw2.toNat : Int)
              sumI (i + 1) fi (sum + v1 * v2)
        let total := sumI 0 nrow (oldBits.toNat : Int)
        let res := signedLaneToBits total esize &&& dstMask
        go (e + 1) f (acc.setLane esize e res)
  go 0 elements ZReg.zero

/-- Vertical BFloat16 dot-product row body for BFVDOT. -/
def smeVdotBfVec (vl r index : Nat) (a b c old : ZReg) : ZReg :=
  let elements := vl / 32
  let rec go (e fuel : Nat) (acc : ZReg) : ZReg :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let s := (e - (e % 4)) + index
        let a1 := a.getLane 16 (2 * e + r) &&& 0xFFFF
        let b1 := b.getLane 16 (2 * e + r) &&& 0xFFFF
        let c1 := c.getLane 16 (2 * s) &&& 0xFFFF
        let c2 := c.getLane 16 (2 * s + 1) &&& 0xFFFF
        let oldBits := old.getLane 32 e &&& 0xFFFFFFFF
        let res := bfDotAdd oldBits a1 b1 c1 c2 &&& 0xFFFFFFFF
        go (e + 1) f (acc.setLane 32 e res)
  go 0 elements ZReg.zero

/-- Execute SME2 vertical dot products SVDOT/UVDOT/SUVDOT/USVDOT
    (4-way 8/16-bit and 2-way 16-bit) and BFVDOT over ZA vector rows. -/
def smeVdotState (kind : SmeVdotKind) (vl wvVal offset zn zm index : Nat)
    (sve : SveState) (sme : SmeState) : SmeState :=
  let vectors := vl / 8
  let nrow : Nat :=
    match kind with | .svdot2 | .uvdot2 | .bfvdot => 2 | _ => 4
  let esize : Nat :=
    match kind with | .svdot64 | .uvdot64 => 64 | _ => 32
  let isBf : Bool := match kind with | .bfvdot => true | _ => false
  let signedA : Bool :=
    match kind with
    | .uvdot32 | .usvdot32 | .uvdot64 | .uvdot2 => false
    | _ => true
  let signedB : Bool :=
    match kind with
    | .uvdot32 | .suvdot32 | .uvdot64 | .uvdot2 => false
    | _ => true
  let vstride := vectors / nrow
  if vstride == 0 then sme
  else
    let vec0 := (wvVal + offset) % vstride
    let idxSrc := sve.getZ (x zm)
    let a1 := sve.getZ (x zn)
    let a2 := sve.getZ (x (zn + 1))
    let rec go (r fuel : Nat) (acc : SmeState) : SmeState :=
      match fuel with
      | 0 => acc
      | f + 1 =>
          let row := vec0 + r * vstride
          let old := smeGetRow acc row
          let res :=
            if isBf then smeVdotBfVec vl r index a1 a2 idxSrc old
            else smeVdotIntVec signedA signedB nrow esize vl r index
              sve zn idxSrc old
          go (r + 1) f (smeSetRow acc row res)
    go 0 nrow sme

/-- Execute multi-vector AESEMC/AESDIMC over 2/4 Z registers. -/
def sveAes2State (decrypt : Bool) (nreg vl dn zm index : Nat)
    (sve : SveState) : SveState :=
  let key := sve.getZ (x zm)
  let rec go (r fuel : Nat) (acc : SveState) : SveState :=
    match fuel with
    | 0 => acc
    | f + 1 =>
        let a := sve.getZ (x (dn + r))
        let res := sveAes2Z decrypt vl index a key
        go (r + 1) f (acc.setZ (x (dn + r)) res)
  go 0 nreg sve

/-- FP8-to-FP16 FMLAL non-indexed vector-row body. -/
def smeZaFmlalF8Vec (vl idx : Nat) (fpmr : UInt64)
    (a b old : ZReg) : ZReg :=
  let lanes := vl / 16
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
        let k := 2 * e + idx
        let av := a.getLane 8 k &&& 0xFF
        let bv := b.getLane 8 k &&& 0xFF
        let oldBits := old.getLane 16 e &&& 0xFFFF
        let r := fp8DotAddLane 16 1 oldBits av bv fpmr &&& 0xFFFF
        go fuel (e + 1) (acc.setLane 16 e r)
  go lanes 0 ZReg.zero

/-- FP8-to-FP16 indexed FMLAL vector-row body. -/
def smeZaFmlalF8IdxVec (vl idx index : Nat) (fpmr : UInt64)
    (a b old : ZReg) : ZReg :=
  let lanes := vl / 16
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
        let segBase := e - (e % 8)
        let s := 2 * segBase + index
        let av := a.getLane 8 (2 * e + idx) &&& 0xFF
        let bv := b.getLane 8 s &&& 0xFF
        let oldBits := old.getLane 16 e &&& 0xFFFF
        let r := fp8DotAddLane 16 1 oldBits av bv fpmr &&& 0xFFFF
        go fuel (e + 1) (acc.setLane 16 e r)
  go lanes 0 ZReg.zero

/-- Execute SME2 ZA widening FP8-to-FP16 FMLAL over 1/2/4 ZA
    double-vector groups in zzv form or 2/4 in zzw form. -/
def smeZaFmlalF8State (form : SmeZaDotForm) (nreg vl wvVal offset zn zm : Nat)
    (fpmr : UInt64) (sve : SveState) (sme : SmeState) : SmeState :=
  let vectors := vl / 8
  let vstride := vectors / nreg
  if vstride == 0 then sme
  else
    let vec0 := (wvVal + offset) % vstride
    let vecBase := vec0 - (vec0 % 2)
    let rec goR : Nat → Nat → SmeState → SmeState
      | 0, _, acc => acc
      | fuel + 1, r, acc =>
          let rowBase := vecBase + r * vstride
          let (a, b) : ZReg × ZReg :=
            match form with
            | .zzv =>
                (sve.getZ (x ((zn + r) % 32)), sve.getZ (x zm))
            | .zzw =>
                (sve.getZ (x (zn + r)), sve.getZ (x (zm + r)))
          let rec goI : Nat → Nat → SmeState → SmeState
            | 0, _, st => st
            | f + 1, i, st =>
                let row := rowBase + i
                let old := smeGetRow sme row
                let res := smeZaFmlalF8Vec vl i fpmr a b old
                goI f (i + 1) (smeSetRow st row res)
          goR fuel (r + 1) (goI 2 0 acc)
    goR nreg 0 sme

/-- Execute SME2 ZA indexed FP8-to-FP16 FMLAL over 1/2/4 double-vector
    groups with one indexed byte from Zm per 128-bit segment. -/
def smeZaFmlalF8IdxState (nreg vl wvVal offset zn zm index : Nat)
    (fpmr : UInt64) (sve : SveState) (sme : SmeState) : SmeState :=
  let vectors := vl / 8
  let vstride := vectors / nreg
  if vstride == 0 then sme
  else
    let vec0 := (wvVal + offset) % vstride
    let vecBase := vec0 - (vec0 % 2)
    let rec goR : Nat → Nat → SmeState → SmeState
      | 0, _, acc => acc
      | fuel + 1, r, acc =>
          let rowBase := vecBase + r * vstride
          let a := sve.getZ (x ((zn + r) % 32))
          let b := sve.getZ (x zm)
          let rec goI : Nat → Nat → SmeState → SmeState
            | 0, _, st => st
            | f + 1, i, st =>
                let row := rowBase + i
                let old := smeGetRow sme row
                let res := smeZaFmlalF8IdxVec vl i index fpmr a b old
                goI f (i + 1) (smeSetRow st row res)
          goR fuel (r + 1) (goI 2 0 acc)
    goR nreg 0 sme

def smeBitSlice (z : ZReg) (vl start width : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | fuel + 1, k, acc =>
        let bitPos := (start + k) % vl
        let byteIdx := bitPos / 8
        let bitIn := bitPos % 8
        let bit := ((z.getLane 8 byteIdx >>> UInt64.ofNat bitIn) &&& (1 : UInt64)).toNat
        go fuel (k + 1) (acc ||| (bit <<< k))
  go width 0 0

def smeZt0Elem (zt0 : ZReg) (e off : Nat) : UInt64 :=
  let rec go : Nat → Nat → UInt64
    | 0, _ => 0
    | n + 1, k =>
        let b := zt0.getLane 8 ((off + k) % 64)
        (b <<< UInt64.ofNat (8 * k)) ||| go n (k + 1)
  go e 0

def smeLutiLane (is4 : Bool) (bits vl k j imm : Nat) (zn zt0 : ZReg) : UInt64 :=
  let e := bits / 8
  let lanes := vl / bits
  let width := if is4 then 4 else 2
  let o := k * lanes + j
  let start := imm * 32
  let idxVal := smeBitSlice zn vl ((start + o * width) % vl) width
  let groups :=
    if is4 then max 1 (64 / (16 * e)) else max 1 (64 / (4 * e))
  let group :=
    if is4 then (j / 4) % groups else j % groups
  let perGroup := if is4 then 16 else 4
  let off := (group * perGroup + idxVal) * e
  smeZt0Elem zt0 e (off % 64)

def smeLutiZ (is4 : Bool) (bits vl k imm : Nat) (zn zt0 : ZReg) : ZReg :=
  let lanes := vl / bits
  let rec go : Nat → Nat → ZReg → ZReg
    | 0, _, acc => acc
    | fuel + 1, j, acc =>
        go fuel (j + 1) (acc.setLane bits j (smeLutiLane is4 bits vl k j imm zn zt0))
  go lanes 0 ZReg.zero

def smeLutiApply (is4 : Bool) (bits vl count imm : Nat) (zdBase : Nat)
    (zn : ZReg) (zt0 : ZReg) (sve : SveState) : SveState :=
  let rec go : Nat → Nat → SveState → SveState
    | 0, _, acc => acc
    | fuel + 1, k, acc =>
        let z := smeLutiZ is4 bits vl k imm zn zt0
        go fuel (k + 1) (acc.setZ (x (zdBase + k)) z)
  go count 0 sve

/-- NEON/AdvSIMD MiscOps that require FA64 in Streaming SVE mode. -/
def miscNeedsFa64 : MiscOp → Bool
  | .bitSelect _ _ _ _ => true
  | .dupLane _ _ _ _ => true
  | .fmovVecImm _ _ _ => true
  | .reduce _ _ _ _ => true
  | .addp _ _ _ _ => true
  | .faddp _ _ _ _ => true
  | .ext _ _ _ _ _ => true
  | .readLane _ _ _ _ _ _ => true
  | .insLaneGpr _ _ _ _ => true
  | .insLaneVec _ _ _ _ _ => true
  | .perm _ _ _ _ _ => true
  | .fcvtl _ _ _ => true
  | .fcvtn _ _ _ => true
  | .widenShift _ _ _ _ _ _ => true
  | .vdupGpr _ _ _ => true
  | .vShiftVec _ _ _ _ _ => true
  | .vxtn _ _ _ _ => true
  | .vshll _ _ _ _ => true
  | .vBitwiseQ0 _ _ _ _ => true
  | .satBin _ _ _ _ _ => true
  | .pairwiseLong _ _ _ _ _ _ => true
  | .cnt _ _ _ => true
  | .revBlock _ _ _ _ => true
  | .structSingle _ _ _ _ _ _ _ _ _ => true
  | .structPair _ _ _ _ _ _ => true
  | .structGroup _ _ _ _ _ _ _ => true
  | .structReplicate _ _ _ _ _ _ => true
  | .smeZtOp (.vAesRound _ _ _) => true
  | .smeZtOp (.vAesMix _ _ _) => true
  | .smeZtOp (.vSm4e _ _) => true
  | .smeZtOp (.vSm4ekey _ _ _) => true
  | .smeZtOp (.vPmull _ _ _ _ _) => true
  | .smeZtOp (.vSha1Round _ _ _ _) => true
  | .smeZtOp (.vSha1H _ _) => true
  | .smeZtOp (.vSha1Su0 _ _ _) => true
  | .smeZtOp (.vSha1Su1 _ _) => true
  | .smeZtOp (.vSha256Hash _ _ _ _) => true
  | .smeZtOp (.vSha256Su0 _ _) => true
  | .smeZtOp (.vSha256Su1 _ _ _) => true
  | .smeZtOp (.vSm3Ss1 _ _ _ _) => true
  | .smeZtOp (.vSm3Tt _ _ _ _ _) => true
  | .smeZtOp (.vSm3PartW _ _ _ _) => true
  | .smeZtOp (.vSha512H _ _ _ _) => true
  | .smeZtOp (.vSha512Su0 _ _) => true
  | .smeZtOp (.vSha512Su1 _ _ _) => true
  | .smeZtOp (.vEor3 _ _ _ _) => true
  | .smeZtOp (.vBcax _ _ _ _) => true
  | .smeZtOp (.vRax1 _ _ _) => true
  | .smeZtOp (.vXar _ _ _ _) => true
  | .smeZtOp (.vTbl _ _ _ _ _ _) => true
  | .smeZtOp (.vDotProd _ _ _ _ _ _ _) => true
  | .smeZtOp (.vUsdot _ _ _ _ _ _) => true
  | .smeZtOp (.vSqdmulh _ _ _ _ _ _) => true
  | .smeZtOp (.vSqdmull _ _ _ _ _ _) => true
  | .smeZtOp (.vFmlal _ _ _ _ _ _) => true
  | .smeZtOp (.vMmla _ _ _ _) => true
  | .smeZtOp (.vFcadd _ _ _ _ _ _) => true
  | .smeZtOp (.vFcmla _ _ _ _ _ _) => true
  | .smeZtOp (.vBfDot _ _ _ _ _ _) => true
  | .smeZtOp (.vBfMmla _ _ _) => true
  | .smeZtOp (.vBfCvtScalar _ _) => true
  | .smeZtOp (.vBfCvtN _ _ _) => true
  | .smeZtOp (.vFcmlaIdx _ _ _ _ _ _ _) => true
  | .smeZtOp (.vFpByElem _ _ _ _ _ _ _) => true
  | .smeZtOp (.vFpByElemScalar _ _ _ _ _ _) => true
  | .smeZtOp (.vFpScalarH _ _ _ _ _) => true
  | .smeZtOp (.vFpScalarHCompare _ _ _ _) => true
  | .smeZtOp (.vFpScalarHRint _ _ _) => true
  | .smeZtOp (.vFpScalarHMove _ _) => true
  | .smeZtOp (.vFpScalarHCvt _ _ _) => true
  | .smeZtOp (.vFpScalarHIntCvt _ _ _) => true
  | .smeZtOp (.vFpScalarHRoundCvt _ _ _ _) => true
  | .smeZtOp (.vFjcvtzs _ _) => true
  | .smeZtOp (.vFpScalarHIntRound _ _ _) => true
  | .smeZtOp (.vFpScalarHFmovImm _ _) => true
  | .smeZtOp (.vFpScalarHFcsel _ _ _ _) => true
  | .smeZtOp (.vFpRecpH _ _ _ _ _) => true
  | .smeZtOp (.vFpRecpSD _ _ _ _ _ _) => true
  | .smeZtOp (.vFpPair _ _ _ _ _) => true
  | .smeZtOp (.vFpHWiden _ _ _) => true
  | .smeZtOp (.vFpHNarrow _ _ _) => true
  | .smeZtOp (.vSatNarrow _ _ _ _ _) => true
  | .smeZtOp (.vSatUnary _ _ _ _) => true
  | .smeZtOp (.vAddhn _ _ _ _ _ _ _) => true
  | .smeZtOp (.vAddWide _ _ _ _ _ _ _) => true
  | .smeZtOp (.vMulLong _ _ _ _ _ _ _) => true
  | .smeZtOp (.vAddLong _ _ _ _ _ _ _) => true
  | .smeZtOp (.vAbsDiffLong _ _ _ _ _ _ _) => true
  | .smeZtOp (.vShiftVecRound _ _ _ _ _) => true
  | .smeZtOp (.vIntByElem _ _ _ _ _ _ _) => true
  | .smeZtOp (.vSqdmulhIdx _ _ _ _ _ _ _) => true
  | .smeZtOp (.vAba _ _ _ _ _) => true
  | .smeZtOp (.vShiftSat _ _ _ _ _ _) => true
  | .smeZtOp (.vFpScalarHIntLane _ _ _ _) => true
  | .smeZtOp (.vFpScalarHRecpx _ _) => true
  | .smeZtOp (.vScalarSqdmulh _ _ _ _ _) => true
  | .smeZtOp (.vNarrowShift _ _ _ _ _ _) => true
  | .smeZtOp (.vFpRecpStep _ _ _ _ _ _) => true
  | .smeZtOp (.vFpRecpScalar _ _ _ _ _) => true
  | .smeZtOp (.vFabd _ _ _ _ _) => true
  | .smeZtOp (.vFabdScalar _ _ _ _) => true
  | .smeZtOp (.sveCpaAdd _ _ _ _ _ _) => true
  | .smeZtOp (.sveCpaMul _ _ _ _) => true
  | .smeZtOp (.smeExt (.vCmpZero _ _ _ _)) => true
  | .smeZtOp (.smeExt (.vLdapStl1 _ _ _ _)) => true
  | .smeZtOp (.smeExt (.atomicFp _ _ _ _ _ _ _ _)) => true
  | .smeZtOp (.smeExt (.vFp8Dot _ _ _ _ _ _ _)) => true
  | .smeZtOp (.smeExt (.vFp8Fmmla _ _ _ _)) => true
  | .smeZtOp (.smeExt (.vFp8CvtW _ _ _ _ _)) => true
  | .smeZtOp (.smeExt (.vFp8Narrow16 _ _ _ _)) => true
  | .smeZtOp (.smeExt (.vFp8Narrow32 _ _ _ _)) => true
  | _ => false

/-- Full-A64/NEON instructions requiring FA64 when PSTATE.SM=1. -/
def instrNeedsFa64 : Instr → Bool
  | .vadd16b _ _ _ => true
  | .vsub16b _ _ _ => true
  | .vadd8b _ _ _ => true
  | .vsub8b _ _ _ => true
  | .vadd4s _ _ _ => true
  | .vsub4s _ _ _ => true
  | .vmul4s _ _ _ => true
  | .vadd2d _ _ _ => true
  | .vsub2d _ _ _ => true
  | .addpD _ _ => true
  | .saddw2d _ _ _ => true
  | .saddw2dHigh _ _ _ => true
  | .vdup16b _ _ => true
  | .vdup4s _ _ => true
  | .vzero16b _ => true
  | .vzero2d _ => true
  | .vand16b _ _ _ => true
  | .vbic16b _ _ _ => true
  | .veor _ _ _ => true
  | .vorr _ _ _ => true
  | .vAddSize _ _ _ _ => true
  | .vSubSize _ _ _ _ => true
  | .vMulSize _ _ _ _ => true
  | .vMinMax _ _ _ _ _ => true
  | .vFp (.vFrintWide _ _ _ _ _ _) => true
  | .vFp (.vFcvtXN _ _ _ _) => true
  | .vFp (.vModImm _ _ _ _ _) => true
  | .vFp (.vAddLongReduce _ _ _ _) => true
  | .vFp (.vMinMaxP _ _ _ _ _) => true
  | .vFp (.vHAddSub _ _ _ _ _) => true
  | .vCmp _ _ _ _ _ => true
  | .vMla _ _ _ _ _ => true
  | .vUnary _ _ _ _ => true
  | .vMovi _ _ _ _ => true
  | .vShiftImm _ _ _ _ _ => true
  | .vFp (.misc (.smeZtOp (.vAesRound _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vAesMix _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vSm4e _ _))) => true
  | .vFp (.misc (.smeZtOp (.vSm4ekey _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vPmull _ _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vSha1Round _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vSha1H _ _))) => true
  | .vFp (.misc (.smeZtOp (.vSha1Su0 _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vSha1Su1 _ _))) => true
  | .vFp (.misc (.smeZtOp (.vSha256Hash _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vSha256Su0 _ _))) => true
  | .vFp (.misc (.smeZtOp (.vSha256Su1 _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vSm3Ss1 _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vSm3Tt _ _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vSm3PartW _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vSha512H _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vSha512Su0 _ _))) => true
  | .vFp (.misc (.smeZtOp (.vSha512Su1 _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vEor3 _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vBcax _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vRax1 _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vXar _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vTbl _ _ _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vDotProd _ _ _ _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vUsdot _ _ _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vSqdmulh _ _ _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vSqdmull _ _ _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vFmlal _ _ _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vMmla _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vFcadd _ _ _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vFcmla _ _ _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vBfDot _ _ _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vBfMmla _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vBfCvtScalar _ _))) => true
  | .vFp (.misc (.smeZtOp (.vBfCvtN _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vFcmlaIdx _ _ _ _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vFpByElem _ _ _ _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vFpByElemScalar _ _ _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vFpScalarH _ _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vFpScalarHCompare _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vFpScalarHRint _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vFpScalarHMove _ _))) => true
  | .vFp (.misc (.smeZtOp (.vFpScalarHCvt _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vFpScalarHIntCvt _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vFpScalarHRoundCvt _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vFjcvtzs _ _))) => true
  | .vFp (.misc (.smeZtOp (.vFpScalarHIntRound _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vFpScalarHFmovImm _ _))) => true
  | .vFp (.misc (.smeZtOp (.vFpScalarHFcsel _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vFpRecpH _ _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vFpRecpSD _ _ _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vFpPair _ _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vFpHWiden _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vFpHNarrow _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vSatNarrow _ _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vSatUnary _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vAddhn _ _ _ _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vAddWide _ _ _ _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vMulLong _ _ _ _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vAddLong _ _ _ _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vAbsDiffLong _ _ _ _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vShiftVecRound _ _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vIntByElem _ _ _ _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vSqdmulhIdx _ _ _ _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vAba _ _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vShiftSat _ _ _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vFpScalarHIntLane _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vFpScalarHRecpx _ _))) => true
  | .vFp (.misc (.smeZtOp (.vScalarSqdmulh _ _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vNarrowShift _ _ _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vFpRecpStep _ _ _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vFpRecpScalar _ _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vFabd _ _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.vFabdScalar _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.sveCpaAdd _ _ _ _ _ _))) => true
  | .vFp (.misc (.smeZtOp (.sveCpaMul _ _ _ _))) => true
  | _ => false

/-- SVE/SME MiscOps whose execution depends on CurrentVL. -/
def miscUsesStreamingVl : MiscOp → Bool
  | .svePtrue _ _ _ _ => true
  | .svePfalse _ => true
  | .sveLoadReplicate _ _ _ _ _ => true
  | .sveLoadReplicateExt _ _ _ _ _ _ _ => true
  | .sveLoadReplicateQuad _ _ _ _ _ _ _ => true
  | .sveLoadReplicateOcta _ _ _ _ _ _ _ => true
  | .sveMovGpr _ _ _ => true
  | .sveArith _ _ _ _ _ => true
  | .sveLogic _ _ _ _ => true
  | .sveContig _ _ _ _ _ => true
  | .sveContigMulti _ _ _ _ _ _ _ _ _ => true
  | .sveContigOff _ _ _ _ _ _ => true
  | .sveLoadExtend _ _ _ _ _ _ _ _ _ => true
  | .sveFaultLoad _ _ _ _ _ _ _ _ _ _ => true
  | .sveStoreExtend _ _ _ _ _ _ _ _ => true
  | .sveContigNt _ _ _ _ _ => true
  | .sveContigNtOff _ _ _ _ _ _ => true
  | .sveContigNtScalar _ _ _ _ _ _ => true
  | .svePtest _ _ => true
  | .sveWhile _ _ _ _ _ _ => true
  | .sveIndex _ _ _ _ => true
  | .svePredBin _ _ _ _ _ => true
  | .sveImmArith _ _ _ _ _ => true
  | .sveImmMinMax _ _ _ _ _ => true
  | .sveMovImm _ _ _ _ => true
  | .sveDupM _ _ _ _ => true
  | .sveUnaryInt _ _ _ _ _ => true
  | .sveExtend _ _ _ _ _ _ => true
  | .sveFpUnary _ _ _ _ _ => true
  | .sveFrecpx _ _ _ _ _ => true
  | .sveFscale _ _ _ _ => true
  | .sveBfscale _ _ _ => true
  | .sveTrig _ _ => true
  | .sveFlogb _ _ _ _ => true
  | .svePrefetch _ _ _ _ _ _ _ => true
  | .sveFpRint _ _ _ _ _ => true
  | .sveFpCvt _ _ _ _ _ => true
  | .sveFpCross _ _ _ _ _ => true
  | .sveFpReduce _ _ _ _ _ => true
  | .sveFpAddAcc _ _ _ _ => true
  | .sveIntReduce _ _ _ _ _ _ => true
  | .sveBitReduce _ _ _ _ _ => true
  | .sveLast _ _ _ _ _ => true
  | .sveSetffr => true
  | .sveWrffr _ => true
  | .sveRdffr _ _ _ => true
  | .sveGather _ _ _ _ _ _ _ _ => true
  | .sveMovPredImm _ _ _ _ _ => true
  | .sveMovPredGpr _ _ _ _ => true
  | .svePredLogic _ _ _ _ _ => true
  | .svePredPerm _ _ _ _ _ => true
  | .svePredRev _ _ _ => true
  | .sveBrk _ _ _ _ => true
  | .sveReduceAdd _ _ _ _ _ => true
  | .sveShift _ _ _ _ _ => true
  | .sveVarShift _ _ _ _ _ => true
  | .svePredShift _ _ _ _ _ => true
  | .sveRoundShift _ _ _ _ _ => true
  | .sveShiftAcc _ _ _ _ _ => true
  | .sveShiftInsert _ _ _ _ _ => true
  | .sveRshl _ _ _ _ _ => true
  | .sveQshl _ _ _ _ _ => true
  | .sveQrshl _ _ _ _ _ => true
  | .sveAbd _ _ _ _ _ => true
  | .svePmul _ _ _ => true
  | .sveTbl _ _ _ _ => true
  | .sveTbx _ _ _ _ => true
  | .sveMul _ _ _ _ => true
  | .sveFpBin _ _ _ _ _ => true
  | .sveFpPredBin _ _ _ _ _ => true
  | .sveFpPair _ _ _ _ _ => true
  | .sveCmp _ _ _ _ _ _ => true
  | .sveCmpImm _ _ _ _ _ _ _ => true
  | .sveCmpWide _ _ _ _ _ _ => true
  | .sveDiv _ _ _ _ _ => true
  | .sveDupLane _ _ _ _ => true
  | .sveInsr _ _ _ => true
  | .sveFabd _ _ _ _ => true
  | .sveFmulx _ _ _ _ => true
  | .sveFdivr _ _ _ _ => true
  | .sveMla _ _ _ _ _ _ => true
  | .sveMad _ _ _ _ _ _ => true
  | .sveDot _ _ _ _ => true
  | .sveMatch _ _ _ _ _ => true
  | .sveNarrowShift _ _ _ _ _ _ => true
  | .sveSatNarrowShift _ _ _ _ _ _ _ => true
  | .sveSqshrun _ _ _ _ _ _ => true
  | .sveSqxtn _ _ _ _ _ => true
  | .sveAddhn _ _ _ _ _ _ => true
  | .sveSubhn _ _ _ _ _ _ => true
  | .sveSatAcc _ _ _ _ _ => true
  | .sveSqUnary _ _ _ _ _ => true
  | .sveHadd _ _ _ _ _ _ => true
  | .sveHsub _ _ _ _ _ _ => true
  | .svePair _ _ _ _ _ => true
  | .sveAddLongPair _ _ _ _ _ => true
  | .svePmull _ _ _ _ _ => true
  | .sveAba _ _ _ _ _ => true
  | .sveAbal _ _ _ _ _ _ => true
  | .sveAbdl _ _ _ _ _ _ => true
  | .sveAddSubLong _ _ _ _ _ _ _ => true
  | .sveAddSubLongBT _ _ _ _ _ => true
  | .sveSqdmulh _ _ _ _ _ => true
  | .sveSqrdml _ _ _ _ _ => true
  | .sveMlal _ _ _ _ _ _ _ => true
  | .sveMull _ _ _ _ _ _ => true
  | .sveSqdmlal _ _ _ _ _ _ => true
  | .sveSqdmull _ _ _ _ _ => true
  | .sveMulh _ _ _ _ _ => true
  | .sveExt _ _ _ => true
  | .sveEor3 _ _ _ => true
  | .sveBitwise _ _ _ _ => true
  | .sveEorBT _ _ _ _ _ => true
  | .sveXar _ _ _ _ => true
  | .sveHistcnt _ _ _ _ _ => true
  | .sveHistseg _ _ _ => true
  | .sveCompact _ _ _ _ => true
  | .sveSplice _ _ _ _ => true
  | .sveClast _ _ _ _ _ => true
  | .sveIncDecP _ _ _ _ => true
  | .sveIncDecPSat _ _ _ _ _ => true
  | .sveIncDecPVecSat _ _ _ _ _ => true
  | .sveFexpa _ _ _ => true
  | .sveAesRound _ _ _ => true
  | .sveAesMix _ _ => true
  | .sveSm4e _ _ => true
  | .sveSm4ekey _ _ _ => true
  | .sveRax1 _ _ _ => true
  | .sveMmla _ _ _ _ => true
  | .sveFmmla _ _ _ _ => true
  | .sveBitperm _ _ _ _ _ => true
  | .sveComplexAdd _ _ _ _ _ => true
  | .sveAdcl _ _ _ _ _ _ => true
  | .sveFpDupImm _ _ _ _ _ => true
  | .sveFcadd _ _ _ _ _ => true
  | .sveFpWideningFma _ _ _ _ _ => true
  | .sveFpWideningFms _ _ _ _ _ => true
  | .sveBfDot _ _ _ _ => true
  | .sveBfMmla _ _ _ => true
  | .sveBfCvt _ _ _ _ => true
  | .sveFpCvtNt _ _ _ _ => true
  | .sveFpCvtLt _ _ _ _ => true
  | .sveFpCvtX _ _ _ => true
  | .sveComplexMla _ _ _ _ _ _ => true
  | .sveFcmla _ _ _ _ _ _ => true
  | .sveMovprfx _ _ _ _ _ => true
  | .sveMovprfxUnpred _ _ => true
  | .svePerm _ _ _ _ _ => true
  | .sveRev _ _ _ => true
  | .sveSel _ => true
  | .svePredCount _ => true
  | .sveRdvl _ _ => true
  | .sveAddvl _ _ _ => true
  | .sveSatArith _ _ _ _ _ => true
  | .sveUnpk _ _ _ _ _ => true
  | .sveContigScalar _ _ _ _ _ _ => true
  | .sveFpFma _ _ _ _ _ _ => true
  | .sveFpCmp _ _ _ _ _ _ => true
  | .sveFpCmpZero _ _ _ _ _ => true
  | .sveCount _ _ _ _ _ _ => true
  | .smeMova _ _ _ _ _ _ _ _ => true
  | .smeZaMem _ _ _ _ _ _ _ _ _ => true
  | .smeMovaz _ _ _ _ _ _ => true
  | .smeZtOp (.mteAddSubG _ _ _ _ _) => false
  | .smeZtOp (.mteIrg _ _ _) => false
  | .smeZtOp (.mteGmi _ _ _) => false
  | .smeZtOp (.mteSubp _ _ _ _) => false
  | .smeZtOp (.mteMem _ _ _ _ _ _) => false
  | .smeZtOp (.mteStgp _ _ _ _ _ _) => false
  | .smeZtOp (.cpaAdd _ _ _ _) => false
  | .smeZtOp (.cpaMul _ _ _ _ _) => false
  | .smeZtOp (.msrTcoImm _) => false
  | .smeZtOp (.msrPstateImm _ _) => false
  | .smeZtOp (.condFlag _) => false
  | .smeZtOp (.atOp _ _) => false
  | .smeZtOp (.prefetchImm _ _ _) => false
  | .smeZtOp (.prefetchUnscaled _ _ _) => false
  | .smeZtOp (.prefetchReg _ _ _ _ _) => false
  | .smeZtOp (.prefetchLiteral _ _) => false
  | .smeZtOp (.ldrLiteralFp _ _ _) => false
  | .smeZtOp (.ldrLiteralSw _ _) => false
  | .smeZtOp (.unprivMem _ _ _ _ _ _ _ _ _ _) => false
  | .smeZtOp (.mops _ _ _ _ _ _) => false
  | .smeZtOp (.casp _ _ _ _ _ _) => false
  | .smeZtOp (.ldxp _ _ _ _ _) => false
  | .smeZtOp (.stxp _ _ _ _ _ _) => false
  | .smeZtOp (.lse128Op _ _ _ _ _ _) => false
  | .smeZtOp (.ldapr _ _ _) => false
  | .smeZtOp (.ldapur _ _ _ _ _ _) => false
  | .smeZtOp (.stlur _ _ _ _) => false
  | .smeZtOp (.ld64b _ _) => false
  | .smeZtOp (.st64b _ _) => false
  | .smeZtOp (.st64bv _ _ _) => false
  | .smeZtOp (.st64bv0 _ _ _) => false
  | .smeZtOp (.rcw _ _ _ _ _ _ _ _ _) => false
  | .smeZtOp (.rmif _ _ _) => false
  | .smeZtOp (.setf _ _) => false
  | .smeZtOp (.ldiapp _ _ _ _ _) => false
  | .smeZtOp (.stilp _ _ _ _ _) => false
  | .smeZtOp (.unprivAtomicOp _ _ _ _ _ _ _) => false
  | .smeZtOp (.unprivCas _ _ _ _ _ _) => false
  | .smeZtOp (.unprivExclLoad _ _ _) => false
  | .smeZtOp (.unprivExclLoadPlain _ _ _) => false
  | .smeZtOp (.unprivExclStore _ _ _ _ _) => false
  | .smeZtOp (.unprivPair _ _ _ _ _ _) => false
  | .smeZtOp (.cmpBrImm _ _ _ _ _) => false
  | .smeZtOp (.cmpBrReg _ _ _ _ _) => false
  | .smeZtOp (.cmpBrSmall _ _ _ _ _) => false
  | .smeZtOp (.tlbip _ _ _ _) => false
  | .smeZtOp (.tlbipOp _ _ _ _) => false
  | .smeZtOp (.trcit _) => false
  | .smeZtOp (.bfm _ _ _ _) => false
  | .smeZtOp (.bfmW _ _ _ _) => false
  | .smeZtOp (.fnmul _ _ _ _) => true
  | .smeZtOp (.vFp8Fmlall _ _ _ _ _ _) => true
  | .smeZtOp (.vUnsignedEstimate _ _ _ _) => true
  | .smeZtOp (.svePredBreak _ _ _ _ _) => true
  | .smeZtOp (.svePredLogicSetFlags _ _ _ _ _) => true
  | .smeZtOp (.addPl _ _ _) => true
  | .smeZtOp (.svePtrues _ _ _) => true
  | .smeZtOp (.sveCnot _ _ _ _ _) => true
  | .smeZtOp (.svePredUnpk _ _ _) => true
  | .smeZtOp (.sveRdffrs _ _) => true
  | .smeZtOp (.sveLastp _ _ _ _) => true
  | .smeZtOp (.sveFpPredImm _ _ _ _ _) => true
  | .smeZtOp (.sveFpSubr _ _ _ _) => true
  | .smeZtOp (.sveVarShiftRev _ _ _ _ _) => true
  | .smeZtOp (.sveDivRev _ _ _ _ _) => true
  | .smeZtOp (.sveAsrd _ _ _ _) => true
  | .smeZtOp (.sveCmlaIdx _ _ _ _ _ _) => true
  | .smeZtOp (.sveSqrdcmlaIdx _ _ _ _ _ _) => true
  | .smeZtOp (.sveRshlRev _ _ _ _ _) => true
  | .smeZtOp (.sveQshlRev _ _ _ _ _) => true
  | .smeZtOp (.sveQrshlRev _ _ _ _ _) => true
  | .smeZtOp (.sveRevWithin _ _ _ _ _ _) => true
  | .smeZtOp (.sveShiftLong _ _ _ _ _ _) => true
  | .smeZtOp (.sveFpCvtXnt _ _ _ _) => true
  | .smeZtOp (.sveSqdmLongBT _ _ _ _ _) => true
  | .smeZtOp (.sveSatIncDecScalar _ _ _ _ _ _ _) => true
  | .smeZtOp (.sveSatIncDecVec _ _ _ _ _ _) => true
  | .smeZtOp (.svePredSubr _ _ _ _) => true
  | .smeZtOp (.sveImmSubr _ _ _ _) => true
  | .smeZtOp (.sveSatSubr _ _ _ _ _) => true
  | .smeZtOp (.sveFirstp _ _ _ _) => true
  | .smeZtOp (.smeExt (.udf _)) => false
  | .smeZtOp (.smeExt (.dcps _ _)) => false
  | .smeZtOp (.smeExt (.drps)) => false
  | .smeZtOp (.smeExt (.apas _)) => false
  | .smeZtOp (.smeExt _) => true
  | .smeZtOp (.sveCdot _ _ _ _ _) => true
  | .smeZtOp (.sveCdotIdx _ _ _ _ _ _) => true
  | .smeZtOp _ => true
  | .smeAddZa _ _ _ _ _ => true
  | .smeMopa _ _ _ _ _ _ _ _ _ _ => true
  | .smeFpMopa _ _ _ _ _ _ => true
  | .smeBfMopa _ _ _ _ _ _ => true
  | .smeLuti _ _ _ _ _ _ => true
  | _ => false

def instrUsesStreamingVl : Instr → Bool
  | .vFp (.misc op) => miscUsesStreamingVl op
  | _ => false

/-- SME instructions that depend on the streaming SVL even when PSTATE.SM=0. -/
def miscUsesStreamingSvl : MiscOp → Bool
  | .smeZtOp (.rdSvl _ _) | .smeZtOp (.addSvl _ _ _)
  | .smeZtOp (.addSpl _ _ _) | .smeZtOp (.arrayMem _ _ _ _) => true
  | _ => false

def instrUsesStreamingSvl : Instr → Bool
  | .vFp (.misc op) => miscUsesStreamingSvl op
  | _ => false

def restoreOutcomeVl (vl : Nat) : Outcome → Outcome
  | .running s => .running { s with sve := { s.sve with vl := vl } }
  | .halted c => .halted c
  | .fault r => .fault r
  | .svc s imm => .svc { s with sve := { s.sve with vl := vl } } imm
  | .hvc s imm => .hvc { s with sve := { s.sve with vl := vl } } imm
  | .smc s imm => .smc { s with sve := { s.sve with vl := vl } } imm
  | .eret s => .eret { s with sve := { s.sve with vl := vl } }
  | .eretPac s keyB =>
      .eretPac { s with sve := { s.sve with vl := vl } } keyB
  | .pacFail s syndrome => .pacFail { s with sve := { s.sve with vl := vl } } syndrome
  | .sysRead s rd id => .sysRead { s with sve := { s.sve with vl := vl } } rd id
  | .sysWrite s id rn => .sysWrite { s with sve := { s.sve with vl := vl } } id rn
  | .sysRead128 s rd id =>
      .sysRead128 { s with sve := { s.sve with vl := vl } } rd id
  | .sysWrite128 s id rn =>
      .sysWrite128 { s with sve := { s.sve with vl := vl } } id rn
  | .tlbi s isVa isInner rt =>
      .tlbi { s with sve := { s.sve with vl := vl } } isVa isInner rt
  | .tlbiOp s op2 isInner rt =>
      .tlbiOp { s with sve := { s.sve with vl := vl } } op2 isInner rt
  | .tlbip s isVa isInner rt rt2 =>
      .tlbip { s with sve := { s.sve with vl := vl } } isVa isInner rt rt2
  | .tlbipOp s op2 isInner rt rt2 =>
      .tlbipOp { s with sve := { s.sve with vl := vl } } op2 isInner rt rt2
  | .dcZva s rt => .dcZva { s with sve := { s.sve with vl := vl } } rt
  | .dcSetWay s op rt => .dcSetWay { s with sve := { s.sve with vl := vl } } op rt
  | .atOp s op rt => .atOp { s with sve := { s.sve with vl := vl } } op rt
  | .wait s kind timeout =>
      .wait { s with sve := { s.sve with vl := vl } } kind timeout
  | .gcs s op => .gcs { s with sve := { s.sve with vl := vl } } op
  | .rcw s op is128 soft acquire release rs rt rt2 rn =>
      .rcw { s with sve := { s.sve with vl := vl } }
        op is128 soft acquire release rs rt rt2 rn

/-- BTypeNext for an indirect BR/BRAA-family instruction. -/
def btiBrNextBType (s : State) (rn : Reg) : UInt32 :=
  if rn.val == 16 || rn.val == 17 then 1
  else if s.inGuardedPage then 3 else 1

def execCore (s : State) (i : Instr) : Outcome :=
  let next := { s with pc := s.pc + 4, btype := 0 }
  match i with
  | .nop => .running next
  | .movz rd imm hw =>
      let shift := ((hw &&& 3).toNat) * 16
      let v := lsl64 ((imm &&& 0xFFFF).toUInt64) shift
      .running (next.setReg rd v)
  | .movk rd imm hw =>
      let shift := ((hw &&& 3).toNat) * 16
      let old := s.getReg rd
      let mask := ~~~(lsl64 (0xFFFF : UInt64) shift)
      let v := (old &&& mask) ||| lsl64 ((imm &&& 0xFFFF).toUInt64) shift
      .running (next.setReg rd v)
  | .movn rd imm hw =>
      let shift := ((hw &&& 3).toNat) * 16
      let v := ~~~(lsl64 ((imm &&& 0xFFFF).toUInt64) shift)
      .running (next.setReg rd v)
  | .movzW rd imm hw =>
      let shift := ((hw &&& 1).toNat) * 16
      let v := (lsl64 ((imm &&& 0xFFFF).toUInt64) shift) &&& 0xFFFFFFFF
      .running (next.setReg rd v)
  | .movkW rd imm hw =>
      let shift := ((hw &&& 1).toNat) * 16
      let old := s.getReg rd &&& 0xFFFFFFFF
      let mask := (~~~(lsl64 (0xFFFF : UInt64) shift)) &&& 0xFFFFFFFF
      let v := (old &&& mask) ||| lsl64 ((imm &&& 0xFFFF).toUInt64) shift
      .running (next.setReg rd (v &&& 0xFFFFFFFF))
  | .movnW rd imm hw =>
      let shift := ((hw &&& 1).toNat) * 16
      let v := ~~~(lsl64 ((imm &&& 0xFFFF).toUInt64) shift) &&& 0xFFFFFFFF
      .running (next.setReg rd v)
  | .adr rd imm21 =>
      let target := s.pc + UInt64.ofInt (sextBits imm21 21)
      .running (next.setReg rd target)
  | .adrp rd imm21 =>
      let base := s.pc &&& ~~~(0xFFF : UInt64)
      let target := base + UInt64.ofInt (sextBits imm21 21 * 4096)
      .running (next.setReg rd target)
  | .addWImm rd rn imm shift12 =>
      let imm12 := (imm &&& 0xFFF).toNat
      let op := if shift12 then lsl64 (UInt64.ofNat imm12) 12 else UInt64.ofNat imm12
      let a := (s.getReg rn true).toUInt32
      let b := op.toUInt32
      let r := a + b
      .running (next.setReg rd r.toUInt64 true)
  | .addsWImm rd rn imm shift12 =>
      let imm12 := (imm &&& 0xFFF).toNat
      let op := if shift12 then lsl64 (UInt64.ofNat imm12) 12 else UInt64.ofNat imm12
      let a := (s.getReg rn true).toUInt32
      let b := op.toUInt32
      .running ((next.setReg rd (a + b).toUInt64).setFlags (flagsAdd32 a b))
  | .subWImm rd rn imm shift12 =>
      let imm12 := (imm &&& 0xFFF).toNat
      let op := if shift12 then lsl64 (UInt64.ofNat imm12) 12 else UInt64.ofNat imm12
      let a := (s.getReg rn true).toUInt32
      let b := op.toUInt32
      .running (next.setReg rd (a - b).toUInt64 true)
  | .subsWImm rd rn imm shift12 =>
      let imm12 := (imm &&& 0xFFF).toNat
      let op := if shift12 then lsl64 (UInt64.ofNat imm12) 12 else UInt64.ofNat imm12
      let a := (s.getReg rn true).toUInt32
      let b := op.toUInt32
      .running ((next.setReg rd (a - b).toUInt64).setFlags (flagsSub32 a b))
  | .cmpWImm rn imm shift12 =>
      let imm12 := (imm &&& 0xFFF).toNat
      let op := if shift12 then lsl64 (UInt64.ofNat imm12) 12 else UInt64.ofNat imm12
      let a := (s.getReg rn true).toUInt32
      let b := op.toUInt32
      .running (next.setFlags (flagsSub32 a b))
  | .addImm rd rn imm shift12 =>
      let imm12 := (imm &&& 0xFFF).toNat
      let op := if shift12 then lsl64 (UInt64.ofNat imm12) 12 else UInt64.ofNat imm12
      let a := s.getReg rn true
      .running (next.setReg rd (a + op) true)
  | .addsImm rd rn imm shift12 =>
      let imm12 := (imm &&& 0xFFF).toNat
      let op := if shift12 then lsl64 (UInt64.ofNat imm12) 12 else UInt64.ofNat imm12
      let a := s.getReg rn true
      .running ((next.setReg rd (a + op)).setFlags (Flags.ofAdd a op))
  | .subImm rd rn imm shift12 =>
      let imm12 := (imm &&& 0xFFF).toNat
      let op := if shift12 then lsl64 (UInt64.ofNat imm12) 12 else UInt64.ofNat imm12
      let a := s.getReg rn true
      .running (next.setReg rd (a - op) true)
  | .subsImm rd rn imm shift12 =>
      let imm12 := (imm &&& 0xFFF).toNat
      let op := if shift12 then lsl64 (UInt64.ofNat imm12) 12 else UInt64.ofNat imm12
      let a := s.getReg rn true
      .running ((next.setReg rd (a - op)).setFlags (Flags.ofSub a op))
  | .cmpImm rn imm shift12 =>
      let imm12 := (imm &&& 0xFFF).toNat
      let op := if shift12 then lsl64 (UInt64.ofNat imm12) 12 else UInt64.ofNat imm12
      let a := s.getReg rn true
      .running (next.setFlags (Flags.ofSub a op))
  | .addWReg rd rn rm shift =>
      let a := (s.getReg rn).toUInt32
      let b := shiftValue32 (packedShiftKind shift) (s.getReg rm) (packedShiftAmount shift)
      .running (next.setReg rd (a + b).toUInt64)
  | .addsWReg rd rn rm shift =>
      let a := (s.getReg rn).toUInt32
      let b := shiftValue32 (packedShiftKind shift) (s.getReg rm) (packedShiftAmount shift)
      .running ((next.setReg rd (a + b).toUInt64).setFlags (flagsAdd32 a b))
  | .subWReg rd rn rm shift =>
      let a := (s.getReg rn).toUInt32
      let b := shiftValue32 (packedShiftKind shift) (s.getReg rm) (packedShiftAmount shift)
      .running (next.setReg rd (a - b).toUInt64)
  | .subsWReg rd rn rm shift =>
      let a := (s.getReg rn).toUInt32
      let b := shiftValue32 (packedShiftKind shift) (s.getReg rm) (packedShiftAmount shift)
      .running ((next.setReg rd (a - b).toUInt64).setFlags (flagsSub32 a b))
  | .cmpWReg rn rm shift =>
      let a := (s.getReg rn).toUInt32
      let b := shiftValue32 (packedShiftKind shift) (s.getReg rm) (packedShiftAmount shift)
      .running (next.setFlags (flagsSub32 a b))
  | .addReg rd rn rm shift =>
      let a := s.getReg rn
      let b := shiftValue (packedShiftKind shift) (s.getReg rm) (packedShiftAmount shift)
      .running (next.setReg rd (a + b))
  | .addsReg rd rn rm shift =>
      let a := s.getReg rn
      let b := shiftValue (packedShiftKind shift) (s.getReg rm) (packedShiftAmount shift)
      .running ((next.setReg rd (a + b)).setFlags (Flags.ofAdd a b))
  | .subReg rd rn rm shift =>
      let a := s.getReg rn
      let b := shiftValue (packedShiftKind shift) (s.getReg rm) (packedShiftAmount shift)
      .running (next.setReg rd (a - b))
  | .subsReg rd rn rm shift =>
      let a := s.getReg rn
      let b := shiftValue (packedShiftKind shift) (s.getReg rm) (packedShiftAmount shift)
      .running ((next.setReg rd (a - b)).setFlags (Flags.ofSub a b))
  | .cmpReg rn rm shift =>
      let a := s.getReg rn
      let b := shiftValue (packedShiftKind shift) (s.getReg rm) (packedShiftAmount shift)
      .running (next.setFlags (Flags.ofSub a b))
  | .movReg rd rm =>
      .running (next.setReg rd (s.getReg rm))
  | .movWReg rd rm =>
      .running (next.setReg rd (s.getReg rm).toUInt32.toUInt64)
  | .andWReg rd rn rm kind amount =>
      let a := (s.getReg rn).toUInt32
      let b := shiftValue32 kind (s.getReg rm) amount.toNat
      .running (next.setReg rd (a &&& b).toUInt64)
  | .orrWReg rd rn rm kind amount =>
      let a := (s.getReg rn).toUInt32
      let b := shiftValue32 kind (s.getReg rm) amount.toNat
      .running (next.setReg rd (a ||| b).toUInt64)
  | .eorWReg rd rn rm kind amount =>
      let a := (s.getReg rn).toUInt32
      let b := shiftValue32 kind (s.getReg rm) amount.toNat
      .running (next.setReg rd (a ^^^ b).toUInt64)
  | .bicWReg rd rn rm kind amount =>
      let a := (s.getReg rn).toUInt32
      let b := shiftValue32 kind (s.getReg rm) amount.toNat
      .running (next.setReg rd (a &&& ~~~b).toUInt64)
  | .ornWReg rd rn rm kind amount =>
      let a := (s.getReg rn).toUInt32
      let b := shiftValue32 kind (s.getReg rm) amount.toNat
      .running (next.setReg rd (a ||| ~~~b).toUInt64)
  | .eonWReg rd rn rm kind amount =>
      let a := (s.getReg rn).toUInt32
      let b := shiftValue32 kind (s.getReg rm) amount.toNat
      .running (next.setReg rd (a ^^^ ~~~b).toUInt64)
  | .bicsWReg rd rn rm kind amount =>
      let a := (s.getReg rn).toUInt32
      let b := shiftValue32 kind (s.getReg rm) amount.toNat
      let r := a &&& ~~~b
      let f : Flags := { n := (r >>> 31) != 0, z := r == 0, c := false, v := false }
      .running ((next.setReg rd r.toUInt64).setFlags f)
  | .andsWReg rd rn rm kind amount =>
      let a := (s.getReg rn).toUInt32
      let b := shiftValue32 kind (s.getReg rm) amount.toNat
      let r := a &&& b
      let f : Flags := { n := (r >>> 31) != 0, z := r == 0, c := false, v := false }
      .running ((next.setReg rd r.toUInt64).setFlags f)
  | .andReg rd rn rm kind amount =>
      let a := s.getReg rn
      let b := shiftValue kind (s.getReg rm) amount.toNat
      .running (next.setReg rd (a &&& b))
  | .bicReg rd rn rm kind amount =>
      let a := s.getReg rn
      let b := shiftValue kind (s.getReg rm) amount.toNat
      .running (next.setReg rd (a &&& ~~~b))
  | .orrReg rd rn rm kind amount =>
      let a := s.getReg rn
      let b := shiftValue kind (s.getReg rm) amount.toNat
      .running (next.setReg rd (a ||| b))
  | .ornReg rd rn rm kind amount =>
      let a := s.getReg rn
      let b := shiftValue kind (s.getReg rm) amount.toNat
      .running (next.setReg rd (a ||| ~~~b))
  | .eorReg rd rn rm kind amount =>
      let a := s.getReg rn
      let b := shiftValue kind (s.getReg rm) amount.toNat
      .running (next.setReg rd (a ^^^ b))
  | .eonReg rd rn rm kind amount =>
      let a := s.getReg rn
      let b := shiftValue kind (s.getReg rm) amount.toNat
      .running (next.setReg rd (a ^^^ ~~~b))
  | .andsReg rd rn rm kind amount =>
      let a := s.getReg rn
      let b := shiftValue kind (s.getReg rm) amount.toNat
      let r := a &&& b
      let f : Flags :=
        { n := (r >>> 63) != 0, z := r == 0, c := false, v := false }
      .running ((next.setReg rd r).setFlags f)
  | .bicsReg rd rn rm kind amount =>
      let a := s.getReg rn
      let b := shiftValue kind (s.getReg rm) amount.toNat
      let r := a &&& ~~~b
      let f : Flags :=
        { n := (r >>> 63) != 0, z := r == 0, c := false, v := false }
      .running ((next.setReg rd r).setFlags f)
  | .madd rd rn rm ra =>
      let prod := s.getReg rn * s.getReg rm
      let acc := s.getReg ra
      .running (next.setReg rd (acc + prod))
  | .msub rd rn rm ra =>
      let prod := s.getReg rn * s.getReg rm
      let acc := s.getReg ra
      .running (next.setReg rd (acc - prod))
  | .madd32 rd rn rm ra =>
      let a := (s.getReg rn).toUInt32.toUInt64
      let b := (s.getReg rm).toUInt32.toUInt64
      let c := (s.getReg ra).toUInt32.toUInt64
      .running (next.setReg rd ((c + a * b) &&& 0xFFFFFFFF))
  | .msub32 rd rn rm ra =>
      let a := (s.getReg rn).toUInt32.toUInt64
      let b := (s.getReg rm).toUInt32.toUInt64
      let c := (s.getReg ra).toUInt32.toUInt64
      .running (next.setReg rd ((c - a * b) &&& 0xFFFFFFFF))
  | .umulh rd rn rm =>
      .running (next.setReg rd (umulh64 (s.getReg rn) (s.getReg rm)))
  | .smulh rd rn rm =>
      .running (next.setReg rd (smulh64 (s.getReg rn) (s.getReg rm)))
  | .extr rd rn rm lsb =>
      let n := (lsb &&& 0x3F).toNat
      let hi := s.getReg rn
      let lo := s.getReg rm
      let v := if n == 0 then lo else (lo >>> UInt64.ofNat n) ||| (hi <<< UInt64.ofNat (64 - n))
      .running (next.setReg rd v)
  | .extrW rd rn rm lsb =>
      let n := (lsb &&& 0x1F).toNat
      let hi := (s.getReg rn).toUInt32
      let lo := (s.getReg rm).toUInt32
      let v : UInt32 := if n == 0 then lo else (lo >>> UInt32.ofNat n) ||| (hi <<< UInt32.ofNat (32 - n))
      .running (next.setReg rd v.toUInt64)
  | .csel rd rn rm cond =>
      let v := if cond.holds s.flags then s.getReg rn else s.getReg rm
      .running (next.setReg rd v)
  | .csinc rd rn rm cond =>
      let v := if cond.holds s.flags then s.getReg rn else s.getReg rm + 1
      .running (next.setReg rd v)
  | .csinv rd rn rm cond =>
      let v := if cond.holds s.flags then s.getReg rn else ~~~(s.getReg rm)
      .running (next.setReg rd v)
  | .csneg rd rn rm cond =>
      let v := if cond.holds s.flags then s.getReg rn else 0 - s.getReg rm
      .running (next.setReg rd v)
  | .faddS rd rn rm =>
      .running { next with fp := s.fp.setS rd (bitsFloat32 (float32Bits (s.fp.getS rn) + float32Bits (s.fp.getS rm))) }
  | .fsubS rd rn rm =>
      .running { next with fp := s.fp.setS rd (bitsFloat32 (float32Bits (s.fp.getS rn) - float32Bits (s.fp.getS rm))) }
  | .fmulS rd rn rm =>
      .running { next with fp := s.fp.setS rd (bitsFloat32 (float32Bits (s.fp.getS rn) * float32Bits (s.fp.getS rm))) }
  | .fdivS rd rn rm =>
      .running { next with fp := s.fp.setS rd (bitsFloat32 (float32Bits (s.fp.getS rn) / float32Bits (s.fp.getS rm))) }
  | .fminmaxS op rd rn rm =>
      let fa := Float32.toFloat (float32Bits (s.fp.getS rn))
      let fb := Float32.toFloat (float32Bits (s.fp.getS rm))
      let v :=
        match op with
        | .fmax => if Float32.isNaN (float32Bits (s.fp.getS rn)) then fb else if Float32.isNaN (float32Bits (s.fp.getS rm)) then fa else max fa fb
        | .fmin => if Float32.isNaN (float32Bits (s.fp.getS rn)) then fb else if Float32.isNaN (float32Bits (s.fp.getS rm)) then fa else min fa fb
        | .fmaxnm => if Float32.isNaN (float32Bits (s.fp.getS rn)) then fb else if Float32.isNaN (float32Bits (s.fp.getS rm)) then fa else max fa fb
        | .fminnm => if Float32.isNaN (float32Bits (s.fp.getS rn)) then fb else if Float32.isNaN (float32Bits (s.fp.getS rm)) then fa else min fa fb
      .running { next with fp := s.fp.setS rd (Float32.toBits (Float.toFloat32 v)) }
  | .fmovGprToS rd rn =>
      .running { next with fp := s.fp.setS rd (s.getReg rn).toUInt32 }
  | .fmovSToGpr rd rn =>
      .running (next.setReg rd (s.fp.getS rn).toUInt64)
  | .frintS mode rd rn =>
      let a := float32Bits (s.fp.getS rn)
      let v : Float32 :=
        match mode with
        | .n => Float.toFloat32 (fpRoundEven (Float32.toFloat a))
        | .p => Float32.ceil a
        | .m => Float32.floor a
        | .z => if Float32.toFloat a >= 0.0 then Float32.floor a else Float32.ceil a
        | .a => Float32.round a
        | .x => Float.toFloat32 (fpRoundEven (Float32.toFloat a))
        | .i => Float.toFloat32 (fpRoundEven (Float32.toFloat a))
      .running { next with fp := s.fp.setS rd (Float32.toBits v) }
  | .fcvtIntS mode rd rn =>
      let f := Float32.toFloat (float32Bits (s.fp.getS rn))
      let r : UInt64 :=
        match mode with
        | .ns => fpToSignedBits (fpRoundEven f)
        | .nu => Float.toUInt64 (fpRoundEven f)
        | .ps => fpToSignedBits (Float.ceil f)
        | .pu => Float.toUInt64 (Float.ceil f)
        | .ms => fpToSignedBits (Float.floor f)
        | .mu => Float.toUInt64 (Float.floor f)
        | .as => fpToSignedBits (Float.round f)
        | .au => Float.toUInt64 (Float.round f)
      .running (next.setReg rd r)
  | .fabsS rd rn =>
      .running { next with fp := s.fp.setS rd (bitsFloat32 (Float32.abs (float32Bits (s.fp.getS rn)))) }
  | .fnegS rd rn =>
      .running { next with fp := s.fp.setS rd (bitsFloat32 (-(float32Bits (s.fp.getS rn)))) }
  | .fsqrtS rd rn =>
      .running { next with fp := s.fp.setS rd (bitsFloat32 (Float32.sqrt (float32Bits (s.fp.getS rn)))) }
  | .fcmpS rn rm =>
      let a := Float32.toFloat (float32Bits (s.fp.getS rn))
      let b := Float32.toFloat (float32Bits (s.fp.getS rm))
      let flags : Flags :=
        if (Float32.isNaN (float32Bits (s.fp.getS rn)) || Float32.isNaN (float32Bits (s.fp.getS rm))) then
          { n := false, z := false, c := true, v := true }
        else if a == b then { n := false, z := true, c := true, v := false }
        else if a < b then { n := true, z := false, c := false, v := false }
        else { n := false, z := false, c := true, v := false }
      .running { next with flags := flags }
  | .fcmpZeroS rn =>
      let a := Float32.toFloat (float32Bits (s.fp.getS rn))
      let flags : Flags :=
        if Float32.isNaN (float32Bits (s.fp.getS rn)) then
          { n := false, z := false, c := true, v := true }
        else if a == 0.0 then { n := false, z := true, c := true, v := false }
        else if a < 0.0 then { n := true, z := false, c := false, v := false }
        else { n := false, z := false, c := true, v := false }
      .running { next with flags := flags }
  | .scvtfS rd rn =>
      let v := Float.toFloat32 (Float.ofInt (u64ToInt (s.getReg rn)))
      .running { next with fp := s.fp.setS rd (Float32.toBits v) }
  | .fcvtzsS rd rn =>
      let v := Float32.toFloat (float32Bits (s.fp.getS rn))
      let res := UInt64.ofInt (Float.toInt64 v).toInt
      .running (next.setReg rd res)
  | .fcvtzuS rd rn =>
      let v := Float32.toFloat (float32Bits (s.fp.getS rn))
      .running (next.setReg rd (Float.toUInt64 v))
  | .fcvtsd rd rn =>
      let v := Float32.toFloat (float32Bits (s.fp.getS rn))
      .running { next with fp := s.fp.setD rd (Float.toBits v) }
  | .fcvtds rd rn =>
      let v := Float.toFloat32 (floatBits (s.fp.getD rn))
      .running { next with fp := s.fp.setS rd (Float32.toBits v) }
  | .frintN rd rn =>
      .running { next with fp := s.fp.setD rd (Float.toBits (fpRoundEven (floatBits (s.fp.getD rn)))) }
  | .frintP rd rn =>
      .running { next with fp := s.fp.setD rd (Float.toBits (Float.ceil (floatBits (s.fp.getD rn)))) }
  | .frintM rd rn =>
      .running { next with fp := s.fp.setD rd (Float.toBits (Float.floor (floatBits (s.fp.getD rn)))) }
  | .frintZ rd rn =>
      .running { next with fp := s.fp.setD rd (Float.toBits (fpTruncZero (floatBits (s.fp.getD rn)))) }
  | .frintA rd rn =>
      .running { next with fp := s.fp.setD rd (Float.toBits (Float.round (floatBits (s.fp.getD rn)))) }
  | .frintX rd rn =>
      .running { next with fp := s.fp.setD rd (Float.toBits (fpRoundEven (floatBits (s.fp.getD rn)))) }
  | .frintI rd rn =>
      .running { next with fp := s.fp.setD rd (Float.toBits (fpRoundEven (floatBits (s.fp.getD rn)))) }
  | .fcvtns rd rn =>
      .running (next.setReg rd (fpToSignedBits (fpRoundEven (floatBits (s.fp.getD rn)))))
  | .fcvtnu rd rn =>
      .running (next.setReg rd (Float.toUInt64 (fpRoundEven (floatBits (s.fp.getD rn)))))
  | .fcvtps rd rn =>
      .running (next.setReg rd (fpToSignedBits (Float.ceil (floatBits (s.fp.getD rn)))))
  | .fcvtpu rd rn =>
      .running (next.setReg rd (Float.toUInt64 (Float.ceil (floatBits (s.fp.getD rn)))))
  | .fcvtms rd rn =>
      .running (next.setReg rd (fpToSignedBits (Float.floor (floatBits (s.fp.getD rn)))))
  | .fcvtmu rd rn =>
      .running (next.setReg rd (Float.toUInt64 (Float.floor (floatBits (s.fp.getD rn)))))
  | .fcvtas rd rn =>
      .running (next.setReg rd (fpToSignedBits (Float.round (floatBits (s.fp.getD rn)))))
  | .fcvtau rd rn =>
      .running (next.setReg rd (Float.toUInt64 (Float.round (floatBits (s.fp.getD rn)))))
  | .fadd rd rn rm =>
      let f := s.fp.setD rd (fpAddBits (s.fp.getD rn) (s.fp.getD rm))
      .running { next with fp := f }
  | .fsub rd rn rm =>
      let f := s.fp.setD rd (fpSubBits (s.fp.getD rn) (s.fp.getD rm))
      .running { next with fp := f }
  | .fmul rd rn rm =>
      let f := s.fp.setD rd (fpMulBits (s.fp.getD rn) (s.fp.getD rm))
      .running { next with fp := f }
  | .fdiv rd rn rm =>
      let a := floatBits (s.fp.getD rn)
      let b := floatBits (s.fp.getD rm)
      let f := s.fp.setD rd (fpDivBits (s.fp.getD rn) (s.fp.getD rm))
      let ex : UInt32 :=
        if Float.isNaN a || Float.isNaN b then 1
        else if b == 0 then (if a == 0 then 1 else 2)
        else 0
      let f := { f with fpsr := f.fpsr ||| ex }
      .running { next with fp := f }
  | .fabs rd rn =>
      .running { next with fp := s.fp.setD rd (Float.toBits (Float.abs (floatBits (s.fp.getD rn)))) }
  | .fneg rd rn =>
      .running { next with fp := s.fp.setD rd (Float.toBits (-(floatBits (s.fp.getD rn)))) }
  | .fsqrt rd rn =>
      .running { next with fp := s.fp.setD rd (Float.toBits (Float.sqrt (floatBits (s.fp.getD rn)))) }
  | .fmax rd rn rm =>
      let a := floatBits (s.fp.getD rn)
      let b := floatBits (s.fp.getD rm)
      let v := if Float.isNaN a then b else if Float.isNaN b then a else max a b
      .running { next with fp := s.fp.setD rd (Float.toBits v) }
  | .fmin rd rn rm =>
      let a := floatBits (s.fp.getD rn)
      let b := floatBits (s.fp.getD rm)
      let v := if Float.isNaN a then b else if Float.isNaN b then a else min a b
      .running { next with fp := s.fp.setD rd (Float.toBits v) }
  | .fmaxnm rd rn rm =>
      let a := floatBits (s.fp.getD rn)
      let b := floatBits (s.fp.getD rm)
      let v := if Float.isNaN a then b else if Float.isNaN b then a else max a b
      .running { next with fp := s.fp.setD rd (Float.toBits v) }
  | .fminnm rd rn rm =>
      let a := floatBits (s.fp.getD rn)
      let b := floatBits (s.fp.getD rm)
      let v := if Float.isNaN a then b else if Float.isNaN b then a else min a b
      .running { next with fp := s.fp.setD rd (Float.toBits v) }
  | .fmadd rd rn rm ra =>
      let v := fmaBits 64 (s.fp.getD ra) (s.fp.getD rn) (s.fp.getD rm)
      .running { next with fp := s.fp.setD rd v }
  | .fmsub rd rn rm ra =>
      let v := fmaBits 64 (s.fp.getD ra) ((s.fp.getD rn) ^^^ (0x8000000000000000 : UInt64))
        (s.fp.getD rm)
      .running { next with fp := s.fp.setD rd v }
  | .fnmadd rd rn rm ra =>
      let v := fmaBits 64 ((s.fp.getD ra) ^^^ (0x8000000000000000 : UInt64))
        ((s.fp.getD rn) ^^^ (0x8000000000000000 : UInt64)) (s.fp.getD rm)
      .running { next with fp := s.fp.setD rd v }
  | .fnmsub rd rn rm ra =>
      let v := fmaBits 64 ((s.fp.getD ra) ^^^ (0x8000000000000000 : UInt64))
        (s.fp.getD rn) (s.fp.getD rm)
      .running { next with fp := s.fp.setD rd v }
  | .fmaddS rd rn rm ra =>
      let v := fmaBits 32 ((s.fp.getS ra).toUInt64) ((s.fp.getS rn).toUInt64)
        ((s.fp.getS rm).toUInt64)
      .running { next with fp := s.fp.setS rd v.toUInt32 }
  | .fmsubS rd rn rm ra =>
      let v := fmaBits 32 ((s.fp.getS ra).toUInt64)
        (((s.fp.getS rn) ^^^ (0x80000000 : UInt32)).toUInt64) ((s.fp.getS rm).toUInt64)
      .running { next with fp := s.fp.setS rd v.toUInt32 }
  | .fnmaddS rd rn rm ra =>
      let v := fmaBits 32 (((s.fp.getS ra) ^^^ (0x80000000 : UInt32)).toUInt64)
        (((s.fp.getS rn) ^^^ (0x80000000 : UInt32)).toUInt64) ((s.fp.getS rm).toUInt64)
      .running { next with fp := s.fp.setS rd v.toUInt32 }
  | .fnmsubS rd rn rm ra =>
      let v := fmaBits 32 (((s.fp.getS ra) ^^^ (0x80000000 : UInt32)).toUInt64)
        ((s.fp.getS rn).toUInt64) ((s.fp.getS rm).toUInt64)
      .running { next with fp := s.fp.setS rd v.toUInt32 }
  | .fcmp rn rm =>
      let c := fpCompareFlags (s.fp.getD rn) (s.fp.getD rm)
      let flags : Flags := { n := c.n, z := c.z, c := c.c, v := c.v }
      .running { next with flags := flags }
  | .fcmpZero rn =>
      let c := fpCompareFlags (s.fp.getD rn) 0
      let flags : Flags := { n := c.n, z := c.z, c := c.c, v := c.v }
      .running { next with flags := flags }
  | .fmovReg rd rn =>
      .running { next with fp := s.fp.setD rd (s.fp.getD rn) }
  | .fmovGprToFp rd rn =>
      .running { next with fp := s.fp.setD rd (s.getReg rn) }
  | .fmovFpToGpr rd rn =>
      .running (next.setReg rd (s.fp.getD rn))
  | .scvtf rd rn =>
      let val := Float.ofInt (u64ToInt (s.getReg rn))
      .running { next with fp := s.fp.setD rd (Float.toBits val) }
  | .fcvtzs rd rn =>
      let val := Float.ofBits (s.fp.getD rn)
      let res := UInt64.ofInt (Float.toInt64 val).toInt
      .running (next.setReg rd res)
  | .fcvtzu rd rn =>
      let val := Float.ofBits (s.fp.getD rn)
      let res := Float.toUInt64 val
      .running (next.setReg rd res)
  | .vadd16b rd rn rm =>
      let a := s.fp.getV rn
      let b := s.fp.getV rm
      .running { next with fp := s.fp.setV rd (addBytes16 a b) }
  | .vsub16b rd rn rm =>
      let a := s.fp.getV rn
      let b := s.fp.getV rm
      let subByte (x y : UInt64) : UInt64 :=
        addBytes8 x (addBytes8 (~~~y &&& 0xFFFFFFFFFFFFFFFF) 0x0101010101010101)
      .running { next with fp := s.fp.setV rd { lo := subByte a.lo b.lo, hi := subByte a.hi b.hi } }
  | .vadd8b rd rn rm =>
      let a := s.fp.getV rn
      let b := s.fp.getV rm
      .running { next with fp := s.fp.setV rd { lo := addBytes8 a.lo b.lo, hi := 0 } }
  | .vsub8b rd rn rm =>
      let a := s.fp.getV rn
      let b := s.fp.getV rm
      let subByte (x y : UInt64) : UInt64 :=
        addBytes8 x (addBytes8 (~~~y &&& 0xFFFFFFFFFFFFFFFF) 0x0101010101010101)
      .running { next with fp := s.fp.setV rd { lo := subByte a.lo b.lo, hi := 0 } }
  | .vadd4s rd rn rm =>
      let a := s.fp.getV rn
      let b := s.fp.getV rm
      .running { next with fp := s.fp.setV rd { lo := addLanes32 a.lo b.lo, hi := addLanes32 a.hi b.hi } }
  | .vsub4s rd rn rm =>
      let a := s.fp.getV rn
      let b := s.fp.getV rm
      .running { next with fp := s.fp.setV rd { lo := subLanes32 a.lo b.lo, hi := subLanes32 a.hi b.hi } }
  | .vmul4s rd rn rm =>
      let a := s.fp.getV rn
      let b := s.fp.getV rm
      .running { next with fp := s.fp.setV rd { lo := mulLanes32 a.lo b.lo, hi := mulLanes32 a.hi b.hi } }
  | .vadd2d rd rn rm =>
      let a := s.fp.getV rn
      let b := s.fp.getV rm
      .running { next with fp := s.fp.setV rd { lo := a.lo + b.lo, hi := a.hi + b.hi } }
  | .vsub2d rd rn rm =>
      let a := s.fp.getV rn
      let b := s.fp.getV rm
      .running { next with fp := s.fp.setV rd { lo := a.lo - b.lo, hi := a.hi - b.hi } }
  | .addpD rd rn =>
      let v := s.fp.getV rn
      .running { next with fp := s.fp.setD rd (v.lo + v.hi) }
  | .saddw2d rd rn rm =>
      let acc := s.fp.getV rn
      let src := s.fp.getV rm
      let lane0 := signExtend32 (src.lo &&& 0xFFFFFFFF)
      let lane1 := signExtend32 ((src.lo >>> 32) &&& 0xFFFFFFFF)
      .running { next with fp := s.fp.setV rd { lo := acc.lo + lane0, hi := acc.hi + lane1 } }
  | .saddw2dHigh rd rn rm =>
      let acc := s.fp.getV rn
      let src := s.fp.getV rm
      let lane0 := signExtend32 (src.hi &&& 0xFFFFFFFF)
      let lane1 := signExtend32 ((src.hi >>> 32) &&& 0xFFFFFFFF)
      .running { next with fp := s.fp.setV rd { lo := acc.lo + lane0, hi := acc.hi + lane1 } }
  | .vdup16b rd rn =>
      let x := repByte8 (s.getReg rn)
      .running { next with fp := s.fp.setV rd { lo := x, hi := x } }
  | .vdup4s rd rn =>
      let x := repWord2 (s.getReg rn)
      .running { next with fp := s.fp.setV rd { lo := x, hi := x } }
  | .vzero16b rd =>
      .running { next with fp := s.fp.setV rd { lo := 0, hi := 0 } }
  | .vzero2d rd =>
      .running { next with fp := s.fp.setV rd { lo := 0, hi := 0 } }
  | .vand16b rd rn rm =>
      let a := s.fp.getV rn
      let b := s.fp.getV rm
      .running { next with fp := s.fp.setV rd { lo := a.lo &&& b.lo, hi := a.hi &&& b.hi } }
  | .vbic16b rd rn rm =>
      let a := s.fp.getV rn
      let b := s.fp.getV rm
      .running { next with fp := s.fp.setV rd { lo := a.lo &&& ~~~b.lo, hi := a.hi &&& ~~~b.hi } }
  | .veor rd rn rm =>
      let a := s.fp.getV rn
      let b := s.fp.getV rm
      let r : VReg := { lo := a.lo ^^^ b.lo, hi := a.hi ^^^ b.hi }
      .running { next with fp := s.fp.setV rd r }
  | .vorr rd rn rm =>
      let a := s.fp.getV rn
      let b := s.fp.getV rm
      let r : VReg := { lo := a.lo ||| b.lo, hi := a.hi ||| b.hi }
      .running { next with fp := s.fp.setV rd r }
  | .vAddSize size rd rn rm =>
      .running { next with fp := s.fp.setV rd (vecMap2 size (fun x y => x + y) (s.fp.getV rn) (s.fp.getV rm)) }
  | .vSubSize size rd rn rm =>
      .running { next with fp := s.fp.setV rd (vecMap2 size (fun x y => x - y) (s.fp.getV rn) (s.fp.getV rm)) }
  | .vMulSize size rd rn rm =>
      .running { next with fp := s.fp.setV rd (vecMap2 size (fun x y => x * y) (s.fp.getV rn) (s.fp.getV rm)) }
  | .vMinMax size op rd rn rm =>
      let bits := vecSizeBits size
      let f : UInt64 → UInt64 → UInt64 :=
        match op with
        | .smax => fun x y => if laneSignedN x bits >= laneSignedN y bits then x else y
        | .smin => fun x y => if laneSignedN x bits <= laneSignedN y bits then x else y
        | .umax => fun x y => if x >= y then x else y
        | .umin => fun x y => if x <= y then x else y
      .running { next with fp := s.fp.setV rd (vecMap2 size f (s.fp.getV rn) (s.fp.getV rm)) }
  | .vCmp size op rd rn rm =>
      let bits := vecSizeBits size
      let allOnes := laneMaskN bits
      let f : UInt64 → UInt64 → UInt64 :=
        match op with
        | .cmeq => fun x y => if x == y then allOnes else 0
        | .cmgt => fun x y => if laneSignedN x bits > laneSignedN y bits then allOnes else 0
        | .cmge => fun x y => if laneSignedN x bits >= laneSignedN y bits then allOnes else 0
        | .cmhi => fun x y => if x > y then allOnes else 0
        | .cmhs => fun x y => if x >= y then allOnes else 0
        | .cmtst => fun x y => if (x &&& y) != 0 then allOnes else 0
      .running { next with fp := s.fp.setV rd (vecMap2 size f (s.fp.getV rn) (s.fp.getV rm)) }
  | .vMla size sub rd rn rm =>
      let acc := s.fp.getV rd
      let lhs := s.fp.getV rn
      let rhs := s.fp.getV rm
      let prod := vecMap2 size (fun x y => x * y) lhs rhs
      let f : UInt64 → UInt64 → UInt64 :=
        if sub then (fun a p => a - p) else (fun a p => a + p)
      .running { next with fp := s.fp.setV rd (vecMap2 size f acc prod) }
  | .vUnary size op rd rn =>
      let bits := vecSizeBits size
      let f : UInt64 → UInt64 :=
        match op with
        | .not => fun x => ~~~x
        | .neg => fun x => 0 - x
        | .abs => fun x => if laneSignedN x bits < 0 then 0 - x else x
        | .rbit => fun x => rbit64 x >>> 56
      .running { next with fp := s.fp.setV rd (vecMap1 size f (s.fp.getV rn)) }
  | .vMovi size imm8 shift rd =>
      let imm := (imm8 &&& 0xFF).toUInt64
      let sh := (shift &&& 0x1F).toNat
      let reg : VReg :=
        match size with
        | .b16 | .b8 =>
            let x := repByte8 imm
            { lo := x, hi := if vecSizeIsQ size then x else 0 }
        | .h8 | .h4 =>
            let h := (imm <<< UInt64.ofNat sh) &&& 0xFFFF
            let x := h ||| (h <<< 16) ||| (h <<< 32) ||| (h <<< 48)
            { lo := x, hi := if vecSizeIsQ size then x else 0 }
        | .s4 | .s2 =>
            let w := (imm <<< UInt64.ofNat sh) &&& 0xFFFFFFFF
            let x := repWord2 w
            { lo := x, hi := if vecSizeIsQ size then x else 0 }
        | .d2 =>
            let x := expandBitsToBytes imm
            { lo := x, hi := x }
      .running { next with fp := s.fp.setV rd reg }
  | .vFp op =>
      match op with
      | .bin size kind rd rn rm =>
          let r := vecMap2 size (vecFpBinLane size kind) (s.fp.getV rn) (s.fp.getV rm)
          .running { next with fp := s.fp.setV rd r }
      | .famaxMin isMax size rd rn rm =>
          let r := vecMap2 size (vecFamaxMinLane size isMax)
            (s.fp.getV rn) (s.fp.getV rm)
          .running { next with fp := s.fp.setV rd r }
      | .unary size kind rd rn =>
          let r := vecMap1 size (vecFpUnaryLane size kind) (s.fp.getV rn)
          .running { next with fp := s.fp.setV rd r }
      | .mla size sub rd rn rm =>
          let acc := s.fp.getV rd
          let rhs := s.fp.getV rm
          let f : UInt64 → UInt64 → UInt64 → UInt64 :=
            fun a n m =>
              vecFpFmaLane size a
                (if sub then vecFpUnaryLane size .fneg n else n) m
          let result := vecMap3 size f acc (s.fp.getV rn) rhs
          .running { next with fp := s.fp.setV rd result }
      | .cvt size kind rd rn =>
          let r := vecMap1 size (vecFpCvtLane size kind) (s.fp.getV rn)
          .running { next with fp := s.fp.setV rd r }
      | .rint size mode rd rn =>
          let r := vecMap1 size (vecFpRintLane size mode) (s.fp.getV rn)
          .running { next with fp := s.fp.setV rd r }
      | .cvtInt size mode rd rn =>
          let r := vecMap1 size (vecFpCvtIntLane size mode) (s.fp.getV rn)
          .running { next with fp := s.fp.setV rd r }
      | .cmp size kind rd rn rm =>
          let r := vecMap2 size (vecFpCmpLane size kind) (s.fp.getV rn) (s.fp.getV rm)
          .running { next with fp := s.fp.setV rd r }
      | .cmpZero size kind rd rn =>
          let r := vecMap1 size (fun x => vecFpCmpLane size kind x 0)
            (s.fp.getV rn)
          .running { next with fp := s.fp.setV rd r }
      | .vFrintWide wide roundingX scalar size rd rn =>
          if scalar then
            let bits := vecSizeBits size
            let y := frintWideBits bits wide roundingX
              (vecLaneFlat (s.fp.getV rn) bits 0)
            .running { next with fp := s.fp.setV rd { lo := y, hi := 0 } }
          else
            let out := vFrintWideResult wide roundingX size (s.fp.getV rn)
            .running { next with fp := s.fp.setV rd out }
      | .vFcvtXN high scalar rd rn =>
          let src := s.fp.getV rn
          if scalar then
            let c := (f64ToF32RoundOddBits src.lo).toUInt64
            .running { next with fp := s.fp.setV rd { lo := c, hi := 0 } }
          else
            let c0 := (f64ToF32RoundOddBits (vecLaneFlat src 64 0)).toUInt64
            let c1 := (f64ToF32RoundOddBits (vecLaneFlat src 64 1)).toUInt64
            let packed := c0 ||| (c1 <<< 32)
            let r := if high then { s.fp.getV rd with hi := packed }
                     else { lo := packed, hi := 0 }
            .running { next with fp := s.fp.setV rd r }
      | .vModImm kind size imm8 shift rd =>
          let fill := vModImmPattern (kind == .mvniMsl) size imm8 shift
          let old := s.fp.getV rd
          let q := vecSizeIsQ size
          let r : VReg :=
            match kind with
            | .mvni | .mvniMsl =>
                { lo := ~~~fill.lo, hi := if q then ~~~fill.hi else 0 }
            | .orr =>
                { lo := old.lo ||| fill.lo, hi := if q then old.hi ||| fill.hi else 0 }
            | .bic =>
                { lo := old.lo &&& ~~~fill.lo,
                  hi := if q then old.hi &&& ~~~fill.hi else 0 }
          .running { next with fp := s.fp.setV rd r }
      | .vAddLongReduce unsigned size rd rn =>
          let fp' := vecAddLongReduceApply unsigned size rd rn s.fp
          .running { next with fp := fp' }
      | .vMinMaxP size op rd rn rm =>
          let bits := vecSizeBits size
          let f : UInt64 → UInt64 → UInt64 :=
            match op with
            | .smax => fun x y => if laneSignedN x bits >= laneSignedN y bits then x else y
            | .smin => fun x y => if laneSignedN x bits <= laneSignedN y bits then x else y
            | .umax => fun x y => if x >= y then x else y
            | .umin => fun x y => if x <= y then x else y
          let r := vecPairwise size f (s.fp.getV rn) (s.fp.getV rm)
          .running { next with fp := s.fp.setV rd r }
      | .vHAddSub kind size rd rn rm =>
          let bits := vecSizeBits size
          let r := vecMap2 size (vHAddSubLane kind bits)
            (s.fp.getV rn) (s.fp.getV rm)
          .running { next with fp := s.fp.setV rd r }
      | .dp2W kind rd rn rm =>
          let a := (s.getReg rn).toUInt32
          let b := (s.getReg rm).toUInt32
          let res : UInt32 :=
            match kind with
            | .udiv => if b == 0 then 0 else a / b
            | .sdiv =>
                if b == 0 then 0
                else if a == 0x80000000 && b == 0xFFFFFFFF then 0x80000000
                else
                  let sa := u64ToInt (signExtend32 a.toUInt64)
                  let sb := u64ToInt (signExtend32 b.toUInt64)
                  (intToU64 (Int.tdiv sa sb)).toUInt32
            | .lslv => a <<< UInt32.ofNat ((b &&& 31).toNat)
            | .lsrv => a >>> UInt32.ofNat ((b &&& 31).toNat)
            | .asrv => asr32 a ((b &&& 31).toNat)
            | .rorv => ror32 a ((b &&& 31).toNat)
          .running (next.setReg rd res.toUInt64)
      | .scalarMinMaxReg is64 op rd rn rm =>
          let res := scalarMinMaxValue is64 op (s.getReg rn) (s.getReg rm)
          .running (next.setReg rd res)
      | .scalarMinMaxImm is64 op rd rn imm8 =>
          let raw := (imm8 &&& 0xFF).toUInt64
          let b :=
            match op with
            | .smax | .smin =>
                if is64 then signExtend8 raw
                else signExtend32 (signExtend8 raw)
            | .umax | .umin => raw
          let res := scalarMinMaxValue is64 op (s.getReg rn) b
          .running (next.setReg rd res)
      | .fcmpE isDouble isZero rn rm =>
          let a := if isDouble then s.fp.getD rn else (s.fp.getS rn).toUInt64
          let b :=
            if isZero then 0
            else if isDouble then s.fp.getD rm else (s.fp.getS rm).toUInt64
          let flags := fpScalarCompareFlags isDouble a b
          let fp' :=
            if fpScalarIsNaN isDouble a || fpScalarIsNaN isDouble b then
              { s.fp with fpsr := s.fp.fpsr ||| (1 : UInt32) }
            else s.fp
          .running { next with flags := flags, fp := fp' }
      | .fccmp isDouble signaling rn rm nzcv cond =>
          if cond.holds s.flags then
            let a := if isDouble then s.fp.getD rn else (s.fp.getS rn).toUInt64
            let b := if isDouble then s.fp.getD rm else (s.fp.getS rm).toUInt64
            let flags := fpScalarCompareFlags isDouble a b
            let fp' :=
              if signaling &&
                  (fpScalarIsNaN isDouble a || fpScalarIsNaN isDouble b) then
                { s.fp with fpsr := s.fp.fpsr ||| (1 : UInt32) }
              else s.fp
            .running { next with flags := flags, fp := fp' }
          else
            .running { next with flags := flagsOfNzcv nzcv }
      | .crc32 kind rd rn rm =>
          let a := (s.getReg rn).toUInt32
          let m := s.getReg rm
          let poly : UInt32 :=
            match kind with
            | .crc32b | .crc32h | .crc32w | .crc32x => 0xEDB88320
            | .crc32cb | .crc32ch | .crc32cw | .crc32cx => 0x82F63B78
          let res : UInt32 :=
            match kind with
            | .crc32b | .crc32cb => crc32Step poly a (m &&& 0xFF) 8
            | .crc32h | .crc32ch => crc32Step poly a (m &&& 0xFFFF) 16
            | .crc32w | .crc32cw => crc32Step poly a (m &&& 0xFFFFFFFF) 32
            | .crc32x | .crc32cx => crc32Step poly a m 64
          .running (next.setReg rd res.toUInt64)
      | .misc mop =>
          match mop with
          | .bitSelect kind rd rn rm =>
              let d := s.fp.getV rd
              let n := s.fp.getV rn
              let m := s.fp.getV rm
              let comb : UInt64 → UInt64 → UInt64 → UInt64 :=
                match kind with
                | .bsl => fun dv nv mv => (dv &&& nv) ||| (~~~dv &&& mv)
                | .bit => fun dv nv mv => (dv &&& ~~~mv) ||| (nv &&& mv)
                | .bif => fun dv nv mv => (dv &&& mv) ||| (nv &&& ~~~mv)
              let r : VReg := { lo := comb d.lo n.lo m.lo, hi := comb d.hi n.hi m.hi }
              .running { next with fp := s.fp.setV rd r }
          | .dupLane size index rd rn =>
              let bits := vecSizeBits size
              let halfLanes := 64 / bits
              let totalLanes := if vecSizeIsQ size then 2 * halfLanes else halfLanes
              let src := s.fp.getV rn
              let idx := index.toNat
              let value : UInt64 :=
                if idx >= totalLanes then 0
                else if idx < halfLanes then laneGetN src.lo bits idx
                else laneGetN src.hi bits (idx - halfLanes)
              let splat := vecMap1 size (fun _ => value) { lo := 0, hi := 0 }
              .running { next with fp := s.fp.setV rd splat }
          | .fmovVecImm size imm8 rd =>
              let value : UInt64 :=
                if size = .d2 then fpImmBits64 imm8 else (fpImmBits32 imm8).toUInt64
              let splat := vecMap1 size (fun _ => value) { lo := 0, hi := 0 }
              .running { next with fp := s.fp.setV rd splat }
          | .fmovScalarImm isDouble imm8 rd =>
              if isDouble then
                .running { next with fp := s.fp.setD rd (fpImmBits64 imm8) }
              else
                .running { next with fp := s.fp.setS rd (fpImmBits32 imm8) }
          | .fcsel isDouble rd rn rm cond =>
              if isDouble then
                let v := if cond.holds s.flags then s.fp.getD rn else s.fp.getD rm
                .running { next with fp := s.fp.setD rd v }
              else
                let v := if cond.holds s.flags then s.fp.getS rn else s.fp.getS rm
                .running { next with fp := s.fp.setS rd v }
          | .condSelW kind rd rn rm cond =>
              let a := (s.getReg rn).toUInt32
              let b := (s.getReg rm).toUInt32
              let v : UInt32 :=
                match kind with
                | .csel => if cond.holds s.flags then a else b
                | .csinc => if cond.holds s.flags then a else b + 1
                | .csinv => if cond.holds s.flags then a else ~~~b
                | .csneg => if cond.holds s.flags then a else 0 - b
              .running (next.setReg rd v.toUInt64)
          | .moviScalarD imm8 rd =>
              let lo := expandBitsToBytes (imm8 &&& 0xFF).toUInt64
              .running { next with fp := s.fp.setV rd { lo := lo, hi := 0 } }
          | .readLane signed size index dest64 rd rn =>
              let bits := vecSizeBits size
              let lanes := 128 / bits
              let idx := index.toNat
              let raw := if idx >= lanes then 0 else vecLaneFlat (s.fp.getV rn) bits idx
              let result : UInt64 :=
                if signed then
                  let extended := signExtendN raw bits
                  if dest64 then extended else extended &&& 0xFFFFFFFF
                else
                  let zext := raw &&& laneMaskN bits
                  if dest64 then zext else zext &&& 0xFFFFFFFF
              .running (next.setReg rd result)
          | .insLaneGpr size index rd rn =>
              let bits := vecSizeBits size
              let lanes := 128 / bits
              let idx := index.toNat
              let v := s.fp.getV rd
              let v' := if idx >= lanes then v else setVecLane v bits idx (s.getReg rn)
              .running { next with fp := s.fp.setV rd v' }
          | .insLaneVec size dstIndex srcIndex rd rn =>
              let bits := vecSizeBits size
              let lanes := 128 / bits
              let didx := dstIndex.toNat
              let sidx := srcIndex.toNat
              let v := s.fp.getV rd
              let v' :=
                if didx >= lanes || sidx >= lanes then v
                else setVecLane v bits didx (vecLaneFlat (s.fp.getV rn) bits sidx)
              .running { next with fp := s.fp.setV rd v' }
          | .perm kind size rd rn rm =>
              let r := vecPermute kind size (s.fp.getV rn) (s.fp.getV rm)
              .running { next with fp := s.fp.setV rd r }
          | .fcvtl high rd rn =>
              let src := s.fp.getV rn
              let i0 := if high then 2 else 0
              let i1 := i0 + 1
              let d0 := Float.toBits (Float32.toFloat (float32Bits (vecLaneFlat src 32 i0).toUInt32))
              let d1 := Float.toBits (Float32.toFloat (float32Bits (vecLaneFlat src 32 i1).toUInt32))
              .running { next with fp := s.fp.setV rd { lo := d0, hi := d1 } }
          | .fcvtn high rd rn =>
              let src := s.fp.getV rn
              let d0 := floatBits (vecLaneFlat src 64 0)
              let d1 := floatBits (vecLaneFlat src 64 1)
              let s0 := (bitsFloat32 (Float.toFloat32 d0)).toUInt64
              let s1 := (bitsFloat32 (Float.toFloat32 d1)).toUInt64
              let packed := s0 ||| (s1 <<< 32)
              let r := if high then { s.fp.getV rd with hi := packed }
                       else { lo := packed, hi := 0 }
              .running { next with fp := s.fp.setV rd r }
          | .widenShift unsigned high srcBits shift rd rn =>
              let fp' := widenShiftApply s.fp unsigned high srcBits shift rd rn
              .running { next with fp := fp' }
          | .simdScalarCvt op isDouble rd rn =>
              let raw : UInt64 :=
                if isDouble then s.fp.getD rn else (s.fp.getS rn).toUInt64
              let f : Float :=
                if isDouble then floatBits raw else Float32.toFloat (float32Bits raw.toUInt32)
              let fp' : FpState :=
                match op with
                | .scvtf =>
                    if isDouble then
                      s.fp.setD rd (bitsFloat (Float.ofInt (laneSignedN raw 64)))
                    else
                      s.fp.setS rd (bitsFloat32 (Float.toFloat32
                        (Float.ofInt (laneSignedN raw 32))))
                | .ucvtf =>
                    if isDouble then
                      s.fp.setD rd (bitsFloat (Float.ofInt (raw.toNat : Int)))
                    else
                      s.fp.setS rd (bitsFloat32 (Float.toFloat32 (Float.ofInt
                        (((raw &&& 0xFFFFFFFF).toNat) : Int))))
                | .fcvtzs =>
                    let r := fpToSignedBits f
                    if isDouble then s.fp.setD rd r else s.fp.setS rd r.toUInt32
                | .fcvtzu =>
                    let r := Float.toUInt64 f
                    if isDouble then s.fp.setD rd r else s.fp.setS rd r.toUInt32
              .running { next with fp := fp' }
          | .tbz isNz rt bit imm14 =>
              let idx := bit.toNat
              let v := s.getReg rt
              let b := if idx >= 64 then 0 else (v >>> UInt64.ofNat idx) &&& 1
              let take := if isNz then b != 0 else b == 0
              let target := if take then branchTarget s.pc imm14 14 else next.pc
              .running { next with pc := target }
          | .addCarry isSub setFlags is64 rd rn rm =>
              if is64 then
                let a := s.getReg rn
                let b0 := if isSub then ~~~ (s.getReg rm) else s.getReg rm
                let cin : UInt64 := if s.flags.c then 1 else 0
                let b := b0 + cin
                let r := a + b
                let carry := r < a || b < b0
                let ovf := (((a ^^^ r) &&& (b ^^^ r)) >>> 63) != 0
                let flags : Flags := { n := (r >>> 63) != 0, z := r == 0, c := carry, v := ovf }
                let next1 := next.setReg rd r
                .running (if setFlags then next1.setFlags flags else next1)
              else
                let a := (s.getReg rn).toUInt32
                let b0 := if isSub then ~~~ (s.getReg rm).toUInt32 else (s.getReg rm).toUInt32
                let cin : UInt32 := if s.flags.c then 1 else 0
                let b := b0 + cin
                let r := a + b
                let carry := r < a || b < b0
                let ovf := (((a ^^^ r) &&& (b ^^^ r)) >>> 31) != 0
                let flags : Flags := { n := (r >>> 31) != 0, z := r == 0, c := carry, v := ovf }
                let next1 := next.setReg rd r.toUInt64
                .running (if setFlags then next1.setFlags flags else next1)
          | .bitsOp is64 op rd rn =>
              let v := s.getReg rn
              let res : UInt64 :=
                if is64 then
                  match op with
                  | .clz => clz64 v
                  | .cls => cls64Val v
                  | .rbit => rbit64 v
                  | .rev16 => rev16_64 v
                  | .rev32 => rev32_64 v
                  | .rev => rev64 v
                  | .cnt => popcount64Val v
                  | .ctz => ctz64Val v
                  | .abs =>
                      let si := u64ToInt v
                      if si < 0 then intToU64 (-si) else v
                else
                  let x := v.toUInt32
                  match op with
                  | .clz => clz32Val x
                  | .cls => cls32Val x
                  | .rbit => (rbit64 x.toUInt64) >>> 32
                  | .rev16 => rev16_64 x.toUInt64 &&& 0xFFFFFFFF
                  | .rev32 => rev32_64 x.toUInt64 &&& 0xFFFFFFFF
                  | .rev => rev32_64 x.toUInt64 &&& 0xFFFFFFFF
                  | .cnt => popcount32Val x
                  | .ctz => ctz32Val x
                  | .abs =>
                      let si := u64ToInt (signExtend32 x.toUInt64)
                      let r := if si < 0 then -si else si
                      (intToU64 r).toUInt32.toUInt64
              .running (next.setReg rd res)
          | .ldp32 mode rt rt2 rn imm7 =>
              let base := s.getReg rn true
              let addr := pairAddress32 base imm7
              let loadAddr := if mode == .post then base else addr
              let v1 := (s.mem.read32 loadAddr).toUInt64
              let v2 := (s.mem.read32 (loadAddr + 4)).toUInt64
              let next1 := (next.setReg rt v1).setReg rt2 v2
              let next2 :=
                if mode == .offset || mode == .noAlloc then next1 else next1.setReg rn addr true
              .running next2
          | .stp32 mode rt rt2 rn imm7 =>
              let base := s.getReg rn true
              let addr := pairAddress32 base imm7
              let storeAddr := if mode == .post then base else addr
              let mem1 := s.mem.write32 storeAddr (s.getReg rt).toUInt32
              let mem2 := mem1.write32 (storeAddr + 4) (s.getReg rt2).toUInt32
              let next1 :=
                if mode == .offset || mode == .noAlloc then next else next.setReg rn addr true
              .running { next1 with mem := mem2 }
          | .ldurSigned bits rt rn imm9 =>
              let addr := se9Address (s.getReg rn true) imm9
              let res : UInt64 :=
                if bits == 8 then signExtend8 (s.mem.read8 addr).toUInt64
                else if bits == 16 then
                  let lo := (s.mem.read8 addr).toUInt64
                  let hi := (s.mem.read8 (addr + 1)).toUInt64
                  signExtend16 (lo ||| (hi <<< 8))
                else signExtend32 (s.mem.read32 addr).toUInt64
              .running (next.setReg rt res)
          | .sturSized bits rt rn imm9 =>
              let addr := se9Address (s.getReg rn true) imm9
              let v := s.getReg rt
              if bits == 8 then
                let b := UInt8.ofNat (v &&& 0xFF).toNat
                .running { next with mem := s.mem.write8 addr b }
              else
                let lo := UInt8.ofNat (v &&& 0xFF).toNat
                let hi := UInt8.ofNat ((v >>> 8) &&& 0xFF).toNat
                .running { next with mem := (s.mem.write8 addr lo).write8 (addr + 1) hi }
          | .atomicLoad bits _ rt rn =>
              let addr := s.getReg rn true
              let bytes := (bits / 8).toNat
              let v := readLeAux s.mem addr bytes 0
              .running (next.setReg rt v)
          | .atomicStore bits _ rt rn =>
              let addr := s.getReg rn true
              let bytes := (bits / 8).toNat
              let mem' := writeLeAux s.mem addr (s.getReg rt) bytes 0
              .running { next with mem := mem' }
          | .atomicExclLoad bits acquire rt rn =>
              let addr := s.getReg rn true
              let bytes := (bits / 8).toNat
              let v := readLeAux s.mem addr bytes 0
              let next1 := next.setReg rt v
              .running { next1 with exclusive := some addr }
          | .atomicExclStore bits release ws rt rn =>
              let addr := s.getReg rn true
              let bytes := (bits / 8).toNat
              if s.exclusive == some addr then
                let next1 := next.setReg ws 0
                let mem' := writeLeAux s.mem addr (s.getReg rt) bytes 0
                .running { next1 with mem := mem', exclusive := none }
              else
                .running (next.setReg ws 1)
          | .sveContigOff isStore bits zt rn pg imm4 =>
              let off := sextBits imm4 4 * Int.ofNat (s.sve.vl / 8)
              let addr := s.getReg rn true + UInt64.ofInt off
              let pred := s.sve.getP pg.toNat
              if isStore then
                let mem' := sveStoreContigMem (s.sve.getZ zt) s.mem addr pred
                  bits.toNat s.sve.vl
                .running { next with mem := mem' }
              else
                let z := sveLoadContigZ s.mem addr pred bits.toNat s.sve.vl
                .running { next with sve := s.sve.setZ zt z }
          | .sveLoadExtend signed srcBits bits zt rn pg isReg offset imm4 =>
              let shift := if srcBits == 8 then 0 else if srcBits == 16 then 1 else 2
              let mulVlBytes := (s.sve.vl / bits.toNat) * (srcBits.toNat / 8)
              let addr := s.getReg rn true +
                (if isReg then lsl64 (s.getReg offset) shift
                 else UInt64.ofInt (sextBits imm4 4 * Int.ofNat mulVlBytes))
              let pred := s.sve.getP pg.toNat
              let z := sveLoadExtendZ s.mem addr pred
                srcBits.toNat bits.toNat s.sve.vl signed
              .running { next with sve := s.sve.setZ zt z }
          | .sveFaultLoad nonFault signed srcBits bits pg zt rn isReg rm imm4 =>
              let shift := if srcBits == 8 then 0 else if srcBits == 16 then 1
                else if srcBits == 32 then 2 else 3
              let mulVlBytes := (s.sve.vl / bits.toNat) * (srcBits.toNat / 8)
              let addr := s.getReg rn true +
                (if nonFault then
                   UInt64.ofInt (sextBits imm4 4 * Int.ofNat mulVlBytes)
                 else if isReg then lsl64 (s.getReg rm) shift
                 else 0)
              let pred := s.sve.getP pg.toNat
              match sveFaultLoadZ s nonFault signed srcBits.toNat bits.toNat
                  s.sve.vl pred addr with
              | none => .fault "SVE first-fault load data abort"
              | some (z, ffr') =>
                  let sve' := { (s.sve.setZ zt z) with ffr := ffr' }
                  .running { next with sve := sve' }
          | .sveStoreExtend srcBits bits zt rn pg isReg offset imm4 =>
              let shift := if srcBits == 8 then 0 else if srcBits == 16 then 1 else 2
              let mulVlBytes := (s.sve.vl / bits.toNat) * (srcBits.toNat / 8)
              let addr := s.getReg rn true +
                (if isReg then lsl64 (s.getReg offset) shift
                 else UInt64.ofInt (sextBits imm4 4 * Int.ofNat mulVlBytes))
              let pred := s.sve.getP pg.toNat
              let mem' := sveStoreExtendMem (s.sve.getZ zt) s.mem addr pred
                srcBits.toNat bits.toNat s.sve.vl
              .running { next with mem := mem' }
          | .sveContigNtOff isStore bits zt rn pg imm4 =>
              let off := sextBits imm4 4 * Int.ofNat (s.sve.vl / 8)
              let addr := s.getReg rn true + UInt64.ofInt off
              let pred := s.sve.getP pg.toNat
              if isStore then
                let mem' := sveStoreContigMem (s.sve.getZ zt) s.mem addr pred
                  bits.toNat s.sve.vl
                .running { next with mem := mem' }
              else
                let z := sveLoadContigZ s.mem addr pred bits.toNat s.sve.vl
                .running { next with sve := s.sve.setZ zt z }
          | .svePtest pg pn =>
              let fullMask := svePtrueMask 31 8 s.sve.vl
              let pGov := fullMask.bitAnd (s.sve.getP pg.toNat)
              let pTest := fullMask.bitAnd (s.sve.getP pn.toNat)
              let z := (pGov.bitAnd pTest).isZero
              let c := (pGov.bitAndNot pTest).isZero
              let f : Flags := { n := false, z := z, c := c, v := false }
              .running (next.setFlags f)
          | .sveWhile signed orEqual bits pd rn rm =>
              let bitsNat := bits.toNat
              let lanes := s.sve.vl / bitsNat
              let eb := bitsNat / 8
              let start := s.getReg rn
              let limit := s.getReg rm
              let rec whileGo : Nat → Nat → PReg → PReg
                | 0, _, acc => acc
                | fuel + 1, i, acc =>
                    let a := start + UInt64.ofNat i
                    let cond :=
                      if signed then
                        let ai := laneSignedN a 64
                        let bi := laneSignedN limit 64
                        if orEqual then ai <= bi else ai < bi
                      else if orEqual then a <= limit else a < limit
                    let acc' := if cond then acc.setBit (i * eb) else acc
                    whileGo fuel (i + 1) acc'
              let mask := whileGo lanes 0 PReg.zero
              .running { next with sve := s.sve.setP pd.toNat mask }
          | .sveIndex bits zd zn zm =>
              let bitsNat := bits.toNat
              let lanes := s.sve.vl / bitsNat
              let lm := laneMaskN bitsNat
              let start := s.getReg zn &&& lm
              let step := s.getReg zm &&& lm
              let rec indexGo : Nat → Nat → ZReg → ZReg
                | 0, _, acc => acc
                | fuel + 1, i, acc =>
                    let v := (start + UInt64.ofNat i * step) &&& lm
                    indexGo fuel (i + 1) (acc.setLane bitsNat i v)
              let z := indexGo lanes 0 ZReg.zero
              .running { next with sve := s.sve.setZ zd z }
          | .svePredLogic op pd pg pn pm =>
              let r := svePredLogicApply op (s.sve.getP pg.toNat)
                (s.sve.getP pn.toNat) (s.sve.getP pm.toNat) s.sve.vl
              .running { next with sve := s.sve.setP pd.toNat r }
          | .svePredPerm kind bits pd pn pm =>
              let r := svePredPermute kind bits.toNat s.sve.vl
                (s.sve.getP pn.toNat) (s.sve.getP pm.toNat)
              .running { next with sve := s.sve.setP pd.toNat r }
          | .svePredRev bits pd pn =>
              let r := svePredRev bits.toNat s.sve.vl (s.sve.getP pn.toNat)
              .running { next with sve := s.sve.setP pd.toNat r }
          | .sveBrk isAfter pd pg pn =>
              let r := sveBrkMask isAfter s.sve.vl
                (s.sve.getP pg.toNat) (s.sve.getP pn.toNat)
              .running { next with sve := s.sve.setP pd.toNat r }
          | .sveShift kind bits zd zn amount =>
              let z := sveShiftZ kind bits.toNat s.sve.vl amount (s.sve.getZ zn)
              .running { next with sve := s.sve.setZ zd z }
          | .sveVarShift kind bits pg zd zm =>
              let pred := s.sve.getP pg.toNat
              let z := sveVarShiftZ kind bits.toNat s.sve.vl pred
                (s.sve.getZ zd) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .svePredShift kind bits pg zd amount =>
              let pred := s.sve.getP pg.toNat
              let z := svePredShiftZ kind bits.toNat s.sve.vl pred
                (s.sve.getZ zd) amount.toNat
              .running { next with sve := s.sve.setZ zd z }
          | .sveRoundShift unsigned bits pg zd amount =>
              let pred := s.sve.getP pg.toNat
              let z := sveRoundShiftZ unsigned bits.toNat s.sve.vl pred
                (s.sve.getZ zd) amount.toNat
              .running { next with sve := s.sve.setZ zd z }
          | .sveShiftAcc unsigned bits zd zn amount =>
              let z := sveRoundShiftAccZ unsigned bits.toNat s.sve.vl
                (s.sve.getZ zd) (s.sve.getZ zn) amount.toNat
              .running { next with sve := s.sve.setZ zd z }
          | .sveShiftInsert isSli bits zd zn amount =>
              let z := sveShiftInsertZ isSli bits.toNat s.sve.vl
                (s.sve.getZ zd) (s.sve.getZ zn) amount.toNat
              .running { next with sve := s.sve.setZ zd z }
          | .sveRshl unsigned bits pg zd zm =>
              let pred := s.sve.getP pg.toNat
              let z := sveRshlZ unsigned bits.toNat s.sve.vl pred
                (s.sve.getZ zd) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveQshl unsigned bits pg zd zm =>
              let pred := s.sve.getP pg.toNat
              let z := sveQshlZ unsigned bits.toNat s.sve.vl pred
                (s.sve.getZ zd) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveQrshl unsigned bits pg zd zm =>
              let pred := s.sve.getP pg.toNat
              let z := sveQrshlZ unsigned bits.toNat s.sve.vl pred
                (s.sve.getZ zd) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveAbd unsigned bits pg zd zm =>
              let pred := s.sve.getP pg.toNat
              let z := sveAbdZ unsigned bits.toNat s.sve.vl pred
                (s.sve.getZ zd) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .svePmul zd zn zm =>
              let z := svePmulZ s.sve.vl (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveTbl numTables zd zn zm =>
              let zn2 := s.sve.getZ (x (zn.val + 1))
              let z := sveTblZ s.sve.vl numTables (s.sve.getZ zn) zn2 (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveTbx bits zd zn zm =>
              let z := sveTbxZ bits.toNat s.sve.vl
                (s.sve.getZ zd) (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveMul bits zd zn zm =>
              let z := sveMulZ bits.toNat s.sve.vl (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveFpBin size op zd zn zm =>
              let z := sveFpBinZ (vecSizeBits size) s.sve.vl op
                (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveFdivr bits pg zd zm =>
              let pred := s.sve.getP pg.toNat
              let z := sveFdivrZ bits.toNat s.sve.vl pred
                (s.sve.getZ zd) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveFmulx bits pg zd zm =>
              let pred := s.sve.getP pg.toNat
              let z := sveFmulxZ bits.toNat s.sve.vl pred
                (s.sve.getZ zd) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveXar bits zd zm imm =>
              let z := sveXarZ bits.toNat s.sve.vl
                (s.sve.getZ zd) (s.sve.getZ zm) imm
              .running { next with sve := s.sve.setZ zd z }
          | .sveFabd bits pg zd zm =>
              let pred := s.sve.getP pg.toNat
              let z := sveFabdZ bits.toNat s.sve.vl pred
                (s.sve.getZ zd) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveInsr bits zd rn =>
              let z := sveInsrZ bits.toNat s.sve.vl (s.sve.getZ zd) (s.getReg rn)
              .running { next with sve := s.sve.setZ zd z }
          | .sveFpPredBin size op pg zd zm =>
              let pred := s.sve.getP pg.toNat
              let z := sveFpPredBinZ (vecSizeBits size) s.sve.vl op pred
                (s.sve.getZ zd) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveFpPair op size pg zd zm =>
              let pred := s.sve.getP pg.toNat
              let z := sveFpPairZ (vecSizeBits size) s.sve.vl op pred
                (s.sve.getZ zd) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveCmp kind bits pd pg zn zm =>
              let pred := s.sve.getP pg.toNat
              let r := sveCmpMask kind bits.toNat s.sve.vl pred
                (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setP pd.toNat r }
          | .sveCmpImm kind unsigned bits pd pg zn imm =>
              let pred := s.sve.getP pg.toNat
              let r := sveCmpImmMask kind unsigned bits.toNat s.sve.vl pred
                (s.sve.getZ zn) imm
              .running { next with sve := s.sve.setP pd.toNat r }
          | .sveCmpWide kind bits pd pg zn zm =>
              let pred := s.sve.getP pg.toNat
              let r := sveCmpWideMask kind bits.toNat s.sve.vl pred
                (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setP pd.toNat r }
          | .sveDiv unsigned bits pg zd zm =>
              let pred := s.sve.getP pg.toNat
              let r := sveDivZ unsigned bits.toNat s.sve.vl pred
                (s.sve.getZ zd) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd r }
          | .sveDupLane bits zd zn index =>
              let z := sveDupLaneZ bits.toNat s.sve.vl (s.sve.getZ zn) index
              .running { next with sve := s.sve.setZ zd z }
          | .sveMad isSub bits pg zdn zm za =>
              let pred := s.sve.getP pg.toNat
              let r := sveMadZ isSub bits.toNat s.sve.vl pred
                (s.sve.getZ zdn) (s.sve.getZ zm) (s.sve.getZ za)
              .running { next with sve := s.sve.setZ zdn r }
          | .sveMla isSub bits pg zd zn zm =>
              let pred := s.sve.getP pg.toNat
              let r := sveMlaZ isSub bits.toNat s.sve.vl pred
                (s.sve.getZ zd) (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd r }
          | .sveDot signed zd zn zm =>
              let r := sveDotZ signed s.sve.vl
                (s.sve.getZ zd) (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd r }
          | .sveMatch negate pd pg zn zm =>
              let p := sveMatchP negate s.sve.vl (s.sve.getP pg.toNat)
                (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setP pd.toNat p }
          | .sveNarrowShift round top bits zd zn amount =>
              let r := sveNarrowShiftZ round top bits.toNat s.sve.vl
                (s.sve.getZ zd) (s.sve.getZ zn) amount
              .running { next with sve := s.sve.setZ zd r }
          | .sveSatNarrowShift unsigned round top bits zd zn amount =>
              let r := sveSatNarrowShiftZ unsigned round top bits.toNat s.sve.vl
                (s.sve.getZ zd) (s.sve.getZ zn) amount
              .running { next with sve := s.sve.setZ zd r }
          | .sveSqshrun round top bits zd zn amount =>
              let r := sveSqshrunZ round top bits.toNat s.sve.vl
                (s.sve.getZ zd) (s.sve.getZ zn) amount
              .running { next with sve := s.sve.setZ zd r }
          | .sveSqxtn kind top bits zd zn =>
              let r := sveSqxtnZ kind top bits.toNat s.sve.vl
                (s.sve.getZ zd) (s.sve.getZ zn)
              .running { next with sve := s.sve.setZ zd r }
          | .sveAddhn round top bits zd zn zm =>
              let r := sveAddhnZ round top bits.toNat s.sve.vl
                (s.sve.getZ zd) (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd r }
          | .sveSubhn round top bits zd zn zm =>
              let r := sveSubhnZ round top bits.toNat s.sve.vl
                (s.sve.getZ zd) (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd r }
          | .sveSatAcc usqadd bits pg zd zm =>
              let pred := s.sve.getP pg.toNat
              let r := sveSatAccZ usqadd bits.toNat s.sve.vl pred
                (s.sve.getZ zd) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd r }
          | .sveSqUnary neg bits pg zd zn =>
              let pred := s.sve.getP pg.toNat
              let r := sveSqUnaryZ neg bits.toNat s.sve.vl pred
                (s.sve.getZ zd) (s.sve.getZ zn)
              .running { next with sve := s.sve.setZ zd r }
          | .sveHadd signed round bits pg zd zm =>
              let pred := s.sve.getP pg.toNat
              let r := sveHaddZ signed round bits.toNat s.sve.vl pred
                (s.sve.getZ zd) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd r }
          | .sveHsub signed reversed bits pg zd zm =>
              let pred := s.sve.getP pg.toNat
              let r := sveHsubZ signed reversed bits.toNat s.sve.vl pred
                (s.sve.getZ zd) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd r }
          | .svePair kind bits pg zd zm =>
              let pred := s.sve.getP pg.toNat
              let r := svePairZ kind bits.toNat s.sve.vl pred
                (s.sve.getZ zd) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd r }
          | .sveAddLongPair unsigned bits pg zd zn =>
              let pred := s.sve.getP pg.toNat
              let r := sveAddLongPairZ unsigned bits.toNat s.sve.vl pred
                (s.sve.getZ zd) (s.sve.getZ zn)
              .running { next with sve := s.sve.setZ zd r }
          | .svePmull top bits zd zn zm =>
              let r := svePmullZ top bits.toNat s.sve.vl
                (s.sve.getZ zd) (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd r }
          | .sveAba unsigned bits zd zn zm =>
              let r := sveAbaZ unsigned bits.toNat s.sve.vl
                (s.sve.getZ zd) (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd r }
          | .sveAbal unsigned top bits zd zn zm =>
              let r := sveAbalZ unsigned top bits.toNat s.sve.vl
                (s.sve.getZ zd) (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd r }
          | .sveAbdl unsigned top bits zd zn zm =>
              let r := sveAbdlZ unsigned top bits.toNat s.sve.vl
                (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd r }
          | .sveAddSubLong unsigned subtract top bits zd zn zm =>
              let r := sveAddSubLongZ unsigned subtract top bits.toNat s.sve.vl
                (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd r }
          | .sveAddSubLongBT subtract bits zd zn zm =>
              let r := sveAddSubLongBTZ subtract bits.toNat s.sve.vl
                (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd r }
          | .sveMulh signed bits zd zn zm =>
              let z := sveMulhZ signed bits.toNat s.sve.vl
                (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveSqdmulh rounding bits zd zn zm =>
              let z := sveSqdmulhZ rounding bits.toNat s.sve.vl
                (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveSqrdml isSub bits zd zn zm =>
              let z := sveSqrdmlZ isSub bits.toNat s.sve.vl
                (s.sve.getZ zd) (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveMlal unsigned subtract top bits zd zn zm =>
              let z := sveMlalZ unsigned subtract top bits.toNat s.sve.vl
                (s.sve.getZ zd) (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveMull unsigned top bits zd zn zm =>
              let z := sveMullZ unsigned top bits.toNat s.sve.vl
                (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveSqdmlal subtract top bits zd zn zm =>
              let z := sveSqdmlalZ subtract top bits.toNat s.sve.vl
                (s.sve.getZ zd) (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveSqdmull top bits zd zn zm =>
              let z := sveSqdmullZ top bits.toNat s.sve.vl
                (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveExt zd zm index =>
              let z := sveExtZ s.sve.vl (s.sve.getZ zd) (s.sve.getZ zm) index
              .running { next with sve := s.sve.setZ zd z }
          | .sveEor3 zd zm zk =>
              let z := sveEor3Z (s.sve.getZ zd) (s.sve.getZ zm) (s.sve.getZ zk)
              .running { next with sve := s.sve.setZ zd z }
          | .sveBitwise kind zd zm zk =>
              let z := sveBitwiseZ kind (s.sve.getZ zd) (s.sve.getZ zm) (s.sve.getZ zk)
              .running { next with sve := s.sve.setZ zd z }
          | .sveEorBT top bits zd zn zm =>
              let z := sveEorBTZ top bits.toNat s.sve.vl
                (s.sve.getZ zd) (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveHistcnt bits pg zd zn zm =>
              let pred := s.sve.getP pg.toNat
              let z := sveHistcntZ bits.toNat s.sve.vl pred
                (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveHistseg zd zn zm =>
              let z := sveHistsegZ s.sve.vl (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveCompact bits pg zd zn =>
              let pred := s.sve.getP pg.toNat
              let z := sveCompactZ bits.toNat s.sve.vl pred (s.sve.getZ zn)
              .running { next with sve := s.sve.setZ zd z }
          | .sveSplice bits pg zd zm =>
              let pred := s.sve.getP pg.toNat
              let z := sveSpliceZ bits.toNat s.sve.vl pred
                (s.sve.getZ zd) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveClast after bits pg zd zm =>
              let pred := s.sve.getP pg.toNat
              let z := sveClastZ after bits.toNat s.sve.vl pred
                (s.sve.getZ zd) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveIncDecP isDec bits xd pg =>
              let count := svePredCount bits.toNat s.sve.vl
                (s.sve.getP pg.toNat)
              let v := sveIncDecPVal isDec (s.getReg xd) count
              .running (next.setReg xd v)
          | .sveIncDecPSat unsigned isDec bits xd pg =>
              let count := svePredCount bits.toNat s.sve.vl
                (s.sve.getP pg.toNat)
              let v := sveIncDecPSatVal unsigned isDec (s.getReg xd) count
              .running (next.setReg xd v)
          | .sveIncDecPVecSat unsigned isDec bits zd pg =>
              let z := sveIncDecPVecSatZ unsigned isDec bits.toNat s.sve.vl
                (s.sve.getP pg.toNat) (s.sve.getZ zd)
              .running { next with sve := s.sve.setZ zd z }
          | .sveFexpa bits zd zn =>
              let z := sveFexpaZ bits.toNat s.sve.vl (s.sve.getZ zn)
              .running { next with sve := s.sve.setZ zd z }
          | .sveAesRound decrypt zd zm =>
              let z := sveAesRoundZ decrypt s.sve.vl
                (s.sve.getZ zd) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveAesMix inverse zd =>
              let z := sveAesMixZ inverse s.sve.vl (s.sve.getZ zd)
              .running { next with sve := s.sve.setZ zd z }
          | .sveSm4e zd zm =>
              let z := sveSm4RoundsZ false s.sve.vl
                (s.sve.getZ zd) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveSm4ekey zd zn zm =>
              let z := sveSm4RoundsZ true s.sve.vl
                (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveRax1 zd zn zm =>
              let z := sveRax1Z s.sve.vl (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveMmla kind zd zn zm =>
              let z := sveMmlaZ kind s.sve.vl
                (s.sve.getZ zd) (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveFmmla kind zda zn zm =>
              let z :=
                match kind with
                | .f16f32 => sveFmmlaF16Z s.sve.vl
                    (s.sve.getZ zda) (s.sve.getZ zn) (s.sve.getZ zm)
                | .f32 => sveFmmlaZ false s.sve.vl
                    (s.sve.getZ zda) (s.sve.getZ zn) (s.sve.getZ zm)
                | .f64 => sveFmmlaZ true s.sve.vl
                    (s.sve.getZ zda) (s.sve.getZ zn) (s.sve.getZ zm)
                | .fp8ToFp16 => sveFmmlaFp8F16Z s.sve.vl s.fpmr
                    (s.sve.getZ zda) (s.sve.getZ zn) (s.sve.getZ zm)
                | .fp8ToFp32 => sveFmmlaFp8F32Z s.sve.vl s.fpmr
                    (s.sve.getZ zda) (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zda z }
          | .sveBitperm kind bits zd zn zm =>
              let z := sveBitpermZ kind bits.toNat s.sve.vl
                (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveComplexAdd saturate rot270 bits zd zm =>
              let z := sveComplexAddZ saturate rot270 bits.toNat s.sve.vl
                (s.sve.getZ zd) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveFpDupImm predicated bits pg zd imm8 =>
              let z := sveFpDupImmZ predicated bits.toNat s.sve.vl
                (s.sve.getP pg.toNat) (s.sve.getZ zd) imm8
              .running { next with sve := s.sve.setZ zd z }
          | .sveAdcl subtract top bits zda zn zm =>
              let z := sveAdclZ subtract top bits.toNat s.sve.vl
                (s.sve.getZ zda) (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zda z }
          | .sveFcadd rot270 bits pg zd zm =>
              let pred := s.sve.getP pg.toNat
              let z := sveFcaddZ rot270 bits.toNat s.sve.vl pred
                (s.sve.getZ zd) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveFpWideningFma bf16 top zd zn zm =>
              let z := sveFpWideningFmaZ bf16 top s.sve.vl
                (s.sve.getZ zd) (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveFpWideningFms bf16 top zd zn zm =>
              let z := sveFpWideningFmsZ bf16 top s.sve.vl
                (s.sve.getZ zd) (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveBfDot op zd zn zm =>
              let z :=
                match op with
                | .vectors => sveBfDotZ s.sve.vl
                    (s.sve.getZ zd) (s.sve.getZ zn) (s.sve.getZ zm)
                | .indexed index =>
                    sveBfDotIndexedZ index.toNat s.sve.vl
                      (s.sve.getZ zd) (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveBfMmla zd zn zm =>
              let z := sveBfMmlaZ s.sve.vl
                (s.sve.getZ zd) (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveBfCvt nt pg zd zn =>
              let pred := s.sve.getP pg.toNat
              let z := sveBfCvtZ nt s.sve.vl pred
                (s.sve.getZ zd) (s.sve.getZ zn)
              .running { next with sve := s.sve.setZ zd z }
          | .sveFpCvtNt narrowBits pg zd zn =>
              let pred := s.sve.getP pg.toNat
              let z := sveFpCvtNtZ narrowBits.toNat s.sve.vl pred
                (s.sve.getZ zd) (s.sve.getZ zn)
              .running { next with sve := s.sve.setZ zd z }
          | .sveFpCvtLt wideBits pg zd zn =>
              let pred := s.sve.getP pg.toNat
              let z := sveFpCvtLtZ wideBits.toNat s.sve.vl pred
                (s.sve.getZ zd) (s.sve.getZ zn)
              .running { next with sve := s.sve.setZ zd z }
          | .sveFpCvtX pg zd zn =>
              let pred := s.sve.getP pg.toNat
              let z := sveFpCvtXZ s.sve.vl pred
                (s.sve.getZ zd) (s.sve.getZ zn)
              .running { next with sve := s.sve.setZ zd z }
          | .sveComplexMla saturate bits rot zd zn zm =>
              let z := sveComplexMlaZ saturate rot bits.toNat s.sve.vl
                (s.sve.getZ zd) (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveFcmla bits rot pg zda zn zm =>
              let pred := s.sve.getP pg.toNat
              let z := sveFcmlaZ bits.toNat s.sve.vl rot pred
                (s.sve.getZ zda) (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zda z }
          | .sveMovprfx bits pg merge zd zn =>
              let pred := s.sve.getP pg.toNat
              let z := sveMovprfxZ bits.toNat s.sve.vl pred merge
                (s.sve.getZ zd) (s.sve.getZ zn)
              .running { next with sve := s.sve.setZ zd z }
          | .sveMovprfxUnpred zd zn =>
              let z := s.sve.getZ zn
              .running { next with sve := s.sve.setZ zd z }
          | .svePerm kind bits zd zn zm =>
              let z := svePermuteZ kind bits.toNat s.sve.vl
                (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveRev bits zd zn =>
              let z := sveRevZ bits.toNat s.sve.vl (s.sve.getZ zn)
              .running { next with sve := s.sve.setZ zd z }
          | .sveSel (.single bits pg zd zn zm) =>
              let pred := s.sve.getP pg.toNat
              let z := sveSelZ bits.toNat s.sve.vl pred
                (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveSel (.multi bits nreg pn zd zn zm) =>
              let raw := (s.sve.getP pn.toNat).getWord 0 &&& 0xFFFF
              let sve' := sveSelMultiState bits.toNat nreg.toNat s.sve.vl
                raw zd zn zm s.sve
              .running { next with sve := sve' }
          | .svePredCount (.cntp bits xd pg pn) =>
              let n := sveCntpVal bits.toNat s.sve.vl
                (s.sve.getP pg.toNat) (s.sve.getP pn.toNat)
              .running (next.setReg xd (UInt64.ofNat n))
          | .svePredCount (.cntpCounter bits xd pn width) =>
              let raw := (s.sve.getP pn.toNat).getWord 0 &&& 0xFFFF
              let n := sveCntpCounterVal bits.toNat s.sve.vl width.toNat raw
              .running (next.setReg xd (UInt64.ofNat n))
          | .svePredCount (.pext bits pd pn part pair) =>
              let raw := (s.sve.getP pn.toNat).getWord 0 &&& 0xFFFF
              let bitsNat := bits.toNat
              let p0 := svePextMask bitsNat s.sve.vl
                (if pair then part.toNat * 2 else part.toNat) raw
              let s1 := s.sve.setP pd.toNat p0
              if pair then
                let p1 := svePextMask bitsNat s.sve.vl (part.toNat * 2 + 1) raw
                let s2 := s1.setP ((pd.toNat + 1) % 16) p1
                .running { next with sve := s2 }
              else
                .running { next with sve := s1 }
          | .svePredCount (.whileCounter signed orEqual lowToHigh bits width pn rn rm) =>
              let elements := width.toNat * (s.sve.vl / bits.toNat)
              let count := sveWhileCounterCount signed orEqual lowToHigh
                (s.getReg rn) (s.getReg rm) elements
              let invert := !lowToHigh
              let raw := encodePredCount bits.toNat elements count invert
              let flags := svePredCountFlags elements count invert
              let p := PReg.zero.setWord 0 raw
              .running { next with sve := s.sve.setP pn.toNat p, flags := flags }
          | .sveRdvl xd imm6 =>
              let delta := sextBits imm6 6 * Int.ofNat (s.sve.vl / 8)
              .running (next.setReg xd (UInt64.ofInt delta))
          | .sveAddvl xd xn imm6 =>
              let delta := sextBits imm6 6 * Int.ofNat (s.sve.vl / 8)
              let base := s.getReg xn true
              .running (next.setReg xd (base + UInt64.ofInt delta) true)
          | .sveSatArith kind bits zd zn zm =>
              let z := sveSatArithZ kind bits.toNat s.sve.vl
                (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveUnpk signed high bits zd zn =>
              let z := sveUnpkZ signed high bits.toNat s.sve.vl (s.sve.getZ zn)
              .running { next with sve := s.sve.setZ zd z }
          | .sveCount isIncDec isDec bits rd pattern mulMinus1 =>
              let bitsNat := bits.toNat
              let lanes := s.sve.vl / bitsNat
              let pat := pattern.toNat
              let active :=
                if pat == 31 then lanes
                else if pat == 0 then min lanes 1
                else min lanes pat
              let count := active * (mulMinus1.toNat + 1)
              if isIncDec then
                let delta := UInt64.ofNat count
                let old := s.getReg rd
                let v := if isDec then old - delta else old + delta
                .running (next.setReg rd v)
              else
                .running (next.setReg rd (UInt64.ofNat count))
          | .sveContigScalar isStore bits zt rn rm pg =>
              let shift := if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let addr := s.getReg rn true + lsl64 (s.getReg rm) shift
              let pred := s.sve.getP pg.toNat
              if isStore then
                let mem' := sveStoreContigMem (s.sve.getZ zt) s.mem addr pred
                  bits.toNat s.sve.vl
                .running { next with mem := mem' }
              else
                let z := sveLoadContigZ s.mem addr pred bits.toNat s.sve.vl
                .running { next with sve := s.sve.setZ zt z }
          | .sveContigNtScalar isStore bits zt rn rm pg =>
              let shift := if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let addr := s.getReg rn true + lsl64 (s.getReg rm) shift
              let pred := s.sve.getP pg.toNat
              if isStore then
                let mem' := sveStoreContigMem (s.sve.getZ zt) s.mem addr pred
                  bits.toNat s.sve.vl
                .running { next with mem := mem' }
              else
                let z := sveLoadContigZ s.mem addr pred bits.toNat s.sve.vl
                .running { next with sve := s.sve.setZ zt z }
          | .sveFpFma kind bits pg zd zn zm =>
              let pred := s.sve.getP pg.toNat
              let z := sveFpFmaZ kind bits.toNat s.sve.vl pred
                (s.sve.getZ zd) (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveFpCmp kind bits pd pg zn zm =>
              let pred := s.sve.getP pg.toNat
              let r := sveFpCmpMask kind bits.toNat s.sve.vl pred
                (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setP pd.toNat r }
          | .sveFpCmpZero kind bits pd pg zn =>
              let pred := s.sve.getP pg.toNat
              let r := sveFpCmpZeroMask kind bits.toNat s.sve.vl pred
                (s.sve.getZ zn)
              .running { next with sve := s.sve.setP pd.toNat r }
          | .smeControl start sm za =>
              let cur := s.sme.svcr
              let mask : UInt64 :=
                (if sm then (1 : UInt64) else 0) |||
                (if za then (2 : UInt64) else 0)
              let value := (cur &&& ~~~mask) ||| (if start then mask else 0)
              let updated := s.writeSvcr value
              .running { next with
                sve := updated.sve, fp := updated.fp, sme := updated.sme }
          | .smeZeroZa =>
              .running { next with sme := s.sme.zeroZa }
          | .smeZeroZt0 =>
              .running { next with sme := { s.sme with zt0 := ZReg.zero } }
          | .smeMova toZa bits vertical tile wv imm pg z =>
              let pred := s.sve.getP pg.toNat
              let wvVal := (s.getReg wv).toNat
              if toZa then
                let sme' := smeMovaWrite vertical bits.toNat s.sve.vl tile.toNat
                  wvVal imm.toNat pred s.sme (s.sve.getZ z)
                .running { next with sme := sme' }
              else
                let z' := smeMovaReadZ vertical bits.toNat s.sve.vl tile.toNat
                  wvVal imm.toNat pred s.sme (s.sve.getZ z)
                .running { next with sve := s.sve.setZ z z' }
          | .smeZaMem isLoad bits vertical tile wv imm pg rn rm =>
              let pred := s.sve.getP pg.toNat
              let wvVal := ((s.getReg wv) &&& 0xFFFFFFFF).toNat
              let base := s.getReg rn true
              let moffs := s.getReg rm
              let shift : Nat :=
                if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else if bits == 64 then 3 else 4
              let addr := base + (moffs <<< UInt64.ofNat shift)
              if isLoad then
                let sme' := smeLoadZa vertical bits.toNat s.sve.vl tile.toNat
                  wvVal imm.toNat pred s.sme s.mem addr
                .running { next with sme := sme' }
              else
                let mem' := smeStoreZa vertical bits.toNat s.sve.vl tile.toNat
                  wvVal imm.toNat pred s.sme s.mem addr
                .running { next with mem := mem' }
          | .smeMovaz bits vertical tile wv imm z =>
              let wvVal := (s.getReg wv).toNat
              let z' := smeMovazZ vertical bits.toNat s.sve.vl tile.toNat
                wvVal imm.toNat s.sme
              .running { next with sve := s.sve.setZ z z' }
          | .smeZtOp op =>
              match op with
              | .loadMem rn =>
                  let addr := s.getReg rn
                  let zt := smeLoadZt0Z s.mem addr
                  .running { next with sme := { s.sme with zt0 := zt } }
              | .storeMem rn =>
                  let addr := s.getReg rn
                  let mem' := smeStoreZt0Mem s.sme.zt0 s.mem addr
                  .running { next with mem := mem' }
              | .arrayMem isStore wv offset rn =>
                  let svl := s.effectiveStreamingVl
                  let wvVal := ((s.getReg wv) &&& 0xFFFFFFFF).toNat
                  let base := s.getReg rn true
                  if isStore then
                    let mem' := smeArrayStoreMem svl wvVal offset.toNat
                      s.sme s.mem base
                    .running { next with mem := mem' }
                  else
                    let sme' := smeArrayLoadState svl wvVal offset.toNat
                      s.sme s.mem base
                    .running { next with sme := sme' }
              | .mop4 kind bits srcBits nreg mreg zn zm da =>
                  let sme' := smeMop4State kind bits.toNat srcBits.toNat
                    nreg.toNat mreg.toNat s.sve.vl zn.val zm.val da.toNat
                    s.sve s.sme
                  .running { next with sme := sme' }
              | .stmopa kind srcBits zn zm zk index da =>
                  let sme' := smeStmopaState kind srcBits.toNat s.sve.vl
                    zn.val zm.val zk.val index.toNat da.toNat s.sve s.sme
                  .running { next with sme := sme' }
              | .tmop kind zn zm zk index da =>
                  let sme' := smeTmopFpState kind s.sve.vl
                    zn.val zm.val zk.val index.toNat da.toNat s.sve s.sme
                  .running { next with sme := sme' }
              | .fpMop4 isBf isSub widening srcBits bits nreg mreg zn zm da =>
                  let sme' := smeFpMop4State isBf isSub widening
                    srcBits.toNat bits.toNat nreg.toNat mreg.toNat s.sve.vl
                    zn.val zm.val da.toNat s.sve s.sme
                  .running { next with sme := sme' }
              | .fp8Mop4 bits nreg mreg zn zm da =>
                  let sme' := smeFp8Mop4State bits.toNat s.sve.vl
                    nreg.toNat mreg.toNat zn.val zm.val da.toNat s.fpmr
                    s.sve s.sme
                  .running { next with sme := sme' }
              | .fp8Tmop bits zn zm zk index da =>
                  let sme' := smeFp8TmopState bits.toNat s.sve.vl
                    zn.val zm.val zk.val index.toNat da.toNat s.fpmr
                    s.sve s.sme
                  .running { next with sme := sme' }
              | .bmop isSub tile pg1 pg2 zn zm =>
                  let pred1 := s.sve.getP pg1.toNat
                  let pred2 := s.sve.getP pg2.toNat
                  let sme' := smeBmopa isSub s.sve.vl tile.toNat
                    pred1 pred2 (s.sve.getZ zn) (s.sve.getZ zm) s.sme
                  .running { next with sme := sme' }
              | .aes2 decrypt nreg dn zm index =>
                  let sve' := sveAes2State decrypt nreg.toNat s.sve.vl
                    dn.val zm.val index.toNat s.sve
                  .running { next with sve := sve' }
              | .fp8Mopa bits tile pg1 pg2 zn zm =>
                  let sme' := smeFp8MopaState bits.toNat s.sve.vl
                    tile.toNat pg1.toNat pg2.toNat zn.val zm.val s.fpmr
                    s.sve s.sme
                  .running { next with sme := sme' }
              | .fvdot kind wv offset zn zm index =>
                  let wvVal := ((s.getReg wv) &&& 0xFFFFFFFF).toNat
                  let sme' := smeFvdotState kind s.sve.vl wvVal
                    offset.toNat zn.val zm.val index.toNat s.fpmr
                    s.sve s.sme
                  .running { next with sme := sme' }
              | .vdot kind wv offset zn zm index =>
                  let wvVal := ((s.getReg wv) &&& 0xFFFFFFFF).toNat
                  let sme' := smeVdotState kind s.sve.vl wvVal
                    offset.toNat zn.val zm.val index.toNat s.sve s.sme
                  .running { next with sme := sme' }
              | .fp8Cvt kind zd zn =>
                  let sve' := smeFp8CvtState kind s.sve.vl
                    zd.val zn.val s.fpmr s.sve
                  .running { next with sve := sve' }
              | .fp8Widen kind zd zn =>
                  let sve' := smeFp8WidenState kind s.sve.vl
                    zd.val zn.val s.fpmr s.sve
                  .running { next with sve := sve' }
              | .brk imm16 =>
                  if (imm16 &&& 0x10000) != 0 then
                    .fault "HLT undefined without halting debug"
                  else .running next
              | .msrTcoImm imm =>
                  .running { next with tco := (imm &&& 1) != 0 }
              | .condFlag op =>
                  let f :=
                    match op with
                    | .cfinv => next.flags.cfinv
                    | .axflag => next.flags.axflag
                    | .xaflag => next.flags.xaflag
                  .running (next.setFlags f)
              | .atOp op rt => .atOp next op rt
              | .rcw op is128 soft acquire release rs rt rt2 rn =>
                  .rcw next op is128 soft acquire release rs rt rt2 rn
              | .ldiapp is64 postindex rt rt2 rn =>
                  let base := s.getReg rn true
                  let bytes : Nat := if is64 then 8 else 4
                  let mask : UInt64 := if is64 then 0xFFFFFFFFFFFFFFFF else 0xFFFFFFFF
                  let v1 := readLeAux s.mem base bytes 0 &&& mask
                  let v2 := readLeAux s.mem (base + UInt64.ofNat bytes) bytes 0 &&& mask
                  let next1 := (next.setReg rt v1).setReg rt2 v2
                  let next2 :=
                    if postindex then
                      next1.setReg rn (base + UInt64.ofNat (2 * bytes)) true
                    else next1
                  .running next2
              | .stilp is64 preindex rt rt2 rn =>
                  let base := s.getReg rn true
                  let bytes : Nat := if is64 then 8 else 4
                  let mask : UInt64 := if is64 then 0xFFFFFFFFFFFFFFFF else 0xFFFFFFFF
                  let addr :=
                    if preindex then base - UInt64.ofNat (2 * bytes) else base
                  let mem1 := writeLeAux s.mem addr (s.getReg rt &&& mask) bytes 0
                  let mem2 := writeLeAux mem1 (addr + UInt64.ofNat bytes)
                    (s.getReg rt2 &&& mask) bytes 0
                  let next1 :=
                    if preindex then next.setReg rn addr true else next
                  .running { next1 with mem := mem2 }
              | .unprivAtomicOp bits op acquire release rs rt rn =>
                  let addr := s.getReg rn true
                  let bytes := (bits / 8).toNat
                  let mask := laneMaskN bits.toNat
                  let old := readLeAux s.mem addr bytes 0
                  let operand := s.getReg rs &&& mask
                  let newVal : UInt64 :=
                    match op with
                    | .ldadd => (old + operand) &&& mask
                    | .ldclr => (old &&& ~~~operand) &&& mask
                    | .ldset => (old ||| operand) &&& mask
                    | .swp => operand &&& mask
                    | _ => old
                  let mem' := writeLeAux s.mem addr newVal bytes 0
                  .running { (next.setReg rt old) with mem := mem' }
              | .unprivCas isPair acquire release rs rt rn =>
                  let addr := s.getReg rn true
                  if !isPair then
                    let old := readLeAux s.mem addr 8 0
                    let expected := s.getReg rs
                    let next1 := next.setReg rs old
                    if old == expected then
                      let mem' := writeLeAux s.mem addr (s.getReg rt) 8 0
                      .running { next1 with mem := mem' }
                    else .running next1
                  else
                    let oldLo := readLeAux s.mem addr 8 0
                    let oldHi := readLeAux s.mem (addr + 8) 8 0
                    let rs1 := x (rs.val + 1)
                    let rt1 := x (rt.val + 1)
                    let mem' :=
                      if oldLo == s.getReg rs && oldHi == s.getReg rs1 then
                        let m1 := writeLeAux s.mem addr (s.getReg rt) 8 0
                        writeLeAux m1 (addr + 8) (s.getReg rt1) 8 0
                      else s.mem
                    let next1 := (next.setReg rs oldLo).setReg rs1 oldHi
                    .running { next1 with mem := mem' }
              | .unprivExclLoad bits rt rn =>
                  let addr := s.getReg rn true
                  let bytes := (bits / 8).toNat
                  let raw := readLeAux s.mem addr bytes 0
                  let next1 := next.setReg rt raw
                  .running { next1 with exclusive := some addr }
              | .unprivExclLoadPlain bits rt rn =>
                  let addr := s.getReg rn true
                  let bytes := (bits / 8).toNat
                  let raw := readLeAux s.mem addr bytes 0
                  let next1 := next.setReg rt raw
                  .running { next1 with exclusive := some addr }
              | .unprivPair isLoad mode rt rt2 rn imm7 =>
                  let base := s.getReg rn true
                  let addr := pairAddress base imm7
                  let memAddr := if mode == .post then base else addr
                  if isLoad then
                    let next1 := next.setReg rt (s.mem.read64 memAddr)
                    let next2 := next1.setReg rt2 (s.mem.read64 (memAddr + 8))
                    if mode == .offset || mode == .noAlloc then
                      .running next2
                    else .running (next2.setReg rn addr true)
                  else
                    let mem1 := s.mem.write64 memAddr (s.getReg rt)
                    let mem2 := mem1.write64 (memAddr + 8) (s.getReg rt2)
                    if mode == .offset || mode == .noAlloc then
                      .running { next with mem := mem2 }
                    else
                      .running { (next.setReg rn addr true) with mem := mem2 }
              | .cmpBrImm is64 cc imm6 imm9 rt =>
                  if cmpBrImmHolds cc is64 (s.getReg rt) imm6 then
                    .running { next with pc := branchTarget s.pc imm9 9 }
                  else .running next
              | .cmpBrReg is64 cc rm imm9 rt =>
                  if cmpBrRegHolds cc (if is64 then 64 else 32)
                      (s.getReg rt) (s.getReg rm) then
                    .running { next with pc := branchTarget s.pc imm9 9 }
                  else .running next
              | .cmpBrSmall isHalf cc rm imm9 rt =>
                  if cmpBrRegHolds cc (if isHalf then 16 else 8)
                      (s.getReg rt) (s.getReg rm) then
                    .running { next with pc := branchTarget s.pc imm9 9 }
                  else .running next
              | .tlbip isVa isInner rt rt2 =>
                  .tlbip next isVa isInner rt rt2
              | .tlbipOp op2 isInner rt rt2 =>
                  .tlbipOp next op2 isInner rt rt2
              | .trcit _ => .running next
              | .bfm rd rn immr imms =>
                  .running (next.setReg rd
                    (bfmValue (s.getReg rd) (s.getReg rn) immr imms))
              | .bfmW rd rn immr imms =>
                  .running (next.setReg rd
                    (bfmValue32 (s.getReg rd).toUInt32 (s.getReg rn).toUInt32
                      immr imms).toUInt64)
              | .vFp8Fmlall isElem sel index vd vn vm =>
                  let out := vFp8FmlallResult isElem sel.toNat index.toNat
                    s.fpmr (s.fp.getV vd) (s.fp.getV vn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV vd out }
              | .vUnsignedEstimate isSqrt q vd vn =>
                  .running { next with fp :=
                    vUnsignedEstimateResult isSqrt q vd vn s.fp }
              | .addPl xd xn imm6 =>
                  let delta := sextBits imm6 6 * Int.ofNat (s.sve.vl / 64)
                  let base := s.getReg xn true
                  .running (next.setReg xd (base + UInt64.ofInt delta) true)
              | .svePtrues bits pattern pd =>
                  let p := svePtrueMask pattern bits.toNat s.sve.vl
                  let flags := svePredTestFlags p p bits.toNat s.sve.vl
                  .running { next with
                    sve := s.sve.setP pd.toNat p, flags := flags }
              | .sveCnot merging bits pg zd zn =>
                  let pred := s.sve.getP pg.toNat
                  let z := sveCnotZ merging bits.toNat s.sve.vl pred
                    (s.sve.getZ zd) (s.sve.getZ zn)
                  .running { next with sve := s.sve.setZ zd z }
              | .svePredUnpk hi pd pn =>
                  let r := svePredUnpkMask hi s.sve.vl (s.sve.getP pn.toNat)
                  .running { next with sve := s.sve.setP pd.toNat r }
              | .sveLastp bits xd pg pn =>
                  let idx := sveLastpIndex bits.toNat s.sve.vl
                    (s.sve.getP pg.toNat) (s.sve.getP pn.toNat)
                  .running (next.setReg xd (UInt64.ofInt idx))
              | .sveFpPredImm op size immOne pg zd =>
                  let pred := s.sve.getP pg.toNat
                  let z := sveFpPredImmZ op (vecSizeBits size) s.sve.vl
                    immOne pred (s.sve.getZ zd)
                  .running { next with sve := s.sve.setZ zd z }
              | .sveFpSubr size pg zd zm =>
                  let pred := s.sve.getP pg.toNat
                  let z := sveFpSubrZ (vecSizeBits size) s.sve.vl pred
                    (s.sve.getZ zd) (s.sve.getZ zm)
                  .running { next with sve := s.sve.setZ zd z }
              | .sveVarShiftRev kind bits pg zd zm =>
                  let pred := s.sve.getP pg.toNat
                  let z := sveVarShiftRevZ kind bits.toNat s.sve.vl pred
                    (s.sve.getZ zd) (s.sve.getZ zm)
                  .running { next with sve := s.sve.setZ zd z }
              | .sveDivRev unsigned bits pg zd zm =>
                  let pred := s.sve.getP pg.toNat
                  let z := sveDivRevZ unsigned bits.toNat s.sve.vl pred
                    (s.sve.getZ zd) (s.sve.getZ zm)
                  .running { next with sve := s.sve.setZ zd z }
              | .sveAsrd bits pg zd amount =>
                  let pred := s.sve.getP pg.toNat
                  let z := sveAsrdZ bits.toNat s.sve.vl pred
                    (s.sve.getZ zd) amount.toNat
                  .running { next with sve := s.sve.setZ zd z }
              | .sveCmlaIdx bits index rot zda zn zm =>
                  let z := sveCmlaIdxZ bits.toNat s.sve.vl index rot
                    (s.sve.getZ zda) (s.sve.getZ zn) (s.sve.getZ zm)
                  .running { next with sve := s.sve.setZ zda z }
              | .sveSqrdcmlaIdx bits index rot zda zn zm =>
                  let z := sveSqrdcmlaIdxZ bits.toNat s.sve.vl index rot
                    (s.sve.getZ zda) (s.sve.getZ zn) (s.sve.getZ zm)
                  .running { next with sve := s.sve.setZ zda z }
              | .sveRshlRev unsigned bits pg zd zm =>
                  let pred := s.sve.getP pg.toNat
                  let z := sveRshlRevZ unsigned bits.toNat s.sve.vl pred
                    (s.sve.getZ zd) (s.sve.getZ zm)
                  .running { next with sve := s.sve.setZ zd z }
              | .sveQshlRev unsigned bits pg zd zm =>
                  let pred := s.sve.getP pg.toNat
                  let z := sveQshlRevZ unsigned bits.toNat s.sve.vl pred
                    (s.sve.getZ zd) (s.sve.getZ zm)
                  .running { next with sve := s.sve.setZ zd z }
              | .sveQrshlRev unsigned bits pg zd zm =>
                  let pred := s.sve.getP pg.toNat
                  let z := sveQrshlRevZ unsigned bits.toNat s.sve.vl pred
                    (s.sve.getZ zd) (s.sve.getZ zm)
                  .running { next with sve := s.sve.setZ zd z }
              | .sveRevWithin swBits zeroing bits pg zd zn =>
                  let pred := s.sve.getP pg.toNat
                  let z := sveRevWithinZ swBits.toNat bits.toNat s.sve.vl
                    zeroing pred (s.sve.getZ zd) (s.sve.getZ zn)
                  .running { next with sve := s.sve.setZ zd z }
              | .sveShiftLong unsigned top bits zd zn amount =>
                  let z := sveShiftLongZ unsigned top bits.toNat s.sve.vl
                    (s.sve.getZ zd) (s.sve.getZ zn) amount.toNat
                  .running { next with sve := s.sve.setZ zd z }
              | .sveFpCvtXnt zeroing pg zd zn =>
                  let pred := s.sve.getP pg.toNat
                  let z := sveFpCvtXntZ s.sve.vl zeroing pred
                    (s.sve.getZ zd) (s.sve.getZ zn)
                  .running { next with sve := s.sve.setZ zd z }
              | .sveSqdmLongBT subtract bits zda zn zm =>
                  let z := sveSqdmLongBTZ subtract bits.toNat s.sve.vl
                    (s.sve.getZ zda) (s.sve.getZ zn) (s.sve.getZ zm)
                  .running { next with sve := s.sve.setZ zda z }
              | .sveSatIncDecScalar unsigned isDec bits sf64 rd imm4 pattern =>
                  let v := sveSatIncDecScalarVal unsigned isDec bits.toNat sf64
                    s.sve.vl (s.getReg rd) imm4 pattern
                  .running (next.setReg rd v)
              | .sveSatIncDecVec unsigned isDec bits zd imm4 pattern =>
                  let z := sveSatIncDecVecZ unsigned isDec bits.toNat s.sve.vl
                    (s.sve.getZ zd) imm4 pattern
                  .running { next with sve := s.sve.setZ zd z }
              | .svePredSubr bits pg zd zm =>
                  let pred := s.sve.getP pg.toNat
                  let z := svePredSubrZ bits.toNat s.sve.vl pred
                    (s.sve.getZ zd) (s.sve.getZ zm)
                  .running { next with sve := s.sve.setZ zd z }
              | .sveImmSubr shift8 bits zd imm8 =>
                  let z := sveImmSubrZ shift8 bits.toNat s.sve.vl imm8
                    (s.sve.getZ zd)
                  .running { next with sve := s.sve.setZ zd z }
              | .sveSatSubr unsigned bits pg zd zm =>
                  let pred := s.sve.getP pg.toNat
                  let z := sveSatSubrZ unsigned bits.toNat s.sve.vl pred
                    (s.sve.getZ zd) (s.sve.getZ zm)
                  .running { next with sve := s.sve.setZ zd z }
              | .sveFirstp bits xd pg pn =>
                  let idx := sveFirstpIndex bits.toNat s.sve.vl
                    (s.sve.getP pg.toNat) (s.sve.getP pn.toNat)
                  .running (next.setReg xd (UInt64.ofInt idx))
              | .smeExt (.mlalIdx unsigned subtract top bits zda zn zm index) =>
                  let z := sveMlalIdxZ unsigned subtract top bits.toNat
                    s.sve.vl index (s.sve.getZ zda) (s.sve.getZ zn)
                    (s.sve.getZ zm)
                  .running { next with sve := s.sve.setZ zda z }
              | .smeExt (.sqdmlalIdx subtract top bits zda zn zm index) =>
                  let z := sveSqdmlalIdxZ subtract top bits.toNat s.sve.vl
                    index (s.sve.getZ zda) (s.sve.getZ zn) (s.sve.getZ zm)
                  .running { next with sve := s.sve.setZ zda z }
              | .smeExt (.sveBfUnpred kind zd zn zm) =>
                  let z := sveBfUnpredZ kind s.sve.vl
                    (s.sve.getZ zd) (s.sve.getZ zn) (s.sve.getZ zm)
                  .running { next with sve := s.sve.setZ zd z }
              | .smeExt (.sveBfPred kind pg zdn zm) =>
                  let z := sveBfPredZ kind s.sve.vl (s.sve.getP pg.toNat)
                    (s.sve.getZ zdn) (s.sve.getZ zm)
                  .running { next with sve := s.sve.setZ zdn z }
              | .smeExt (.sveBfFma isSub pg zda zn zm) =>
                  let z := sveBfFmaZ isSub s.sve.vl (s.sve.getP pg.toNat)
                    (s.sve.getZ zda) (s.sve.getZ zn) (s.sve.getZ zm)
                  .running { next with sve := s.sve.setZ zda z }
              | .smeExt (.sveBfFmaIdx isSub index zda zn zm) =>
                  let z := sveBfFmaIdxZ isSub index.toNat s.sve.vl
                    (s.sve.getZ zda) (s.sve.getZ zn) (s.sve.getZ zm)
                  .running { next with sve := s.sve.setZ zda z }
              | .smeExt (.udf imm16) =>
                  .fault s!"UDF #{imm16} permanently undefined"
              | .smeExt (.dcps level imm16) =>
                  .fault s!"DCPS{level} #{imm16} undefined in non-debug state"
              | .smeExt (.drps) =>
                  .fault "DRPS undefined in non-debug state"
              | .smeExt (.apas _) =>
                  .running next
              | .smeExt (.sveCtermne bits rn rm) =>
                  let mask := laneMaskN bits.toNat
                  let neq := (s.getReg rn &&& mask) != (s.getReg rm &&& mask)
                  let flags := { next.flags with
                    n := neq
                    v := if neq then false else !next.flags.c }
                  .running (next.setFlags flags)
              | .smeExt (.sveCountVec isDec bits zd pattern imm4) =>
                  let z := sveCountVecZ isDec bits.toNat s.sve.vl
                    imm4.toNat pattern.toNat (s.sve.getZ zd)
                  .running { next with sve := s.sve.setZ zd z }
              | .smeExt (.vFp8CvtW bf16 src2 upper vd vn) =>
                  let out := vFp8CvtWResult bf16 src2 upper s.fpmr
                    (s.fp.getV vn)
                  .running { next with fp := s.fp.setV vd out }
              | .smeExt (.vFp8Narrow16 q vd vn vm) =>
                  let out := vFp8Narrow16Result q s.fpmr
                    (s.fp.getV vn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV vd out }
              | .smeExt (.vFp8Narrow32 q vd vn vm) =>
                  let out := vFp8Narrow32Result q s.fpmr
                    (s.fp.getV vd) (s.fp.getV vn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV vd out }
              | .smeExt (.vFp8Fmmla is16 vd vn vm) =>
                  let zda := vregToZreg (s.fp.getV vd)
                  let zn := vregToZreg (s.fp.getV vn)
                  let zm := vregToZreg (s.fp.getV vm)
                  let z :=
                    if is16 then sveFmmlaFp8F16Z 128 s.fpmr zda zn zm
                    else sveFmmlaFp8F32Z 128 s.fpmr zda zn zm
                  .running { next with fp := s.fp.setV vd (zregToVreg z) }
              | .smeExt (.vFp8Dot is16 isElem q index vd vn vm) =>
                  let out := vFp8DotResult is16 isElem q index.toNat s.fpmr
                    (s.fp.getV vd) (s.fp.getV vn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV vd out }
              | .smeExt (.sveExpand bits pg zd zn) =>
                  let pred := s.sve.getP pg.toNat
                  let z := sveExpandZ bits.toNat s.sve.vl pred
                    (s.sve.getZ zn)
                  .running { next with sve := s.sve.setZ zd z }
              | .smeExt (.sveFpWideningFmaIdx bf16 sub top index zda zn zm) =>
                  let z := sveFpWideningFmaIdxZ bf16 sub top index.toNat
                    s.sve.vl (s.sve.getZ zda) (s.sve.getZ zn) (s.sve.getZ zm)
                  .running { next with sve := s.sve.setZ zda z }
              | .smeExt (.sveFp8Fmlal top indexed index zda zn zm) =>
                  let z := sveFp8FmlalZ top indexed index.toNat s.sve.vl
                    s.fpmr (s.sve.getZ zda) (s.sve.getZ zn) (s.sve.getZ zm)
                  .running { next with sve := s.sve.setZ zda z }
              | .smeExt (.sveFdot kind indexed index zda zn zm) =>
                  let z := sveFdotZ kind indexed index.toNat s.sve.vl s.fpmr
                    (s.sve.getZ zda) (s.sve.getZ zn) (s.sve.getZ zm)
                  .running { next with sve := s.sve.setZ zda z }
              | .smeExt (.atomicFp isStore op bits acquire release rs rt rn) =>
                  let addr := s.getReg rn true
                  let nbytes := (bits / 8).toNat
                  let mask := laneMaskN bits.toNat
                  let old := readLeAux s.mem addr nbytes 0
                  let operand : UInt64 :=
                    if bits == 16 then (s.fp.getH rs).toUInt64
                    else if bits == 32 then (s.fp.getS rs).toUInt64
                    else s.fp.getD rs
                  let newVal := fpAtomicOpLane op bits.toNat old
                    (operand &&& mask)
                  let mem' := writeLeAux s.mem addr newVal nbytes 0
                  let fp' :=
                    if isStore then s.fp
                    else if bits == 16 then s.fp.setH rt old.toUInt32
                    else if bits == 32 then s.fp.setS rt old.toUInt32
                    else s.fp.setD rt old
                  .running { next with fp := fp', mem := mem' }
              | .smeExt (.sveFp8Fmlall sel zda zn zm) =>
                  let z := sveFp8FmlallZ false sel.toNat 0 s.sve.vl s.fpmr
                    (s.sve.getZ zda) (s.sve.getZ zn) (s.sve.getZ zm)
                  .running { next with sve := s.sve.setZ zda z }
              | .smeExt (.sveFp8FmlallIdx sel zda zn zm index) =>
                  let z := sveFp8FmlallZ true sel.toNat index.toNat
                    s.sve.vl s.fpmr (s.sve.getZ zda) (s.sve.getZ zn)
                    (s.sve.getZ zm)
                  .running { next with sve := s.sve.setZ zda z }
              | .smeExt (.sveAddSubWide unsigned subtract top bits zd zn zm) =>
                  let r := sveAddSubWideZ unsigned subtract top bits.toNat
                    s.sve.vl (s.sve.getZ zn) (s.sve.getZ zm)
                  .running { next with sve := s.sve.setZ zd r }
              | .smeExt (.zaBfmlal isSub form nreg wv offset zn zm) =>
                  let wvVal := s.getReg wv
                  let sme' := smeZaBfmlalState isSub form nreg.toNat
                    s.sve.vl wvVal.toNat offset.toNat zn.val zm.val s.sve s.sme
                  .running { next with sme := sme' }
              | .smeExt (.zaBfmlalIdx isSub nreg wv offset zn zm index) =>
                  let wvVal := s.getReg wv
                  let sme' := smeZaBfmlalIdxState isSub nreg.toNat
                    s.sve.vl wvVal.toNat offset.toNat zn.val zm.val index.toNat
                    s.sve s.sme
                  .running { next with sme := sme' }
              | .smeExt (.vLdapStl1 isLoad index rt rn) =>
                  let addr := s.getReg rn true
                  if isLoad then
                    let v := readLeAux s.mem addr 8 0
                    let old := s.fp.getV rt
                    let nv := if index then { old with hi := v }
                      else { old with lo := v }
                    .running { next with fp := s.fp.setV rt nv }
                  else
                    let old := s.fp.getV rt
                    let v := if index then old.hi else old.lo
                    let mem' := writeLeAux s.mem addr v 8 0
                    .running { next with mem := mem' }
              | .smeExt (.vCmpZero kind size rd rn) =>
                  let bits := vecSizeBits size
                  let mask := laneMaskN bits
                  let f : UInt64 → UInt64 := fun x =>
                    let lane := x &&& mask
                    let sx := laneSignedN lane bits
                    let cond : Bool :=
                      match kind with
                      | .cmeq => lane == 0
                      | .cmge => sx >= 0
                      | .cmgt => sx > 0
                      | .cmle => sx <= 0
                      | .cmlt => sx < 0
                    if cond then mask else 0
                  let v := s.fp.setV rd (vecMap1 size f (s.fp.getV rn))
                  .running { next with fp := v }
              | .smeExt (.pmlal zda zn zm) =>
                  let zda2 : Reg := x (zda.val + 1)
                  let (a, b) := svePmlalZ s.sve.vl (s.sve.getZ zda)
                    (s.sve.getZ zda2) (s.sve.getZ zn) (s.sve.getZ zm)
                  .running { next with
                    sve := (s.sve.setZ zda a).setZ zda2 b }
              | .smeExt (.subltb bits zd zn zm) =>
                  let r := sveSubLtbZ bits.toNat s.sve.vl
                    (s.sve.getZ zn) (s.sve.getZ zm)
                  .running { next with sve := s.sve.setZ zd r }
              | .smeExt (.sqrdmlIdx subtract bits zda zn zm index) =>
                  let z := sveSqrdmlIdxZ subtract bits.toNat s.sve.vl
                    index (s.sve.getZ zda) (s.sve.getZ zn) (s.sve.getZ zm)
                  .running { next with sve := s.sve.setZ zda z }
              | .sveCdot bits rot zda zn zm =>
                  let z := sveCdotZ bits.toNat s.sve.vl rot
                    (s.sve.getZ zda) (s.sve.getZ zn) (s.sve.getZ zm)
                  .running { next with sve := s.sve.setZ zda z }
              | .sveCdotIdx bits index rot zda zn zm =>
                  let z := sveCdotIdxZ bits.toNat s.sve.vl index rot
                    (s.sve.getZ zda) (s.sve.getZ zn) (s.sve.getZ zm)
                  .running { next with sve := s.sve.setZ zda z }
              | .sveRdffrs pd pg =>
                  let vlMask := svePtrueMask 31 8 s.sve.vl
                  let ffr := s.sve.ffr.bitAnd vlMask
                  let mask := s.sve.getP pg.toNat
                  let r := ffr.bitAnd mask
                  let flags := svePredTestFlags mask r 8 s.sve.vl
                  .running { next with
                    sve := s.sve.setP pd.toNat r, flags := flags }
              | .svePredLogicSetFlags op pd pg pn pm =>
                  let pgr := s.sve.getP pg.toNat
                  let r := svePredLogicApply op pgr (s.sve.getP pn.toNat)
                    (s.sve.getP pm.toNat) s.sve.vl
                  let flags := svePredTestFlags pgr r 8 s.sve.vl
                  .running { next with
                    sve := s.sve.setP pd.toNat r, flags := flags }
              | .svePredBreak kind pd pg pn pm =>
                  let pgr := s.sve.getP pg.toNat
                  let pnr := s.sve.getP pn.toNat
                  let pmr := s.sve.getP pm.toNat
                  let pdr := s.sve.getP pd.toNat
                  let (result, flagMask?) :=
                    svePredBreakApply kind s.sve.vl pdr pgr pnr pmr
                  let sve' := s.sve.setP pd.toNat result
                  match flagMask? with
                  | some mask =>
                      .running { next with
                        sve := sve'
                        flags := svePredTestFlags mask result 8 s.sve.vl }
                  | none => .running { next with sve := sve' }
              | .fnmul bits rd rn rm =>
                  if bits == 16 then
                    let prod := fp16MulLane (s.fp.getH rn).toUInt64
                      (s.fp.getH rm).toUInt64
                    let out := (prod ^^^ (0x8000 : UInt64)) &&& 0xFFFF
                    let v : VReg := { lo := out, hi := 0 }
                    .running { next with fp := s.fp.setV rd v }
                  else if bits == 32 then
                    let prod := bitsFloat32
                      (float32Bits (s.fp.getS rn) * float32Bits (s.fp.getS rm))
                    let fp' := s.fp.setS rd (prod ^^^ (0x80000000 : UInt32))
                    .running { next with fp := fp' }
                  else if bits == 64 then
                    let prod := bitsFloat
                      (floatBits (s.fp.getD rn) * floatBits (s.fp.getD rm))
                    let fp' := s.fp.setD rd
                      (prod ^^^ (0x8000000000000000 : UInt64))
                    .running { next with fp := fp' }
                  else .running next
              | .unprivExclStore bits release ws rt rn =>
                  let addr := s.getReg rn true
                  let bytes := (bits / 8).toNat
                  if s.exclusive == some addr then
                    let next1 := next.setReg ws 0
                    let mem' := writeLeAux s.mem addr (s.getReg rt) bytes 0
                    .running { next1 with mem := mem', exclusive := none }
                  else
                    .running (next.setReg ws 1)
              | .rmif shift mask rn =>
                  let x := ror64 (s.getReg rn) shift.toNat
                  let f := next.flags
                  let n := if (mask &&& 8) != 0 then
                    ((x >>> 3) &&& 1) != 0 else f.n
                  let z := if (mask &&& 4) != 0 then
                    ((x >>> 2) &&& 1) != 0 else f.z
                  let c := if (mask &&& 2) != 0 then
                    ((x >>> 1) &&& 1) != 0 else f.c
                  let v := if (mask &&& 1) != 0 then
                    (x &&& 1) != 0 else f.v
                  .running (next.setFlags { n := n, z := z, c := c, v := v })
              | .setf is16 rn =>
                  let w := s.getReg rn &&& 0xFFFFFFFF
                  let size : Nat := if is16 then 16 else 8
                  let n := ((w >>> UInt64.ofNat (size - 1)) &&& 1) != 0
                  let z := (w &&& (((1 : UInt64) <<< UInt64.ofNat size) - 1)) == 0
                  let v := (((w >>> UInt64.ofNat size) &&& 1) != 0) != n
                  .running (next.setFlags
                    { n := n, z := z, c := next.flags.c, v := v })
              | .msrPstateImm field imm =>
                  let bit := (imm &&& 1) != 0
                  match field with
                  | .pan => .running { next with pan := bit }
                  | .uao => .running { next with uao := bit }
                  | .dit => .running { next with dit := bit }
                  | .ssbs => .running { next with ssbs := bit }
                  | .allint => .running { next with allint := bit }
                  | .daifset =>
                      let mask : UInt32 := (imm &&& 0xF) <<< 6
                      .running { next with daif := next.daif ||| mask }
                  | .daifclr =>
                      let mask : UInt32 := (imm &&& 0xF) <<< 6
                      .running { next with daif := next.daif &&& ~~~mask }
                  | .spsel => .running { next with spSel := bit }
              | .unprivMem isLoad bits signed dest64 pauth authKeyB wb rt rn imm9 =>
                  if pauth then
                    let base := s.getReg rn true
                    let op : PauthOp := if authKeyB then .autdb else .autda
                    match s.pauth.execPauthResult op base 0 0 with
                    | .pacFail syndrome => .pacFail next syndrome
                    | .ok authBase =>
                        let offset := UInt64.ofInt (sextBits (imm9 &&& 0x3FF) 10 * 8)
                        let addr := authBase + offset
                        let loaded := s.mem.read64 addr
                        let next1 := next.setReg rt loaded
                        let next2 := if wb then next1.setReg rn addr true else next1
                        .running next2
                  else
                    let addr := se9Address (s.getReg rn true) imm9
                    if isLoad then
                      let raw : UInt64 :=
                        if bits == 8 then (s.mem.read8 addr).toUInt64
                        else if bits == 16 then
                          let lo := (s.mem.read8 addr).toUInt64
                          let hi := (s.mem.read8 (addr + 1)).toUInt64
                          lo ||| (hi <<< 8)
                        else if bits == 32 then (s.mem.read32 addr).toUInt64
                        else s.mem.read64 addr
                      let loaded : UInt64 :=
                        if !signed then raw
                        else if bits == 8 then
                          if dest64 then signExtend8 raw else signExtend8 raw &&& 0xFFFFFFFF
                        else if bits == 16 then
                          if dest64 then signExtend16 raw else signExtend16 raw &&& 0xFFFFFFFF
                        else signExtend32 raw
                      .running (next.setReg rt loaded)
                    else
                      let v := s.getReg rt
                      if bits == 8 then
                        .running { next with mem :=
                          (s.mem.write8 addr (UInt8.ofNat (v &&& 0xFF).toNat)) }
                      else if bits == 16 then
                        let lo := UInt8.ofNat (v &&& 0xFF).toNat
                        let hi := UInt8.ofNat ((v >>> 8) &&& 0xFF).toNat
                        .running { next with mem :=
                          (s.mem.write8 addr lo).write8 (addr + 1) hi }
                      else if bits == 32 then
                        .running { next with mem := (s.mem.write32 addr v.toUInt32) }
                      else
                        .running { next with mem := (s.mem.write64 addr v) }
              | .mops kind stage options rd rs rn =>
                  match mopsBuildPlan kind stage options rd rs rn
                      (next.getReg rd) (next.getReg rs) (next.getReg rn)
                      next.flags next.mopsOptionA with
                  | .ok plan => .running (mopsExecPlan next plan)
                  | .mismatch _ => .fault "MOPS option mismatch"
                  | .alignment _ => .fault "MOPS alignment fault"
              | .casp is64 acquire release rs rt rn =>
                  let addr := s.getReg rn true
                  let wb := if is64 then 8 else 4
                  let oldLo := readLeAux s.mem addr wb 0
                  let oldHi := readLeAux s.mem (addr + UInt64.ofNat wb) wb 0
                  let rs1 := x (rs.val + 1)
                  let rt1 := x (rt.val + 1)
                  let expLo := s.getReg rs
                  let expHi := s.getReg rs1
                  let newLo := s.getReg rt
                  let newHi := s.getReg rt1
                  let mem' :=
                    if oldLo == expLo && oldHi == expHi then
                      let m1 := writeLeAux s.mem addr newLo wb 0
                      writeLeAux m1 (addr + UInt64.ofNat wb) newHi wb 0
                    else s.mem
                  let next1 := (next.setReg rs oldLo).setReg rs1 oldHi
                  .running { next1 with mem := mem' }
              | .ldxp bits acquire rt rt2 rn =>
                  let addr := s.getReg rn true
                  let wb := (bits / 8).toNat
                  let lo := readLeAux s.mem addr wb 0
                  let hi := readLeAux s.mem (addr + UInt64.ofNat wb) wb 0
                  let next1 := (next.setReg rt lo).setReg rt2 hi
                  .running { next1 with exclusive := some addr }
              | .stxp bits release ws rt rt2 rn =>
                  let addr := s.getReg rn true
                  let wb := (bits / 8).toNat
                  if s.exclusive == some addr then
                    let m1 := writeLeAux s.mem addr (s.getReg rt) wb 0
                    let m2 := writeLeAux m1 (addr + UInt64.ofNat wb)
                      (s.getReg rt2) wb 0
                    .running { (next.setReg ws 0) with
                      mem := m2, exclusive := none }
                  else .running (next.setReg ws 1)
              | .lse128Op op acquire release rt rt2 rn =>
                  let addr := s.getReg rn true
                  let oldLo := readLeAux s.mem addr 8 0
                  let oldHi := readLeAux s.mem (addr + 8) 8 0
                  let srcLo := s.getReg rt
                  let srcHi := s.getReg rt2
                  let (newLo, newHi) :=
                    match op with
                    | .swpp => (srcLo, srcHi)
                    | .ldclrp =>
                        (oldLo &&& ~~~srcLo, oldHi &&& ~~~srcHi)
                    | .ldsetp => (oldLo ||| srcLo, oldHi ||| srcHi)
                  let m1 := writeLeAux s.mem addr newLo 8 0
                  let m2 := writeLeAux m1 (addr + 8) newHi 8 0
                  let next1 := (next.setReg rt oldLo).setReg rt2 oldHi
                  .running { next1 with mem := m2 }
              | .ldapr bits rt rn =>
                  let addr := s.getReg rn true
                  let raw := readLeAux s.mem addr (bits / 8).toNat 0
                  .running (next.setReg rt raw)
              | .ldapur bits signed is64 rt rn imm9 =>
                  let addr := s.getReg rn true +
                    UInt64.ofInt (sextBits imm9 9)
                  let raw := readLeAux s.mem addr (bits / 8).toNat 0
                  let v : UInt64 :=
                    if signed then
                      if bits == 8 then signExtend8 raw
                      else if bits == 16 then signExtend16 raw
                      else signExtend32 raw
                    else raw
                  let v' := if !is64 then v &&& 0xFFFFFFFF else v
                  .running (next.setReg rt v')
              | .stlur bits rt rn imm9 =>
                  let addr := s.getReg rn true +
                    UInt64.ofInt (sextBits imm9 9)
                  let mem' := writeLeAux s.mem addr (s.getReg rt)
                    (bits / 8).toNat 0
                  .running { next with mem := mem' }
              | .bti _ => .running next
              | .gcs op => .gcs next op
              | .predRctx _ _ => .running next
              | .rprfm _ _ _ => .running next
              | .ld64b rt rn =>
                  let addr := s.getReg rn true
                  .running (ls64LoadRegisters next addr s.mem rt)
              | .st64b rt rn =>
                  let addr := s.getReg rn true
                  let mem' := ls64StoreMemory s.mem addr
                    (fun i => s.getReg (x (rt.val + i)))
                  .running { next with mem := mem' }
              | .st64bv rs rt rn =>
                  let addr := s.getReg rn true
                  let mem' := ls64StoreMemory s.mem addr
                    (fun i => s.getReg (x (rt.val + i)))
                  let st := if rs.val == 31 then next else next.setReg rs 0
                  .running { st with mem := mem' }
              | .st64bv0 rs rt rn =>
                  let addr := s.getReg rn true
                  let first : UInt64 :=
                    (s.getReg rt &&& 0xFFFFFFFF00000000) |||
                      (s.accdataEl1 &&& 0xFFFFFFFF)
                  let mem' := ls64StoreMemory s.mem addr
                    (fun i =>
                      if i == 0 then first
                      else s.getReg (x (rt.val + i)))
                  let st := if rs.val == 31 then next else next.setReg rs 0
                  .running { st with mem := mem' }
              | .sveQv kind bits pg vd zn =>
                  let pred := s.sve.getP pg.toNat
                  let r := sveQvZ kind bits.toNat s.sve.vl pred (s.sve.getZ zn)
                  let v : VReg := { lo := r.getLane 64 0, hi := r.getLane 64 1 }
                  .running { next with
                    sve := s.sve.setZ vd r, fp := s.fp.setV vd v }
              | .sveDupq bits index zd zn =>
                  let z := sveDupqZ bits.toNat index.toNat s.sve.vl
                    (s.sve.getZ zn)
                  .running { next with sve := s.sve.setZ zd z }
              | .sveExtq imm4 zdn zm =>
                  let z := sveExtqZ imm4.toNat s.sve.vl
                    (s.sve.getZ zdn) (s.sve.getZ zm)
                  .running { next with sve := s.sve.setZ zdn z }
              | .sveQvPerm kind bits zd zn zm =>
                  let z := sveQvPermZ kind bits.toNat s.sve.vl
                    (s.sve.getZ zd) (s.sve.getZ zn) (s.sve.getZ zm)
                  .running { next with sve := s.sve.setZ zd z }
              | .sveQMemVec isStore zt zn rm pg =>
                  let pred := s.sve.getP pg.toNat
                  let base := s.sve.getZ zn
                  let offset := s.getReg rm
                  if isStore then
                    let mem' := sveQMemVecStore (s.sve.getZ zt) s.mem
                      base offset pred s.sve.vl
                    .running { next with mem := mem' }
                  else
                    let z := sveQMemVecLoad s.mem base offset pred s.sve.vl
                    .running { next with sve := s.sve.setZ zt z }
              | .sveQContigMulti isStore nreg zt rn pg isReg offset imm4 =>
                  let vlBytes := s.sve.vl / 8
                  let addr := s.getReg rn true +
                    (if isReg then lsl64 (s.getReg offset) 4
                     else UInt64.ofInt (sextBits imm4 4 *
                       Int.ofNat (nreg.toNat * vlBytes)))
                  let pred := s.sve.getP pg.toNat
                  if isStore then
                    let mem' := sveQContigStoreState s.sve s.mem addr pred
                      nreg.toNat s.sve.vl zt.val
                    .running { next with mem := mem' }
                  else
                    let sve' := sveQContigLoadState s.mem addr pred
                      nreg.toNat s.sve.vl zt.val s.sve
                    .running { next with sve := sve' }
              | .sveContigNtVec isStore signed esize msize zt zn rm pg =>
                  let pred := s.sve.getP pg.toNat
                  let base := s.sve.getZ zn
                  let offset := s.getReg rm
                  if isStore then
                    let mem' := sveContigNtVecStore (s.sve.getZ zt) s.mem
                      base offset pred esize.toNat msize.toNat s.sve.vl
                    .running { next with mem := mem' }
                  else
                    let z := sveContigNtVecLoad s.mem base offset pred
                      esize.toNat msize.toNat s.sve.vl signed
                    .running { next with sve := s.sve.setZ zt z }
              | .svePmovPred esize imm pd zn =>
                  let p := svePmovToPredZ esize.toNat imm.toNat s.sve.vl
                    (s.sve.getZ zn)
                  .running { next with sve := s.sve.setP pd.toNat p }
              | .svePmovVec esize imm zd pn =>
                  let z := svePmovToVecZ esize.toNat imm.toNat s.sve.vl
                    (s.sve.getZ zd) (s.sve.getP pn.toNat)
                  .running { next with sve := s.sve.setZ zd z }
              | .svePsel bits imm pd pn pm wv =>
                  let r := svePselMask bits.toNat imm.toNat s.sve.vl
                    (s.getReg wv) (s.sve.getP pn.toNat) (s.sve.getP pm.toNat)
                  .running { next with sve := s.sve.setP pd.toNat r }
              | .sveRevd zeroing pg zd zn =>
                  let pred := s.sve.getP pg.toNat
                  let z := sveRevdZ zeroing s.sve.vl pred
                    (s.sve.getZ zd) (s.sve.getZ zn)
                  .running { next with sve := s.sve.setZ zd z }
              | .svePfirst pg pdn =>
                  let mask := s.sve.getP pg.toNat
                  let old := s.sve.getP pdn.toNat
                  let result := svePfirstMask s.sve.vl mask old
                  let flags := svePredTestFlags mask result 8 s.sve.vl
                  .running { next with
                    sve := s.sve.setP pdn.toNat result, flags := flags }
              | .svePnext bits pv pdn =>
                  let mask := s.sve.getP pv.toNat
                  let old := s.sve.getP pdn.toNat
                  let result := svePnextMask bits.toNat s.sve.vl mask old
                  let flags := svePredTestFlags mask result
                    bits.toNat s.sve.vl
                  .running { next with
                    sve := s.sve.setP pdn.toNat result, flags := flags }
              | .sveCtermeq bits rn rm =>
                  let mask := laneMaskN bits.toNat
                  let eq := (s.getReg rn &&& mask) == (s.getReg rm &&& mask)
                  let flags := { next.flags with
                    n := eq
                    v := if eq then false else !next.flags.c }
                  .running (next.setFlags flags)
              | .sveWhileMem isRead bits pd rn rm =>
                  let result := sveWhileMemMask isRead bits.toNat s.sve.vl
                    (s.getReg rn) (s.getReg rm)
                  let allMask := svePtrueMask 31 bits.toNat s.sve.vl
                  let flags := svePredTestFlags allMask result
                    bits.toNat s.sve.vl
                  .running { next with
                    sve := s.sve.setP pd.toNat result, flags := flags }
              | .sveClamp3 kind bits zd zn zm =>
                  let z := smeClampLaneZ kind bits.toNat s.sve.vl
                    (s.sve.getZ zn) (s.sve.getZ zm) (s.sve.getZ zd)
                  .running { next with sve := s.sve.setZ zd z }
              | .sveFamaxMin isMax bits pg zdn zm =>
                  let pred := s.sve.getP pg.toNat
                  let z := sveFamaxMinZ isMax bits.toNat s.sve.vl pred
                    (s.sve.getZ zdn) (s.sve.getZ zm)
                  .running { next with sve := s.sve.setZ zdn z }
              | .vAesRound decrypt vd vn =>
                  let out := sveAesRoundZ decrypt 128
                    (vregToZreg (s.fp.getV vd)) (vregToZreg (s.fp.getV vn))
                  .running { next with
                    fp := s.fp.setV vd (zregToVreg out) }
              | .vAesMix inverse vd vn =>
                  let out := sveAesMixZ inverse 128
                    (vregToZreg (s.fp.getV vn))
                  .running { next with
                    fp := s.fp.setV vd (zregToVreg out) }
              | .vSm4e vd vn =>
                  let out := sveSm4RoundsZ false 128
                    (vregToZreg (s.fp.getV vd)) (vregToZreg (s.fp.getV vn))
                  .running { next with
                    fp := s.fp.setV vd (zregToVreg out) }
              | .vSm4ekey zd vn vm =>
                  let out := sveSm4RoundsZ true 128
                    (vregToZreg (s.fp.getV vn)) (vregToZreg (s.fp.getV vm))
                  .running { next with
                    fp := s.fp.setV zd (zregToVreg out) }
              | .vPmull q wide vd vn vm =>
                  let out := vPmullResult q wide
                    (s.fp.getV vn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV vd out }
              | .vSha1Round kind qd sn vm =>
                  let out := vSha1RoundResult kind
                    (s.fp.getV qd) (s.fp.getV sn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV qd out }
              | .vSha1H sd sn =>
                  let out := vSha1HResult (s.fp.getV sn)
                  .running { next with fp := s.fp.setV sd out }
              | .vSha1Su0 vd vn vm =>
                  let out := vSha1Su0Result
                    (s.fp.getV vd) (s.fp.getV vn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV vd out }
              | .vSha1Su1 vd vn =>
                  let out := vSha1Su1Result (s.fp.getV vd) (s.fp.getV vn)
                  .running { next with fp := s.fp.setV vd out }
              | .vSha256Hash isH2 qd qn vm =>
                  let out :=
                    if isH2 then
                      vSha256Hash (s.fp.getV qn) (s.fp.getV qd)
                        (s.fp.getV vm) false
                    else
                      vSha256Hash (s.fp.getV qd) (s.fp.getV qn)
                        (s.fp.getV vm) true
                  .running { next with fp := s.fp.setV qd out }
              | .vSha256Su0 vd vn =>
                  let out := vSha256Su0Result (s.fp.getV vd) (s.fp.getV vn)
                  .running { next with fp := s.fp.setV vd out }
              | .vSha256Su1 vd vn vm =>
                  let out := vSha256Su1Result
                    (s.fp.getV vd) (s.fp.getV vn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV vd out }
              | .vSm3Ss1 vd vn vm va =>
                  let out := vSm3Ss1Result
                    (s.fp.getV vn) (s.fp.getV vm) (s.fp.getV va)
                  .running { next with fp := s.fp.setV vd out }
              | .vSm3Tt kind imm2 vd vn vm =>
                  let out := vSm3TtResult kind imm2.toNat
                    (s.fp.getV vd) (s.fp.getV vn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV vd out }
              | .vSm3PartW isPart2 vd vn vm =>
                  let out := vSm3PartWResult isPart2
                    (s.fp.getV vd) (s.fp.getV vn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV vd out }
              | .vSha512H isH2 qd qn vm =>
                  let out := vSha512HResult isH2
                    (s.fp.getV qd) (s.fp.getV qn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV qd out }
              | .vSha512Su0 vd vn =>
                  let out := vSha512Su0Result (s.fp.getV vd) (s.fp.getV vn)
                  .running { next with fp := s.fp.setV vd out }
              | .vSha512Su1 vd vn vm =>
                  let out := vSha512Su1Result
                    (s.fp.getV vd) (s.fp.getV vn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV vd out }
              | .vEor3 vd vn vm va =>
                  let out := vEor3Result
                    (s.fp.getV vn) (s.fp.getV vm) (s.fp.getV va)
                  .running { next with fp := s.fp.setV vd out }
              | .vBcax vd vn vm va =>
                  let out := vBcaxResult
                    (s.fp.getV vn) (s.fp.getV vm) (s.fp.getV va)
                  .running { next with fp := s.fp.setV vd out }
              | .vRax1 vd vn vm =>
                  let out := vRax1Result
                    (s.fp.getV vn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV vd out }
              | .vXar imm6 vd vn vm =>
                  let out := vXarResult imm6.toNat
                    (s.fp.getV vn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV vd out }
              | .vTbl isTbx q numTables rd rn rm =>
                  let out := vTblResult isTbx q numTables.toNat s.fp rn
                    (s.fp.getV rd) (s.fp.getV rm)
                  .running { next with fp := s.fp.setV rd out }
              | .vDotProd isSigned indexed q index vd vn vm =>
                  let out := vDotProdResult isSigned indexed q index.toNat
                    (s.fp.getV vd) (s.fp.getV vn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV vd out }
              | .vUsdot indexed q index vd vn vm =>
                  let out := vUsdotResult indexed q index.toNat
                    (s.fp.getV vd) (s.fp.getV vn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV vd out }
              | .vSqdmulh kind bits q vd vn vm =>
                  let out := vSqdmulhResult kind bits.toNat q
                    (s.fp.getV vd) (s.fp.getV vn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV vd out }
              | .vSqdmull kind isHigh srcBits vd vn vm =>
                  let out := vSqdmullResult kind isHigh srcBits.toNat
                    (s.fp.getV vd) (s.fp.getV vn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV vd out }
              | .vFmlal isSub isUpper q vd vn vm =>
                  let out := vFmlalResult isSub isUpper q
                    (s.fp.getV vd) (s.fp.getV vn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV vd out }
              | .vMmla kind vd vn vm =>
                  let out := vMmlaResult kind
                    (s.fp.getV vd) (s.fp.getV vn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV vd out }
              | .vFcadd rot270 bits q vd vn vm =>
                  let out := vFcaddResult bits.toNat q rot270
                    (s.fp.getV vn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV vd out }
              | .vFcmla bits q rot vd vn vm =>
                  let out := vFcmlaResult bits.toNat q rot.toNat
                    (s.fp.getV vd) (s.fp.getV vn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV vd out }
              | .vBfDot indexed q index vd vn vm =>
                  let out := vBfDotResult indexed q index.toNat
                    (s.fp.getV vd) (s.fp.getV vn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV vd out }
              | .vBfMmla vd vn vm =>
                  let out := vBfMmlaResult
                    (s.fp.getV vd) (s.fp.getV vn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV vd out }
              | .vBfCvtScalar hd sn =>
                  let out := vBfCvtScalarResult (s.fp.getV hd) (s.fp.getV sn)
                  .running { next with fp := s.fp.setV hd out }
              | .vBfCvtN isN2 vd vn =>
                  let out := vBfCvtNResult isN2
                    (s.fp.getV vd) (s.fp.getV vn)
                  .running { next with fp := s.fp.setV vd out }
              | .vFcmlaIdx bits q index rot vd vn vm =>
                  let out := vFcmlaIdxResult bits.toNat q
                    index.toNat rot.toNat
                    (s.fp.getV vd) (s.fp.getV vn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV vd out }
              | .vFpByElem kind bits q index vd vn vm =>
                  let out := vFpByElemResult kind bits.toNat q index.toNat
                    (s.fp.getV vd) (s.fp.getV vn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV vd out }
              | .vFpByElemScalar kind bits index hd sn vm =>
                  let fp' := vFpByElemScalarResult kind bits.toNat index.toNat
                    hd sn vm s.fp
                  .running { next with fp := fp' }
              | .vFpScalarH op rd rn rm ra =>
                  let fp' := vFpScalarHResult op rd rn rm ra s.fp
                  .running { next with fp := fp' }
              | .vFpScalarHCompare isZero raising rn rm =>
                  let y := if isZero then (0 : UInt64)
                    else (s.fp.getH rm).toUInt64
                  let flags := fpCompareHFlags (s.fp.getH rn).toUInt64 y
                  let _ := raising
                  .running { next with flags := flags }
              | .vFpScalarHRint mode rd rn =>
                  let fp' := vFpScalarHRintResult mode rd rn s.fp
                  .running { next with fp := fp' }
              | .vFpScalarHMove rd rn =>
                  let fp' := vFpScalarHMoveResult rd rn s.fp
                  .running { next with fp := fp' }
              | .vFpScalarHCvt kind rd rn =>
                  let fp' := vFpScalarHCvtResult kind rd rn s.fp
                  .running { next with fp := fp' }
              | .vFpScalarHIntCvt kind rd rn =>
                  match kind with
                  | .scvtfW | .scvtfX | .ucvtfW | .ucvtfX =>
                      let bits := fpIntToHBits kind (s.getReg rn)
                      .running { next with
                        fp := s.fp.setV rd { lo := bits &&& 0xFFFF, hi := 0 } }
                  | .fcvtzsW =>
                      let res := fp16ToIntResult true false
                        (s.fp.getH rn).toUInt64
                      .running (next.setReg rd res)
                  | .fcvtzsX =>
                      let res := fp16ToIntResult true true
                        (s.fp.getH rn).toUInt64
                      .running (next.setReg rd res)
                  | .fcvtzuW =>
                      let res := fp16ToIntResult false false
                        (s.fp.getH rn).toUInt64
                      .running (next.setReg rd res)
                  | .fcvtzuX =>
                      let res := fp16ToIntResult false true
                        (s.fp.getH rn).toUInt64
                      .running (next.setReg rd res)
              | .vFpScalarHRoundCvt mode is64 rd rn =>
                  let res := fp16ToIntRounded mode is64 (s.fp.getH rn).toUInt64
                  .running (next.setReg rd res)
              | .vFpScalarHIntRound mode rd rn =>
                  let res := fp16ToInt16Rounded mode
                    (s.fp.getH rn).toUInt64
                  .running { next with
                    fp := s.fp.setV rd { lo := res &&& 0xFFFF, hi := 0 } }
              | .vFpScalarHFmovImm imm8 rd =>
                  let v := (fpImmBits16 imm8).toUInt64
                  .running { next with fp := s.fp.setV rd { lo := v, hi := 0 } }
              | .vFpScalarHFcsel rd rn rm cond =>
                  let v : UInt64 :=
                    if cond.holds s.flags then (s.fp.getH rn).toUInt64
                    else (s.fp.getH rm).toUInt64
                  .running { next with
                    fp := s.fp.setV rd { lo := v &&& 0xFFFF, hi := 0 } }
              | .prefetchImm _ _ _ => .running next
              | .prefetchUnscaled _ _ _ => .running next
              | .prefetchReg _ _ _ _ _ => .running next
              | .prefetchLiteral _ _ => .running next
              | .ldrLiteralFp bits rt imm19 =>
                  let addr := loadLiteralTarget s.pc imm19
                  if bits == 32 then
                    let v := s.mem.read32 addr
                    .running { next with fp := s.fp.setS rt v }
                  else if bits == 64 then
                    let v := s.mem.read64 addr
                    .running { next with fp := s.fp.setD rt v }
                  else
                    let v : VReg := { lo := s.mem.read64 addr, hi := s.mem.read64 (addr + 8) }
                    .running { next with fp := s.fp.setV rt v }
              | .ldrLiteralSw rt imm19 =>
                  let addr := loadLiteralTarget s.pc imm19
                  .running (next.setReg rt (signExtend32 (s.mem.read32 addr).toUInt64))
              | .vFpRecpH isSqrt q scalar vd vn =>
                  let fn : UInt64 → UInt64 :=
                    if isSqrt then fp16RsqrtEstimate else fp16RecipEstimate
                  if scalar then
                    let res := fn (s.fp.getH vn).toUInt64
                    .running { next with
                      fp := s.fp.setV vd { lo := res &&& 0xFFFF, hi := 0 } }
                  else
                    let size : VecSize := if q then .h8 else .h4
                    let v := vecMap1 size fn (s.fp.getV vn)
                    .running { next with fp := s.fp.setV vd v }
              | .vFpRecpSD isSqrt sizeD q scalar vd vn =>
                  let altfp := s.featAfp && ((s.fp.fpcr &&& fpcrAhBit) != 0)
                  let fn : UInt64 → UInt64 :=
                    if sizeD then
                      if altfp then
                        if isSqrt then fp64RsqrtEstimateAlt else fp64RecipEstimateAlt
                      else
                        if isSqrt then fp64RsqrtEstimate else fp64RecipEstimate
                    else
                      if altfp then
                        if isSqrt then fp32RsqrtEstimateAlt s.featRpres
                        else fp32RecipEstimateAlt s.featRpres
                      else
                        if isSqrt then fp32RsqrtEstimate else fp32RecipEstimate
                  if scalar then
                    let res :=
                      if sizeD then fn (s.fp.getD vn)
                      else fn (s.fp.getS vn).toUInt64
                    let mask : UInt64 := if sizeD then 0xFFFFFFFFFFFFFFFF else 0xFFFFFFFF
                    .running { next with
                      fp := s.fp.setV vd { lo := res &&& mask, hi := 0 } }
                  else
                    let size : VecSize :=
                      if sizeD then .d2 else if q then .s4 else .s2
                    let v := vecMap1 size fn (s.fp.getV vn)
                    .running { next with fp := s.fp.setV vd v }
              | .vFpPair op size vd vn vm =>
                  let r := vecPairwise size (fun a b => vecFpBinLane size op a b)
                    (s.fp.getV vn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV vd r }
              | .vFpHWiden isHigh vd vn =>
                  let src := s.fp.getV vn
                  let r := vecFromLanes .s4 (fun i =>
                    let h := vecLaneFlat src 16 (if isHigh then 4 + i else i)
                    (fp16ToF32BitsNaN h.toUInt32).toUInt64)
                  .running { next with fp := s.fp.setV vd r }
              | .vFpHNarrow isHigh vd vn =>
                  let src := s.fp.getV vn
                  let conv := vecFromLanes .h4 (fun i =>
                    let sb := vecLaneFlat src 32 i
                    (f32ToFp16BitsNaN sb.toUInt32).toUInt64)
                  let r :=
                    if isHigh then { s.fp.getV vd with hi := conv.lo } else conv
                  .running { next with fp := s.fp.setV vd r }
              | .vSatNarrow kind high destBits vd vn =>
                  let db := destBits.toNat
                  let sb := db * 2
                  let srcPerHalf := 64 / sb
                  let lanes := 64 / db
                  let src := s.fp.getV vn
                  let rec goSat : Nat → Nat → UInt64 → UInt64
                    | 0, _, acc => acc
                    | fuel + 1, j, acc =>
                        let halfIdx := j / srcPerHalf
                        let laneInHalf := j % srcPerHalf
                        let srcHalf := if halfIdx == 0 then src.lo else src.hi
                        let raw := laneGetN srcHalf sb laneInHalf
                        let srcVal : Int :=
                          match kind with
                          | .uqxtn => (raw.toNat : Int)
                          | .sqxtn | .sqxtun => laneSignedN raw sb
                        let v : UInt64 :=
                          match kind with
                          | .sqxtun | .uqxtn => sveClampUnsigned srcVal db
                          | .sqxtn => sveClampSigned srcVal db
                        goSat fuel (j + 1)
                          (acc ||| ((v &&& laneMaskN db) <<<
                            UInt64.ofNat (db * j)))
                  let resHalf := goSat lanes 0 0
                  let r : VReg :=
                    if high then { lo := (s.fp.getV vd).lo, hi := resHalf }
                    else { lo := resHalf, hi := 0 }
                  .running { next with fp := s.fp.setV vd r }
              | .vSatUnary kind size vd vn =>
                  let bits := vecSizeBits size
                  let r :=
                    match kind with
                    | .sqabs =>
                        vecMap1 size (fun x =>
                          let v := laneSignedN x bits
                          sveClampSigned (if v < 0 then -v else v) bits)
                          (s.fp.getV vn)
                    | .sqneg =>
                        vecMap1 size (fun x =>
                          let v := laneSignedN x bits
                          sveClampSigned (-v) bits) (s.fp.getV vn)
                    | .suqadd =>
                        vecMap2 size (fun x y =>
                          let sa := laneSignedN x bits
                          let ub : Int := (y.toNat : Int)
                          sveClampSigned (sa + ub) bits)
                          (s.fp.getV vd) (s.fp.getV vn)
                    | .usqadd =>
                        vecMap2 size (fun x y =>
                          let ua : Int := (x.toNat : Int)
                          let sb := laneSignedN y bits
                          sveClampUnsigned (ua + sb) bits)
                          (s.fp.getV vd) (s.fp.getV vn)
                    | .clz =>
                        vecMap1 size (fun x =>
                          UInt64.ofNat (clzLaneN x bits)) (s.fp.getV vn)
                    | .cls =>
                        vecMap1 size (fun x =>
                          let signSet := ((x >>> UInt64.ofNat (bits - 1)) &&& 1) != 0
                          let y :=
                            if signSet then (~~~x) &&& laneMaskN bits else x
                          let n :=
                            if y == 0 then bits - 1 else clzLaneN y bits - 1
                          UInt64.ofNat n) (s.fp.getV vn)
                  .running { next with fp := s.fp.setV vd r }
              | .vAddhn subtract round high destBits vd vn vm =>
                  let db := destBits.toNat
                  let sb := db * 2
                  let srcPerHalf := 64 / sb
                  let lanes := 64 / db
                  let srcN := s.fp.getV vn
                  let srcM := s.fp.getV vm
                  let wideMask := laneMaskN sb
                  let narrowMask := laneMaskN db
                  let roundAdd : UInt64 :=
                    if round then (1 : UInt64) <<< UInt64.ofNat (db - 1) else 0
                  let rec goAdd : Nat → Nat → UInt64 → UInt64
                    | 0, _, acc => acc
                    | fuel + 1, j, acc =>
                        let halfIdx := j / srcPerHalf
                        let laneInHalf := j % srcPerHalf
                        let nh := if halfIdx == 0 then srcN.lo else srcN.hi
                        let mh := if halfIdx == 0 then srcM.lo else srcM.hi
                        let a := laneGetN nh sb laneInHalf
                        let b := laneGetN mh sb laneInHalf
                        let sum :=
                          (if subtract then (a - b + roundAdd) &&& wideMask
                           else (a + b + roundAdd) &&& wideMask)
                        let narrow := (sum >>> UInt64.ofNat db) &&& narrowMask
                        goAdd fuel (j + 1)
                          (acc ||| (narrow <<< UInt64.ofNat (db * j)))
                  let resHalf := goAdd lanes 0 0
                  let r : VReg :=
                    if high then { lo := (s.fp.getV vd).lo, hi := resHalf }
                    else { lo := resHalf, hi := 0 }
                  .running { next with fp := s.fp.setV vd r }
              | .vAddWide isUnsigned subtract high srcBits vd vn vm =>
                  let out := vAddWideResult isUnsigned subtract high srcBits.toNat
                    (s.fp.getV vd) (s.fp.getV vn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV vd out }
              | .vMulLong isUnsigned isSub isHigh srcBits vd vn vm =>
                  let out := vMulLongResult isUnsigned isSub isHigh srcBits.toNat
                    (s.fp.getV vd) (s.fp.getV vn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV vd out }
              | .vSqdmulhIdx kind bits q index vd vn vm =>
                  let out := vSqdmulhIdxResult kind bits.toNat q index.toNat
                    (s.fp.getV vd) (s.fp.getV vn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV vd out }
              | .vIntByElem kind bits q index vd vn vm =>
                  let out := vIntByElemResult kind bits.toNat q index.toNat
                    (s.fp.getV vd) (s.fp.getV vn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV vd out }
              | .vShiftVecRound unsigned size rd rn rm =>
                  let out := vShiftVecRoundResult unsigned size
                    (s.fp.getV rn) (s.fp.getV rm)
                  .running { next with fp := s.fp.setV rd out }
              | .vAddLong isUnsigned subtract high srcBits vd vn vm =>
                  let out := vAddLongResult isUnsigned subtract high srcBits.toNat
                    (s.fp.getV vn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV vd out }
              | .vAbsDiffLong isUnsigned accumulate high srcBits vd vn vm =>
                  let out := vAbsDiffLongResult isUnsigned accumulate high srcBits.toNat
                    (s.fp.getV vd) (s.fp.getV vn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV vd out }
              | .vAba isUnsigned size vd vn vm =>
                  let bits := vecSizeBits size
                  let mask := laneMaskN bits
                  let r := vecMap3 size (fun a n m =>
                    let d :=
                      if isUnsigned then absDiffUnsignedLane n m
                      else absDiffSignedLane n m bits
                    (a + d) &&& mask)
                    (s.fp.getV vd) (s.fp.getV vn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV vd r }
              | .vShiftSat isUnsigned isRounding size vd vn vm =>
                  let bits := vecSizeBits size
                  let r := vecMap2 size (fun x y =>
                    vSatShiftLane isUnsigned isRounding bits x y)
                    (s.fp.getV vn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV vd r }
              | .vFpScalarHIntLane isUnsigned isToFloat rd rn =>
                  if isToFloat then
                    let raw := (s.fp.getH rn).toUInt64 &&& 0xFFFF
                    let v : Int :=
                      if isUnsigned then (raw.toNat : Int)
                      else laneSignedN raw 16
                    let f := Float.toFloat32 (Float.ofInt v)
                    let bits := ((f32ToFp16Bits (bitsFloat32 f)).toUInt64) &&&
                      0xFFFF
                    .running { next with
                      fp := s.fp.setV rd { lo := bits, hi := 0 } }
                  else
                    let res := fp16ToInt16Trunc isUnsigned
                      (s.fp.getH rn).toUInt64
                    .running { next with
                      fp := s.fp.setV rd { lo := res &&& 0xFFFF, hi := 0 } }
              | .vFpScalarHRecpx rd rn =>
                  let res := frecpxBits 16 (s.fp.getH rn).toUInt64
                  .running { next with
                    fp := s.fp.setV rd { lo := res &&& 0xFFFF, hi := 0 } }
              | .vScalarSqdmulh rounding bits hd sn sm =>
                  let b := bits.toNat
                  let a := (s.fp.getV sn).lo &&& laneMaskN b
                  let c := (s.fp.getV sm).lo &&& laneMaskN b
                  let prod := 2 * laneSignedN a b * laneSignedN c b
                  let half : Int := (2 : Int) ^ (b - 1)
                  let denom : Int := (2 : Int) ^ b
                  let qv := (prod + (if rounding then half else 0)) / denom
                  let val := satSignedBits qv b &&& laneMaskN b
                  .running { next with
                    fp := s.fp.setV hd { lo := val, hi := 0 } }
              | .vNarrowShift kind high destBits shift vd vn =>
                  let out := vNarrowShiftResult kind high destBits.toNat shift.toNat
                    (s.fp.getV vd) (s.fp.getV vn)
                  .running { next with fp := s.fp.setV vd out }
              | .vFjcvtzs rd rn =>
                  let (res, exact) := fp64Fjcvtzs (s.fp.getD rn)
                  let flags : Flags :=
                    { n := false, z := exact, c := false, v := false }
                  .running ((next.setReg rd res.toUInt64).setFlags flags)
              | .vFpRecpStep kind bits q vd vn vm =>
                  let out := vFpRecpStepResult kind bits.toNat q
                    (s.fp.getV vd) (s.fp.getV vn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV vd out }
              | .vFpRecpScalar kind bits hd sn sm =>
                  let fp' := vFpRecpScalarResult kind bits.toNat hd sn sm s.fp
                  .running { next with fp := fp' }
              | .vFabd bits q vd vn vm =>
                  let out := vFabdResult bits.toNat q
                    (s.fp.getV vd) (s.fp.getV vn) (s.fp.getV vm)
                  .running { next with fp := s.fp.setV vd out }
              | .vFabdScalar bits hd sn sm =>
                  let fp' := vFabdScalarResult bits.toNat hd sn sm s.fp
                  .running { next with fp := fp' }
              | .mteAddSubG isSub imm6 imm4 rd rn =>
                  let base := s.getReg rn true
                  let offset := UInt64.ofNat (imm6.toNat * 16)
                  let startTag := mteTagOfAddress base
                  let rtag :=
                    if !s.mteEnabled then 0
                    else mteChooseNonExcludedTag startTag
                      (UInt64.ofNat imm4.toNat) s.gcrEl1Exclude
                  let raw := if isSub then base - offset else base + offset
                  let res := mteAddressWithTag raw rtag
                  .running (next.setReg rd res true)
              | .mteIrg rd rn rm =>
                  let base := s.getReg rn true
                  let exReg := s.getReg rm false
                  let exclude := (exReg ||| s.gcrEl1Exclude) &&& 0xFFFF
                  let chosen := mteChooseTagOrZero s exclude
                  let res := mteAddressWithTag base chosen.1
                  let st := { next with rgsrEl1Tag := chosen.2.rgsrEl1Tag }
                  .running (st.setReg rd res true)
              | .mteGmi rd rn rm =>
                  let address := s.getReg rn true
                  let mask := s.getReg rm false
                  let tag := mteTagOfAddress address
                  let mask' := mask |||
                    ((1 : UInt64) <<< UInt64.ofNat tag.toNat)
                  .running (next.setReg rd mask' false)
              | .mteSubp setFlags rd rn rm =>
                  let signExtend56 (v : UInt64) : UInt64 :=
                    let low := v &&& 0x00FFFFFFFFFFFFFF
                    if ((v >>> 55) &&& 1) != 0 then
                      low ||| 0xFF00000000000000
                    else low
                  let a := signExtend56 (s.getReg rn true)
                  let b := signExtend56 (s.getReg rm true)
                  let res := a - b
                  let next1 := next.setReg rd res false
                  .running
                    (if setFlags then next1.setFlags (Flags.ofSub a b) else next1)
              | .mteMem kind post pre imm9 rt rn =>
                  let base := s.getReg rn true
                  let offset := UInt64.ofInt (sextBits imm9 9 * 16)
                  let address := if post then base else base + offset
                  let writeback := post || pre
                  let wbAddr := base + offset
                  match kind with
                  | .ldg =>
                      let aligned := mteGranuleAlign (base + offset)
                      let tag := s.getMteTag aligned
                      let old := s.getReg rt false
                      let res := mteAddressWithTag old tag
                      .running (next.setReg rt res false)
                  | .ldgm =>
                      let blockBytes := gmidBlockBytesOf s.gmidEl1
                      let granules := blockBytes / 16
                      let aligned := base &&& ~~~(UInt64.ofNat (blockBytes - 1))
                      let shiftBits :=
                        (((aligned >>> 4) &&& (0xF : UInt64)).toNat) * 4
                      let rec pack : Nat → Nat → UInt64 → UInt64
                        | 0, _, acc => acc
                        | n + 1, i, acc =>
                            let tag := s.getMteTag (aligned + UInt64.ofNat (i * 16))
                            pack n (i + 1) (acc ||| (tag <<< UInt64.ofNat (i * 4)))
                      let word := pack granules 0 0
                      let res := word <<< UInt64.ofNat shiftBits
                      .running (next.setReg rt res false)
                  | .stgm =>
                      let blockBytes := gmidBlockBytesOf s.gmidEl1
                      let granules := blockBytes / 16
                      let aligned := base &&& ~~~(UInt64.ofNat (blockBytes - 1))
                      let shiftBits :=
                        (((aligned >>> 4) &&& (0xF : UInt64)).toNat) * 4
                      let word := s.getReg rt false
                      let rec writeTags : Nat → Nat → State → State
                        | 0, _, acc => acc
                        | n + 1, i, acc =>
                            let tag := (word >>> UInt64.ofNat (shiftBits + i * 4)) &&& 0xF
                            writeTags n (i + 1)
                              (acc.setMteTag (aligned + UInt64.ofNat (i * 16)) tag)
                      .running (writeTags granules 0 next)
                  | .stzgm =>
                      let aligned := base &&& ~~~(0x3F : UInt64)
                      let tag := (s.getReg rt false) &&& 0xF
                      let mem' := Memory.zeroBytes s.mem aligned 64
                      let st0 := { next with mem := mem' }
                      let st1 := st0.setMteTag aligned tag
                      let st2 := st1.setMteTag (aligned + 16) tag
                      let st3 := st2.setMteTag (aligned + 32) tag
                      let st4 := st3.setMteTag (aligned + 48) tag
                      .running st4
                  | _ =>
                      let data := s.getReg rt true
                      let tag := mteTagOfAddress data
                      let aligned := mteGranuleAlign address
                      let mem' :=
                        match kind with
                        | .stzg => Memory.zeroBytes s.mem aligned 16
                        | .stz2g => Memory.zeroBytes s.mem aligned (16 * 2)
                        | _ => s.mem
                      let st0 := { next with mem := mem' }
                      let st1 := st0.setMteTag aligned tag
                      let st2 :=
                        match kind with
                        | .st2g | .stz2g => st1.setMteTag (aligned + 16) tag
                        | _ => st1
                      let st3 :=
                        if writeback then st2.setReg rn wbAddr true else st2
                      .running st3
              | .mteStgp post pre simm7 rt rt2 rn =>
                  let base := s.getReg rn true
                  let offset := UInt64.ofInt (sextBits simm7 7 * 16)
                  let address := if post then base else base + offset
                  let aligned := mteGranuleAlign address
                  let v1 := s.getReg rt false
                  let v2 := s.getReg rt2 false
                  let mem1 := Memory.write64 s.mem aligned v1
                  let mem2 := Memory.write64 mem1 (aligned + 8) v2
                  let st0 := { next with mem := mem2 }
                  let st1 := st0.setMteTag aligned (mteTagOfAddress address)
                  let wbAddr := base + offset
                  let st2 :=
                    if post || pre then st1.setReg rn wbAddr true else st1
                  .running st2
              | .pauth op rd rn rm =>
                  let rdVal := s.getReg rd
                  let rnVal := s.getReg rn true
                  let rmVal := s.getReg rm
                  let res :=
                    if op.isTwoModifier then
                      let mod2 := if op.usesPcSecond then s.pc else rmVal
                      s.pauth.execPauthTwoResult op rdVal rnVal mod2
                    else
                      match op with
                      | .paciasp | .pacibsp =>
                          if s.pacm then
                            s.pauth.execPauthTwoResult op rdVal rnVal s.pc
                          else s.pauth.execPauthResult op rdVal rnVal rmVal
                      | .autiasp | .autibsp =>
                          if s.pacm then
                            s.pauth.execPauthTwoResult op rdVal rnVal
                              (s.getReg (x 16))
                          else s.pauth.execPauthResult op rdVal rnVal rmVal
                      | .pacia1716 | .pacib1716 | .autia1716 | .autib1716 =>
                          if s.pacm then
                            s.pauth.execPauthTwoResult op rdVal rnVal
                              (s.getReg (x 15))
                          else s.pauth.execPauthResult op rdVal rnVal rmVal
                      | _ => s.pauth.execPauthResult op rdVal rnVal rmVal
                  match res with
                  | .ok v => .running (next.setReg rd v)
                  | .pacFail syndrome => .pacFail next syndrome
              | .pauthBranch op rn rm =>
                  let ptr := s.getReg rn
                  let modifier := if op.isZeroModifier then 0 else s.getReg rm true
                  let res := s.pauth.branchAuthTargetResult op.isKeyB ptr modifier
                  if res.failed && s.pauth.mode.fpacCombine then
                    .pacFail next
                      (pauthFailSyndrome false (if op.isKeyB then 1 else 0))
                  else
                    let st :=
                      if op.isLink then next.setReg (x 30) (s.pc + 4) else next
                    let bt : UInt32 :=
                      if op.isLink then 2 else btiBrNextBType s rn
                    .running { st with pc := res.value, btype := bt }
              | .pauthRet isEret isKeyB =>
                  if isEret then .eretPac next isKeyB
                  else
                    let ptr := s.getReg (x 30)
                    let sp := s.getReg (x 31) true
                    let res := s.pauth.branchAuthTargetResult isKeyB ptr sp
                    if res.failed && s.pauth.mode.fpacCombine then
                      .pacFail next
                        (pauthFailSyndrome false (if isKeyB then 1 else 0))
                    else .running { next with pc := res.value }
              | .pauthSppcImm isRet isKeyB imm16 =>
                  let mod1 := s.getReg (x 31) true
                  let mod2 := s.pc - (imm16.toUInt64 <<< 2)
                  if !isRet then
                    let op : PauthOp := if isKeyB then .autibsppc else .autiasppc
                    match s.pauth.execPauthTwoResult op
                        (s.getReg (x 30)) mod1 mod2 with
                    | .ok v => .running (next.setReg (x 30) v)
                    | .pacFail syndrome => .pacFail next syndrome
                  else
                    let ptr := s.getReg (x 30)
                    let res := s.pauth.branchAuthTargetResult2 isKeyB
                      ptr mod1 mod2
                    if res.failed && s.pauth.mode.fpacCombine then
                      .pacFail next
                        (pauthFailSyndrome false (if isKeyB then 1 else 0))
                    else .running { next with pc := res.value }
              | .pauthRetSppcReg isKeyB rm =>
                  let ptr := s.getReg (x 30)
                  let mod1 := s.getReg (x 31) true
                  let mod2 := s.getReg rm
                  let res := s.pauth.branchAuthTargetResult2 isKeyB
                    ptr mod1 mod2
                  if res.failed && s.pauth.mode.fpacCombine then
                    .pacFail next
                      (pauthFailSyndrome false (if isKeyB then 1 else 0))
                  else .running { next with pc := res.value }
              | .pauthPacm =>
                  .running { next with pacm := s.pacmEnabled }
              | .cpaAdd isSub rd rn rm =>
                  let a := s.getReg rn
                  let b := s.getReg rm
                  let r := if isSub then cpaSub s.cpaCpta s.cpaCptm a b
                    else cpaAdd s.cpaCpta s.cpaCptm a b
                  .running (next.setReg rd r)
              | .cpaMul isSub rd rn rm ra =>
                  let r := cpaMultiplyAdd s.cpaCpta s.cpaCptm isSub
                    (s.getReg rn) (s.getReg rm) (s.getReg ra)
                  .running (next.setReg rd r)
              | .sveCpaAdd isSub predicated pg zd zn zm =>
                  let pred := if predicated then s.sve.getP pg.toNat else PReg.zero
                  let src1 := if predicated then s.sve.getZ zd else s.sve.getZ zn
                  let z := sveCpaAddZ s.cpaCpta s.cpaCptm isSub predicated
                    s.sve.vl pred src1 (s.sve.getZ zm)
                  .running { next with sve := s.sve.setZ zd z }
              | .sveCpaMul isLapt zd zn zm =>
                  let z := sveCpaMulZ s.cpaCpta s.cpaCptm isLapt s.sve.vl
                    (s.sve.getZ zd) (s.sve.getZ zn) (s.sve.getZ zm)
                  .running { next with sve := s.sve.setZ zd z }
              | .sveFp8Cvt kind zd zn =>
                  let sve' := sveFp8CvtState kind s.sve.vl
                    zd.val zn.val s.fpmr s.sve
                  .running { next with sve := sve' }
              | .fpCvtWiden kind zd zn =>
                  let sve' := smeFpCvtWidenState kind s.sve.vl
                    zd.val zn.val s.sve
                  .running { next with sve := sve' }
              | .fpCvtNarrow kind zd zn =>
                  let sve' := smeFpCvtNarrowState kind s.sve.vl
                    zd.val zn.val s.sve
                  .running { next with sve := sve' }
              | .satNarrow kind nreg esize zd zn =>
                  let sve' := smeSatNarrowState kind nreg.toNat esize.toNat
                    s.sve.vl zd.val zn.val s.sve
                  .running { next with sve := sve' }
              | .satShiftNarrow kind nreg esize shift zd zn =>
                  let sve' := smeSatShiftNarrowState kind nreg.toNat
                    esize.toNat shift.toNat s.sve.vl zd.val zn.val s.sve
                  .running { next with sve := sve' }
              | .strided isStore bits nreg pg rn rt off =>
                  let bitsN := bits.toNat
                  let nregN := nreg.toNat
                  let baseAddr := smeStridedBaseAddr s rn off bitsN nregN s.sve.vl
                  let raw := (s.sve.getP pg.toNat).getWord 0 &&& 0xFFFF
                  if isStore then
                    let mem' := smeStridedStoreState s.sve s.mem baseAddr raw
                      bitsN nregN s.sve.vl rt.val
                    .running { next with mem := mem' }
                  else
                    let sve' := smeStridedLoadState s.mem baseAddr raw
                      bitsN nregN s.sve.vl rt.val s.sve
                    .running { next with sve := sve' }
              | .stridedNt isStore bits nreg pg rn rt off =>
                  let bitsN := bits.toNat
                  let nregN := nreg.toNat
                  let baseAddr := smeStridedBaseAddr s rn off bitsN nregN s.sve.vl
                  let raw := (s.sve.getP pg.toNat).getWord 0 &&& 0xFFFF
                  if isStore then
                    let mem' := smeStridedStoreState s.sve s.mem baseAddr raw
                      bitsN nregN s.sve.vl rt.val
                    .running { next with mem := mem' }
                  else
                    let sve' := smeStridedLoadState s.mem baseAddr raw
                      bitsN nregN s.sve.vl rt.val s.sve
                    .running { next with sve := sve' }
              | .multiVec zzw op bits nreg dn zm =>
                  let sve' := smeMultiVecState zzw op bits.toNat nreg.toNat
                    s.sve.vl dn.val zm.val s.sve
                  .running { next with sve := sve' }
              | .multiVec3 zzw op bits nreg zd zn zm =>
                  let sve' := smeMultiVec3State zzw op bits.toNat nreg.toNat
                    s.sve.vl zd.val zn.val zm.val s.sve
                  .running { next with sve := sve' }
              | .clamp kind bits nreg zd zn zm =>
                  let sve' := smeClampState kind bits.toNat nreg.toNat
                    s.sve.vl zd.val zn.val zm.val s.sve
                  .running { next with sve := sve' }
              | .cvt kind nreg zd zn =>
                  let sve' := smeCvtState kind nreg.toNat s.sve.vl
                    zd.val zn.val s.sve
                  .running { next with sve := sve' }
              | .unpk kind bits nreg zd zn =>
                  let unsigned :=
                    match kind with
                    | .sunpk => false
                    | .uunpk => true
                  let sve' := smeUnpkState unsigned bits.toNat nreg.toNat
                    s.sve.vl zd.val zn.val s.sve
                  .running { next with sve := sve' }
              | .zipUzp kind bits nreg zd zn zm =>
                  let sve' := smeZipUzpState kind bits.toNat nreg.toNat
                    s.sve.vl zd.val zn.val zm.val s.sve
                  .running { next with sve := sve' }
              | .zaArith kind form bits nreg wv offset zn zm =>
                  let isSub :=
                    match kind with
                    | .add => false
                    | .sub => true
                  let wvVal := ((s.getReg wv) &&& 0xFFFFFFFF).toNat
                  let sme' := smeZaArithState isSub form bits.toNat nreg.toNat
                    s.sve.vl wvVal offset.toNat zn.val zm.val s.sve s.sme
                  .running { next with sme := sme' }
              | .zaDot kind form bits nreg wv offset zn zm =>
                  let wvVal := ((s.getReg wv) &&& 0xFFFFFFFF).toNat
                  let sme' := smeZaDotStateWithFpmr s.fpmr kind form
                    bits.toNat nreg.toNat
                    s.sve.vl wvVal offset.toNat zn.val zm.val s.sve s.sme
                  .running { next with sme := sme' }
              | .zaDotIdx kind nreg wv offset zn zm index =>
                  let wvVal := ((s.getReg wv) &&& 0xFFFFFFFF).toNat
                  let sme' := smeZaDotIdxState kind 32 nreg.toNat s.sve.vl
                    wvVal offset.toNat zn.val zm.val index.toNat s.sve s.sme
                  .running { next with sme := sme' }
              | .zaFma kind form bits nreg wv offset zn zm =>
                  let wvVal := ((s.getReg wv) &&& 0xFFFFFFFF).toNat
                  let sme' := smeZaFmaState kind form bits.toNat nreg.toNat
                    s.sve.vl wvVal offset.toNat zn.val zm.val s.sve s.sme
                  .running { next with sme := sme' }
              | .zaFmaIdx kind bits nreg wv offset zn zm index =>
                  let wvVal := ((s.getReg wv) &&& 0xFFFFFFFF).toNat
                  let sme' := smeZaFmaIdxState kind bits.toNat nreg.toNat
                    s.sve.vl wvVal offset.toNat zn.val zm.val index.toNat
                    s.sve s.sme
                  .running { next with sme := sme' }
              | .zaFpArith kind bits nreg wv offset zm =>
                  let wvVal := ((s.getReg wv) &&& 0xFFFFFFFF).toNat
                  let sme' := smeZaFpArithState kind bits.toNat nreg.toNat
                    s.sve.vl wvVal offset.toNat zm.val s.sve s.sme
                  .running { next with sme := sme' }
              | .zaWide kind form nreg wv offset zn zm =>
                  let wvVal := ((s.getReg wv) &&& 0xFFFFFFFF).toNat
                  let sme' := smeZaWideState kind form nreg.toNat
                    s.sve.vl wvVal offset.toNat zn.val zm.val s.sve s.sme
                  .running { next with sme := sme' }
              | .zaFmlal kind form nreg wv offset zn zm =>
                  let wvVal := ((s.getReg wv) &&& 0xFFFFFFFF).toNat
                  let sme' := smeZaFmlalState kind form nreg.toNat
                    s.sve.vl wvVal offset.toNat zn.val zm.val s.sve s.sme
                  .running { next with sme := sme' }
              | .zaFmlalF8 form nreg wv offset zn zm =>
                  let wvVal := ((s.getReg wv) &&& 0xFFFFFFFF).toNat
                  let sme' := smeZaFmlalF8State form nreg.toNat s.sve.vl
                    wvVal offset.toNat zn.val zm.val s.fpmr s.sve s.sme
                  .running { next with sme := sme' }
              | .zaFmlalF8Idx nreg wv offset zn zm index =>
                  let wvVal := ((s.getReg wv) &&& 0xFFFFFFFF).toNat
                  let sme' := smeZaFmlalF8IdxState nreg.toNat s.sve.vl
                    wvVal offset.toNat zn.val zm.val index.toNat s.fpmr
                    s.sve s.sme
                  .running { next with sme := sme' }
              | .zaFmlalIdx kind nreg wv offset zn zm index =>
                  let wvVal := ((s.getReg wv) &&& 0xFFFFFFFF).toNat
                  let sme' := smeZaFmlalIdxState kind nreg.toNat
                    s.sve.vl wvVal offset.toNat zn.val zm.val index.toNat
                    s.sve s.sme
                  .running { next with sme := sme' }
              | .zaFdotIdx nreg wv offset zn zm index =>
                  let wvVal := ((s.getReg wv) &&& 0xFFFFFFFF).toNat
                  let sme' := smeZaFdotIdxState nreg.toNat
                    s.sve.vl wvVal offset.toNat zn.val zm.val index.toNat
                    s.sve s.sme
                  .running { next with sme := sme' }
              | .zaFp8DotIdx bits nreg wv offset zn zm index =>
                  let wvVal := ((s.getReg wv) &&& 0xFFFFFFFF).toNat
                  let sme' := smeZaFp8DotIdxState bits.toNat nreg.toNat
                    s.sve.vl wvVal offset.toNat zn.val zm.val index.toNat
                    s.fpmr s.sve s.sme
                  .running { next with sme := sme' }
              | .zaFmlall form nreg wv offset zn zm =>
                  let wvVal := ((s.getReg wv) &&& 0xFFFFFFFF).toNat
                  let sme' := smeZaFmlallState form nreg.toNat
                    s.sve.vl wvVal offset.toNat zn.val zm.val s.fpmr
                    s.sve s.sme
                  .running { next with sme := sme' }
              | .zaFmlallIdx nreg wv offset zn zm index =>
                  let wvVal := ((s.getReg wv) &&& 0xFFFFFFFF).toNat
                  let sme' := smeZaFmlallIdxState nreg.toNat
                    s.sve.vl wvVal offset.toNat zn.val zm.val index.toNat
                    s.fpmr s.sve s.sme
                  .running { next with sme := sme' }
              | .zaQuad kind form bits nreg wv offset zn zm =>
                  let wvVal := ((s.getReg wv) &&& 0xFFFFFFFF).toNat
                  let sme' := smeZaQuadState kind form bits.toNat nreg.toNat
                    s.sve.vl wvVal offset.toNat zn.val zm.val s.sve s.sme
                  .running { next with sme := sme' }
              | .zaQuadIdx kind bits nreg wv offset zn zm index =>
                  let wvVal := ((s.getReg wv) &&& 0xFFFFFFFF).toNat
                  let sme' := smeZaQuadIdxState kind bits.toNat nreg.toNat
                    s.sve.vl wvVal offset.toNat zn.val zm.val index.toNat
                    s.sve s.sme
                  .running { next with sme := sme' }
              | .movVector imm zt =>
                  let zt' := smeMovtVectorZ s.sme.zt0 (s.sve.getZ zt)
                    imm.toNat s.sve.vl
                  .running { next with sme := { s.sme with zt0 := zt' } }
              | .movToTable imm rt =>
                  let zt' := smeMovtToTable s.sme.zt0 imm.toNat
                    (s.getReg rt)
                  .running { next with sme := { s.sme with zt0 := zt' } }
              | .movFromTable imm rt =>
                  let v := smeMovtFromTable s.sme.zt0 imm.toNat
                  .running (next.setReg rt v)
              | .movaMulti toZa nreg bits vertical tile wv imm z =>
                  let wvVal := ((s.getReg wv) &&& (0xFFFFFFFF : UInt64)).toNat
                  if toZa then
                    let sme' := smeMovaMultiWrite vertical bits.toNat s.sve.vl
                      nreg.toNat tile.toNat wvVal imm.toNat z.val
                      s.sve s.sme
                    .running { next with sme := sme' }
                  else
                    let sve' := smeMovaMultiRead vertical bits.toNat s.sve.vl
                      nreg.toNat tile.toNat wvVal imm.toNat z.val
                      s.sve s.sme
                    .running { next with sve := sve' }
              | .movaArray toArray nreg wv offset z =>
                  let wvVal := ((s.getReg wv) &&& (0xFFFFFFFF : UInt64)).toNat
                  if toArray then
                    let sme' := smeArrayMovaWrite s.sve.vl nreg.toNat wvVal
                      offset.toNat z.val s.sve s.sme
                    .running { next with sme := sme' }
                  else
                    let sve' := smeArrayMovaRead s.sve.vl nreg.toNat wvVal
                      offset.toNat z.val s.sve s.sme
                    .running { next with sve := sve' }
              | .movazArray nreg wv offset z =>
                  let wvVal := ((s.getReg wv) &&& (0xFFFFFFFF : UInt64)).toNat
                  let (sve', sme') := smeArrayMovaz s.sve.vl nreg.toNat wvVal
                    offset.toNat z.val s.sve s.sme
                  .running { next with sve := sve', sme := sme' }
              | .rdSvl xd imm6 =>
                  let delta := sextBits imm6 6 * Int.ofNat (s.effectiveStreamingVl / 8)
                  .running (next.setReg xd (UInt64.ofInt delta))
              | .addSvl xd xn imm6 =>
                  let delta := sextBits imm6 6 * Int.ofNat (s.effectiveStreamingVl / 8)
                  let base := s.getReg xn true
                  .running (next.setReg xd (base + UInt64.ofInt delta) true)
              | .addSpl xd xn imm6 =>
                  let delta := sextBits imm6 6 * Int.ofNat (s.effectiveStreamingVl / 64)
                  let base := s.getReg xn true
                  .running (next.setReg xd (base + UInt64.ofInt delta) true)
              | .zeroZa nvec ngrp wv offset =>
                  let wvVal := ((s.getReg wv) &&& (0xFFFFFFFF : UInt64)).toNat
                  let sme' := smeZeroZaGroups s.sve.vl nvec.toNat ngrp.toNat
                    wvVal offset.toNat s.sme
                  .running { next with sme := sme' }
          | .smeAddZa vertical tile pg1 pg2 z =>
              let pred1 := s.sve.getP pg1.toNat
              let pred2 := s.sve.getP pg2.toNat
              let sme' := smeAddVecToZa vertical s.sve.vl tile.toNat
                pred1 pred2 (s.sve.getZ z) s.sme
              .running { next with sme := sme' }
          | .smeMopa signed1 signed2 isSub srcBits bits tile pg1 pg2 zn zm =>
              let pred1 := s.sve.getP pg1.toNat
              let pred2 := s.sve.getP pg2.toNat
              let sme' := smeMopa signed1 signed2 isSub
                srcBits.toNat bits.toNat s.sve.vl tile.toNat
                pred1 pred2 (s.sve.getZ zn) (s.sve.getZ zm) s.sme
              .running { next with sme := sme' }
          | .smeFpMopa isSub tile pg1 pg2 zn zm =>
              let pred1 := s.sve.getP pg1.toNat
              let pred2 := s.sve.getP pg2.toNat
              let sme' := smeFpMopa isSub s.sve.vl tile.toNat
                pred1 pred2 (s.sve.getZ zn) (s.sve.getZ zm) s.sme
              .running { next with sme := sme' }
          | .smeBfMopa isSub tile pg1 pg2 zn zm =>
              let pred1 := s.sve.getP pg1.toNat
              let pred2 := s.sve.getP pg2.toNat
              let sme' := smeBfMopa isSub s.sve.vl tile.toNat
                pred1 pred2 (s.sve.getZ zn) (s.sve.getZ zm) s.sme
              .running { next with sme := sme' }
          | .smeLuti is4 bits count imm zd zn =>
              let sve' := smeLutiApply is4 bits.toNat s.sve.vl count.toNat
                imm.toNat zd.val (s.sve.getZ zn) s.sme.zt0 s.sve
              .running { next with sve := sve' }
          | .sveReduceAdd unsigned bits dd pg zn =>
              let pred := s.sve.getP pg.toNat
              let res := sveReduceAddZ unsigned bits.toNat s.sve.vl pred
                (s.sve.getZ zn)
              .running { next with fp := s.fp.setD dd res }
          | .svePredBin pg bits op zd zm =>
              let pred := s.sve.getP pg.toNat
              let r := svePredBinZ bits.toNat s.sve.vl op pred
                (s.sve.getZ zd) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd r }
          | .sveImmArith isSub shift8 bits zd imm8 =>
              let r := sveImmArithZ isSub shift8 bits.toNat s.sve.vl imm8
                (s.sve.getZ zd)
              .running { next with sve := s.sve.setZ zd r }
          | .sveImmMinMax signed isMax bits zd imm8 =>
              let r := sveImmMinMaxZ signed isMax bits.toNat s.sve.vl imm8
                (s.sve.getZ zd)
              .running { next with sve := s.sve.setZ zd r }
          | .sveDupM n immr imms zd =>
              match sveDupMZ s.sve.vl n immr imms with
              | none => .fault "invalid logical immediate"
              | some z => .running { next with sve := s.sve.setZ zd z }
          | .sveUnaryInt op bits pg zd zn =>
              let pred := s.sve.getP pg.toNat
              let z := sveUnaryIntZ op bits.toNat s.sve.vl pred
                (s.sve.getZ zd) (s.sve.getZ zn)
              .running { next with sve := s.sve.setZ zd z }
          | .sveExtend unsigned srcBits bits pg zd zn =>
              let pred := s.sve.getP pg.toNat
              let r := sveExtendZ unsigned srcBits.toNat bits.toNat s.sve.vl pred
                (s.sve.getZ zd) (s.sve.getZ zn)
              .running { next with sve := s.sve.setZ zd r }
          | .sveFrecpx kind size pg zd zn =>
              match kind with
              | .frecpx =>
                  let pred := s.sve.getP pg.toNat
                  let z := sveFrecpxZ (vecSizeBits size) s.sve.vl pred
                    (s.sve.getZ zd) (s.sve.getZ zn)
                  .running { next with sve := s.sve.setZ zd z }
              | .frecpe | .frsqrte =>
                  let altfp := s.featAfp && ((s.fp.fpcr &&& fpcrAhBit) != 0)
                  let isSqrt := kind == .frsqrte
                  let z := sveFrecpZ isSqrt (vecSizeBits size) s.sve.vl
                    altfp s.featRpres (s.sve.getZ zn)
                  .running { next with sve := s.sve.setZ zd z }
          | .sveTrig bits op =>
              match op with
              | .ftsmul zd zn zm =>
                  let z := sveFtsmulZ bits.toNat s.sve.vl
                    (s.sve.getZ zn) (s.sve.getZ zm)
                  .running { next with sve := s.sve.setZ zd z }
              | .ftssel zd zn zm =>
                  let z := sveFtsselZ bits.toNat s.sve.vl
                    (s.sve.getZ zn) (s.sve.getZ zm)
                  .running { next with sve := s.sve.setZ zd z }
              | .ftmad imm zdn zm =>
                  let z := sveFtmadZ bits.toNat imm.toNat s.sve.vl
                    (s.sve.getZ zdn) (s.sve.getZ zm)
                  .running { next with sve := s.sve.setZ zdn z }
          | .sveBfscale pg zd zm =>
              let pred := s.sve.getP pg.toNat
              let z := sveBfscaleZ s.sve.vl pred
                (s.sve.getZ zd) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveFscale size pg zd zm =>
              let pred := s.sve.getP pg.toNat
              let z := sveFscaleZ (vecSizeBits size) s.sve.vl pred
                (s.sve.getZ zd) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveFlogb size pg zd zn =>
              let pred := s.sve.getP pg.toNat
              let z := sveFlogbZ (vecSizeBits size) s.sve.vl pred
                (s.sve.getZ zd) (s.sve.getZ zn)
              .running { next with sve := s.sve.setZ zd z }
          | .svePrefetch _ _ _ _ _ _ _ =>
              .running next
          | .sveFpUnary op size pg zd zn =>
              let pred := s.sve.getP pg.toNat
              let z := sveFpUnaryZ (vecSizeBits size) s.sve.vl op pred
                (s.sve.getZ zd) (s.sve.getZ zn)
              .running { next with sve := s.sve.setZ zd z }
          | .sveFpRint mode size pg zd zn =>
              let pred := s.sve.getP pg.toNat
              let z := sveFpRintZ (vecSizeBits size) s.sve.vl mode pred
                (s.sve.getZ zd) (s.sve.getZ zn)
              .running { next with sve := s.sve.setZ zd z }
          | .sveFpCvt kind size pg zd zn =>
              let pred := s.sve.getP pg.toNat
              let z := sveFpCvtZ (vecSizeBits size) s.sve.vl kind pred
                (s.sve.getZ zd) (s.sve.getZ zn)
              .running { next with sve := s.sve.setZ zd z }
          | .sveFpCross op sFromD pg zd zn =>
              let pred := s.sve.getP pg.toNat
              let z := sveFpCrossZ s.sve.vl op sFromD pred
                (s.sve.getZ zd) (s.sve.getZ zn)
              .running { next with sve := s.sve.setZ zd z }
          | .sveFpReduce op size pd pg zn =>
              let pred := s.sve.getP pg.toNat
              let val := sveFpReduce op (vecSizeBits size) s.sve.vl pred
                (s.sve.getZ zn)
              let fp' :=
                if size == .d2 then s.fp.setD pd val
                else if size == .h8 || size == .h4 then s.fp.setH pd val.toUInt32
                else s.fp.setS pd val.toUInt32
              .running { next with fp := fp' }
          | .sveFpAddAcc size pd pg zm =>
              let pred := s.sve.getP pg.toNat
              let bits := vecSizeBits size
              let acc :=
                if size == .d2 then s.fp.getD pd
                else if size == .h8 || size == .h4 then (s.fp.getH pd).toUInt64
                else (s.fp.getS pd).toUInt64
              let val := sveFpAddAcc bits s.sve.vl acc pred (s.sve.getZ zm)
              let fp' :=
                if size == .d2 then s.fp.setD pd val
                else if size == .h8 || size == .h4 then s.fp.setH pd val.toUInt32
                else s.fp.setS pd val.toUInt32
              .running { next with fp := fp' }
          | .sveIntReduce signed isMax bits pd pg zn =>
              let pred := s.sve.getP pg.toNat
              let val := sveIntReduce signed isMax bits.toNat s.sve.vl pred
                (s.sve.getZ zn)
              let fp' :=
                if bits == 64 then s.fp.setD pd val
                else s.fp.setS pd val.toUInt32
              .running { next with fp := fp' }
          | .sveBitReduce kind bits pd pg zn =>
              let pred := s.sve.getP pg.toNat
              let val := sveBitReduce kind bits.toNat s.sve.vl pred (s.sve.getZ zn)
              let fp' :=
                if bits == 64 then s.fp.setD pd val
                else s.fp.setS pd val.toUInt32
              .running { next with fp := fp' }
          | .sveLast isAfter bits pd pg zn =>
              let pred := s.sve.getP pg.toNat
              let val := sveLast isAfter bits.toNat s.sve.vl pred (s.sve.getZ zn)
              let fp' :=
                if bits == 64 then s.fp.setD pd val
                else s.fp.setS pd val.toUInt32
              .running { next with fp := fp' }
          | .sveSetffr =>
              let mask := svePtrueMask 31 8 s.sve.vl
              .running { next with sve := { s.sve with ffr := mask } }
          | .sveWrffr pn =>
              .running { next with sve := { s.sve with ffr := s.sve.getP pn.toNat } }
          | .sveRdffr pd pg predicated =>
              let vlMask := svePtrueMask 31 8 s.sve.vl
              let ffr := s.sve.ffr.bitAnd vlMask
              let r := if predicated then ffr.bitAnd (s.sve.getP pg.toNat) else ffr
              .running { next with sve := s.sve.setP pd.toNat r }
          | .sveGather isStore bits signedIdx scaled pg zt rn zm =>
              let base := s.getReg rn true
              let pred := s.sve.getP pg.toNat
              let idx := s.sve.getZ zm
              if isStore then
                let mem' := sveScatterMem s.mem base idx pred bits.toNat s.sve.vl
                  signedIdx scaled (s.sve.getZ zt)
                .running { next with mem := mem' }
              else
                let z := sveGatherZ s.mem base idx pred bits.toNat s.sve.vl signedIdx scaled
                .running { next with sve := s.sve.setZ zt z }
          | .sveMovPredImm bits zd imm8 shift8 pg =>
              let pred := s.sve.getP pg.toNat
              let z := sveMovPredImmZ bits.toNat s.sve.vl imm8 shift8 pred
                (s.sve.getZ zd)
              .running { next with sve := s.sve.setZ zd z }
          | .sveMovPredGpr bits zd rm pg =>
              let pred := s.sve.getP pg.toNat
              let z := sveMovPredGprZ bits.toNat s.sve.vl pred
                (s.sve.getZ zd) (s.getReg rm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveMovImm bits zd imm8 shift8 =>
              let r := sveMovImmZ bits.toNat s.sve.vl imm8 shift8
              .running { next with sve := s.sve.setZ zd r }
          | .memRegOffset bits isLoad signed dest64 rt rn rm option scaled =>
              let raw := s.getReg rm
              let ext :=
                match option with
                | 2 => raw &&& 0xFFFFFFFF
                | 6 => signExtend32 (raw &&& 0xFFFFFFFF)
                | 3 => raw
                | 7 => raw
                | _ => raw
              let amount :=
                if !scaled then 0
                else if bits == 16 then 1 else if bits == 32 then 2
                else if bits == 64 then 3 else 0
              let addr := s.getReg rn true + lsl64 ext amount
              if isLoad then
                let rawV :=
                  if bits == 8 then (s.mem.read8 addr).toUInt64
                  else if bits == 16 then
                    let lo := (s.mem.read8 addr).toUInt64
                    let hi := (s.mem.read8 (addr + 1)).toUInt64
                    lo ||| (hi <<< 8)
                  else if bits == 32 then (s.mem.read32 addr).toUInt64
                  else s.mem.read64 addr
                let loaded : UInt64 :=
                  if !signed then rawV
                  else if bits == 8 then
                    if dest64 then signExtend8 rawV else signExtend8 rawV &&& 0xFFFFFFFF
                  else if bits == 16 then
                    if dest64 then signExtend16 rawV else signExtend16 rawV &&& 0xFFFFFFFF
                  else if bits == 32 then
                    if dest64 then signExtend32 rawV else rawV &&& 0xFFFFFFFF
                  else rawV
                .running (next.setReg rt loaded)
              else
                if bits == 8 then
                  .running { next with mem := s.mem.write8 addr (UInt8.ofNat ((s.getReg rt) &&& 0xFF).toNat) }
                else if bits == 16 then
                  let v := s.getReg rt
                  let mem1 := s.mem.write8 addr (UInt8.ofNat (v &&& 0xFF).toNat)
                  .running { next with mem := mem1.write8 (addr + 1) (UInt8.ofNat ((v >>> 8) &&& 0xFF).toNat) }
                else if bits == 32 then
                  .running { next with mem := s.mem.write32 addr (s.getReg rt).toUInt32 }
                else .running { next with mem := s.mem.write64 addr (s.getReg rt) }
          | .svePtrue counter bits pattern pd =>
              if counter then
                let elements := s.sve.vl / bits.toNat
                let raw := encodePredCount bits.toNat elements elements false
                let mask := PReg.zero.setWord 0 raw
                .running { next with sve := s.sve.setP pd.toNat mask }
              else
                let mask := svePtrueMask pattern bits.toNat s.sve.vl
                .running { next with sve := s.sve.setP pd.toNat mask }
          | .svePfalse pd =>
              .running { next with sve := s.sve.setP pd.toNat PReg.zero }
          | .sveLoadReplicate bits zt rn pg imm6 =>
              let eb := bits.toNat / 8
              let addr := s.getReg rn true + UInt64.ofNat (imm6.toNat * eb)
              let pred := s.sve.getP pg.toNat
              let z := sveLoadReplicateZ s.mem addr pred bits.toNat s.sve.vl
              .running { next with sve := s.sve.setZ zt z }
          | .sveLoadReplicateExt signed srcBits bits zt rn pg imm6 =>
              let srcBytes := srcBits.toNat / 8
              let addr := s.getReg rn true + UInt64.ofNat (imm6.toNat * srcBytes)
              let pred := s.sve.getP pg.toNat
              let z := sveLoadReplicateExtZ s.mem addr pred
                srcBits.toNat bits.toNat s.sve.vl signed
              .running { next with sve := s.sve.setZ zt z }
          | .sveLoadReplicateQuad bits zt rn pg isReg offset imm4 =>
              let eb : Nat := bits.toNat / 8
              let addr := s.getReg rn true +
                (if isReg then s.getReg offset true * UInt64.ofNat eb
                 else UInt64.ofNat (imm4.toNat * 16))
              let pred := s.sve.getP pg.toNat
              let z := sveLoadReplicateQuadZ s.mem addr pred bits.toNat s.sve.vl
              .running { next with sve := s.sve.setZ zt z }
          | .sveLoadReplicateOcta bits zt rn pg isReg offset imm4 =>
              let shift := if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let addr := s.getReg rn true +
                (if isReg then lsl64 (s.getReg offset) shift
                 else UInt64.ofInt (sextBits imm4 4 * 32))
              let pred := s.sve.getP pg.toNat
              let z := sveLoadReplicateOctaZ s.mem addr pred bits.toNat s.sve.vl
              .running { next with sve := s.sve.setZ zt z }
          | .sveMovGpr bits zd rs =>
              let z := sveReplicateZ bits.toNat s.sve.vl (s.getReg rs)
              .running { next with sve := s.sve.setZ zd z }
          | .sveArith isSub bits zd zn zm =>
              let z := sveArithZ isSub bits.toNat s.sve.vl
                (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveLogic kind zd zn zm =>
              let z := sveLogicZ kind (s.sve.getZ zn) (s.sve.getZ zm)
              .running { next with sve := s.sve.setZ zd z }
          | .sveContig isStore bits zt rn pg =>
              let addr := s.getReg rn true
              let pred := s.sve.getP pg.toNat
              if isStore then
                let mem' := sveStoreContigMem (s.sve.getZ zt) s.mem addr pred
                  bits.toNat s.sve.vl
                .running { next with mem := mem' }
              else
                let z := sveLoadContigZ s.mem addr pred bits.toNat s.sve.vl
                .running { next with sve := s.sve.setZ zt z }
          | .sveContigMulti isStore nreg bits zt rn pg isReg offset imm4 =>
              let shift := if bits == 8 then 0 else if bits == 16 then 1
                else if bits == 32 then 2 else 3
              let vlBytes := s.sve.vl / 8
              let addr := s.getReg rn true +
                (if isReg then lsl64 (s.getReg offset) shift
                 else UInt64.ofInt (sextBits imm4 4 *
                   Int.ofNat (nreg.toNat * vlBytes)))
              let pred := s.sve.getP pg.toNat
              if isStore != 0 then
                let mem' := sveContigMultiStoreState s.sve s.mem addr pred
                  bits.toNat nreg.toNat s.sve.vl zt.val
                .running { next with mem := mem' }
              else
                let sve' := sveContigMultiLoadState s.mem addr pred
                  bits.toNat nreg.toNat s.sve.vl zt.val s.sve
                .running { next with sve := sve' }
          | .sveContigNt isStore bits zt rn pg =>
              let addr := s.getReg rn true
              let pred := s.sve.getP pg.toNat
              if isStore then
                let mem' := sveStoreContigMem (s.sve.getZ zt) s.mem addr pred
                  bits.toNat s.sve.vl
                .running { next with mem := mem' }
              else
                let z := sveLoadContigZ s.mem addr pred bits.toNat s.sve.vl
                .running { next with sve := s.sve.setZ zt z }
          | .atomicOp bits op acquire release rs rt rn =>
              let addr := s.getReg rn true
              let bytes := (bits / 8).toNat
              let mask := laneMaskN bits.toNat
              let old := readLeAux s.mem addr bytes 0
              let operand := s.getReg rs &&& mask
              let newVal : UInt64 :=
                match op with
                | .swp => operand
                | .ldadd => (old + operand) &&& mask
                | .ldclr => (old &&& ~~~operand) &&& mask
                | .ldeor => (old ^^^ operand) &&& mask
                | .ldset => (old ||| operand) &&& mask
                | .ldsmax =>
                    if laneSignedN operand bits.toNat > laneSignedN old bits.toNat
                    then operand else old
                | .ldsmin =>
                    if laneSignedN operand bits.toNat < laneSignedN old bits.toNat
                    then operand else old
                | .ldumax => if operand > old then operand else old
                | .ldumin => if operand < old then operand else old
              let mem' := writeLeAux s.mem addr newVal bytes 0
              let next1 := next.setReg rt old
              .running { next1 with mem := mem' }
          | .atomicCas bits acquire release rs rt rn =>
              let addr := s.getReg rn true
              let bytes := (bits / 8).toNat
              let mask := laneMaskN bits.toNat
              let expected := s.getReg rs &&& mask
              let old := readLeAux s.mem addr bytes 0
              let next1 := next.setReg rs old
              if old == expected then
                let mem' := writeLeAux s.mem addr (s.getReg rt &&& mask) bytes 0
                .running { next1 with mem := mem' }
              else .running next1
          | .structSingle isLoad numRegs hasLane lane size isPost rm rt rn =>
              let base := s.getReg rn true
              if hasLane then
                let bits := vecSizeBits size
                let ebBytes := bits / 8
                let idx := lane.toNat
                let lanes := 128 / bits
                let nextAddr :=
                  if rm.val = 31 then base + UInt64.ofNat ebBytes
                  else base + s.getReg rm
                if isLoad then
                  let raw := readLeAux s.mem base ebBytes 0
                  let v := s.fp.getV rt
                  let v' := if idx >= lanes then v else setVecLane v bits idx raw
                  let next1 := { next with fp := s.fp.setV rt v' }
                  let next2 := if isPost then next1.setReg rn nextAddr true else next1
                  .running next2
                else
                  let raw :=
                    if idx >= lanes then 0 else vecLaneFlat (s.fp.getV rt) bits idx
                  let mem' := writeLeAux s.mem base raw ebBytes 0
                  let next1 := { next with mem := mem' }
                  let next2 := if isPost then next1.setReg rn nextAddr true else next1
                  .running next2
              else
                let q := vecSizeIsQ size
                let regBytes := if q then 16 else 8
                let total := regBytes * numRegs.toNat
                let nextAddr :=
                  if rm.val = 31 then base + UInt64.ofNat total else base + s.getReg rm
                if isLoad then
                  let fp' := structLoadSingle s.fp s.mem base size numRegs.toNat rt
                  let next1 := { next with fp := fp' }
                  let next2 := if isPost then next1.setReg rn nextAddr true else next1
                  .running next2
                else
                  let mem' := structStoreSingle s.fp s.mem base size numRegs.toNat rt
                  let next1 := { next with mem := mem' }
                  let next2 := if isPost then next1.setReg rn nextAddr true else next1
                  .running next2
          | .structGroup isLoad numRegs size isPost rm rt rn =>
              let base := s.getReg rn true
              let regBytes := if vecSizeIsQ size then 16 else 8
              let total := regBytes * numRegs.toNat
              let nextAddr :=
                if rm.val = 31 then base + UInt64.ofNat total else base + s.getReg rm
              if isLoad then
                let fp' := structLoadGroup s.fp s.mem base size numRegs.toNat rt
                let next1 := { next with fp := fp' }
                let next2 := if isPost then next1.setReg rn nextAddr true else next1
                .running next2
              else
                let mem' := structStoreGroup s.fp s.mem base size numRegs.toNat rt
                let next1 := { next with mem := mem' }
                let next2 := if isPost then next1.setReg rn nextAddr true else next1
                .running next2
          | .structReplicate numRegs size isPost rm rt rn =>
              let base := s.getReg rn true
              let ebBytes := vecSizeBits size / 8
              let total := ebBytes * numRegs.toNat
              let nextAddr :=
                if rm.val = 31 then base + UInt64.ofNat total else base + s.getReg rm
              let fp' := structLoadReplicate s.fp s.mem base size numRegs.toNat rt
              let next1 := { next with fp := fp' }
              let next2 := if isPost then next1.setReg rn nextAddr true else next1
              .running next2
          | .structPair isLoad size isPost rm rt rn =>
              let base := s.getReg rn true
              let q := vecSizeIsQ size
              let regBytes := if q then 16 else 8
              let total := 2 * regBytes
              let nextAddr :=
                if rm.val = 31 then base + UInt64.ofNat total else base + s.getReg rm
              if isLoad then
                let fp' := structLoadPair s.fp s.mem base size rt
                let next1 := { next with fp := fp' }
                let next2 := if isPost then next1.setReg rn nextAddr true else next1
                .running next2
              else
                let mem' := structStorePair s.fp s.mem base size rt
                let next1 := { next with mem := mem' }
                let next2 := if isPost then next1.setReg rn nextAddr true else next1
                .running next2
          | .pairwiseLong unsigned accumulate srcBits isQ rd rn =>
              let r := vecPairwiseLongApply unsigned accumulate srcBits isQ
                (s.fp.getV rn) (s.fp.getV rd)
              .running { next with fp := s.fp.setV rd r }
          | .cnt size rd rn =>
              let r := vecCntApply size (s.fp.getV rn)
              .running { next with fp := s.fp.setV rd r }
          | .revBlock blockBits size rd rn =>
              let r := vecReverseBlocksApply blockBits size (s.fp.getV rn)
              .running { next with fp := s.fp.setV rd r }
          | .satBin size op rd rn rm =>
              let r := vecSatBin size op (s.fp.getV rn) (s.fp.getV rm)
              .running { next with fp := s.fp.setV rd r }
          | .logicImmW kind rd rn n immr imms =>
              match bitMaskImm? (n &&& 1) immr imms with
              | none => .fault "invalid logical immediate"
              | some mask =>
                  let a := (s.getReg rn).toUInt32
                  let imm32 := mask.toUInt32
                  let r : UInt32 :=
                    match kind with
                    | .and => a &&& imm32
                    | .orr => a ||| imm32
                    | .eor => a ^^^ imm32
                    | .ands => a &&& imm32
                  let next1 := next.setReg rd r.toUInt64
                  match kind with
                  | .ands =>
                      let f : Flags :=
                        { n := ((r >>> 31) &&& 1) != 0
                          z := r == 0
                          c := false
                          v := false }
                      .running (next1.setFlags f)
                  | _ => .running next1
          | .mulLong isSigned isSub rd rn rm ra =>
              let x := s.getReg rn &&& 0xFFFFFFFF
              let y := s.getReg rm &&& 0xFFFFFFFF
              let a : UInt64 := if isSigned then signExtend32 x else x
              let b : UInt64 := if isSigned then signExtend32 y else y
              let prod := a * b
              let acc := s.getReg ra
              let res := if isSub then acc - prod else acc + prod
              .running (next.setReg rd res)
          | .ldpsw mode rt rt2 rn imm7 =>
              let base := s.getReg rn true
              let addr := pairAddress32 base imm7
              let loadAddr := if mode == .post then base else addr
              let v1 := signExtend32 (s.mem.read32 loadAddr).toUInt64
              let v2 := signExtend32 (s.mem.read32 (loadAddr + 4)).toUInt64
              let next1 := (next.setReg rt v1).setReg rt2 v2
              let next2 :=
                if mode == .offset || mode == .noAlloc then next1 else next1.setReg rn addr true
              .running next2
          | .barrierOp kind option =>
              match kind with
              | .wfet =>
                  let rt := x option.toNat
                  .wait next (.wfet rt) (s.getReg rt)
              | .wfit =>
                  let rt := x option.toNat
                  .wait next (.wfit rt) (s.getReg rt)
              | _ => .running next
          | .clrex _ => .running { next with exclusive := none }
          | .hint imm =>
              if imm == 3 then .wait next .wfi 0
              else if imm == 2 then .wait next .wfe 0
              else .running next
          | .hvc imm16 => .hvc next imm16
          | .smc imm16 => .smc next imm16
          | .addExt is64 isSub setFlags rd rn rm option shift =>
              let raw := extendRegValue (s.getReg rm) option
              let shifted := lsl64 raw ((shift &&& 7).toNat)
              if is64 then
                let a := s.getReg rn true
                let res := if isSub then a - shifted else a + shifted
                let next1 :=
                  if setFlags then (next.setReg rd res).setFlags
                      (if isSub then Flags.ofSub a shifted else Flags.ofAdd a shifted)
                  else next.setReg rd res true
                .running next1
              else
                let a := (s.getReg rn true).toUInt32
                let b := shifted.toUInt32
                let res := if isSub then a - b else a + b
                let next1 :=
                  if setFlags then (next.setReg rd res.toUInt64).setFlags
                      (if isSub then flagsSub32 a b else flagsAdd32 a b)
                  else next.setReg rd res.toUInt64 true
                .running next1
          | .ccmpReg is64 isCmn rn rm nzcv cond =>
              let f : Flags :=
                if cond.holds s.flags then
                  if is64 then
                    let a := s.getReg rn
                    let b := s.getReg rm
                    if isCmn then Flags.ofAdd a b else Flags.ofSub a b
                  else
                    let a := (s.getReg rn).toUInt32
                    let b := (s.getReg rm).toUInt32
                    if isCmn then flagsAdd32 a b else flagsSub32 a b
                else flagsOfNzcv nzcv
              .running (next.setFlags f)
          | .ccmpImm is64 isCmn rn imm5 nzcv cond =>
              let imm := (imm5 &&& 0x1F).toUInt64
              let f : Flags :=
                if cond.holds s.flags then
                  if is64 then
                    let a := s.getReg rn
                    if isCmn then Flags.ofAdd a imm else Flags.ofSub a imm
                  else
                    let a := (s.getReg rn).toUInt32
                    let b := imm.toUInt32
                    if isCmn then flagsAdd32 a b else flagsSub32 a b
                else flagsOfNzcv nzcv
              .running (next.setFlags f)
          | .scalarCvtW unsigned isDouble rd rn =>
              let raw := s.getReg rn
              let f : Float :=
                if unsigned then
                  Float.ofInt (((raw &&& 0xFFFFFFFF).toNat) : Int)
                else
                  Float.ofInt (laneSignedN raw 32)
              let fp' : FpState :=
                if isDouble then s.fp.setD rd (bitsFloat f)
                else s.fp.setS rd (bitsFloat32 (Float.toFloat32 f))
              .running { next with fp := fp' }
          | .pairQLoad bits mode rt rt2 rn imm7 =>
              let base := s.getReg rn true
              let addr := pairAddressBits base bits imm7
              let loadAddr := if mode == .post then base else addr
              let fp' : FpState :=
                if bits == 32 then
                  (s.fp.setS rt (s.mem.read32 loadAddr)).setS rt2
                    (s.mem.read32 (loadAddr + 4))
                else if bits == 64 then
                  let v1 : VReg := { lo := s.mem.read64 loadAddr, hi := 0 }
                  let v2 : VReg := { lo := s.mem.read64 (loadAddr + 8), hi := 0 }
                  (s.fp.setV rt v1).setV rt2 v2
                else
                  let v1 : VReg := { lo := s.mem.read64 loadAddr, hi := s.mem.read64 (loadAddr + 8) }
                  let v2 : VReg := { lo := s.mem.read64 (loadAddr + 16), hi := s.mem.read64 (loadAddr + 24) }
                  (s.fp.setV rt v1).setV rt2 v2
              let updated :=
                if mode == .pre || mode == .post then next.setReg rn addr true
                else next
              .running { updated with fp := fp' }
          | .pairQStore bits mode rt rt2 rn imm7 =>
              let base := s.getReg rn true
              let addr := pairAddressBits base bits imm7
              let storeAddr := if mode == .post then base else addr
              let updated :=
                if mode == .pre || mode == .post then next.setReg rn addr true
                else next
              if bits == 32 then
                let mem1 := s.mem.write32 storeAddr (s.fp.getS rt)
                let mem2 := mem1.write32 (storeAddr + 4) (s.fp.getS rt2)
                .running { updated with mem := mem2 }
              else if bits == 64 then
                let mem1 := s.mem.write64 storeAddr (s.fp.getD rt)
                let mem2 := mem1.write64 (storeAddr + 8) (s.fp.getD rt2)
                .running { updated with mem := mem2 }
              else
                let v1 := s.fp.getV rt
                let v2 := s.fp.getV rt2
                let mem1 := s.mem.write64 storeAddr v1.lo
                let mem1 := mem1.write64 (storeAddr + 8) v1.hi
                let mem1 := mem1.write64 (storeAddr + 16) v2.lo
                let mem1 := mem1.write64 (storeAddr + 24) v2.hi
                .running { updated with mem := mem1 }
          | .addp size rd rn rm =>
              let mask := laneMaskN (vecSizeBits size)
              let r := vecPairwise size (fun a b => (a + b) &&& mask)
                (s.fp.getV rn) (s.fp.getV rm)
              .running { next with fp := s.fp.setV rd r }
          | .faddp size rd rn rm =>
              let r := vecPairwise size (fun a b => vecFpBinLane size .fadd a b)
                (s.fp.getV rn) (s.fp.getV rm)
              .running { next with fp := s.fp.setV rd r }
          | .ext size index rd rn rm =>
              let bytesPer := if size = .b16 then 16 else 8
              let idx := index.toNat
              let result :=
                if idx >= bytesPer then { lo := 0, hi := 0 }
                else vecFromLanes size (fun j =>
                  let k := idx + j
                  if k < bytesPer then vecLaneFlat (s.fp.getV rn) 8 k
                  else vecLaneFlat (s.fp.getV rm) 8 (k - bytesPer))
              .running { next with fp := s.fp.setV rd result }
          | .vBitwiseQ0 kind rd rn rm =>
              let a := s.fp.getV rn
              let b := s.fp.getV rm
              let r :=
                if kind == 0 then (a.lo &&& b.lo)
                else if kind == 1 then (a.lo ||| b.lo)
                else if kind == 2 then (a.lo ^^^ b.lo)
                else (a.lo &&& ~~~b.lo)
              .running { next with fp := s.fp.setV rd { lo := r, hi := 0 } }
          | .vshll high srcBits rd rn =>
              let fp' := widenShiftApply s.fp true high srcBits srcBits rd rn
              .running { next with fp := fp' }
          | .vxtn high destBits rd rn =>
              let db := destBits.toNat
              let sb := db * 2
              let srcPerHalf := 64 / sb
              let lanes := 64 / db
              let src := s.fp.getV rn
              let rec go : Nat → Nat → UInt64 → UInt64
                | 0, _, acc => acc
                | fuel + 1, j, acc =>
                    let halfIdx := j / srcPerHalf
                    let laneInHalf := j % srcPerHalf
                    let srcHalf := if halfIdx == 0 then src.lo else src.hi
                    let raw := laneGetN srcHalf sb laneInHalf
                    let v := raw &&& laneMaskN db
                    go fuel (j + 1) (acc ||| (v <<< UInt64.ofNat (db * j)))
              let resHalf := go lanes 0 0
              let r : VReg := if high then { lo := (s.fp.getV rd).lo, hi := resHalf }
                              else { lo := resHalf, hi := 0 }
              .running { next with fp := s.fp.setV rd r }
          | .vShiftVec unsigned size rd rn rm =>
              let bits := vecSizeBits size
              let f := fun x y =>
                let sh := laneSignedN y bits
                let mask := laneMaskN bits
                if sh >= 0 then
                  if sh.toNat >= bits then 0
                  else lsl64 x sh.toNat &&& mask
                else
                  let n := (-sh).toNat
                  if n >= bits then
                    if unsigned then 0
                    else if ((x >>> UInt64.ofNat (bits - 1)) &&& 1) != 0 then mask else 0
                  else if unsigned then
                    (x >>> UInt64.ofNat n) &&& mask
                  else
                    asr64 (signExtendN x bits) n &&& mask
              let r := vecMap2 size f (s.fp.getV rn) (s.fp.getV rm)
              .running { next with fp := s.fp.setV rd r }
          | .vdupGpr bits rd rn =>
              let v := s.getReg rn
              let reg : VReg :=
                if bits == 8 then
                  let x := repByte8 v
                  { lo := x, hi := x }
                else if bits == 16 then
                  let h := v &&& 0xFFFF
                  let w := h ||| (h <<< 16)
                  let x := w ||| (w <<< 32)
                  { lo := x, hi := x }
                else if bits == 32 then
                  let x := repWord2 v
                  { lo := x, hi := x }
                else { lo := v, hi := v }
              .running { next with fp := s.fp.setV rd reg }
          | .byteMemIndexed isLoad signed dest64 bits mode rt rn imm9 =>
              let base := s.getReg rn true
              let offset :=
                if mode == .offset then
                  UInt64.ofNat (imm9.toNat * (if bits == 16 then 2 else 1))
                else UInt64.ofInt (sextBits imm9 9)
              let addr := if mode == .post then base else base + offset
              let raw : UInt64 :=
                if bits == 8 then (s.mem.read8 addr).toUInt64
                else
                  let lo := (s.mem.read8 addr).toUInt64
                  let hi := (s.mem.read8 (addr + 1)).toUInt64
                  lo ||| (hi <<< 8)
              let loaded : UInt64 :=
                if !isLoad then 0
                else if !signed then raw
                else if dest64 then
                  if bits == 8 then signExtend8 raw else signExtend16 raw
                else
                  if bits == 8 then signExtend8 raw &&& 0xFFFFFFFF
                  else signExtend16 raw &&& 0xFFFFFFFF
              let st : State :=
                if isLoad then next.setReg rt loaded
                else
                  if bits == 8 then
                    { next with mem := (s.mem.write8 addr
                        (UInt8.ofNat ((s.getReg rt) &&& 0xFF).toNat)) }
                  else
                    let v := s.getReg rt
                    let mem1 := s.mem.write8 addr (UInt8.ofNat (v &&& 0xFF).toNat)
                    { next with mem := (mem1.write8 (addr + 1)
                        (UInt8.ofNat ((v >>> 8) &&& 0xFF).toNat)) }
              if mode == .unscaled || mode == .offset then .running st
              else .running (st.setReg rn (base + offset) true)
          | .qUnscaled isLoad rt rn imm9 =>
              let addr := s.getReg rn true + UInt64.ofInt (sextBits imm9 9)
              if isLoad then
                let v : VReg := { lo := s.mem.read64 addr, hi := s.mem.read64 (addr + 8) }
                .running { next with fp := s.fp.setV rt v }
              else
                let v := s.fp.getV rt
                let mem1 := s.mem.write64 addr v.lo
                .running { next with mem := mem1.write64 (addr + 8) v.hi }
          | .fpLoad isDouble mode rt rn imm9 =>
              let base := s.getReg rn true
              let offset := UInt64.ofInt (sextBits imm9 9)
              let addr := if mode = .post then base else base + offset
              let fp' :=
                if isDouble then s.fp.setD rt (s.mem.read64 addr)
                else s.fp.setS rt (s.mem.read32 addr)
              if mode = .unscaled then
                .running { next with fp := fp' }
              else
                let updated := (next.setReg rn (base + offset) true)
                .running { updated with fp := fp' }
          | .fpStore isDouble mode rt rn imm9 =>
              let base := s.getReg rn true
              let offset := UInt64.ofInt (sextBits imm9 9)
              let addr := if mode = .post then base else base + offset
              let mem' :=
                if isDouble then s.mem.write64 addr (s.fp.getD rt)
                else s.mem.write32 addr (s.fp.getS rt)
              if mode = .unscaled then
                .running { next with mem := mem' }
              else
                .running ((next.setReg rn (base + offset) true).setFlags next.flags |> fun x => { x with mem := mem' })
          | .fpRegOffset bits isLoad rt rn rm option scaled =>
              let raw := s.getReg rm
              let ext :=
                match option with
                | 2 => raw &&& 0xFFFFFFFF
                | 6 => signExtend32 (raw &&& 0xFFFFFFFF)
                | _ => raw
              let amount :=
                if !scaled then 0
                else if bits == 32 then 2
                else if bits == 64 then 3
                else 4
              let addr := s.getReg rn true + lsl64 ext amount
              if isLoad then
                if bits == 128 then
                  let v : VReg := { lo := s.mem.read64 addr, hi := s.mem.read64 (addr + 8) }
                  .running { next with fp := s.fp.setV rt v }
                else if bits == 64 then
                  .running { next with fp := s.fp.setD rt (s.mem.read64 addr) }
                else
                  .running { next with fp := s.fp.setS rt (s.mem.read32 addr) }
              else
                if bits == 128 then
                  let v := s.fp.getV rt
                  let mem1 := s.mem.write64 addr v.lo
                  .running { next with mem := mem1.write64 (addr + 8) v.hi }
                else if bits == 64 then
                  .running { next with mem := s.mem.write64 addr (s.fp.getD rt) }
                else
                  .running { next with mem := s.mem.write32 addr (s.fp.getS rt) }
          | .reduce kind size rd rn =>
              let fp' := reduceVecApply s.fp kind size rd rn
              .running { next with fp := fp' }
          | .tlbi isVa isInner rt =>
              .tlbi next isVa isInner rt
          | .tlbiOp op2 isInner rt =>
              .tlbiOp next op2 isInner rt
          | .dcZva rt =>
              .dcZva next rt
          | .dcSetWay op rt =>
              .dcSetWay next op rt
          | .fmovGprToH is64 rd rn =>
              let v := (s.getReg rn) &&& 0xFFFF
              .running { next with fp := s.fp.setH rd v.toUInt32 }
          | .fmovHToGpr is64 rd rn =>
              let v := (s.fp.getH rn).toUInt64
              .running (next.setReg rd (if is64 then v else v &&& 0xFFFFFFFF))
          | .fcvtIntW mode srcDouble rd rn =>
              let f : Float :=
                if srcDouble then floatBits (s.fp.getD rn)
                else Float32.toFloat (float32Bits (s.fp.getS rn))
              let v := scalarCvtIntValue mode f &&& 0xFFFFFFFF
              .running (next.setReg rd v)
  | .vShiftImm size op shift rd rn =>
      let bits := vecSizeBits size
      let sh := shift.toNat
      let rounding : UInt64 := if sh == 0 then 0 else (1 : UInt64) <<< UInt64.ofNat (sh - 1)
      let f : UInt64 → UInt64 :=
        match op with
        | .shl => fun x => x <<< UInt64.ofNat sh
        | .ushr => fun x => x >>> UInt64.ofNat sh
        | .sshr => fun x => asr64 (signExtendN x bits) sh
        | .ssra => fun x => asr64 (signExtendN x bits) sh
        | .usra => fun x => x >>> UInt64.ofNat sh
        | .srsra | .srshr => fun x =>
            let v := laneSignedN x bits
            let denom : Nat := (1 : Nat) <<< sh
            let r := floorDivIntNat (v + (rounding.toNat : Int)) denom
            signedLaneToBits r bits &&& laneMaskN bits
        | .ursra | .urshr => fun x =>
            let denom : Nat := (1 : Nat) <<< sh
            let r : Nat := (x.toNat + rounding.toNat) / denom
            UInt64.ofNat r &&& laneMaskN bits
        | .sqshl => fun x =>
            sveClampSigned (laneSignedN x bits * ((2 : Int) ^ sh)) bits
        | .uqshl => fun x =>
            let v : Nat := x.toNat <<< sh
            let m : Nat := (laneMaskN bits).toNat
            if v > m then laneMaskN bits else UInt64.ofNat v
        | .sqshlu => fun x =>
            let v := laneSignedN x bits
            if v < 0 then 0
            else
              let m : Nat := (laneMaskN bits).toNat
              let u : Nat := v.toNat <<< sh
              if u > m then laneMaskN bits else UInt64.ofNat u
        | .sri | .sli => fun x => x
      let mapped := vecMap1 size f (s.fp.getV rn)
      let result :=
        match op with
        | .ssra | .usra | .srsra | .ursra =>
            vecMap2 size (fun acc x => acc + x) (s.fp.getV rd) mapped
        | .sri =>
            vecMap2 size (fun acc x =>
              let m := laneMaskN bits
              if sh >= bits then acc &&& m
              else
                let highMask := (m <<< UInt64.ofNat (bits - sh)) &&& m
                (acc &&& highMask) ||| ((x >>> UInt64.ofNat sh) &&& (m ^^^ highMask))) (s.fp.getV rd) (s.fp.getV rn)
        | .sli =>
            vecMap2 size (fun acc x =>
              let m := laneMaskN bits
              let lowMask : UInt64 := if sh == 0 then 0 else ((1 : UInt64) <<< UInt64.ofNat sh) - 1
              (acc &&& lowMask) ||| ((x <<< UInt64.ofNat sh) &&& (m ^^^ lowMask))) (s.fp.getV rd) (s.fp.getV rn)
        | _ => mapped
      .running { next with fp := s.fp.setV rd result }
  | .ubfm rd rn immr imms =>
      .running (next.setReg rd (ubfmValue (s.getReg rn) immr imms))
  | .sbfm rd rn immr imms =>
      .running (next.setReg rd (sbfmValue (s.getReg rn) immr imms))
  | .ubfmW rd rn immr imms =>
      .running (next.setReg rd (ubfmValue32 (s.getReg rn).toUInt32 immr imms).toUInt64)
  | .sbfmW rd rn immr imms =>
      .running (next.setReg rd (sbfmValue32 (s.getReg rn).toUInt32 immr imms).toUInt64)
  | .andImm rd rn n immr imms =>
      match bitMaskImm? n immr imms with
      | some imm => .running (next.setReg rd (s.getReg rn &&& imm))
      | none => .fault "invalid logical immediate"
  | .orrImm rd rn n immr imms =>
      match bitMaskImm? n immr imms with
      | some imm => .running (next.setReg rd (s.getReg rn ||| imm))
      | none => .fault "invalid logical immediate"
  | .eorImm rd rn n immr imms =>
      match bitMaskImm? n immr imms with
      | some imm => .running (next.setReg rd (s.getReg rn ^^^ imm))
      | none => .fault "invalid logical immediate"
  | .andsImm rd rn n immr imms =>
      match bitMaskImm? n immr imms with
      | some imm =>
          let r := s.getReg rn &&& imm
          let f : Flags :=
            { n := (r >>> 63) != 0, z := r == 0, c := false, v := false }
          .running ((next.setReg rd r).setFlags f)
      | none => .fault "invalid logical immediate"
  | .udiv rd rn rm =>
      let a := s.getReg rn
      let b := s.getReg rm
      let v := if b == 0 then 0 else a / b
      .running (next.setReg rd v)
  | .sdiv rd rn rm =>
      let a := s.getReg rn
      let b := s.getReg rm
      let v :=
        if b == 0 then 0
        else if a == 0x8000000000000000 && b == 0xFFFFFFFFFFFFFFFF then 0x8000000000000000
        else intToU64 (Int.tdiv (u64ToInt a) (u64ToInt b))
      .running (next.setReg rd v)
  | .lslv rd rn rm =>
      let n := (s.getReg rm &&& 63).toNat
      .running (next.setReg rd (lsl64 (s.getReg rn) n))
  | .lsrv rd rn rm =>
      let n := (s.getReg rm &&& 63).toNat
      .running (next.setReg rd (lsr64 (s.getReg rn) n))
  | .asrv rd rn rm =>
      let n := (s.getReg rm &&& 63).toNat
      .running (next.setReg rd (asr64 (s.getReg rn) n))
  | .rorv rd rn rm =>
      let n := (s.getReg rm &&& 63).toNat
      .running (next.setReg rd (ror64 (s.getReg rn) n))
  | .clz rd rn =>
      .running (next.setReg rd (clz64 (s.getReg rn)))
  | .rbit rd rn =>
      .running (next.setReg rd (rbit64 (s.getReg rn)))
  | .rev16 rd rn =>
      .running (next.setReg rd (rev16_64 (s.getReg rn)))
  | .rev32 rd rn =>
      .running (next.setReg rd (rev32_64 (s.getReg rn)))
  | .rev rd rn =>
      .running (next.setReg rd (rev64 (s.getReg rn)))
  | .mrs rd id false =>
      .sysRead next rd id
  | .mrs rd id true =>
      .sysRead128 next rd id
  | .msr id rn false =>
      .sysWrite next id rn
  | .msr id rn true =>
      .sysWrite128 next id rn
  | .eret =>
      .eret next
  | .b imm26 =>
      .running { next with pc := branchTarget s.pc imm26 26 }
  | .bl imm26 =>
      let retAddr := s.pc + 4
      .running { (next.setReg (x 30) retAddr) with pc := branchTarget s.pc imm26 26 }
  | .br rn =>
      .running { next with pc := s.getReg rn, btype := btiBrNextBType s rn }
  | .blr rn =>
      let target := s.getReg rn
      .running { (next.setReg (x 30) (s.pc + 4)) with
        pc := target, btype := 2 }
  | .bCond cond imm19 _ =>
      if cond.holds s.flags then
        .running { next with pc := branchTarget s.pc imm19 19 }
      else
        .running next
  | .cbz rt imm19 =>
      if s.getReg rt == 0 then
        .running { next with pc := branchTarget s.pc imm19 19 }
      else
        .running next
  | .cbnz rt imm19 =>
      if s.getReg rt != 0 then
        .running { next with pc := branchTarget s.pc imm19 19 }
      else
        .running next
  | .cbz32 rt imm19 =>
      if (s.getReg rt).toUInt32 == 0 then
        .running { next with pc := branchTarget s.pc imm19 19 }
      else
        .running next
  | .cbnz32 rt imm19 =>
      if (s.getReg rt).toUInt32 != 0 then
        .running { next with pc := branchTarget s.pc imm19 19 }
      else
        .running next
  | .ldrLiteral64 rt imm19 =>
      let addr := loadLiteralTarget s.pc imm19
      .running (next.setReg rt (s.mem.read64 addr))
  | .ldrLiteral32 rt imm19 =>
      let addr := loadLiteralTarget s.pc imm19
      .running (next.setReg rt (s.mem.read32 addr).toUInt64)
  | .ldrQ rt rn imm12 =>
      let addr := s.getReg rn true + lsl64 ((imm12 &&& 0xFFF).toUInt64) 4
      let v : VReg := { lo := s.mem.read64 addr, hi := s.mem.read64 (addr + 8) }
      .running { next with fp := s.fp.setV rt v }
  | .strQ rt rn imm12 =>
      let addr := s.getReg rn true + lsl64 ((imm12 &&& 0xFFF).toUInt64) 4
      let v := s.fp.getV rt
      let mem1 := s.mem.write64 addr v.lo
      .running { next with mem := mem1.write64 (addr + 8) v.hi }
  | .ldrD rt rn imm12 =>
      let addr := s.getReg rn true + lsl64 ((imm12 &&& 0xFFF).toUInt64) 3
      .running { next with fp := s.fp.setD rt (s.mem.read64 addr) }
  | .strD rt rn imm12 =>
      let addr := s.getReg rn true + lsl64 ((imm12 &&& 0xFFF).toUInt64) 3
      .running { next with mem := s.mem.write64 addr (s.fp.getD rt) }
  | .ldrS rt rn imm12 =>
      let addr := s.getReg rn true + lsl64 ((imm12 &&& 0xFFF).toUInt64) 2
      .running { next with fp := s.fp.setS rt (s.mem.read32 addr) }
  | .strS rt rn imm12 =>
      let addr := s.getReg rn true + lsl64 ((imm12 &&& 0xFFF).toUInt64) 2
      .running { next with mem := s.mem.write32 addr (s.fp.getS rt) }
  | .ldr64 rt rn imm12 =>
      let addr := s.getReg rn true + lsl64 ((imm12 &&& 0xFFF).toUInt64) 3
      .running (next.setReg rt (s.mem.read64 addr))
  | .str64 rt rn imm12 =>
      let addr := s.getReg rn true + lsl64 ((imm12 &&& 0xFFF).toUInt64) 3
      let v := s.getReg rt
      .running { next with mem := s.mem.write64 addr v }
  | .ldr32 rt rn imm12 =>
      let addr := s.getReg rn true + lsl64 ((imm12 &&& 0xFFF).toUInt64) 2
      .running (next.setReg rt (s.mem.read32 addr).toUInt64)
  | .str32 rt rn imm12 =>
      let addr := s.getReg rn true + lsl64 ((imm12 &&& 0xFFF).toUInt64) 2
      let v := (s.getReg rt).toUInt32
      .running { next with mem := s.mem.write32 addr v }
  | .ldrb rt rn imm12 =>
      let addr := s.getReg rn true + UInt64.ofNat ((imm12 &&& 0xFFF).toNat)
      .running (next.setReg rt (s.mem.read8 addr).toUInt64)
  | .strb rt rn imm12 =>
      let addr := s.getReg rn true + UInt64.ofNat ((imm12 &&& 0xFFF).toNat)
      let v := UInt8.ofNat ((s.getReg rt) &&& 0xFF).toNat
      .running { next with mem := s.mem.write8 addr v }
  | .ldrh rt rn imm12 =>
      let addr := s.getReg rn true + UInt64.ofNat ((imm12 &&& 0xFFF).toNat * 2)
      let lo := (s.mem.read8 addr).toUInt64
      let hi := (s.mem.read8 (addr + 1)).toUInt64
      .running (next.setReg rt (lo ||| (hi <<< 8)))
  | .strh rt rn imm12 =>
      let addr := s.getReg rn true + UInt64.ofNat ((imm12 &&& 0xFFF).toNat * 2)
      let v := s.getReg rt
      let lo := UInt8.ofNat (v &&& 0xFF).toNat
      let hi := UInt8.ofNat ((v >>> 8) &&& 0xFF).toNat
      .running { next with mem := (s.mem.write8 addr lo).write8 (addr + 1) hi }
  | .ldrsb64 rt rn imm12 =>
      let addr := s.getReg rn true + UInt64.ofNat ((imm12 &&& 0xFFF).toNat)
      .running (next.setReg rt (signExtend8 (s.mem.read8 addr).toUInt64))
  | .ldrsh64 rt rn imm12 =>
      let addr := s.getReg rn true + UInt64.ofNat ((imm12 &&& 0xFFF).toNat * 2)
      let lo := (s.mem.read8 addr).toUInt64
      let hi := (s.mem.read8 (addr + 1)).toUInt64
      .running (next.setReg rt (signExtend16 (lo ||| (hi <<< 8))))
  | .ldrsw rt rn imm12 =>
      let addr := s.getReg rn true + UInt64.ofNat ((imm12 &&& 0xFFF).toNat * 4)
      .running (next.setReg rt (signExtend32 (s.mem.read32 addr).toUInt64))
  | .ldrswPost rt rn imm9 =>
      let base := s.getReg rn true
      let v := signExtend32 (s.mem.read32 base).toUInt64
      let next1 := next.setReg rt v
      .running (next1.setReg rn (base + UInt64.ofInt (sextBits imm9 9)) true)
  | .ldrswPre rt rn imm9 =>
      let addr := s.getReg rn true + UInt64.ofInt (sextBits imm9 9)
      let v := signExtend32 (s.mem.read32 addr).toUInt64
      let next1 := next.setReg rt v
      .running (next1.setReg rn addr true)
  | .ldr64Reg rt rn rm =>
      let addr := s.getReg rn true + s.getReg rm
      .running (next.setReg rt (s.mem.read64 addr))
  | .str64Reg rt rn rm =>
      let addr := s.getReg rn true + s.getReg rm
      .running { next with mem := s.mem.write64 addr (s.getReg rt) }
  | .ldr32Reg rt rn rm =>
      let addr := s.getReg rn true + s.getReg rm
      .running (next.setReg rt (s.mem.read32 addr).toUInt64)
  | .str32Reg rt rn rm =>
      let addr := s.getReg rn true + s.getReg rm
      .running { next with mem := s.mem.write32 addr (s.getReg rt).toUInt32 }
  | .ldrbReg rt rn rm =>
      let addr := s.getReg rn true + s.getReg rm
      .running (next.setReg rt (s.mem.read8 addr).toUInt64)
  | .strbReg rt rn rm =>
      let addr := s.getReg rn true + s.getReg rm
      let v := UInt8.ofNat ((s.getReg rt) &&& 0xFF).toNat
      .running { next with mem := s.mem.write8 addr v }
  | .ldrhReg rt rn rm =>
      let addr := s.getReg rn true + s.getReg rm
      let lo := (s.mem.read8 addr).toUInt64
      let hi := (s.mem.read8 (addr + 1)).toUInt64
      .running (next.setReg rt (lo ||| (hi <<< 8)))
  | .strhReg rt rn rm =>
      let addr := s.getReg rn true + s.getReg rm
      let v := s.getReg rt
      let lo := UInt8.ofNat (v &&& 0xFF).toNat
      let hi := UInt8.ofNat ((v >>> 8) &&& 0xFF).toNat
      .running { next with mem := (s.mem.write8 addr lo).write8 (addr + 1) hi }
  | .ldr64Post rt rn imm9 =>
      let base := s.getReg rn true
      let v := s.mem.read64 base
      let next1 := next.setReg rt v
      .running (next1.setReg rn (base + UInt64.ofInt (sextBits imm9 9)) true)
  | .str64Post rt rn imm9 =>
      let base := s.getReg rn true
      let mem1 := s.mem.write64 base (s.getReg rt)
      .running { (next.setReg rn (base + UInt64.ofInt (sextBits imm9 9)) true) with mem := mem1 }
  | .ldr64Pre rt rn imm9 =>
      let addr := s.getReg rn true + UInt64.ofInt (sextBits imm9 9)
      let v := s.mem.read64 addr
      let next1 := next.setReg rt v
      .running (next1.setReg rn addr true)
  | .str64Pre rt rn imm9 =>
      let addr := s.getReg rn true + UInt64.ofInt (sextBits imm9 9)
      let mem1 := s.mem.write64 addr (s.getReg rt)
      .running { (next.setReg rn addr true) with mem := mem1 }
  | .ldr32Post rt rn imm9 =>
      let base := s.getReg rn true
      let v := (s.mem.read32 base).toUInt64
      let next1 := next.setReg rt v
      .running (next1.setReg rn (base + UInt64.ofInt (sextBits imm9 9)) true)
  | .str32Post rt rn imm9 =>
      let base := s.getReg rn true
      let mem1 := s.mem.write32 base (s.getReg rt).toUInt32
      .running { (next.setReg rn (base + UInt64.ofInt (sextBits imm9 9)) true) with mem := mem1 }
  | .ldr32Pre rt rn imm9 =>
      let addr := s.getReg rn true + UInt64.ofInt (sextBits imm9 9)
      let v := (s.mem.read32 addr).toUInt64
      let next1 := next.setReg rt v
      .running (next1.setReg rn addr true)
  | .str32Pre rt rn imm9 =>
      let addr := s.getReg rn true + UInt64.ofInt (sextBits imm9 9)
      let mem1 := s.mem.write32 addr (s.getReg rt).toUInt32
      .running { (next.setReg rn addr true) with mem := mem1 }
  | .ldar64 rt rn =>
      .running (next.setReg rt (s.mem.read64 (s.getReg rn true)))
  | .stlr64 rt rn =>
      .running { next with mem := s.mem.write64 (s.getReg rn true) (s.getReg rt) }
  | .ldxr64 rt rn =>
      let addr := s.getReg rn true
      let next1 := next.setReg rt (s.mem.read64 addr)
      .running { next1 with exclusive := some addr }
  | .stxr64 ws rt rn =>
      let addr := s.getReg rn true
      if s.exclusive == some addr then
        let next1 := next.setReg ws 0
        .running { next1 with mem := s.mem.write64 addr (s.getReg rt), exclusive := none }
      else
        .running (next.setReg ws 1)
  | .ldar32 rt rn =>
      .running (next.setReg rt (s.mem.read32 (s.getReg rn true)).toUInt64)
  | .stlr32 rt rn =>
      .running { next with mem := s.mem.write32 (s.getReg rn true) (s.getReg rt).toUInt32 }
  | .ldxr32 rt rn =>
      let addr := s.getReg rn true
      let next1 := next.setReg rt (s.mem.read32 addr).toUInt64
      .running { next1 with exclusive := some addr }
  | .stxr32 ws rt rn =>
      let addr := s.getReg rn true
      if s.exclusive == some addr then
        let next1 := next.setReg ws 0
        .running { next1 with mem := s.mem.write32 addr (s.getReg rt).toUInt32, exclusive := none }
      else
        .running (next.setReg ws 1)
  | .ldadd64 rs rt rn =>
      let addr := s.getReg rn true
      let old := s.mem.read64 addr
      let next1 := next.setReg rt old
      .running { next1 with mem := s.mem.write64 addr (old + s.getReg rs) }
  | .ldadd32 rs rt rn =>
      let addr := s.getReg rn true
      let old := s.mem.read32 addr
      let next1 := next.setReg rt old.toUInt64
      .running { next1 with mem := s.mem.write32 addr (old + (s.getReg rs).toUInt32) }
  | .cas64 rs rt rn =>
      let addr := s.getReg rn true
      let old := s.mem.read64 addr
      let next1 := next.setReg rs old
      if old == s.getReg rs then
        .running { next1 with mem := s.mem.write64 addr (s.getReg rt) }
      else .running next1
  | .cas32 rs rt rn =>
      let addr := s.getReg rn true
      let old := s.mem.read32 addr
      let next1 := next.setReg rs old.toUInt64
      if old == (s.getReg rs).toUInt32 then
        .running { next1 with mem := s.mem.write32 addr (s.getReg rt).toUInt32 }
      else .running next1
  | .ldur64 rt rn imm9 =>
      let addr := se9Address (s.getReg rn true) imm9
      .running (next.setReg rt (s.mem.read64 addr))
  | .stur64 rt rn imm9 =>
      let addr := se9Address (s.getReg rn true) imm9
      .running { next with mem := s.mem.write64 addr (s.getReg rt) }
  | .ldur32 rt rn imm9 =>
      let addr := se9Address (s.getReg rn true) imm9
      .running (next.setReg rt (s.mem.read32 addr).toUInt64)
  | .stur32 rt rn imm9 =>
      let addr := se9Address (s.getReg rn true) imm9
      .running { next with mem := s.mem.write32 addr (s.getReg rt).toUInt32 }
  | .ldpQ rt rt2 rn imm7 =>
      let addr := pairAddressQ (s.getReg rn true) imm7
      let v1 : VReg := { lo := s.mem.read64 addr, hi := s.mem.read64 (addr + 8) }
      let v2 : VReg := { lo := s.mem.read64 (addr + 16), hi := s.mem.read64 (addr + 24) }
      .running { next with fp := (s.fp.setV rt v1).setV rt2 v2 }
  | .stpQ rt rt2 rn imm7 =>
      let addr := pairAddressQ (s.getReg rn true) imm7
      let v1 := s.fp.getV rt
      let v2 := s.fp.getV rt2
      let mem1 := s.mem.write64 addr v1.lo
      let mem1 := mem1.write64 (addr + 8) v1.hi
      let mem1 := mem1.write64 (addr + 16) v2.lo
      .running { next with mem := mem1.write64 (addr + 24) v2.hi }
  | .ldp64 mode rt rt2 rn imm7 =>
      let base := s.getReg rn true
      let addr := pairAddress base imm7
      let loadAddr := if mode == .post then base else addr
      let next1 := next.setReg rt (s.mem.read64 loadAddr)
      let next2 := next1.setReg rt2 (s.mem.read64 (loadAddr + 8))
      if mode == .offset || mode == .noAlloc then .running next2
      else .running (next2.setReg rn addr true)
  | .stp64 mode rt rt2 rn imm7 =>
      let base := s.getReg rn true
      let addr := pairAddress base imm7
      let storeAddr := if mode == .post then base else addr
      let mem1 := s.mem.write64 storeAddr (s.getReg rt)
      let mem2 := mem1.write64 (storeAddr + 8) (s.getReg rt2)
      if mode == .offset || mode == .noAlloc then
        .running { next with mem := mem2 }
      else
        .running { (next.setReg rn addr true) with mem := mem2 }
  | .ldp64Pre rt rt2 rn imm7 =>
      let addr := pairAddress (s.getReg rn true) imm7
      let next1 := next.setReg rt (s.mem.read64 addr)
      let next2 := next1.setReg rt2 (s.mem.read64 (addr + 8))
      .running (next2.setReg rn addr true)
  | .stp64Pre rt rt2 rn imm7 =>
      let addr := pairAddress (s.getReg rn true) imm7
      let mem1 := s.mem.write64 addr (s.getReg rt)
      let mem2 := mem1.write64 (addr + 8) (s.getReg rt2)
      .running ((next.setReg rn addr true).setFlags next.flags |> fun x => { x with mem := mem2 })
  | .ldp64Post rt rt2 rn imm7 =>
      let base := s.getReg rn true
      let next1 := next.setReg rt (s.mem.read64 base)
      let next2 := next1.setReg rt2 (s.mem.read64 (base + 8))
      .running (next2.setReg rn (pairAddress base imm7) true)
  | .stp64Post rt rt2 rn imm7 =>
      let base := s.getReg rn true
      let mem1 := s.mem.write64 base (s.getReg rt)
      let mem2 := mem1.write64 (base + 8) (s.getReg rt2)
      .running ((next.setReg rn (pairAddress base imm7) true).setFlags next.flags |> fun x => { x with mem := mem2 })
  | .svc imm16 =>
      .svc next imm16
  | .ret rn =>
      .running { next with pc := s.getReg rn }

def exec (s : State) (i : Instr) : Outcome :=
  if s.sme.sm && instrNeedsFa64 i && !s.isFullA64Enabled then
    .fault "illegal instruction: full-A64/NEON in streaming mode without FA64"
  else if s.sme.sm && instrUsesStreamingVl i then
    let baseVl := s.sve.vl
    let vl := s.effectiveStreamingVl
    restoreOutcomeVl baseVl
      (execCore { s with sve := { s.sve with vl := vl } } i)
  else execCore s i

def step (s : State) : Outcome :=
  if s.halted then .halted s.exitCode
  else
    let w := s.instructionWord
    match decode? w with
    | some i => exec s i
    | none => .fault s!"unimplemented A64 instruction 0x{w.toNat}: {w}"

end Arm64
