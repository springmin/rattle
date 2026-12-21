-- SPDX-License-Identifier: Apache-2.0
import Arm64.Syntax.Instr
import Arm64.State.FpSimd

namespace Arm64

/-- Fixed-capacity SVE Z register storage: up to 2048 bits (32 x 64-bit words). -/
structure ZReg where
  words : Fin 32 → UInt64
deriving Inhabited

def ZReg.zero : ZReg := ⟨fun _ => 0⟩

def ZReg.getWord (z : ZReg) (i : Nat) : UInt64 :=
  if h : i < 32 then z.words ⟨i, h⟩ else 0

def ZReg.setWord (z : ZReg) (i : Nat) (v : UInt64) : ZReg :=
  if h : i < 32 then
    ⟨fun j => if j = ⟨i, h⟩ then v else z.words j⟩
  else z

def ZReg.getLane (z : ZReg) (bits idx : Nat) : UInt64 :=
  if bits >= 64 then z.getWord idx
  else
    let bitPos := bits * idx
    let wi := bitPos / 64
    let sh := bitPos % 64
    (z.getWord wi >>> UInt64.ofNat sh) &&& laneMaskN bits

def ZReg.setLane (z : ZReg) (bits idx : Nat) (v : UInt64) : ZReg :=
  if bits >= 64 then z.setWord idx v
  else
    let bitPos := bits * idx
    let wi := bitPos / 64
    let sh := bitPos % 64
    let mask := laneMaskN bits
    let old := z.getWord wi
    let keep := ~~~(mask <<< UInt64.ofNat sh)
    let nw := (old &&& keep) ||| ((v &&& mask) <<< UInt64.ofNat sh)
    z.setWord wi nw

/-- Up to 256 predicate bits (one per byte for maximum VL=2048). -/
structure PReg where
  w0 : UInt64 := 0
  w1 : UInt64 := 0
  w2 : UInt64 := 0
  w3 : UInt64 := 0
deriving DecidableEq, Repr, Inhabited

def PReg.zero : PReg := {}

def PReg.getWord (p : PReg) (i : Nat) : UInt64 :=
  match i with
  | 0 => p.w0
  | 1 => p.w1
  | 2 => p.w2
  | 3 => p.w3
  | _ => 0

def PReg.setWord (p : PReg) (i : Nat) (v : UInt64) : PReg :=
  match i with
  | 0 => { p with w0 := v }
  | 1 => { p with w1 := v }
  | 2 => { p with w2 := v }
  | 3 => { p with w3 := v }
  | _ => p

def PReg.getBit (p : PReg) (i : Nat) : Bool :=
  let wi := i / 64
  let bi := i % 64
  ((p.getWord wi >>> UInt64.ofNat bi) &&& 1) != 0

def PReg.setBit (p : PReg) (i : Nat) : PReg :=
  if i < 256 then
    let wi := i / 64
    let bi := i % 64
    p.setWord wi (p.getWord wi ||| ((1 : UInt64) <<< UInt64.ofNat bi))
  else p

def PReg.bitAnd (a b : PReg) : PReg :=
  { w0 := a.w0 &&& b.w0, w1 := a.w1 &&& b.w1,
    w2 := a.w2 &&& b.w2, w3 := a.w3 &&& b.w3 }

def PReg.bitAndNot (a b : PReg) : PReg :=
  { w0 := a.w0 &&& ~~~b.w0, w1 := a.w1 &&& ~~~b.w1,
    w2 := a.w2 &&& ~~~b.w2, w3 := a.w3 &&& ~~~b.w3 }

def PReg.bitOr (a b : PReg) : PReg :=
  { w0 := a.w0 ||| b.w0, w1 := a.w1 ||| b.w1,
    w2 := a.w2 ||| b.w2, w3 := a.w3 ||| b.w3 }

def PReg.bitXor (a b : PReg) : PReg :=
  { w0 := a.w0 ^^^ b.w0, w1 := a.w1 ^^^ b.w1,
    w2 := a.w2 ^^^ b.w2, w3 := a.w3 ^^^ b.w3 }

def PReg.isZero (p : PReg) : Bool :=
  p.w0 == 0 && p.w1 == 0 && p.w2 == 0 && p.w3 == 0

/-- Minimal SVE architectural state: VL, Z0-Z31 and P0-P15 predicate bits. -/
structure SveState where
  vl : Nat := 128
  z : Fin 32 → ZReg := fun _ => ZReg.zero
  p : Fin 16 → PReg := fun _ => PReg.zero
  ffr : PReg := PReg.zero
deriving Inhabited

/-- ResetSVEState: zero Z/P/FFR while retaining the configured VL. -/
def SveState.reset (s : SveState) : SveState :=
  { s with
      z := fun _ => ZReg.zero
      p := fun _ => PReg.zero
      ffr := PReg.zero }

def SveState.getZ (s : SveState) (r : Reg) : ZReg := s.z r

def SveState.setZ (s : SveState) (r : Reg) (v : ZReg) : SveState :=
  { s with z := fun j => if j = r then v else s.z j }

def SveState.getP (s : SveState) (i : Nat) : PReg :=
  if h : i < 16 then s.p ⟨i, h⟩ else PReg.zero

def SveState.setP (s : SveState) (i : Nat) (v : PReg) : SveState :=
  if h : i < 16 then
    { s with p := fun j => if j = ⟨i, h⟩ then v else s.p j }
  else s

/-- Minimal SME state: SVCR SM/ZA enable bits and a ZA array up to 256 rows. -/
structure SmeState where
  sm : Bool := false
  zaActive : Bool := false
  za : Fin 256 → ZReg := fun _ => ZReg.zero
  zt0 : ZReg := ZReg.zero
deriving Inhabited

def SmeState.svcr (s : SmeState) : UInt64 :=
  (if s.sm then (1 : UInt64) else 0) ||| (if s.zaActive then (2 : UInt64) else 0)

def SmeState.zeroZa (s : SmeState) : SmeState :=
  { s with za := fun _ => ZReg.zero }

end Arm64
