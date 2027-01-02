-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE REVB/REVH/REVW reverse-within-element predicated instructions:
    merging and zeroing encodings, decode/encode round trips, size
    restrictions, byte/halfword/word group reversal and inactive handling. -/

def sveRevWithinInstr (swBits : UInt32) (zeroing : Bool) (bits pg : UInt32)
    (zd zn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.sveRevWithin swBits zeroing bits pg zd zn)))

theorem sve_rev_within_encodings :
    encode (sveRevWithinInstr 8 false 16 1 (x 0) (x 1)) = 0x05648420 ∧
    decode? 0x05648420 = some (sveRevWithinInstr 8 false 16 1 (x 0) (x 1)) ∧
    encode (sveRevWithinInstr 8 false 32 1 (x 0) (x 1)) = 0x05A48420 ∧
    decode? 0x05A48420 = some (sveRevWithinInstr 8 false 32 1 (x 0) (x 1)) ∧
    encode (sveRevWithinInstr 8 false 64 1 (x 0) (x 1)) = 0x05E48420 ∧
    decode? 0x05E48420 = some (sveRevWithinInstr 8 false 64 1 (x 0) (x 1)) ∧
    encode (sveRevWithinInstr 16 false 32 0 (x 0) (x 0)) = 0x05A58000 ∧
    decode? 0x05A58000 = some (sveRevWithinInstr 16 false 32 0 (x 0) (x 0)) ∧
    encode (sveRevWithinInstr 16 false 64 3 (x 2) (x 4)) = 0x05E58C82 ∧
    decode? 0x05E58C82 = some (sveRevWithinInstr 16 false 64 3 (x 2) (x 4)) ∧
    encode (sveRevWithinInstr 32 false 64 0 (x 0) (x 0)) = 0x05E68000 ∧
    decode? 0x05E68000 = some (sveRevWithinInstr 32 false 64 0 (x 0) (x 0)) := by
  decide +kernel

theorem sve_rev_within_zeroing_encodings :
    encode (sveRevWithinInstr 8 true 32 1 (x 0) (x 1)) = 0x05A4A420 ∧
    decode? 0x05A4A420 = some (sveRevWithinInstr 8 true 32 1 (x 0) (x 1)) ∧
    encode (sveRevWithinInstr 16 true 64 3 (x 2) (x 4)) = 0x05E5AC82 ∧
    decode? 0x05E5AC82 = some (sveRevWithinInstr 16 true 64 3 (x 2) (x 4)) ∧
    encode (sveRevWithinInstr 32 true 64 0 (x 0) (x 0)) = 0x05E6A000 ∧
    decode? 0x05E6A000 = some (sveRevWithinInstr 32 true 64 0 (x 0) (x 0)) := by
  decide +kernel

def mkP (bits : List Nat) : PReg :=
  bits.foldl (fun p i => p.setBit i) PReg.zero

def zOfAux (bits : Nat) (vals : List UInt64) (i : Nat) (z : ZReg) : ZReg :=
  match vals with
  | [] => z
  | v :: rest => zOfAux bits rest (i + 1) (z.setLane bits i v)

def zOf (bits : Nat) (vals : List UInt64) : ZReg :=
  zOfAux bits vals 0 ZReg.zero

def revWithinRun (predBits : List Nat) (zd zn : ZReg) (i : Instr) : State :=
  let sve : SveState :=
    let s : SveState := { vl := 128 }
    let s := s.setP 1 (mkP predBits)
    let s := s.setZ (x 3) zd
    let s := s.setZ (x 4) zn
    s
  let mem := Memory.write32 Memory.zero 0x2000 (encode i)
  let s0 : State := { pc := 0x2000, sve := sve, mem := mem }
  match step s0 with
  | .running s' => s'
  | _ => {}

def lanesOf (bits : Nat) (z : ZReg) : List UInt64 :=
  (List.range (128 / bits)).map fun i => z.getLane bits i

theorem sve_revb_semantics :
    let zd := zOf 16 [0x1234, 0xAAAA, 0xABCD, 0xBBBB,
      0xCCCC, 0xDDDD, 0xEEEE, 0xFFFF]
    let zn := zOf 16 [0x00FF, 0x1111, 0x8001, 0x2222,
      0x3333, 0x4444, 0x5555, 0x6666]
    let m := revWithinRun [0, 4] zd zn
      (sveRevWithinInstr 8 false 16 1 (x 3) (x 4))
    let z := revWithinRun [0, 4] zd zn
      (sveRevWithinInstr 8 true 16 1 (x 3) (x 4))
    lanesOf 16 (m.sve.getZ (x 3)) =
      [0xFF00, 0xAAAA, 0x0180, 0xBBBB, 0xCCCC, 0xDDDD, 0xEEEE, 0xFFFF] ∧
    lanesOf 16 (z.sve.getZ (x 3)) =
      [0xFF00, 0, 0x0180, 0, 0, 0, 0, 0] ∧
    m.pc = 0x2004 := by
  native_decide

theorem sve_revh_semantics :
    let zd := zOf 32 [0x11223344, 0x55667788, 0xAABBCCDD, 0xEEFF0011]
    let zn := zOf 32 [0x01020304, 0, 0x05060708, 0]
    let m := revWithinRun [0, 8] zd zn
      (sveRevWithinInstr 16 false 32 1 (x 3) (x 4))
    let z := revWithinRun [0, 8] zd zn
      (sveRevWithinInstr 16 true 32 1 (x 3) (x 4))
    lanesOf 32 (m.sve.getZ (x 3)) =
      [0x03040102, 0x55667788, 0x07080506, 0xEEFF0011] ∧
    lanesOf 32 (z.sve.getZ (x 3)) =
      [0x03040102, 0, 0x07080506, 0] ∧
    m.pc = 0x2004 := by
  native_decide

theorem sve_revw_semantics :
    let zd := zOf 64 [0x1122334455667788, 0x99AABBCCDDEEFF00]
    let zn := zOf 64 [0x0102030405060708, 0x1112131415161718]
    let m := revWithinRun [0] zd zn
      (sveRevWithinInstr 32 false 64 1 (x 3) (x 4))
    let z := revWithinRun [0] zd zn
      (sveRevWithinInstr 32 true 64 1 (x 3) (x 4))
    lanesOf 64 (m.sve.getZ (x 3)) =
      [0x0506070801020304, 0x99AABBCCDDEEFF00] ∧
    lanesOf 64 (z.sve.getZ (x 3)) =
      [0x0506070801020304, 0] ∧
    m.pc = 0x2004 := by
  native_decide
