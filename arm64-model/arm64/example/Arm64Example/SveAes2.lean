-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SVE2.1 multi-vector AES round+mix AESEMC/AESDIMC over 2/4 Z registers
    with indexed 128-bit key segments from Zm and 512-bit key group indexing. -/

def a2Instr (decrypt : Bool) (nreg : UInt32) (dn zm : Reg)
    (index : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.aes2 decrypt nreg dn zm index)))

def a2EncodingSamples : List (Instr × UInt32) :=
  [ (a2Instr false 2 (x 0) (x 1) 0, 0x4523E820)
  , (a2Instr false 4 (x 4) (x 5) 3, 0x453FE8A4)
  , (a2Instr true 2 (x 30) (x 31) 2, 0x4533EFFE)
  , (a2Instr true 4 (x 28) (x 15) 1, 0x452FEDFC)
  , (a2Instr false 2 (x 2) (x 31) 2, 0x4533EBE2)
  , (a2Instr true 4 (x 0) (x 0) 0, 0x4527EC00)
  ]

theorem sve_aes2_encodings :
    a2EncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? (encode (a2Instr false 4 (x 24) (x 31) 2)) =
      some (a2Instr false 4 (x 24) (x 31) 2) ∧
    decode? (encode (a2Instr true 2 (x 18) (x 7) 1)) =
      some (a2Instr true 2 (x 18) (x 7) 1) ∧
    -- destination groups must be aligned and 2/4 registers
    encode (a2Instr false 2 (x 1) (x 0) 0) = 0 ∧
    encode (a2Instr false 4 (x 2) (x 0) 0) = 0 ∧
    encode (a2Instr false 3 (x 0) (x 0) 0) = 0 ∧
    encode (a2Instr false 2 (x 0) (x 0) 4) = 0 ∧
    encode (a2Instr true 4 (x 0) (x 0) 4) = 0 := by
  decide +kernel

def a2Seg (w0 w1 : UInt64) : ZReg :=
  (ZReg.zero.setWord 0 w0).setWord 1 w1

def a2St0 : ZReg := a2Seg 0x0706050403020100 0x0F0E0D0C0B0A0908
def a2Key0 : ZReg := a2Seg 0 0
def a2St1 : ZReg := a2Seg 0x7766554433221100 0xFFEEDDCCBBAA9988
def a2Key1 : ZReg := a2Seg 0x1716151413121110 0x1F1E1D1C1B1A1918
def a2St2 : ZReg := a2Seg 0x67452301EFBEADDE 0x98BADCFEEFCDAB89
def a2Key2 : ZReg := a2Seg 0xA6D2AE2816157E2B 0x3C4FCF098815F7AB

theorem sve_aes2_scalar_vectors :
    -- AESEMC = MixColumns(SubBytes(ShiftRows(state XOR key)))
    (sveAes2Z false 128 0 a2St0 a2Key0).getWord 0 = 0x51336D2C455C6A6A ∧
    (sveAes2Z false 128 0 a2St0 a2Key0).getWord 1 = 0x5C219C27615DD9B0 ∧
    (sveAes2Z true 128 0 a2St0 a2Key0).getWord 0 = 0x6E29192E1C96A313 ∧
    (sveAes2Z true 128 0 a2St0 a2Key0).getWord 1 = 0x519BBDC6B2F24F17 ∧
    (sveAes2Z false 128 0 a2St1 a2Key1).getWord 0 = 0xC15FEAD1722E0B92 ∧
    (sveAes2Z false 128 0 a2St1 a2Key1).getWord 1 = 0x798AA5F4A5B9D3C1 ∧
    (sveAes2Z true 128 0 a2St1 a2Key1).getWord 0 = 0x7673BFD42E65BFFB ∧
    (sveAes2Z true 128 0 a2St1 a2Key1).getWord 1 = 0xEB412256B317F911 ∧
    (sveAes2Z false 128 0 a2St2 a2Key2).getWord 0 = 0x718899F09FA2B618 ∧
    (sveAes2Z false 128 0 a2St2 a2Key2).getWord 1 = 0x4791A27741A2B7A0 ∧
    (sveAes2Z true 128 0 a2St2 a2Key2).getWord 0 = 0x08558045D8888DD8 ∧
    (sveAes2Z true 128 0 a2St2 a2Key2).getWord 1 = 0xCAD4DEAD36C6F93A := by
  decide +kernel

def a2Z8 (ws : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, w :: rest, acc => go (i + 1) rest (acc.setWord i w)
  go 0 ws ZReg.zero

def a2Sve (vl : Nat) (f : Nat → ZReg) : SveState :=
  { vl := vl, z := fun i => f i.val }

theorem sve_aes2_multi_vector_indexing :
    let sve := a2Sve 512 (fun r =>
      match r with
      | 0 => a2Z8 [0x0706050403020100, 0x0F0E0D0C0B0A0908,
                   0x7766554433221100, 0xFFEEDDCCBBAA9988,
                   0x67452301EFBEADDE, 0x98BADCFEEFCDAB89,
                   0x0706050403020100, 0x0F0E0D0C0B0A0908]
      | 1 => a2Z8 [0x1111111111111111, 0x2222222222222222,
                   0x3333333333333333, 0x4444444444444444,
                   0x5555555555555555, 0x6666666666666666,
                   0x7777777777777777, 0x8888888888888888]
      | 2 => a2Z8 [0x9999999999999999, 0xAAAAAAAAAAAAAAAA,
                   0xBBBBBBBBBBBBBBBB, 0xCCCCCCCCCCCCCCCC,
                   0xDDDDDDDDDDDDDDDD, 0xEEEEEEEEEEEEEEEE,
                   0xFFFFFFFFFFFFFFFF, 0x0123456789ABCDEF]
      | 4 => a2Z8 [0x0000000000000000, 0x0000000000000000,
                   0x1716151413121110, 0x1F1E1D1C1B1A1918,
                   0xA6D2AE2816157E2B, 0x3C4FCF098815F7AB,
                   0x1122334455667788, 0x99AABBCCDDEEFF00]
      | _ => ZReg.zero)
    let out := sveAes2State false 2 512 0 4 2 sve
    let need0 := a2Sve 128 (fun _ => a2Z8
      [0x67452301EFBEADDE, 0x98BADCFEEFCDAB89])
    let expSt2K2 := sveAes2Z false 128 0
      (a2Z8 [0x67452301EFBEADDE, 0x98BADCFEEFCDAB89])
      (a2Z8 [0xA6D2AE2816157E2B, 0x3C4FCF098815F7AB])
    let expSt0K2 := sveAes2Z false 128 0
      (a2Z8 [0x0706050403020100, 0x0F0E0D0C0B0A0908])
      (a2Z8 [0xA6D2AE2816157E2B, 0x3C4FCF098815F7AB])
    let expRow1seg2 := sveAes2Z false 128 0
      (a2Z8 [0x5555555555555555, 0x6666666666666666])
      (a2Z8 [0xA6D2AE2816157E2B, 0x3C4FCF098815F7AB])
    (out.getZ (x 0)).getWord 4 = expSt2K2.getWord 0 ∧
    (out.getZ (x 0)).getWord 5 = expSt2K2.getWord 1 ∧
    (out.getZ (x 0)).getWord 6 = expSt0K2.getWord 0 ∧
    (out.getZ (x 0)).getWord 7 = expSt0K2.getWord 1 ∧
    (out.getZ (x 1)).getWord 4 = expRow1seg2.getWord 0 ∧
    (out.getZ (x 1)).getWord 5 = expRow1seg2.getWord 1 := by
  native_decide

theorem sve_aes2_vl_and_decrypt_indexing :
    let sve256 := a2Sve 256 (fun r =>
      match r with
      | 0 => a2Z8 [0x0706050403020100, 0x0F0E0D0C0B0A0908,
                   0x7766554433221100, 0xFFEEDDCCBBAA9988]
      | 4 => a2Z8 [0x0000000000000000, 0x0000000000000000,
                   0x1716151413121110, 0x1F1E1D1C1B1A1918]
      | _ => ZReg.zero)
    let out256 := sveAes2State false 2 256 0 4 3 sve256
    let exp256a := sveAes2Z false 128 0 a2St0 a2Key1
    let exp256b := sveAes2Z false 128 0 a2St1 a2Key1
    let sveD := a2Sve 128 (fun r =>
      match r with
      | 0 => a2St2
      | 4 => a2Key2
      | _ => ZReg.zero)
    let outD := sveAes2State true 2 128 0 4 0 sveD
    (out256.getZ (x 0)).getWord 0 = exp256a.getWord 0 ∧
    (out256.getZ (x 0)).getWord 1 = exp256a.getWord 1 ∧
    (out256.getZ (x 0)).getWord 2 = exp256b.getWord 0 ∧
    (out256.getZ (x 0)).getWord 3 = exp256b.getWord 1 ∧
    (outD.getZ (x 0)).getWord 0 = 0x08558045D8888DD8 ∧
    (outD.getZ (x 0)).getWord 1 = 0xCAD4DEAD36C6F93A := by
  native_decide

def a2Run (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sve_aes2_exec_semantics :
    let sve := a2Sve 128 (fun r =>
      match r with
      | 0 => a2St0
      | 4 => a2Key0
      | _ => ZReg.zero)
    let s0 : State := { pc := 0x2000, sve := sve }
    let r := a2Run s0 (a2Instr false 2 (x 0) (x 4) 0)
    r.pc = 0x2004 ∧ r.sve.vl = 128 ∧
    (r.sve.getZ (x 0)).getWord 0 = 0x51336D2C455C6A6A ∧
    (r.sve.getZ (x 0)).getWord 1 = 0x5C219C27615DD9B0 := by
  native_decide

def a2SystemState (sm fa64 : Bool) (cpacr : UInt64) : MachineState :=
  { cpu := { sme := { sm := sm } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100,
             smcrEl1 := smcrEzt0Bit ||| (if fa64 then smcrFa64Bit else 0),
             smcrEl2 := (if fa64 then smcrFa64Bit else 0) ||| 0x0F,
             smcrEl3 := (if fa64 then smcrFa64Bit else 0) ||| 0x0F,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem sve_aes2_system_access :
    let op := .smeZtOp (.aes2 false 2 (x 0) (x 1) 0)
    accessTrapOfMisc? (a2SystemState true false 0x03330000) op =
      some { kind := .sme .streaming, target := .el1 } ∧
    accessTrapOfMisc? (a2SystemState true true 0x03330000) op = none ∧
    accessTrapOfMisc? (a2SystemState false false 0x03330000) op = none ∧
    accessTrapOfMisc? (a2SystemState false false 0) op =
      some { kind := .sveAccess, target := .el1 } := by
  native_decide
