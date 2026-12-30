-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FP/SIMD scalar pair load/store: LDP/STP S/D offset/pre-post-index,
    LDNP/STNP S/D/Q no-allocate pair accesses, writeback rules, and
    scalar-load upper-lane clearing. -/

def fpPairLoad (bits : UInt32) (mode : FpMemMode) (rt rt2 rn : Reg)
    (imm7 : UInt32) : Instr :=
  .vFp (.misc (.pairQLoad bits mode rt rt2 rn imm7))

def fpPairStore (bits : UInt32) (mode : FpMemMode) (rt rt2 rn : Reg)
    (imm7 : UInt32) : Instr :=
  .vFp (.misc (.pairQStore bits mode rt rt2 rn imm7))

def fpPairEncodingSamples : List (Instr × UInt32) :=
  [ (fpPairLoad 32 .offset (x 0) (x 1) (x 2) 2, 0x2D410440)
  , (fpPairStore 32 .offset (x 0) (x 1) (x 2) 2, 0x2D010440)
  , (fpPairLoad 32 .pre (x 0) (x 1) (x 2) 2, 0x2DC10440)
  , (fpPairStore 32 .pre (x 0) (x 1) (x 2) 2, 0x2D810440)
  , (fpPairLoad 32 .post (x 0) (x 1) (x 2) 2, 0x2CC10440)
  , (fpPairStore 32 .post (x 0) (x 1) (x 2) 2, 0x2C810440)
  , (fpPairLoad 32 .noAlloc (x 0) (x 1) (x 2) 2, 0x2C410440)
  , (fpPairStore 32 .noAlloc (x 0) (x 1) (x 2) 2, 0x2C010440)
  , (fpPairLoad 64 .offset (x 0) (x 1) (x 2) 2, 0x6D410440)
  , (fpPairStore 64 .offset (x 0) (x 1) (x 2) 2, 0x6D010440)
  , (fpPairLoad 64 .pre (x 0) (x 1) (x 2) 2, 0x6DC10440)
  , (fpPairStore 64 .pre (x 0) (x 1) (x 2) 2, 0x6D810440)
  , (fpPairLoad 64 .post (x 0) (x 1) (x 2) 2, 0x6CC10440)
  , (fpPairStore 64 .post (x 0) (x 1) (x 2) 2, 0x6C810440)
  , (fpPairLoad 64 .noAlloc (x 0) (x 1) (x 2) 2, 0x6C410440)
  , (fpPairStore 64 .noAlloc (x 0) (x 1) (x 2) 2, 0x6C010440)
  , (fpPairLoad 128 .pre (x 0) (x 1) (x 2) 2, 0xADC10440)
  , (fpPairStore 128 .pre (x 0) (x 1) (x 2) 2, 0xAD810440)
  , (fpPairLoad 128 .post (x 0) (x 1) (x 2) 2, 0xACC10440)
  , (fpPairStore 128 .post (x 0) (x 1) (x 2) 2, 0xAC810440)
  , (fpPairLoad 128 .noAlloc (x 0) (x 1) (x 2) 2, 0xAC410440)
  , (fpPairStore 128 .noAlloc (x 0) (x 1) (x 2) 2, 0xAC010440)
  ]

theorem fp_pair_encodings :
    fpPairEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

def fpPairBaseMem : Memory :=
  let m0 := Memory.zero.write32 0x4000 0x11223344
  let m1 := m0.write32 0x4004 0x55667788
  let m2 := m1.write32 0x4008 0x99AABBCC
  let m3 := m2.write32 0x400C 0xDDEEFF00
  let m4 := m3.write64 0x5000 0x1111111111111111
  let m5 := m4.write64 0x5008 0x2222222222222222
  let m6 := m5.write64 0x5010 0x3333333333333333
  let m7 := m6.write64 0x5018 0x4444444444444444
  let m8 := m7.write64 0x6000 0xAAAA000000000001
  let m9 := m8.write64 0x6008 0xAAAA000000000002
  let m10 := m9.write64 0x6020 0xBBBB000000000001
  let m11 := m10.write64 0x6028 0xBBBB000000000002
  let m12 := m11.write64 0x6030 0xCCCC000000000001
  let m13 := m12.write64 0x6038 0xCCCC000000000002
  m13.write64 0x6010 0xAAAA000000000003

def fpPairState : State :=
  { pc := 0x1000, sp := 0x7FFF_F000
    flags := { n := false, z := false, c := false, v := false }
    mem := fpPairBaseMem
    regs := RegFile.zero.set (x 1) 0x4000
    fp := { regs := { v := fun _ => { lo := 0xDEADBEEFCAFEBABE, hi := 0xF00DCAFEBABE1234 } } } }

def checkExec (i : Instr) (setup : State) (cond : State → Bool) : Bool :=
  match exec setup i with
  | .running s' => cond s'
  | _ => false

def fpPairExecCheck : Bool :=
  -- S LDP offset: loads pair, no writeback.
  checkExec (fpPairLoad 32 .offset (x 0) (x 1) (x 2) 0)
    { fpPairState with regs := RegFile.zero.set (x 2) 0x4000 }
    (fun s' => decide (s'.fp.getS (x 0) = 0x11223344) &&
      decide (s'.fp.getS (x 1) = 0x55667788) &&
      decide (s'.getReg (x 2) = 0x4000) &&
      decide (s'.fp.getV (x 0) = { lo := 0x11223344, hi := 0 })) &&
  -- S STP offset: stores pair, no writeback.
  checkExec (fpPairStore 32 .offset (x 0) (x 1) (x 2) 0)
    { fpPairState with regs := RegFile.zero.set (x 2) 0x4100 }
    (fun s' => decide (s'.mem.read32 0x4100 = 0xCAFEBABE) &&
      decide (s'.mem.read32 0x4104 = 0xCAFEBABE) &&
      decide (s'.getReg (x 2) = 0x4100)) &&
  -- S LDP pre-index.
  checkExec (fpPairLoad 32 .pre (x 0) (x 1) (x 2) 2)
    { fpPairState with regs := RegFile.zero.set (x 2) 0x4000 }
    (fun s' => decide (s'.fp.getS (x 0) = 0x99AABBCC) &&
      decide (s'.fp.getS (x 1) = 0xDDEEFF00) &&
      decide (s'.getReg (x 2) = 0x4008)) &&
  -- S LDP post-index.
  checkExec (fpPairLoad 32 .post (x 0) (x 1) (x 2) 2)
    { fpPairState with regs := RegFile.zero.set (x 2) 0x4000 }
    (fun s' => decide (s'.fp.getS (x 0) = 0x11223344) &&
      decide (s'.fp.getS (x 1) = 0x55667788) &&
      decide (s'.getReg (x 2) = 0x4008)) &&
  -- S LDNP/STNP no-allocate: no writeback.
  checkExec (fpPairLoad 32 .noAlloc (x 0) (x 1) (x 2) 0)
    { fpPairState with regs := RegFile.zero.set (x 2) 0x4000 }
    (fun s' => decide (s'.fp.getS (x 0) = 0x11223344) &&
      decide (s'.fp.getS (x 1) = 0x55667788) &&
      decide (s'.getReg (x 2) = 0x4000)) &&
  checkExec (fpPairStore 32 .noAlloc (x 0) (x 1) (x 2) 0)
    { fpPairState with regs := RegFile.zero.set (x 2) 0x4200 }
    (fun s' => decide (s'.mem.read32 0x4200 = 0xCAFEBABE) &&
      decide (s'.mem.read32 0x4204 = 0xCAFEBABE) &&
      decide (s'.getReg (x 2) = 0x4200)) &&
  -- D LDP offset clears upper 64 bits of each vector register.
  checkExec (fpPairLoad 64 .offset (x 0) (x 1) (x 2) 0)
    { fpPairState with regs := RegFile.zero.set (x 2) 0x5000 }
    (fun s' => decide (s'.fp.getV (x 0) = { lo := 0x1111111111111111, hi := 0 }) &&
      decide (s'.fp.getV (x 1) = { lo := 0x2222222222222222, hi := 0 })) &&
  -- D LDP pre/post-index.
  checkExec (fpPairLoad 64 .pre (x 0) (x 1) (x 2) 1)
    { fpPairState with regs := RegFile.zero.set (x 2) 0x5000 }
    (fun s' => decide (s'.fp.getD (x 0) = 0x2222222222222222) &&
      decide (s'.fp.getD (x 1) = 0x3333333333333333) &&
      decide (s'.getReg (x 2) = 0x5008)) &&
  checkExec (fpPairLoad 64 .post (x 0) (x 1) (x 2) 1)
    { fpPairState with regs := RegFile.zero.set (x 2) 0x5000 }
    (fun s' => decide (s'.fp.getD (x 0) = 0x1111111111111111) &&
      decide (s'.fp.getD (x 1) = 0x2222222222222222) &&
      decide (s'.getReg (x 2) = 0x5008)) &&
  -- D STP pre-index and D LDNP/STNP.
  checkExec (fpPairStore 64 .pre (x 0) (x 1) (x 2) 1)
    { fpPairState with regs := RegFile.zero.set (x 2) 0x5100 }
    (fun s' => decide (s'.mem.read64 0x5108 = 0xDEADBEEFCAFEBABE) &&
      decide (s'.mem.read64 0x5110 = 0xDEADBEEFCAFEBABE) &&
      decide (s'.getReg (x 2) = 0x5108)) &&
  checkExec (fpPairLoad 64 .noAlloc (x 0) (x 1) (x 2) 0)
    { fpPairState with regs := RegFile.zero.set (x 2) 0x5000 }
    (fun s' => decide (s'.fp.getD (x 0) = 0x1111111111111111) &&
      decide (s'.fp.getD (x 1) = 0x2222222222222222) &&
      decide (s'.getReg (x 2) = 0x5000)) &&
  -- Q pair pre-index and LDNP/STNP.
  checkExec (fpPairLoad 128 .pre (x 0) (x 1) (x 2) 2)
    { fpPairState with regs := RegFile.zero.set (x 2) 0x6000 }
    (fun s' => decide (s'.fp.getV (x 0) = { lo := 0xBBBB000000000001, hi := 0xBBBB000000000002 }) &&
      decide (s'.fp.getV (x 1) = { lo := 0xCCCC000000000001, hi := 0xCCCC000000000002 }) &&
      decide (s'.getReg (x 2) = 0x6020)) &&
  checkExec (fpPairLoad 128 .noAlloc (x 0) (x 1) (x 2) 0)
    { fpPairState with regs := RegFile.zero.set (x 2) 0x6000 }
    (fun s' => decide (s'.fp.getV (x 0) = { lo := 0xAAAA000000000001, hi := 0xAAAA000000000002 }) &&
      decide (s'.fp.getV (x 1) = { lo := 0xAAAA000000000003, hi := 0 }) &&
      decide (s'.getReg (x 2) = 0x6000)) &&
  checkExec (fpPairStore 128 .post (x 0) (x 1) (x 2) 2)
    { fpPairState with
      regs := RegFile.zero.set (x 2) 0x6100,
      fp := { regs := { v := fun r =>
        if r == 0 then { lo := 0x123456789ABCDEF0, hi := 0x0F1E2D3C4B5A6978 }
        else if r == 1 then { lo := 0x8877665544332211, hi := 0x9988776655443322 }
        else { lo := 0, hi := 0 } } } }
    (fun s' => decide (s'.mem.read64 0x6100 = 0x123456789ABCDEF0) &&
      decide (s'.mem.read64 0x6108 = 0x0F1E2D3C4B5A6978) &&
      decide (s'.mem.read64 0x6118 = 0x9988776655443322) &&
      decide (s'.getReg (x 2) = 0x6120))

theorem fp_pair_execution : fpPairExecCheck = true := by
  native_decide
