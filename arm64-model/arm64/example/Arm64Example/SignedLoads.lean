-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Scalar signed loads: LDRSB/LDRSH W/X and LDRSW immediate and
    register-offset forms, including destination-width zero extension and
    address-register extend/scale options. -/

def slImm (bits : UInt32) (dest64 : Bool) (rt rn : Reg) (imm12 : UInt32) : Instr :=
  .vFp (.misc (.byteMemIndexed true true dest64 bits .offset rt rn imm12))

def slReg (bits : UInt32) (dest64 : Bool) (rt rn rm : Reg)
    (option : UInt32) (scaled : Bool) : Instr :=
  .vFp (.misc (.memRegOffset bits true true dest64 rt rn rm option scaled))

def signedLoadEncodingSamples : List (Instr × UInt32) :=
  [ (slImm 8 false (x 0) (x 1) 3, 0x39C00C20)
  , (.ldrsb64 (x 0) (x 1) 3, 0x39800C20)
  , (slImm 16 false (x 0) (x 1) 2, 0x79C00820)
  , (.ldrsh64 (x 0) (x 1) 2, 0x79800820)
  , (.ldrsw (x 0) (x 1) 2, 0xB9800820)
  , (slReg 8 false (x 0) (x 1) (x 2) 3 false, 0x38E26820)
  , (slReg 8 true (x 0) (x 1) (x 2) 3 false, 0x38A26820)
  , (slReg 16 false (x 0) (x 1) (x 2) 3 false, 0x78E26820)
  , (slReg 16 true (x 0) (x 1) (x 2) 3 false, 0x78A26820)
  , (slReg 32 true (x 0) (x 1) (x 2) 3 false, 0xB8A26820)
  , (slReg 8 false (x 0) (x 1) (x 2) 6 false, 0x38E2C820)
  , (slReg 8 true (x 0) (x 1) (x 2) 3 true, 0x38A27820)
  , (slReg 16 false (x 0) (x 1) (x 2) 6 true, 0x78E2D820)
  , (slReg 32 true (x 0) (x 1) (x 2) 2 true, 0xB8A25820)
  ]

theorem signed_load_encodings :
    signedLoadEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true := by
  native_decide

def signedLoadBaseState : State :=
  let m0 := Memory.zero.write8 0x4000 0x80
  let m1 := m0.write8 0x4001 0x7F
  let m2 := m1.write8 0x4002 0x01
  let m3 := m2.write8 0x4003 0x80
  let m4 := m3.write8 0x4004 0xFF
  let m5 := m4.write8 0x4005 0x7F
  let m6 := m5.write8 0x4007 0x80
  let mem := m6.write32 0x4008 0x80000001
  { pc := 0x1000, sp := 0x7FFF_F000
    flags := { n := false, z := false, c := false, v := false }
    mem := mem
    regs := ((RegFile.zero.set (x 1) 0x4000).set (x 2) 0) }

def checkSignedLoad (i : Instr) (rd : Reg) (expected : UInt64) : Bool :=
  match exec signedLoadBaseState i with
  | .running s' => decide (s'.getReg rd = expected) && decide (s'.pc = 0x1004)
  | _ => false

def checkSignedLoadWith (i : Instr) (setup : State) (rd : Reg)
    (expected : UInt64) : Bool :=
  match exec setup i with
  | .running s' => decide (s'.getReg rd = expected)
  | _ => false

def signedLoadExecCheck : Bool :=
  checkSignedLoad (slImm 8 false (x 0) (x 1) 0) (x 0) 0xFFFFFF80 &&
  checkSignedLoad (slImm 8 true (x 0) (x 1) 0) (x 0) 0xFFFFFFFFFFFFFF80 &&
  checkSignedLoad (slImm 16 false (x 0) (x 1) 1) (x 0) 0xFFFF8001 &&
  checkSignedLoad (slImm 16 true (x 0) (x 1) 1) (x 0) 0xFFFFFFFFFFFF8001 &&
  checkSignedLoad (slImm 16 false (x 0) (x 1) 2) (x 0) 0x00007FFF &&
  checkSignedLoad (.ldrsw (x 0) (x 1) 2) (x 0) 0xFFFFFFFF80000001 &&
  checkSignedLoad (.ldrsb64 (x 0) (x 1) 0) (x 0) 0xFFFFFFFFFFFFFF80 &&
  checkSignedLoad (slReg 8 false (x 0) (x 1) (x 2) 3 false) (x 0) 0xFFFFFF80 &&
  checkSignedLoad (slReg 8 true (x 0) (x 1) (x 2) 3 false) (x 0) 0xFFFFFFFFFFFFFF80 &&
  checkSignedLoadWith (slReg 32 true (x 0) (x 1) (x 2) 3 false)
    { signedLoadBaseState with regs := ((RegFile.zero.set (x 1) 0x4000).set (x 2) 8) }
    (x 0) 0xFFFFFFFF80000001 &&
  checkSignedLoad (slReg 8 false (x 0) (x 1) (x 2) 2 true) (x 0) 0xFFFFFF80 &&
  checkSignedLoadWith (slReg 16 false (x 0) (x 1) (x 2) 6 true)
    { signedLoadBaseState with regs := ((RegFile.zero.set (x 1) 0x4000).set (x 2) 1) }
    (x 0) 0xFFFF8001 &&
  checkSignedLoadWith (slReg 8 true (x 0) (x 1) (x 2) 6 false)
    { signedLoadBaseState with
      regs := ((RegFile.zero.set (x 1) 0x4008).set (x 2) 0xFFFFFFFFFFFFFFFF) }
    (x 0) 0xFFFFFFFFFFFFFF80 &&
  checkSignedLoadWith (slReg 32 true (x 0) (x 1) (x 2) 2 true)
    { signedLoadBaseState with
      regs := ((RegFile.zero.set (x 1) 0x4000).set (x 2) 2) }
    (x 0) 0xFFFFFFFF80000001 &&
  checkSignedLoadWith
    (.vFp (.misc (.byteMemIndexed true true false 8 .post (x 0) (x 1) 1)))
    signedLoadBaseState (x 0) 0xFFFFFF80 &&
  checkSignedLoadWith
    (.vFp (.misc (.byteMemIndexed true true false 16 .unscaled (x 0) (x 1) 2)))
    signedLoadBaseState (x 0) 0xFFFF8001

theorem signed_load_execution : signedLoadExecCheck = true := by
  native_decide
