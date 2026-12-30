-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Integer LDNP/STNP no-allocate pair loads/stores for W and X with
    scaled signed imm7 offsets and no base-register writeback. -/

theorem ldnp_stnp_encodings :
    encode (.vFp (.misc (.ldp32 .noAlloc (x 1) (x 2) (x 3) 2))) = 0x28410861 ∧
    encode (.vFp (.misc (.stp32 .noAlloc (x 1) (x 2) (x 3) 2))) = 0x28010861 ∧
    encode (.ldp64 .noAlloc (x 1) (x 2) (x 3) 2) = 0xA8410861 ∧
    encode (.stp64 .noAlloc (x 1) (x 2) (x 3) 2) = 0xA8010861 ∧
    decode? 0x28410861 = some (.vFp (.misc (.ldp32 .noAlloc (x 1) (x 2) (x 3) 2))) ∧
    decode? 0x28010861 = some (.vFp (.misc (.stp32 .noAlloc (x 1) (x 2) (x 3) 2))) ∧
    decode? 0xA8410861 = some (.ldp64 .noAlloc (x 1) (x 2) (x 3) 2) ∧
    decode? 0xA8010861 = some (.stp64 .noAlloc (x 1) (x 2) (x 3) 2) ∧
    decode? (encode (.vFp (.misc (.ldp32 .noAlloc (x 5) (x 6) (x 7) 0x7F)))) =
      some (.vFp (.misc (.ldp32 .noAlloc (x 5) (x 6) (x 7) 0x7F))) ∧
    decode? (encode (.ldp64 .noAlloc (x 5) (x 6) (x 7) 0x40)) =
      some (.ldp64 .noAlloc (x 5) (x 6) (x 7) 0x40) := by
  decide +kernel

def ldnpExec (i : Instr) (mem : Memory) (x3 x1 x2 : UInt64 := 0) : State :=
  let s : State :=
    { pc := 0x1000
      mem := mem.write32 0x1000 (encode i)
      regs := (RegFile.zero.set (x 3) x3).set (x 1) x1 |>.set (x 2) x2 }
  match step s with
  | .running s' => s'
  | _ => {}

def ldnp32Mem : Memory :=
  (Memory.zero.write32 0x4008 0x11223344).write32 0x400C 0x55667788

def ldnp64Mem : Memory :=
  (Memory.zero.write64 0x3FF8 0x0123456789ABCDEF).write64
    0x4000 0xFEDCBA9876543210

def ldnp32LoadCheck : Bool :=
  let s := ldnpExec (.vFp (.misc (.ldp32 .noAlloc (x 1) (x 2) (x 3) 2)))
    ldnp32Mem 0x4000
  s.getReg (x 1) == 0x11223344 && s.getReg (x 2) == 0x55667788 &&
  s.getReg (x 3) == 0x4000 && s.pc == 0x1004

def ldnp32StoreCheck : Bool :=
  let s := ldnpExec (.vFp (.misc (.stp32 .noAlloc (x 1) (x 2) (x 3) 2)))
    Memory.zero 0x4000 0xAABBCCDD 0x12345678
  s.mem.read32 0x4008 == 0xAABBCCDD && s.mem.read32 0x400C == 0x12345678 &&
  s.getReg (x 3) == 0x4000 && s.pc == 0x1004

def ldnp64LoadCheck : Bool :=
  let s := ldnpExec (.ldp64 .noAlloc (x 1) (x 2) (x 3) 0x7F)
    ldnp64Mem 0x4000
  s.getReg (x 1) == 0x0123456789ABCDEF &&
  s.getReg (x 2) == 0xFEDCBA9876543210 &&
  s.getReg (x 3) == 0x4000 && s.pc == 0x1004

def ldnp64StoreCheck : Bool :=
  let s := ldnpExec (.stp64 .noAlloc (x 1) (x 2) (x 3) 0x7F)
    Memory.zero 0x4000 0xCAFEBABE12345678 0x0F0F0F0F0F0F0F0F
  s.mem.read64 0x3FF8 == 0xCAFEBABE12345678 &&
  s.mem.read64 0x4000 == 0x0F0F0F0F0F0F0F0F &&
  s.getReg (x 3) == 0x4000 && s.pc == 0x1004

theorem ldnp_stnp_execution :
    ldnp32LoadCheck = true ∧ ldnp32StoreCheck = true ∧
    ldnp64LoadCheck = true ∧ ldnp64StoreCheck = true := by
  native_decide
