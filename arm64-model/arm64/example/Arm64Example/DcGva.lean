-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! DC GVA and DC GZVA: encoding/decoding, address-tag extraction with TBI
    stripping for the block address, tag-block updates, and GZVA data zeroing. -/

def dcGvaMem : Memory :=
  let m0 := Memory.zero.write64 0x5000 0xFFFFFFFFFFFFFFFF
  let m1 := m0.write64 0x5008 0xFFFFFFFFFFFFFFFF
  let m2 := m1.write64 0x5020 0xFFFFFFFFFFFFFFFF
  let m3 := m2.write64 0x5038 0xFFFFFFFFFFFFFFFF
  m3.write64 0x5040 0x0123456789ABCDEF

def dcGvaBaseState : State :=
  { pc := 0x2000, mem := dcGvaMem }

theorem dc_gva_gzva_encodings :
    encode (.vFp (.misc (.dcSetWay 14 (x 1)))) = 0xD50B7461 ∧
    encode (.vFp (.misc (.dcSetWay 15 (x 1)))) = 0xD50B7481 ∧
    encode (.vFp (.misc (.dcSetWay 14 (x 0)))) = 0xD50B7460 ∧
    encode (.vFp (.misc (.dcSetWay 15 (x 0)))) = 0xD50B7480 ∧
    encode (.vFp (.misc (.dcSetWay 14 (x 31)))) = 0xD50B747F ∧
    encode (.vFp (.misc (.dcSetWay 15 (x 31)))) = 0xD50B749F ∧
    decode? 0xD50B7461 = some (.vFp (.misc (.dcSetWay 14 (x 1)))) ∧
    decode? 0xD50B7481 = some (.vFp (.misc (.dcSetWay 15 (x 1)))) := by
  decide +kernel

theorem dc_gva_gzva_execution :
    let sGva := dcGvaBaseState.setReg (x 1) 0x0C00000000005008
    let rGva := dcGvaState sGva (x 1)
    let sGzva := dcGvaBaseState.setReg (x 1) 0x0F0000000000503F
    let rGzva := dcGzvaState sGzva (x 1)
    rGva.getMteTag 0x5000 = 0xC ∧
    rGva.getMteTag 0x5010 = 0xC ∧
    rGva.getMteTag 0x5020 = 0xC ∧
    rGva.getMteTag 0x5030 = 0xC ∧
    rGva.mem.read64 0x5000 = 0xFFFFFFFFFFFFFFFF ∧
    rGva.mem.read64 0x5020 = 0xFFFFFFFFFFFFFFFF ∧
    rGzva.getMteTag 0x5000 = 0xF ∧
    rGzva.getMteTag 0x5010 = 0xF ∧
    rGzva.getMteTag 0x5020 = 0xF ∧
    rGzva.getMteTag 0x5030 = 0xF ∧
    rGzva.mem.read64 0x5000 = 0 ∧
    rGzva.mem.read64 0x5038 = 0 ∧
    rGzva.mem.read64 0x5040 = 0x0123456789ABCDEF := by
  native_decide
