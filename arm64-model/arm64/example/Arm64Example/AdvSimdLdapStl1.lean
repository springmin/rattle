-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_LRCPC3 LDAP1/STL1 SIMD&FP single-element load/store:
    encodings, decode/encode round trips, lane selection, preservation of
    the other 64-bit lane on load and memory ordering data transfer. -/

def advLdapStl1 (isLoad index : Bool) (rt rn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.smeExt (.vLdapStl1 isLoad index rt rn))))

theorem adv_ldap_stl1_encodings :
    encode (advLdapStl1 true false (x 0) (x 1)) = 0x0D418420 ∧
    decode? 0x0D418420 = some (advLdapStl1 true false (x 0) (x 1)) ∧
    encode (advLdapStl1 true true (x 0) (x 1)) = 0x4D418420 ∧
    decode? 0x4D418420 = some (advLdapStl1 true true (x 0) (x 1)) ∧
    encode (advLdapStl1 false false (x 0) (x 1)) = 0x0D018420 ∧
    decode? 0x0D018420 = some (advLdapStl1 false false (x 0) (x 1)) ∧
    encode (advLdapStl1 false true (x 0) (x 1)) = 0x4D018420 ∧
    decode? 0x4D018420 = some (advLdapStl1 false true (x 0) (x 1)) := by
  decide +kernel

def ldapStlFp (xs : List (Nat × VReg)) : FpState :=
  { regs := { v := fun i =>
      match xs.find? (fun q => q.1 == i.val) with
      | some q => q.2
      | none => {} } }

def ldapStlRun (fp : FpState) (mem : Memory) (i : Instr) : State :=
  let s0 : State := { pc := 0x2000, fp := fp, mem := mem }
  let s0 := s0.setReg (x 1) 0x4000
  let s0 := { s0 with mem := Memory.write32 s0.mem 0x2000 (encode i) }
  match step s0 with
  | .running s' => s'
  | _ => {}

def ldapStlInitFp : FpState :=
  ldapStlFp [(0, { lo := 0x1111222233334444, hi := 0x5555666677778888 })]

def ldapStlInitMem : Memory :=
  Memory.write64 Memory.zero 0x4000 0xDEADBEEFCAFEBABE

theorem adv_ldap_stl1_semantics :
    let l0 := ldapStlRun ldapStlInitFp ldapStlInitMem
      (advLdapStl1 true false (x 0) (x 1))
    let l1 := ldapStlRun ldapStlInitFp ldapStlInitMem
      (advLdapStl1 true true (x 0) (x 1))
    let s0 := ldapStlRun ldapStlInitFp (Memory.zero)
      (advLdapStl1 false false (x 0) (x 1))
    let s1 := ldapStlRun ldapStlInitFp (Memory.zero)
      (advLdapStl1 false true (x 0) (x 1))
    (l0.fp.getV (x 0)).lo = 0xDEADBEEFCAFEBABE ∧
    (l0.fp.getV (x 0)).hi = 0x5555666677778888 ∧
    (l1.fp.getV (x 0)).lo = 0x1111222233334444 ∧
    (l1.fp.getV (x 0)).hi = 0xDEADBEEFCAFEBABE ∧
    Memory.read64 s0.mem 0x4000 = 0x1111222233334444 ∧
    Memory.read64 s1.mem 0x4000 = 0x5555666677778888 ∧
    l0.pc = 0x2004 := by
  native_decide
