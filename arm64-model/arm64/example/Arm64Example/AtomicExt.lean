-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

set_option maxHeartbeats 800000

/-! Extended AArch64 atomics and ordered accesses: CASP compare-and-swap
    pairs, LDXP/LDAXP/STXP/STLXP exclusive pairs, FEAT_LSE128
    SWPP/LDCLRP/LDSETP 128-bit pair atomics with acquire/release
    encodings, LDAPR byte/halfword/word/double load-acquire PC, and
    FEAT_LRCPC3 LDAPUR/STLUR unscaled immediate ordered loads/stores. -/

def caspI (is64 acq rel : Bool) (rs rt rn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.casp is64 acq rel rs rt rn)))
def ldxpI (bits : UInt32) (acq : Bool) (rt rt2 rn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.ldxp bits acq rt rt2 rn)))
def stxpI (bits : UInt32) (rel : Bool) (ws rt rt2 rn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.stxp bits rel ws rt rt2 rn)))
def lseI (op : Lse128Op) (acq rel : Bool) (rt rt2 rn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.lse128Op op acq rel rt rt2 rn)))
def ldaprI (bits : UInt32) (rt rn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.ldapr bits rt rn)))
def ldapurI (bits : UInt32) (signed is64 : Bool) (rt rn : Reg)
    (imm9 : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.ldapur bits signed is64 rt rn imm9)))
def stlurI (bits : UInt32) (rt rn : Reg) (imm9 : UInt32) : Instr :=
  .vFp (.misc (.smeZtOp (.stlur bits rt rn imm9)))

def atomicExtEncodingSamples : List (Instr × UInt32) :=
  [ (caspI true false false (x 0) (x 2) (x 4), 0x48207C82)
  , (caspI false false false (x 0) (x 2) (x 4), 0x08207C82)
  , (caspI false true false (x 0) (x 2) (x 4), 0x08607C82)
  , (caspI false false true (x 0) (x 2) (x 4), 0x0820FC82)
  , (caspI false true true (x 0) (x 2) (x 4), 0x0860FC82)
  , (caspI true true true (x 0) (x 2) (x 4), 0x4860FC82)
  , (caspI true false false (x 2) (x 4) (x 6), 0x48227CC4)
  , (ldxpI 64 false (x 0) (x 1) (x 2), 0xC87F0440)
  , (ldxpI 64 true (x 0) (x 1) (x 2), 0xC87F8440)
  , (ldxpI 32 false (x 0) (x 1) (x 2), 0x887F0440)
  , (ldxpI 32 true (x 0) (x 1) (x 2), 0x887F8440)
  , (ldxpI 64 false (x 2) (x 3) (x 4), 0xC87F0C82)
  , (stxpI 64 false (x 3) (x 0) (x 1) (x 2), 0xC8230440)
  , (stxpI 64 true (x 3) (x 0) (x 1) (x 2), 0xC8238440)
  , (stxpI 32 false (x 3) (x 0) (x 1) (x 2), 0x88230440)
  , (stxpI 32 true (x 3) (x 0) (x 1) (x 2), 0x88238440)
  , (lseI .swpp false false (x 0) (x 1) (x 2), 0x19218040)
  , (lseI .swpp true false (x 0) (x 1) (x 2), 0x19A18040)
  , (lseI .swpp false true (x 0) (x 1) (x 2), 0x19618040)
  , (lseI .swpp true true (x 0) (x 1) (x 2), 0x19E18040)
  , (lseI .ldclrp false false (x 0) (x 1) (x 2), 0x19211040)
  , (lseI .ldclrp true true (x 0) (x 1) (x 2), 0x19E11040)
  , (lseI .ldsetp false false (x 0) (x 1) (x 2), 0x19213040)
  , (lseI .ldsetp true true (x 0) (x 1) (x 2), 0x19E13040)
  , (lseI .swpp false false (x 3) (x 4) (x 5), 0x192480A3)
  , (ldaprI 64 (x 1) (x 2), 0xF8BFC041)
  , (ldaprI 32 (x 1) (x 2), 0xB8BFC041)
  , (ldaprI 8 (x 1) (x 2), 0x38BFC041)
  , (ldaprI 16 (x 1) (x 2), 0x78BFC041)
  , (ldaprI 64 (x 3) (x 4), 0xF8BFC083)
  , (ldapurI 64 false true (x 1) (x 2) 0, 0xD9400041)
  , (ldapurI 64 false true (x 1) (x 2) 8, 0xD9408041)
  , (ldapurI 64 false true (x 1) (x 2) 0x1F8, 0xD95F8041)
  , (ldapurI 32 false false (x 1) (x 2) 4, 0x99404041)
  , (ldapurI 8 false false (x 1) (x 2) 1, 0x19401041)
  , (ldapurI 16 false false (x 1) (x 2) 2, 0x59402041)
  , (ldapurI 8 true true (x 1) (x 2) 1, 0x19801041)
  , (ldapurI 8 true false (x 1) (x 2) 1, 0x19C01041)
  , (ldapurI 16 true true (x 1) (x 2) 2, 0x59802041)
  , (ldapurI 16 true false (x 1) (x 2) 2, 0x59C02041)
  , (ldapurI 32 true true (x 1) (x 2) 4, 0x99804041)
  , (stlurI 64 (x 1) (x 2) 0, 0xD9000041)
  , (stlurI 32 (x 1) (x 2) 0, 0x99000041)
  , (stlurI 64 (x 1) (x 2) 8, 0xD9008041)
  , (stlurI 64 (x 1) (x 2) 0x1F8, 0xD91F8041)
  , (stlurI 8 (x 1) (x 2) 1, 0x19001041)
  , (stlurI 16 (x 1) (x 2) 2, 0x59002041)
  ]

theorem atomic_ext_encodings :
    atomicExtEncodingSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    decode? 0x19214040 = none ∧
    decode? 0x19210040 = none := by
  decide +kernel

def atomicExtMem64 (mem : Memory) (addr lo hi : UInt64) : Memory :=
  (mem.write64 addr lo).write64 (addr + 8) hi

def atomicExtRun (s : State) (i : Instr) : State :=
  let s0 := { s with pc := 0x2000
                     mem := Memory.write32 s.mem 0x2000 (encode i) }
  match step s0 with
  | .running s' => s'
  | _ => {}

theorem atomic_ext_casp_and_pair_exclusives :
    let ld : State :=
      atomicExtRun
        { mem := atomicExtMem64 Memory.zero 0x5000 0x1111222233334444
            0x5555666677778888
          regs := (((RegFile.zero.set (x 0) 0xAAAA).set (x 1) 0xBBBB).set
            (x 2) 0x5000) }
        (ldxpI 64 false (x 0) (x 1) (x 2))
    let stOk : State :=
      atomicExtRun
        { mem := Memory.zero
          regs := (((RegFile.zero.set (x 0) 0x1234).set (x 1) 0x5678).set
            (x 2) 0x9000).set (x 3) 0 }
        (stxpI 64 false (x 3) (x 0) (x 1) (x 2))
    let stOk2 : State :=
      atomicExtRun
        { mem := stOk.mem, exclusive := some 0x9000
          regs := (((RegFile.zero.set (x 2) 0x9000).set (x 0) 0xCAFE).set
            (x 1) 0xBEEF).set (x 3) 1 }
        (stxpI 64 false (x 3) (x 0) (x 1) (x 2))
    let mPair : Memory :=
      atomicExtMem64 Memory.zero 0x6000 0x1111 0x2222
    let maOk : State :=
      atomicExtRun
        { mem := mPair
          regs := ((((RegFile.zero.set (x 0) 0x1111).set (x 1) 0x2222).set
            (x 2) 0xAAAA).set (x 3) 0xBBBB).set (x 4) 0x6000 }
        (caspI true false false (x 0) (x 2) (x 4))
    let maFail : State :=
      atomicExtRun
        { mem := mPair
          regs := ((((RegFile.zero.set (x 0) 0x1111).set (x 1) 0x0000).set
            (x 2) 0xAAAA).set (x 3) 0xBBBB).set (x 4) 0x6000 }
        (caspI true false false (x 0) (x 2) (x 4))
    let mPair32 : Memory :=
      (Memory.zero.write32 0x7000 0x33334444).write32 0x7004 0x11112222
    let ma32 : State :=
      atomicExtRun
        { mem := mPair32
          regs := ((((RegFile.zero.set (x 0) 0x33334444).set (x 1) 0x11112222).set
            (x 2) 0xAAAA0000).set (x 3) 0xBBBB0000).set (x 4) 0x7000 }
        (caspI false false false (x 0) (x 2) (x 4))
    ld.getReg (x 0) = 0x1111222233334444 ∧
    ld.getReg (x 1) = 0x5555666677778888 ∧
    ld.exclusive = some 0x5000 ∧
    stOk.getReg (x 3) = 1 ∧
    stOk.mem.read64 0x9000 = 0 ∧
    stOk2.getReg (x 3) = 0 ∧
    stOk2.exclusive = none ∧
    stOk2.mem.read64 0x9000 = 0xCAFE ∧
    stOk2.mem.read64 0x9008 = 0xBEEF ∧
    maOk.getReg (x 0) = 0x1111 ∧ maOk.getReg (x 1) = 0x2222 ∧
    maOk.mem.read64 0x6000 = 0xAAAA ∧
    maOk.mem.read64 0x6008 = 0xBBBB ∧
    maFail.getReg (x 0) = 0x1111 ∧ maFail.getReg (x 1) = 0x2222 ∧
    maFail.mem.read64 0x6000 = 0x1111 ∧
    maFail.mem.read64 0x6008 = 0x2222 ∧
    ma32.getReg (x 0) = 0x33334444 ∧ ma32.getReg (x 1) = 0x11112222 ∧
    ma32.mem.read32 0x7000 = 0xAAAA0000 ∧
    ma32.mem.read32 0x7004 = 0xBBBB0000 := by
  native_decide

theorem atomic_ext_lse128_ops :
    let oldLo : UInt64 := 0x1111222233334444
    let oldHi : UInt64 := 0x5555666677778888
    let mem0 := atomicExtMem64 Memory.zero 0x8000 oldLo oldHi
    let swp := atomicExtRun
      { mem := mem0
        regs := ((RegFile.zero.set (x 0) 0xAAAA5555AAAA5555).set
          (x 1) 0xBBBB6666BBBB6666).set (x 2) 0x8000 }
      (lseI .swpp false false (x 0) (x 1) (x 2))
    let clr := atomicExtRun
      { mem := mem0
        regs := ((RegFile.zero.set (x 0) 0x00FF00FF00FF00FF).set
          (x 1) 0x0F0F0F0F0F0F0F0F).set (x 2) 0x8000 }
      (lseI .ldclrp true false (x 0) (x 1) (x 2))
    let set := atomicExtRun
      { mem := mem0
        regs := ((RegFile.zero.set (x 0) 0x00000000F0000000).set
          (x 1) 0x00000000000000F0).set (x 2) 0x8000 }
      (lseI .ldsetp false true (x 0) (x 1) (x 2))
    swp.getReg (x 0) = oldLo ∧ swp.getReg (x 1) = oldHi ∧
    swp.mem.read64 0x8000 = 0xAAAA5555AAAA5555 ∧
    swp.mem.read64 0x8008 = 0xBBBB6666BBBB6666 ∧
    clr.getReg (x 0) = oldLo ∧ clr.getReg (x 1) = oldHi ∧
    clr.mem.read64 0x8000 = (oldLo &&& ~~~0x00FF00FF00FF00FF) ∧
    clr.mem.read64 0x8008 = (oldHi &&& ~~~0x0F0F0F0F0F0F0F0F) ∧
    set.getReg (x 0) = oldLo ∧ set.getReg (x 1) = oldHi ∧
    set.mem.read64 0x8000 = (oldLo ||| 0x00000000F0000000) ∧
    set.mem.read64 0x8008 = (oldHi ||| 0x00000000000000F0) := by
  native_decide

theorem atomic_ext_ldapr_ldapur_stlur :
    let mem0 : Memory :=
      let m := Memory.write64 Memory.zero 0x9000 0x8877665544332211
      (Memory.write8 m 0x9008 0x80).write8 0x9009 0xFF
    let ldRegs := (RegFile.zero.set (x 1) 0).set (x 2) 0x9000
    let ld8 := atomicExtRun { mem := mem0, regs := ldRegs } (ldaprI 8 (x 1) (x 2))
    let ld16 := atomicExtRun { mem := mem0, regs := ldRegs } (ldaprI 16 (x 1) (x 2))
    let ld32 := atomicExtRun { mem := mem0, regs := ldRegs } (ldaprI 32 (x 1) (x 2))
    let ld64 := atomicExtRun { mem := mem0, regs := ldRegs } (ldaprI 64 (x 1) (x 2))
    let mAddr : Memory := Memory.write64 mem0 0x8FF8 0xFEDCBA9876543210
    let ldu64 := atomicExtRun
      { mem := mAddr
        regs := ((RegFile.zero.set (x 1) 0).set (x 2) 0x9000) }
      (ldapurI 64 false true (x 1) (x 2) 0x1F8)
    let ldu32 := atomicExtRun
      { mem := mAddr
        regs := ((RegFile.zero.set (x 1) 0).set (x 2) 0x9000) }
      (ldapurI 32 true true (x 1) (x 2) 0x1FC)
    let ldu8w := atomicExtRun
      { mem := mAddr
        regs := ((RegFile.zero.set (x 1) 0).set (x 2) 0x9008) }
      (ldapurI 8 true false (x 1) (x 2) 0)
    let stl := atomicExtRun
      { mem := Memory.zero
        regs := ((RegFile.zero.set (x 1) 0x123456789ABCDEF0).set
          (x 2) 0x9000) }
      (stlurI 64 (x 1) (x 2) 8)
    let stlw := atomicExtRun
      { mem := Memory.zero
        regs := ((RegFile.zero.set (x 1) 0x11223344).set (x 2) 0x9000) }
      (stlurI 32 (x 1) (x 2) 0x1FC)
    ld8.getReg (x 1) = 0x11 ∧
    ld16.getReg (x 1) = 0x2211 ∧
    ld32.getReg (x 1) = 0x44332211 ∧
    ld64.getReg (x 1) = 0x8877665544332211 ∧
    ldu64.getReg (x 1) = 0xFEDCBA9876543210 ∧
    ldu32.getReg (x 1) = 0xFFFFFFFFFEDCBA98 ∧
    ldu8w.getReg (x 1) = 0xFFFFFF80 ∧
    stl.mem.read64 0x9008 = 0x123456789ABCDEF0 ∧
    stlw.mem.read32 0x8FFC = 0x11223344 := by
  native_decide
