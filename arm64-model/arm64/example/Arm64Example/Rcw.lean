-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_THE RCW/RCWS instruction family: 64-bit and 128-bit P-variant
    encodings and decoding, acquire/release and soft variants, RCWCheck
    protection/mask state checks, RCW/RCWS flag outcomes, CAS compare
    failures, conditional memory writes, D128 feature gating, and SP base. -/

def rcwI (op : RcwOp) (is128 soft acquire release : Bool)
    (rs rt rt2 rn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.rcw op is128 soft acquire release rs rt rt2 rn)))

def rcwState (el : ExceptionLevel) (w : UInt32)
    (regs : List (Reg × UInt64) := []) (mem : Memory := Memory.zero)
    (sp : UInt64 := 0) (scr : UInt64 := 0) (hcrx : UInt64 := 0)
    (tcr2 : UInt64 := 0) (tcr3 : UInt64 := 0)
    (rcwMask : UInt64 := 0) (rcwMaskHi : UInt64 := 0)
    (rcwSmask : UInt64 := 0) (rcwSmaskHi : UInt64 := 0) : MachineState :=
  let rf := regs.foldl (fun r p => r.set p.1 p.2) RegFile.zero
  { cpu := { pc := 0x2000, sp := sp, regs := rf,
             mem := (mem.write32 0x2000 w).write32 0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             scrEl3 := scr, hcrxEl2 := hcrx, tcrEl3 := tcr3,
             fgt2 := { s1pie := { tcr2El1 := tcr2, tcr2El2 := tcr2 },
                       rcwSmaskEl1 := rcwSmask },
             mte := { rcwMaskEl1 := rcwMask } }
    sys128 := { rcwMaskEl1Hi := rcwMaskHi, rcwSmaskEl1Hi := rcwSmaskHi } }

def rcwRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem rcw_encodings_and_decode :
    encode (rcwI .set false false false false (x 0) (x 1) (x 0) (x 2)) = 0x3820B041 ∧
    encode (rcwI .set false false true false (x 0) (x 1) (x 0) (x 2)) = 0x38A0B041 ∧
    encode (rcwI .set false false false true (x 0) (x 1) (x 0) (x 2)) = 0x3860B041 ∧
    encode (rcwI .set false false true true (x 0) (x 1) (x 0) (x 2)) = 0x38E0B041 ∧
    encode (rcwI .set false true false false (x 0) (x 1) (x 0) (x 2)) = 0x7820B041 ∧
    encode (rcwI .clr false false false false (x 0) (x 1) (x 0) (x 2)) = 0x38209041 ∧
    encode (rcwI .swp false false false false (x 0) (x 1) (x 0) (x 2)) = 0x3820A041 ∧
    encode (rcwI .set false false false false (x 3) (x 4) (x 0) (x 5)) = 0x3823B0A4 ∧
    encode (rcwI .cas false false false false (x 0) (x 1) (x 0) (x 2)) = 0x19200841 ∧
    encode (rcwI .cas false false true false (x 0) (x 1) (x 0) (x 2)) = 0x19A00841 ∧
    encode (rcwI .cas false false false true (x 0) (x 1) (x 0) (x 2)) = 0x19600841 ∧
    encode (rcwI .cas false true false false (x 0) (x 1) (x 0) (x 2)) = 0x59200841 ∧
    encode (rcwI .set true false false false (x 0) (x 0) (x 1) (x 2)) = 0x1921B040 ∧
    encode (rcwI .set true false false false (x 0) (x 3) (x 4) (x 5)) = 0x1924B0A3 ∧
    encode (rcwI .set true true false false (x 0) (x 0) (x 1) (x 2)) = 0x5921B040 ∧
    encode (rcwI .clr true false false false (x 0) (x 0) (x 1) (x 2)) = 0x19219040 ∧
    encode (rcwI .swp true false false false (x 0) (x 0) (x 1) (x 2)) = 0x1921A040 ∧
    encode (rcwI .cas true false false false (x 0) (x 2) (x 0) (x 4)) = 0x19200C82 ∧
    encode (rcwI .cas true false false false (x 2) (x 4) (x 0) (x 6)) = 0x19220CC4 ∧
    encode (rcwI .cas true true false false (x 0) (x 2) (x 0) (x 4)) = 0x59200C82 ∧
    decode? 0x3820B041 = some (rcwI .set false false false false (x 0) (x 1) (x 0) (x 2)) ∧
    decode? 0x3823B0A4 = some (rcwI .set false false false false (x 3) (x 4) (x 0) (x 5)) ∧
    decode? 0x19200841 = some (rcwI .cas false false false false (x 0) (x 1) (x 0) (x 2)) ∧
    decode? 0x1921B040 = some (rcwI .set true false false false (x 0) (x 0) (x 1) (x 2)) ∧
    decode? 0x19200C82 = some (rcwI .cas true false false false (x 0) (x 2) (x 0) (x 4)) ∧
    decode? 0x1920B041 = some (rcwI .set true false false false (x 0) (x 1) (x 0) (x 2)) ∧
    decode? 0x19200C81 = none ∧
    decode? 0x19210C82 = none := by
  native_decide

theorem rcw_64_semantics_flags_and_cas :
    let rs := x 4
    let rt := x 5
    let rn := x 6
    let src := 0x0000000000F0F0F0
    let old := 0x0F0F0F0F0F0F0F0F
    let mSet := rcwState .el1 (encode (rcwI .set false false false false rs rt (x 0) rn))
      [(rs, src), (rn, 0x4000)] (mem := Memory.zero.write64 0x4000 old)
    let rSet := rcwRun mSet
    let rClr := rcwRun (rcwState .el1
      (encode (rcwI .clr false false false false rs rt (x 0) rn))
      [(rs, 0x00FF00FF00FF00FF), (rn, 0x4000)]
      (mem := Memory.zero.write64 0x4000 old))
    let rSwp := rcwRun (rcwState .el1
      (encode (rcwI .swp false false false false rs rt (x 0) rn))
      [(rs, 0x123456789ABCDEF0), (rn, 0x4000)]
      (mem := Memory.zero.write64 0x4000 old))
    let rCasOk := rcwRun (rcwState .el1
      (encode (rcwI .cas false false false false rs rt (x 0) rn))
      [(rs, old), (rt, 0x5555666677778888), (rn, 0x4000)]
      (mem := Memory.zero.write64 0x4000 old))
    let rCasFail := rcwRun (rcwState .el1
      (encode (rcwI .cas false false false false rs rt (x 0) rn))
      [(rs, 0x1111), (rt, 0x5555666677778888), (rn, 0x4000)]
      (mem := Memory.zero.write64 0x4000 old))
    let rSoftFail := rcwRun (rcwState .el1
      (encode (rcwI .set false true false false rs rt (x 0) rn))
      [(rs, 0x4), (rn, 0x4000)]
      (mem := Memory.zero.write64 0x4000 1))
    let rSp := rcwRun (rcwState .el1
      (encode (rcwI .set false false false false rs rt (x 0) (x 31)))
      [(rs, 0xF0)] (sp := 0x4000)
      (mem := Memory.zero.write64 0x4000 old))
    rSet.cpu.pc = 0x2004 ∧
    rSet.cpu.getReg rt = old ∧
    rSet.cpu.mem.read64 0x4000 = (old ||| src) ∧
    (rSet.cpu.flags.n = false ∧ rSet.cpu.flags.z = false ∧
      rSet.cpu.flags.c = true ∧ rSet.cpu.flags.v = false) ∧
    rClr.cpu.getReg rt = old ∧
    rClr.cpu.mem.read64 0x4000 = (old &&& ~~~0x00FF00FF00FF00FF) ∧
    rSwp.cpu.getReg rt = old ∧
    rSwp.cpu.mem.read64 0x4000 = 0x123456789ABCDEF0 ∧
    rCasOk.cpu.getReg rs = old ∧
    rCasOk.cpu.mem.read64 0x4000 = 0x5555666677778888 ∧
    rCasOk.cpu.flags.z = false ∧ rCasOk.cpu.flags.c = true ∧
    rCasFail.cpu.getReg rs = old ∧
    rCasFail.cpu.mem.read64 0x4000 = old ∧
    rCasFail.cpu.flags.n = true ∧ rCasFail.cpu.flags.z = false ∧
    rCasFail.cpu.flags.c = true ∧ rCasFail.cpu.flags.v = false ∧
    rSoftFail.cpu.mem.read64 0x4000 = 1 ∧
    rSoftFail.cpu.flags.z = false ∧ rSoftFail.cpu.flags.c = false ∧
    rSp.cpu.pc = 0x2004 ∧
    rSp.cpu.mem.read64 0x4000 = (old ||| 0xF0) := by
  native_decide

theorem rcw_64_protection_and_d128_gating :
    let rs := x 4
    let rt := x 5
    let rn := x 6
    let tcr2On := scrTcr2enBit ||| scrHxenBit
    let oldP := 0x0010000000000001 -- bit52 protected + bit0
    let rProtPass := rcwRun (rcwState .el1
      (encode (rcwI .swp false false false false rs rt (x 0) rn))
      [(rs, 0x0010000000000005), (rn, 0x4000)]
      (scr := tcr2On) (hcrx := hcrxTcr2enBit) (tcr2 := tcr2PnchBit)
      (rcwMask := 4) (mem := Memory.zero.write64 0x4000 oldP))
    let rProtStateFail := rcwRun (rcwState .el1
      (encode (rcwI .swp false false false false rs rt (x 0) rn))
      [(rs, 0x0000000000000005), (rn, 0x4000)]
      (scr := tcr2On) (hcrx := hcrxTcr2enBit) (tcr2 := tcr2PnchBit)
      (rcwMask := 4) (mem := Memory.zero.write64 0x4000 oldP))
    let rProtMaskFail := rcwRun (rcwState .el1
      (encode (rcwI .swp false false false false rs rt (x 0) rn))
      [(rs, (0x0010000000000005 : UInt64) ||| ((1 : UInt64) <<< 20)), (rn, 0x4000)]
      (scr := tcr2On) (hcrx := hcrxTcr2enBit) (tcr2 := tcr2PnchBit)
      (rcwMask := 4) (mem := Memory.zero.write64 0x4000 oldP))
    let rEl3ProtFail := rcwRun (rcwState .el3
      (encode (rcwI .swp false false false false rs rt (x 0) rn))
      [(rs, 0x0), (rn, 0x4000)] (tcr3 := tcr3PnchBit)
      (mem := Memory.zero.write64 0x4000 oldP))
    let rD128Undef := rcwRun (rcwState .el1
      (encode (rcwI .set false false false false rs rt (x 0) rn))
      [(rs, 0xF), (rn, 0x4000)]
      (scr := tcr2On) (hcrx := hcrxTcr2enBit) (tcr2 := tcr2D128Bit)
      (mem := Memory.zero.write64 0x4000 0))
    rProtPass.cpu.mem.read64 0x4000 = 0x0010000000000005 ∧
    rProtPass.cpu.flags.z = false ∧ rProtPass.cpu.flags.c = true ∧
    rProtStateFail.cpu.mem.read64 0x4000 = oldP ∧
    rProtStateFail.cpu.flags.z = true ∧ rProtStateFail.cpu.flags.c = true ∧
    rProtMaskFail.cpu.mem.read64 0x4000 = oldP ∧
    rProtMaskFail.cpu.flags.z = true ∧ rProtMaskFail.cpu.flags.c = true ∧
    rEl3ProtFail.cpu.mem.read64 0x4000 = oldP ∧
    rEl3ProtFail.cpu.flags.z = true ∧
    rD128Undef.sys.currentEl = .el1 ∧ rD128Undef.cpu.pc = 0x200 ∧
    rD128Undef.sys.elrEl1 = 0x2000 ∧
    rD128Undef.sys.esrEl1 = esrForUndefinedInstruction ∧
    rD128Undef.cpu.mem.read64 0x4000 = 0 := by
  native_decide

theorem rcw_128_p_semantics_and_cas :
    let d128En := scrTcr2enBit ||| scrHxenBit
    let tcr2 := tcr2D128Bit
    let enc (i : UInt32) (regs : List (Reg × UInt64)) (mem : Memory) :=
      rcwState .el1 i regs (mem := mem) (scr := d128En)
        (hcrx := hcrxTcr2enBit) (tcr2 := tcr2)
    let encM (i : UInt32) (regs : List (Reg × UInt64)) (mem : Memory) :=
      rcwState .el1 i regs (mem := mem) (scr := d128En)
        (hcrx := hcrxTcr2enBit) (tcr2 := tcr2) (rcwMask := 4)
    let rSetp := rcwRun (enc
      (encode (rcwI .set true false false false (x 0) (x 4) (x 5) (x 6)))
      [(x 4, 0x2222), (x 5, 0x3333), (x 6, 0x4000)]
      ((Memory.zero.write64 0x4000 0x1111).write64 0x4008 0x4444))
    let rClrp := rcwRun (enc
      (encode (rcwI .clr true false false false (x 0) (x 4) (x 5) (x 6)))
      [(x 4, 0xFF), (x 5, 0xF000), (x 6, 0x4000)]
      ((Memory.zero.write64 0x4000 0xFFFF).write64 0x4008 0xF0F0))
    let rSwpp := rcwRun (enc
      (encode (rcwI .swp true false false false (x 0) (x 4) (x 5) (x 6)))
      [(x 4, 0x1122334455667788), (x 5, 0x99AABBCCDDEEFF00), (x 6, 0x4000)]
      ((Memory.zero.write64 0x4000 0x1111).write64 0x4008 0x2222))
    let oldLo : UInt64 := 0x1111
    let oldHi : UInt64 := (1 : UInt64) <<< 50 -- protected bit 114
    let rProtFail := rcwRun (enc
      (encode (rcwI .swp true false false false (x 0) (x 4) (x 5) (x 6)))
      [(x 4, 1), (x 5, 0), (x 6, 0x4000)]
      ((Memory.zero.write64 0x4000 (oldLo ||| 1)).write64 0x4008 oldHi))
    let rMaskPass := rcwRun (encM
      (encode (rcwI .swp true false false false (x 0) (x 4) (x 5) (x 6)))
      [(x 4, 5), (x 5, oldHi), (x 6, 0x4000)]
      ((Memory.zero.write64 0x4000 1).write64 0x4008 oldHi))
    let rSoftMaskFail := rcwRun (enc
      (encode (rcwI .swp true true false false (x 0) (x 4) (x 5) (x 6)))
      [(x 4, 5), (x 5, 0), (x 6, 0x4000)]
      ((Memory.zero.write64 0x4000 1).write64 0x4008 0))
    let rCasOk := rcwRun (enc
      (encode (rcwI .cas true false false false (x 4) (x 6) (x 0) (x 8)))
      [(x 4, 0xAAAA), (x 5, 0xBBBB), (x 6, 0xCCCC), (x 7, 0xDDDD), (x 8, 0x4000)]
      ((Memory.zero.write64 0x4000 0xAAAA).write64 0x4008 0xBBBB))
    let rCasFail := rcwRun (enc
      (encode (rcwI .cas true false false false (x 4) (x 6) (x 0) (x 8)))
      [(x 4, 0xAAAA), (x 5, 0xBBBB), (x 6, 0xCCCC), (x 7, 0xDDDD), (x 8, 0x4000)]
      ((Memory.zero.write64 0x4000 0x1234).write64 0x4008 0x5678))
    let rPUndef := rcwRun (rcwState .el1
      (encode (rcwI .set true false false false (x 0) (x 4) (x 5) (x 6)))
      [(x 4, 1), (x 5, 2), (x 6, 0x4000)])
    rSetp.cpu.pc = 0x2004 ∧
    rSetp.cpu.getReg (x 4) = 0x1111 ∧ rSetp.cpu.getReg (x 5) = 0x4444 ∧
    rSetp.cpu.mem.read64 0x4000 = 0x3333 ∧
    rSetp.cpu.mem.read64 0x4008 = 0x7777 ∧
    rSetp.cpu.flags.z = false ∧ rSetp.cpu.flags.c = true ∧
    rClrp.cpu.getReg (x 4) = 0xFFFF ∧ rClrp.cpu.getReg (x 5) = 0xF0F0 ∧
    rClrp.cpu.mem.read64 0x4000 = 0xFF00 ∧
    rClrp.cpu.mem.read64 0x4008 = 0x00F0 ∧
    rSwpp.cpu.getReg (x 4) = 0x1111 ∧ rSwpp.cpu.getReg (x 5) = 0x2222 ∧
    rSwpp.cpu.mem.read64 0x4000 = 0x1122334455667788 ∧
    rSwpp.cpu.mem.read64 0x4008 = 0x99AABBCCDDEEFF00 ∧
    rProtFail.cpu.mem.read64 0x4000 = (oldLo ||| 1) ∧
    rProtFail.cpu.mem.read64 0x4008 = oldHi ∧
    rProtFail.cpu.flags.z = true ∧ rProtFail.cpu.flags.c = true ∧
    rMaskPass.cpu.mem.read64 0x4000 = 5 ∧
    rMaskPass.cpu.flags.z = false ∧ rMaskPass.cpu.flags.c = true ∧
    rSoftMaskFail.cpu.mem.read64 0x4000 = 1 ∧
    rSoftMaskFail.cpu.flags.z = false ∧ rSoftMaskFail.cpu.flags.c = false ∧
    rCasOk.cpu.getReg (x 4) = 0xAAAA ∧ rCasOk.cpu.getReg (x 5) = 0xBBBB ∧
    rCasOk.cpu.mem.read64 0x4000 = 0xCCCC ∧
    rCasOk.cpu.mem.read64 0x4008 = 0xDDDD ∧
    rCasOk.cpu.flags.z = false ∧ rCasOk.cpu.flags.c = true ∧
    rCasFail.cpu.getReg (x 4) = 0x1234 ∧ rCasFail.cpu.getReg (x 5) = 0x5678 ∧
    rCasFail.cpu.mem.read64 0x4000 = 0x1234 ∧
    rCasFail.cpu.mem.read64 0x4008 = 0x5678 ∧
    rCasFail.cpu.flags.n = true ∧ rCasFail.cpu.flags.z = false ∧
    rCasFail.cpu.flags.c = true ∧ rCasFail.cpu.flags.v = false ∧
    rPUndef.sys.currentEl = .el1 ∧ rPUndef.cpu.pc = 0x200 ∧
    rPUndef.sys.elrEl1 = 0x2000 ∧
    rPUndef.sys.esrEl1 = esrForUndefinedInstruction ∧
    rPUndef.cpu.mem.read64 0x4000 = 0 := by
  native_decide

theorem rcw_variant_decode_and_mask_rules :
    -- Remaining operation kinds and soft/acquire/release decode round-trips.
    decode? (encode (rcwI .clr false false false false (x 0) (x 1) (x 0) (x 2))) =
      some (rcwI .clr false false false false (x 0) (x 1) (x 0) (x 2)) ∧
    decode? (encode (rcwI .swp false false false false (x 0) (x 1) (x 0) (x 2))) =
      some (rcwI .swp false false false false (x 0) (x 1) (x 0) (x 2)) ∧
    decode? (encode (rcwI .set false true true true (x 0) (x 1) (x 0) (x 2))) =
      some (rcwI .set false true true true (x 0) (x 1) (x 0) (x 2)) ∧
    decode? (encode (rcwI .clr true true true true (x 0) (x 4) (x 5) (x 6))) =
      some (rcwI .clr true true true true (x 0) (x 4) (x 5) (x 6)) ∧
    decode? (encode (rcwI .swp true false true true (x 0) (x 4) (x 5) (x 6))) =
      some (rcwI .swp true false true true (x 0) (x 4) (x 5) (x 6)) ∧
    decode? (encode (rcwI .cas true false true true (x 2) (x 4) (x 0) (x 6))) =
      some (rcwI .cas true false true true (x 2) (x 4) (x 0) (x 6)) ∧
    -- A=1 with Rt=XZR suppresses acquire for 64-bit non-CAS and CAS.
    decode? (encode (rcwI .set false false true false (x 0) (x 31) (x 0) (x 2))) =
      some (rcwI .set false false false false (x 0) (x 31) (x 0) (x 2)) ∧
    decode? (encode (rcwI .cas false false true false (x 0) (x 31) (x 0) (x 2))) =
      some (rcwI .cas false false false false (x 0) (x 31) (x 0) (x 2)) ∧
    -- 128-bit P non-CAS forbids Rt/Rt2 == XZR; P CAS forbids odd Rs/Rt.
    decode? 0x1921B05F = none ∧
    decode? 0x193FB040 = none ∧
    decode? 0x19200C83 = none ∧
    decode? 0x19210C82 = none ∧
    -- 64-bit RCWMASK bit 17 replicates across bits [49:18], overwriting them.
    let tcr2On := scrTcr2enBit ||| scrHxenBit
    let rs := x 4
    let rt := x 5
    let rn := x 6
    let oldP : UInt64 := 0x0010000000000001
    let newP : UInt64 := (0x0010000000000001 : UInt64) ||| ((1 : UInt64) <<< 20)
    let mBit17 := rcwRun (rcwState .el1
      (encode (rcwI .swp false false false false rs rt (x 0) rn))
      [(rs, newP), (rn, 0x4000)]
      (scr := tcr2On) (hcrx := hcrxTcr2enBit) (tcr2 := tcr2PnchBit)
      (rcwMask := (1 : UInt64) <<< 17) (mem := Memory.zero.write64 0x4000 oldP))
    let mNoBit17 := rcwRun (rcwState .el1
      (encode (rcwI .swp false false false false rs rt (x 0) rn))
      [(rs, newP), (rn, 0x4000)]
      (scr := tcr2On) (hcrx := hcrxTcr2enBit) (tcr2 := tcr2PnchBit)
      (rcwMask := (1 : UInt64) <<< 20) (mem := Memory.zero.write64 0x4000 oldP))
    mBit17.cpu.mem.read64 0x4000 = newP ∧
    mBit17.cpu.flags.z = false ∧ mBit17.cpu.flags.c = true ∧
    mNoBit17.cpu.mem.read64 0x4000 = oldP ∧ mNoBit17.cpu.flags.z = true ∧
    -- 64-bit RCWSMASK bit 52 is cleared only when protection is enabled.
    let sProtOn := rcwRun (rcwState .el1
      (encode (rcwI .swp false true false false rs rt (x 0) rn))
      [(rs, 1), (rn, 0x4000)]
      (scr := tcr2On) (hcrx := hcrxTcr2enBit) (tcr2 := tcr2PnchBit)
      (rcwSmask := (1 : UInt64) <<< 52)
      (mem := Memory.zero.write64 0x4000 oldP))
    let sProtOff := rcwRun (rcwState .el1
      (encode (rcwI .swp false true false false rs rt (x 0) rn))
      [(rs, 1), (rn, 0x4000)]
      (rcwSmask := (1 : UInt64) <<< 52)
      (mem := Memory.zero.write64 0x4000 oldP))
    sProtOn.cpu.mem.read64 0x4000 = oldP ∧ sProtOn.cpu.flags.z = true ∧
    sProtOn.cpu.flags.c = false ∧
    sProtOff.cpu.mem.read64 0x4000 = 1 ∧ sProtOff.cpu.flags.z = false ∧
    sProtOff.cpu.flags.c = true ∧
    -- 128-bit RCWMASK bit 16 replicates across bits [55:17], overwriting them.
    let d128En := scrTcr2enBit ||| scrHxenBit
    let oldHi : UInt64 := (1 : UInt64) <<< 50
    let newLo : UInt64 := (1 : UInt64) ||| ((1 : UInt64) <<< 20)
    let p128 (maskLo maskHi smaskLo smaskHi : UInt64)
        (soft : Bool) (srcLo srcHi : UInt64) : MachineState :=
      rcwRun (rcwState .el1
        (encode (rcwI .swp true soft false false (x 0) (x 4) (x 5) (x 6)))
        [(x 4, srcLo), (x 5, srcHi), (x 6, 0x4000)]
        (scr := d128En) (hcrx := hcrxTcr2enBit) (tcr2 := tcr2D128Bit)
        (rcwMask := maskLo) (rcwMaskHi := maskHi)
        (rcwSmask := smaskLo) (rcwSmaskHi := smaskHi)
        (mem := (Memory.zero.write64 0x4000 1).write64 0x4008 oldHi))
    let m128Bit16 := p128 ((1 : UInt64) <<< 16) 0 0 0 false newLo oldHi
    let m128NoBit16 := p128 ((1 : UInt64) <<< 20) 0 0 0 false newLo oldHi
    let m128Soft114 := p128 0 0 0 ((1 : UInt64) <<< 50) true 1 0
    let m128Zero119 := p128 0 ((1 : UInt64) <<< 55) 0 0 false 1
      (oldHi ||| ((1 : UInt64) <<< 55))
    m128Bit16.cpu.mem.read64 0x4000 = newLo ∧
    m128Bit16.cpu.mem.read64 0x4008 = oldHi ∧
    m128Bit16.cpu.flags.z = false ∧ m128Bit16.cpu.flags.c = true ∧
    m128NoBit16.cpu.mem.read64 0x4000 = 1 ∧
    m128NoBit16.cpu.mem.read64 0x4008 = oldHi ∧
    m128NoBit16.cpu.flags.z = true ∧
    -- Soft mask always clears bit 114 (high bit 50), even with D128.
    m128Soft114.cpu.mem.read64 0x4000 = 1 ∧
    m128Soft114.cpu.mem.read64 0x4008 = oldHi ∧
    m128Soft114.cpu.flags.z = true ∧
    m128Soft114.cpu.flags.c = false ∧
    -- Effective mask clears full bits 119/120 (high bits 55/56).
    m128Zero119.cpu.mem.read64 0x4008 = oldHi ∧
    m128Zero119.cpu.flags.z = true := by
  native_decide

theorem d128_control_effective_fields :
    let tcr2On : MachineState :=
      { sys := { scrEl3 := scrTcr2enBit ||| scrHxenBit,
                 hcrxEl2 := hcrxTcr2enBit,
                 fgt2 := { s1pie := { tcr2El1 := tcr2D128Bit ||| tcr2PnchBit
                                               ||| tcr2DisCH0Bit } } } }
    let rTcr2D128 := readSysReg tcr2On .tcr2El1
    let wTcr2Off := writeSysReg
      { sys := { scrEl3 := scrTcr2enBit ||| scrHxenBit,
                 hcrxEl2 := hcrxTcr2enBit } }
      .tcr2El1 (tcr2DisCH0Bit ||| tcr2DisCH1Bit ||| tcr2PnchBit)
    let rTcr2Off := readSysReg wTcr2Off .tcr2El1
    let wTcr3On := writeSysReg ({} : MachineState) .tcrEl3
      (tcr3D128Bit ||| tcr3PnchBit ||| tcr3DisCH0Bit ||| tcr3DsBit ||| tcr3PoeBit)
    let rTcr3On := readSysReg wTcr3On .tcrEl3
    let wTcr3Off := writeSysReg ({} : MachineState) .tcrEl3
      (tcr3DisCH0Bit ||| tcr3PnchBit ||| tcr3PoeBit ||| tcr3PieBit)
    let rTcr3Off := readSysReg wTcr3Off .tcrEl3
    rTcr2D128 = (tcr2D128Bit ||| tcr2DisCH0Bit ||| tcr2PieBit ||| tcr2AieBit) ∧
    rTcr2Off = (tcr2PnchBit) ∧
    rTcr3On = (tcr3D128Bit ||| tcr3DisCH0Bit ||| tcr3PieBit ||| tcr3PoeBit) ∧
    rTcr3Off = (tcr3PnchBit ||| tcr3PoeBit ||| tcr3PieBit) := by
  native_decide
