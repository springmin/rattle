-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

set_option maxHeartbeats 800000

/-! FEAT_GCS implicit linkage and CHKFEAT/EL12/NV2 routing:
    BL/BLR and PAuth link branches push PC+4, RET/RETAA/RETAB check/pop the
    top GCS record (return value check and GCS Data Check ESR inst types),
    CHKFEAT X16 reports GCSEnabled, GCSCR_EL12/GCSPR_EL12 aliases and NV2
    VNCR memory redirection at offsets 0x8D0/0x8C0. -/

abbrev gcsImpInstr (op : GcsOp) : Instr :=
  .vFp (.misc (.smeZtOp (.gcs op)))

abbrev gcsImpPauthBranch (op : PauthBranchOp) (rn rm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.pauthBranch op rn rm)))

abbrev gcsImpPauthRet (isEret isKeyB : Bool) : Instr :=
  .vFp (.misc (.smeZtOp (.pauthRet isEret isKeyB)))

theorem gcs_implicit_encodings :
    encode (.mrs (x 0) .gcscrEl12) = 0xD53D2500 ∧
    encode (.msr .gcscrEl12 (x 1)) = 0xD51D2501 ∧
    encode (.mrs (x 0) .gcsprEl12) = 0xD53D2520 ∧
    encode (.msr .gcsprEl12 (x 1)) = 0xD51D2521 ∧
    decode? 0xD53D2500 = some (.mrs (x 0) .gcscrEl12) ∧
    decode? 0xD53D2520 = some (.mrs (x 0) .gcsprEl12) ∧
    encode (gcsImpInstr .chkfeat) = 0xD503251F ∧
    decode? 0xD503251F = some (gcsImpInstr .chkfeat) ∧
    gcsItPret = 0 ∧ gcsItPretaa = 2 ∧ gcsItPretab = 3 ∧
    nv2GcsprEl1Offset = 0x8C0 ∧ nv2GcscrEl1Offset = 0x8D0 ∧
    sysRegClass .gcscrEl12 = .el2 ∧ sysRegClass .gcsprEl12 = .el2 := by
  decide +kernel

abbrev gcsImpBase (el : ExceptionLevel) (scr hcr hcrx : UInt64 := 0)
    (gcs : GcsRegs := {}) (pstate : PState := {}) (x16 : UInt64 := 0) :
    MachineState :=
  { cpu := { pc := 0x2000, regs := RegFile.zero.set (x 16) x16 }
    sys := { currentEl := el
             pstate := { pstate with el := el, i := true }
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000
             scrEl3 := scr, hcrEl2 := hcr, hcrxEl2 := hcrx,
             fgt2 := { gcs := gcs } } }

abbrev gcsImpRunInstr (m : MachineState) (i : Instr) : MachineState :=
  let m0 := { m with cpu := { m.cpu with
               mem := m.cpu.mem.write32 m.cpu.pc (encode i) } }
  match stepSystemWithSysRegs m0 with
  | .running m' => m'
  | _ => {}

abbrev gcsImpEnabled : UInt64 := scrGcsenBit ||| scrHxenBit
abbrev gcsImpCfg (flags : UInt64 := gcscrPcrselBit) (ptr : UInt64 := 0x10000) :
    GcsRegs :=
  { gcscrEl1 := flags, gcsprEl1 := ptr }

theorem gcs_chkfeat_execution :
    let mE1 := gcsImpBase .el1 gcsImpEnabled 0 hcrxGcsenBit
      (gcsImpCfg) {} 0xFFFFFFFFFFFFFFFF
    let rOn := gcsImpRunInstr mE1 (gcsImpInstr .chkfeat)
    let rClear0 := gcsImpRunInstr
      (gcsImpBase .el1 gcsImpEnabled 0 hcrxGcsenBit (gcsImpCfg)
        {} 0xFFFFFFFFFFFFFFFE) (gcsImpInstr .chkfeat)
    let rOff := gcsImpRunInstr
      (gcsImpBase .el1 gcsImpEnabled 0 0 (gcsImpCfg)
        {} 0xFFFFFFFFFFFFFFFF) (gcsImpInstr .chkfeat)
    let rOffPcr := gcsImpRunInstr
      (gcsImpBase .el1 gcsImpEnabled 0 hcrxGcsenBit (gcsImpCfg 0)
        {} 0xFFFFFFFFFFFFFFFF) (gcsImpInstr .chkfeat)
    let rEl0 := gcsImpRunInstr
      (gcsImpBase .el0 gcsImpEnabled 0 hcrxGcsenBit
        { gcscrEl1 := gcscrPcrselBit,
          gcscre0El1 := gcscrPcrselBit ||| gcscre0NtrBit,
          gcsprEl0 := 0x10000 } {} 0x00000000DEADBEEF)
      (gcsImpInstr .chkfeat)
    rOn.cpu.pc = 0x2004 ∧ rOn.cpu.getReg (x 16) = 0xFFFFFFFFFFFFFFFE ∧
    rClear0.cpu.getReg (x 16) = 0xFFFFFFFFFFFFFFFE ∧
    rOff.cpu.getReg (x 16) = 0xFFFFFFFFFFFFFFFF ∧
    rOffPcr.cpu.getReg (x 16) = 0xFFFFFFFFFFFFFFFF ∧
    rEl0.cpu.pc = 0x2004 ∧ rEl0.cpu.getReg (x 16) = 0x00000000DEADBEEE := by
  native_decide

theorem gcs_implicit_push_bl_blr :
    let mBl := gcsImpBase .el1 gcsImpEnabled 0 hcrxGcsenBit gcsImpCfg
    let rBl := gcsImpRunInstr mBl (.bl 4)
    let rBlOff := gcsImpRunInstr
      (gcsImpBase .el1 gcsImpEnabled 0 0 gcsImpCfg) (.bl 4)
    let mBlr := { mBl with cpu := { mBl.cpu with
      regs := mBl.cpu.regs.set (x 2) 0x3000 } }
    let rBlr := gcsImpRunInstr mBlr (.blr (x 2))
    let rBlrOff := gcsImpRunInstr
      { (gcsImpBase .el1 gcsImpEnabled 0 0 gcsImpCfg) with
        cpu := { (gcsImpBase .el1 gcsImpEnabled 0 0 gcsImpCfg).cpu with
          regs := RegFile.zero.set (x 2) 0x3000 } } (.blr (x 2))
    rBl.cpu.pc = 0x2010 ∧ rBl.cpu.getReg (x 30) = 0x2004 ∧
    rBl.sys.fgt2.gcs.gcsprEl1 = 0xFFF8 ∧
    rBl.cpu.mem.read64 0xFFF8 = 0x2004 ∧
    rBlOff.cpu.pc = 0x2010 ∧ rBlOff.cpu.getReg (x 30) = 0x2004 ∧
    rBlOff.sys.fgt2.gcs.gcsprEl1 = 0x10000 ∧
    rBlOff.cpu.mem.read64 0xFFF8 = 0 ∧
    rBlr.cpu.pc = 0x3000 ∧ rBlr.cpu.getReg (x 30) = 0x2004 ∧
    rBlr.sys.pstate.btype = 2 ∧
    rBlr.sys.fgt2.gcs.gcsprEl1 = 0xFFF8 ∧
    rBlr.cpu.mem.read64 0xFFF8 = 0x2004 ∧
    rBlrOff.cpu.pc = 0x3000 ∧ rBlrOff.cpu.getReg (x 30) = 0x2004 ∧
    rBlrOff.sys.pstate.btype = 2 ∧
    rBlrOff.sys.fgt2.gcs.gcsprEl1 = 0x10000 ∧
    rBlrOff.cpu.mem.read64 0xFFF8 = 0 := by
  native_decide

theorem gcs_implicit_ret_check_pop :
    let mRet := gcsImpBase .el1 gcsImpEnabled 0 hcrxGcsenBit
      (gcsImpCfg (gcscrPcrselBit ||| gcscrRvchkenBit) 0x10000)
      {} 0
    let mRet := { mRet with
      cpu := { mRet.cpu with
        mem := mRet.cpu.mem.write64 0x10000 0x3000
        regs := mRet.cpu.regs.set (x 30) 0x3000 } }
    let rRet := gcsImpRunInstr mRet (.ret (x 30))
    let mRetNoRv := { mRet with
      sys := { mRet.sys with
        fgt2 := { mRet.sys.fgt2 with
          gcs := gcsImpCfg gcscrPcrselBit 0x10000 } } }
    let mRetNoRv := { mRetNoRv with
      cpu := { mRetNoRv.cpu with
        regs := mRetNoRv.cpu.regs.set (x 30) 0x4000 } }
    let rRetNoRv := gcsImpRunInstr mRetNoRv (.ret (x 30))
    let mRetBad := { mRet with
      cpu := { mRet.cpu with
        regs := mRet.cpu.regs.set (x 30) 0x4000 } }
    let rRetBad := gcsImpRunInstr mRetBad (.ret (x 30))
    let mRetX5 := { mRetBad with
      cpu := { mRetBad.cpu with
        regs := mRetBad.cpu.regs.set (x 5) 0x4000 } }
    let rRetBadX5 := gcsImpRunInstr mRetX5 (.ret (x 5))
    let rRetOff := gcsImpRunInstr
      { mRetBad with
        sys := { mRetBad.sys with
          fgt2 := { mRetBad.sys.fgt2 with
            gcs := gcsImpCfg 0 0x10000 } } } (.ret (x 30))
    rRet.cpu.pc = 0x3000 ∧
    rRet.sys.fgt2.gcs.gcsprEl1 = 0x10008 ∧
    rRet.cpu.getReg (x 30) = 0x3000 ∧
    rRetNoRv.cpu.pc = 0x3000 ∧
    rRetNoRv.sys.fgt2.gcs.gcsprEl1 = 0x10008 ∧
    rRetBad.sys.currentEl = .el1 ∧
    rRetBad.sys.esrEl1 = 0xB60003C0 ∧
    rRetBad.cpu.pc = 0x400000 ∧ rRetBad.sys.elrEl1 = 0x2000 ∧
    rRetBad.sys.fgt2.gcs.gcsprEl1 = 0x10000 ∧
    rRetBadX5.sys.esrEl1 = 0xB60000A0 ∧
    rRetBadX5.sys.fgt2.gcs.gcsprEl1 = 0x10000 ∧
    rRetOff.cpu.pc = 0x4000 ∧
    rRetOff.sys.fgt2.gcs.gcsprEl1 = 0x10000 := by
  native_decide

abbrev gcsImpPauthKeys : PauthState :=
  { apiaLo := 0x1111222233334444, apiaHi := 0xAAAABBBBCCCCDDDD
    apibLo := 0x5555666677778888, apibHi := 0xEEEEFFFF00001111
    apdaLo := 0x2222333344445555, apdaHi := 0xBBBBCCCCDDDDEEEE
    apdbLo := 0x6666777788889999, apdbHi := 0xFFFF000011112222
    apgaLo := 0x13579BDF2468ACE0, apgaHi := 0xFEDCBA9876543210 }

theorem gcs_implicit_pauth_link_and_ret :
    let ptr : UInt64 := 0x0000123456789ABC
    let modv : UInt64 := 0x0000000012345678
    let k := gcsImpPauthKeys
    let signedA := pauthAddPac ptr modv k.apiaHi k.apiaLo
    let signedB := pauthAddPac ptr modv k.apibHi k.apibLo
    let mBase : MachineState :=
      { (gcsImpBase .el1 (gcsImpEnabled ||| scrApiBit) hcrApiBit
          hcrxGcsenBit (gcsImpCfg) {} 0) with
        sys := { (gcsImpBase .el1 (gcsImpEnabled ||| scrApiBit) hcrApiBit
          hcrxGcsenBit (gcsImpCfg) {} 0).sys with
          sctlrEl1 := sctlrEnIaBit ||| sctlrEnIbBit } }
    let mLink := { mBase with
      cpu := { mBase.cpu with
        sp := modv, pauth := gcsImpPauthKeys,
        regs := (mBase.cpu.regs.set (x 5) signedA).set (x 31) modv } }
    let rLink := gcsImpRunInstr mLink (gcsImpPauthBranch .blraa (x 5) (x 31))
    let mLinkNoGcs := { mLink with
      sys := { mLink.sys with
        fgt2 := { mLink.sys.fgt2 with gcs := gcsImpCfg 0 0x10000 } } }
    let rLinkNoGcs := gcsImpRunInstr mLinkNoGcs
      (gcsImpPauthBranch .blraa (x 5) (x 31))
    let mRetBase := gcsImpBase .el1 (gcsImpEnabled ||| scrApiBit) hcrApiBit
      hcrxGcsenBit (gcsImpCfg (gcscrPcrselBit ||| gcscrRvchkenBit) 0x10000)
      {} 0
    let mRetBase := { mRetBase with
      sys := { mRetBase.sys with sctlrEl1 := sctlrEnIaBit ||| sctlrEnIbBit } }
    let mRet := { mRetBase with
      cpu := { mRetBase.cpu with
        sp := modv, pauth := gcsImpPauthKeys,
        mem := mRetBase.cpu.mem.write64 0x10000 ptr,
        regs := (mRetBase.cpu.regs.set (x 30) signedA).set (x 31) modv } }
    let rRet := gcsImpRunInstr mRet (gcsImpPauthRet false false)
    let mRetB := { mRet with
      cpu := { mRet.cpu with
        regs := (mRet.cpu.regs.set (x 30) signedB).set (x 31) modv } }
    let rRetB := gcsImpRunInstr mRetB (gcsImpPauthRet false true)
    let mRetBad := { mRet with
      cpu := { mRet.cpu with
        mem := mRetBase.cpu.mem.write64 0x10000 0x7777 } }
    let rRetBad := gcsImpRunInstr mRetBad (gcsImpPauthRet false false)
    let mEret := { mRet with
      sys := { mRet.sys with
        elrEl1 := signedA, spsrEl1 := { el := .el0, spSel := false } } }
    let rEret := gcsImpRunInstr mEret (gcsImpPauthRet true false)
    let mFailCpu := { mLink.cpu with
      pauth := { gcsImpPauthKeys with mode := { fpacCombine := true } }
      regs := (mLink.cpu.regs.set (x 5) 0x12345678).set (x 31) modv }
    let mFail := { mLink with cpu := mFailCpu }
    let rFail := gcsImpRunInstr mFail
      (gcsImpPauthBranch .blraa (x 5) (x 31))
    rLink.cpu.pc = ptr ∧
    rLink.cpu.getReg (x 30) = 0x2004 ∧
    rLink.sys.pstate.btype = 2 ∧
    rLink.sys.fgt2.gcs.gcsprEl1 = 0xFFF8 ∧
    rLink.cpu.mem.read64 0xFFF8 = 0x2004 ∧
    rLinkNoGcs.cpu.pc = ptr ∧
    rLinkNoGcs.cpu.getReg (x 30) = 0x2004 ∧
    rLinkNoGcs.sys.fgt2.gcs.gcsprEl1 = 0x10000 ∧
    rLinkNoGcs.cpu.mem.read64 0xFFF8 = 0 ∧
    rRet.cpu.pc = ptr ∧
    rRet.sys.fgt2.gcs.gcsprEl1 = 0x10008 ∧
    rRetB.cpu.pc = ptr ∧
    rRetB.sys.fgt2.gcs.gcsprEl1 = 0x10008 ∧
    rRetBad.sys.currentEl = .el1 ∧
    rRetBad.sys.esrEl1 = 0xB60003C2 ∧
    rRetBad.cpu.pc = 0x400000 ∧ rRetBad.sys.elrEl1 = 0x2000 ∧
    rRetBad.sys.fgt2.gcs.gcsprEl1 = 0x10000 ∧
    rEret.sys.currentEl = .el0 ∧ rEret.cpu.pc = ptr ∧
    rEret.sys.fgt2.gcs.gcsprEl1 = 0x10000 ∧
    rEret.sys.esrEl1 = 0x00000000 ∧
    rFail.sys.currentEl = .el1 ∧
    rFail.sys.esrEl1 = 0x72000000 ∧
    rFail.cpu.pc = 0x400000 ∧
    rFail.sys.fgt2.gcs.gcsprEl1 = 0x10000 ∧
    rFail.cpu.mem.read64 0xFFF8 = 0 := by
  native_decide

theorem gcs_el12_nv2_routing :
    let mEl1Nv : MachineState :=
      { (gcsImpBase .el1 0 (hcrNvBit ||| hcrNv2Bit) 0
          { gcscrEl1 := 0x321, gcsprEl1 := 0x66660 } {}) with
        sys := { (gcsImpBase .el1 0 (hcrNvBit ||| hcrNv2Bit) 0
          { gcscrEl1 := 0x321, gcsprEl1 := 0x66660 } {}).sys with
          vncrEl2 := 0x100000 } }
    let memC := mEl1Nv.cpu.mem.write64 0x1008D0 0x1234
    let memC := memC.write64 0x1008C0 0x5678
    let memC := memC.write32 0x2000 (encode (.mrs (x 0) .gcscrEl12))
    let mEl1Nv := { mEl1Nv with cpu := { mEl1Nv.cpu with
      mem := memC, regs := (mEl1Nv.cpu.regs.set (x 1) 0x555) } }
    let rReadC := gcsImpRunInstr mEl1Nv (.mrs (x 0) .gcscrEl12)
    let rReadSpr := gcsImpRunInstr mEl1Nv (.mrs (x 0) .gcsprEl12)
    let rWriteC := gcsImpRunInstr mEl1Nv (.msr .gcscrEl12 (x 1))
    let mEl1Nv7 : MachineState :=
      { (gcsImpBase .el1 0 (hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit) 0
          { gcscrEl1 := 0x321, gcsprEl1 := 0x66660 } {}) with
        sys := { (gcsImpBase .el1 0
            (hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit) 0
            { gcscrEl1 := 0x321, gcsprEl1 := 0x66660 } {}).sys with
          vncrEl2 := 0x100000 } }
    let mem7 := mEl1Nv7.cpu.mem.write64 0x1008D0 0xAAAA
    let mem7 := mem7.write64 0x1008C0 0xBBBB
    let mem7 := mem7.write32 0x2000 (encode (.mrs (x 0) .gcscrEl1))
    let mEl1Nv7 := { mEl1Nv7 with cpu := { mEl1Nv7.cpu with mem := mem7 } }
    let rReadEl1Nv7 := gcsImpRunInstr mEl1Nv7 (.mrs (x 0) .gcscrEl1)
    let rReadSprEl1Nv7 := gcsImpRunInstr mEl1Nv7 (.mrs (x 0) .gcsprEl1)
    let rEl12Trap := gcsImpRunInstr mEl1Nv7 (.mrs (x 0) .gcscrEl12)
    let mEl1Nv1 : MachineState :=
      gcsImpBase .el1 gcsImpEnabled (hcrNvBit ||| hcrNv1Bit) 0
        { gcscrEl1 := 0x321, gcsprEl1 := 0x66660 } {}
    let rReadEl1Nv1 := gcsImpRunInstr mEl1Nv1 (.mrs (x 0) .gcscrEl1)
    let rEl12TrapNv1 := gcsImpRunInstr mEl1Nv1 (.mrs (x 0) .gcscrEl12)
    let rEl12Undef := gcsImpRunInstr
      (gcsImpBase .el1 0 0 0 { gcscrEl1 := 0x321, gcsprEl1 := 0x66660 } {})
      (.mrs (x 0) .gcscrEl12)
    let rEl12El0 := gcsImpRunInstr
      (gcsImpBase .el0 0 0 0 { gcscrEl1 := 0x321, gcsprEl1 := 0x66660 } {})
      (.mrs (x 0) .gcscrEl12)
    let mEl2Host := gcsImpBase .el2 gcsImpEnabled hcrE2hBit 0
      { gcscrEl1 := 0x321, gcscrEl2 := 0x111,
        gcsprEl1 := 0x9990, gcsprEl2 := 0xAAA0 } {}
    let rEl2C := gcsImpRunInstr mEl2Host (.mrs (x 0) .gcscrEl12)
    let rEl2Spr := gcsImpRunInstr mEl2Host (.mrs (x 0) .gcsprEl12)
    let rEl2C1 := gcsImpRunInstr mEl2Host (.mrs (x 0) .gcscrEl1)
    let rEl2HostTrap := gcsImpRunInstr
      (gcsImpBase .el2 0 hcrE2hBit 0
        { gcscrEl1 := 0x321, gcscrEl2 := 0x111 } {})
      (.mrs (x 0) .gcscrEl12)
    let rEl2NonHost := gcsImpRunInstr
      (gcsImpBase .el2 gcsImpEnabled 0 0
        { gcscrEl1 := 0x321, gcscrEl2 := 0x111 } {})
      (.mrs (x 0) .gcscrEl12)
    let rEl3Host := gcsImpRunInstr
      (gcsImpBase .el3 0 hcrE2hBit 0 { gcscrEl1 := 0x321 } {})
      (.mrs (x 0) .gcscrEl12)
    let rEl3NonHost := gcsImpRunInstr
      (gcsImpBase .el3 0 0 0 { gcscrEl1 := 0x321 } {})
      (.mrs (x 0) .gcscrEl12)
    rReadC.cpu.getReg (x 0) = 0x1234 ∧
    rReadSpr.cpu.getReg (x 0) = 0x5678 ∧
    rWriteC.sys.fgt2.gcs.gcscrEl1 = 0x321 ∧
    rWriteC.cpu.mem.read64 0x1008D0 = 0x555 ∧
    nv2RedirectOffset? mEl1Nv .gcscrEl12 = some 0x8D0 ∧
    nv2RedirectOffset? mEl1Nv .gcsprEl12 = some 0x8C0 ∧
    nv2RedirectOffset? mEl1Nv .gcscrEl1 = none ∧
    nv2RedirectOffset? mEl1Nv7 .gcscrEl1 = some 0x8D0 ∧
    nv2RedirectOffset? mEl1Nv7 .gcsprEl1 = some 0x8C0 ∧
    nv2RedirectOffset? mEl1Nv7 .gcscrEl12 = none ∧
    rReadEl1Nv7.cpu.getReg (x 0) = 0xAAAA ∧
    rReadSprEl1Nv7.cpu.getReg (x 0) = 0xBBBB ∧
    rEl12Trap.sys.currentEl = .el2 ∧
    rEl12Trap.cpu.pc = 0x800400 ∧
    rEl12Trap.sys.esrEl2 = esrForSysRegTrap .gcscrEl12 false (x 0) ∧
    rReadEl1Nv1.cpu.getReg (x 0) = 0x321 ∧
    rEl12TrapNv1.sys.currentEl = .el2 ∧
    rEl12TrapNv1.cpu.pc = 0x800400 ∧
    rEl12Undef.sys.currentEl = .el1 ∧
    rEl12Undef.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl12Undef.cpu.pc = 0x400000 ∧
    rEl12El0.sys.currentEl = .el1 ∧
    rEl12El0.sys.esrEl1 = esrForUndefinedInstruction ∧
    rEl12El0.cpu.pc = 0x400400 ∧
    rEl2C.cpu.getReg (x 0) = 0x321 ∧
    rEl2Spr.cpu.getReg (x 0) = 0x9990 ∧
    rEl2C1.cpu.getReg (x 0) = 0x101 ∧
    rEl2HostTrap.sys.currentEl = .el3 ∧
    rEl2HostTrap.cpu.pc = 0x600400 ∧
    rEl2HostTrap.sys.esrEl3 = esrForSysRegTrap .gcscrEl12 false (x 0) ∧
    rEl2NonHost.sys.currentEl = .el2 ∧
    rEl2NonHost.sys.esrEl2 = esrForUndefinedInstruction ∧
    rEl2NonHost.cpu.pc = 0x800000 ∧
    rEl3Host.cpu.getReg (x 0) = 0x321 ∧
    rEl3NonHost.sys.currentEl = .el3 ∧
    rEl3NonHost.sys.esrEl3 = esrForUndefinedInstruction ∧
    rEl3NonHost.cpu.pc = 0x600000 := by
  native_decide
