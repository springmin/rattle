-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! NV SPSR virtual-EL2/ERET traps, NV2 EL2->EL1 register redirect, NV1
    translation/permission semantics and HCR_EL2 valid-bit write mask. -/

def nvMoreState (el : ExceptionLevel) (hcr : UInt64) (mem : Memory := Memory.zero)
    (pc : UInt64 := 0x2000) (x1 : UInt64 := 0) : MachineState :=
  { cpu := { pc := pc, mem := mem, regs := RegFile.zero.set (x 1) x1 }
    sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr,
             cpacrEl1 := 0x03330000, cptrEl3 := 0x1100,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def runNvMore (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem nvx_virtual_el2_report_matrix :
    let m (hcr : UInt64) := nvMoreState .el1 hcr
    nvxReportsVirtualEl2 (m hcrNvBit) = true ∧
    nvxReportsVirtualEl2 (m (hcrNvBit ||| hcrNv2Bit)) = true ∧
    nvxReportsVirtualEl2 (m (hcrNvBit ||| hcrNv1Bit)) = false ∧
    nvxReportsVirtualEl2 (m (hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit)) = true ∧
    nvxReportsVirtualEl2 (m 0) = false ∧
    eretTrapsToEl2 (m hcrNvBit) = true ∧
    eretTrapsToEl2 (m (hcrNvBit ||| hcrNv2Bit)) = true ∧
    eretTrapsToEl2 (m hcrNv1Bit) = false ∧
    eretTrapsToEl2 (nvMoreState .el2 hcrNvBit) = false ∧
    eretTrapsToEl2 (nvMoreState .el3 hcrNvBit) = false := by
  decide +kernel

theorem nv_exception_spsr_virtual_el2 :
    let m1 := nvMoreState .el1 hcrNvBit
    let r1 := takeException m1 .synchronous .currentSP0 0
    let m2 := nvMoreState .el1 (hcrNvBit ||| hcrNv1Bit)
    let r2 := takeException m2 .synchronous .currentSP0 0
    let m3 := nvMoreState .el1 (hcrNvBit ||| hcrNv2Bit)
    let r3 := takeException m3 .synchronous .currentSP0 0
    let m4 := nvMoreState .el1 0
    let r4 := takeException m4 .synchronous .currentSP0 0
    r1.sys.currentEl = .el1 ∧ r1.sys.pstate.el = .el1 ∧
    r1.sys.spsrEl1.virtualEl2 = true ∧ r1.sys.spsrEl1.el = .el1 ∧
    ((packPState r1.sys.spsrEl1 >>> 2) &&& 3) = 2 ∧
    r2.sys.spsrEl1.virtualEl2 = false ∧
    ((packPState r2.sys.spsrEl1 >>> 2) &&& 3) = 1 ∧
    r3.sys.spsrEl1.virtualEl2 = true ∧
    ((packPState r3.sys.spsrEl1 >>> 2) &&& 3) = 2 ∧
    r4.sys.spsrEl1.virtualEl2 = false ∧
    ((packPState r4.sys.spsrEl1 >>> 2) &&& 3) = 1 := by
  decide +kernel

theorem spsr_m_3_2_roundtrip :
    let m := nvMoreState .el1 0
    let wEl2 := writeSysReg m .spsrEl1 0x80000008
    let wEl1 := writeSysReg m .spsrEl1 0x80000004
    let wEl0 := writeSysReg m .spsrEl1 0x80000001
    readSysReg wEl2 .spsrEl1 = 0x80000008 ∧
    wEl2.sys.spsrEl1.virtualEl2 = true ∧
    readSysReg wEl1 .spsrEl1 = 0x80000004 ∧
    wEl1.sys.spsrEl1.el = .el1 ∧
    readSysReg wEl0 .spsrEl1 = 0x80000001 ∧
    wEl0.sys.spsrEl1.el = .el0 ∧ wEl0.sys.spsrEl1.spSel = true := by
  decide +kernel

theorem nv_eret_traps_to_el2 :
    let m := nvMoreState .el1 (hcrNvBit ||| hcrNv2Bit)
      (Memory.zero.write32 0x2000 (encode .eret))
    let s := runNvMore m
    s.sys.currentEl = .el2 ∧
    s.cpu.pc = 0x800400 ∧
    s.sys.elrEl2 = 0x2000 ∧
    s.sys.esrEl2 = 0x6A000000 ∧
    s.sys.spsrEl2.el = .el1 := by
  native_decide

theorem nv_eret_without_nv_returns :
    let m := nvMoreState .el1 0
      (Memory.zero.write32 0x2000 (encode .eret))
    let m' := { m with
      sys := { m.sys with
        spsrEl1 := { el := .el0 }
        elrEl1 := 0x3000 } }
    let s := runNvMore m'
    s.sys.currentEl = .el0 ∧ s.cpu.pc = 0x3000 := by
  native_decide

theorem nv2_reg_redirect_matrix :
    let all := nvMoreState .el1 (hcrNvBit ||| hcrNv2Bit)
    nv2RegRedirect? all .elrEl2 = some .elrEl1 ∧
    nv2RegRedirect? all .esrEl2 = some .esrEl1 ∧
    nv2RegRedirect? all .farEl2 = some .farEl1 ∧
    nv2RegRedirect? all .spsrEl2 = some .spsrEl1 ∧
    nv2RegRedirect? all .hcrEl2 = none ∧
    nv2RegRedirect? all .elrEl1 = none ∧
    nv2RegRedirect? (nvMoreState .el2 (hcrNvBit ||| hcrNv2Bit)) .elrEl2 = none ∧
    nv2RegRedirect? (nvMoreState .el1 hcrNvBit) .elrEl2 = none := by
  decide +kernel

theorem nv2_el2_to_el1_system_redirect :
    let wElrR := encode (.mrs (x 0) .elrEl2)
    let wEsrR := encode (.mrs (x 0) .esrEl2)
    let wFarR := encode (.mrs (x 0) .farEl2)
    let wElrW := encode (.msr .elrEl2 (x 1))
    let hcr := hcrNvBit ||| hcrNv2Bit
    let base := nvMoreState .el1 hcr
    let mElrR := { base with
      cpu := { base.cpu with mem := Memory.zero.write32 0x2000 wElrR }
      sys := { base.sys with elrEl1 := 0x1111, elrEl2 := 0x2222 } }
    let mEsrR := { base with
      cpu := { base.cpu with mem := Memory.zero.write32 0x2000 wEsrR }
      sys := { base.sys with esrEl1 := 0x33, esrEl2 := 0x44 } }
    let mFarR := { base with
      cpu := { base.cpu with mem := Memory.zero.write32 0x2000 wFarR }
      sys := { base.sys with farEl1 := 0x5555, farEl2 := 0x6666 } }
    let mElrW := { base with
      cpu := { base.cpu with
        mem := Memory.zero.write32 0x2000 wElrW
        regs := RegFile.zero.set (x 1) 0x7777 }
      sys := { base.sys with elrEl1 := 0x1111, elrEl2 := 0x2222 } }
    let mEl2 := { base with
      cpu := { base.cpu with mem := Memory.zero.write32 0x2000 wElrR }
      sys := { base.sys with
        currentEl := .el2
        pstate := { el := .el2 }
        elrEl1 := 0x1111
        elrEl2 := 0x2222 } }
    let rElr := runNvMore mElrR
    let rEsr := runNvMore mEsrR
    let rFar := runNvMore mFarR
    let rW := runNvMore mElrW
    let rEl2 := runNvMore mEl2
    rElr.cpu.getReg (x 0) = 0x1111 ∧ rElr.sys.elrEl2 = 0x2222 ∧
    rEsr.cpu.getReg (x 0) = 0x33 ∧ rEsr.sys.esrEl2 = 0x44 ∧
    rFar.cpu.getReg (x 0) = 0x5555 ∧ rFar.sys.farEl2 = 0x6666 ∧
    rW.sys.elrEl1 = 0x7777 ∧ rW.sys.elrEl2 = 0x2222 ∧
    rEl2.cpu.getReg (x 0) = 0x2222 ∧ rEl2.sys.elrEl1 = 0x1111 := by
  native_decide

theorem nv1_priv_and_stage1_flags :
    let m (el : ExceptionLevel) (hcr : UInt64) := nvMoreState el hcr
    aarch64IsUnprivAccessPriv (m .el0 hcrNvBit) = false ∧
    aarch64IsUnprivAccessPriv (m .el1 (hcrNvBit ||| hcrNv1Bit)) = true ∧
    aarch64IsUnprivAccessPriv (m .el1 hcrNvBit) = false ∧
    aarch64IsUnprivAccessPriv (m .el1 (hcrNvBit ||| hcrNv2Bit)) = false ∧
    aarch64IsUnprivAccessPriv (m .el1 (hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit)) = true ∧
    aarch64IsUnprivAccessPriv (m .el2 (hcrE2hBit ||| hcrTgeBit)) = false ∧
    aarch64IsUnprivAccessPriv (m .el2 hcrE2hBit) = true ∧
    aarch64IsUnprivAccessPriv (m .el2 0) = true ∧
    aarch64IsUnprivAccessPriv (m .el3 0) = true ∧
    nv1Stage1Enabled (m .el1 (hcrNvBit ||| hcrNv1Bit)) = true ∧
    nv1Stage1Enabled (m .el1 hcrNvBit) = false ∧
    nv1Stage1Enabled (m .el1 hcrNv1Bit) = false ∧
    nv1Stage1Enabled (m .el1 (hcrNvBit ||| hcrNv2Bit)) = false := by
  decide +kernel

theorem nv1_leaf_permission_decode :
    let ap01 : UInt64 := 0x443          -- valid+table+AF+AP[1]
    let ap2 : UInt64 := 0x4C3           -- valid+table+AF+AP[2]
    let pxn54 : UInt64 := 0x0040000000000443  -- bit54 also set
    (decodeMemAttributes ap01).userAccessible = true ∧
    (decodeMemAttributesNv1 ap01).userAccessible = false ∧
    checkPermissionWithNv1 ap01 .read .user false = true ∧
    checkPermissionWithNv1 ap01 .read .user true = false ∧
    checkPermissionWithNv1 ap01 .read .kernel true = true ∧
    checkPermissionWithNv1 ap01 .write .kernel true = true ∧
    checkPermissionWithNv1 ap2 .write .kernel true = false ∧
    (decodeMemAttributes pxn54).pxn = false ∧
    (decodeMemAttributesNv1 pxn54).pxn = true ∧
    checkPermissionWithNv1 pxn54 .execute .kernel false = true ∧
    checkPermissionWithNv1 pxn54 .execute .kernel true = false := by
  decide +kernel

def nv1Pt (leaf : UInt64) : Memory :=
  let l0 : UInt64 := 0x1000
  let l1 : UInt64 := 0x2000
  let l2 : UInt64 := 0x3000
  let l3 : UInt64 := 0x4000
  let mem := Memory.zero.write64 l0 ((l1 &&& 0x0000FFFFFFFFF000) ||| 3)
  let mem := mem.write64 l1 ((l2 &&& 0x0000FFFFFFFFF000) ||| 3)
  let mem := mem.write64 l2 ((l3 &&& 0x0000FFFFFFFFF000) ||| 3)
  mem.write64 (l3 + 8) leaf

theorem nv1_translation_permission_impact :
    let pt := nv1Pt 0xA443  -- AP[2:1]=01 normally: EL0 accessible
    translateAccessWithNv1 .g4k 0x1000 pt 0x1000 .read .user false =
      .ok 0xA000 0x443 ∧
    translateAccessWithNv1 .g4k 0x1000 pt 0x1000 .read .user true =
      .fault .permission ∧
    translateAccessWithNv1 .g4k 0x1000 pt 0x1000 .read .kernel true =
      .ok 0xA000 0x443 ∧
    translateAccessWithNv1 .g4k 0x1000 pt 0x1000 .read .kernel false =
      .ok 0xA000 0x443 := by
  native_decide

def nvStateForMask : MachineState := { sys := { currentEl := .el2, pstate := { el := .el2 } } }

theorem hcr_el2_write_mask :
    let m := nvStateForMask
    let r := readSysReg (writeSysReg m .hcrEl2 0xFFFFFFFFFFFFFFFF) .hcrEl2
    r = hcrEl2ValidMask ∧
    (hcrEl2ValidMask &&& hcrNvBit) != 0 ∧
    (hcrEl2ValidMask &&& hcrNv1Bit) != 0 ∧
    (hcrEl2ValidMask &&& hcrNv2Bit) != 0 ∧
    (hcrEl2ValidMask &&& hcrDctBit) != 0 ∧
    (hcrEl2ValidMask &&& ((1 : UInt64) <<< 48)) == 0 ∧
    let w := writeSysReg m .hcrEl2
      (hcrNvBit ||| hcrNv2Bit ||| hcrDctBit ||| ((1 : UInt64) <<< 48))
    w.sys.hcrEl2 = (hcrNvBit ||| hcrNv2Bit ||| hcrDctBit) := by
  decide +kernel

