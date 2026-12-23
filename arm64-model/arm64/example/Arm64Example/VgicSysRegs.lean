-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! GICv3/v4 virtual interface identification, maintenance/EOI/empty status,
    and active-priority registers:
      ICH_VTR_EL2, ICH_MISR_EL2, ICH_EISR_EL2, ICH_ELRSR_EL2,
      ICH_AP0R0-3_EL2, ICH_AP1R0-3_EL2. -/

def vgicMiscRegs : List (SysRegId × UInt32) :=
  [ (.ichVtrEl2, 0xD53CCB20)
  , (.ichMisrEl2, 0xD53CCB40)
  , (.ichEisrEl2, 0xD53CCB60)
  , (.ichElrsrEl2, 0xD53CCBA0)
  , (.ichAp0r0El2, 0xD53CC800)
  , (.ichAp0r1El2, 0xD53CC820)
  , (.ichAp0r2El2, 0xD53CC840)
  , (.ichAp0r3El2, 0xD53CC860)
  , (.ichAp1r0El2, 0xD53CC900)
  , (.ichAp1r1El2, 0xD53CC920)
  , (.ichAp1r2El2, 0xD53CC940)
  , (.ichAp1r3El2, 0xD53CC960)
  ]

theorem vgic_misc_sysreg_encodings :
    vgicMiscRegs.all (fun p =>
      decide (encode (.mrs (x 0) p.1) = p.2) &&
      decide (encode (.msr p.1 (x 0)) = (p.2 &&& 0xFFDFFFFF)) &&
      decide (decode? p.2 = some (.mrs (x 0) p.1)) &&
      decide (decode? (p.2 &&& 0xFFDFFFFF) = some (.msr p.1 (x 0)))) = true := by
  native_decide

theorem vgic_misc_sysreg_class :
    vgicMiscRegs.all (fun p => decide (sysRegClass p.1 = .el2)) = true := by
  native_decide

theorem vgic_vtr_fields :
    ichVtrListRegs = 15 ∧ ichVtrPriBits = 4 ∧ ichVtrPreBits = 4 ∧
    ichVtrIdBits = 1 ∧ ichVtrValue = 0x2220000F ∧
    readSysReg ({} : MachineState) .ichVtrEl2 = 0x2220000F ∧
    (ichVtrValue &&& 0x1F) = 15 ∧
    ((ichVtrValue >>> 19) &&& 7) = 4 ∧
    ((ichVtrValue >>> 23) &&& 7) = 4 ∧
    ((ichVtrValue >>> 29) &&& 7) = 1 := by
  native_decide

theorem vgic_readonly_status_write_noop :
    let m0 : MachineState := {}
    let m1 := writeSysReg m0 .ichVtrEl2 0x1234
    let m2 := writeSysReg m1 .ichMisrEl2 0xFFFF
    let m3 := writeSysReg m2 .ichEisrEl2 0xFFFF
    let m4 := writeSysReg m3 .ichElrsrEl2 0
    readSysReg m4 .ichVtrEl2 = ichVtrValue ∧
    readSysReg m4 .ichMisrEl2 = 0 ∧
    readSysReg m4 .ichEisrEl2 = 0 ∧
    readSysReg m4 .ichElrsrEl2 = 0xFFFF := by
  native_decide

theorem vgic_ap_roundtrip :
    let m0 : MachineState := {}
    let m1 := writeSysReg m0 .ichAp0r0El2 0x11223344
    let m2 := writeSysReg m1 .ichAp0r1El2 0x55667788
    let m3 := writeSysReg m2 .ichAp0r2El2 0x99AABBCC
    let m4 := writeSysReg m3 .ichAp0r3El2 0xDDEEFF00
    let m5 := writeSysReg m4 .ichAp1r0El2 0x01020304
    let m6 := writeSysReg m5 .ichAp1r1El2 0x05060708
    let m7 := writeSysReg m6 .ichAp1r2El2 0x090A0B0C
    let m8 := writeSysReg m7 .ichAp1r3El2 0x0D0E0F10
    let m9 := writeSysReg m8 .ichAp0r0El2 0xFFFFFFFF12345678
    readSysReg m8 .ichAp0r0El2 = 0x11223344 ∧
    readSysReg m8 .ichAp0r1El2 = 0x55667788 ∧
    readSysReg m8 .ichAp0r2El2 = 0x99AABBCC ∧
    readSysReg m8 .ichAp0r3El2 = 0xDDEEFF00 ∧
    readSysReg m8 .ichAp1r0El2 = 0x01020304 ∧
    readSysReg m8 .ichAp1r1El2 = 0x05060708 ∧
    readSysReg m8 .ichAp1r2El2 = 0x090A0B0C ∧
    readSysReg m8 .ichAp1r3El2 = 0x0D0E0F10 ∧
    readSysReg m9 .ichAp0r0El2 = 0x12345678 ∧
    readSysReg m9 .ichAp1r0El2 = 0x01020304 := by
  native_decide

theorem vgic_eisr_elrsr_status :
    let g0 : GicState := {}
    let lrPending : VgicListReg :=
      { vintid := 42, priority := 0x80, state := lrStatePendingBit }
    let lrActive : VgicListReg :=
      { vintid := 43, priority := 0x40, state := lrStateActiveBit }
    let lrEoi : VgicListReg :=
      { vintid := 44, pintid := 0x1FF, priority := 0x20, hw := true,
        eoi := true, state := lrStateActiveBit }
    let g1 := g0.setIchLr 0 (vgicListRegToRaw lrPending)
    let g2 := g1.setIchLr 2 (vgicListRegToRaw lrActive)
    let g3 := g2.setIchLr 5 (vgicListRegToRaw lrEoi)
    let m0 : MachineState := { gic := g0 }
    let m1 : MachineState := { gic := g1 }
    let m2 : MachineState := { gic := g2 }
    let m3 : MachineState := { gic := g3 }
    let lrRaw := vgicListRegToRaw lrEoi
    let lrBack := vgicListRegOfRaw lrRaw
    (readSysReg m0 .ichElrsrEl2 = 0xFFFF) ∧
    (readSysReg m0 .ichEisrEl2 = 0) ∧
    (readSysReg m1 .ichElrsrEl2 = 0xFFFE) ∧
    (readSysReg m2 .ichElrsrEl2 = 0xFFFA) ∧
    (readSysReg m3 .ichEisrEl2 = 0x20) ∧
    (readSysReg m3 .ichElrsrEl2 = 0xFFDA) ∧
    (lrRaw &&& ((1 : UInt64) <<< 41)) = ((1 : UInt64) <<< 41) ∧
    lrBack.eoi = true ∧ lrBack.pintid = 0x1FF ∧
    lrBack.vintid = 44 ∧ lrBack.hw = true ∧
    (({ gic := g3 } : MachineState).gic.getIchLr 5 &&& ((1 : UInt64) <<< 41)) =
      ((1 : UInt64) <<< 41) := by
  native_decide

theorem vgic_misr_status_bits :
    let g := ({} : GicState).injectListIrq 0 42
    let (_, g1) := g.guestAcknowledge
    let gEoi := g1.afterGuestEoi (ichHcrEnBit ||| ichHcrUieBit) 42
    let gLr := g1.afterGuestEoi (ichHcrEnBit ||| ichHcrLrEnpieBit) 42
    let gNp := g1.afterGuestEoi (ichHcrEnBit ||| ichHcrNpieBit) 42
    let gAll := g1.afterGuestEoi
      (ichHcrEnBit ||| ichHcrUieBit ||| ichHcrLrEnpieBit ||| ichHcrNpieBit) 42
    let gNone := g1.afterGuestEoi ichHcrEnBit 42
    gEoi.maintenancePending = true ∧
    gEoi.maintenanceMisr = ichMisrEoiBit ∧
    gLr.maintenanceMisr = ichMisrLrEnpBit ∧
    gNp.maintenanceMisr = ichMisrNpBit ∧
    gAll.maintenanceMisr =
      (ichMisrEoiBit ||| ichMisrLrEnpBit ||| ichMisrNpBit) ∧
    gNone.maintenanceMisr = 0 ∧
    gNone.maintenancePending = false ∧
    readSysReg { gic := gEoi } .ichMisrEl2 = 1 ∧
    readSysReg { gic := gAll } .ichMisrEl2 = 0xD ∧
    readSysReg { gic := gAll.clearMaintenance } .ichMisrEl2 = 0 ∧
    gAll.clearMaintenance.maintenancePending = false := by
  native_decide

def vgicMiscProgram : Memory :=
  let mem := Memory.zero.write32 0x1000 (encode (.msr .ichAp0r0El2 (x 1)))
  let mem := mem.write32 0x1004 (encode (.mrs (x 2) .ichAp0r0El2))
  let mem := mem.write32 0x1008 (encode (.msr .ichAp1r3El2 (x 1)))
  let mem := mem.write32 0x100C (encode (.mrs (x 3) .ichAp1r3El2))
  let mem := mem.write32 0x1010 (encode (.mrs (x 4) .ichVtrEl2))
  let mem := mem.write32 0x1014 (encode (.mrs (x 5) .ichElrsrEl2))
  let mem := mem.write32 0x1018 (encode (.mrs (x 6) .ichMisrEl2))
  let mem := mem.write32 0x101C (encode (.mrs (x 7) .ichEisrEl2))
  let mem := mem.write32 0x1020 (encode (.msr .ichLr0El2 (x 8)))
  let mem := mem.write32 0x1024 (encode (.mrs (x 9) .ichEisrEl2))
  let mem := mem.write32 0x1028 (encode (.msr .ichVtrEl2 (x 1)))
  mem.write32 0x102C (encode (.mrs (x 10) .ichVtrEl2))

def vgicMiscRun : Nat → MachineState → MachineState
  | 0, m => m
  | n + 1, m =>
      match stepSystemWithSysRegs m with
      | .running m' => vgicMiscRun n m'
      | _ => m

theorem vgic_misc_exec_roundtrip :
    let apValue : UInt64 := 0x1122334455667788
    let lrRaw := vgicListRegToRaw
      { vintid := 55, priority := 0x40, eoi := true, state := lrStatePendingBit }
    let m0 : MachineState :=
      { cpu := { pc := 0x1000, mem := vgicMiscProgram,
                 regs := (RegFile.zero.set (x 1) apValue).set (x 8) lrRaw }
        sys := { currentEl := .el2, pstate := { el := .el2 } } }
    let mf := vgicMiscRun 12 m0
    mf.cpu.getReg (x 2) = 0x55667788 ∧
    mf.cpu.getReg (x 3) = 0x55667788 ∧
    mf.cpu.getReg (x 4) = ichVtrValue ∧
    mf.cpu.getReg (x 5) = 0xFFFF ∧
    mf.cpu.getReg (x 6) = 0 ∧
    mf.cpu.getReg (x 7) = 0 ∧
    mf.cpu.getReg (x 9) = 1 ∧
    mf.cpu.getReg (x 10) = ichVtrValue ∧
    (mf.gic.listReg? 0).map (fun lr => lr.vintid) = some 55 ∧
    (mf.gic.listReg? 0).map (fun lr => lr.eoi) = some true ∧
    mf.cpu.pc = 0x1030 := by
  native_decide

theorem vgic_misc_el1_traps_to_el2 :
    let prog := Memory.zero.write32 0x2000 (encode (.mrs (x 0) .ichVtrEl2))
    let s0 : MachineState :=
      { cpu := { pc := 0x2000, mem := prog }
        sys := { currentEl := .el1, pstate := { el := .el1 },
                 vbarEl2 := 0x800000 } }
    let r :=
      match stepSystemWithSysRegs s0 with
      | .running m' => m'
      | _ => s0
    r.sys.currentEl = .el2 ∧
    r.cpu.pc = 0x800400 ∧
    r.sys.elrEl2 = 0x2004 ∧
    r.sys.esrEl2 = esrForSysRegTrap .ichVtrEl2 false (x 0) ∧
    r.sys.spsrEl2.el = .el1 := by
  native_decide
