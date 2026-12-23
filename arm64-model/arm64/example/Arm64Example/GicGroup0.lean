-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Physical GICv3 CPU interface Group 0 and active-priority registers:
    ICC_IAR0_EL1, ICC_EOIR0_EL1, ICC_HPPIR0_EL1, ICC_BPR0_EL1,
    ICC_IGRPEN0_EL1, ICC_AP0R0-3_EL1 and ICC_AP1R0-3_EL1. -/

def gicG0Regs : List (SysRegId × UInt32) :=
  [ (.iccIar0El1, 0xD538C800)
  , (.iccEoir0El1, 0xD538C820)
  , (.iccHppir0El1, 0xD538C840)
  , (.iccBpr0El1, 0xD538C860)
  , (.iccAp0r0El1, 0xD538C880)
  , (.iccAp0r1El1, 0xD538C8A0)
  , (.iccAp0r2El1, 0xD538C8C0)
  , (.iccAp0r3El1, 0xD538C8E0)
  , (.iccAp1r0El1, 0xD538C900)
  , (.iccAp1r1El1, 0xD538C920)
  , (.iccAp1r2El1, 0xD538C940)
  , (.iccAp1r3El1, 0xD538C960)
  , (.iccIgrpen0El1, 0xD538CCC0)
  ]

theorem gic_g0_sysreg_encodings :
    gicG0Regs.all (fun p =>
      decide (encode (.mrs (x 0) p.1) = p.2) &&
      decide (encode (.msr p.1 (x 0)) = (p.2 &&& 0xFFDFFFFF)) &&
      decide (decode? p.2 = some (.mrs (x 0) p.1)) &&
      decide (decode? (p.2 &&& 0xFFDFFFFF) = some (.msr p.1 (x 0)))) = true := by
  native_decide

theorem gic_g0_sysreg_class :
    gicG0Regs.all (fun p => decide (sysRegClass p.1 = .el1)) = true := by
  native_decide

theorem gic_g0_control_and_ap_roundtrip :
    let m0 : MachineState := {}
    let m1 := writeSysReg m0 .iccBpr0El1 5
    let m2 := writeSysReg m1 .iccIgrpen0El1 0
    let m3 := writeSysReg m2 .iccAp0r0El1 0x11223344
    let m4 := writeSysReg m3 .iccAp0r1El1 0x55667788
    let m5 := writeSysReg m4 .iccAp0r2El1 0x99AABBCC
    let m6 := writeSysReg m5 .iccAp0r3El1 0xDDEEFF00
    let m7 := writeSysReg m6 .iccAp1r0El1 0x01020304
    let m8 := writeSysReg m7 .iccAp1r1El1 0x05060708
    let m9 := writeSysReg m8 .iccAp1r2El1 0x090A0B0C
    let m10 := writeSysReg m9 .iccAp1r3El1 0x0D0E0F10
    let m11 := writeSysReg m10 .iccAp0r0El1 0xFFFFFFFF12345678
    ({} : GicState).iccBpr0El1 = 0 ∧
    ({} : GicState).iccIgrpen0El1 = 1 ∧
    readSysReg m2 .iccBpr0El1 = 5 ∧
    readSysReg m2 .iccIgrpen0El1 = 0 ∧
    readSysReg m10 .iccAp0r0El1 = 0x11223344 ∧
    readSysReg m10 .iccAp0r1El1 = 0x55667788 ∧
    readSysReg m10 .iccAp0r2El1 = 0x99AABBCC ∧
    readSysReg m10 .iccAp0r3El1 = 0xDDEEFF00 ∧
    readSysReg m10 .iccAp1r0El1 = 0x01020304 ∧
    readSysReg m10 .iccAp1r1El1 = 0x05060708 ∧
    readSysReg m10 .iccAp1r2El1 = 0x090A0B0C ∧
    readSysReg m10 .iccAp1r3El1 = 0x0D0E0F10 ∧
    readSysReg m11 .iccAp0r0El1 = 0x12345678 ∧
    readSysReg m11 .iccAp1r0El1 = 0x01020304 := by
  native_decide

def gicG0Pending : GicState :=
  let g1 := ({} : GicState).setGroup 7 false
  g1.setGroup0Enabled true |>.raiseIrq 7

theorem gic_g0_igrpen0_and_hppir0 :
    let g := gicG0Pending
    let m := { gic := g }
    let gOff := writeSysReg m .iccIgrpen0El1 0
    g.pendingFiq? = some 7 ∧
    g.pendingGroup0Irq? = some 7 ∧
    g.pendingIrq? = none ∧
    readSysReg m .iccHppir0El1 = 7 ∧
    gOff.gic.pendingFiq? = none ∧
    gOff.gic.pendingGroup0Irq? = none ∧
    gOff.gic.pending = gicBit 7 ∧
    gOff.gic.iccIgrpen0El1 = 0 ∧
    readSysReg gOff .iccHppir0El1 = 1023 := by
  native_decide

def gicG0Program : Memory :=
  let mem := Memory.zero.write32 0x1000 (encode (.mrs (x 0) .iccHppir0El1))
  let mem := mem.write32 0x1004 (encode (.mrs (x 1) .iccIar0El1))
  let mem := mem.write32 0x1008 (encode (.mrs (x 2) .iccIar0El1))
  let mem := mem.write32 0x100C (encode (.msr .iccEoir0El1 (x 1)))
  let mem := mem.write32 0x1010 (encode (.mrs (x 3) .iccHppir0El1))
  let mem := mem.write32 0x1014 (encode (.movz (x 4) 3 0))
  let mem := mem.write32 0x1018 (encode (.msr .iccBpr0El1 (x 4)))
  let mem := mem.write32 0x101C (encode (.mrs (x 5) .iccBpr0El1))
  let mem := mem.write32 0x1020 (encode (.movz (x 6) 0 0))
  let mem := mem.write32 0x1024 (encode (.msr .iccIgrpen0El1 (x 6)))
  let mem := mem.write32 0x1028 (encode (.mrs (x 7) .iccIgrpen0El1))
  let mem := mem.write32 0x102C (encode (.movz (x 8) 0x1234 0))
  let mem := mem.write32 0x1030 (encode (.msr .iccAp0r0El1 (x 8)))
  mem.write32 0x1034 (encode (.mrs (x 9) .iccAp0r0El1))

def gicG0Run : Nat → MachineState → MachineState
  | 0, m => m
  | n + 1, m =>
      match stepSystemWithSysRegs m with
      | .running m' => gicG0Run n m'
      | _ => m

theorem gic_g0_iar0_eoir0_hppir0_execution :
    let m0 : MachineState :=
      { cpu := { pc := 0x1000, mem := gicG0Program }
        sys := { currentEl := .el1, pstate := { el := .el1, i := true, f := true } }
        gic := gicG0Pending }
    let mf := gicG0Run 14 m0
    mf.cpu.getReg (x 0) = 7 ∧
    mf.cpu.getReg (x 1) = 7 ∧
    mf.cpu.getReg (x 2) = 1023 ∧
    mf.cpu.getReg (x 3) = 1023 ∧
    mf.cpu.getReg (x 5) = 3 ∧
    mf.cpu.getReg (x 7) = 0 ∧
    mf.cpu.getReg (x 9) = 0x1234 ∧
    mf.cpu.pc = 0x1038 ∧
    mf.gic.active = 0 ∧
    mf.gic.pending = 0 ∧
    mf.gic.iccBpr0El1 = 3 ∧
    mf.gic.iccIgrpen0El1 = 0 ∧
    mf.gic.iccAp.ap0r0 = 0x1234 := by
  native_decide

theorem gic_g0_el0_traps_to_el1 :
    let prog := Memory.zero.write32 0x2000 (encode (.mrs (x 0) .iccIar0El1))
    let s0 : MachineState :=
      { cpu := { pc := 0x2000, mem := prog }
        sys := { currentEl := .el0, pstate := { el := .el0 },
                 vbarEl1 := 0x400000 } }
    let r :=
      match stepSystemWithSysRegs s0 with
      | .running m' => m'
      | _ => s0
    r.sys.currentEl = .el1 ∧
    r.cpu.pc = 0x400400 ∧
    r.sys.elrEl1 = 0x2004 ∧
    r.sys.esrEl1 = esrForSysRegTrap .iccIar0El1 false (x 0) ∧
    r.sys.spsrEl1.el = .el0 := by
  native_decide
