-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Physical GICv3 SGI generation system registers:
    ICC_SGI0R_EL1, ICC_SGI1R_EL1 and ICC_ASGI1R_EL1. -/

def gicSgiRegs : List (SysRegId × UInt32) :=
  [ (.iccSgi0rEl1, 0xD538CBE0)
  , (.iccSgi1rEl1, 0xD538CBA0)
  , (.iccAsgi1rEl1, 0xD538CBC0)
  ]

theorem gic_sgi_sysreg_encodings :
    gicSgiRegs.all (fun p =>
      decide (encode (.mrs (x 0) p.1) = p.2) &&
      decide (encode (.msr p.1 (x 0)) = (p.2 &&& 0xFFDFFFFF)) &&
      decide (decode? p.2 = some (.mrs (x 0) p.1)) &&
      decide (decode? (p.2 &&& 0xFFDFFFFF) = some (.msr p.1 (x 0)))) = true := by
  native_decide

theorem gic_sgi_sysreg_class :
    gicSgiRegs.all (fun p => decide (sysRegClass p.1 = .el1)) = true := by
  native_decide

theorem gic_sgi_register_routing_and_group :
    let g0 : GicState := {}
    let g0On := g0.setGroup0Enabled true
    let v5 : UInt64 := (5 : UInt64) <<< 24 ||| (1 : UInt64)
    let mSgi1 := writeSysReg { gic := g0 } .iccSgi1rEl1 v5
    let mSgi0 := writeSysReg { gic := g0On } .iccSgi0rEl1
      ((7 : UInt64) <<< 24 ||| (1 : UInt64))
    let mAsgi := writeSysReg { gic := g0 } .iccAsgi1rEl1 v5
    let mMissTarget := writeSysReg { gic := g0 } .iccSgi1rEl1
      ((6 : UInt64) <<< 24 ||| (2 : UInt64))
    let mIrmMiss := writeSysReg
      { gic := { g0 with cpuMask := 2 } } .iccSgi1rEl1
      ((6 : UInt64) <<< 24 ||| ((1 : UInt64) <<< 40))
    let mIrmHit := writeSysReg { gic := g0 } .iccSgi1rEl1
      ((6 : UInt64) <<< 24 ||| ((1 : UInt64) <<< 40))
    let mAffMiss := writeSysReg { gic := g0 } .iccSgi1rEl1
      ((5 : UInt64) <<< 24 ||| (1 : UInt64) ||| ((1 : UInt64) <<< 16))
    let gCpu1 : GicState := { g0 with currentCpu := 1 }
    let mCpu1Hit := writeSysReg { gic := gCpu1 } .iccSgi1rEl1
      ((8 : UInt64) <<< 24 ||| (2 : UInt64))
    let mCpu1Miss := writeSysReg { gic := gCpu1 } .iccSgi1rEl1
      ((8 : UInt64) <<< 24 ||| (1 : UInt64))
    mSgi1.gic.pending = gicBit 5 ∧
    mSgi1.gic.pendingIrq? = some 5 ∧
    mSgi1.gic.pendingFiq? = none ∧
    (mSgi1.gic.group1 &&& gicBit 5) != 0 ∧
    mSgi0.gic.pending = gicBit 7 ∧
    mSgi0.gic.pendingFiq? = some 7 ∧
    mSgi0.gic.pendingIrq? = none ∧
    (mSgi0.gic.group1 &&& gicBit 7) = 0 ∧
    mAsgi.gic.pending = gicBit 5 ∧
    mAsgi.gic.pendingIrq? = some 5 ∧
    mMissTarget.gic.pending = 0 ∧
    mIrmMiss.gic.pending = 0 ∧
    mIrmHit.gic.pending = gicBit 6 ∧
    mAffMiss.gic.pending = 0 ∧
    mCpu1Hit.gic.pending = gicBit 8 ∧
    mCpu1Miss.gic.pending = 0 ∧
    readSysReg mSgi1 .iccSgi0rEl1 = 0 ∧
    readSysReg mSgi1 .iccSgi1rEl1 = 0 ∧
    readSysReg mSgi1 .iccAsgi1rEl1 = 0 := by
  native_decide

def gicSgiProgram : Memory :=
  let mem := Memory.zero.write32 0x1000 (encode (.msr .iccSgi1rEl1 (x 1)))
  let mem := mem.write32 0x1004 (encode (.mrs (x 2) .iccIar1El1))
  let mem := mem.write32 0x1008 (encode (.msr .iccEoir1El1 (x 2)))
  let mem := mem.write32 0x100C (encode (.msr .iccSgi0rEl1 (x 3)))
  let mem := mem.write32 0x1010 (encode (.mrs (x 4) .iccIar0El1))
  let mem := mem.write32 0x1014 (encode (.msr .iccEoir0El1 (x 4)))
  let mem := mem.write32 0x1018 (encode (.msr .iccAsgi1rEl1 (x 5)))
  let mem := mem.write32 0x101C (encode (.mrs (x 6) .iccHppir1El1))
  mem.write32 0x1020 (encode (.mrs (x 7) .iccSgi1rEl1))

def gicSgiRun : Nat → MachineState → MachineState
  | 0, m => m
  | n + 1, m =>
      match stepSystemWithSysRegs m with
      | .running m' => gicSgiRun n m'
      | _ => m

theorem gic_sgi_execution_roundtrip :
    let m0 : MachineState :=
      { cpu := { pc := 0x1000, mem := gicSgiProgram
                 regs := ((RegFile.zero.set (x 1) 0x05000001).set (x 3) 0x07000001).set (x 5) 0x09000001 }
        sys := { currentEl := .el1,
                 pstate := { el := .el1, i := true, f := true } }
        gic := ({} : GicState).setGroup0Enabled true }
    let mf := gicSgiRun 9 m0
    mf.cpu.getReg (x 2) = 5 ∧
    mf.cpu.getReg (x 4) = 7 ∧
    mf.cpu.getReg (x 6) = 9 ∧
    mf.cpu.getReg (x 7) = 0 ∧
    mf.cpu.pc = 0x1024 ∧
    mf.gic.active = 0 ∧
    mf.gic.pending = gicBit 9 ∧
    (mf.gic.group1 &&& gicBit 9) != 0 ∧
    mf.gic.pendingGroup1Irq? = some 9 ∧
    mf.gic.pendingFiq? = none := by
  native_decide
