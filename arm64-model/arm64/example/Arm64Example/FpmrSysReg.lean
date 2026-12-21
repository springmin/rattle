-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FPMR system-register access (S3_3_C4_C4_2) via MRS/MSR: encoding,
    EL0-EL3 EnFPM access controls, CPACR/CPTR FP access checks, writable-field
    mask and reset value. -/

theorem fpmr_mrs_msr_encoding :
    encode (.mrs (x 0) .fpmr) = 0xD53B4440 ∧
    encode (.mrs (x 5) .fpmr) = 0xD53B4445 ∧
    encode (.msr .fpmr (x 1)) = 0xD51B4441 ∧
    decode? 0xD53B4440 = some (.mrs (x 0) .fpmr) ∧
    decode? 0xD53B4445 = some (.mrs (x 5) .fpmr) ∧
    decode? 0xD51B4441 = some (.msr .fpmr (x 1)) ∧
    sysRegClass .fpmr = .el0 := by
  decide +kernel

def fpmrTrapState (el : ExceptionLevel) (scr hcrx s1 s2 cptr2 : UInt64)
    (hcr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000 }
    sys := { currentEl := el, pstate := { el := el, i := true },
             hcrEl2 := hcr, sctlrEl1 := s1, sctlrEl2 := s2,
             scrEl3 := scr, hcrxEl2 := hcrx, cptrEl2 := cptr2,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem fpmr_direct_trap_target_matrix :
    let okScr := scrHxenBit ||| scrEnfpmBit
    sysRegTrapTarget (fpmrTrapState .el3 0 0 0 0 0) .fpmr false =
      SysRegTrapTarget.none ∧
    sysRegTrapTarget (fpmrTrapState .el2 0 0 0 0 0) .fpmr true =
      SysRegTrapTarget.toEl3 ∧
    sysRegTrapTarget (fpmrTrapState .el2 scrEnfpmBit 0 0 0 0) .fpmr false =
      SysRegTrapTarget.none ∧
    sysRegTrapTarget (fpmrTrapState .el1 scrEnfpmBit 0 0 0 0) .fpmr false =
      SysRegTrapTarget.toEl2 ∧
    sysRegTrapTarget (fpmrTrapState .el1 okScr hcrxEnfpmBit 0 0 0) .fpmr false =
      SysRegTrapTarget.none ∧
    sysRegTrapTarget (fpmrTrapState .el1 scrHxenBit hcrxEnfpmBit 0 0 0)
      .fpmr true = SysRegTrapTarget.toEl3 ∧
    sysRegTrapTarget (fpmrTrapState .el1 okScr 0 0 0 0) .fpmr false =
      SysRegTrapTarget.toEl2 := by
  decide +kernel

theorem fpmr_direct_trap_target_el0 :
    let okScr := scrHxenBit ||| scrEnfpmBit
    let hostHcr := hcrE2hBit ||| hcrTgeBit
    sysRegTrapTarget (fpmrTrapState .el0 okScr hcrxEnfpmBit 0 0 0) .fpmr false =
      SysRegTrapTarget.toEl1 ∧
    sysRegTrapTarget (fpmrTrapState .el0 okScr hcrxEnfpmBit sctlrEnfpmBit 0 0)
      .fpmr false = SysRegTrapTarget.none ∧
    sysRegTrapTarget (fpmrTrapState .el0 okScr 0 sctlrEnfpmBit 0 0)
      .fpmr false = SysRegTrapTarget.toEl2 ∧
    sysRegTrapTarget (fpmrTrapState .el0 okScr hcrxEnfpmBit 0 0 0
      hostHcr) .fpmr false = SysRegTrapTarget.toEl2 ∧
    sysRegTrapTarget (fpmrTrapState .el0 0 hcrxEnfpmBit 0 sctlrEnfpmBit 0
      hostHcr) .fpmr false = SysRegTrapTarget.toEl3 ∧
    sysRegTrapTarget (fpmrTrapState .el0 scrEnfpmBit 0 0 sctlrEnfpmBit 0
      hostHcr) .fpmr false = SysRegTrapTarget.none := by
  decide +kernel

def fpmrZVec (bits : Nat) (vals : List UInt64) : ZReg :=
  let rec go : Nat → List UInt64 → ZReg → ZReg
    | _, [], acc => acc
    | i, v :: vs, acc => go (i + 1) vs (acc.setLane bits i v)
  go 0 vals ZReg.zero

def fpmrRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def fpmrProgState (el : ExceptionLevel) (w : UInt32) (x1 : UInt64)
    (scr hcrx s1 s2 cpacr cptr2 cptr3 hcr : UInt64)
    (fpmr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) x1
             mem := Memory.zero.write32 0x2000 w
             fpmr := fpmr }
    sys := { currentEl := el, pstate := { el := el, i := true },
             cpacrEl1 := cpacr, cptrEl2 := cptr2, cptrEl3 := cptr3,
             sctlrEl1 := s1, sctlrEl2 := s2, scrEl3 := scr, hcrxEl2 := hcrx,
             hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem fpmr_reset_mask_and_el3_access :
    let mrsX0 := encode (.mrs (x 0) .fpmr)
    let msrX1 := encode (.msr .fpmr (x 1))
    let resetR := fpmrRun (fpmrProgState .el3 mrsX0 0 0 0 0 0 0 0 0 0)
    let writeR := fpmrRun (fpmrProgState .el3 msrX1 0xFFFFFFFFFFFFFFFF
      0 0 0 0 0 0 0 0)
    let readR := fpmrRun (fpmrProgState .el3 mrsX0 0 0 0 0 0 0 0 0 0
      (fpmr := 0x3FFF7FC1FF))
    resetR.cpu.getReg (x 0) = 0 ∧
    resetR.cpu.pc = 0x2004 ∧
    writeR.cpu.fpmr = 0x3FFF7FC1FF ∧
    writeR.cpu.pc = 0x2004 ∧
    readR.cpu.getReg (x 0) = 0x3FFF7FC1FF ∧
    readR.cpu.pc = 0x2004 := by
  native_decide

theorem fpmr_el1_el2_access_controls :
    let mrsX0 := encode (.mrs (x 0) .fpmr)
    let msrX1 := encode (.msr .fpmr (x 1))
    let okScr := scrHxenBit ||| scrEnfpmBit
    let allowEl1 := fpmrRun (fpmrProgState .el1 msrX1 0x3FFF7FC1FF
      okScr hcrxEnfpmBit 0 0 0x03330000 0 0x1100 0)
    let readEl1 := fpmrRun (fpmrProgState .el1 mrsX0 0
      okScr hcrxEnfpmBit 0 0 0x03330000 0 0x1100 0 0x3FFF7FC1FF)
    let noScrTrap := fpmrRun (fpmrProgState .el1 mrsX0 0
      scrHxenBit hcrxEnfpmBit 0 0 0x03330000 0 0x1100 0)
    let noHcrxTrap := fpmrRun (fpmrProgState .el1 mrsX0 0
      scrEnfpmBit 0 0 0 0x03330000 0 0x1100 0)
    let fpTrapEl1 := fpmrRun (fpmrProgState .el1 mrsX0 0
      okScr hcrxEnfpmBit 0 0 0 0 0x1100 0)
    let allowEl2 := fpmrRun (fpmrProgState .el2 msrX1 0xFFFFFFFFFFFFFFFF
      scrEnfpmBit 0 0 0 0 0 0x1100 0)
    let trapEl3 := fpmrRun (fpmrProgState .el2 mrsX0 0
      0 0 0 0 0 0 0x1100 0)
    allowEl1.cpu.fpmr = 0x3FFF7FC1FF ∧ allowEl1.cpu.pc = 0x2004 ∧
    readEl1.cpu.getReg (x 0) = 0x3FFF7FC1FF ∧ readEl1.cpu.pc = 0x2004 ∧
    noScrTrap.sys.currentEl = .el3 ∧ noScrTrap.cpu.pc = 0x600400 ∧
    noScrTrap.sys.esrEl3 = esrForSysRegTrap .fpmr false (x 0) ∧
    noHcrxTrap.sys.currentEl = .el2 ∧ noHcrxTrap.cpu.pc = 0x800400 ∧
    noHcrxTrap.sys.esrEl2 = esrForSysRegTrap .fpmr false (x 0) ∧
    fpTrapEl1.sys.currentEl = .el1 ∧
    fpTrapEl1.sys.esrEl1 = esrForFpAccessTrap ∧
    allowEl2.cpu.fpmr = 0x3FFF7FC1FF ∧ allowEl2.cpu.pc = 0x2004 ∧
    trapEl3.sys.currentEl = .el3 ∧ trapEl3.cpu.pc = 0x600400 ∧
    trapEl3.sys.esrEl3 = esrForSysRegTrap .fpmr false (x 0) := by
  native_decide

theorem fpmr_el0_access_controls :
    let mrsX0 := encode (.mrs (x 0) .fpmr)
    let msrX1 := encode (.msr .fpmr (x 1))
    let okScr := scrHxenBit ||| scrEnfpmBit
    let hostHcr := hcrE2hBit ||| hcrTgeBit
    let nonhostTrap := fpmrRun (fpmrProgState .el0 mrsX0 0
      okScr hcrxEnfpmBit 0 0 0x03330000 0 0x1100 0)
    let nonhostAllow := fpmrRun (fpmrProgState .el0 msrX1 0xFFFFFFFFFFFFFFFF
      okScr hcrxEnfpmBit sctlrEnfpmBit 0 0x03330000 0 0x1100 0)
    let nonhostFpTrap := fpmrRun (fpmrProgState .el0 mrsX0 0
      okScr hcrxEnfpmBit sctlrEnfpmBit 0 0 0 0x1100 0)
    let hostTrap := fpmrRun (fpmrProgState .el0 mrsX0 0
      okScr hcrxEnfpmBit 0 0 0x03330000 0x03330000 0x1100 hostHcr)
    let hostAllow := fpmrRun (fpmrProgState .el0 mrsX0 0
      okScr hcrxEnfpmBit 0 sctlrEnfpmBit 0x03330000 0x03330000 0x1100 hostHcr
      0x3FFF7FC1FF)
    nonhostTrap.sys.currentEl = .el1 ∧ nonhostTrap.cpu.pc = 0x400400 ∧
    nonhostTrap.sys.esrEl1 = esrForSysRegTrap .fpmr false (x 0) ∧
    nonhostAllow.cpu.fpmr = 0x3FFF7FC1FF ∧ nonhostAllow.cpu.pc = 0x2004 ∧
    nonhostFpTrap.sys.currentEl = .el1 ∧
    nonhostFpTrap.sys.esrEl1 = esrForFpAccessTrap ∧
    hostTrap.sys.currentEl = .el2 ∧ hostTrap.cpu.pc = 0x800400 ∧
    hostTrap.sys.esrEl2 = esrForSysRegTrap .fpmr false (x 0) ∧
    hostAllow.cpu.getReg (x 0) = 0x3FFF7FC1FF ∧
    hostAllow.cpu.pc = 0x2004 := by
  native_decide

def fpmrFp8ProgramState : MachineState :=
  let msr := encode (.msr .fpmr (x 1))
  let f8m := encode (.vFp (.misc (.smeZtOp
    (.fp8Mop4 16 1 1 (x 0) (x 16) 0))))
  let z0 := fpmrZVec 16 [0x403C, 0, 0, 0, 0, 0, 0, 0]
  let z16 := fpmrZVec 16 [0x3C3C, 0, 0, 0, 0, 0, 0, 0]
  { cpu := { pc := 0x2000
             regs := RegFile.zero.set (x 1) 1
             mem := (Memory.zero.write32 0x2000 msr).write32 0x2004 f8m
             sve := { vl := 128, z := fun r =>
               if r.val == 0 then z0 else if r.val == 16 then z16
               else ZReg.zero }
             sme := { sm := true, zaActive := true } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := 0x03330000, cptrEl3 := 0x1100,
             smcrEl1 := smcrEzt0Bit ||| smcrFa64Bit ||| 15,
             scrEl3 := scrHxenBit ||| scrEnfpmBit, hcrxEl2 := hcrxEnfpmBit,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem fpmr_msr_controls_fp8_mop4 :
    let s1 := fpmrRun fpmrFp8ProgramState
    let s2 := fpmrRun s1
    s1.cpu.fpmr = 1 ∧ s1.cpu.pc = 0x2004 ∧
    s2.cpu.pc = 0x2008 ∧
    smeGetTileElemE s2.cpu.sme 16 0 0 0 = 0x4300 := by
  native_decide
