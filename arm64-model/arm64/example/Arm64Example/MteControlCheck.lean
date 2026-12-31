-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

abbrev mteCtrlSys (el : ExceptionLevel) (scr hcr sctlr1 sctlr2 sctlr3 : UInt64) :
    MachineState :=
  { sys := { currentEl := el, pstate := { el := el, i := true },
             vbarEl1 := 0x400000, scrEl3 := scr, hcrEl2 := hcr,
             sctlrEl1 := sctlr1, sctlrEl2 := sctlr2, sctlrEl3 := sctlr3 } }

theorem mte_control_registers :
    encode (.mrs (x 0) .gcrEl1) = 0xD53810C0 ∧
    encode (.msr .gcrEl1 (x 1)) = 0xD51810C1 ∧
    encode (.mrs (x 0) .rgsrEl1) = 0xD53810A0 ∧
    decode? 0xD53810C0 = some (.mrs (x 0) .gcrEl1) ∧
    decode? 0xD51810C1 = some (.msr .gcrEl1 (x 1)) ∧
    decode? 0xD53810A0 = some (.mrs (x 0) .rgsrEl1) ∧
    readSysReg ({} : MachineState) .gcrEl1 = 0x1FFFF ∧
    readSysReg (writeSysReg ({} : MachineState) .gcrEl1 0xFFFFFFFF) .gcrEl1 =
      0x1FFFF ∧
    readSysReg (writeSysReg ({} : MachineState) .rgsrEl1 0xFFFFFFFF) .rgsrEl1 =
      0x00FFFF0F ∧
    (let m0 : MachineState :=
      { sys := { currentEl := .el0, pstate := { el := .el0 } } }
     sysRegTrapTarget m0 .gcrEl1 false = .toEl1) ∧
    (let m0 : MachineState :=
      { sys := { currentEl := .el0, pstate := { el := .el0 } } }
     sysRegTrapTarget m0 .rgsrEl1 true = .toEl1) ∧
    (let m1 : MachineState :=
      { sys := { currentEl := .el1, pstate := { el := .el1 },
                 scrEl3 := scrAtaBit, hcrEl2 := hcrAtaBit } }
     sysRegTrapTarget m1 .gcrEl1 false = .none) := by
  decide +kernel

theorem mte_control_enable_matrix :
    let scr := scrAtaBit
    let hcr := hcrAtaBit
    let ata := sctlrAtaBit
    let ata0 := sctlrAta0Bit
    mteEnabledAt (mteCtrlSys .el1 scr hcr ata 0 0) = true ∧
    mteEnabledAt (mteCtrlSys .el1 0 hcr ata 0 0) = false ∧
    mteEnabledAt (mteCtrlSys .el1 scr 0 ata 0 0) = false ∧
    mteEnabledAt (mteCtrlSys .el1 scr hcr 0 0 0) = false ∧
    mteEnabledAt (mteCtrlSys .el0 scr hcr ata0 0 0) = true ∧
    mteEnabledAt (mteCtrlSys .el0 scr hcr ata 0 0) = false ∧
    mteEnabledAt (mteCtrlSys .el0 scr (hcrE2hBit ||| hcrTgeBit) 0 ata0 0) =
      true ∧
    mteEnabledAt (mteCtrlSys .el0 scr (hcrE2hBit ||| hcrTgeBit) 0 0 0) =
      false ∧
    mteEnabledAt (mteCtrlSys .el0 0 (hcrE2hBit ||| hcrTgeBit) 0 ata0 0) =
      false ∧
    mteEnabledAt (mteCtrlSys .el2 scr 0 0 ata 0) = true ∧
    mteEnabledAt (mteCtrlSys .el2 0 0 0 ata 0) = false ∧
    mteEnabledAt (mteCtrlSys .el3 0 0 0 0 ata) = true ∧
    mteEnabledAt (mteCtrlSys .el3 0 0 0 0 0) = false := by
  decide +kernel

theorem mte_control_bits_msr_rw :
    (writeSysReg ({} : MachineState) .hcrEl2 hcrAtaBit).sys.hcrEl2 =
      hcrAtaBit ∧
    readSysReg (writeSysReg ({} : MachineState) .hcrEl2 hcrAtaBit) .hcrEl2 =
      hcrAtaBit ∧
    (hcrEl2ValidMask &&& hcrAtaBit) = hcrAtaBit ∧
    readSysReg (writeSysReg ({} : MachineState) .scrEl3 scrAtaBit) .scrEl3 =
      scrAtaBit ∧
    readSysReg (writeSysReg ({} : MachineState) .sctlrEl1 sctlrAtaBit)
      .sctlrEl1 = sctlrAtaBit ∧
    readSysReg (writeSysReg ({} : MachineState) .sctlrEl1 sctlrAta0Bit)
      .sctlrEl1 = sctlrAta0Bit ∧
    readSysReg (writeSysReg ({} : MachineState) .sctlrEl2 sctlrAtaBit)
      .sctlrEl2 = sctlrAtaBit ∧
    readSysReg (writeSysReg ({} : MachineState) .sctlrEl3 sctlrAtaBit)
      .sctlrEl3 = sctlrAtaBit ∧
    sysRegTrapTarget
      (mteCtrlSys .el0 scrAtaBit 0 0 0 0) .gcrEl1 true = .toEl1 ∧
    sysRegTrapTarget
      (mteCtrlSys .el2 scrAtaBit 0 0 0 0) .gcrEl1 false = .none ∧
    sysRegTrapTarget
      (mteCtrlSys .el3 0 0 0 0 0) .rgsrEl1 true = .none := by
  decide +kernel

abbrev mteCtrlBase (sctlr : UInt64) : MachineState :=
  { cpu := { pc := 0x2000
             mem := Memory.write32 Memory.zero 0x2000
               (encode (.ldr64 (x 0) (x 1) 0)) }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             vbarEl1 := 0x400000, scrEl3 := scrAtaBit,
             hcrEl2 := hcrAtaBit, sctlrEl1 := sctlr } }

abbrev mteCtrlProg (w : UInt32) (sctlr gcr rgsr : UInt64) : MachineState :=
  { cpu := { pc := 0x2000
             mem := Memory.write32 Memory.zero 0x2000 w
             regs := ((RegFile.zero.set (x 1) 0x0A00000000001234).set
               (x 4) 0x0B00000000002000).set (x 5) 0 }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             vbarEl1 := 0x400000, scrEl3 := scrAtaBit, hcrEl2 := hcrAtaBit,
             sctlrEl1 := sctlr, mte := { gcrEl1 := gcr, rgsrEl1 := rgsr } } }

theorem mte_tag_check_ldr_str_fault :
    let va : UInt64 := 0x0500000000001000
    let base := mteCtrlBase (sctlrAtaBit ||| sctlrTcfSyncMode)
    let mPass := { base with cpu :=
      (base.cpu.setReg (x 1) va).setMteTag va 5 }
    let mFail := { base with cpu :=
      (base.cpu.setReg (x 1) va).setMteTag va 4 }
    let mDisabled := mteCtrlBase 0
    let mDisabledFail := { mDisabled with cpu :=
      (mDisabled.cpu.setReg (x 1) va).setMteTag va 4 }
    let ldrFault := mteTagFaultBeforeExecution? mFail
    let baseStr := { base with cpu := { base.cpu with
      mem := Memory.write32 Memory.zero 0x2000
        (encode (.str64 (x 0) (x 1) 0)) } }
    let mFailStr := { baseStr with cpu :=
      (baseStr.cpu.setReg (x 1) va).setMteTag va 4 }
    let strFault := mteTagFaultBeforeExecution? mFailStr
    mteTagCheckPasses mPass va 8 = true ∧
    mteTagCheckPasses mFail va 8 = false ∧
    mteTagFaultBeforeExecution? mPass = none ∧
    mteTagFaultBeforeExecution? mDisabledFail = none ∧
    ldrFault.map (fun f =>
      (f.sys.esrEl1, f.sys.farEl1, f.cpu.pc)) =
      some (esrForTagCheckFault false, va, 0x400000) ∧
    strFault.map (fun f =>
      (f.sys.esrEl1, f.sys.farEl1, f.cpu.pc)) =
      some (esrForTagCheckFault true, va, 0x400000) := by
  native_decide

theorem mte_tag_check_system_and_mmu_paths :
    let va : UInt64 := 0x0500000000001000
    let base := mteCtrlBase (sctlrAtaBit ||| sctlrTcfSyncMode)
    let mFail := { base with cpu :=
      (base.cpu.setReg (x 1) va).setMteTag va 4 }
    let ms : MachineState := match stepSystem mFail with
      | .running m => m | _ => {}
    let mm : MachineState := match stepSystemMmu mFail with
      | .running m => m | _ => {}
    ms.sys.esrEl1 = esrForTagCheckFault false ∧
    ms.sys.farEl1 = va ∧ ms.cpu.pc = 0x400000 ∧
    ms.sys.currentEl = .el1 ∧
    mm.sys.esrEl1 = esrForTagCheckFault false ∧
    mm.sys.farEl1 = va ∧ mm.cpu.pc = 0x400000 ∧
    mm.sys.currentEl = .el1 := by
  native_decide

theorem mte_gcr_rgsr_msr_mrs_exec :
    let wMsr := encode (.msr .gcrEl1 (x 1))
    let wMrs := encode (.mrs (x 0) .gcrEl1)
    let mem := Memory.write32 (Memory.write32 Memory.zero 0x2000 wMsr)
      0x2004 wMrs
    let m0 : MachineState :=
      { cpu := { pc := 0x2000, mem := mem, regs :=
          (RegFile.zero).set (x 1) 0x12355678 }
        sys := { currentEl := .el1, pstate := { el := .el1, i := true },
                 scrEl3 := scrAtaBit, hcrEl2 := hcrAtaBit } }
    let m1 := match stepSystemWithSysRegs m0 with
      | .running m => m | _ => {}
    let m2 := match stepSystemWithSysRegs m1 with
      | .running m => m | _ => {}
    m1.sys.mte.gcrEl1 = 0x15678 ∧
    m1.cpu.pc = 0x2004 ∧
    m2.cpu.getReg (x 0) = 0x15678 ∧
    m2.cpu.pc = 0x2008 := by
  native_decide

theorem mte_gcr_el0_access_trap :
    let wMrs := encode (.mrs (x 0) .gcrEl1)
    let mem := Memory.write32 Memory.zero 0x2000 wMrs
    let m0 : MachineState :=
      { cpu := { pc := 0x2000, mem := mem }
        sys := { currentEl := .el0, pstate := { el := .el0, i := true },
                 vbarEl1 := 0x400000 } }
    let m : MachineState := match stepSystemWithSysRegs m0 with
      | .running m => m | _ => {}
    m.sys.currentEl = .el1 ∧
    m.sys.esrEl1 = esrForSysRegTrap .gcrEl1 false (x 0) ∧
    m.cpu.pc = 0x400400 := by
  native_decide

theorem mte_tag_check_esr_encoding :
    dataAbortEsr .tagCheck = 0x90000011 ∧
    dataAbortEsrTagCheck = 0x90000011 ∧
    dataAbortEsrTagCheckWrite false = 0x90000011 ∧
    dataAbortEsrTagCheckWrite true = 0x90000051 ∧
    esrForTagCheckFault false = 0x90000011 ∧
    esrForTagCheckFault true = 0x90000051 := by
  decide +kernel

theorem mte_tag_check_translation_fault_state :
    let va : UInt64 := 0x0500000000001000
    let f := translationFaultState (mteCtrlBase sctlrAtaBit) .tagCheck va
    f.sys.esrEl1 = 0x90000011 ∧
    f.sys.farEl1 = va ∧
    f.cpu.pc = 0x400000 ∧
    f.sys.currentEl = .el1 := by
  native_decide

theorem mte_system_addg_irg_gcr_rgsr :
    let wAddg := encode (.vFp (.misc (.smeZtOp
      (.mteAddSubG false 1 2 (x 0) (x 1)))))
    let wIrg := encode (.vFp (.misc (.smeZtOp
      (.mteIrg (x 3) (x 4) (x 5)))))
    let aOn : MachineState :=
      match stepSystemWithSysRegs (mteCtrlProg wAddg sctlrAtaBit 0x1000 0) with
      | .running m => m | _ => {}
    let aOff : MachineState :=
      match stepSystemWithSysRegs (mteCtrlProg wAddg 0 0x1000 0) with
      | .running m => m | _ => {}
    let iOn : MachineState :=
      match stepSystemWithSysRegs (mteCtrlProg wIrg sctlrAtaBit 0x2 0x00ABCD00) with
      | .running m => m | _ => {}
    let iOff : MachineState :=
      match stepSystemWithSysRegs (mteCtrlProg wIrg 0 0x2 0x00ABCD00) with
      | .running m => m | _ => {}
    aOn.cpu.getReg (x 0) = 0x0D00000000001244 ∧
    aOff.cpu.getReg (x 0) = 0x0000000000001244 ∧
    iOn.cpu.getReg (x 3) = 0x0200000000002000 ∧
    iOn.cpu.rgsrEl1Tag = 2 ∧
    iOn.sys.mte.rgsrEl1 = 0x00ABCD02 ∧
    iOff.cpu.getReg (x 3) = 0x0000000000002000 ∧
    iOff.sys.mte.rgsrEl1 = 0x00ABCD00 := by
  native_decide

theorem hcr_ata_mte_system_register_traps :
    let scr := scrAtaBit
    let el1Off := mteCtrlSys .el1 scr 0 0 0 0
    let el1On := mteCtrlSys .el1 scr hcrAtaBit 0 0 0
    let el1Host := mteCtrlSys .el1 scr (hcrE2hBit ||| hcrTgeBit) 0 0 0
    let el0 := mteCtrlSys .el0 scr 0 0 0 0
    let el2 := mteCtrlSys .el2 scr 0 0 0 0
    let el3 := mteCtrlSys .el3 scr 0 0 0 0
    let progRead (id : SysRegId) : Memory :=
      (Memory.zero.write32 0x2000 (encode (.mrs (x 0) id))).write32
        0x2004 (encode .nop)
    let progWrite (id : SysRegId) : Memory :=
      (Memory.zero.write32 0x2000 (encode (.msr id (x 1)))).write32
        0x2004 (encode .nop)
    let step (m : MachineState) : MachineState :=
      match stepSystemWithSysRegs m with | .running m' => m' | _ => {}
    let baseRead : MachineState :=
      { cpu := { pc := 0x2000, mem := progRead .gcrEl1 }
        sys := { currentEl := .el1, pstate := { el := .el1, i := true },
                 vbarEl1 := 0x400000, vbarEl2 := 0x800000,
                 scrEl3 := scr, hcrEl2 := 0, sctlrEl1 := sctlrAtaBit,
                 mte := { gcrEl1 := 0x1234 } } }
    let trapRead := step baseRead
    let allowRead := step
      { baseRead with sys := { baseRead.sys with hcrEl2 := hcrAtaBit } }
    let baseWrite : MachineState :=
      { cpu := { pc := 0x2000, mem := progWrite .gcrEl1,
                 regs := RegFile.zero.set (x 1) 0x4321 }
        sys := { currentEl := .el1, pstate := { el := .el1, i := true },
                 vbarEl1 := 0x400000, vbarEl2 := 0x800000,
                 scrEl3 := scr, hcrEl2 := 0, sctlrEl1 := sctlrAtaBit,
                 mte := { gcrEl1 := 0x1234 } } }
    let trapWrite := step baseWrite
    sysRegTrapTarget el1Off .gcrEl1 false = .toEl2 ∧
    sysRegTrapTarget el1Off .gcrEl1 true = .toEl2 ∧
    sysRegTrapTarget el1Off .rgsrEl1 false = .toEl2 ∧
    sysRegTrapTarget el1Off .rgsrEl1 true = .toEl2 ∧
    sysRegTrapTarget el1Off .tfsrEl1 false = .toEl2 ∧
    sysRegTrapTarget el1Off .tfsrEl1 true = .toEl2 ∧
    sysRegTrapTarget el1Off .tfsre0El1 false = .toEl2 ∧
    sysRegTrapTarget el1Off .tfsre0El1 true = .toEl2 ∧
    sysRegTrapTarget el1On .gcrEl1 false = .none ∧
    sysRegTrapTarget el1On .rgsrEl1 true = .none ∧
    sysRegTrapTarget el1On .tfsrEl1 false = .none ∧
    sysRegTrapTarget el1On .tfsre0El1 true = .none ∧
    sysRegTrapTarget el1Host .gcrEl1 false = .none ∧
    sysRegTrapTarget el1Host .tfsre0El1 true = .none ∧
    sysRegTrapTarget el0 .gcrEl1 false = .toEl1 ∧
    sysRegTrapTarget el2 .gcrEl1 false = .none ∧
    sysRegTrapTarget el3 .gcrEl1 false = .none ∧
    sysRegTrapTarget el1Off .tfsrEl2 false = .toEl2 ∧
    sysRegTrapTarget el1On .tfsrEl2 false = .toEl2 ∧
    trapRead.sys.currentEl = .el2 ∧
    trapRead.cpu.pc = 0x800400 ∧
    trapRead.sys.esrEl2 = esrForSysRegTrap .gcrEl1 false (x 0) ∧
    trapRead.cpu.getReg (x 0) = 0 ∧
    allowRead.sys.currentEl = .el1 ∧
    allowRead.cpu.pc = 0x2004 ∧
    allowRead.cpu.getReg (x 0) = 0x1234 ∧
    trapWrite.sys.currentEl = .el2 ∧
    trapWrite.cpu.pc = 0x800400 ∧
    trapWrite.sys.esrEl2 = esrForSysRegTrap .gcrEl1 true (x 1) ∧
    trapWrite.sys.mte.gcrEl1 = 0x1234 := by
  native_decide

theorem scr_ata_mte_system_register_traps :
    let scr := scrAtaBit
    let el1HcrOnly := mteCtrlSys .el1 scr 0 0 0 0
    let el1Allow := mteCtrlSys .el1 scr hcrAtaBit 0 0 0
    let el1ScrOff := mteCtrlSys .el1 0 hcrAtaBit 0 0 0
    let el2ScrOff := mteCtrlSys .el2 0 0 0 0 0
    let el2Allow := mteCtrlSys .el2 scr 0 0 0 0
    let el0ScrOff := mteCtrlSys .el0 0 0 0 0 0
    let el3ScrOff := mteCtrlSys .el3 0 0 0 0 0
    let prog (instr : Instr) : Memory :=
      (Memory.zero.write32 0x2000 (encode instr)).write32
        0x2004 (encode .nop)
    let step (m : MachineState) : MachineState :=
      match stepSystemWithSysRegs m with | .running m' => m' | _ => {}
    let el1ScrTrap := step
      { cpu := { pc := 0x2000, mem := prog (.mrs (x 0) .gcrEl1) }
        sys := { currentEl := .el1, pstate := { el := .el1, i := true },
                 vbarEl1 := 0x400000, vbarEl2 := 0x800000,
                 vbarEl3 := 0x600000, scrEl3 := 0,
                 hcrEl2 := hcrAtaBit, mte := { gcrEl1 := 0x1234 } } }
    let el2ScrTrap := step
      { cpu := { pc := 0x2000, mem := prog (.mrs (x 0) .tfsrEl2) }
        sys := { currentEl := .el2, pstate := { el := .el2, i := true },
                 vbarEl1 := 0x400000, vbarEl2 := 0x800000,
                 vbarEl3 := 0x600000, scrEl3 := 0 } }
    sysRegTrapTarget el1HcrOnly .gcrEl1 false = .toEl2 ∧
    sysRegTrapTarget el1HcrOnly .rgsrEl1 true = .toEl2 ∧
    sysRegTrapTarget el1HcrOnly .tfsrEl1 false = .toEl2 ∧
    sysRegTrapTarget el1HcrOnly .tfsre0El1 true = .toEl2 ∧
    sysRegTrapTarget el1Allow .gcrEl1 false = .none ∧
    sysRegTrapTarget el1Allow .rgsrEl1 true = .none ∧
    sysRegTrapTarget el1Allow .tfsrEl1 false = .none ∧
    sysRegTrapTarget el1Allow .tfsre0El1 true = .none ∧
    sysRegTrapTarget el1ScrOff .gcrEl1 false = .toEl3 ∧
    sysRegTrapTarget el1ScrOff .rgsrEl1 true = .toEl3 ∧
    sysRegTrapTarget el1ScrOff .tfsrEl1 false = .toEl3 ∧
    sysRegTrapTarget el1ScrOff .tfsre0El1 true = .toEl3 ∧
    sysRegTrapTarget el1ScrOff .tfsrEl2 false = .toEl2 ∧
    sysRegTrapTarget el2ScrOff .gcrEl1 false = .toEl3 ∧
    sysRegTrapTarget el2ScrOff .rgsrEl1 true = .toEl3 ∧
    sysRegTrapTarget el2ScrOff .tfsrEl1 false = .toEl3 ∧
    sysRegTrapTarget el2ScrOff .tfsre0El1 true = .toEl3 ∧
    sysRegTrapTarget el2ScrOff .tfsrEl2 false = .toEl3 ∧
    sysRegTrapTarget el2ScrOff .tfsrEl2 true = .toEl3 ∧
    sysRegTrapTarget el2Allow .gcrEl1 false = .none ∧
    sysRegTrapTarget el2Allow .tfsrEl2 false = .none ∧
    sysRegTrapTarget el0ScrOff .gcrEl1 false = .toEl1 ∧
    sysRegTrapTarget el3ScrOff .gcrEl1 false = .none ∧
    sysRegTrapTarget el3ScrOff .tfsrEl2 false = .none ∧
    el1ScrTrap.sys.currentEl = .el3 ∧
    el1ScrTrap.cpu.pc = 0x600400 ∧
    el1ScrTrap.sys.esrEl3 = esrForSysRegTrap .gcrEl1 false (x 0) ∧
    el2ScrTrap.sys.currentEl = .el3 ∧
    el2ScrTrap.cpu.pc = 0x600400 ∧
    el2ScrTrap.sys.esrEl3 = esrForSysRegTrap .tfsrEl2 false (x 0) := by
  native_decide
