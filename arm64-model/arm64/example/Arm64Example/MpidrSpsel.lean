-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! MPIDR_EL1 identification register and SPSel privilege: encoding, decode,
    EL1-only access, read-only MPIDR writes, and SPSel PSTATE updates. -/

theorem mpidr_spsel_encodings :
    encode (.mrs (x 5) .mpidrEl1) = 0xD53800A5 ∧
    encode (.msr .mpidrEl1 (x 5)) = 0xD51800A5 ∧
    decode? 0xD53800A5 = some (.mrs (x 5) .mpidrEl1) ∧
    decode? 0xD51800A5 = some (.msr .mpidrEl1 (x 5)) ∧
    encode (.mrs (x 0) .spsel) = 0xD5384200 ∧
    encode (.msr .spsel (x 7)) = 0xD5184207 ∧
    decode? 0xD5384200 = some (.mrs (x 0) .spsel) ∧
    decode? 0xD5184207 = some (.msr .spsel (x 7)) ∧
    sysRegClass .mpidrEl1 = .el1 ∧
    sysRegClass .spsel = .el1 := by
  decide +kernel

def mpMachine (el : ExceptionLevel) (w : UInt32) (x5 : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000, mem := (Memory.zero.write32 0x2000 w).write32 0x2004 (encode .nop),
             regs := RegFile.zero.set (x 5) x5 }
    sys := { currentEl := el, pstate := { el := el },
             fgt2 := { mpidrEl1 := 0x80000000 },
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def mpRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def mpRead (el : ExceptionLevel) (id : SysRegId) (rt : Reg) : MachineState :=
  mpRun (mpMachine el (encode (.mrs rt id)))

def mpWrite (el : ExceptionLevel) (id : SysRegId) (x5 : UInt64) : MachineState :=
  mpRun (mpMachine el (encode (.msr id (x 5))) (x5 := x5))

theorem mpidr_el1_access_and_spsel_privilege :
    let rd := mpRead .el1 .mpidrEl1 (x 0)
    let wr := mpWrite .el1 .mpidrEl1 0x1234
    let trapRd := mpRead .el0 .mpidrEl1 (x 0)
    let sp0 := mpRead .el1 .spsel (x 0)
    let sp1 := mpWrite .el1 .spsel 1
    let sp0wr := mpWrite .el1 .spsel 0
    let spTrap := mpRead .el0 .spsel (x 0)
    let spWTrap := mpWrite .el0 .spsel 1
    rd.cpu.getReg (x 0) = 0x80000000 ∧ rd.cpu.pc = 0x2004 ∧
    wr.sys.fgt2.mpidrEl1 = 0x80000000 ∧ wr.cpu.pc = 0x2004 ∧
    trapRd.sys.currentEl = .el1 ∧ trapRd.cpu.pc = 0x400400 ∧
    trapRd.sys.esrEl1 = esrForSysRegTrap .mpidrEl1 false (x 0) ∧
    sp0.cpu.getReg (x 0) = 0 ∧ sp0.sys.currentEl = .el1 ∧
    sp1.sys.pstate.spSel = true ∧ sp1.cpu.pc = 0x2004 ∧
    sp0wr.sys.pstate.spSel = false ∧
    spTrap.sys.currentEl = .el1 ∧ spTrap.cpu.pc = 0x400400 ∧
    spTrap.sys.esrEl1 = esrForSysRegTrap .spsel false (x 0) ∧
    spWTrap.sys.currentEl = .el1 ∧ spWTrap.cpu.pc = 0x400400 ∧
    spWTrap.sys.esrEl1 = esrForSysRegTrap .spsel true (x 5) := by
  native_decide

def mpidrChipChecks : Bool :=
  Chip.all.all (fun c => c.readSysReg? .mpidrEl1 == some 0x80000000) &&
  (Chip.applyToSystem .neoverseN2 {}).fgt2.mpidrEl1 == 0x80000000

theorem mpidr_el1_chip_profile : mpidrChipChecks = true := by
  native_decide

theorem mpidr_read_write_direct :
    readSysReg (mpMachine .el1 0) .mpidrEl1 = 0x80000000 ∧
    (writeSysReg (mpMachine .el1 0) .mpidrEl1 0x1234).sys.fgt2.mpidrEl1 =
      0x80000000 ∧
    (writeSysReg (mpMachine .el1 0) .spsel 1).sys.pstate.spSel = true ∧
    readSysReg
      { (mpMachine .el1 0) with
        sys := { (mpMachine .el1 0).sys with pstate := { spSel := true } } }
      .spsel = 1 := by
  native_decide
