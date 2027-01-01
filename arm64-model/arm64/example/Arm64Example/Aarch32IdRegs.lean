-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AArch32 feature ID registers ID_PFR1_EL1/ID_PFR2_EL1/ID_DFR0_EL1/
    ID_DFR1_EL1, ID_MMFR0-5_EL1 and ID_ISAR0-6_EL1: encodings, read-only
    profile values, store-ignore behavior, and TID3/EL0 trap semantics. -/

def a32IdState (el : ExceptionLevel) (instr : Instr)
    (scr : UInt64 := 0) (hcr : UInt64 := 0) : MachineState :=
  { cpu := { pc := 0x2000
             mem := (Memory.zero.write32 0x2000 (encode instr)).write32
               0x2004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el, spSel := true, i := true },
             scrEl3 := scr, hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def a32IdRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def aarch32IdSamples : List (SysRegId × UInt64) :=
  [     (.idPfr1El1, 0x00011011),
    (.idPfr2El1, 0x0),
    (.idDfr0El1, 0x03010066),
    (.idDfr1El1, 0x0),
    (.idMmfr0El1, 0x10101105),
    (.idMmfr1El1, 0x40000000),
    (.idMmfr2El1, 0x01260000),
    (.idMmfr3El1, 0x02102211),
    (.idMmfr4El1, 0x0),
    (.idMmfr5El1, 0x0),
    (.idIsar0El1, 0x02101110),
    (.idIsar1El1, 0x13112111),
    (.idIsar2El1, 0x21232042),
    (.idIsar3El1, 0x01112131),
    (.idIsar4El1, 0x00011142),
    (.idIsar5El1, 0x00011121),
    (.idIsar6El1, 0x0) ]

theorem aarch32_id_encodings_values_and_readonly :
    (aarch32IdSamples.all (fun p =>
      decide (decode? (encode (.mrs (x 0) p.1)) = some (.mrs (x 0) p.1)) &&
      decide (SysRegId.code p.1 = encode (.mrs (x 0) p.1)) &&
      decide (sysRegClass p.1 = .el1) &&
      decide (readSysReg ({} : MachineState) p.1 = p.2) &&
      decide (Chip.neoverseN2.readSysReg? p.1 = some p.2) &&
      decide (Chip.cortexA53.readSysReg? p.1 = some p.2) &&
      decide ((writeSysReg ({} : MachineState) p.1 0).idExt =
        ({} : MachineState).idExt)) = true) ∧
    aarch32IdSamples.length = 17 := by
  native_decide

theorem aarch32_id_tid3_traps :
    let rEl1 := a32IdRun (a32IdState .el1 (.mrs (x 0) .idPfr1El1))
    let rIsar := a32IdRun (a32IdState .el1 (.mrs (x 1) .idIsar0El1))
    let rHcr := a32IdRun (a32IdState .el1 (.mrs (x 0) .idPfr1El1)
      (hcr := hcrTid3Bit))
    let rScr := a32IdRun (a32IdState .el1 (.mrs (x 0) .idPfr1El1)
      (scr := scrTid3Bit))
    let rEl2Scr := a32IdRun (a32IdState .el2 (.mrs (x 2) .idPfr2El1)
      (scr := scrTid3Bit))
    let rEl1Dfr := a32IdRun (a32IdState .el1 (.mrs (x 3) .idDfr0El1))
    let rEl0 := a32IdRun (a32IdState .el0 (.mrs (x 0) .idPfr1El1))
    rEl1.sys.currentEl = .el1 ∧ rEl1.cpu.pc = 0x2004 ∧
    rEl1.cpu.getReg (x 0) = 0x00011011 ∧
    rIsar.cpu.getReg (x 1) = 0x02101110 ∧
    rHcr.sys.currentEl = .el2 ∧ rHcr.cpu.pc = 0x800400 ∧
    rHcr.sys.esrEl2 = esrForSysRegTrap .idPfr1El1 false (x 0) ∧
    rScr.sys.currentEl = .el3 ∧ rScr.cpu.pc = 0x600400 ∧
    rScr.sys.esrEl3 = esrForSysRegTrap .idPfr1El1 false (x 0) ∧
    rEl2Scr.sys.currentEl = .el3 ∧ rEl2Scr.cpu.pc = 0x600400 ∧
    rEl2Scr.sys.esrEl3 = esrForSysRegTrap .idPfr2El1 false (x 2) ∧
    rEl1Dfr.cpu.pc = 0x2004 ∧
    rEl1Dfr.cpu.getReg (x 3) = 0x03010066 ∧
    rEl0.sys.currentEl = .el1 ∧ rEl0.cpu.pc = 0x400400 ∧
    rEl0.sys.esrEl1 = esrForSysRegTrap .idPfr1El1 false (x 0) := by
  native_decide
