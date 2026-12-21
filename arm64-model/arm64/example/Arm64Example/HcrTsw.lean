-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! HCR_EL2.TSW trap for DC ISW/CSW/CISW set/way cache maintenance. -/

theorem hcr_tsw_bit :
    hcrTswBit = 0x400000 := by
  decide +kernel

theorem dc_setway_encodes :
    encode (.vFp (.misc (.dcSetWay 0 (x 0)))) = 0xD5087640 ∧
    encode (.vFp (.misc (.dcSetWay 0 (x 5)))) = 0xD5087645 ∧
    encode (.vFp (.misc (.dcSetWay 0 (x 31)))) = 0xD508765F ∧
    encode (.vFp (.misc (.dcSetWay 1 (x 0)))) = 0xD5087A40 ∧
    encode (.vFp (.misc (.dcSetWay 1 (x 31)))) = 0xD5087A5F ∧
    encode (.vFp (.misc (.dcSetWay 2 (x 0)))) = 0xD5087E40 ∧
    encode (.vFp (.misc (.dcSetWay 2 (x 31)))) = 0xD5087E5F := by
  decide +kernel

theorem dc_setway_roundtrip :
    decode? (encode (.vFp (.misc (.dcSetWay 0 (x 5))))) =
      some (.vFp (.misc (.dcSetWay 0 (x 5)))) ∧
    decode? (encode (.vFp (.misc (.dcSetWay 1 (x 31))))) =
      some (.vFp (.misc (.dcSetWay 1 (x 31)))) ∧
    decode? (encode (.vFp (.misc (.dcSetWay 2 (x 0))))) =
      some (.vFp (.misc (.dcSetWay 2 (x 0)))) := by
  decide +kernel

theorem dc_setway_esr_values :
    esrForDcSetWayTrap 0 (x 0) = 0x6311D900 ∧
    esrForDcSetWayTrap 1 (x 0) = 0x6311E900 ∧
    esrForDcSetWayTrap 2 (x 0) = 0x6311F900 ∧
    esrForDcSetWayTrap 0 (x 5) = 0x6311D905 := by
  decide +kernel

def hcrTswState (el : ExceptionLevel) (hcr : UInt64) : MachineState :=
  { sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem hcr_tsw_pure_matrix :
    dcSetWayTrapsToEl2 (hcrTswState .el1 hcrTswBit) = true ∧
    dcSetWayTrapsToEl2 (hcrTswState .el1 0) = false ∧
    dcSetWayTrapsToEl2 (hcrTswState .el0 hcrTswBit) = false ∧
    dcSetWayTrapsToEl2 (hcrTswState .el2 hcrTswBit) = false ∧
    dcSetWayTrapsToEl2 (hcrTswState .el3 hcrTswBit) = false := by
  decide +kernel

def tswStep (el : ExceptionLevel) (hcr : UInt64) (op : UInt32) (rt : Reg) : MachineState :=
  let mem := (Memory.zero.write32 0x2000 (encode (.vFp (.misc (.dcSetWay op rt))))).write32 0x2004 (encode .nop)
  let m : MachineState :=
    { cpu := { pc := 0x2000, mem := mem }
      sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr,
               vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem hcr_tsw_el1_isw_traps_el2 :
    let r := tswStep .el1 hcrTswBit 0 (x 0)
    r.sys.currentEl = .el2 ∧
    r.cpu.pc = 0x800400 ∧
    r.sys.elrEl2 = 0x2004 ∧
    r.sys.esrEl2 = esrForDcSetWayTrap 0 (x 0) ∧
    r.sys.spsrEl2.el = .el1 := by
  native_decide

theorem hcr_tsw_el1_csw_cisw_trap_el2 :
    let r1 := tswStep .el1 hcrTswBit 1 (x 5)
    let r2 := tswStep .el1 hcrTswBit 2 (x 31)
    r1.sys.currentEl = .el2 ∧
    r1.sys.esrEl2 = esrForDcSetWayTrap 1 (x 5) ∧
    r2.sys.currentEl = .el2 ∧
    r2.sys.esrEl2 = esrForDcSetWayTrap 2 (x 31) := by
  native_decide

theorem hcr_tsw_off_el1_is_noop :
    let r := tswStep .el1 0 0 (x 0)
    r.sys.currentEl = .el1 ∧ r.cpu.pc = 0x2004 := by
  native_decide

theorem dc_setway_el0_traps_el1_and_el2_is_noop :
    let r0 := tswStep .el0 hcrTswBit 0 (x 0)
    let r2 := tswStep .el2 hcrTswBit 0 (x 0)
    r0.sys.currentEl = .el1 ∧
    r0.cpu.pc = 0x400400 ∧
    r0.sys.esrEl1 = esrForDcSetWayTrap 0 (x 0) ∧
    r2.sys.currentEl = .el2 ∧ r2.cpu.pc = 0x2004 := by
  native_decide
