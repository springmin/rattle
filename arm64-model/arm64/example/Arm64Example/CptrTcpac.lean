-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! CPTR_EL2/CPTR_EL3 TCPAC traps for CPACR_EL1/CPTR_EL2/CPTR_EL3 accesses. -/

def tcpacBit : UInt64 := 0x80000000
def cptr3TcpacAllow : UInt64 := 0x80001100

def tcpacState (el : ExceptionLevel) (cptr2 cptr3 : UInt64) : MachineState :=
  { cpu := { pc := 0x2000 }
    sys := { currentEl := el, pstate := { el := el },
             cpacrEl1 := 0x03330000, cptrEl2 := cptr2, cptrEl3 := cptr3,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem cptr_tcpac_bit_value : cptrTcpacBit = 0x80000000 := by
  decide +kernel

theorem cptr_tcpac_target_matrix :
    sysRegTrapTarget (tcpacState .el2 0 0x1100) .cptrEl2 false =
      SysRegTrapTarget.none ∧
    sysRegTrapTarget (tcpacState .el2 0 cptr3TcpacAllow) .cptrEl2 false =
      SysRegTrapTarget.toEl3 ∧
    sysRegTrapTarget (tcpacState .el2 0 cptr3TcpacAllow) .cptrEl2 true =
      SysRegTrapTarget.toEl3 ∧
    sysRegTrapTarget (tcpacState .el2 0 0x1100) .cptrEl3 false =
      SysRegTrapTarget.toEl3 ∧
    sysRegTrapTarget (tcpacState .el2 0 cptr3TcpacAllow) .cptrEl3 false =
      SysRegTrapTarget.toEl3 ∧
    sysRegTrapTarget (tcpacState .el2 0 0x1100) .cpacrEl1 false =
      SysRegTrapTarget.none ∧
    sysRegTrapTarget (tcpacState .el2 0 cptr3TcpacAllow) .cpacrEl1 false =
      SysRegTrapTarget.toEl3 ∧
    sysRegTrapTarget (tcpacState .el1 0 cptr3TcpacAllow) .cpacrEl1 false =
      SysRegTrapTarget.toEl3 ∧
    sysRegTrapTarget (tcpacState .el1 tcpacBit 0x1100) .cpacrEl1 false =
      SysRegTrapTarget.toEl2 ∧
    sysRegTrapTarget (tcpacState .el1 tcpacBit cptr3TcpacAllow) .cpacrEl1 false =
      SysRegTrapTarget.toEl2 ∧
    sysRegTrapTarget (tcpacState .el1 tcpacBit cptr3TcpacAllow) .cpacrEl1 true =
      SysRegTrapTarget.toEl2 ∧
    sysRegTrapTarget (tcpacState .el0 0 cptr3TcpacAllow) .cpacrEl1 false =
      SysRegTrapTarget.toEl1 ∧
    sysRegTrapTarget (tcpacState .el1 0 cptr3TcpacAllow) .cptrEl2 false =
      SysRegTrapTarget.toEl2 ∧
    sysRegTrapTarget (tcpacState .el3 0 cptr3TcpacAllow) .cpacrEl1 false =
      SysRegTrapTarget.none ∧
    sysRegTrapTarget (tcpacState .el3 0 cptr3TcpacAllow) .cptrEl2 false =
      SysRegTrapTarget.none ∧
    sysRegTrapTarget (tcpacState .el3 0 cptr3TcpacAllow) .cptrEl3 false =
      SysRegTrapTarget.none := by
  decide +kernel

def tcpacProgState (w : UInt32) (el : ExceptionLevel)
    (cptr2 cptr3 : UInt64) : MachineState :=
  let m := tcpacState el cptr2 cptr3
  { m with
      cpu := { m.cpu with
        mem := Memory.zero.write32 0x2000 w
        regs := RegFile.zero.set (x 1) 0x300000 } }

def runTcpac (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem cptr_el2_el2_tcpac_traps :
    let mrs := encode (.mrs (x 0) .cptrEl2)
    let msr := encode (.msr .cptrEl2 (x 1))
    let denyR := runTcpac (tcpacProgState mrs .el2 0x1234 cptr3TcpacAllow)
    let allowR := runTcpac (tcpacProgState mrs .el2 0x1234 0x1100)
    let denyW := runTcpac (tcpacProgState msr .el2 0x1234 cptr3TcpacAllow)
    denyR.sys.currentEl = .el3 ∧
    denyR.cpu.pc = 0x600400 ∧
    denyR.sys.elrEl3 = 0x2004 ∧
    denyR.sys.esrEl3 = esrForSysRegTrap .cptrEl2 false (x 0) ∧
    denyR.sys.cptrEl2 = 0x1234 ∧
    allowR.sys.currentEl = .el2 ∧
    allowR.cpu.pc = 0x2004 ∧
    allowR.cpu.getReg (x 0) = 0x1234 ∧
    denyW.sys.currentEl = .el3 ∧
    denyW.cpu.pc = 0x600400 ∧
    denyW.sys.elrEl3 = 0x2004 ∧
    denyW.sys.esrEl3 = esrForSysRegTrap .cptrEl2 true (x 1) ∧
    denyW.sys.cptrEl2 = 0x1234 := by
  native_decide

theorem cptr_el3_el2_access_traps :
    let mrs := encode (.mrs (x 0) .cptrEl3)
    let deny := runTcpac (tcpacProgState mrs .el2 0 cptr3TcpacAllow)
    deny.sys.currentEl = .el3 ∧
    deny.cpu.pc = 0x600400 ∧
    deny.sys.elrEl3 = 0x2004 ∧
    deny.sys.esrEl3 = esrForSysRegTrap .cptrEl3 false (x 0) ∧
    deny.sys.security = .secure := by
  native_decide

theorem cpacr_el1_el2_tcpac_traps :
    let mrs := encode (.mrs (x 0) .cpacrEl1)
    let msr := encode (.msr .cpacrEl1 (x 1))
    let denyR := runTcpac (tcpacProgState mrs .el2 0 cptr3TcpacAllow)
    let allowR := runTcpac (tcpacProgState mrs .el2 0 0x1100)
    let denyW := runTcpac (tcpacProgState msr .el2 0 cptr3TcpacAllow)
    denyR.sys.currentEl = .el3 ∧
    denyR.cpu.pc = 0x600400 ∧
    denyR.sys.elrEl3 = 0x2004 ∧
    denyR.sys.esrEl3 = esrForSysRegTrap .cpacrEl1 false (x 0) ∧
    allowR.sys.currentEl = .el2 ∧
    allowR.cpu.pc = 0x2004 ∧
    allowR.cpu.getReg (x 0) = 0x03330000 ∧
    denyW.sys.currentEl = .el3 ∧
    denyW.cpu.pc = 0x600400 ∧
    denyW.sys.elrEl3 = 0x2004 ∧
    denyW.sys.esrEl3 = esrForSysRegTrap .cpacrEl1 true (x 1) ∧
    denyW.sys.cpacrEl1 = 0x03330000 := by
  native_decide

theorem cpacr_el1_el1_tcpac_precedence :
    let mrs := encode (.mrs (x 0) .cpacrEl1)
    let msr := encode (.msr .cpacrEl1 (x 1))
    let byEl2 := runTcpac
      (tcpacProgState mrs .el1 tcpacBit 0x1100)
    let byEl3 := runTcpac
      (tcpacProgState mrs .el1 0 cptr3TcpacAllow)
    let both := runTcpac
      (tcpacProgState mrs .el1 tcpacBit cptr3TcpacAllow)
    let byEl0 := runTcpac
      (tcpacProgState mrs .el0 0 cptr3TcpacAllow)
    let msrByEl2 := runTcpac
      (tcpacProgState msr .el1 tcpacBit 0x1100)
    byEl2.sys.currentEl = .el2 ∧
    byEl2.cpu.pc = 0x800400 ∧
    byEl2.sys.elrEl2 = 0x2004 ∧
    byEl2.sys.esrEl2 = esrForSysRegTrap .cpacrEl1 false (x 0) ∧
    byEl3.sys.currentEl = .el3 ∧
    byEl3.cpu.pc = 0x600400 ∧
    byEl3.sys.elrEl3 = 0x2004 ∧
    byEl3.sys.esrEl3 = esrForSysRegTrap .cpacrEl1 false (x 0) ∧
    both.sys.currentEl = .el2 ∧
    both.cpu.pc = 0x800400 ∧
    byEl0.sys.currentEl = .el1 ∧
    byEl0.cpu.pc = 0x400400 ∧
    byEl0.sys.elrEl1 = 0x2004 ∧
    byEl0.sys.esrEl1 = esrForSysRegTrap .cpacrEl1 false (x 0) ∧
    msrByEl2.sys.currentEl = .el2 ∧
    msrByEl2.cpu.pc = 0x800400 ∧
    msrByEl2.sys.elrEl2 = 0x2004 ∧
    msrByEl2.sys.esrEl2 = esrForSysRegTrap .cpacrEl1 true (x 1) ∧
    msrByEl2.sys.cpacrEl1 = 0x03330000 := by
  native_decide
