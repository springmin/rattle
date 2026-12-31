-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! AArch64 address-translation instructions (AT) and PAR_EL1:
    encodings/decoding, stage-1 translation with read/write/user/PAN
    permissions, stage-1+stage-2 translation, fault status encoding,
    disabled-stage-1 behavior, privilege traps, and PAR_EL1 MRS/MSR access. -/

def atInstr (op : AtOp) (rt : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.atOp op rt)))

theorem at_par_encodings :
    encode (atInstr .s1e1r (x 1)) = 0xD5087801 ∧
    encode (atInstr .s1e1w (x 1)) = 0xD5087821 ∧
    encode (atInstr .s1e0r (x 1)) = 0xD5087841 ∧
    encode (atInstr .s1e0w (x 1)) = 0xD5087861 ∧
    encode (atInstr .s1e1rp (x 1)) = 0xD5087901 ∧
    encode (atInstr .s1e1wp (x 1)) = 0xD5087921 ∧
    encode (atInstr .s1e2r (x 1)) = 0xD50C7801 ∧
    encode (atInstr .s1e2w (x 1)) = 0xD50C7821 ∧
    encode (atInstr .s1e3r (x 1)) = 0xD50E7801 ∧
    encode (atInstr .s1e3w (x 1)) = 0xD50E7821 ∧
    encode (atInstr .s12e1r (x 1)) = 0xD50C7881 ∧
    encode (atInstr .s12e1w (x 1)) = 0xD50C78A1 ∧
    encode (atInstr .s12e0r (x 1)) = 0xD50C78C1 ∧
    encode (atInstr .s12e0w (x 1)) = 0xD50C78E1 ∧
    decode? 0xD5087801 = some (atInstr .s1e1r (x 1)) ∧
    decode? 0xD5087821 = some (atInstr .s1e1w (x 1)) ∧
    decode? 0xD5087841 = some (atInstr .s1e0r (x 1)) ∧
    decode? 0xD5087861 = some (atInstr .s1e0w (x 1)) ∧
    decode? 0xD5087901 = some (atInstr .s1e1rp (x 1)) ∧
    decode? 0xD5087921 = some (atInstr .s1e1wp (x 1)) ∧
    decode? 0xD50C7801 = some (atInstr .s1e2r (x 1)) ∧
    decode? 0xD50C7821 = some (atInstr .s1e2w (x 1)) ∧
    decode? 0xD50E7801 = some (atInstr .s1e3r (x 1)) ∧
    decode? 0xD50E7821 = some (atInstr .s1e3w (x 1)) ∧
    decode? 0xD50C7881 = some (atInstr .s12e1r (x 1)) ∧
    decode? 0xD50C78A1 = some (atInstr .s12e1w (x 1)) ∧
    decode? 0xD50C78C1 = some (atInstr .s12e0r (x 1)) ∧
    decode? 0xD50C78E1 = some (atInstr .s12e0w (x 1)) ∧
    encode (.mrs (x 0) .parEl1) = 0xD5387400 ∧
    encode (.msr .parEl1 (x 1)) = 0xD5187401 ∧
    decode? 0xD5387400 = some (.mrs (x 0) .parEl1) ∧
    decode? 0xD5187401 = some (.msr .parEl1 (x 1)) ∧
    SysRegId.code .parEl1 = 0xD5387400 ∧
    sysRegClass .parEl1 = .el1 ∧
    readSysReg ({} : MachineState) .parEl1 = 0 ∧
    readSysReg (writeSysReg ({} : MachineState) .parEl1 0x1234) .parEl1 = 0x1234 := by
  decide +kernel

def atPageTable (leaf : UInt64) : Memory :=
  let mem := Memory.zero.write64 0x1000 0x2003
  let mem := mem.write64 0x2000 0x3003
  let mem := mem.write64 0x3000 0x4003
  mem.write64 0x4008 leaf

def atMemory (op : AtOp) (leaf : UInt64) : Memory :=
  let mem := atPageTable leaf
  let mem := mem.write32 0x400000 (encode (atInstr op (x 1)))
  mem.write32 0x400004 (encode .nop)

def atState (el : ExceptionLevel) (op : AtOp) (va : UInt64)
    (leaf : UInt64 := 0x8403) : MachineState :=
  { cpu := { pc := 0x400000, mem := atMemory op leaf,
             regs := RegFile.zero.set (x 1) va }
    sys := { currentEl := el, pstate := { el := el },
             sctlrEl1 := 1, ttbr0El1 := 0x1000, mairEl1 := 0x44,
             sctlrEl2 := 1, ttbr0El2 := 0x1000, mairEl2 := 0x44,
             sctlrEl3 := 1, ttbr0El3 := 0x1000, mairEl3 := 0x44,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def atRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem at_stage1_success_and_permissions :
    let ok := atRun (atState .el1 .s1e1r 0x1234)
    let nsState := { atState .el1 .s1e1r 0x1234 with
      sys := { (atState .el1 .s1e1r 0x1234).sys with security := .nonSecure } }
    let ns := atRun nsState
    let roWrite := atRun (atState .el1 .s1e1w 0x1000 0x8483)
    let userReadDenied := atRun (atState .el1 .s1e0r 0x1000 0x8403)
    let userReadOk := atRun (atState .el1 .s1e0r 0x1000 0x8443)
    let panState := { atState .el1 .s1e1rp 0x1000 0x8443 with
      sys := { (atState .el1 .s1e1rp 0x1000 0x8443).sys with
        pstate := { el := .el1, pan := true } } }
    let panFault := atRun panState
    let normalIgnoringPan := atRun
      { atState .el1 .s1e1r 0x1000 0x8443 with
        sys := { (atState .el1 .s1e1r 0x1000 0x8443).sys with
          pstate := { el := .el1, pan := true } } }
    ok.sys.currentEl = .el1 ∧ ok.cpu.pc = 0x400004 ∧
    ok.sys.fgt2.parEl1 = 0x4400000000008900 ∧
    ns.sys.fgt2.parEl1 = 0x4400000000008B00 ∧
    roWrite.sys.fgt2.parEl1 = 0x81F ∧
    userReadDenied.sys.fgt2.parEl1 = 0x81F ∧
    userReadOk.sys.fgt2.parEl1 = 0x4400000000008900 ∧
    panFault.sys.fgt2.parEl1 = 0x81F ∧
    normalIgnoringPan.sys.fgt2.parEl1 = 0x4400000000008900 := by
  native_decide

theorem at_disabled_stage1_and_el2_el3 :
    let offState := { atState .el1 .s1e1r 0x1234 with
      sys := { (atState .el1 .s1e1r 0x1234).sys with sctlrEl1 := 0 } }
    let off := atRun offState
    let e2 := atRun (atState .el2 .s1e2r 0x1000)
    let e3 := atRun (atState .el3 .s1e3r 0x1000)
    off.sys.fgt2.parEl1 = 0x1900 ∧
    e2.sys.fgt2.parEl1 = 0x4400000000008900 ∧
    e3.sys.fgt2.parEl1 = 0x4400000000008900 := by
  native_decide

def s12Memory (stage2Present : Bool) : Memory :=
  let mem := atPageTable 0x8403
  let mem := mem.write32 0x400000 (encode (atInstr .s12e1r (x 1)))
  let mem := mem.write32 0x400004 (encode .nop)
  let mem := mem.write64 0x30000 0x31003
  let mem := mem.write64 0x31000 0x32003
  let mem := mem.write64 0x32000 0x33003
  if stage2Present then mem.write64 0x33040 0xA403 else mem

def s12State (stage2Present : Bool) : MachineState :=
  let base := atState .el2 .s12e1r 0x1000
  let b := { base with cpu := { base.cpu with mem := s12Memory stage2Present } }
  { b with sys := { b.sys with hcrEl2 := hcrVmBit, vttbrEl2 := 0x30000, vtcrEl2 := 0 } }

theorem at_s12_stage1_stage2 :
    let ok := atRun (s12State true)
    let fault := atRun (s12State false)
    ok.sys.fgt2.parEl1 = 0x440000000000A900 ∧
    fault.sys.fgt2.parEl1 = 0xA09 := by
  native_decide

theorem at_privilege_traps_and_par_access :
    let el0 := atRun (atState .el0 .s1e1r 0x1000)
    let el1S12 := atRun (atState .el1 .s12e1r 0x1000)
    el0.sys.currentEl = .el1 ∧ el0.cpu.pc = 0x400400 ∧
    el0.sys.elrEl1 = 0x400004 ∧
    el0.sys.esrEl1 = esrForUndefinedInstruction ∧
    el0.sys.fgt2.parEl1 = 0 ∧
    el1S12.sys.currentEl = .el2 ∧ el1S12.cpu.pc = 0x800400 ∧
    el1S12.sys.esrEl2 =
      esrForSysInstrTrapWord (encode (atInstr .s12e1r (x 1))) ∧
    el1S12.sys.fgt2.parEl1 = 0 := by
  native_decide

def parReadState (el : ExceptionLevel) (v : UInt64) : MachineState :=
  { cpu := { pc := 0x400000,
             mem := (Memory.zero.write32 0x400000 (encode (.mrs (x 5) .parEl1))).write32
               0x400004 (encode .nop) }
    sys := { currentEl := el, pstate := { el := el }, fgt2 := { parEl1 := v },
             vbarEl1 := 0x400000 } }

def parWriteState : MachineState :=
  { cpu := { pc := 0x400000,
             mem := (Memory.zero.write32 0x400000 (encode (.msr .parEl1 (x 1)))).write32
               0x400004 (encode .nop),
             regs := RegFile.zero.set (x 1) 0x0123456789ABCDEF }
    sys := { currentEl := .el1, pstate := { el := .el1 }, vbarEl1 := 0x400000 } }

theorem par_el1_system_access :
    let rd := atRun (parReadState .el1 0x0123456789ABCDEF)
    let wr := atRun parWriteState
    let trap := atRun (parReadState .el0 0)
    rd.cpu.getReg (x 5) = 0x0123456789ABCDEF ∧
    rd.cpu.pc = 0x400004 ∧
    wr.sys.fgt2.parEl1 = 0x0123456789ABCDEF ∧ wr.cpu.pc = 0x400004 ∧
    trap.sys.currentEl = .el1 ∧ trap.cpu.pc = 0x400400 ∧
    trap.sys.esrEl1 = esrForSysRegTrap .parEl1 false (x 5) ∧
    trap.cpu.getReg (x 5) = 0 := by
  native_decide

theorem hcr_at_el1_trap_matrix :
    hcrAtBit = 0x100000000000 ∧
    let hcrState (op : AtOp) (el : ExceptionLevel := .el1) (va : UInt64 := 0x1000) :=
      let m := atState el op va
      { m with sys := { m.sys with hcrEl2 := hcrAtBit } }
    let r1e1r := atRun (hcrState .s1e1r)
    let r1e1w := atRun (hcrState .s1e1w)
    let r1e0r := atRun (hcrState .s1e0r)
    let r1e0w := atRun (hcrState .s1e0w)
    let r1e1rp := atRun (hcrState .s1e1rp)
    let r1e1wp := atRun (hcrState .s1e1wp)
    let rEl2 := atRun (hcrState .s1e1r .el2 0x1000)
    let rEl0 := atRun (hcrState .s1e1r .el0 0x1000)
    r1e1r.sys.currentEl = .el2 ∧ r1e1r.cpu.pc = 0x800400 ∧
    r1e1r.sys.elrEl2 = 0x400004 ∧
    r1e1r.sys.esrEl2 = esrForSysInstrTrapWord
      (encode (atInstr .s1e1r (x 1))) ∧
    r1e1r.sys.fgt2.parEl1 = 0 ∧
    r1e1w.sys.currentEl = .el2 ∧
    r1e1w.sys.esrEl2 = esrForSysInstrTrapWord
      (encode (atInstr .s1e1w (x 1))) ∧
    r1e0r.sys.currentEl = .el2 ∧
    r1e0r.sys.esrEl2 = esrForSysInstrTrapWord
      (encode (atInstr .s1e0r (x 1))) ∧
    r1e0w.sys.currentEl = .el2 ∧
    r1e0w.sys.esrEl2 = esrForSysInstrTrapWord
      (encode (atInstr .s1e0w (x 1))) ∧
    r1e1rp.sys.currentEl = .el2 ∧
    r1e1rp.sys.esrEl2 = esrForSysInstrTrapWord
      (encode (atInstr .s1e1rp (x 1))) ∧
    r1e1wp.sys.currentEl = .el2 ∧
    r1e1wp.sys.esrEl2 = esrForSysInstrTrapWord
      (encode (atInstr .s1e1wp (x 1))) ∧
    rEl2.sys.currentEl = .el2 ∧ rEl2.cpu.pc = 0x400004 ∧
    rEl2.sys.fgt2.parEl1 = 0x4400000000008900 ∧
    rEl0.sys.currentEl = .el1 ∧ rEl0.cpu.pc = 0x400400 ∧
    rEl0.sys.esrEl1 = esrForUndefinedInstruction := by
  native_decide
