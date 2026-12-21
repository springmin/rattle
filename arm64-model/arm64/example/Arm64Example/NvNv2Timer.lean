-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! VHE/NV/NV2 state, VNCR_EL2 and NV2 virtual-timer/system-register redirection. -/

def nvState (el : ExceptionLevel) (hcr vncr : UInt64) (mem : Memory)
    (pc : UInt64 := 0x2000) (x1 : UInt64 := 0) : MachineState :=
  { cpu := { pc := pc, mem := mem, regs := RegFile.zero.set (x 1) x1 }
    sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr,
             vncrEl2 := vncr, cpacrEl1 := 0x03330000, cptrEl3 := 0x1100,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 }
    vtimer := { cntpct := 0x1000, cntpCval := 0x2000, cntpCtl := 1 } }

def nvProg (w : UInt32) (x1 : UInt64 := 0) : Memory :=
  Memory.zero.write32 0x2000 w |> fun m => m
    -- x1 is supplied through regs; memory remains program-only by default

def runNv (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem hcr_nv_bits :
    hcrNvBit = 0x40000000000 ∧
    hcrNv1Bit = 0x80000000000 ∧
    hcrNv2Bit = 0x200000000000 := by
  decide +kernel

theorem effective_nvx_matrix :
    let m (hcr : UInt64) := nvState .el1 hcr 0 Memory.zero
    effectiveHcrNvx (m hcrNvBit) = 1 ∧
    effectiveHcrNvx (m (hcrNvBit ||| hcrNv1Bit)) = 3 ∧
    effectiveHcrNvx (m (hcrNvBit ||| hcrNv2Bit)) = 5 ∧
    effectiveHcrNvx (m (hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit)) = 7 ∧
    effectiveHcrNvx (m 0) = 0 ∧
    effectiveHcrNvx (m (hcrNv1Bit ||| hcrNv2Bit)) = 0 ∧
    nv2ActiveAtEl1 (m (hcrNvBit ||| hcrNv2Bit)) = true ∧
    nv2ActiveAtEl1 (m (hcrNvBit ||| hcrNv1Bit)) = false ∧
    nv2ActiveAtEl1 (nvState .el2 (hcrNvBit ||| hcrNv2Bit) 0 Memory.zero) = false := by
  decide +kernel

theorem vncr_el2_encoding_and_rw :
    encode (.mrs (x 0) .vncrEl2) = 0xD53C2200 ∧
    encode (.msr .vncrEl2 (x 1)) = 0xD51C2201 ∧
    decode? (encode (.mrs (x 0) .vncrEl2)) = some (.mrs (x 0) .vncrEl2) ∧
    decode? (encode (.msr .vncrEl2 (x 1))) = some (.msr .vncrEl2 (x 1)) ∧
    sysRegClass .vncrEl2 = .el2 ∧
    sysRegTrapTarget (nvState .el1 0 0 Memory.zero) .vncrEl2 false = .toEl2 ∧
    sysRegTrapTarget (nvState .el2 0 0 Memory.zero) .vncrEl2 false = SysRegTrapTarget.none ∧
    (let m := nvState .el2 0 0 Memory.zero
     let w := writeSysReg m .vncrEl2 0x12345678
     readSysReg w .vncrEl2 = 0x12345000 ∧ w.sys.vncrEl2 = 0x12345000) := by
  decide +kernel

theorem nv2_redirect_offset_matrix :
    let all := nvState .el1 (hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit) 0x50000 Memory.zero
    let noNv1 := nvState .el1 (hcrNvBit ||| hcrNv2Bit) 0x50000 Memory.zero
    nv2RedirectOffset? all .vttbrEl2 = some 0x20 ∧
    nv2RedirectOffset? all .vtcrEl2 = some 0x40 ∧
    nv2RedirectOffset? all .cntvoffEl2 = some 0x60 ∧
    nv2RedirectOffset? all .hcrEl2 = some 0x78 ∧
    nv2RedirectOffset? all .vncrEl2 = some 0xB0 ∧
    nv2RedirectOffset? all .cpacrEl1 = some 0x100 ∧
    nv2RedirectOffset? all .sctlrEl1 = some 0x110 ∧
    nv2RedirectOffset? all .actlrEl1 = some 0x118 ∧
    nv2RedirectOffset? all .tcrEl1 = some 0x120 ∧
    nv2RedirectOffset? all .mairEl1 = some 0x140 ∧
    nv2RedirectOffset? all .esrEl1 = some 0x138 ∧
    nv2RedirectOffset? all .spsrEl1 = some 0x160 ∧
    nv2RedirectOffset? all .ttbr0El1 = some 0x200 ∧
    nv2RedirectOffset? all .ttbr1El1 = some 0x210 ∧
    nv2RedirectOffset? all .farEl1 = some 0x220 ∧
    nv2RedirectOffset? all .elrEl1 = some 0x230 ∧
    nv2RedirectOffset? all .vbarEl1 = some 0x250 ∧
    nv2RedirectOffset? all .smcrEl1 = some 0x1F0 ∧
    nv2RedirectOffset? all .cntvCvalEl0 = some 0x168 ∧
    nv2RedirectOffset? all .cntvCtlEl0 = some 0x170 ∧
    nv2RedirectOffset? all .cntpCvalEl0 = some 0x178 ∧
    nv2RedirectOffset? all .cntpCtlEl0 = some 0x180 ∧
    nv2RedirectOffset? all .idAa64Pfr0El1 = none ∧
    nv2RedirectOffset? noNv1 .hcrEl2 = some 0x78 ∧
    nv2RedirectOffset? noNv1 .cntvoffEl2 = some 0x60 ∧
    nv2RedirectOffset? noNv1 .cntvCtlEl0 = none ∧
    nv2RedirectOffset? noNv1 .cpacrEl1 = none ∧
    nv2RedirectOffset? (nvState .el2 (hcrNvBit ||| hcrNv2Bit) 0x50000 Memory.zero)
      .hcrEl2 = none ∧
    nv2RedirectOffset? (nvState .el1 0 0x50000 Memory.zero) .hcrEl2 = none ∧
    nv2RedirectAddress? all .hcrEl2 = some 0x50078 ∧
    nv2RedirectAddress? all .cntvCvalEl0 = some 0x50168 ∧
    nv2RedirectAddress? all .cntpCtlEl0 = some 0x50180 := by
  decide +kernel

theorem nv2_hcr_read_write_redirect :
    let wR := encode (.mrs (x 0) .hcrEl2)
    let wW := encode (.msr .hcrEl2 (x 1))
    let hcr := hcrNvBit ||| hcrNv2Bit
    let mem := (Memory.zero.write32 0x2000 wR).write64 0x50078 0x1234
    let sR := runNv (nvState .el1 hcr 0x50000 mem)
    let mem2 := (Memory.zero.write32 0x2000 wW).write64 0x50078 0x1111
    let sW := runNv (nvState .el1 hcr 0x50000 mem2 0x2000 0x9999)
    let sEl2 := runNv (nvState .el2 hcr 0x50000 mem)
    sR.cpu.pc = 0x2004 ∧
    sR.cpu.getReg (x 0) = 0x1234 ∧
    sR.sys.hcrEl2 = hcr ∧
    sR.cpu.mem.read64 0x50078 = 0x1234 ∧
    sW.cpu.pc = 0x2004 ∧
    sW.cpu.mem.read64 0x50078 = 0x9999 ∧
    sW.sys.hcrEl2 = hcr ∧
    sEl2.cpu.pc = 0x2004 ∧
    sEl2.cpu.getReg (x 0) = hcr := by
  native_decide

theorem nv2_el1_without_nv2_traps :
    let wR := encode (.mrs (x 0) .hcrEl2)
    let mem := (Memory.zero.write32 0x2000 wR).write64 0x50078 0x1234
    let s := runNv (nvState .el1 (hcrNvBit ||| hcrNv1Bit) 0x50000 mem)
    s.sys.currentEl = .el2 ∧
    s.cpu.pc = 0x800400 ∧
    s.sys.elrEl2 = 0x2004 ∧
    s.sys.esrEl2 = esrForSysRegTrap .hcrEl2 false (x 0) ∧
    s.cpu.mem.read64 0x50078 = 0x1234 := by
  native_decide

theorem nv2_virtual_timer_redirects :
    let wCtlR := encode (.mrs (x 0) .cntvCtlEl0)
    let wCvalW := encode (.msr .cntvCvalEl0 (x 1))
    let hcrAll := hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit
    let memCtl := (Memory.zero.write32 0x2000 wCtlR).write64 0x60170 0x77
    let sCtl := runNv (nvState .el1 hcrAll 0x60000 memCtl)
    let memCval := Memory.zero.write32 0x2000 wCvalW
    let sCval := runNv (nvState .el1 hcrAll 0x60000 memCval 0x2000 0xCAFE)
    sCtl.cpu.pc = 0x2004 ∧
    sCtl.cpu.getReg (x 0) = 0x77 ∧
    sCtl.vtimer.cntpCtl = 1 ∧
    sCval.cpu.pc = 0x2004 ∧
    sCval.cpu.mem.read64 0x60168 = 0xCAFE ∧
    sCval.vtimer.cntpCval = 0x2000 := by
  native_decide

theorem nv2_virtual_timer_requires_nv1 :
    let wCtlR := encode (.mrs (x 0) .cntvCtlEl0)
    let wCvalW := encode (.msr .cntvCvalEl0 (x 1))
    let hcr := hcrNvBit ||| hcrNv2Bit
    let memCtl := (Memory.zero.write32 0x2000 wCtlR).write64 0x60170 0x77
    let sCtl := runNv (nvState .el1 hcr 0x60000 memCtl)
    let sCval := runNv (nvState .el1 hcr 0x60000 (Memory.zero.write32 0x2000 wCvalW)
      0x2000 0xCAFE)
    sCtl.cpu.pc = 0x2004 ∧
    sCtl.cpu.getReg (x 0) = 1 ∧
    sCtl.cpu.mem.read64 0x60170 = 0x77 ∧
    sCval.cpu.pc = 0x2004 ∧
    sCval.cpu.mem.read64 0x60168 = 0 ∧
    sCval.vtimer.cntpCval = 0xCAFE := by
  native_decide

theorem nv2_cntvoff_redirect :
    let wR := encode (.mrs (x 0) .cntvoffEl2)
    let wW := encode (.msr .cntvoffEl2 (x 1))
    let hcr := hcrNvBit ||| hcrNv2Bit
    let memR := (Memory.zero.write32 0x2000 wR).write64 0x60060 0xBEEF
    let sR := runNv (nvState .el1 hcr 0x60000 memR)
    let sW := runNv (nvState .el1 hcr 0x60000
      (Memory.zero.write32 0x2000 wW) 0x2000 0x1111)
    sR.cpu.pc = 0x2004 ∧
    sR.cpu.getReg (x 0) = 0xBEEF ∧
    sR.sys.cntvoffEl2 = 0 ∧
    sW.cpu.pc = 0x2004 ∧
    sW.cpu.mem.read64 0x60060 = 0x1111 ∧
    sW.sys.cntvoffEl2 = 0 ∧
    sW.vtimer.cntpct = 0x1001 := by
  native_decide

theorem nv2_vncr_self_redirect_and_el2_direct :
    let wW := encode (.msr .vncrEl2 (x 1))
    let hcr := hcrNvBit ||| hcrNv2Bit
    let sEl1 := runNv (nvState .el1 hcr 0x60000
      (Memory.zero.write32 0x2000 wW) 0x2000 0x70000)
    let sEl2 := runNv (nvState .el2 0 0x60000
      (Memory.zero.write32 0x2000 wW) 0x2000 0x70000)
    sEl1.cpu.pc = 0x2004 ∧
    sEl1.cpu.mem.read64 0x600B0 = 0x70000 ∧
    sEl1.sys.vncrEl2 = 0x60000 ∧
    sEl2.cpu.pc = 0x2004 ∧
    sEl2.sys.vncrEl2 = 0x70000 := by
  native_decide
