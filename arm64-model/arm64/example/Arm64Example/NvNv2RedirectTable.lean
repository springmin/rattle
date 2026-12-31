-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Remaining NV/NV2 EL2/EL1 register redirection table entries:
    VPIDR_EL2/VMPIDR_EL2/TPIDR_EL2/HCRX_EL2/HSTR_EL2/CNTPOFF_EL2/SP_EL1,
    NV1-gated CONTEXTIDR_EL1/AFSR0_EL1/AFSR1_EL1/AMAIR_EL1/ZCR_EL1/TFSR_EL1,
    and TFSR_EL2 NV2 register redirection to TFSR_EL1. -/

def rtabBase (el : ExceptionLevel) (hcr vncr : UInt64 := 0)
    (mem : Memory := Memory.zero) (pc : UInt64 := 0x2000) (x1 : UInt64 := 0) :
    MachineState :=
  { cpu := { pc := pc, mem := mem, regs := RegFile.zero.set (x 1) x1 }
    sys := { currentEl := el, pstate := { el := el }, hcrEl2 := hcr,
             vncrEl2 := vncr,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 }
    timer := { cntpCval := 0x1000 }
    vtimer := { cntpCval := 0x1000 } }

def rtabRun (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

def newNv2Regs : List SysRegId :=
  [ .tpidrEl2, .vmpidrEl2, .cntpoffEl2, .hcrxEl2, .hstrEl2, .tfsrEl2
  , .contextidrEl1, .afsr0El1, .afsr1El1, .amairEl1, .zcrEl1, .tfsrEl1 ]

def newNv2RoundtripOk : Bool :=
  newNv2Regs.all (fun id =>
    match decode? (encode (.mrs (x 3) id)) with
    | some i => decide (i = .mrs (x 3) id)
    | none => false)

theorem new_nv2_regs_encode_roundtrip : newNv2RoundtripOk = true := by
  decide +kernel

theorem new_nv2_regs_codes :
    encode (.mrs (x 0) .tpidrEl2) = 0xD53CD040 ∧
    encode (.mrs (x 0) .vmpidrEl2) = 0xD53C00A0 ∧
    encode (.mrs (x 0) .cntpoffEl2) = 0xD53CE0C0 ∧
    encode (.mrs (x 0) .hcrxEl2) = 0xD53C1240 ∧
    encode (.mrs (x 0) .hstrEl2) = 0xD53C1160 ∧
    encode (.mrs (x 0) .tfsrEl2) = 0xD53C5600 ∧
    encode (.mrs (x 0) .contextidrEl1) = 0xD538D020 ∧
    encode (.mrs (x 0) .afsr0El1) = 0xD5385100 ∧
    encode (.mrs (x 0) .afsr1El1) = 0xD5385120 ∧
    encode (.mrs (x 0) .amairEl1) = 0xD538A300 ∧
    encode (.mrs (x 0) .zcrEl1) = 0xD5381200 ∧
    encode (.mrs (x 0) .tfsrEl1) = 0xD5385600 := by
  decide +kernel

theorem remaining_nv2_offset_matrix :
    let m5 := rtabBase .el1 (hcrNvBit ||| hcrNv2Bit) 0x70000
    let m7 := rtabBase .el1 (hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit) 0x70000
    let mNo := rtabBase .el1 hcrNv2Bit 0x70000
    let mEl2 := rtabBase .el2 (hcrNvBit ||| hcrNv2Bit) 0x70000
    nv2RedirectOffset? m5 .vmpidrEl2 = some 0x50 ∧
    nv2RedirectOffset? m5 .hstrEl2 = some 0x80 ∧
    nv2RedirectOffset? m5 .vpidrEl2 = some 0x88 ∧
    nv2RedirectOffset? m5 .tpidrEl2 = some 0x90 ∧
    nv2RedirectOffset? m5 .hcrxEl2 = some 0xA0 ∧
    nv2RedirectOffset? m5 .cntpoffEl2 = some 0x1A8 ∧
    nv2RedirectOffset? m5 .spEl1 = some 0x240 ∧
    nv2RedirectOffset? m5 .vttbrEl2 = some 0x20 ∧
    nv2RedirectOffset? m5 .vtcrEl2 = some 0x40 ∧
    nv2RedirectOffset? m5 .cntvoffEl2 = some 0x60 ∧
    nv2RedirectOffset? m5 .hcrEl2 = some 0x78 ∧
    nv2RedirectOffset? m5 .vncrEl2 = some 0xB0 ∧
    nv2RedirectOffset? m7 .vpidrEl2 = some 0x88 ∧
    nv2RedirectOffset? m7 .tpidrEl2 = some 0x90 ∧
    nv2RedirectOffset? m7 .spEl1 = some 0x240 ∧
    nv2RedirectOffset? m5 .contextidrEl1 = none ∧
    nv2RedirectOffset? m5 .afsr0El1 = none ∧
    nv2RedirectOffset? m5 .afsr1El1 = none ∧
    nv2RedirectOffset? m5 .amairEl1 = none ∧
    nv2RedirectOffset? m5 .zcrEl1 = none ∧
    nv2RedirectOffset? m5 .tfsrEl1 = none ∧
    nv2RedirectOffset? m5 .cpacrEl1 = none ∧
    nv2RedirectOffset? m5 .sctlrEl1 = none ∧
    nv2RedirectOffset? m7 .contextidrEl1 = some 0x108 ∧
    nv2RedirectOffset? m7 .afsr0El1 = some 0x128 ∧
    nv2RedirectOffset? m7 .afsr1El1 = some 0x130 ∧
    nv2RedirectOffset? m7 .amairEl1 = some 0x148 ∧
    nv2RedirectOffset? m7 .tfsrEl1 = some 0x190 ∧
    nv2RedirectOffset? m7 .zcrEl1 = some 0x1E0 ∧
    nv2RedirectOffset? m7 .cpacrEl1 = some 0x100 ∧
    nv2RedirectOffset? m7 .sctlrEl1 = some 0x110 ∧
    nv2RedirectOffset? m7 .smcrEl1 = some 0x1F0 ∧
    nv2RedirectOffset? m7 .vbarEl1 = some 0x250 ∧
    nv2RedirectOffset? m5 .vpidrEl2 = nv2RedirectOffset? m7 .vpidrEl2 ∧
    nv2RedirectOffset? mNo .vpidrEl2 = none ∧
    nv2RedirectOffset? mEl2 .vpidrEl2 = none ∧
    nv2RedirectOffset? mEl2 .contextidrEl1 = none ∧
    nv2RedirectAddress? m5 .vpidrEl2 = some 0x70088 ∧
    nv2RedirectAddress? m5 .cntpoffEl2 = some 0x701A8 ∧
    nv2RedirectAddress? m5 .spEl1 = some 0x70240 ∧
    nv2RedirectAddress? m7 .zcrEl1 = some 0x701E0 ∧
    nv2RedirectAddress? m7 .tfsrEl1 = some 0x70190 ∧
    nv2RegRedirect? m5 .tfsrEl2 = some .tfsrEl1 ∧
    nv2RegRedirect? m7 .tfsrEl2 = some .tfsrEl1 ∧
    nv2RegRedirect? mEl2 .tfsrEl2 = none ∧
    nv2RegRedirect? mNo .tfsrEl2 = none := by
  decide +kernel

theorem new_regs_privilege_and_trap_matrix :
    let mEl1 := rtabBase .el1 (hcrNvBit ||| hcrNv2Bit)
    let mEl2 :=
      let m := rtabBase .el2 0
      { m with sys := { m.sys with scrEl3 := scrAtaBit } }
    sysRegClass .tpidrEl2 = .el2 ∧
    sysRegClass .vmpidrEl2 = .el2 ∧
    sysRegClass .cntpoffEl2 = .el2 ∧
    sysRegClass .hcrxEl2 = .el2 ∧
    sysRegClass .hstrEl2 = .el2 ∧
    sysRegClass .tfsrEl2 = .el2 ∧
    sysRegClass .contextidrEl1 = .el1 ∧
    sysRegClass .afsr0El1 = .el1 ∧
    sysRegClass .afsr1El1 = .el1 ∧
    sysRegClass .amairEl1 = .el1 ∧
    sysRegClass .zcrEl1 = .el1 ∧
    sysRegClass .tfsrEl1 = .el1 ∧
    sysRegTrapTarget mEl1 .tpidrEl2 false = .toEl2 ∧
    sysRegTrapTarget mEl1 .tfsrEl2 false = .toEl2 ∧
    sysRegTrapTarget mEl2 .tpidrEl2 false = .none ∧
    sysRegTrapTarget mEl2 .tfsrEl2 false = .none ∧
    sysRegTrapTarget mEl1 .contextidrEl1 false = .none ∧
    sysRegTrapTarget mEl1 .zcrEl1 false = .none ∧
    sysRegTrapTarget (rtabBase .el0 0) .contextidrEl1 false = .toEl1 ∧
    sysRegTrapTarget mEl2 .afsr0El1 true = .none := by
  decide +kernel

theorem nv2_remaining_memory_redirect_nvx5 :
    let hcr := hcrNvBit ||| hcrNv2Bit
    let memV := (Memory.zero.write32 0x2000 (encode (.mrs (x 0) .vpidrEl2)))
      |>.write64 0x70088 0x1234
    let sV := rtabRun (rtabBase .el1 hcr 0x70000 memV)
    let sT := rtabRun (rtabBase .el1 hcr 0x70000
      (Memory.zero.write32 0x2000 (encode (.msr .tpidrEl2 (x 1))))
      0x2000 0x5678)
    let sC := rtabRun (rtabBase .el1 hcr 0x70000
      ((Memory.zero.write32 0x2000 (encode (.mrs (x 0) .cntpoffEl2)))
        |>.write64 0x701A8 0x77))
    let sH := rtabRun (rtabBase .el1 hcr 0x70000
      (Memory.zero.write32 0x2000 (encode (.msr .hcrxEl2 (x 1))))
      0x2000 0x99)
    let sS := rtabRun (rtabBase .el1 hcr 0x70000
      ((Memory.zero.write32 0x2000 (encode (.mrs (x 0) .hstrEl2)))
        |>.write64 0x70080 0x33))
    let sSP := rtabRun (rtabBase .el1 hcr 0x70000
      (Memory.zero.write32 0x2000 (encode (.msr .spEl1 (x 1))))
      0x2000 0x4444)
    let mCtx := { rtabBase .el1 hcr 0x70000
      ((Memory.zero.write32 0x2000 (encode (.mrs (x 0) .contextidrEl1)))
        |>.write64 0x70108 0x999) with
      sys := { (rtabBase .el1 hcr 0x70000).sys with contextidrEl1 := 0xABC } }
    let sCtx := rtabRun mCtx
    sV.cpu.pc = 0x2004 ∧ sV.cpu.getReg (x 0) = 0x1234 ∧
    sV.sys.vpidrEl2 = 0 ∧
    sT.cpu.pc = 0x2004 ∧ sT.cpu.mem.read64 0x70090 = 0x5678 ∧
    sT.sys.tpidrEl2 = 0 ∧
    sC.cpu.pc = 0x2004 ∧ sC.cpu.getReg (x 0) = 0x77 ∧
    sC.sys.cntpoffEl2 = 0 ∧
    sH.cpu.pc = 0x2004 ∧ sH.cpu.mem.read64 0x700A0 = 0x99 ∧
    sH.sys.hcrxEl2 = 0 ∧
    sS.cpu.pc = 0x2004 ∧ sS.cpu.getReg (x 0) = 0x33 ∧
    sSP.cpu.pc = 0x2004 ∧ sSP.cpu.mem.read64 0x70240 = 0x4444 ∧
    sSP.sys.spEl1 = 0 ∧
    sCtx.cpu.pc = 0x2004 ∧ sCtx.cpu.getReg (x 0) = 0xABC ∧
    sCtx.cpu.mem.read64 0x70108 = 0x999 ∧
    sCtx.sys.contextidrEl1 = 0xABC := by
  native_decide

theorem nv2_remaining_memory_redirect_nvx7 :
    let hcr := hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit
    let sCtx := rtabRun (rtabBase .el1 hcr 0x70000
      ((Memory.zero.write32 0x2000 (encode (.mrs (x 0) .contextidrEl1)))
        |>.write64 0x70108 0x1111))
    let sA0 := rtabRun (rtabBase .el1 hcr 0x70000
      (Memory.zero.write32 0x2000 (encode (.msr .afsr0El1 (x 1))))
      0x2000 0x2222)
    let sA1 := rtabRun (rtabBase .el1 hcr 0x70000
      ((Memory.zero.write32 0x2000 (encode (.mrs (x 0) .afsr1El1)))
        |>.write64 0x70130 0x3333))
    let sAm := rtabRun (rtabBase .el1 hcr 0x70000
      (Memory.zero.write32 0x2000 (encode (.msr .amairEl1 (x 1))))
      0x2000 0x4444)
    let sZ := rtabRun (rtabBase .el1 hcr 0x70000
      ((Memory.zero.write32 0x2000 (encode (.mrs (x 0) .zcrEl1)))
        |>.write64 0x701E0 0x3))
    let sTfsr := rtabRun (rtabBase .el1 hcr 0x70000
      (Memory.zero.write32 0x2000 (encode (.msr .tfsrEl1 (x 1))))
      0x2000 0x5555)
    let sV := rtabRun (rtabBase .el1 hcr 0x70000
      (Memory.zero.write32 0x2000 (encode (.msr .vpidrEl2 (x 1))))
      0x2000 0x6666)
    sCtx.cpu.pc = 0x2004 ∧ sCtx.cpu.getReg (x 0) = 0x1111 ∧
    sCtx.sys.contextidrEl1 = 0 ∧
    sCtx.cpu.mem.read64 0x70108 = 0x1111 ∧
    sA0.cpu.pc = 0x2004 ∧ sA0.cpu.mem.read64 0x70128 = 0x2222 ∧
    sA0.sys.afsr0El1 = 0 ∧
    sA1.cpu.pc = 0x2004 ∧ sA1.cpu.getReg (x 0) = 0x3333 ∧
    sA1.sys.afsr1El1 = 0 ∧
    sAm.cpu.pc = 0x2004 ∧ sAm.cpu.mem.read64 0x70148 = 0x4444 ∧
    sAm.sys.amairEl1 = 0 ∧
    sZ.cpu.pc = 0x2004 ∧ sZ.cpu.getReg (x 0) = 0x3 ∧
    sZ.sys.zcrEl1 = 0xF ∧
    sTfsr.cpu.pc = 0x2004 ∧ sTfsr.cpu.mem.read64 0x70190 = 0x5555 ∧
    sTfsr.sys.mte.tfsrEl1 = 0 ∧
    sV.cpu.pc = 0x2004 ∧ sV.cpu.mem.read64 0x70088 = 0x6666 ∧
    sV.sys.vpidrEl2 = 0 := by
  native_decide

theorem tfsr_el2_nv2_register_redirect :
    let hcr := hcrNvBit ||| hcrNv2Bit
    let sW := rtabRun (rtabBase .el1 hcr 0
      (Memory.zero.write32 0x2000 (encode (.msr .tfsrEl2 (x 1))))
      0x2000 0xAA)
    let sR := rtabRun { (rtabBase .el1 hcr 0
        (Memory.zero.write32 0x2000 (encode (.mrs (x 0) .tfsrEl2)))) with
      sys := { (rtabBase .el1 hcr 0).sys with mte := { (rtabBase .el1 hcr 0).sys.mte with tfsrEl1 := 0xBB } } }
    let sEl2 :=
      let m := rtabBase .el2 0 0
        (Memory.zero.write32 0x2000 (encode (.msr .tfsrEl2 (x 1))))
        0x2000 0xCC
      rtabRun { m with sys := { m.sys with scrEl3 := scrAtaBit } }
    let sTrap := rtabRun (rtabBase .el1 0 0
      (Memory.zero.write32 0x2000 (encode (.mrs (x 0) .tfsrEl2))))
    sW.cpu.pc = 0x2004 ∧ sW.sys.mte.tfsrEl1 = 2 ∧
    sW.sys.tfsrEl2 = 0 ∧
    sR.cpu.pc = 0x2004 ∧ sR.cpu.getReg (x 0) = 0xBB ∧
    sEl2.cpu.pc = 0x2004 ∧ sEl2.sys.tfsrEl2 = 0 ∧
    sEl2.sys.mte.tfsrEl1 = 0 ∧
    sTrap.sys.currentEl = .el2 ∧ sTrap.cpu.pc = 0x800400 ∧
    sTrap.sys.elrEl2 = 0x2004 ∧
    sTrap.sys.esrEl2 = esrForSysRegTrap .tfsrEl2 false (x 0) := by
  native_decide

theorem new_regs_el2_direct_rw :
    let m0 := rtabBase .el2 0
    let w1 := writeSysReg m0 .tpidrEl2 0x1111
    let w2 := writeSysReg w1 .vmpidrEl2 0x2222
    let w3 := writeSysReg w2 .cntpoffEl2 0x3333
    let w4 := writeSysReg w3 .hcrxEl2 0x4444
    let w5 := writeSysReg w4 .hstrEl2 0x5555
    let w6 := writeSysReg w5 .tfsrEl2 0x6666
    let w7 := writeSysReg w6 .contextidrEl1 0x7777
    let w8 := writeSysReg w7 .afsr0El1 0x8888
    let w9 := writeSysReg w8 .afsr1El1 0x9999
    let w10 := writeSysReg w9 .amairEl1 0xAAAA
    let w11 := writeSysReg w10 .zcrEl1 0xBBBB
    let w12 := writeSysReg w11 .tfsrEl1 0xCCCC
    readSysReg w12 .tpidrEl2 = 0x1111 ∧
    readSysReg w12 .vmpidrEl2 = 0x2222 ∧
    readSysReg w12 .cntpoffEl2 = 0x3333 ∧
    readSysReg w12 .hcrxEl2 = 0x4444 ∧
    readSysReg w12 .hstrEl2 = 0x5555 ∧
    readSysReg w12 .tfsrEl2 = 2 ∧
    readSysReg w12 .contextidrEl1 = 0x7777 ∧
    readSysReg w12 .afsr0El1 = 0x8888 ∧
    readSysReg w12 .afsr1El1 = 0x9999 ∧
    readSysReg w12 .amairEl1 = 0xAAAA ∧
    readSysReg w12 .zcrEl1 = 0xB ∧
    readSysReg w12 .tfsrEl1 = 0 := by
  native_decide
