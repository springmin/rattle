-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! ZCR_EL2/ZCR_EL3: system-register encodings, decode/encode round trips,
    write masks, EL2/EL3 privilege traps, VHE ZCR_EL1 redirect and effective
    non-streaming SVE vector length selection. -/

def zcrVlState (el : ExceptionLevel) (hcr z1 z2 z3 : UInt64) (vl : Nat) :
    MachineState :=
  { ({ } : MachineState) with
      cpu := { ({ } : State) with sve := { vl := vl } }
      sys := { ({ } : MachineState).sys with
        currentEl := el, hcrEl2 := hcr, zcrEl1 := z1 }
      zcrEl2 := z2
      zcrEl3 := z3 }

theorem zcr_el2_el3_encodings :
    encode (.mrs (x 0) .zcrEl2) = 0xD53C1200 ∧
    encode (.msr .zcrEl2 (x 1)) = 0xD51C1201 ∧
    encode (.mrs (x 0) .zcrEl3) = 0xD53E1200 ∧
    encode (.msr .zcrEl3 (x 1)) = 0xD51E1201 ∧
    decode? 0xD53C1200 = some (.mrs (x 0) .zcrEl2) ∧
    decode? 0xD51C1201 = some (.msr .zcrEl2 (x 1)) ∧
    decode? 0xD53E1200 = some (.mrs (x 0) .zcrEl3) ∧
    decode? 0xD51E1201 = some (.msr .zcrEl3 (x 1)) := by
  decide +kernel

theorem zcr_el2_el3_write_masks_and_vhe_redirect :
    readSysReg ({} : MachineState) .zcrEl2 = 0xF ∧
    readSysReg ({} : MachineState) .zcrEl3 = 0xF ∧
    (writeSysReg ({} : MachineState) .zcrEl2 0xFFFFFFFF).zcrEl2 = 0xF ∧
    (writeSysReg ({} : MachineState) .zcrEl3 0x3).zcrEl3 = 0x3 ∧
    vheSysRegRedirect (zcrVlState .el2 hcrE2hBit 0xF 0xF 0xF 512) .zcrEl1 =
      .zcrEl2 ∧
    (writeSysReg (zcrVlState .el2 hcrE2hBit 0xF 0xF 0xF 512)
      .zcrEl1 0x2).zcrEl2 = 2 ∧
    (writeSysReg (zcrVlState .el2 hcrE2hBit 0xF 0xF 0xF 512)
      .zcrEl1 0x2).sys.zcrEl1 = 0xF ∧
    readSysReg (writeSysReg
      (zcrVlState .el2 hcrE2hBit 0xF 0xF 0xF 512) .zcrEl1 0x2) .zcrEl1 = 2 := by
  decide +kernel

theorem zcr_el2_el3_privilege_matrix :
    sysRegClass .zcrEl2 = .el2 ∧
    sysRegClass .zcrEl3 = .el3 ∧
    sysRegTrapTarget (zcrVlState .el1 0 0 0 0 128) .zcrEl2 false = .toEl2 ∧
    sysRegTrapTarget (zcrVlState .el1 0 0 0 0 128) .zcrEl3 false = .toEl3 ∧
    sysRegTrapTarget (zcrVlState .el2 0 0 0 0 128) .zcrEl2 false = .none ∧
    sysRegTrapTarget (zcrVlState .el2 0 0 0 0 128) .zcrEl3 false = .toEl3 := by
  decide +kernel

theorem zcr_el2_el3_effective_vl :
    effectiveNonStreamingVl (zcrVlState .el2 0 0 0 0 512) = 128 ∧
    effectiveNonStreamingVl (zcrVlState .el2 0 0 1 0 512) = 256 ∧
    effectiveNonStreamingVl (zcrVlState .el1 0 1 0 0 512) = 256 ∧
    effectiveNonStreamingVl (zcrVlState .el3 0 0 0 2 512) = 384 ∧
    effectiveNonStreamingVl
      (zcrVlState .el0 (hcrE2hBit ||| hcrTgeBit) 0 2 0 1024) = 384 ∧
    effectiveNonStreamingVl (zcrVlState .el0 hcrE2hBit 3 0 0 1024) = 512 := by
  decide +kernel
