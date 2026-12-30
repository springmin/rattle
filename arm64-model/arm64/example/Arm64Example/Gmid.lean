-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! GMID_EL1 system register and variable-size LDGM/STGM tag blocks. -/

def gmidState : State :=
  { pc := 0x2000, mteEnabled := true }

def gmidRun (st : State) (i : Instr) : State :=
  match exec st i with
  | .running s' => s'
  | _ => {}

def gmMem (kind : MteMemKind) (rt rn : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.mteMem kind false false 0 rt rn)))

theorem gmid_sysreg_encoding_rw :
    encode (.mrs (x 0) .gmidEl1) = 0xD5390080 ∧
    encode (.mrs (x 7) .gmidEl1) = 0xD5390087 ∧
    decode? 0xD5390080 = some (.mrs (x 0) .gmidEl1) ∧
    decode? 0xD5390087 = some (.mrs (x 7) .gmidEl1) ∧
    readSysReg ({} : MachineState) .gmidEl1 = 4 ∧
    readSysReg (writeSysReg ({} : MachineState) .gmidEl1 6) .gmidEl1 = 4 ∧
    sysRegClass .gmidEl1 = .el1 ∧
    gmidBlockBytesOf 3 = 32 ∧
    gmidBlockBytesOf 4 = 64 ∧
    gmidBlockBytesOf 5 = 128 ∧
    gmidBlockBytesOf 6 = 256 := by
  decide +kernel

theorem gmid_ldgm_stgm_blocks :
    let s3 : State := { gmidState with gmidEl1 := 3 }
    let r3s := gmidRun ((s3.setReg (x 0) 0x98).setReg (x 1) 0x5000)
      (gmMem .stgm (x 0) (x 1))
    let r3l := gmidRun (r3s.setReg (x 1) 0x5000) (gmMem .ldgm (x 2) (x 1))
    let s5 : State := { gmidState with gmidEl1 := 5 }
    let w5 : UInt64 := 0x7654321000000000
    let r5s := gmidRun ((s5.setReg (x 0) w5).setReg (x 1) 0x5080)
      (gmMem .stgm (x 0) (x 1))
    let r5l := gmidRun (r5s.setReg (x 1) 0x5080) (gmMem .ldgm (x 2) (x 1))
    let s6 : State := { gmidState with gmidEl1 := 6 }
    let w6 : UInt64 := 0xFEDCBA9876543210
    let r6s := gmidRun ((s6.setReg (x 0) w6).setReg (x 1) 0x5000)
      (gmMem .stgm (x 0) (x 1))
    let r6l := gmidRun (r6s.setReg (x 1) 0x5000) (gmMem .ldgm (x 2) (x 1))
    r3l.getReg (x 2) = 0x98 ∧
    r3s.getMteTag 0x5000 = 8 ∧
    r3s.getMteTag 0x5010 = 9 ∧
    r3s.getMteTag 0x5020 = 0 ∧
    r5l.getReg (x 2) = w5 ∧
    r5s.getMteTag 0x5080 = 0 ∧
    r5s.getMteTag 0x50F0 = 7 ∧
    r5s.getMteTag 0x5100 = 0 ∧
    r6l.getReg (x 2) = w6 ∧
    r6s.getMteTag 0x5000 = 0 ∧
    r6s.getMteTag 0x50F0 = 0xF ∧
    r6s.getMteTag 0x5100 = 0 := by
  native_decide
