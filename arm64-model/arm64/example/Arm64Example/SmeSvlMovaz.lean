-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! SME RDSVL/ADDSVL/ADDSPL scalar streaming-VL instructions and SME2/SME2.1
    multi-vector array-form MOVAZ (read ZA vector groups and zero them). -/

def ssvState (maskLen : UInt64) (baseVl : Nat := 512) : State :=
  { pc := 0x2000
    sp := 0x2000
    sve := { vl := baseVl }
    smcrEl1 := smcrEzt0Bit ||| (maskLen &&& smcrLenMask) }

def ssvRun (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem sme_svl_instruction_encodings :
    encode (.vFp (.misc (.smeZtOp (.rdSvl (x 5) 1)))) = 0x04BF5825 ∧
    encode (.vFp (.misc (.smeZtOp (.rdSvl (x 5) 63)))) = 0x04BF5FE5 ∧
    encode (.vFp (.misc (.smeZtOp (.addSvl (x 2) (x 1) 1)))) = 0x04215822 ∧
    encode (.vFp (.misc (.smeZtOp (.addSpl (x 2) (x 1) 1)))) = 0x04615822 ∧
    decode? 0x04BF5825 = some (.vFp (.misc (.smeZtOp (.rdSvl (x 5) 1)))) ∧
    decode? 0x04215822 = some (.vFp (.misc (.smeZtOp (.addSvl (x 2) (x 1) 1)))) ∧
    decode? 0x04615822 = some (.vFp (.misc (.smeZtOp (.addSpl (x 2) (x 1) 1)))) ∧
    decode? (encode (.vFp (.misc (.smeZtOp (.rdSvl (x 9) 63))))) =
      some (.vFp (.misc (.smeZtOp (.rdSvl (x 9) 63)))) ∧
    decode? (encode (.vFp (.misc (.smeZtOp (.addSvl (x 31) (x 31) 2))))) =
      some (.vFp (.misc (.smeZtOp (.addSvl (x 31) (x 31) 2)))) := by
  decide +kernel

def ssvX1State : State :=
  { ssvState 0 512 with
      regs := RegFile.zero.set (x 1) 0x1000 }

theorem sme_svl_scalar_semantics :
    let r1 := ssvRun (ssvState 0 512) (.vFp (.misc (.smeZtOp (.rdSvl (x 5) 1))))
    let rn := ssvRun (ssvState 0 512) (.vFp (.misc (.smeZtOp (.rdSvl (x 5) 63))))
    let r3 := ssvRun (ssvState 3 512) (.vFp (.misc (.smeZtOp (.rdSvl (x 5) 1))))
    let rw := ssvRun (ssvState 1 512) (.vFp (.misc (.smeZtOp (.rdSvl (x 5) 1))))
    let a1 := ssvRun ssvX1State (.vFp (.misc (.smeZtOp (.addSvl (x 2) (x 1) 1))))
    let an := ssvRun ssvX1State (.vFp (.misc (.smeZtOp (.addSvl (x 2) (x 1) 63))))
    let asp := ssvRun ({ ssvState 0 512 with sp := 0x2000 })
      (.vFp (.misc (.smeZtOp (.addSvl (x 31) (x 31) 1))))
    let p1 := ssvRun ssvX1State (.vFp (.misc (.smeZtOp (.addSpl (x 2) (x 1) 1))))
    let pn := ssvRun ssvX1State (.vFp (.misc (.smeZtOp (.addSpl (x 2) (x 1) 63))))
    r1.getReg (x 5) = 16 ∧ r1.pc = 0x2004 ∧
    rn.getReg (x 5) = 0xFFFFFFFFFFFFFFF0 ∧
    r3.getReg (x 5) = 64 ∧ rw.getReg (x 5) = 32 ∧
    a1.getReg (x 2) = 0x1010 ∧ an.getReg (x 2) = 0x0FF0 ∧
    asp.sp = 0x2010 ∧
    p1.getReg (x 2) = 0x1002 ∧ pn.getReg (x 2) = 0x0FFE := by
  native_decide

def ssvSystemState (smcr cpacr : UInt64) (sm za : Bool) : MachineState :=
  { cpu := { pc := 0x2000,
             mem := Memory.zero.write32 0x2000
               (encode (.vFp (.misc (.smeZtOp (.rdSvl (x 5) 1))))),
             sve := { vl := 512 },
             sme := { sm := sm, zaActive := za } }
    sys := { currentEl := .el1, pstate := { el := .el1, spSel := true, i := true },
             cpacrEl1 := cpacr, cptrEl3 := 0x1100, smcrEl1 := smcr,
             smcrEl2 := 0x4000000F, smcrEl3 := 0x4000000F,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def ssvSystemRun (m : MachineState) : MachineState :=
  match stepSystem m with
  | .running m' => m'
  | _ => {}

theorem sme_rd_svl_system_path :
    let len0 := ssvSystemRun (ssvSystemState 0x40000000 0x03330000 true false)
    let len1 := ssvSystemRun (ssvSystemState 0x40000001 0x03330000 true false)
    let denied := ssvSystemRun (ssvSystemState 0x40000000 0 true false)
    len0.cpu.getReg (x 5) = 16 ∧ len0.cpu.sve.vl = 512 ∧ len0.cpu.pc = 0x2004 ∧
    len0.sys.currentEl = .el1 ∧
    len1.cpu.getReg (x 5) = 32 ∧ len1.cpu.sve.vl = 512 ∧ len1.cpu.pc = 0x2004 ∧
    denied.cpu.getReg (x 5) = 0 ∧ denied.sys.currentEl = .el1 ∧
    denied.cpu.pc = 0x400200 ∧ denied.sys.elrEl1 = 0x2000 ∧
    denied.sys.esrEl1 = esrForSmeAccessTrap .accessTrap := by
  native_decide

def movazRow (r : Nat) : ZReg :=
  let rec go : Nat → ZReg → ZReg
    | 0, acc => acc
    | k + 1, acc => go k (acc.setLane 8 k (UInt64.ofNat (r * 16 + k)))
  go 16 ZReg.zero

def movazSme : SmeState :=
  { sm := true, zaActive := true, za := fun j =>
      if j.val < 32 then movazRow j.val else ZReg.zero }

theorem sme_movaz_array_encodings :
    encode (.vFp (.misc (.smeZtOp (.movazArray 2 (x 8) 0 (x 2))))) =
      0xC0060A02 ∧
    encode (.vFp (.misc (.smeZtOp (.movazArray 4 (x 10) 3 (x 8))))) =
      0xC0064E68 ∧
    decode? 0xC0060A02 =
      some (.vFp (.misc (.smeZtOp (.movazArray 2 (x 8) 0 (x 2))))) ∧
    decode? 0xC0064E68 =
      some (.vFp (.misc (.smeZtOp (.movazArray 4 (x 10) 3 (x 8))))) ∧
    decode? (encode (.vFp (.misc (.smeZtOp (.movazArray 2 (x 11) 7 (x 30)))))) =
      some (.vFp (.misc (.smeZtOp (.movazArray 2 (x 11) 7 (x 30))))) := by
  decide +kernel

theorem sme_movaz_array_semantics :
    let (s2, m2) := smeArrayMovaz 128 2 1 0 2
      ({ vl := 128 } : SveState) movazSme
    let (s4, m4) := smeArrayMovaz 128 4 2 3 8
      ({ vl := 128 } : SveState) movazSme
    let (s256, m256) := smeArrayMovaz 256 2 1 2 2
      ({ vl := 256 } : SveState) movazSme
    (s2.getZ (x 2)).getLane 8 0 = 0x10 ∧
    (s2.getZ (x 2)).getLane 8 15 = 0x1F ∧
    (s2.getZ (x 3)).getLane 8 0 = 0x90 ∧
    (s2.getZ (x 3)).getLane 8 15 = 0x9F ∧
    (smeGetRow m2 1).getLane 8 0 = 0 ∧
    (smeGetRow m2 9).getLane 8 0 = 0 ∧
    (smeGetRow m2 0).getLane 8 0 = 0 ∧
    (smeGetRow m2 8).getLane 8 0 = 0x80 ∧
    (smeGetRow m2 2).getLane 8 0 = 0x20 ∧
    (s4.getZ (x 8)).getLane 8 0 = 0x10 ∧
    (s4.getZ (x 9)).getLane 8 0 = 0x50 ∧
    (s4.getZ (x 10)).getLane 8 0 = 0x90 ∧
    (s4.getZ (x 11)).getLane 8 0 = 0xD0 ∧
    (smeGetRow m4 1).getLane 8 0 = 0 ∧
    (smeGetRow m4 5).getLane 8 0 = 0 ∧
    (smeGetRow m4 9).getLane 8 0 = 0 ∧
    (smeGetRow m4 13).getLane 8 0 = 0 ∧
    (smeGetRow m4 12).getLane 8 0 = 0xC0 ∧
    (s256.getZ (x 2)).getLane 8 0 = 0x30 ∧
    (s256.getZ (x 3)).getLane 8 0 = 0x30 ∧
    (smeGetRow m256 3).getLane 8 0 = 0 ∧
    (smeGetRow m256 19).getLane 8 0 = 0 ∧
    (smeGetRow m256 3).getLane 8 15 = 0 := by
  native_decide

theorem sme_movaz_array_exec :
    let st : State :=
      { pc := 0x2000
        regs := RegFile.zero.set (x 10) 2
        sve := { vl := 128 }
        sme := movazSme }
    let s := ssvRun st (.vFp (.misc (.smeZtOp (.movazArray 4 (x 10) 3 (x 8)))))
    s.pc = 0x2004 ∧ s.sve.vl = 128 ∧
    (s.sve.getZ (x 8)).getLane 8 0 = 0x10 ∧
    (s.sve.getZ (x 11)).getLane 8 0 = 0xD0 ∧
    (smeGetRow s.sme 1).getLane 8 0 = 0 ∧
    (smeGetRow s.sme 13).getLane 8 0 = 0 ∧
    (smeGetRow s.sme 0).getLane 8 0 = 0 := by
  native_decide

def movazSysState (za : Bool) : MachineState :=
  { cpu := { pc := 0x2000,
             regs := RegFile.zero.set (x 8) 1,
             mem := Memory.zero.write32 0x2000
               (encode (.vFp (.misc (.smeZtOp (.movazArray 2 (x 8) 0 (x 2)))))),
             sve := { vl := 128 },
             sme := if za then movazSme else { sm := true, zaActive := false } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := 0x03330000, cptrEl3 := 0x1100,
             smcrEl1 := 0x4000000F,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

theorem sme_movaz_array_system_access_and_exec :
    let deny := ssvSystemRun (movazSysState false)
    let allow := ssvSystemRun (movazSysState true)
    deny.sys.currentEl = .el1 ∧ deny.cpu.pc = 0x400000 ∧
    deny.sys.elrEl1 = 0x2000 ∧ deny.sys.esrEl1 = 0x76000003 ∧
    allow.sys.currentEl = .el1 ∧ allow.cpu.pc = 0x2004 ∧
    (allow.cpu.sve.getZ (x 2)).getLane 8 0 = 0x10 ∧
    (allow.cpu.sve.getZ (x 3)).getLane 8 0 = 0x90 ∧
    (smeGetRow allow.cpu.sme 1).getLane 8 0 = 0 ∧
    (smeGetRow allow.cpu.sme 9).getLane 8 0 = 0 ∧
    (smeGetRow allow.cpu.sme 8).getLane 8 0 = 0x80 := by
  native_decide
