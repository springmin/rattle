-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! FEAT_CSV2/FEAT_CSV2p2/FEAT_PCDPHINT/FEAT_SPE system hints:
    corrected ESB Hint #16 encoding and DSE synchronization, PSB CSYNC,
    CSDB, CLRBHB, STSHH KEEP/STRM and SSBB/PSSBB barrier aliases. -/

theorem system_hint_encodings :
    esbEncoding = 0xD503221F ∧
    encode (.vFp (.misc (.hint 16))) = 0xD503221F ∧
    decode? 0xD503221F = some (.vFp (.misc (.hint 16))) ∧
    psbEncoding = 0xD503223F ∧
    encode (.vFp (.misc (.hint 17))) = 0xD503223F ∧
    decode? 0xD503223F = some (.vFp (.misc (.hint 17))) ∧
    csdbEncoding = 0xD503229F ∧
    encode (.vFp (.misc (.hint 20))) = 0xD503229F ∧
    decode? 0xD503229F = some (.vFp (.misc (.hint 20))) ∧
    clrbhbEncoding = 0xD50322DF ∧
    encode (.vFp (.misc (.hint 22))) = 0xD50322DF ∧
    decode? 0xD50322DF = some (.vFp (.misc (.hint 22))) ∧
    stshhKeepEncoding = 0xD503261F ∧
    encode (.vFp (.misc (.hint 48))) = 0xD503261F ∧
    decode? 0xD503261F = some (.vFp (.misc (.hint 48))) ∧
    stshhStrmEncoding = 0xD503263F ∧
    encode (.vFp (.misc (.hint 49))) = 0xD503263F ∧
    decode? 0xD503263F = some (.vFp (.misc (.hint 49))) ∧
    ssbbEncoding = 0xD503309F ∧
    encode (.vFp (.misc (.barrierOp .dsb 0))) = 0xD503309F ∧
    decode? 0xD503309F = some (.vFp (.misc (.barrierOp .dsb 0))) ∧
    pssbbEncoding = 0xD503349F ∧
    encode (.vFp (.misc (.barrierOp .dsb 4))) = 0xD503349F ∧
    decode? 0xD503349F = some (.vFp (.misc (.barrierOp .dsb 4))) := by
  decide +kernel

def shRun (s : State) (w : UInt32) : State :=
  let s0 := { s with pc := 0x2000,
                     mem := Memory.write32 s.mem 0x2000 w }
  match step s0 with
  | .running s' => s'
  | _ => {}

theorem system_hints_pure_exec :
    let s0 : State :=
      { pc := 0x2000, sp := 0x12345678,
        flags := { n := true, z := false, c := true, v := false },
        regs := (RegFile.zero.set (x 2) 0xCAFEBABE).set (x 5) 0x1234 }
    let rPsb := shRun s0 psbEncoding
    let rCsdb := shRun s0 csdbEncoding
    let rClrbhb := shRun s0 clrbhbEncoding
    let rStshhKeep := shRun s0 stshhKeepEncoding
    let rStshhStrm := shRun s0 stshhStrmEncoding
    let rSsbb := shRun s0 ssbbEncoding
    let rPssbb := shRun s0 pssbbEncoding
    rPsb.pc = 0x2004 ∧ rPsb.getReg (x 2) = 0xCAFEBABE ∧
    rPsb.getReg (x 5) = 0x1234 ∧ rPsb.sp = 0x12345678 ∧
    rCsdb.pc = 0x2004 ∧ rCsdb.getReg (x 2) = 0xCAFEBABE ∧
    rClrbhb.pc = 0x2004 ∧ rClrbhb.getReg (x 2) = 0xCAFEBABE ∧
    rStshhKeep.pc = 0x2004 ∧ rStshhKeep.getReg (x 2) = 0xCAFEBABE ∧
    rStshhStrm.pc = 0x2004 ∧ rStshhStrm.getReg (x 2) = 0xCAFEBABE ∧
    rSsbb.pc = 0x2004 ∧ rSsbb.getReg (x 2) = 0xCAFEBABE ∧
    rPssbb.pc = 0x2004 ∧ rPssbb.getReg (x 2) = 0xCAFEBABE ∧
    rPsb.flags = s0.flags ∧ rSsbb.flags = s0.flags := by
  native_decide

def shState (scr : UInt64) (a : Bool) (w : UInt32) : MachineState :=
  { cpu := { pc := 0x2000, mem := Memory.write32 Memory.zero 0x2000 w }
    sys := { currentEl := .el1,
             pstate := { el := .el1, spSel := true, a := a,
                         i := true, f := true },
             scrEl3 := scr, vbarEl1 := 0x400000 } }

def shRunM (m : MachineState) : MachineState :=
  match stepSystemWithSysRegs m with
  | .running m' => m'
  | _ => {}

theorem system_esb_vs_psb_exec :
    let scr := scrEnDseBit ||| scrDseBit ||| scrEaBit
    let rEsbMasked := shRunM (shState scr true esbEncoding)
    let rPsbMasked := shRunM (shState scr true psbEncoding)
    rEsbMasked.cpu.pc = 0x2004 ∧
    rEsbMasked.sys.currentEl = .el1 ∧
    (rEsbMasked.sys.scrEl3 &&& scrDseBit) = 0 ∧
    rPsbMasked.cpu.pc = 0x2004 ∧
    rPsbMasked.sys.currentEl = .el1 ∧
    (rPsbMasked.sys.scrEl3 &&& scrDseBit) ≠ 0 := by
  native_decide
