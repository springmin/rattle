-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! PAuth hint aliases (PACIASP/PACIBSP/AUTIASP/AUTIBSP, *1716, *Z,
    XPACLRI) and branch-authentication instructions (BRAA/BRAB/BLRAA/BLRAB,
    zero-modifier aliases, RETAA/RETAB, ERETAA/ERETAB). -/

def pa (op : PauthOp) (rd rn rm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.pauth op rd rn rm)))

def pb (op : PauthBranchOp) (rn rm : Reg) : Instr :=
  .vFp (.misc (.smeZtOp (.pauthBranch op rn rm)))

def pr (isEret isKeyB : Bool) : Instr :=
  .vFp (.misc (.smeZtOp (.pauthRet isEret isKeyB)))

def pauthHintSamples : List (Instr × UInt32) :=
  [ (pa .pacia1716 (x 17) (x 16) (x 0), 0xD503211F)
  , (pa .pacib1716 (x 17) (x 16) (x 0), 0xD503215F)
  , (pa .autia1716 (x 17) (x 16) (x 0), 0xD503219F)
  , (pa .autib1716 (x 17) (x 16) (x 0), 0xD50321DF)
  , (pa .paciasp (x 30) (x 31) (x 0), 0xD503233F)
  , (pa .pacibsp (x 30) (x 31) (x 0), 0xD503237F)
  , (pa .autiasp (x 30) (x 31) (x 0), 0xD50323BF)
  , (pa .autibsp (x 30) (x 31) (x 0), 0xD50323FF)
  , (pa .paciaz (x 30) (x 0) (x 0), 0xD503231F)
  , (pa .pacibz (x 30) (x 0) (x 0), 0xD503235F)
  , (pa .autiaz (x 30) (x 0) (x 0), 0xD503239F)
  , (pa .autibz (x 30) (x 0) (x 0), 0xD50323DF)
  , (pa .xpaclri (x 30) (x 0) (x 0), 0xD50320FF)
  ]

def pauthBranchSamples : List (Instr × UInt32) :=
  [ (pb .braa (x 5) (x 6), 0xD71F08A6)
  , (pb .brab (x 5) (x 6), 0xD71F0CA6)
  , (pb .blraa (x 5) (x 6), 0xD73F08A6)
  , (pb .blrab (x 5) (x 6), 0xD73F0CA6)
  , (pb .braaz (x 5) (x 31), 0xD61F08BF)
  , (pb .brabz (x 5) (x 31), 0xD61F0CBF)
  , (pb .blraaz (x 5) (x 31), 0xD63F08BF)
  , (pb .blrabz (x 5) (x 31), 0xD63F0CBF)
  , (pr false false, 0xD65F0BFF)
  , (pr false true, 0xD65F0FFF)
  , (pr true false, 0xD69F0BFF)
  , (pr true true, 0xD69F0FFF)
  ]

theorem pauth_hint_and_branch_encodings :
    pauthHintSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    pauthBranchSamples.all (fun p =>
      decide (encode p.1 = p.2) && decide (decode? p.2 = some p.1)) = true ∧
    encode (pa .paciasp (x 0) (x 0) (x 0)) = 0xD503233F ∧
    encode (pb .braa (x 0) (x 1)) = 0xD71F0801 ∧
    encode (pb .blrabz (x 0) (x 31)) = 0xD63F0C1F ∧
    encode (pr false false) = 0xD65F0BFF ∧
    encode (pr true true) = 0xD69F0FFF := by
  decide +kernel

def pauthBranchKeys (enIA enIB enDA enDB : Bool) : PauthState :=
  { apiaLo := 0x1111222233334444, apiaHi := 0xAAAABBBBCCCCDDDD
    apibLo := 0x5555666677778888, apibHi := 0xEEEEFFFF00001111
    apdaLo := 0x2222333344445555, apdaHi := 0xBBBBCCCCDDDDEEEE
    apdbLo := 0x6666777788889999, apdbHi := 0xFFFF000011112222
    apgaLo := 0x13579BDF2468ACE0, apgaHi := 0xFEDCBA9876543210
    enIA := enIA, enIB := enIB, enDA := enDA, enDB := enDB }

abbrev pauthHintState (enIA enIB : Bool) (ptr modv : UInt64) : State :=
  { pc := 0x2000, sp := modv
    pauth := pauthBranchKeys enIA enIB true true
    regs := ((RegFile.zero.set (x 30) ptr).set (x 16) modv).set
      (x 17) ptr }

def pauthRunI (s : State) (i : Instr) : State :=
  match exec s i with
  | .running s' => s'
  | _ => {}

theorem pauth_hint_exec :
    let ptr : UInt64 := 0x0000123456789ABC
    let modv : UInt64 := 0x0000000012345678
    let kh := (pauthBranchKeys true true true true).apiaHi
    let kl := (pauthBranchKeys true true true true).apiaLo
    let kbH := (pauthBranchKeys true true true true).apibHi
    let kbL := (pauthBranchKeys true true true true).apibLo
    let s0 := pauthHintState true true ptr modv
    let spSign := pauthRunI s0 (pa .paciasp (x 30) (x 31) (x 0))
    let spAuth := pauthRunI spSign (pa .autiasp (x 30) (x 31) (x 0))
    let spStrip := pauthRunI spSign (pa .xpaclri (x 30) (x 0) (x 0))
    let zSign := pauthRunI s0 (pa .paciaz (x 30) (x 0) (x 0))
    let zAuth := pauthRunI zSign (pa .autiaz (x 30) (x 0) (x 0))
    let s1716 := pauthRunI s0 (pa .pacia1716 (x 17) (x 16) (x 0))
    let s1716Auth := pauthRunI s1716 (pa .autia1716 (x 17) (x 16) (x 0))
    let sB := pauthRunI s0 (pa .pacibsp (x 30) (x 31) (x 0))
    let sBAuth := pauthRunI sB (pa .autibsp (x 30) (x 31) (x 0))
    let sDis := pauthRunI (pauthHintState false false ptr modv)
      (pa .paciasp (x 30) (x 31) (x 0))
    spSign.getReg (x 30) = pauthAddPac ptr modv kh kl ∧
    spSign.getReg (x 30) ≠ ptr ∧
    spAuth.getReg (x 30) = ptr ∧
    spStrip.getReg (x 30) = ptr ∧
    zSign.getReg (x 30) = pauthAddPac ptr 0 kh kl ∧
    zAuth.getReg (x 30) = ptr ∧
    s1716.getReg (x 17) = pauthAddPac ptr modv kh kl ∧
    s1716Auth.getReg (x 17) = ptr ∧
    sB.getReg (x 30) = pauthAddPac ptr modv kbH kbL ∧
    sBAuth.getReg (x 30) = ptr ∧
    sDis.getReg (x 30) = ptr := by
  native_decide

abbrev pauthBranchState (enIA enIB : Bool) (pc sp : UInt64)
    (rnVal rmVal : UInt64) : State :=
  { pc := pc, sp := sp
    pauth := pauthBranchKeys enIA enIB true true
    regs := ((RegFile.zero.set (x 0) rnVal).set (x 1) rmVal).set
      (x 30) rnVal }

theorem pauth_branch_auth_exec :
    let ptr : UInt64 := 0x0000123456789ABC
    let modv : UInt64 := 0x0000000012345678
    let k := pauthBranchKeys true true true true
    let signedA := pauthAddPac ptr modv k.apiaHi k.apiaLo
    let signedA0 := pauthAddPac ptr 0 k.apiaHi k.apiaLo
    let signedB := pauthAddPac ptr modv k.apibHi k.apibLo
    let sA := pauthBranchState true true 0x2000 0x7FFF0000 signedA modv
    let bra := pauthRunI sA (pb .braa (x 0) (x 1))
    let blr := pauthRunI sA (pb .blraa (x 0) (x 1))
    let zBra := pauthRunI
      (pauthBranchState true true 0x2000 0x7FFF0000 signedA0 0x1234)
      (pb .braaz (x 0) (x 31))
    let sB := pauthBranchState true true 0x2000 0x7FFF0000 signedB modv
    let braB := pauthRunI sB (pb .brab (x 0) (x 1))
    let blrB := pauthRunI sB (pb .blrab (x 0) (x 1))
    let bad := pauthRunI
      (pauthBranchState true true 0x2000 0x7FFF0000 signedA 0)
      (pb .braa (x 0) (x 1))
    let raw := pauthBranchState false false 0x2000 0x7FFF0000 ptr modv
    let off := pauthRunI raw (pb .blraa (x 0) (x 1))
    let retS := pauthBranchState true true 0x2000 modv signedA 0
    let ret := pauthRunI retS (pr false false)
    let retB := pauthRunI
      (pauthBranchState true true 0x2000 modv signedB 0) (pr false true)
    bra.pc = ptr ∧
    blr.pc = ptr ∧
    blr.getReg (x 30) = 0x2004 ∧
    zBra.pc = ptr ∧
    braB.pc = ptr ∧
    blrB.pc = ptr ∧
    blrB.getReg (x 30) = 0x2004 ∧
    bad.pc = pauthAuthPointer signedA 0 k.apiaHi k.apiaLo 0 ∧
    bad.pc ≠ ptr ∧
    off.pc = ptr ∧
    off.getReg (x 30) = 0x2004 ∧
    ret.pc = ptr ∧
    retB.pc = ptr := by
  native_decide

abbrev pauthEretState (w : UInt32) (hcr scr sctlr : UInt64)
    (elr sp : UInt64) : MachineState :=
  { cpu := { pc := 0x2000, sp := sp
             mem := Memory.write32 Memory.zero 0x2000 w
             regs := ((RegFile.zero.set (x 0) elr).set (x 1) sp)
             pauth := pauthBranchKeys false false false false }
    sys := { currentEl := .el1,
             pstate := { el := .el1, i := true },
             spsrEl1 := { el := .el0, i := false },
             elrEl1 := elr, vbarEl1 := 0x400000,
             vbarEl2 := 0x800000, vbarEl3 := 0x600000,
             hcrEl2 := hcr, scrEl3 := scr, sctlrEl1 := sctlr } }

theorem pauth_eret_branch_exec_and_traps :
    let ptr : UInt64 := 0x0000123456789ABC
    let modv : UInt64 := 0x0000000012345678
    let k := pauthBranchKeys true true true true
    let signedA := pauthAddPac ptr modv k.apiaHi k.apiaLo
    let signedB := pauthAddPac ptr modv k.apibHi k.apibLo
    let wEretA := encode (pr true false)
    let wEretB := encode (pr true true)
    let okA : MachineState := match
      stepSystemWithSysRegs
        (pauthEretState wEretA hcrApiBit scrApiBit sctlrEnIaBit signedA modv) with
      | .running m => m | _ => {}
    let okB : MachineState := match
      stepSystemWithSysRegs
        (pauthEretState wEretB hcrApiBit scrApiBit (sctlrEnIaBit ||| sctlrEnIbBit)
          signedB modv) with
      | .running m => m | _ => {}
    let trapEl2 : MachineState := match
      stepSystemWithSysRegs
        (pauthEretState wEretA 0 scrApiBit sctlrEnIaBit signedA modv) with
      | .running m => m | _ => {}
    let wBra := encode (pb .braa (x 0) (x 1))
    let braTrap : MachineState := match
      stepSystemWithSysRegs
        (pauthEretState wBra 0 scrApiBit sctlrEnIaBit signedA modv) with
      | .running m => m | _ => {}
    let wBraOff := wBra
    let braOff : MachineState := match
      stepSystemWithSysRegs
        (pauthEretState wBraOff 0 0 0 ptr modv) with
      | .running m => m | _ => {}
    okA.cpu.pc = ptr ∧
    okA.sys.currentEl = .el0 ∧
    okA.cpu.sp = modv ∧
    okB.cpu.pc = ptr ∧
    okB.sys.currentEl = .el0 ∧
    trapEl2.sys.currentEl = .el2 ∧
    trapEl2.cpu.pc = 0x800400 ∧
    trapEl2.sys.esrEl2 = esrForPacTrap ∧
    trapEl2.sys.elrEl2 = 0x2000 ∧
    braTrap.sys.currentEl = .el2 ∧
    braTrap.cpu.pc = 0x800400 ∧
    braTrap.sys.esrEl2 = esrForPacTrap ∧
    braOff.sys.currentEl = .el1 ∧
    braOff.cpu.pc = ptr ∧
    braOff.cpu.pc = 0x0000123456789ABC := by
  native_decide
