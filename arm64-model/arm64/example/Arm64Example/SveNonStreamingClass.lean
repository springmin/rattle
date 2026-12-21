-- SPDX-License-Identifier: Apache-2.0
import Arm64

open Arm64

/-! Per-instruction non-streaming SVE classification and streaming-mode
    FA64 trap behavior. -/

theorem sve_nonstreaming_classification_families :
    sveMiscNonStreaming? (.sveFexpa 32 (x 0) (x 1)) = some true ∧
    sveMiscNonStreaming? (.sveTrig 32 (.ftsmul (x 0) (x 1) (x 2))) = some true ∧
    sveMiscNonStreaming? (.sveBfscale 0 (x 0) (x 1)) = some true ∧
    sveMiscNonStreaming? (.sveFscale .s4 0 (x 0) (x 1)) = some false ∧
    sveMiscNonStreaming? (.sveFmmla .f32 (x 0) (x 1) (x 2)) = some true ∧
    sveMiscNonStreaming? (.sveBfMmla (x 0) (x 1) (x 2)) = some true ∧
    sveMiscNonStreaming? (.sveMmla .smmla (x 0) (x 1) (x 2)) = some true ∧
    sveMiscNonStreaming? (.svePmull false 32 (x 0) (x 1) (x 2)) = some true ∧
    sveMiscNonStreaming? (.sveAesRound false (x 0) (x 1)) = some true ∧
    sveMiscNonStreaming? (.sveAesMix true (x 0)) = some true ∧
    sveMiscNonStreaming? (.sveSm4e (x 0) (x 1)) = some true ∧
    sveMiscNonStreaming? (.sveSm4ekey (x 0) (x 1) (x 2)) = some true ∧
    sveMiscNonStreaming? (.sveRax1 (x 0) (x 1) (x 2)) = some true ∧
    sveMiscNonStreaming? (.sveHistcnt 32 0 (x 0) (x 1) (x 2)) = some true ∧
    sveMiscNonStreaming? (.sveHistseg (x 0) (x 1) (x 2)) = some true ∧
    sveMiscNonStreaming? (.sveMatch false 0 0 (x 0) (x 1)) = some true ∧
    sveMiscNonStreaming? (.sveBitperm .bext 32 (x 0) (x 1) (x 2)) = some true ∧
    sveMiscNonStreaming? (.svePerm .zip1 32 (x 0) (x 1) (x 2)) = some true ∧
    sveMiscNonStreaming? (.svePerm .trn2 64 (x 0) (x 1) (x 2)) = some true ∧
    sveMiscNonStreaming? (.sveArith false 32 (x 0) (x 1) (x 2)) = some false ∧
    sveMiscNonStreaming? (.sveFpBin .s4 .fadd (x 0) (x 1) (x 2)) = some false ∧
    sveMiscNonStreaming? (.sveUnpk true false 32 (x 0) (x 1)) = some false ∧
    sveMiscNonStreaming? (.sveRev 32 (x 0) (x 1)) = some false ∧
    sveMiscNonStreaming? (.svePmul (x 0) (x 1) (x 2)) = some false ∧
    sveMiscNonStreaming? (.hint 0) = none := by
  decide +kernel

theorem sve_nonstreaming_memory_classification :
    sveMiscNonStreaming? (.sveLoadReplicate 32 (x 0) (x 1) 0 0) = some false ∧
    sveMiscNonStreaming? (.sveLoadReplicateExt true 8 32 (x 0) (x 1) 0 0) =
      some false ∧
    sveMiscNonStreaming? (.sveLoadReplicateQuad 32 (x 0) (x 1) 0 false (x 0) 0) =
      some false ∧
    sveMiscNonStreaming? (.sveLoadReplicateOcta 32 (x 0) (x 1) 0 false (x 0) 0) =
      some true ∧
    sveMiscNonStreaming? (.sveContig false 8 (x 0) (x 1) 0) = some false ∧
    sveMiscNonStreaming? (.sveContig false 16 (x 0) (x 1) 0) = some false ∧
    sveMiscNonStreaming? (.sveContig false 32 (x 0) (x 1) 0) = some true ∧
    sveMiscNonStreaming? (.sveContig true 64 (x 0) (x 1) 0) = some true ∧
    sveMiscNonStreaming? (.sveContigOff false 16 (x 0) (x 1) 0 1) = some false ∧
    sveMiscNonStreaming? (.sveContigOff false 32 (x 0) (x 1) 0 1) = some true ∧
    sveMiscNonStreaming? (.sveContigScalar false 8 (x 0) (x 1) (x 2) 0) =
      some false ∧
    sveMiscNonStreaming? (.sveContigScalar true 32 (x 0) (x 1) (x 2) 0) =
      some true ∧
    sveMiscNonStreaming? (.sveContigMulti 0 2 32 (x 0) (x 1) 0 false (x 0) 0) =
      some false ∧
    sveMiscNonStreaming? (.sveContigNt false 32 (x 0) (x 1) 0) = some false ∧
    sveMiscNonStreaming? (.sveContigNtOff true 64 (x 0) (x 1) 0 2) = some false ∧
    sveMiscNonStreaming? (.sveContigNtScalar false 32 (x 0) (x 1) (x 2) 0) =
      some false ∧
    sveMiscNonStreaming? (.sveLoadExtend true 32 64 (x 0) (x 1) 0 false (x 0) 0) =
      some false ∧
    sveMiscNonStreaming? (.sveStoreExtend 8 32 (x 0) (x 1) 0 false (x 0) 0) =
      some false ∧
    sveMiscNonStreaming? (.sveStoreExtend 16 64 (x 0) (x 1) 0 false (x 0) 0) =
      some false ∧
    sveMiscNonStreaming? (.sveStoreExtend 32 64 (x 0) (x 1) 0 false (x 0) 0) =
      some true ∧
    sveMiscNonStreaming? (.svePrefetch false 0 0 0 (x 0) (x 0) 0) = some false ∧
    sveMiscNonStreaming? (.svePrefetch true 0 0 0 (x 0) (x 1) 0) = some false := by
  decide +kernel

def nsSmcr (fa64 : Bool) : UInt64 :=
  smcrEzt0Bit ||| (if fa64 then smcrFa64Bit else 0)

def nsStreamState (w : UInt32) (sm : Bool) (fa64 : Bool) : MachineState :=
  { cpu := { pc := 0x2000
             mem := Memory.zero.write32 0x2000 w
             sme := { sm := sm } }
    sys := { currentEl := .el1, pstate := { el := .el1, i := true },
             cpacrEl1 := 0x03330000, cptrEl3 := 0x1100,
             smcrEl1 := nsSmcr fa64, smcrEl2 := nsSmcr fa64,
             smcrEl3 := nsSmcr fa64,
             vbarEl1 := 0x400000, vbarEl2 := 0x800000, vbarEl3 := 0x600000 } }

def nsRun (m : MachineState) : MachineState :=
  match stepSystem m with
  | .running m' => m'
  | _ => {}

theorem sve_nonstreaming_streaming_trap_matrix :
    let fexpa := encode (.vFp (.misc (.sveFexpa 32 (x 0) (x 1))))
    let zip1 := encode (.vFp (.misc (.svePerm .zip1 32 (x 0) (x 1) (x 2))))
    let aes := encode (.vFp (.misc (.sveAesRound false (x 0) (x 1))))
    let ld1w := encode (.vFp (.misc (.sveContig false 32 (x 0) (x 1) 0)))
    let st1w := encode (.vFp (.misc (.sveStoreExtend 32 64 (x 0) (x 1) 0
      false (x 0) 0)))
    let fexpaDenied := nsRun (nsStreamState fexpa true false)
    let fexpaAllowed := nsRun (nsStreamState fexpa true true)
    let fexpaNonStream := nsRun (nsStreamState fexpa false false)
    let zip1Denied := nsRun (nsStreamState zip1 true false)
    let aesDenied := nsRun (nsStreamState aes true false)
    let ld1wDenied := nsRun (nsStreamState ld1w true false)
    let st1wDenied := nsRun (nsStreamState st1w true false)
    fexpaDenied.sys.currentEl = .el1 ∧
    fexpaDenied.cpu.pc = 0x400000 ∧
    fexpaDenied.sys.esrEl1 = esrForSmeAccessTrap .streaming ∧
    fexpaAllowed.cpu.pc = 0x2004 ∧
    fexpaNonStream.cpu.pc = 0x2004 ∧
    zip1Denied.sys.esrEl1 = esrForSmeAccessTrap .streaming ∧
    aesDenied.sys.esrEl1 = esrForSmeAccessTrap .streaming ∧
    ld1wDenied.sys.esrEl1 = esrForSmeAccessTrap .streaming ∧
    st1wDenied.sys.esrEl1 = esrForSmeAccessTrap .streaming := by
  native_decide

theorem sve_streaming_compatible_executes_in_streaming :
    let ld1b := encode (.vFp (.misc (.sveContig false 8 (x 0) (x 1) 0)))
    let ld1rq := encode (.vFp (.misc
      (.sveLoadReplicateQuad 32 (x 0) (x 1) 0 false (x 0) 0)))
    let ldnt1b := encode (.vFp (.misc (.sveContigNt false 8 (x 0) (x 1) 0)))
    let st1b := encode (.vFp (.misc (.sveStoreExtend 8 32 (x 0) (x 1) 0
      false (x 0) 0)))
    let pref := encode (.vFp (.misc (.svePrefetch false 0 0 0 (x 0) (x 0) 0)))
    let add := encode (.vFp (.misc (.sveArith false 32 (x 0) (x 1) (x 2))))
    let r1 := nsRun (nsStreamState ld1b true false)
    let r2 := nsRun (nsStreamState ld1rq true false)
    let r3 := nsRun (nsStreamState ldnt1b true false)
    let r4 := nsRun (nsStreamState st1b true false)
    let r5 := nsRun (nsStreamState pref true false)
    let r6 := nsRun (nsStreamState add true false)
    r1.cpu.pc = 0x2004 ∧ r2.cpu.pc = 0x2004 ∧
    r3.cpu.pc = 0x2004 ∧ r4.cpu.pc = 0x2004 ∧
    r5.cpu.pc = 0x2004 ∧ r6.cpu.pc = 0x2004 := by
  native_decide
