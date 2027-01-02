-- SPDX-License-Identifier: Apache-2.0
import Arm64.State.State
import Arm64.State.Timer
import Arm64.State.Gic
import Arm64.State.Tlb
import Arm64.State.Mmu

set_option maxRecDepth 2000

namespace Arm64

/-- AArch64 exception levels, from user EL0 up to secure EL3. -/
inductive ExceptionLevel where
  | el0 | el1 | el2 | el3
deriving DecidableEq, Repr, Inhabited

/-- The four architected asynchronous/synchronous exception classes. -/
inductive ExceptionKind where
  | synchronous | irq | fiq | serror
deriving DecidableEq, Repr, Inhabited

/-- Which of the four vector-table groups an exception uses. -/
inductive ExceptionSource where
  | currentSP0 | currentSPx | lowerA64 | lowerA32
deriving DecidableEq, Repr, Inhabited

/-- AArch64 security states for EL0-EL2/EL3 routing. -/
inductive SecurityState where
  | secure | nonSecure | root
deriving DecidableEq, Repr, Inhabited

/-- Effective broadcast domain of an executed TLBI operation, including the
    HCR_EL2.FB ForcedISH upgrade for EL1 Non-shareable TLBI instructions. -/
inductive TlbiBroadcast where
  | nonShareable | innerShareable | outerShareable | fullSystem
  | forcedInnerShareable
deriving DecidableEq, Repr, Inhabited

/-- MPAM access label generated for a memory or instruction access. -/
structure MpamAccessLabel where
  partid : UInt64 := 0
  pmg : UInt64 := 0
  space : SecurityState := .secure
deriving DecidableEq, Repr, Inhabited

/-- PSTATE fields currently modelled for exception entry/return. -/
structure PState where
  n : Bool := false
  z : Bool := false
  c : Bool := false
  v : Bool := false
  d : Bool := false
  a : Bool := false
  i : Bool := false
  f : Bool := false
  el : ExceptionLevel := .el1
  spSel : Bool := false
  /-- SPSR reports virtual EL2 (M[3:2] = '10') without changing actual EL. -/
  virtualEl2 : Bool := false
  /-- PSTATE.TCO: Tag Check Override (MTE tag check suppression). -/
  tco : Bool := false
  /-- PSTATE.BTYPE: branch target type carried across indirect branches. -/
  btype : UInt32 := 0
  /-- PSTATE.EXLOCK: GCS exception-state lock. -/
  exlock : Bool := false
  /-- PSTATE.PAN: Privileged Access Never. -/
  pan : Bool := false
  /-- PSTATE.UAO: User Access Override. -/
  uao : Bool := false
  /-- PSTATE.DIT: Data Independent Timing. -/
  dit : Bool := false
  /-- PSTATE.SSBS: Speculative Store Bypass Safe. -/
  ssbs : Bool := false
  /-- PSTATE.ALLINT: all IRQ/FIQ interrupt mask (FEAT_NMI). -/
  allint : Bool := false
  /-- PSTATE.PM: profiling exception mask (SPSR bit 32). -/
  pm : Bool := false
  /-- PSTATE.PACM: FEAT_PAuth_LR PAC instruction modifier (SPSR bit 35). -/
  pacm : Bool := false
deriving DecidableEq, Repr, Inhabited

def PState.ofFlags (f : Flags) (p : PState := {}) : PState :=
  { p with n := f.n, z := f.z, c := f.c, v := f.v }

def PState.toFlags (p : PState) : Flags :=
  { n := p.n, z := p.z, c := p.c, v := p.v }

/-- PMSAv8 MPU region register state (16 implemented regions per EL).
    PRENR bit n aliases the enable bit in PRLAR<n> bit 0. -/
structure MpuRegs where
  prselrEl1 : UInt64 := 0
  prselrEl2 : UInt64 := 0
  prbarEl1 : List UInt64 := List.replicate 16 0
  prlarEl1 : List UInt64 := List.replicate 16 0
  prbarEl2 : List UInt64 := List.replicate 16 0
  prlarEl2 : List UInt64 := List.replicate 16 0
deriving DecidableEq, Repr, Inhabited

/-- FEAT_GCS control and pointer registers, grouped to preserve SystemRegs
    field arity. -/
structure GcsRegs where
  gcscre0El1 : UInt64 := 0
  gcscrEl1 : UInt64 := 0
  gcscrEl2 : UInt64 := 0
  gcscrEl3 : UInt64 := 0
  gcsprEl0 : UInt64 := 0
  gcsprEl1 : UInt64 := 0
  gcsprEl2 : UInt64 := 0
  gcsprEl3 : UInt64 := 0
deriving DecidableEq, Repr, Inhabited

/-- FEAT_S1PIE / FEAT_S1POE permission indirection and overlay registers.
    Grouped inside Fgt2Regs to preserve SystemRegs top-level field arity. -/
structure S1PieRegs where
  tcr2El1 : UInt64 := 0
  tcr2El2 : UInt64 := 0
  pirEl1 : UInt64 := 0
  pire0El1 : UInt64 := 0
  porEl0 : UInt64 := 0
  porEl1 : UInt64 := 0
  pirEl2 : UInt64 := 0
  pire0El2 : UInt64 := 0
  porEl2 : UInt64 := 0
  pirEl3 : UInt64 := 0
  porEl3 : UInt64 := 0
  s2pirEl2 : UInt64 := 0
  s2porEl1 : UInt64 := 0
  idAa64Mmfr3El1 : UInt64 := 0x0000001111111100
deriving DecidableEq, Repr, Inhabited

/-- FEAT_BRBE branch record buffer contents and injection registers.
    Grouped inside Fgt2Regs to preserve SystemRegs top-level field arity. -/
structure BrbeState where
  infInject : UInt64 := 0
  srcInject : UInt64 := 0
  tgtInject : UInt64 := 0
  inf : List UInt64 := List.replicate 64 0
  src : List UInt64 := List.replicate 64 0
  tgt : List UInt64 := List.replicate 64 0
deriving DecidableEq, Repr, Inhabited

/-- FEAT_SPMU System Performance Monitor fixed control/status storage for
    the single implemented System PMU 0 (ID_AA64DFR1_EL1.SYSPMUID=0). -/
structure SpmuRegs where
  spmselrEl0 : UInt64 := 0
  spmcrEl0 : UInt64 := 0
  spmaccessrEl1 : UInt64 := 0
  spmaccessrEl2 : UInt64 := 0
  spmaccessrEl3 : UInt64 := 0
  spmscrEl1 : UInt64 := 0
  spmrootcrEl3 : UInt64 := 0x8
  spmcntensetEl0 : UInt64 := 0
  spmintensetEl1 : UInt64 := 0
  spmovssetEl0 : UInt64 := 0
  spmevcntr : List UInt64 := List.replicate 16 0
  spmevtyper : List UInt64 := List.replicate 16 0
  spmevfiltr : List UInt64 := List.replicate 16 0
  spmevfilt2r : List UInt64 := List.replicate 16 0
deriving DecidableEq, Repr, Inhabited

/-- FEAT_FGT2 coarse storage for the FGT2-controlled EL1/EL0 mask/alias and
    PMU instruction-counter registers. -/
structure Fgt2Regs where
  /-- MIDR_EL1 provisioned by the active chip profile. -/
  midrEl1 : UInt64 := 0x410FD490
  /-- MPIDR_EL1 reset/emulated value (UP, multi-threading bit set). -/
  mpidrEl1 : UInt64 := 0x80000000
  pfarEl1 : UInt64 := 0
  /-- PAR_EL1 physical address translation result. -/
  parEl1 : UInt64 := 0
  erxgsrEl1 : UInt64 := 0
  rcwSmaskEl1 : UInt64 := 0
  cpacrmaskEl1 : UInt64 := 0
  sctlrMaskEl1 : UInt64 := 0
  sctlr2MaskEl1 : UInt64 := 0
  /-- SCTLR2_ELx storage grouped here to preserve SystemRegs field arity. -/
  sctlr2El1 : UInt64 := 0
  sctlr2El2 : UInt64 := 0
  sctlr2El3 : UInt64 := 0
  /-- ACCDATA_EL1 low 32-bit accelerator data for FEAT_LS64_ACCDATA. -/
  accdataEl1 : UInt64 := 0
  tcrMaskEl1 : UInt64 := 0
  tcr2MaskEl1 : UInt64 := 0
  cpacrAliasEl1 : UInt64 := 0
  sctlrAliasEl1 : UInt64 := 0
  sctlr2AliasEl1 : UInt64 := 0
  tcrAliasEl1 : UInt64 := 0
  tcr2AliasEl1 : UInt64 := 0
  actlrMaskEl1 : UInt64 := 0
  actlrAliasEl1 : UInt64 := 0
  pmecrEl1 : UInt64 := 0
  pmiarEl1 : UInt64 := 0
  pmicntrEl0 : UInt64 := 0
  pmicfiltrEl0 : UInt64 := 0
  pmuacrEl1 : UInt64 := 0
  mdselrEl1 : UInt64 := 0
  mdstepopEl1 : UInt64 := 0
  /-- FEAT_TRF trace filter control register storage (TRFCR_EL1/EL2). -/
  trfcrEl1 : UInt64 := 0
  trfcrEl2 : UInt64 := 0
  /-- FEAT_SPE_nVM profiling buffer memory attribute register. -/
  pmbmarEl1 : UInt64 := 0
  /-- FEAT_SPE_FDS sampling data source filter register. -/
  pmsdsfrEl1 : UInt64 := 0
  /-- FEAT_AIE extended attribute indirection register storage. -/
  mair2El1 : UInt64 := 0
  mair2El2 : UInt64 := 0
  mair2El3 : UInt64 := 0
  amair2El1 : UInt64 := 0
  amair2El2 : UInt64 := 0
  amair2El3 : UInt64 := 0
  /-- FEAT_MEC memory encryption context identifier storage. -/
  mecidP0El2 : UInt64 := 0
  mecidA0El2 : UInt64 := 0
  mecidP1El2 : UInt64 := 0
  mecidA1El2 : UInt64 := 0
  vmecidPEl2 : UInt64 := 0
  vmecidAEl2 : UInt64 := 0
  mecidRlAEl3 : UInt64 := 0
  /-- FEAT_HACDBS dirty-state cleaning accelerator register storage. -/
  hacdbsbrEl2 : UInt64 := 0
  hacdbsconsEl2 : UInt64 := 0
  /-- FEAT_RME granule protection check register storage. -/
  gpccrEl3 : UInt64 := 0
  gptbrEl3 : UInt64 := 0
  gpcbwEl3 : UInt64 := 0
  /-- FEAT_HDBSS hardware dirty state tracking structure storage. -/
  hdbssbrEl2 : UInt64 := 0
  hdbssprodEl2 : UInt64 := 0
  /-- FEAT_TRBE trace buffer register storage. -/
  trblimitrEl1 : UInt64 := 0
  trbbaserEl1 : UInt64 := 0
  trbptrEl1 : UInt64 := 0
  trbtrgEl1 : UInt64 := 0
  trbmarEl1 : UInt64 := 0
  trbsrEl1 : UInt64 := 0
  trbsrEl2 : UInt64 := 0
  trbsrEl3 : UInt64 := 0
  trbmpamEl1 : UInt64 := 0
  /-- FEAT_SME TPIDR2_EL0 thread identifier, grouped here to preserve
      SystemRegs top-level field arity. -/
  tpidr2El0 : UInt64 := 0
  /-- TPIDR_EL3 EL3 thread identifier, grouped here for the same reason. -/
  tpidrEl3 : UInt64 := 0
  /-- FEAT_SME streaming priority and priority map registers. -/
  smpriEl1 : UInt64 := 0
  smprimapEl2 : UInt64 := 0
  /-- CONTEXTIDR_EL2 debug/trace context identifier. -/
  contextidrEl2 : UInt64 := 0
  /-- FEAT_SCXTNUM software context number registers. -/
  scxtnumEl0 : UInt64 := 0
  scxtnumEl1 : UInt64 := 0
  scxtnumEl2 : UInt64 := 0
  scxtnumEl3 : UInt64 := 0
  /-- FEAT_GCS control and pointer registers. -/
  gcs : GcsRegs := {}
  /-- FEAT_S1PIE / FEAT_S1POE state. -/
  s1pie : S1PieRegs := {}
  spmu : SpmuRegs := {}
  /-- FEAT_AMUv1 / FEAT_FGT HAFGRTR_EL2 activity-monitor read trap bits. -/
  hafgrtrEl2 : UInt64 := 0
  /-- FEAT_MPAM v1.0 register state. MPAM3 resets with TRAPLOWER=1. -/
  mpam3El3 : UInt64 := (1 : UInt64) <<< 62
  mpam2El2 : UInt64 := 0
  mpam1El1 : UInt64 := 0
  mpam0El1 : UInt64 := 0
  mpamSmEl1 : UInt64 := 0
  mpamHcrEl2 : UInt64 := 0
  mpamVpm0El2 : UInt64 := 0
  mpamVpmvEl2 : UInt64 := 0
  /-- FEAT_BRBE branch record buffer control/timestamp state. -/
  brbcrEl1 : UInt64 := 0
  brbcrEl2 : UInt64 := 0
  brbfcrEl1 : UInt64 := 0
  brbtsEl1 : UInt64 := 0
  brbe : BrbeState := {}
  /-- FEAT_SPE statistical profiling control/buffer state. -/
  pmscrEl1 : UInt64 := 0
  pmscrEl2 : UInt64 := 0
  pmblimitrEl1 : UInt64 := 0
  pmbptrEl1 : UInt64 := 0
  pmbsrEl1 : UInt64 := 0
  pmsfcrEl1 : UInt64 := 0
  pmsevfrEl1 : UInt64 := 0
  pmslatfrEl1 : UInt64 := 0
  pmsnevfrEl1 : UInt64 := 0
  pmsicrEl1 : UInt64 := 0
  pmsirrEl1 : UInt64 := 0
  /-- FEAT_SPE_EXC management-event syndrome registers for EL2/EL3. -/
  pmbsrEl2 : UInt64 := 0
  pmbsrEl3 : UInt64 := 0
  /-- AFSR0/1_EL2, AMAIR_EL2 and AFSR0/1_EL3, AMAIR_EL3 auxiliary fault/
      memory-attribute registers (grouped here for SystemRegs arity). -/
  afsr0El2 : UInt64 := 0
  afsr1El2 : UInt64 := 0
  amairEl2 : UInt64 := 0
  afsr0El3 : UInt64 := 0
  afsr1El3 : UInt64 := 0
  amairEl3 : UInt64 := 0
  /-- ACTLR_EL2/EL3 auxiliary controls and HPFAR_EL2 IPA fault address. -/
  actlrEl2 : UInt64 := 0
  actlrEl3 : UInt64 := 0
  hpfarEl2 : UInt64 := 0
  /-- FEAT_PFAR physical fault address registers PFAR_EL2 and MFAR_EL3. -/
  pfarEl2 : UInt64 := 0
  mfarEl3 : UInt64 := 0
  /-- FEAT_RAS / FEAT_E3DSE deferred interrupt status and virtual SError
      syndrome registers DISR_EL1/VDISR_EL2/VDISR_EL3/VSESR_EL2/VSESR_EL3. -/
  disrEl1 : UInt64 := 0
  vdisrEl2 : UInt64 := 0
  vdisrEl3 : UInt64 := 0
  vsesrEl2 : UInt64 := 0
  vsesrEl3 : UInt64 := 0
  /-- HACR_EL2 hypervisor auxiliary control register. -/
  hacrEl2 : UInt64 := 0
  /-- FEAT_SRMASK EL2 control mask registers. -/
  sctlrMaskEl2 : UInt64 := 0
  actlrMaskEl2 : UInt64 := 0
  cptrMaskEl2 : UInt64 := 0
  sctlr2MaskEl2 : UInt64 := 0
  tcrMaskEl2 : UInt64 := 0
  tcr2MaskEl2 : UInt64 := 0
  /-- FEAT_VHE TTBR1_EL2 translation table base register. -/
  ttbr1El2 : UInt64 := 0
  /-- FEAT_SEL2 secure EL2 stage-2 table base/control registers. -/
  vsttbrEl2 : UInt64 := 0
  vstcrEl2 : UInt64 := 0
deriving DecidableEq, Repr, Inhabited

/-- Debug breakpoint/watchpoint register storage (16 BRP and 16 WRP slots). -/
structure DebugRegs where
  bvr : List UInt64 := List.replicate 64 0
  bcr : List UInt64 := List.replicate 64 0
  wvr : List UInt64 := List.replicate 64 0
  wcr : List UInt64 := List.replicate 64 0
  /-- Debug Communications Channel state: MDCCINT_EL1 enable bits,
      DTRRX/DTRTX holding registers and RXfull/TXfull status flags. -/
  mdccintEl1 : UInt64 := 0
  dtrrx : UInt64 := 0
  dtrtx : UInt64 := 0
  rxFull : Bool := false
  txFull : Bool := false
  /-- OS Lock debug exception catch control register. -/
  oseccrEl1 : UInt64 := 0
  /-- Debug ROM address register and 8-bit CLAIM tag state. -/
  mdrarEl1 : UInt64 := 0
  dbgClaimEl1 : UInt64 := 0
  /-- AArch32 DBGVCR saved/restored by an AArch64 hypervisor. -/
  dbgVcr32El2 : UInt64 := 0
deriving DecidableEq, Repr, Inhabited

/-- PMU event counter/event type storage and clock-divider phase, plus
    FEAT_AMUv1 activity-monitor registers and counters (grouped here to keep
    SystemRegs within the compiler's field arity limit). -/
structure PmuEventState where
  counters : List UInt64 := List.replicate 31 0
  types : List UInt64 := List.replicate 31 0
  dividerAccum : UInt64 := 0
  /-- AMCR_EL0.HDBG control bit. -/
  amcrEl0 : UInt64 := 0
  /-- AMUSERENR_EL0.EN user access enable bit. -/
  amUserEnrEl0 : UInt64 := 0
  /-- AMCNTENSET0/CLR0 enable mask for architected counters 0-3. -/
  amCntEn0 : UInt64 := 0
  /-- AMCNTENSET1/CLR1 enable mask for auxiliary counters 0-15. -/
  amCntEn1 : UInt64 := 0
  amCounters0 : List UInt64 := List.replicate 4 0
  amCounters1 : List UInt64 := List.replicate 16 0
  amEventTypes1 : List UInt64 := List.replicate 16 0
  /-- FEAT_AMUv1p1 virtual offsets for architected/auxiliary counters. -/
  amVoff0 : List UInt64 := List.replicate 4 0
  amVoff1 : List UInt64 := List.replicate 16 0
  /-- FEAT_PMUv3_SS saved event counters/cycle counter and PMSSCR_EL1. -/
  savedCounters : List UInt64 := List.replicate 31 0
  savedCycle : UInt64 := 0
  savedInstr : UInt64 := 0
  pmsscrEl1 : UInt64 := (1 : UInt64) <<< 32
  /-- Per-counter previous-cycle threshold relation bits for FEAT_PMUv3_EDGE. -/
  thresholdPrevEqual : UInt64 := 0
  thresholdPrevLess : UInt64 := 0
deriving DecidableEq, Repr, Inhabited

/-- MTE control/status storage: GCR_EL1, RGSR_EL1 and TFSR_EL1. Grouped
    to keep SystemRegs within the compiler's nested-constructor field limit. -/
structure MteRegs where
  gcrEl1 : UInt64 := 0x1FFFF
  rgsrEl1 : UInt64 := 0
  gmidEl1 : UInt64 := 4
  tfsrEl1 : UInt64 := 0
  tfsrEl0 : UInt64 := 0
  tfsrEl3 : UInt64 := 0
  /-- FEAT_MPAM_PE_BW_CTRL bandwidth control registers (grouped here for
      constructor field-arity limits). -/
  mpambw0El1 : UInt64 := 0
  mpambw1El1 : UInt64 := 0
  mpambwSmEl1 : UInt64 := 0
  mpambw2El2 : UInt64 := 0
  mpambw3El3 : UInt64 := 0
  mpambwCapEl2 : UInt64 := 0
  /-- FEAT_THE RCWMASK_EL1 storage (grouped here for arity). -/
  rcwMaskEl1 : UInt64 := 0
  /-- RMR_EL3 reset request state (AA64 is RAO/WI). -/
  rmrEl3 : UInt64 := 0
  /-- MPAMVPM1_EL2..MPAMVPM7_EL2 virtual PARTID mapping storage. -/
  mpamVpmHi : List UInt64 := List.replicate 7 0
  /-- Debug state saved DLR_EL0/DSPSR_EL0 registers. -/
  dlrEl0 : UInt64 := 0
  dspsrEl0 : UInt64 := 0
deriving DecidableEq, Repr, Inhabited


/-- AArch32 feature ID registers accessible from AArch64, grouped to keep
    IdExtRegs and native decision procedures shallow. -/
structure Aarch32IdRegs where
  idPfr1El1 : UInt64 := 0x00011011
  idPfr2El1 : UInt64 := 0x0
  idDfr0El1 : UInt64 := 0x03010066
  idDfr1El1 : UInt64 := 0x0
  idMmfr0El1 : UInt64 := 0x10101105
  idMmfr1El1 : UInt64 := 0x40000000
  idMmfr2El1 : UInt64 := 0x01260000
  idMmfr3El1 : UInt64 := 0x02102211
  idMmfr4El1 : UInt64 := 0x0
  idMmfr5El1 : UInt64 := 0x0
  idIsar0El1 : UInt64 := 0x02101110
  idIsar1El1 : UInt64 := 0x13112111
  idIsar2El1 : UInt64 := 0x21232042
  idIsar3El1 : UInt64 := 0x01112131
  idIsar4El1 : UInt64 := 0x00011142
  idIsar5El1 : UInt64 := 0x00011121
  idIsar6El1 : UInt64 := 0x0
deriving DecidableEq, Repr, Inhabited

/-- Extended read-only AArch64 ID registers, grouped to keep SystemRegs small. -/
structure IdExtRegs where
  idAa64Pfr1El1 : UInt64 := 0x0000001000000100
  idAa64Dfr0El1 : UInt64 := 0x6
  idAa64Isar1El1 : UInt64 := 0x0010010001101110
  idAa64Isar2El1 : UInt64 := 0x1000000111110
  idAa64Pfr2El1 : UInt64 := 0x100000110
  idAa64Isar3El1 : UInt64 := 0x112
  idAa64Mmfr4El1 : UInt64 := 0
  idAa64Mmfr1El1 : UInt64 := 0x100000011114
  idAa64Mmfr2El1 : UInt64 := 0x11102111111
  idAa64Dfr1El1 : UInt64 := 0x0000000200000000
  idAa64Dfr2El1 : UInt64 := 0x0000000000110000
  idAa64Zfr0El1 : UInt64 := 0x0010000100111112
  idAa64Smfr0El1 : UInt64 := 0
  idAa64Afr0El1 : UInt64 := 0
  idAa64Afr1El1 : UInt64 := 0
  idAfr0El1 : UInt64 := 0
  idAa64Fpfr0El1 : UInt64 := 0xF0000003
  mvfr0El1 : UInt64 := 0x10110222
  mvfr1El1 : UInt64 := 0x13211111
  mvfr2El1 : UInt64 := 0x43
  aarch32 : Aarch32IdRegs := {}
deriving DecidableEq, Repr, Inhabited

/-- System registers needed by the initial EL1 exception/MMU model. -/
structure SystemRegs where
  currentEl : ExceptionLevel := .el1
  pstate : PState := {}
  spEl0 : UInt64 := 0
  spEl1 : UInt64 := 0
  spEl2 : UInt64 := 0
  spEl3 : UInt64 := 0
  cntvoffEl2 : UInt64 := 0
  cnthctlEl2 : UInt64 := 0
  sctlrEl2 : UInt64 := 0
  ttbr0El2 : UInt64 := 0
  tcrEl2 : UInt64 := 0
  mairEl2 : UInt64 := 0
  vpidrEl2 : UInt64 := 0
  ichHcrEl2 : UInt64 := 0
  ichVmcrEl2 : UInt64 := 0
  elrEl1 : UInt64 := 0
  spsrEl1 : PState := {}
  esrEl1 : UInt32 := 0
  farEl1 : UInt64 := 0
  vbarEl1 : UInt64 := 0
  contextidrEl1 : UInt64 := 0
  afsr0El1 : UInt64 := 0
  afsr1El1 : UInt64 := 0
  amairEl1 : UInt64 := 0
  zcrEl1 : UInt64 := 0xF
  mte : MteRegs := {}
  sctlrEl1 : UInt64 := 0
  cpacrEl1 : UInt64 := 0
  smcrEl1 : UInt64 := 0x40000000
  dczidEl0 : UInt64 := 0x4
  idAa64Pfr0El1 : UInt64 := 0x0030210101111111
  idAa64Mmfr0El1 : UInt64 := 0x0000000000000026
  idAa64Isar0El1 : UInt64 := 0x1000011110111110
  revidrEl1 : UInt64 := 0
  aidrEl1 : UInt64 := 0
  smidrEl1 : UInt64 := 0
  idPfr0El1 : UInt64 := 0
  impDefCrn11El1 : UInt64 := 0
  impDefCrn15El1 : UInt64 := 0
  lorSaEl1 : UInt64 := 0
  lorEaEl1 : UInt64 := 0
  lorNEl1 : UInt64 := 0
  lorCEl1 : UInt64 := 0
  lorIdEl1 : UInt64 := 0
  errIdrEl1 : UInt64 := 0
  errSelrEl1 : UInt64 := 0
  erxFrEl1 : UInt64 := 0
  erxCtlrEl1 : UInt64 := 0
  erxStatusEl1 : UInt64 := 0
  erxAddrEl1 : UInt64 := 0
  erxMisc0El1 : UInt64 := 0
  erxMisc1El1 : UInt64 := 0
  erxMisc2El1 : UInt64 := 0
  erxMisc3El1 : UInt64 := 0
  erxPfGfEl1 : UInt64 := 0
  erxPfGctlEl1 : UInt64 := 0
  erxPfGcdnEl1 : UInt64 := 0
  ctrEl0 : UInt64 := 0
  ccsidrEl1 : UInt64 := 0
  clidrEl1 : UInt64 := 0
  ccsidr2El1 : UInt64 := 0
  csselrEl1 : UInt64 := 0
  actlrEl1 : UInt64 := 0
  ttbr0El1 : UInt64 := 0
  ttbr1El1 : UInt64 := 0
  mairEl1 : UInt64 := 0
  tcrEl1 : UInt64 := 0
  hcrEl2 : UInt64 := 0
  cptrEl2 : UInt64 := 0
  smcrEl2 : UInt64 := 0x40000000
  vttbrEl2 : UInt64 := 0
  vncrEl2 : UInt64 := 0
  vtcrEl2 : UInt64 := 0
  vbarEl2 : UInt64 := 0
  tpidrEl2 : UInt64 := 0
  vmpidrEl2 : UInt64 := 0
  cntpoffEl2 : UInt64 := 0
  hcrxEl2 : UInt64 := 0
  hstrEl2 : UInt64 := 0
  tfsrEl2 : UInt64 := 0
  mdcrEl2 : UInt64 := 31
  hfgrtrEl2 : UInt64 := 0
  hfgwtrEl2 : UInt64 := 0
  hdfgrtrEl2 : UInt64 := 0
  hdfgwtrEl2 : UInt64 := 0
  hfgitrEl2 : UInt64 := 0
  hdfgrtr2El2 : UInt64 := 0
  hdfgwtr2El2 : UInt64 := 0
  hfgrtr2El2 : UInt64 := 0
  hfgwtr2El2 : UInt64 := 0
  hfgitr2El2 : UInt64 := 0
  fgwte3El3 : UInt64 := 0
  pmcrEl0 : UInt64 := 0
  pmcntensetEl0 : UInt64 := 0
  pmovssetEl0 : UInt64 := 0
  pmswincEl0 : UInt64 := 0
  pmselrEl0 : UInt64 := 0
  pmccntrEl0 : UInt64 := 0
  pmccfiltrEl0 : UInt64 := 0
  pmuserenrEl0 : UInt64 := 0
  pmintensetEl1 : UInt64 := 0
  pmuEvents : PmuEventState := {}
  mdscrEl1 : UInt64 := 0
  debug : DebugRegs := {}
  oslarEl1 : UInt64 := 0
  osdlrEl1 : UInt64 := 0
  dbgprcrEl1 : UInt64 := 0
  fgt2 : Fgt2Regs := {}
  elrEl2 : UInt64 := 0
  spsrEl2 : PState := {}
  esrEl2 : UInt32 := 0
  farEl2 : UInt64 := 0
  scrEl3 : UInt64 := 0
  mdcrEl3 : UInt64 := 0
  vbarEl3 : UInt64 := 0
  elrEl3 : UInt64 := 0
  spsrEl3 : PState := {}
  esrEl3 : UInt32 := 0
  farEl3 : UInt64 := 0
  sctlrEl3 : UInt64 := 0
  cptrEl3 : UInt64 := 0x1100
  smcrEl3 : UInt64 := 0x40000000
  ttbr0El3 : UInt64 := 0
  tcrEl3 : UInt64 := 0
  mairEl3 : UInt64 := 0
  security : SecurityState := .secure
  tpidrEl0 : UInt64 := 0
  tpidrEl1 : UInt64 := 0
  tpidrroEl0 : UInt64 := 0
  cntkctlEl1 : UInt64 := 0
deriving DecidableEq, Repr, Inhabited

/-- Upper 64-bit halves of modeled 128-bit System registers (FEAT_SYSREG128). -/
structure SysReg128State where
  rcwMaskEl1Hi : UInt64 := 0
  rcwSmaskEl1Hi : UInt64 := 0
  ttbr0El1Hi : UInt64 := 0
  ttbr1El1Hi : UInt64 := 0
  ttbr0El2Hi : UInt64 := 0
  ttbr1El2Hi : UInt64 := 0
  vttbrEl2Hi : UInt64 := 0
  parEl1Hi : UInt64 := 0
deriving DecidableEq, Repr, Inhabited

/-- ETMv4 trace core register storage (control/config fields and TRACEIDR). -/
structure TrcRegs where
  prgctlr : UInt64 := 0
  configr : UInt64 := 0
  eventctl0r : UInt64 := 0
  eventctl1r : UInt64 := 0
  stallctlr : UInt64 := 0
  tsctlr : UInt64 := 0
  syncpr : UInt64 := 0
  ccctlr : UInt64 := 0
  bbctlr : UInt64 := 0
  traceidr : UInt64 := 0
  victlr : UInt64 := 0
  seqrstevr : UInt64 := 0
  seqstr : UInt64 := 0
  /-- Numbered resource/counter/sequencer fields, indexed by kind slot. -/
  regs : List UInt64 := List.replicate 0x1E0 0
deriving DecidableEq, Repr, Inhabited

/-- A processor core state paired with its EL1 system-register state and local devices. -/
structure MachineState where
  cpu : State := {}
  sys : SystemRegs := {}
  timer : GenericTimer := {}
  vtimer : GenericTimer := {}
  /-- ZCR_EL2/ZCR_EL3 SVE vector-length controls (LEN+1 units of 128 bits). -/
  zcrEl2 : UInt64 := 0xF
  zcrEl3 : UInt64 := 0xF
  /-- FEAT_ITE instrumentation trace control register storage (TRCITECR_EL1/EL2). -/
  trcitecrEl1 : UInt64 := 0
  trcitecrEl2 : UInt64 := 0
  /-- Hypervisor EL2 physical/virtual timers (CNTHP/CNTHV). -/
  hptimer : GenericTimer := {}
  hvtimer : GenericTimer := {}
  /-- Secure EL2 hypervisor timers (CNTHPS/CNTHVS). -/
  hpsTimer : GenericTimer := {}
  hvsTimer : GenericTimer := {}
  /-- Secure EL1 physical timer (CNTPS_*_EL1). -/
  sptimer : GenericTimer := {}
  gic : GicState := {}
  tlb : TlbState := {}
  idExt : IdExtRegs := {}
  /-- Latched asynchronous physical SError pending state (ISR_EL1.A). -/
  serrorPending : Bool := false
  /-- True while the host state is driven by VirtMachineState, which owns
      virtual timer/vGIC interrupt injection separately. -/
  virtGuestMode : Bool := false
  /-- Last MPAM labels generated for instruction fetch and data accesses. -/
  mpamLastInstr : MpamAccessLabel := {}
  mpamLastData : MpamAccessLabel := {}
  /-- Last executed barrier kind and its effective shareability level
      (0=Non-shareable, 1=Inner, 2=Outer, 3=Full system), after
      HCR_EL2.BSU upgrade. -/
  lastBarrierKind : Option BarrierKind := none
  lastBarrierShareability : UInt64 := 0
  /-- Last executed TLBI instruction's effective broadcast domain. -/
  lastTlbiBroadcast : TlbiBroadcast := .nonShareable
  /-- Minimum WFE* trap delay cycles from FEAT_TWED, or zero when not
      delayed (WFI, disabled TWEDEn, or no trap). -/
  lastWaitTrapDelay : UInt64 := 0
  /-- Upper halves of 128-bit system registers. -/
  sys128 : SysReg128State := {}
  /-- PMSAv8 MPU protection-region register state. -/
  mpu : MpuRegs := {}
  /-- ETMv4 trace core register state. -/
  trc : TrcRegs := {}
deriving Inhabited

/-- Instruction word for the current machine step (translated-fetch override
    when present, else the word at PC). -/
def MachineState.instructionWord (m : MachineState) : UInt32 :=
  m.cpu.instructionWord

/-- PMUv3 constants for PMCR_EL0, event counters, cycle counter and PPI IRQ. -/
def pmuNumEventCounters : Nat := 31
def pmuCycleCounterIdx : Nat := 31
def pmuEventCounterIs32Bits : UInt64 := 0xFFFFFFFF
def pmuEventCounterMask : UInt64 := 0x7FFFFFFF
def pmuCycleCounterBit : UInt64 := 0x80000000
def pmuInstrCounterIdx : Nat := 32
def pmuInstrCounterBit : UInt64 := (1 : UInt64) <<< 32
def pmuAllCounterMask : UInt64 := 0x1FFFFFFFF
def pmuEventTypeMask : UInt64 := 0xFFFF
def pmuEventTypeTcShift : Nat := 61
def pmuEventTypeTcMask : UInt64 := 7
def pmuEventTypeTeShift : Nat := 60
def pmuEventTypeTeMask : UInt64 := 1
def pmuEventTypeTlcShift : Nat := 54
def pmuEventTypeTlcMask : UInt64 := 3
def pmuEventTypeThShift : Nat := 32
def pmuEventTypeThMask : UInt64 := 0xFFF
def pmuPmcrEnableBit : UInt64 := 1
def pmuPmcrResetEventsBit : UInt64 := 2
def pmuPmcrResetCycleBit : UInt64 := 4
def pmuPmcrDividerBit : UInt64 := 8
def pmuPmcrExportBit : UInt64 := 16
def pmuPmcrDisableCycleBit : UInt64 := (1 : UInt64) <<< 5
def pmuPmcrLongCycleBit : UInt64 := 64
def pmuPmcrLongEventBit : UInt64 := 128
def pmuPmcrFzoBit : UInt64 := (1 : UInt64) <<< 9
def pmuPmcrFzsBit : UInt64 := (1 : UInt64) <<< 32
def pmuPmcrWritableMask : UInt64 :=
  0xFF ||| pmuPmcrFzoBit ||| pmuPmcrFzsBit
def pmuPmcrNumShift : Nat := 11
def pmuPmcrNumField : UInt64 := (31 : UInt64) <<< 11
def pmuSwIncrEvent : UInt64 := 0x0000
def pmuInstrRetiredEvent : UInt64 := 0x0008
def pmuCpuCyclesEvent : UInt64 := 0x0011
def pmuChainEvent : UInt64 := 0x001E
def pmuIrqNum : Nat := 23
def pmuPmuserenrWritableMask : UInt64 := 0x7F
def pmuserenrEnBit : UInt64 := 1
def pmuserenrSwBit : UInt64 := 2
def pmuserenrCrBit : UInt64 := 4
def pmuserenrErBit : UInt64 := 8
def pmuserenrUenBit : UInt64 := 16
def pmuserenrIrBit : UInt64 := 32
def pmuserenrTidBit : UInt64 := 64
def pmzrEventMask : UInt64 := 0x7FFFFFFF
def pmzrCycleBit : UInt64 := (1 : UInt64) <<< 31
def pmzrInstrBit : UInt64 := (1 : UInt64) <<< 32

/-- Whether FEAT_PMUv3p9 PMUSERENR_EL0.UEN is active at EL0. -/
def pmuUenActive (m : MachineState) : Bool :=
  m.sys.currentEl == .el0 &&
    (m.sys.pmuserenrEl0 &&& pmuserenrUenBit) != 0

/-- PMUACR_EL1 access-control bit for counter index (P0-30, C=31, F0=32). -/
def pmuUserAcrBit (m : MachineState) (idx : Nat) : Bool :=
  ((m.sys.fgt2.pmuacrEl1 >>> UInt64.ofNat idx) &&& 1) != 0

def pmuUserEventReadBlocked (m : MachineState) (idx : Nat) : Bool :=
  pmuUenActive m && !pmuUserAcrBit m idx

def pmuUserEventWriteBlocked (m : MachineState) (idx : Nat) : Bool :=
  pmuUenActive m &&
    (!pmuUserAcrBit m idx ||
      (m.sys.pmuserenrEl0 &&& pmuserenrErBit) != 0)

def pmuUserCycleReadBlocked (m : MachineState) : Bool :=
  pmuUenActive m && !pmuUserAcrBit m pmuCycleCounterIdx

def pmuUserCycleWriteBlocked (m : MachineState) : Bool :=
  pmuUenActive m &&
    (!pmuUserAcrBit m pmuCycleCounterIdx ||
      (m.sys.pmuserenrEl0 &&& pmuserenrCrBit) != 0)

def pmuUserInstrReadBlocked (m : MachineState) : Bool :=
  pmuUenActive m && !pmuUserAcrBit m pmuInstrCounterIdx

def pmuUserInstrWriteBlocked (m : MachineState) : Bool :=
  pmuUenActive m &&
    (!pmuUserAcrBit m pmuInstrCounterIdx ||
      (m.sys.pmuserenrEl0 &&& pmuserenrIrBit) != 0)

/-- FEAT_PMUv3p9 EL0 user-access permission by register and direction:
    EN/UEN/ER/CR/SW gates per PMUSERENR_EL0 field descriptions and per-
    register access pseudocode. -/
def pmuEl0AccessAllowed (m : MachineState) (id : SysRegId)
    (isWrite : Bool) : Bool :=
  if m.sys.currentEl != .el0 then true
  else
    let p := m.sys.pmuserenrEl0
    let en := (p &&& pmuserenrEnBit) != 0
    let uen := (p &&& pmuserenrUenBit) != 0
    let er := (p &&& pmuserenrErBit) != 0
    let cr := (p &&& pmuserenrCrBit) != 0
    let sw := (p &&& pmuserenrSwBit) != 0
    match id with
    | .pmcrEl0 => en && !uen
    | .pmswincEl0 => if isWrite then uen || sw || en else uen || en
    | .pmccntrEl0 => if isWrite then uen || en else uen || cr || en
    | .pmccfiltrEl0 => uen || en
    | .pmselrEl0 => uen || er || en
    | .pmevcntr _ | .pmxevcntrEl0 =>
        if isWrite then uen || en else uen || er || en
    | .pmevtyper _ | .pmxevtyperEl0 => uen || en
    | .pmcntensetEl0 | .pmcntenclrEl0 | .pmovsclrEl0 | .pmovssetEl0 => uen || en
    | .pmceid0El0 | .pmceid1El0 => uen || en
    | .pmuserenrEl0 => true
    | .pmicntrEl0 | .pmicfiltrEl0 => uen
    | .pmzrEl0 => uen || en
    | .pmintensetEl1 | .pmintenclrEl1 | .pmmirEl1 | .pmecrEl1
    | .pmuacrEl1 | .pmiarEl1 => false
    | _ => true

def pmuTidTraps (m : MachineState) (id : SysRegId) (isWrite : Bool) : Bool :=
  m.sys.currentEl == .el0 && !isWrite &&
    (m.sys.pmuserenrEl0 &&& pmuserenrTidBit) != 0 &&
    (id == .pmceid0El0 || id == .pmceid1El0)

def mdcrEl2HpmeBit : UInt64 := (1 : UInt64) <<< 7
def mdcrEl2TpmcrBit : UInt64 := (1 : UInt64) <<< 5
def mdcrEl2TpmBit : UInt64 := (1 : UInt64) <<< 6
def mdcrEl3TpmBit : UInt64 := (1 : UInt64) <<< 6
def mdcrEl3EnPm2Bit : UInt64 := (1 : UInt64) <<< 7
def mdcrEl2HpmdBit : UInt64 := (1 : UInt64) <<< 17
def mdcrEl2HccdBit : UInt64 := (1 : UInt64) <<< 23
def mdcrEl2HlpBit : UInt64 := (1 : UInt64) <<< 26
def mdcrEl2HpmfzoBit : UInt64 := (1 : UInt64) <<< 29
def mdcrEl2HpmfzsBit : UInt64 := (1 : UInt64) <<< 36
def mdcrEl3SpmeBit : UInt64 := (1 : UInt64) <<< 17
def mdcrEl3SccdBit : UInt64 := (1 : UInt64) <<< 23
def mdcrEl3MccdBit : UInt64 := (1 : UInt64) <<< 34
def mdcrEl3MpmxBit : UInt64 := (1 : UInt64) <<< 35
/-- PMU counter-control F0 accessibility under MDCR_EL3.EnPM2: when EnPM2
    is 0, EL2/EL1/EL0 accesses to PMCNTEN/PMINTEN/PMOVS bit F0 read as zero
    and ignore writes; EL3 retains full access. -/
def pmuControlAccessMask (m : MachineState) : UInt64 :=
  if m.sys.currentEl == .el3 ||
      (m.sys.mdcrEl3 &&& mdcrEl3EnPm2Bit) != 0 then
    pmuAllCounterMask
  else
    pmuAllCounterMask &&& ~~~pmuInstrCounterBit

def pmblimitrPmfzBit : UInt64 := (1 : UInt64) <<< 5
def pmecrPmeeShift : Nat := 0
def pmecrPmeeMask : UInt64 := 3
def pmecrKpmeBit : UInt64 := (1 : UInt64) <<< 2
def mdcrPmeeShift : Nat := 40
def mdcrPmeeMask : UInt64 := (3 : UInt64) <<< 40
/-- FEAT_PMUv3_SS snapshot/status and capture-control constants. -/
def pmsscrNCBit : UInt64 := (1 : UInt64) <<< 32
def pmsscrSSBit : UInt64 := 1
def pmuSnapshotPmseeShift : Nat := 30
def pmuSnapshotPmseeMask : UInt64 := (3 : UInt64) <<< 30
def pmecrSseShift : Nat := 3
def pmecrSseMask : UInt64 := (3 : UInt64) <<< 3
def mdcrEl3EnPmssBit : UInt64 := (1 : UInt64) <<< 44
def pmuSnapshotHpmnMask : UInt64 := 0x1F
def brbcrFzpBit : UInt64 := (1 : UInt64) <<< 8
def brbcrFzPssBit : UInt64 := (1 : UInt64) <<< 9
def brbfcrPausedBit : UInt64 := (1 : UInt64) <<< 7

private def pmuListSetAux : List UInt64 → Nat → UInt64 → List UInt64
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: pmuListSetAux xs n v

def PmuEventState.counter (p : PmuEventState) (n : Nat) : UInt64 :=
  p.counters.getD n 0

def PmuEventState.setCounter (p : PmuEventState) (n : Nat) (v : UInt64) : PmuEventState :=
  { p with counters := pmuListSetAux p.counters n v }

def PmuEventState.eventType (p : PmuEventState) (n : Nat) : UInt64 :=
  p.types.getD n 0

def PmuEventState.setEventType (p : PmuEventState) (n : Nat) (v : UInt64) : PmuEventState :=
  { p with types := pmuListSetAux p.types n v }

def PmuEventState.savedCounter (p : PmuEventState) (n : Nat) : UInt64 :=
  p.savedCounters.getD n 0

def readPmuPmcr (m : MachineState) : UInt64 :=
  (m.sys.pmcrEl0 &&& pmuPmcrWritableMask) ||| pmuPmcrNumField

def pmuHpmnCount (m : MachineState) : Nat :=
  let hpmn := (m.sys.mdcrEl2 &&& 0x1F).toNat
  if hpmn != 0 && hpmn < pmuNumEventCounters then hpmn else pmuNumEventCounters

def pmuSecondRangeMask (m : MachineState) : UInt64 :=
  pmuEventCounterMask &&& ~~~(((1 : UInt64) <<< UInt64.ofNat (pmuHpmnCount m)) - 1)

/-- Select the effective FEAT_EBEP PMEE field by walking MDCR_EL3, MDCR_EL2
    and PMECR_EL1 delegation (0b01). Reserved encodings are treated as the
    disabled (0b00) state in this model. -/
def pmuSelectedPmee (m : MachineState) : UInt64 :=
  let p3 := (m.sys.mdcrEl3 >>> UInt64.ofNat mdcrPmeeShift) &&& 3
  if p3 == 0 || p3 == 3 then p3
  else if p3 == 1 then
    let p2 := (m.sys.mdcrEl2 >>> UInt64.ofNat mdcrPmeeShift) &&& 3
    if p2 == 0 || p2 == 3 then p2
    else if p2 == 1 then
      let p1 := m.sys.fgt2.pmecrEl1 &&& 3
      if p1 == 3 then 3 else if p1 == 2 then 2 else 0
    else 0
  else 0

/-- Effective event counter overflow width: first-range counters use
    PMCR_EL0.LP; second-range counters use MDCR_EL2.HLP, forced to 1 while
    a FEAT_EBEP PMU Profiling exception is enabled. -/
def pmuEventLongWidth (m : MachineState) (idx : Nat) : Bool :=
  if idx < pmuHpmnCount m then
    (m.sys.pmcrEl0 &&& pmuPmcrLongEventBit) != 0
  else
    pmuSelectedPmee m == 3 || (m.sys.mdcrEl2 &&& mdcrEl2HlpBit) != 0

def pmuEventCounterMaskFor (m : MachineState) (idx : Nat) (v : UInt64) : UInt64 :=
  if pmuEventLongWidth m idx then v
  else v &&& pmuEventCounterIs32Bits

def pmuSetEventCounter (m : MachineState) (idx : Nat) (v : UInt64) : MachineState :=
  if idx < pmuNumEventCounters then
    { m with sys := { m.sys with
        pmuEvents := m.sys.pmuEvents.setCounter idx (pmuEventCounterMaskFor m idx v) } }
  else m

def pmuEventCounterValue (m : MachineState) (idx : Nat) : UInt64 :=
  m.sys.pmuEvents.counter idx

def pmuSetEventType (m : MachineState) (idx : Nat) (v : UInt64) : MachineState :=
  if idx < pmuNumEventCounters then
    { m with sys := { m.sys with
        pmuEvents := m.sys.pmuEvents.setEventType idx v } }
  else m

def pmuSetCounterValue (m : MachineState) (idx : Nat) (v : UInt64) : MachineState :=
  if idx == pmuCycleCounterIdx then
    { m with sys := { m.sys with pmccntrEl0 := v } }
  else pmuSetEventCounter m idx v

def pmuCounterValue (m : MachineState) (idx : Nat) : UInt64 :=
  if idx == pmuCycleCounterIdx then m.sys.pmccntrEl0
  else pmuEventCounterValue m idx

def pmuSetOverflow (m : MachineState) (idx : Nat) : MachineState :=
  { m with sys := { m.sys with
      pmovssetEl0 := m.sys.pmovssetEl0 |||
        ((1 : UInt64) <<< UInt64.ofNat idx) } }

/-- Mask of event counters in the first MDCR_EL2.HPMN-defined range. -/
def pmuFirstRangeMask (m : MachineState) : UInt64 :=
  ((1 : UInt64) <<< UInt64.ofNat (pmuHpmnCount m)) - 1

/-- First-range PMU counter prohibition: MDCR_EL3.SPME/MPMX controls Secure
    state and EL3 counting, while MDCR_EL2.HPMD prohibits first-range event
    counters at EL2. -/
def pmuSecureEl3Prohibited (m : MachineState) : Bool :=
  let spme := (m.sys.mdcrEl3 &&& mdcrEl3SpmeBit) != 0
  let mpmx := (m.sys.mdcrEl3 &&& mdcrEl3MpmxBit) != 0
  if m.sys.currentEl == .el3 then !spme || mpmx
  else if m.sys.security == .secure then !spme && !mpmx
  else false

def pmuFirstRangeProhibited (m : MachineState) : Bool :=
  pmuSecureEl3Prohibited m ||
    (m.sys.currentEl == .el2 && (m.sys.mdcrEl2 &&& mdcrEl2HpmdBit) != 0)

/-- Per-event-counter prohibition mask combining Secure/EL3 SPME/MPMX,
    EL3 MPMX first-range selection when SPME=1, and EL2 HPMD. -/
def pmuEventProhibitedMask (m : MachineState) : UInt64 :=
  let spme := (m.sys.mdcrEl3 &&& mdcrEl3SpmeBit) != 0
  let mpmx := (m.sys.mdcrEl3 &&& mdcrEl3MpmxBit) != 0
  let first := pmuFirstRangeMask m
  let all := pmuEventCounterMask
  let secureAll :=
    (m.sys.security == .secure || m.sys.currentEl == .el3) &&
      !spme && !mpmx
  let el3Mask :=
    if m.sys.currentEl == .el3 && mpmx then
      if spme then first else all
    else 0
  let hmMask :=
    if m.sys.currentEl == .el2 &&
        (m.sys.mdcrEl2 &&& mdcrEl2HpmdBit) != 0 then first else 0
  (if secureAll then all else 0) ||| el3Mask ||| hmMask

def pmuRegisterBit (v : UInt64) (bit : Nat) : Bool :=
  ((v >>> UInt64.ofNat bit) &&& 1) != 0

/-- Instruction counter filter from PMICFILTR_EL0.{P,U,NSK,NSU,NSH,M,SH,
    RLK,RLU,RLH} for the current EL/security state. -/
def pmuFilteredByEL (m : MachineState) (filter : UInt64) : Bool :=
  let f := filter
  let p := pmuRegisterBit f 31
  let u := pmuRegisterBit f 30
  let nsk := pmuRegisterBit f 29
  let nsu := pmuRegisterBit f 28
  let nsh := pmuRegisterBit f 27
  let mBit := pmuRegisterBit f 26
  let sh := pmuRegisterBit f 24
  let rlk := pmuRegisterBit f 22
  let rlu := pmuRegisterBit f 21
  let rlh := pmuRegisterBit f 20
  match m.sys.currentEl, m.sys.security with
  | .el0, .nonSecure => u != nsu
  | .el0, .secure => u
  | .el0, .root => u != rlu
  | .el1, .nonSecure => p != nsk
  | .el1, .secure => p
  | .el1, .root => p != rlk
  | .el2, .nonSecure => !nsh
  | .el2, .secure => nsh == sh
  | .el2, .root => nsh == rlh
  | .el3, _ => mBit != p

def pmuInstrFiltered (m : MachineState) : Bool :=
  pmuFilteredByEL m m.sys.fgt2.pmicfiltrEl0

/-- Increment PMICNTR_EL0 for retired instructions when PMCR.E and
    PMCNTENSET_EL0.F0 enable it and PMICFILTR_EL0 does not filter the
    current EL/security state. Overflow always uses the 64-bit width. -/
def pmuInterruptPending (m : MachineState) : Bool :=
  (m.sys.pmovssetEl0 &&& m.sys.pmintensetEl1 &&& pmuAllCounterMask) != 0

def pmuRaiseIrqIfPending (m : MachineState) : MachineState :=
  if pmuInterruptPending m then
    { m with gic := m.gic.raiseIrq pmuIrqNum }
  else m

/-- Write PMCR_EL0 with its writable mask, P/C reset side effects, and
    read-as-zero P/C reset bits. -/
def writePmcrEl0 (m : MachineState) (v : UInt64) : MachineState :=
  let w := v &&& pmuPmcrWritableMask
  let resetEvents := (w &&& pmuPmcrResetEventsBit) != 0
  let resetCycle := (w &&& pmuPmcrResetCycleBit) != 0
  let stored := w &&& ~~~(pmuPmcrResetEventsBit ||| pmuPmcrResetCycleBit)
  let pmu1 :=
    if resetEvents then
      { m.sys.pmuEvents with counters := List.replicate 31 0,
                              dividerAccum := 0 }
    else m.sys.pmuEvents
  let ovs1 :=
    if resetEvents then m.sys.pmovssetEl0 &&& ~~~pmuEventCounterMask
    else m.sys.pmovssetEl0
  let ovs2 :=
    if resetCycle then ovs1 &&& ~~~pmuCycleCounterBit else ovs1
  let cyc := if resetCycle then 0 else m.sys.pmccntrEl0
  { m with sys := { m.sys with
      pmcrEl0 := stored, pmuEvents := pmu1,
      pmovssetEl0 := ovs2, pmccntrEl0 := cyc } }

/-- FEAT_AMUv1 constants: counter-group geometry, ID configuration values and
    architected event numbers. -/
def amuGroup0CounterCount : Nat := 4
def amuGroup1CounterCount : Nat := 16
def amuAmcfgrValue : UInt64 := 0x11003F13
def amuAmcgcrValue : UInt64 := 0x1004
def amuAmcg1idrValue : UInt64 := 0xFFFFFFFF
def amuAmcrHdbgBit : UInt64 := (1 : UInt64) <<< 10
def amuAmcrCg1rzBit : UInt64 := (1 : UInt64) <<< 17
def amuAmcrWritableMask : UInt64 := amuAmcrHdbgBit ||| amuAmcrCg1rzBit
def amuAmuserenrEnBit : UInt64 := 1
def amuGroup0CounterMask : UInt64 := 0xF
def amuGroup1CounterMask : UInt64 := 0xFFFF
def amuEventTypeMask : UInt64 := 0xFFFF
def amuConstFreqCyclesEvent : UInt64 := 0x4004
def amuMemStallCyclesEvent : UInt64 := 0x4005
def amuGroup0EventTypes : List UInt64 := [0x0011, 0x4004, 0x0008, 0x4005]
def amuHafgrtrValidMask : UInt64 := 0x0003FFFFFFFF001E

def amuGroup0EventType (n : Nat) : UInt64 :=
  amuGroup0EventTypes.getD n 0

private def amuAdvanceListAux (types counters : List UInt64)
    (mask delta : UInt64) (i : Nat) : List UInt64 :=
  match types, counters with
  | [], _ => counters
  | _, [] => counters
  | t :: ts, c :: cs =>
      let bit := (1 : UInt64) <<< UInt64.ofNat i
      let ev := t &&& amuEventTypeMask
      let counting :=
        ev == pmuCpuCyclesEvent || ev == amuConstFreqCyclesEvent ||
          ev == pmuInstrRetiredEvent
      let c' :=
        if (mask &&& bit) != 0 && counting then c + delta else c
      c' :: amuAdvanceListAux ts cs mask delta (i + 1)

/-- Advance enabled AMU event counters for an architectural tick. Group 0
    counters use the architected fixed event numbers; group 1 uses the
    writable AMEVTYPER1<n>_EL0 event selectors. -/
def amuAdvanceTick (m : MachineState) (delta : UInt64) : MachineState :=
  if delta == 0 then m
  else
    let p := m.sys.pmuEvents
    let c0 := amuAdvanceListAux amuGroup0EventTypes p.amCounters0
      p.amCntEn0 delta 0
    let c1 := amuAdvanceListAux p.amEventTypes1 p.amCounters1
      p.amCntEn1 delta 0
    { m with sys := { m.sys with pmuEvents :=
        { p with amCounters0 := c0, amCounters1 := c1 } } }

def amuSetCounter0 (m : MachineState) (n : Nat) (v : UInt64) : MachineState :=
  if n < amuGroup0CounterCount then
    { m with sys := { m.sys with pmuEvents :=
        { m.sys.pmuEvents with
            amCounters0 := pmuListSetAux m.sys.pmuEvents.amCounters0 n v } } }
  else m

def amuSetCounter1 (m : MachineState) (n : Nat) (v : UInt64) : MachineState :=
  if n < amuGroup1CounterCount then
    { m with sys := { m.sys with pmuEvents :=
        { m.sys.pmuEvents with
            amCounters1 := pmuListSetAux m.sys.pmuEvents.amCounters1 n v } } }
  else m

def amuSetEventType1 (m : MachineState) (n : Nat) (v : UInt64) : MachineState :=
  if n < amuGroup1CounterCount then
    { m with sys := { m.sys with pmuEvents :=
        { m.sys.pmuEvents with
            amEventTypes1 :=
              pmuListSetAux m.sys.pmuEvents.amEventTypes1 n v } } }
  else m

def amuSetEnable0 (m : MachineState) (v : UInt64) : MachineState :=
  { m with sys := { m.sys with pmuEvents :=
      { m.sys.pmuEvents with
          amCntEn0 := m.sys.pmuEvents.amCntEn0 ||| (v &&& amuGroup0CounterMask) } } }

def amuClearEnable0 (m : MachineState) (v : UInt64) : MachineState :=
  { m with sys := { m.sys with pmuEvents :=
      { m.sys.pmuEvents with
          amCntEn0 := m.sys.pmuEvents.amCntEn0 &&& ~~~(v &&& amuGroup0CounterMask) } } }

def amuSetEnable1 (m : MachineState) (v : UInt64) : MachineState :=
  { m with sys := { m.sys with pmuEvents :=
      { m.sys.pmuEvents with
          amCntEn1 := m.sys.pmuEvents.amCntEn1 ||| (v &&& amuGroup1CounterMask) } } }

def amuClearEnable1 (m : MachineState) (v : UInt64) : MachineState :=
  { m with sys := { m.sys with pmuEvents :=
      { m.sys.pmuEvents with
          amCntEn1 := m.sys.pmuEvents.amCntEn1 &&& ~~~(v &&& amuGroup1CounterMask) } } }

def amuSetVoff0 (m : MachineState) (n : Nat) (v : UInt64) : MachineState :=
  if n < amuGroup0CounterCount then
    { m with sys := { m.sys with pmuEvents :=
        { m.sys.pmuEvents with
            amVoff0 := pmuListSetAux m.sys.pmuEvents.amVoff0 n v } } }
  else m

def amuSetVoff1 (m : MachineState) (n : Nat) (v : UInt64) : MachineState :=
  if n < amuGroup1CounterCount then
    { m with sys := { m.sys with pmuEvents :=
        { m.sys.pmuEvents with
            amVoff1 := pmuListSetAux m.sys.pmuEvents.amVoff1 n v } } }
  else m

/-- FEAT_MPAM v1.0 constants: MPAMIDR value, field masks and control bits. -/
def mpamIdrValue : UInt64 := 0x000000FF001EFFFF
def mpamMpamEnBit : UInt64 := (1 : UInt64) <<< 63
def mpam3TrapLowerBit : UInt64 := (1 : UInt64) <<< 62
def mpam3WritableMask : UInt64 := 0xC000FFFFFFFFFFFF
def mpamLowFieldMask : UInt64 := 0x0000FFFFFFFFFFFF
def mpam2TrapMpam1Bit : UInt64 := (1 : UInt64) <<< 48
def mpam2TrapMpam0Bit : UInt64 := (1 : UInt64) <<< 49
def mpam2EnMpamSmBit : UInt64 := (1 : UInt64) <<< 50
def mpam2WritableLowMask : UInt64 := 0x0007FFFFFFFFFFFF
def mpamSmWritableMask : UInt64 := 0x0000FF00FFFF0000
def mpamHcrTrapIdrBit : UInt64 := (1 : UInt64) <<< 31

/-- FEAT_MPAM_PE_BW_CTRL registers/fields and writable masks. -/
def mpambwIdrValue : UInt64 := 0x10
def mpambw2TrapIdrBit : UInt64 := (1 : UInt64) <<< 52
def mpambw2Trap0Bit : UInt64 := (1 : UInt64) <<< 51
def mpambw2Trap1Bit : UInt64 := (1 : UInt64) <<< 50
def mpambw2TrapSmBit : UInt64 := (1 : UInt64) <<< 49
def mpambw3NTrapLowerBit : UInt64 := (1 : UInt64) <<< 49
def mpambwCtrlWritableMask : UInt64 := 0x60000000FFFFFFFF
def mpambw2WritableMask : UInt64 := 0x601E0000FFFFFFFF
def mpambw3WritableMask : UInt64 := 0x60020000FFFFFFFF
def mpambwCapWritableMask : UInt64 := 0x40000000FFFFFFFF
def mpamHcrWritableMask : UInt64 := 0x80000103
def mpamVpmvWritableMask : UInt64 := 0xFFFFFFFF
def mpamHcrEl0VpmenBit : UInt64 := 1
def mpamHcrEl1VpmenBit : UInt64 := 2
def mpamHcrGstappPlkBit : UInt64 := (1 : UInt64) <<< 8
def mpamIdrHasHcrBit : UInt64 := (1 : UInt64) <<< 17
def mpamPartidMaxValue : UInt64 := mpamIdrValue &&& 0xFFFF
def mpamPmgMaxValue : UInt64 := (mpamIdrValue >>> 32) &&& 0xFF
def mpamVpmrMaxValue : UInt64 := (mpamIdrValue >>> 18) &&& 7

private def mpamSetListAt : List UInt64 → Nat → UInt64 → List UInt64
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: mpamSetListAt xs n v

/-- MPAMVPM<n>_EL2 value for n = 0..7. -/
def mpamVpmValue (m : MachineState) (n : Nat) : UInt64 :=
  if n == 0 then m.sys.fgt2.mpamVpm0El2
  else m.sys.mte.mpamVpmHi.getD (n - 1) 0

/-- Update MPAMVPM<n>_EL2 for n = 0..7. -/
def writeMpamVpmReg (m : MachineState) (n : Nat) (v : UInt64) : MachineState :=
  if n == 0 then
    { m with sys := { m.sys with
        fgt2 := { m.sys.fgt2 with mpamVpm0El2 := v } } }
  else
    { m with sys := { m.sys with
        mte := { m.sys.mte with
          mpamVpmHi := mpamSetListAt m.sys.mte.mpamVpmHi (n - 1) v } } }

/-- PMSAv8 MPU constants: implemented region count and MPUIR identification. -/
def mpuNumRegions : Nat := 16
def mpuirEl1Value : UInt64 := (16 : UInt64) <<< 8
def mpuirEl2Value : UInt64 := 16

def mpuSetListAt : List UInt64 → Nat → UInt64 → List UInt64
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: mpuSetListAt xs n v

def mpuPrenrValue (xs : List UInt64) : UInt64 :=
  let rec go : Nat → List UInt64 → UInt64
    | _, [] => 0
    | i, x :: rest =>
        (if (x &&& 1) != 0 then (1 : UInt64) <<< UInt64.ofNat i else 0) |||
          go (i + 1) rest
  go 0 xs

def mpuSetPrenr (xs : List UInt64) (bits : UInt64) : List UInt64 :=
  let rec go : Nat → List UInt64 → List UInt64
    | _, [] => []
    | i, x :: rest =>
        let b : UInt64 := if ((bits >>> UInt64.ofNat i) &&& 1) != 0 then 1 else 0
        ((x &&& ~~~(1 : UInt64)) ||| b) :: go (i + 1) rest
  go 0 xs

/-- ETMv4 trace core register field masks and ID constants. -/
def trcPrgctlrMask : UInt64 := 0x1
def trcConfigrMask : UInt64 := 0x0003FFFE
def trcEventctl0rMask : UInt64 := 0xFFFFFFFF
def trcEventctl1rMask : UInt64 := 0x180F
def trcStallctlrMask : UInt64 := 0x2500
def trcTsctlrMask : UInt64 := 0xFF
def trcSyncprMask : UInt64 := 0xFFFFFFFF
def trcCcctlrMask : UInt64 := 0xFFFFFFFF
def trcBbctlrMask : UInt64 := 0x1FF
def trcTraceidrMask : UInt64 := 0x7F
def trcVictlrMask : UInt64 := 0x007F0EFF
def trcStatrValue (prg : UInt64) : UInt64 :=
  if (prg &&& 1) != 0 then 0 else 3
def trcIdr0Value : UInt64 := 0x1F00CEE0
def trcIdr1Value : UInt64 := 0x00000400
def trcIdr2Value : UInt64 := 0x00000000
def trcIdr3Value : UInt64 := 0x00000000
def trcIdr4Value : UInt64 := 0x00000000
def trcIdr5Value : UInt64 := 0x00000000
def trcIdr6Value : UInt64 := 0x00000000
def trcIdr7Value : UInt64 := 0x00000000
def trcIdr8Value : UInt64 := 0x00000000
def trcIdr9Value : UInt64 := 0x00000000
def trcIdr10Value : UInt64 := 0x00000000
def trcIdr11Value : UInt64 := 0x00000000
def trcIdr12Value : UInt64 := 0x00000000
def trcIdr13Value : UInt64 := 0x00000000

def trcRsctlrMask : UInt64 := 0x003FFFFF
def trcSsccrMask : UInt64 := 0x01FFFFFF
def trcSscsrMask : UInt64 := 0xFFFFFFFF
def trcSspcicrMask : UInt64 := 0xFF
def trcSeqevrMask : UInt64 := 0xFFFFFFFF
def trcSeqrstevrMask : UInt64 := 0xFFFFFFFF
def trcSeqstrMask : UInt64 := 0xFFFFFFFF
def trcImspecMask : UInt64 := 0xFFFFFFFF
def trcCntrldvrMask : UInt64 := 0xFFFFFFFF
def trcCntctlrMask : UInt64 := 0x0003FFFF
def trcCntvrMask : UInt64 := 0xFFFFFFFF
def trcAcvrMask : UInt64 := 0xFFFFFFFFFFFFFFFF
def trcAcatrMask : UInt64 := 0x00007FFF
def trcDvcvrMask : UInt64 := 0xFFFFFFFFFFFFFFFF
def trcDvcmrMask : UInt64 := 0xFFFFFFFFFFFFFFFF
def trcCidcvrMask : UInt64 := 0xFFFFFFFF
def trcVmidcvrMask : UInt64 := 0xFFFFFFFF
def trcCidcctlrMask : UInt64 := 0xFFFFFFFF
def trcVmidcctlrMask : UInt64 := 0xFFFFFFFF
def trcDevidValue : UInt64 := 0x0000000000000000
def trcDevtypeValue : UInt64 := 0x0000000000000013
def trcDevarchValue : UInt64 := 0x0000000047720400
def trcDevaff0Value : UInt64 := 0x0000000000000000
def trcDevaff1Value : UInt64 := 0x0000000000000000
def trcPidr0Value : UInt64 := 0x0000000000000024
def trcPidr1Value : UInt64 := 0x00000000000000B0
def trcPidr2Value : UInt64 := 0x000000000000000B
def trcPidr3Value : UInt64 := 0x0000000000000000
def trcPidr4Value : UInt64 := 0x0000000000000000
def trcPidr5Value : UInt64 := 0x0000000000000000
def trcPidr6Value : UInt64 := 0x0000000000000000
def trcPidr7Value : UInt64 := 0x0000000000000000
def trcCidr0Value : UInt64 := 0x000000000000000D
def trcCidr1Value : UInt64 := 0x0000000000000090
def trcCidr2Value : UInt64 := 0x0000000000000005
def trcCidr3Value : UInt64 := 0x00000000000000B1
def trcAuthstatusValue : UInt64 := 0x0000000000000000
def trcItctrlMask : UInt64 := 0x1
def trcClaimMask : UInt64 := 0xFF
def trcPdcrMask : UInt64 := 0x8
def trcLarKey : UInt64 := 0xC5ACCE55

def trcRegMask : TrcRegKind → UInt64
  | .rsel => trcRsctlrMask
  | .ssccr => trcSsccrMask
  | .sscsr => trcSscsrMask
  | .sspcicr => trcSspcicrMask
  | .seqevr => trcSeqevrMask
  | .imspec => trcImspecMask
  | .cntrldvr => trcCntrldvrMask
  | .cntctlr => trcCntctlrMask
  | .cntvr => trcCntvrMask
  | .acvr => trcAcvrMask
  | .acatr => trcAcatrMask
  | .dvcvr => trcDvcvrMask
  | .dvcmr => trcDvcmrMask
  | .cidcvr => trcCidcvrMask
  | .vmidcvr => trcVmidcvrMask
  | .cidcctlr => trcCidcctlrMask
  | .vmidcctlr => trcVmidcctlrMask
  | .id | .ctl => 0xFFFFFFFFFFFFFFFF

def trcIdValue (n : Nat) : UInt64 :=
  let vals : List UInt64 := [0x0000000000000000, 0x0000000000000013, 0x0000000047720400, 0x0000000000000000, 0x0000000000000000, 0x0000000000000024, 0x00000000000000B0, 0x000000000000000B, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x000000000000000D, 0x0000000000000090, 0x0000000000000005, 0x00000000000000B1, 0x0000000000000000]
  vals.getD n 0

def trcRegRead (m : MachineState) (kind : TrcRegKind) (n : Nat) : UInt64 :=
  match kind with
  | .id => trcIdValue n
  | .ctl =>
      match n with
      | 0 => m.trc.regs.getD 0x1D0 0 &&& trcItctrlMask
      | 1 => m.trc.regs.getD 0x1D1 0 &&& trcClaimMask
      | 2 => m.trc.regs.getD 0x1D1 0 &&& trcClaimMask
      | 3 => 0
      | 4 => if (m.trc.regs.getD 0x1D3 0 &&& 1) == 0 then 0x3 else 0x1
      | 5 => 0
      | 6 => 0x8 ||| (if (m.trc.regs.getD 0x1D5 0 &&& 1) != 0 then 0x2 else 0)
      | 7 => m.trc.regs.getD 0x1D7 0 &&& trcPdcrMask
      | 8 => if (m.trc.regs.getD 0x1D7 0 &&& trcPdcrMask) != 0 then 0 else 1
      | _ => 0
  | _ => m.trc.regs.getD (kind.slot n.toUInt32).toNat 0 &&& trcRegMask kind

def trcRegWrite (m : MachineState) (kind : TrcRegKind) (n : Nat)
    (v : UInt64) : MachineState :=
  match kind with
  | .id => m
  | .ctl =>
      match n with
      | 0 => { m with trc := { m.trc with
          regs := mpuSetListAt m.trc.regs 0x1D0 (v &&& trcItctrlMask) } }
      | 1 => { m with trc := { m.trc with
          regs := mpuSetListAt m.trc.regs 0x1D1
            ((m.trc.regs.getD 0x1D1 0 &&& trcClaimMask) ||| (v &&& trcClaimMask)) } }
      | 2 => { m with trc := { m.trc with
          regs := mpuSetListAt m.trc.regs 0x1D1
            ((m.trc.regs.getD 0x1D1 0 &&& trcClaimMask) &&& ~~~(v &&& trcClaimMask)) } }
      | 3 => { m with trc := { m.trc with
          regs := mpuSetListAt m.trc.regs 0x1D3
            (if v == trcLarKey then 1 else 0) } }
      | 4 | 6 | 8 => m
      | 5 => { m with trc := { m.trc with
          regs := mpuSetListAt m.trc.regs 0x1D5 (if (v &&& 1) != 0 then 1 else 0) } }
      | 7 => { m with trc := { m.trc with
          regs := mpuSetListAt m.trc.regs 0x1D7 (v &&& trcPdcrMask) } }
      | _ => m
  | _ => { m with trc := { m.trc with
      regs := mpuSetListAt m.trc.regs (kind.slot n.toUInt32).toNat
        (v &&& trcRegMask kind) } }

/-- FEAT_BRBE constants: BRBIDR0 value, control masks and trap bit positions. -/
def brbIdr0Value : UInt64 := 0x5040
def brbcrWritableMask : UInt64 := 0x00C0037B
def brbfcrWritableMask : UInt64 := 0x307F0080
def brbSbrbeShift : Nat := 32
def brbHdfgrtrBrbidrBit : Nat := 59
def brbHdfgrtrBrbctlBit : Nat := 60
def brbHdfgrtrBrbdataBit : Nat := 61
def brbNumRecords : Nat := 64
def brbFgtNbrbInjBit : Nat := 55
def brbFgtNbrbIallBit : Nat := 56
def brbInfInjWritableMask : UInt64 := 0x00007FFF00003FE3

/-- Canonicalize BRBINF_EL1/BRBINFINJ_EL1 fields according to VALID/CCU/
    TYPE[5] RES0 access rules. -/
def brbInfCanonical (v : UInt64) : UInt64 :=
  let valid := v &&& 3
  if valid == 0 then 0
  else
    let ccu := (v >>> 46) &&& 1
    let keepCcu := if ccu != 0 then (1 : UInt64) <<< 46 else 0
    let keepCC := if ccu == 0 then v &&& 0x00003FFF00000000 else 0
    let keepType := v &&& 0x3F00
    let keepEl := if valid == 2 then 0 else v &&& 0xC0
    let typeHigh := (v >>> 13) &&& 1
    let keepMpred :=
      if valid == 1 || typeHigh != 0 then 0 else v &&& 0x20
    valid ||| keepCcu ||| keepCC ||| keepType ||| keepEl ||| keepMpred

def brbSrcVisible (inf : UInt64) : Bool :=
  let valid := brbInfCanonical inf &&& 3
  valid == 2 || valid == 3

def brbTgtVisible (inf : UInt64) : Bool :=
  let valid := brbInfCanonical inf &&& 3
  valid == 1 || valid == 3

def brbRecordBank (fcr : UInt64) : Nat :=
  ((fcr >>> 28) &&& 3).toNat

def brbRecordIndex (fcr : UInt64) (n : UInt32) : Nat :=
  n.toNat + brbRecordBank fcr * 32

private def brbInsertList (lst : List UInt64) (v : UInt64) : List UInt64 :=
  v :: lst.take (brbNumRecords - 1)

def brbShiftRecordBuffer (b : BrbeState) (inf src tgt : UInt64) : BrbeState :=
  { b with
      inf := brbInsertList b.inf inf
      src := brbInsertList b.src src
      tgt := brbInsertList b.tgt tgt }

def brbReadRecordInf (fcr : UInt64) (b : BrbeState) (n : UInt32) : UInt64 :=
  let idx := brbRecordIndex fcr n
  if idx < brbNumRecords then brbInfCanonical (b.inf.getD idx 0) else 0

def brbReadRecordSrc (fcr : UInt64) (b : BrbeState) (n : UInt32) : UInt64 :=
  let idx := brbRecordIndex fcr n
  if idx < brbNumRecords then
    let inf := b.inf.getD idx 0
    if brbSrcVisible inf then b.src.getD idx 0 else 0
  else 0

def brbReadRecordTgt (fcr : UInt64) (b : BrbeState) (n : UInt32) : UInt64 :=
  let idx := brbRecordIndex fcr n
  if idx < brbNumRecords then
    let inf := b.inf.getD idx 0
    if brbTgtVisible inf then b.tgt.getD idx 0 else 0
  else 0

def brbReadInfInject (b : BrbeState) : UInt64 :=
  brbInfCanonical b.infInject

def brbReadSrcInject (b : BrbeState) : UInt64 :=
  if brbSrcVisible b.infInject then b.srcInject else 0

def brbReadTgtInject (b : BrbeState) : UInt64 :=
  if brbTgtVisible b.infInject then b.tgtInject else 0

def brbWriteInfInject (b : BrbeState) (v : UInt64) : BrbeState :=
  { b with infInject := brbInfCanonical v }

def brbWriteSrcInject (b : BrbeState) (v : UInt64) : BrbeState :=
  if brbSrcVisible b.infInject then { b with srcInject := v } else b

def brbWriteTgtInject (b : BrbeState) (v : UInt64) : BrbeState :=
  if brbTgtVisible b.infInject then { b with tgtInject := v } else b

/-- Architectural BRB_INJ: shift one record into the buffer from the injection
    registers, then set the injection registers to an UNKNOWN value (modeled
    deterministically as zero). -/
def brbInjectOperate (sys : SystemRegs) : SystemRegs :=
  let b := sys.fgt2.brbe
  let inf := brbReadInfInject b
  let src := brbReadSrcInject b
  let tgt := brbReadTgtInject b
  let b' := brbShiftRecordBuffer b inf src tgt
  { sys with fgt2 := { sys.fgt2 with brbe :=
      { b' with infInject := 0, srcInject := 0, tgtInject := 0 } } }

/-- Architectural BRB_IALL: invalidate all record entries. -/
def brbInvalidateAllOperate (sys : SystemRegs) : SystemRegs :=
  { sys with fgt2 := { sys.fgt2 with brbe :=
      { sys.fgt2.brbe with
          inf := List.replicate brbNumRecords 0
          src := List.replicate brbNumRecords 0
          tgt := List.replicate brbNumRecords 0 } } }

/-- FEAT_SPE v1.0 subset constants: ID values, writable masks and trap bits. -/
def pmbidrValue : UInt64 := 0x120
def pmsidrValue : UInt64 := 0x384CF
def pmscrWritableMask : UInt64 := 0x7FB
def pmblimitrWritableMask : UInt64 := 0xFFFFFFFFFFFFF027
def pmbsrWritableMask : UInt64 := 0x00FFFFFFFC0FFFFF
def mdcrEl2TpmsBit : UInt64 := (1 : UInt64) <<< 14
def pmsfcrWritableMask : UInt64 := 0x0007001F
def pmslatfrWritableMask : UInt64 := 0xFFFF
def pmsicrWritableMask : UInt64 := 0xFFFFFFFF
def pmsirrWritableMask : UInt64 := 0xFFFFFF01
def pmsfcrFnEBit : UInt64 := 8
def mdcrEl3EnPmsnBit : UInt64 := (1 : UInt64) <<< 36

/-- FEAT_SPE profiling buffer constants and record helpers. -/
def pmblimitrLimitMask : UInt64 := 0xFFFFFFFFFFFFF000
def pmblimitrEBit : UInt64 := 1
def pmblimitrFmShift : Nat := 1
def pmblimitrFmMask : UInt64 := 0x6
def pmbsrSBit : UInt64 := (1 : UInt64) <<< 17
def pmbsrCollBit : UInt64 := (1 : UInt64) <<< 16
def pmbsrEaBit : UInt64 := (1 : UInt64) <<< 18
def pmbsrDlBit : UInt64 := (1 : UInt64) <<< 19
def pmbsrMssMask : UInt64 := 0xFFFF
def pmbsrEcMask : UInt64 := 0xFC000000
def pmbsrMss2Mask : UInt64 := 0x00FFFFFF00000000
def speBufferFullBsc : UInt64 := 1
def speMaxRecordSize : Nat := 256
def speSampleRecordBytes : Nat := 32
def speContextRecordBytes : Nat := 24
def pmscrCxBit : UInt64 := (1 : UInt64) <<< 3
def pmscrTsBit : UInt64 := (1 : UInt64) <<< 5
def pmscrPctShift : Nat := 6
def pmscrPctMask : UInt64 := 0xC0

def pmscrEeShift : Nat := 8
def pmscrEeMask : UInt64 := 0x300
def pmscrKeBit : UInt64 := (1 : UInt64) <<< 10
def mdcrEl3PmseeShift : Nat := 51
def mdcrEl3PmseeMask : UInt64 := (0x3 : UInt64) <<< 51
def pmbirqNum : Nat := 20

/-- ESR for a Profiling exception (EC=0x3D, IL=1): ISS[5:1]=FSC and
    ISS[0]=synchronous. SPE management events use FSC=0b00001. -/
def esrForProfilingException (fsc : UInt32) (synchronous : Bool) : UInt32 :=
  ((0x3D : UInt32) <<< 26) ||| ((1 : UInt32) <<< 25) |||
    ((fsc &&& 0x1F) <<< 1) ||| (if synchronous then 1 else 0)

def speEffectivePmscrEl2Ee (m : MachineState) : UInt64 :=
  let pmsee := (m.sys.mdcrEl3 >>> UInt64.ofNat mdcrEl3PmseeShift) &&& 3
  if pmsee == 0 then 0
  else
    let checkEl2 := m.sys.security != .secure
    if !checkEl2 then 1
    else
      let ee := (m.sys.fgt2.pmscrEl2 >>> UInt64.ofNat pmscrEeShift) &&& 3
      if ee == 1 || ee == 2 then 0 else ee

def speEffectivePmscrEl1Ee (m : MachineState) : UInt64 :=
  if speEffectivePmscrEl2Ee m == 0 then 0
  else
    let ee := (m.sys.fgt2.pmscrEl1 >>> UInt64.ofNat pmscrEeShift) &&& 3
    if ee == 1 || ee == 2 then 0 else ee

/-- Target PMBSR_ELx for an "Other" Profiling Buffer management event. -/
def speEventTarget (m : MachineState) : ExceptionLevel :=
  let pmsee := (m.sys.mdcrEl3 >>> UInt64.ofNat mdcrEl3PmseeShift) &&& 3
  if pmsee == 3 then .el3
  else if speEffectivePmscrEl2Ee m == 3 then .el2
  else .el1

def speBufferEnabled (sys : SystemRegs) : Bool :=
  (sys.fgt2.pmblimitrEl1 &&& pmblimitrEBit) != 0

def speBufferStopped (sys : SystemRegs) : Bool :=
  (sys.fgt2.pmbsrEl1 &&& pmbsrSBit) != 0

def speProfilingStopped (m : MachineState) : Bool :=
  let pmsee := (m.sys.mdcrEl3 >>> UInt64.ofNat mdcrEl3PmseeShift) &&& 3
  let ee2 := speEffectivePmscrEl2Ee m
  ((m.sys.fgt2.pmbsrEl1 &&& pmbsrSBit) != 0) ||
    ((pmsee == 2 || pmsee == 3) &&
      ((m.sys.fgt2.pmbsrEl3 &&& pmbsrSBit) != 0)) ||
    ((ee2 == 2 || ee2 == 3) &&
      ((m.sys.fgt2.pmbsrEl2 &&& pmbsrSBit) != 0))

/-- Whether PMBLIMITR_EL1.{PMFZ,E} enables PMU freezing for a stopped
    profiling session. -/
def pmuSpeFreezeActive (m : MachineState) : Bool :=
  (m.sys.fgt2.pmblimitrEl1 &&& pmblimitrEBit) != 0 &&
  (m.sys.fgt2.pmblimitrEl1 &&& pmblimitrPmfzBit) != 0 &&
  speProfilingStopped m

/-- First-range event/instruction counter freeze: PMCR_EL0.FZO with any
    first-range or instruction-counter overflow flag, or PMCR_EL0.FZS with
    an active SPE freeze. -/
def pmuFirstRangeFrozen (m : MachineState) : Bool :=
  ((m.sys.pmcrEl0 &&& pmuPmcrFzoBit) != 0 &&
    (m.sys.pmovssetEl0 &&&
      (pmuFirstRangeMask m ||| pmuInstrCounterBit)) != 0) ||
  ((m.sys.pmcrEl0 &&& pmuPmcrFzsBit) != 0 && pmuSpeFreezeActive m)

/-- Second-range event counter freeze: MDCR_EL2.HPMFZO with any
    second-range overflow flag, or MDCR_EL2.HPMFZS with an active SPE
    freeze. -/
def pmuSecondRangeFrozen (m : MachineState) : Bool :=
  ((m.sys.mdcrEl2 &&& mdcrEl2HpmfzoBit) != 0 &&
    (m.sys.pmovssetEl0 &&& pmuSecondRangeMask m) != 0) ||
  ((m.sys.mdcrEl2 &&& mdcrEl2HpmfzsBit) != 0 && pmuSpeFreezeActive m)


/-- Increment one event counter by amount, returning the updated state and
    whether the counter overflowed. -/
private def pmuIncrementEventCounterRaw (m : MachineState) (idx : Nat)
    (amount : UInt64) : MachineState × Bool :=
  if pmuEventLongWidth m idx then
    let old := pmuEventCounterValue m idx
    let new := old + amount
    let overflow := new < old
    (pmuSetEventCounter m idx new, overflow)
  else
    let old := pmuEventCounterValue m idx &&& pmuEventCounterIs32Bits
    let sum := old + amount
    let new := sum &&& pmuEventCounterIs32Bits
    let overflow := sum > pmuEventCounterIs32Bits
    (pmuSetEventCounter m idx new, overflow)

def pmuCounterRangeCountingAllowed (m : MachineState) (idx : Nat) : Bool :=
  let bit := (1 : UInt64) <<< UInt64.ofNat idx
  let rangeOk :=
    if idx < pmuHpmnCount m then
      !(pmuFirstRangeFrozen m)
    else
      (m.sys.mdcrEl2 &&& mdcrEl2HpmeBit) != 0 &&
        !(pmuSecondRangeFrozen m)
  rangeOk && (pmuEventProhibitedMask m &&& bit) == 0

/-- CHAIN event from an overflowing even event counter to counter idx+1 when
    it is enabled, in the same HPMN range, configured for event 0x1E, passes
    its EL/security filter and is not prohibited/frozen. -/
def pmuChainEventIncrement (m : MachineState) (idx : Nat) : MachineState :=
  let next := idx + 1
  if idx % 2 != 0 || next >= pmuNumEventCounters then m
  else if (idx < pmuHpmnCount m) != (next < pmuHpmnCount m) then m
  else if (m.sys.pmcrEl0 &&& pmuPmcrEnableBit) == 0 then m
  else if (m.sys.pmcntensetEl0 &&&
      ((1 : UInt64) <<< UInt64.ofNat next)) == 0 then m
  else if (m.sys.pmuEvents.eventType next &&& pmuEventTypeMask) !=
      pmuChainEvent then m
  else if pmuFilteredByEL m (m.sys.pmuEvents.eventType next) then m
  else if !pmuCounterRangeCountingAllowed m next then m
  else (pmuIncrementEventCounterRaw m next 1).1

def pmuIncrementCounter (m : MachineState) (idx : Nat) (amount : UInt64) :
    MachineState :=
  if amount == 0 then m
  else if idx == pmuCycleCounterIdx then
    let old := m.sys.pmccntrEl0
    let new := old + amount
    let overflow :=
      if (m.sys.pmcrEl0 &&& pmuPmcrLongCycleBit) != 0 then new < old
      else
        let oldLo := old &&& pmuEventCounterIs32Bits
        let newLo := (oldLo + amount) &&& pmuEventCounterIs32Bits
        newLo < oldLo
    let m1 := { m with sys := { m.sys with pmccntrEl0 := new } }
    if overflow then pmuSetOverflow m1 pmuCycleCounterIdx else m1
  else if idx < pmuNumEventCounters then
    let (m1, overflow) := pmuIncrementEventCounterRaw m idx amount
    if overflow then
      let m2 := pmuSetOverflow m1 idx
      pmuChainEventIncrement m2 idx
    else m1
  else m

def pmuIncrementInstructionCounter (m : MachineState) (amount : UInt64) :
    MachineState :=
  if amount == 0 || (m.sys.pmcrEl0 &&& pmuPmcrEnableBit) == 0 ||
      (m.sys.pmcntensetEl0 &&& pmuInstrCounterBit) == 0 ||
      pmuFirstRangeProhibited m || pmuFirstRangeFrozen m ||
      pmuInstrFiltered m then m
  else
    let old := m.sys.fgt2.pmicntrEl0
    let new := old + amount
    let overflow := new < old
    let m1 := { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with pmicntrEl0 := new } } }
    if overflow then pmuSetOverflow m1 pmuInstrCounterIdx else m1

/-- PMEVTYPER TC/TH/TLC threshold function: compare the per-cycle event
    increment V (0 or 1) against the 12-bit threshold TH. -/
def pmuThresholdActive (type : UInt64) : Bool :=
  ((type >>> UInt64.ofNat pmuEventTypeTcShift) &&& pmuEventTypeTcMask) != 0 ||
  ((type >>> UInt64.ofNat pmuEventTypeThShift) &&& pmuEventTypeThMask) != 0 ||
  ((type >>> UInt64.ofNat pmuEventTypeTlcShift) &&& pmuEventTypeTlcMask) != 0

def pmuThresholdCondition (type : UInt64) (v : UInt64) : Bool :=
  let tc := (type >>> UInt64.ofNat pmuEventTypeTcShift) &&& pmuEventTypeTcMask
  let th := (type >>> UInt64.ofNat pmuEventTypeThShift) &&& pmuEventTypeThMask
  let sel := tc >>> 1
  if sel == 0 then v != th
  else if sel == 1 then v == th
  else if sel == 2 then v >= th
  else v < th

/-- FEAT_PMUv3_EDGE threshold condition using the previous-cycle relation. -/
def pmuThresholdEdgeCondition (tc v th : UInt64) (prevEq prevLess : Bool) :
    Bool :=
  let eq := v == th
  let ge := v >= th
  let lt := v < th
  if tc == 1 then !eq && prevEq
  else if tc == 2 then eq != prevEq
  else if tc == 3 then eq && !prevEq
  else if tc == 5 then ge && prevLess
  else if tc == 6 then ge != (!prevLess)
  else if tc == 7 then lt && (!prevLess)
  else false

/-- Increment produced by a thresholded event counter for `amount` cycles or
    events when the unthresholded per-cycle increment is `v`. -/
def pmuThresholdIncrement (type : UInt64) (v : UInt64) (amount : UInt64) : UInt64 :=
  if !pmuThresholdActive type then
    if v != 0 then amount else 0
  else if !pmuThresholdCondition type v then 0
  else
    let tc := (type >>> UInt64.ofNat pmuEventTypeTcShift) &&& pmuEventTypeTcMask
    if (tc &&& 1) != 0 then amount
    else if v != 0 then amount else 0

/-- One threshold evaluation producing the increment and the current
    equal/less relation for the next cycle (FEAT_PMUv3_EDGE / TH2 linking). -/
def pmuThresholdIncrementStep (type v amount prevV : UInt64) (idx : Nat)
    (prevEq prevLess : Bool) : UInt64 × Bool × Bool :=
  let tc := (type >>> UInt64.ofNat pmuEventTypeTcShift) &&& pmuEventTypeTcMask
  let te := ((type >>> UInt64.ofNat pmuEventTypeTeShift) &&&
    pmuEventTypeTeMask) != 0
  let tlc := (type >>> UInt64.ofNat pmuEventTypeTlcShift) &&&
    pmuEventTypeTlcMask
  let th := (type >>> UInt64.ofNat pmuEventTypeThShift) &&& pmuEventTypeThMask
  let eq := v == th
  let lt := v < th
  let cond :=
    if te then pmuThresholdEdgeCondition tc v th prevEq prevLess
    else pmuThresholdCondition type v
  let odd := idx % 2 == 1
  let inc :=
    if !pmuThresholdActive type then
      if v != 0 then amount else 0
    else if odd && tlc == 2 then
      if cond then prevV else 0
    else if odd && tlc == 1 then
      if !cond then prevV
      else if te then 1
      else if (tc &&& 1) != 0 then amount
      else if v != 0 then amount else 0
    else if te then
      if cond then 1 else 0
    else if !cond then 0
    else if (tc &&& 1) != 0 then amount
    else if v != 0 then amount else 0
  (inc, eq, lt)

private def pmuThresholdStateBit (mask : UInt64) (idx : Nat) : Bool :=
  ((mask >>> UInt64.ofNat idx) &&& 1) != 0

private def pmuSetThresholdStateBit (mask : UInt64) (idx : Nat)
    (on : Bool) : UInt64 :=
  let bit := (1 : UInt64) <<< UInt64.ofNat idx
  if on then mask ||| bit else mask &&& ~~~bit

private def pmuIncrementActiveAux (active : UInt64) (event amount : UInt64)
    (tickMode : Bool) (i fuel : Nat) (prevV : UInt64)
    (m : MachineState) : MachineState :=
  match fuel with
  | 0 => m
  | f + 1 =>
      let bit := (1 : UInt64) <<< UInt64.ofNat i
      let (m', nextPrevV) :=
        if (active &&& bit) != 0 then
          let type := m.sys.pmuEvents.eventType i
          let ev := type &&& pmuEventTypeMask
          let v : UInt64 :=
            if tickMode then
              if ev == pmuCpuCyclesEvent || ev == pmuInstrRetiredEvent then 1 else 0
            else
              if ev == event then 1 else 0
          if (tickMode || ev == event) && !pmuFilteredByEL m type then
            let prevEq := pmuThresholdStateBit m.sys.pmuEvents.thresholdPrevEqual i
            let prevLess := pmuThresholdStateBit m.sys.pmuEvents.thresholdPrevLess i
            let (inc, eq, less) :=
              pmuThresholdIncrementStep type v amount prevV i prevEq prevLess
            let mEq := { m with sys := { m.sys with pmuEvents :=
              { m.sys.pmuEvents with thresholdPrevEqual :=
                pmuSetThresholdStateBit m.sys.pmuEvents.thresholdPrevEqual i eq } } }
            let mLess := { mEq with sys := { mEq.sys with pmuEvents :=
              { mEq.sys.pmuEvents with thresholdPrevLess :=
                pmuSetThresholdStateBit mEq.sys.pmuEvents.thresholdPrevLess i less } } }
            let mInc := if inc != 0 then pmuIncrementCounter mLess i inc else mLess
            (mInc, inc)
          else (m, 0)
        else (m, 0)
      pmuIncrementActiveAux active event amount tickMode (i + 1) f nextPrevV m'

def pmuActiveEventCounterMask (m : MachineState) (mask : UInt64) : UInt64 :=
  let active0 :=
    mask &&& m.sys.pmcntensetEl0 &&& pmuEventCounterMask
  let active1 := active0 &&& ~~~pmuEventProhibitedMask m
  let active2 :=
    if (m.sys.mdcrEl2 &&& mdcrEl2HpmeBit) != 0 then active1
    else active1 &&& ~~~pmuSecondRangeMask m
  let frozen :=
    (if pmuFirstRangeFrozen m then pmuFirstRangeMask m else 0) |||
    (if pmuSecondRangeFrozen m then pmuSecondRangeMask m else 0)
  active2 &&& ~~~frozen

def pmuIncrementEventCounters (m : MachineState) (mask event amount : UInt64) : MachineState :=
  if (m.sys.pmcrEl0 &&& pmuPmcrEnableBit) == 0 || amount == 0 then m
  else
    let active := pmuActiveEventCounterMask m mask
    pmuIncrementActiveAux active event amount false 0 pmuNumEventCounters 0 m

/-- Advance all enabled event counters for one tick containing CPU_CYCLES
    and INST_RETIRED events, applying per-counter threshold filtering once. -/
def pmuAdvanceTickEventCounters (m : MachineState) (mask amount : UInt64) : MachineState :=
  if (m.sys.pmcrEl0 &&& pmuPmcrEnableBit) == 0 || amount == 0 then m
  else
    let active := pmuActiveEventCounterMask m mask
    pmuIncrementActiveAux active 0 amount true 0 pmuNumEventCounters 0 m

/-- Advance PMU cycle/event counters for one architectural tick. The PMCR.D
    divider scales PMCCNTR_EL0 ticks by 64 and tracks the phase remainder. -/
def pmuAdvanceTick (m : MachineState) (delta : UInt64) : MachineState :=
  if (m.sys.pmcrEl0 &&& pmuPmcrEnableBit) == 0 then m
  else
    let (cycleInc, accum) :=
      if (m.sys.pmcrEl0 &&& pmuPmcrDividerBit) != 0 then
        let total := m.sys.pmuEvents.dividerAccum + delta
        (total / 64, total % 64)
      else (delta, 0)
    let m0 := { m with sys := { m.sys with
      pmuEvents := { m.sys.pmuEvents with dividerAccum := accum } } }
    let eventProhibited := pmuFirstRangeProhibited m
    let dp := (m.sys.pmcrEl0 &&& pmuPmcrDisableCycleBit) != 0
    let hccd := m.sys.currentEl == .el2 &&
      (m.sys.mdcrEl2 &&& mdcrEl2HccdBit) != 0
    let sccd := (m.sys.security == .secure || m.sys.currentEl == .el3) &&
      (m.sys.mdcrEl3 &&& mdcrEl3SccdBit) != 0
    let mccd := m.sys.currentEl == .el3 &&
      (m.sys.mdcrEl3 &&& mdcrEl3MccdBit) != 0
    let cycleProhibited :=
      hccd || sccd || mccd ||
        ((eventProhibited || pmuFirstRangeFrozen m) && dp)
    let m1 :=
      if (m.sys.pmcntensetEl0 &&& pmuCycleCounterBit) != 0 &&
          !cycleProhibited &&
          !pmuFilteredByEL m m.sys.pmccfiltrEl0 then
        pmuIncrementCounter m0 pmuCycleCounterIdx cycleInc
      else m0
    let m2 := pmuAdvanceTickEventCounters m1 pmuAllCounterMask delta
    pmuIncrementInstructionCounter m2 delta

def writePmswincEl0 (m : MachineState) (v : UInt64) : MachineState :=
  let swMask :=
    if pmuUenActive m then
      if (m.sys.pmuserenrEl0 &&& pmuserenrSwBit) != 0 then
        pmuEventCounterMask
      else
        m.sys.fgt2.pmuacrEl1 &&& pmuEventCounterMask
    else pmuEventCounterMask
  let m1 := { m with sys := { m.sys with pmswincEl0 := v } }
  pmuIncrementEventCounters m1 (v &&& swMask) pmuSwIncrEvent 1

def speBufferDiscard (sys : SystemRegs) : Bool :=
  ((sys.fgt2.pmblimitrEl1 >>> UInt64.ofNat pmblimitrFmShift) &&& 3) == 2

def speBufferLimit (sys : SystemRegs) : UInt64 :=
  sys.fgt2.pmblimitrEl1 &&& pmblimitrLimitMask

/-- Report a Profiling Buffer management event to the routed PMBSR_ELx: set
    S and EC/MSS/MSS2 only when no previous event is pending. -/
def speSetBufferManagementEvent (m : MachineState) (ec mss mss2 : UInt64) :
    MachineState :=
  let target := speEventTarget m
  let sr :=
    match target with
    | .el3 => m.sys.fgt2.pmbsrEl3
    | .el2 => m.sys.fgt2.pmbsrEl2
    | _ => m.sys.fgt2.pmbsrEl1
  if (sr &&& pmbsrSBit) != 0 then m
  else
    let cleared := sr &&& ~~~(pmbsrMss2Mask ||| pmbsrEcMask ||| pmbsrMssMask)
    let sr' := cleared ||| pmbsrSBit |||
      ((ec &&& 0x3F) <<< 26) ||| ((mss2 &&& 0xFFFFFF) <<< 32) |||
      (mss &&& pmbsrMssMask)
    match target with
    | .el3 => { m with sys := { m.sys with fgt2 :=
        { m.sys.fgt2 with pmbsrEl3 := sr' } } }
    | .el2 => { m with sys := { m.sys with fgt2 :=
        { m.sys.fgt2 with pmbsrEl2 := sr' } } }
    | _ => { m with sys := { m.sys with fgt2 :=
        { m.sys.fgt2 with pmbsrEl1 := sr' } } }

def speSetBufferFullEvent (m : MachineState) : MachineState :=
  speSetBufferManagementEvent m 0 speBufferFullBsc 0

/-- Record a sample collision (PMBSR_ELx.COLL) on the DefaultSPEEvent
    target selected by MDCR_EL3.PMSEE and PMSCR_EL2.EE. -/
def speSetCollisionEvent (m : MachineState) : MachineState :=
  let target := speEventTarget m
  match target with
  | .el3 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with pmbsrEl3 := m.sys.fgt2.pmbsrEl3 ||| pmbsrCollBit } } }
  | .el2 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with pmbsrEl2 := m.sys.fgt2.pmbsrEl2 ||| pmbsrCollBit } } }
  | _ => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with pmbsrEl1 := m.sys.fgt2.pmbsrEl1 ||| pmbsrCollBit } } }

def speTimestampEnabled (m : MachineState) : Bool :=
  let p := m.sys.fgt2
  if m.sys.currentEl == .el2 then (p.pmscrEl2 &&& pmscrTsBit) != 0
  else (p.pmscrEl1 &&& pmscrTsBit) != 0

def speContextEl1Enabled (m : MachineState) : Bool :=
  (m.sys.fgt2.pmscrEl1 &&& pmscrCxBit) != 0 &&
    m.sys.currentEl != .el2 &&
    (m.sys.hcrEl2 &&& ((1 : UInt64) <<< 27)) == 0

def speContextEl2Enabled (m : MachineState) : Bool :=
  (m.sys.fgt2.pmscrEl2 &&& pmscrCxBit) != 0

def speContextRecordSize (m : MachineState) : Nat :=
  speSampleRecordBytes +
    (if speContextEl1Enabled m then 8 else 0) +
    (if speContextEl2Enabled m then 8 else 0)

private def speLeBytes (v : UInt64) (n : Nat) : List UInt8 :=
  (List.range n).map fun i =>
    UInt8.ofNat (((v >>> UInt64.ofNat (8 * i)) &&& 0xFF).toNat)

private def speWriteByteListAux (mem : Memory) (a : UInt64) :
    List UInt8 → Memory
  | [] => mem
  | b :: bs => speWriteByteListAux (mem.write8 a b) (a + 1) bs

/-- PC Virtual Address packet payload: PC[55:0] with NS, EL[1:0] and NSE
    in bits [63:56] as NS:EL:NSE:0000. -/
def spePcVirtualAddress (m : MachineState) : UInt64 :=
  let ns : UInt64 := if m.sys.security == .secure then 0 else 1
  let nse : UInt64 := if m.sys.security == .root then 1 else 0
  let elBits : UInt64 :=
    match m.sys.currentEl with
    | .el0 => 0 | .el1 => 1 | .el2 => 2 | .el3 => 3
  let top : UInt64 :=
    (ns <<< 7) ||| (elBits <<< 5) ||| (nse <<< 4)
  (top <<< 56) ||| (m.cpu.pc &&& 0x00FFFFFFFFFFFFFF)

/-- Build the modeled format-0 sample record bytes: operation type packet
    (2 bytes), optional context EL1 packet (0x64, 5 bytes, PMSCR_EL1.CX),
    optional context EL2 packet (0x65, 5 bytes, PMSCR_EL2.CX), PC Virtual
    Address packet (0xB0, 9 bytes), 32-bit events packet (5 bytes), then
    timestamp packet (9 bytes, PMSCR.TS=1) or End packet (1 byte),
    zero-padded to 32 bytes plus 8 bytes per context. -/
def speSampleRecordBytesFor (m : MachineState) (eventBits opClass opSubclass
    timestamp : UInt64) : List UInt8 :=
  let opHeader : UInt64 := 0x48 ||| (opClass &&& 3)
  let op : List UInt8 :=
    [UInt8.ofNat opHeader.toNat, UInt8.ofNat (opSubclass &&& 0xFF).toNat]
  let ctx1 : List UInt8 :=
    if speContextEl1Enabled m then
      (0x64 : UInt8) :: speLeBytes m.sys.contextidrEl1 4
    else []
  let ctx2 : List UInt8 :=
    if speContextEl2Enabled m then
      (0x65 : UInt8) :: speLeBytes m.sys.fgt2.contextidrEl2 4
    else []
  let pcPacket : List UInt8 :=
    (0xB0 : UInt8) :: speLeBytes (spePcVirtualAddress m) 8
  let events : List UInt8 :=
    (0x62 : UInt8) :: speLeBytes (eventBits &&& 0xFFFFFFFF) 4
  let tail : List UInt8 :=
    if speTimestampEnabled m then
      (0x71 : UInt8) :: speLeBytes timestamp 8
    else [0x01]
  let base := op ++ ctx1 ++ ctx2 ++ pcPacket ++ events ++ tail
  let size := speContextRecordSize m
  base ++ List.replicate (size - base.length) 0

/-- Write a sample record to the profiling buffer at PMBPTR_EL1 when the
    buffer is enabled, not stopped/discarding, and has room for a maximum-size
    record. Raises the PMBSR buffer-full management event otherwise. -/
def speWriteSampleRecord (m : MachineState) (eventBits opClass opSubclass
    timestamp : UInt64) : MachineState :=
  let sys := m.sys
  let ptr := sys.fgt2.pmbptrEl1
  let limit := speBufferLimit sys
  if !speBufferEnabled sys || speProfilingStopped m || speBufferDiscard sys then
    m
  else if limit < ptr + UInt64.ofNat speMaxRecordSize then
    speSetBufferFullEvent m
  else
    let bytes :=
      speSampleRecordBytesFor m eventBits opClass opSubclass timestamp
    let mem := speWriteByteListAux m.cpu.mem ptr bytes
    let m1 := { m with cpu := { m.cpu with mem := mem } }
    let recordBytes := speContextRecordSize m
    { m1 with sys := { m1.sys with fgt2 := { m1.sys.fgt2 with
      pmbptrEl1 := ptr + UInt64.ofNat recordBytes } } }


/-- Debug architecture constants and breakpoint/watchpoint matching. -/
def dbgNumSlots : Nat := 64
def dbgSlotsPerBank : Nat := 16
def dbgMdscrSsBit : UInt64 := 1
def dbgMdscrTdccBit : UInt64 := (1 : UInt64) <<< 12
def dbgMdscrKdeBit : UInt64 := (1 : UInt64) <<< 13
def dbgMdscrMdeBit : UInt64 := (1 : UInt64) <<< 15
def dbgMdscrEmbweBit : UInt64 := (1 : UInt64) <<< 32
def dbgMdscrEnStepopBit : UInt64 := (1 : UInt64) <<< 50
/-- MDSELR_EL1.BANK bits[5:4] and MDSTEPOP_EL1 OPCODE bits[31:0]. -/
def mdselrBankShift : Nat := 4
def mdselrBankFieldMask : UInt64 := 3
def mdselrWritableMask : UInt64 := 0x30
def mdstepopOpcodeMask : UInt64 := 0xFFFFFFFF
def mdccintRxBit : UInt64 := (1 : UInt64) <<< 30
def mdccintTxBit : UInt64 := (1 : UInt64) <<< 29
def mdccintWritableMask : UInt64 := mdccintRxBit ||| mdccintTxBit
def mdccsrRxFullBit : UInt64 := (1 : UInt64) <<< 30
def mdccsrTxFullBit : UInt64 := (1 : UInt64) <<< 29
def dccDataMask : UInt64 := 0xFFFFFFFF
def dbgClaimMask : UInt64 := 0xFF
def dbgAuthStatusValue : UInt64 := 0xFF
def dbgVcr32Mask : UInt64 := 0xDE0000DE
/-- OSLSR_EL1.OSLM implemented value (bits [3,0] = 0b10 -> bit 3 set). -/
def oslsrOslmValue : UInt64 := 8
def oslsrOsLockBit : UInt64 := 2
/-- OSDLR_EL1.DLK and DBGPRCR_EL1.CORENPDRQ field bits. -/
def osdlrDlkBit : UInt64 := 1
def dbgprcrCorenpdrqBit : UInt64 := 1
def dbgBcrEnableBit : UInt64 := 1
def dbgBcrBasShift : Nat := 5
def dbgBcrPrivilegeEl1 : UInt64 := 1
def dbgBcrPrivilegeEl0 : UInt64 := 2

def DebugRegs.setBvr (d : DebugRegs) (n : Nat) (v : UInt64) : DebugRegs :=
  { d with bvr := pmuListSetAux d.bvr n v }

def DebugRegs.setBcr (d : DebugRegs) (n : Nat) (v : UInt64) : DebugRegs :=
  { d with bcr := pmuListSetAux d.bcr n v }

def DebugRegs.setWvr (d : DebugRegs) (n : Nat) (v : UInt64) : DebugRegs :=
  { d with wvr := pmuListSetAux d.wvr n v }

def DebugRegs.setWcr (d : DebugRegs) (n : Nat) (v : UInt64) : DebugRegs :=
  { d with wcr := pmuListSetAux d.wcr n v }

/-- MDCCSR_EL0 read value from the DCC status flags. -/
def DebugRegs.mdccsrValue (d : DebugRegs) : UInt64 :=
  (if d.rxFull then mdccsrRxFullBit else 0) |||
    (if d.txFull then mdccsrTxFullBit else 0)

/-- DBGDTR_EL0 half-duplex 64-bit read value: when RXfull is set,
    MRS returns DTRTX in bits [63:32] and DTRRX in bits [31:0]. -/
def DebugRegs.dbgdtrValue (d : DebugRegs) : UInt64 :=
  if d.rxFull then
    ((d.dtrtx &&& dccDataMask) <<< 32) ||| (d.dtrrx &&& dccDataMask)
  else 0

/-- DBGDTRRX_EL0 32-bit read value. -/
def DebugRegs.dbgdtrrxValue (d : DebugRegs) : UInt64 :=
  if d.rxFull then d.dtrrx &&& dccDataMask else 0

def mdcrTdeBit : UInt64 := (1 : UInt64) <<< 8
def mdcrTdaBit : UInt64 := (1 : UInt64) <<< 9
def mdcrTdosaBit : UInt64 := (1 : UInt64) <<< 10
def mdcrTdraBit : UInt64 := (1 : UInt64) <<< 11
def mdcrSddBit : UInt64 := (1 : UInt64) <<< 16
def mdcrTdccBit : UInt64 := (1 : UInt64) <<< 27
/-- FEAT_Debugv8p9/FEAT_STEP2 MDCR_EL2/EL3 controls. -/
def mdcrEl2EbweBit : UInt64 := (1 : UInt64) <<< 43
def mdcrEl3EbweBit : UInt64 := (1 : UInt64) <<< 43
def mdcrEl2EnStepopBit : UInt64 := (1 : UInt64) <<< 50
def mdcrEl3EnStepopBit : UInt64 := (1 : UInt64) <<< 50
/-- FEAT_TRF MDCR_EL2/EL3.TTRF trace filter access trap bits. -/
def mdcrEl2TtrfBit : UInt64 := (1 : UInt64) <<< 19
def mdcrEl3TtrfBit : UInt64 := (1 : UInt64) <<< 19
/-- TRFCR_EL1/EL2 implemented field mask: DnVM/KE/EE/TS/CX/E1TRE/E0TRE. -/
def trfcrWritableMask : UInt64 := 0xF6B
def nv2TrfcrEl1Offset : UInt64 := 0x880
/-- FEAT_ITE TRCITECR_EL1/EL2 field mask, MDCR_EL3.EnITE bit and NV2 offset. -/
def trcitecrWritableMask : UInt64 := 0x3
def mdcrEl3EnItBit : UInt64 := (1 : UInt64) <<< 47
def nv2TrcitecrEl1Offset : UInt64 := 0x888
/-- FEAT_TRBE trace buffer register field masks and controls. -/
def trblimitrWritableMask : UInt64 := 0xFFFFFFFFFFFFF03F
def trbbaserWritableMask : UInt64 := 0xFFFFFFFFFFFFF000
def trbtrgWritableMask : UInt64 := 0xFFFFFFFF
def trbmarWritableMask : UInt64 := 0x3FF
def trbsrWritableMask : UInt64 := 0x00FFFFFFFC76FFFF
def trbidrFixedValue : UInt64 := 0x126
def trbmpamWritableMask : UInt64 := 0x7FFFFFF
def nv2TrbsrOffset : UInt64 := 0x860
def mdcrEl3EnTb2Bit : UInt64 := (1 : UInt64) <<< 39
/-- FEAT_AIE controls: SCR_EL3.AIEn bit46, TCR2.AIE bit4, TCR_EL3.AIE bit37. -/
def scrAienBit : UInt64 := (1 : UInt64) <<< 46
def tcr2AieBit : UInt64 := (1 : UInt64) <<< 4
def tcr3AieBit : UInt64 := (1 : UInt64) <<< 37
def nv2Mair2El1Offset : UInt64 := 0x280
def nv2Amair2El1Offset : UInt64 := 0x288
/-- FEAT_HACDBS controls, register masks and NV2 offsets. -/
def scrHacdbsenBit : UInt64 := (1 : UInt64) <<< 61
def scrGpfBit : UInt64 := (1 : UInt64) <<< 48
def scrHdbssenBit : UInt64 := (1 : UInt64) <<< 60
def hacdbsEnBit : UInt64 := (1 : UInt64) <<< 11
def hacdbsSzMask : UInt64 := 0xF
def hacdbsBaddrMask : UInt64 := 0x00FFFFFFFFFFF000
def hacdbsConsMask : UInt64 := 0xC00000000007FFFF
def nv2HacdbsbrOffset : UInt64 := 0x2F0
def nv2HacdbsconsOffset : UInt64 := 0x308
/-- FEAT_RME granule protection control constants. -/
def gpccrGpcbwBit : UInt64 := (1 : UInt64) <<< 29
def gpccrGpcBit : UInt64 := (1 : UInt64) <<< 16
def gpccrL0gptszEncoded : UInt64 := (0x4 : UInt64) <<< 20
def gpccrWritableMask : UInt64 := 0x000000003F0BFFEF
def gptbrFieldMask : UInt64 := 0x00000FFFFFFFFFFF
def gpcbwFieldMask : UInt64 := 0x000000FF03FFFFFF
/-- FEAT_HDBSS dirty-state tracking structure constants. -/
def hdbssBaddrMask : UInt64 := 0x00FFFFFFFFFFF000
def hdbssSzMask : UInt64 := 0xF
def hdbssProdMask : UInt64 := 0xFC07FFFF
def hdbssProdFscMask : UInt64 := 0xFC000000
def hdbssProdIndexMask : UInt64 := 0x7FFFF
def hdbssFscExternalAbort : UInt64 := 0x40000000
def hdbssFscGpf : UInt64 := 0xA0000000
def vtcrEl2HdbssBit : UInt64 := (1 : UInt64) <<< 45
def nv2HdbssbrOffset : UInt64 := 0x2E0
def nv2HdbssprodOffset : UInt64 := 0x300
/-- FEAT_SPMU fixed register subset constants. -/
def mdcrEl2EnSpmBit : UInt64 := (1 : UInt64) <<< 15
def dbgMdscrEnSpmBit : UInt64 := (1 : UInt64) <<< 34
def spmSelShift : Nat := 4
def spmSelMask : UInt64 := 0x3F
def spmBankMask : UInt64 := 3
def spmSelrWritableMask : UInt64 := 0x3F3
def spmAccessrWritableMask : UInt64 := 3
def spmCounterMask : UInt64 := 0xFFFF
def spmcrWritableMask : UInt64 := 0xE11
def spmscrWritableMask : UInt64 := 0xFFFFFFFF00000011
def spmscrRaoBit : UInt64 := (1 : UInt64) <<< 31
def spmrootcrWritableMask : UInt64 := 0xFFFFFFFF0000000B
def spmrootcrRaoBit : UInt64 := (1 : UInt64) <<< 31
def spmcfgrValue : UInt64 := 0x1FB3F0F
def spmiidrValue : UInt64 := 0x43B
def spmdevarchValue : UInt64 := 0x4770143B
def spmdevaffValue : UInt64 := 0x80000000
def spmrootcrFgwte3Bit : Nat := 17
def nv2SpmaccessrOffset : UInt64 := 0x8E8
/-- FEAT_SPE_nVM PMBMAR_EL1 and MDCR_EL3 SPE extension controls. -/
def pmbmarWritableMask : UInt64 := 0x3FF
def mdcrEl3EnPms4Bit : UInt64 := (1 : UInt64) <<< 55
def mdcrEl3NspbeBit : UInt64 := (1 : UInt64) <<< 11
/-- FEAT_SPE_FDS PMSDSFR_EL1 controls and NV2 offset. -/
def pmsdsfrWritableMask : UInt64 := 0xFFFFFFFFFFFFFFFF
def mdcrEl3EnPms3Bit : UInt64 := (1 : UInt64) <<< 42
def nv2PmsdsfrOffset : UInt64 := 0x858
def pmsfcrFdsBit : UInt64 := (1 : UInt64) <<< 4
/-- FEAT_MEC controls and MECID storage constants. -/
def scrMecenBit : UInt64 := (1 : UInt64) <<< 49
def tcr2Amec0Bit : UInt64 := (1 : UInt64) <<< 12
def tcr2Amec1Bit : UInt64 := (1 : UInt64) <<< 13
def tcr2PnchBit : UInt64 := 1
def tcr2El2WritableMask : UInt64 := 0xF83F
def tcrEl2A1Bit : UInt64 := (1 : UInt64) <<< 22
def mecidWritableMask : UInt64 := 0xFFFF
def mecidrEl2Widthm1 : UInt64 := 0xF
def mecidrEl2Value : UInt64 := 0xF
def defaultMecid : UInt64 := 0
def mdcrEl3NstbShift : Nat := 24
def mdcrEl3NstbMask : UInt64 := 0x3000000
def mdcrEl3NstbeBit : UInt64 := (1 : UInt64) <<< 26
def mdcrEl3TrbeeShift : Nat := 53
def mdcrEl3TrbeeMask : UInt64 := 0x60000000000000
def mdcrEl2E2tbBit : UInt64 := (1 : UInt64) <<< 24
def mdcrEl2DebugMask : UInt64 :=
  mdcrTdccBit ||| mdcrTdeBit ||| mdcrTdaBit ||| mdcrTdosaBit ||| mdcrTdraBit
def mdcrEl3DebugMask : UInt64 :=
  mdcrTdccBit ||| mdcrTdaBit ||| mdcrTdosaBit ||| mdcrSddBit
def mdcrEl2ResetValue : UInt64 := 31

def dbgSecureDebugDisabled (m : MachineState) : Bool :=
  m.sys.security == .secure && (m.sys.mdcrEl3 &&& mdcrSddBit) != 0

def dbgOsLocked (m : MachineState) : Bool :=
  (m.sys.oslarEl1 &&& 1) != 0

/-- DoubleLockStatus(): true when OSDLR_EL1.DLK=1, DBGPRCR_EL1.CORENPDRQ=0
    and the PE is in Non-debug state. Suppresses self-hosted debug exceptions. -/
def dbgDoubleLocked (m : MachineState) : Bool :=
  (m.sys.osdlrEl1 &&& osdlrDlkBit) != 0 &&
    (m.sys.dbgprcrEl1 &&& dbgprcrCorenpdrqBit) == 0 && !m.cpu.halted

def dbgMonitorsEnabled (m : MachineState) : Bool :=
  let md := m.sys.mdscrEl1
  if dbgSecureDebugDisabled m then false
  else if dbgDoubleLocked m then false
  else if (md &&& dbgMdscrMdeBit) == 0 then false
  else if m.sys.currentEl == .el1 && (md &&& dbgMdscrKdeBit) == 0 then false
  else true

def dbgPrivMatches (priv : UInt64) (el : ExceptionLevel) : Bool :=
  match el with
  | .el0 => (priv &&& dbgBcrPrivilegeEl0) != 0
  | _ => (priv &&& dbgBcrPrivilegeEl1) != 0

/-- Effective MDCR_EL3.EBWE: gates extended breakpoint/watchpoint banks and
    MDSELR_EL1.BANK when MDCR_EL3.EBWE is zero. -/
def dbgEl3Ebwe (m : MachineState) : Bool :=
  (m.sys.mdcrEl3 &&& mdcrEl3EbweBit) != 0

/-- Effective MDCR_EL2.EBWE: ignored when MDCR_EL3.EBWE is zero. -/
def dbgEl2Ebwe (m : MachineState) : Bool :=
  dbgEl3Ebwe m && (m.sys.mdcrEl2 &&& mdcrEl2EbweBit) != 0

/-- Effective MDSCR_EL1.EMBWE: ignored when MDCR_EL3.EBWE or effective
    MDCR_EL2.EBWE is zero. -/
def dbgEmbwe (m : MachineState) : Bool :=
  dbgEl2Ebwe m && (m.sys.mdscrEl1 &&& dbgMdscrEmbweBit) != 0

/-- SelfHostedExtendedBPWPEnabled: breakpoints/watchpoints >= 16 are active
    only when the extended breakpoint/watchpoint controls are enabled. -/
def dbgExtendedBpwpEnabled (m : MachineState) : Bool := dbgEmbwe m

/-- Effective MDSELR_EL1.BANK selecting which group of 16 breakpoint or
    watchpoint slots is accessed by DBGBVR/BCR/WVR/WCR aliases. -/
def dbgMdslrBank (m : MachineState) : UInt64 :=
  let raw := (m.sys.fgt2.mdselrEl1 >>> UInt64.ofNat mdselrBankShift) &&&
    mdselrBankFieldMask
  let enabled : Bool :=
    match m.sys.currentEl with
    | .el3 => dbgEl3Ebwe m
    | .el2 => dbgEl2Ebwe m
    | .el1 => dbgEmbwe m
    | .el0 => false
  if enabled then raw else 0

/-- Hardware breakpoint/watchpoint slot accessed by a DBGBVR/BCR/WVR/WCR
    alias with index `n` under the current MDSELR_EL1.BANK selection. -/
def dbgSlotIndex (m : MachineState) (n : Nat) : Nat :=
  (dbgMdslrBank m).toNat * dbgSlotsPerBank + n

private def dbgBreakpointMatchAux (m : MachineState) (pc : UInt64)
    (i fuel : Nat) : Bool :=
  match fuel with
  | 0 => false
  | f + 1 =>
      let ctrl := m.sys.debug.bcr.getD i 0
      let enabled := (ctrl &&& dbgBcrEnableBit) != 0 &&
        (i < dbgSlotsPerBank || dbgExtendedBpwpEnabled m)
      let typ := (ctrl >>> 3) &&& 3
      let priv := (ctrl >>> 1) &&& 3
      let bas := (ctrl >>> 5) &&& 0xFF
      let bvr := m.sys.debug.bvr.getD i 0
      let hit :=
        enabled && typ == 0 && dbgPrivMatches priv m.sys.currentEl &&
          (bvr &&& ~~~(3 : UInt64)) == (pc &&& ~~~(3 : UInt64)) &&
          (((bas >>> UInt64.ofNat ((pc &&& 3).toNat)) &&& 1) != 0)
      if hit then true else dbgBreakpointMatchAux m pc (i + 1) f

def dbgBreakpointHitAt (m : MachineState) (pc : UInt64) : Bool :=
  if !dbgMonitorsEnabled m || dbgOsLocked m then false
  else dbgBreakpointMatchAux m pc 0 dbgNumSlots

private def dbgBasLaneHit (wvr bas byteAddr : UInt64) : Bool :=
  (byteAddr &&& ~~~(7 : UInt64)) == (wvr &&& ~~~(7 : UInt64)) &&
    (((bas >>> UInt64.ofNat ((byteAddr &&& 7).toNat)) &&& 1) != 0)

private def dbgWatchRangeHit (wvr bas addr : UInt64) : Nat → Bool
  | 0 => false
  | n + 1 => dbgBasLaneHit wvr bas addr ||
      dbgWatchRangeHit wvr bas (addr + 1) n

private def dbgWatchpointMatchAux (m : MachineState) (addr : UInt64)
    (size : Nat) (isWrite : Bool) (i fuel : Nat) : Bool :=
  match fuel with
  | 0 => false
  | f + 1 =>
      let ctrl := m.sys.debug.wcr.getD i 0
      let enabled := (ctrl &&& dbgBcrEnableBit) != 0 &&
        (i < dbgSlotsPerBank || dbgExtendedBpwpEnabled m)
      let typ := (ctrl >>> 3) &&& 3
      let priv := (ctrl >>> 1) &&& 3
      let bas := (ctrl >>> 5) &&& 0xFF
      let wvr := m.sys.debug.wvr.getD i 0
      let typeOk :=
        if isWrite then typ == 2 || typ == 3
        else typ == 1 || typ == 3
      let hit :=
        enabled && typeOk && dbgPrivMatches priv m.sys.currentEl &&
          dbgWatchRangeHit wvr bas addr size
      if hit then true else dbgWatchpointMatchAux m addr size isWrite (i + 1) f

def dbgWatchpointHit (m : MachineState) (addr : UInt64) (size : Nat)
    (isWrite : Bool) : Bool :=
  if !dbgMonitorsEnabled m || dbgOsLocked m then false
  else dbgWatchpointMatchAux m addr size isWrite 0 dbgNumSlots

def dbgSoftwareStepActive (m : MachineState) : Bool :=
  dbgMonitorsEnabled m && !dbgOsLocked m &&
    (m.sys.mdscrEl1 &&& dbgMdscrSsBit) != 0

/-- SCR_EL3 routing bits modelled by the secure exception path. -/
def scrNsBit : UInt64 := 1
def scrNseBit : UInt64 := (1 : UInt64) <<< 62
def scrIrqBit : UInt64 := 2
def scrFiqBit : UInt64 := 4
def scrEaBit : UInt64 := 8
def scrSmdBit : UInt64 := (1 : UInt64) <<< 7
def scrHceBit : UInt64 := (1 : UInt64) <<< 8
def scrTwiBit : UInt64 := (1 : UInt64) <<< 12
def scrTweBit : UInt64 := (1 : UInt64) <<< 13
/-- FEAT_TWED SCR_EL3.TWEDEn bit 29 and TWEDEL bits [33:30]. -/
def scrTwedEnBit : UInt64 := (1 : UInt64) <<< 29
def scrTwedelShift : Nat := 30
def scrTwedelMask : UInt64 := (0xF : UInt64) <<< 30
def scrTlorBit : UInt64 := (1 : UInt64) <<< 14
def scrApkBit : UInt64 := (1 : UInt64) <<< 16
def scrEnas0Bit : UInt64 := (1 : UInt64) <<< 36
def scrAdenBit : UInt64 := (1 : UInt64) <<< 37
def scrSctlr2enBit : UInt64 := (1 : UInt64) <<< 44
def scrTcr2enBit : UInt64 := (1 : UInt64) <<< 43
def scrPienBit : UInt64 := (1 : UInt64) <<< 45
def scrApiBit : UInt64 := (1 : UInt64) <<< 17
def scrAtaBit : UInt64 := (1 : UInt64) <<< 26
def scrTerrBit : UInt64 := (1 : UInt64) <<< 15
def scrFgtenBit : UInt64 := (1 : UInt64) <<< 27
def scrFgten2Bit : UInt64 := (1 : UInt64) <<< 59
def scrEcvenBit : UInt64 := (1 : UInt64) <<< 28
def scrHxenBit : UInt64 := (1 : UInt64) <<< 38
def scrGcsenBit : UInt64 := (1 : UInt64) <<< 39
def scrTrndrBit : UInt64 := (1 : UInt64) <<< 40
def scrEnscxtBit : UInt64 := (1 : UInt64) <<< 25
def scrEntp2Bit : UInt64 := (1 : UInt64) <<< 41
def scrD128enBit : UInt64 := (1 : UInt64) <<< 47
def scrEnIdcp128Bit : UInt64 := (1 : UInt64) <<< 55
def scrEnfpmBit : UInt64 := (1 : UInt64) <<< 50
def scrAmvoffenBit : UInt64 := (1 : UInt64) <<< 35
def scrTid3Bit : UInt64 := (1 : UInt64) <<< 22
def scrTid5Bit : UInt64 := (1 : UInt64) <<< 23
def scrFienBit : UInt64 := (1 : UInt64) <<< 21
def scrTwerrBit : UInt64 := (1 : UInt64) <<< 52
def scrPfarenBit : UInt64 := (1 : UInt64) <<< 53
def scrSrmaskenBit : UInt64 := (1 : UInt64) <<< 54
def scrRcwmaskenBit : UInt64 := (1 : UInt64) <<< 42
def scrTmeaBit : UInt64 := (1 : UInt64) <<< 51
def scrEaseBit : UInt64 := (1 : UInt64) <<< 19
def scrNmeaBit : UInt64 := (1 : UInt64) <<< 20
/-- FEAT_E3DSE delegated SError controls. -/
def scrEnDseBit : UInt64 := (1 : UInt64) <<< 58
def scrDseBit : UInt64 := (1 : UInt64) <<< 57
def scrStBit : UInt64 := (1 : UInt64) <<< 11
def scrEel2Bit : UInt64 := (1 : UInt64) <<< 18

/-- SCTLR_EL1/EL2.EnFPM enable for indirect FPMR accesses (FEAT_FPMR). -/
def sctlrEnfpmBit : UInt64 := (1 : UInt64) <<< 34
def sctlrAta0Bit : UInt64 := (1 : UInt64) <<< 42
def sctlrAtaBit : UInt64 := (1 : UInt64) <<< 43
/-- FEAT_MTE_STORE_ONLY store-only tag check controls. -/
def sctlrTcso0Bit : UInt64 := (1 : UInt64) <<< 58
def sctlrTcsoBit : UInt64 := (1 : UInt64) <<< 59
/-- FEAT_LS64 access-enable bits SCTLR_ELx.EnASR/EnAS0/EnALS. -/
def sctlrEnAsrBit : UInt64 := (1 : UInt64) <<< 54
def sctlrEnAs0Bit : UInt64 := (1 : UInt64) <<< 55
def sctlrEnAlsBit : UInt64 := (1 : UInt64) <<< 56
/-- FEAT_MOPS enable bit SCTLR_ELx.MSCEn[33] and mismatch ESR base. -/
def sctlrMscenBit : UInt64 := (1 : UInt64) <<< 33
def esrForMopsMismatchBase : UInt32 := 0x9E000000
def otherInstrTrapEsrBase : UInt32 := 0x2A000000

/-- FEAT_RNG deterministic model values and feature query.  Architecturally
    RNDR/RNDRRS return an unpredictable 64-bit value; the model uses fixed
    non-zero values and reports success with PSTATE.NZCV = 0b0100. -/
def rndrValue : UInt64 := 0x4D595DF4D0F33173
def rndrrsValue : UInt64 := 0x9E3779B97F4A7C15

def featRngImplemented (m : MachineState) : Bool :=
  ((m.sys.idAa64Isar0El1 >>> 60) &&& 0xF) != 0

/-- FEAT_AFP (ID_AA64MMFR1_EL1.AFP) and FEAT_RPRES
    (ID_AA64ISAR2_EL1.RPRES) feature queries. -/
def featAfpImplemented (m : MachineState) : Bool :=
  ((m.idExt.idAa64Mmfr1El1 >>> 44) &&& 0xF) != 0

def featRpresImplemented (m : MachineState) : Bool :=
  ((m.idExt.idAa64Isar2El1 >>> 4) &&& 0xF) != 0

/-- FEAT_GCS register field bits, valid masks, FGT bits and exception syndromes. -/
def gcscrPcrselBit : UInt64 := 1
def gcscrRvchkenBit : UInt64 := (1 : UInt64) <<< 5
def gcscrExlockenBit : UInt64 := (1 : UInt64) <<< 6
def gcscrPushmenBit : UInt64 := (1 : UInt64) <<< 8
def gcscrStrenBit : UInt64 := (1 : UInt64) <<< 9
def gcscre0NtrBit : UInt64 := (1 : UInt64) <<< 10
def gcscrWritableMask : UInt64 := 0x361
def gcscre0WritableMask : UInt64 := 0x761
def gcsprPtrMask : UInt64 := 0xFFFFFFFFFFFFFFF8
def spsrExlockBit : UInt64 := (1 : UInt64) <<< 34
def spsrBtypeShift : Nat := 10
def spsrBtypeMask : UInt64 := 0xC00
def sctlrBt0Bit : UInt64 := (1 : UInt64) <<< 35
def sctlrBt1Bit : UInt64 := (1 : UInt64) <<< 36
def esrForBranchTargetBase : UInt32 := 0x36000000

def hfgrtrNgcsEl0Bit : Nat := 52
def hfgrtrNgcsEl1Bit : Nat := 53
def hfgitrNgcspushmBit : Nat := 57
def hfgitrNgcsstrBit : Nat := 58
def hfgitrNgcseppBit : Nat := 59
def esrForGcsFailBase : UInt32 := 0xB6000000
def esrForGcsDataCheck (it rn : UInt32) : UInt32 :=
  esrForGcsFailBase ||| (it &&& (0x1F : UInt32)) |||
    ((rn &&& (0x1F : UInt32)) <<< 5)
def esrForGcsExlock : UInt32 :=
  esrForGcsFailBase ||| ((1 : UInt32) <<< 20)
def esrForGcsStrtrap (rn rt : Reg) : UInt32 :=
  esrForGcsFailBase ||| ((2 : UInt32) <<< 20) |||
    ((rn.val.toUInt32 &&& (0x1F : UInt32)) <<< 10) |||
    ((rt.val.toUInt32 &&& (0x1F : UInt32)) <<< 5)
def gcsItPret : UInt32 := 0
def gcsItPopm : UInt32 := 1
def gcsItPretaa : UInt32 := 2
def gcsItPretab : UInt32 := 3
def gcsItSs1 : UInt32 := 4
def gcsItSs2 : UInt32 := 5
def gcsItPopcx : UInt32 := 8
def gcsItPopx : UInt32 := 9
def nv2GcsprEl1Offset : UInt64 := 0x8C0
def nv2GcscrEl1Offset : UInt64 := 0x8D0

/-- ESR for a trapped AArch64 SYS/SYSL system instruction (EC=0x18, IL=1). -/
def esrForSysInstrTrapWord (w : UInt32) : UInt32 :=
  let op0 := (w >>> 19) &&& 3
  let op2 := (w >>> 5) &&& 7
  let op1 := (w >>> 16) &&& 7
  let crn := (w >>> 12) &&& 15
  let rt := w &&& 31
  let crm := (w >>> 8) &&& 15
  let dir := (w >>> 21) &&& 1
  (0x62000000 : UInt32) ||| (op0 <<< 20) ||| (op2 <<< 17) |||
    (op1 <<< 14) ||| (crn <<< 10) ||| (rt <<< 5) |||
    (crm <<< 1) ||| dir

/-- ESR_ELx syndrome for a trapped MRRS/MSRR 128-bit System register access
    (EC=0x14, IL=1) with the 128-bit ISS layout (Rt at bits [9:6]). -/
def esrForSysReg128Trap (id : SysRegId) (isWrite : Bool) (rt : Reg) : UInt32 :=
  let code := id.code
  let op0 := (code >>> 19) &&& 3
  let op2 := (code >>> 5) &&& 7
  let op1 := (code >>> 16) &&& 7
  let crn := (code >>> 12) &&& 15
  let crm := (code >>> 8) &&& 15
  let rtbits := rt.val.toUInt32 &&& 31
  let dir : UInt32 := if isWrite then 0 else 1
  (0x52000000 : UInt32) ||| (op0 <<< 20) ||| (op2 <<< 17) |||
    (op1 <<< 14) ||| (crn <<< 10) ||| (rtbits <<< 6) |||
    (crm <<< 1) ||| dir

/-- ESR_ELx for an EL0 MSR DAIFSet/DAIFClr trap when SCTLR_EL1.UMA=0.
    EC=0x18 with Op0=0, Op1=6/7, CRn=4, CRm=imm4, Rt=31. -/
def esrForDaifImmTrap (isClr : Bool) (imm : UInt32) : UInt32 :=
  let op1 : UInt32 := if isClr then 7 else 6
  (0x62000000 : UInt32) ||| ((3 : UInt32) <<< 17) |||
    (op1 <<< 14) ||| ((4 : UInt32) <<< 10) |||
    ((31 : UInt32) <<< 5) ||| ((imm &&& 0xF) <<< 1)

def esrForGcsPushmTrap (rt : Reg) : UInt32 :=
  esrForSysInstrTrapWord ((0xD50B7700 : UInt32) ||| (rt.val.toUInt32 &&& 31))
def esrForGcsPushxTrap : UInt32 :=
  esrForSysInstrTrapWord 0xD508779F
def esrForGcsPopcxTrap : UInt32 :=
  esrForSysInstrTrapWord 0xD50877BF

/-- SCTLR_EL1/EL2.EnRCTX: enable EL0 execution of FEAT_SPECRES
    prediction-restriction SYS instructions. -/
def sctlrEnRctxBit : UInt64 := (1 : UInt64) <<< 10
/-- SCTLR_EL1/EL2.EnTP2: enable EL0 access to TPIDR2_EL0. -/
def sctlrEntp2Bit : UInt64 := (1 : UInt64) <<< 60

def predRctxFgtBit : PredRctxKind → Nat
  | .cfp => 48
  | .dvp => 49
  | .cpp => 50
  | .cosp => 60

/-- SCTLR_ELx.TCF/TCF0 tag check fault mode fields ([41:40] / [39:38]). -/
def sctlrTcf0Shift : Nat := 38
def sctlrTcfShift : Nat := 40
def sctlrTcf0Mask : UInt64 := (3 : UInt64) <<< 38
def sctlrTcfMask : UInt64 := (3 : UInt64) <<< 40
def sctlrTcf0SyncMode : UInt64 := (1 : UInt64) <<< 38
def sctlrTcf0AsyncMode : UInt64 := (2 : UInt64) <<< 38
def sctlrTcf0AsymMode : UInt64 := (3 : UInt64) <<< 38
def sctlrTcfSyncMode : UInt64 := (1 : UInt64) <<< 40
def sctlrTcfAsyncMode : UInt64 := (2 : UInt64) <<< 40
def sctlrTcfAsymMode : UInt64 := (3 : UInt64) <<< 40
/-- PSTATE.TCO lives at SPSR bit 25. -/
def spsrTcoBit : UInt64 := (1 : UInt64) <<< 25
/-- AArch64 SPSR PSTATE control bits: DIT[24], UAO[23], PAN[22], SSBS[12]. -/
def spsrDitBit : UInt64 := (1 : UInt64) <<< 24
def spsrUaoBit : UInt64 := (1 : UInt64) <<< 23
def spsrPanBit : UInt64 := (1 : UInt64) <<< 22
def spsrSsbsBit : UInt64 := (1 : UInt64) <<< 12
/-- SCTLR_ELx PAN/SSBS control bits: SPAN[23], DSSBS[44], EPAN[57]. -/
def sctlrSpanBit : UInt64 := (1 : UInt64) <<< 23
def sctlrDssbsBit : UInt64 := (1 : UInt64) <<< 44
def sctlrEpanBit : UInt64 := (1 : UInt64) <<< 57
/-- FEAT_NMI SCTLR_ELx fields NMI[61] and SPINTMASK[62], SPSR ALLINT[13]. -/
def sctlrNmiBit : UInt64 := (1 : UInt64) <<< 61
def sctlrSpintmaskBit : UInt64 := (1 : UInt64) <<< 62
def spsrAllintBit : UInt64 := (1 : UInt64) <<< 13
def spsrPmBit : UInt64 := (1 : UInt64) <<< 32
def spsrPacmBit : UInt64 := (1 : UInt64) <<< 35

def elToBits (el : ExceptionLevel) : UInt64 :=
  match el with
  | .el0 => 0 | .el1 => 1 | .el2 => 2 | .el3 => 3

def packPState (p : PState) : UInt64 :=
  (if p.n then (1 : UInt64) <<< 31 else 0) |||
  (if p.z then (1 : UInt64) <<< 30 else 0) |||
  (if p.c then (1 : UInt64) <<< 29 else 0) |||
  (if p.v then (1 : UInt64) <<< 28 else 0) |||
  (if p.d then (1 : UInt64) <<< 9 else 0) |||
  (if p.a then (1 : UInt64) <<< 8 else 0) |||
  (if p.i then (1 : UInt64) <<< 7 else 0) |||
  (if p.f then (1 : UInt64) <<< 6 else 0) |||
  (if p.tco then spsrTcoBit else 0) |||
  (if p.dit then spsrDitBit else 0) |||
  (if p.uao then spsrUaoBit else 0) |||
  (if p.pan then spsrPanBit else 0) |||
  (if p.ssbs then spsrSsbsBit else 0) |||
  (if p.allint then spsrAllintBit else 0) |||
  (if p.pm then spsrPmBit else 0) |||
  (if p.pacm then spsrPacmBit else 0) |||
  (((p.btype &&& (3 : UInt32)).toUInt64) <<< 10) |||
  (if p.exlock then spsrExlockBit else 0) |||
  ((if p.virtualEl2 then (2 : UInt64) else elToBits p.el) <<< 2) |||
  (if p.spSel then 1 else 0)
def tfsrTf0Bit : UInt64 := 1
def tfsrTf1Bit : UInt64 := 2
def tfsrWritableMask : UInt64 := 3
def sctlrEnDbBit : UInt64 := (1 : UInt64) <<< 13
def sctlrEnDaBit : UInt64 := (1 : UInt64) <<< 27
def sctlrEnIbBit : UInt64 := (1 : UInt64) <<< 30
def sctlrEnIaBit : UInt64 := (1 : UInt64) <<< 31
def sctlr2CptaBit : UInt64 := (1 : UInt64) <<< 9
def sctlr2Cpta0Bit : UInt64 := (1 : UInt64) <<< 10
def sctlr2CptmBit : UInt64 := (1 : UInt64) <<< 11
def sctlr2Cptm0Bit : UInt64 := (1 : UInt64) <<< 12
def sctlr2Enidcp128Bit : UInt64 := (1 : UInt64) <<< 6
def sctlr2EnPacmBit : UInt64 := (1 : UInt64) <<< 7
def sctlr2EnPacm0Bit : UInt64 := (1 : UInt64) <<< 8
def sctlr2WritableMask : UInt64 := 0x1FC0
/-- FEAT_MEC SCTLR2_EL2/EL3.EMEC bit 1 and their writable masks. -/
def sctlr2EmecBit : UInt64 := (1 : UInt64) <<< 1
def sctlr2El2WritableMask : UInt64 := 0x1FC2
def sctlr2El3WritableMask : UInt64 := 0x1F82

/-- Writable/implemented FPMR fields: F8S1[2:0], F8S2[5:3], F8D[8:6],
    OSM[14], OSC[15], LSCALE[22:16], NSCALE[31:24], LSCALE2[37:32]. -/
def fpmrWritableMask : UInt64 := 0x3FFF7FC1FF

/-- ESR value for an AArch64 undefined instruction exception. -/
def esrForUndefinedInstruction : UInt32 := 0x02000000

/-- SCTLR_EL1 WFx trap-disable bits (0 traps EL0 WFx to EL1). -/
def sctlrNtwiBit : UInt64 := (1 : UInt64) <<< 16
def sctlrNtweBit : UInt64 := (1 : UInt64) <<< 18
/-- FEAT_TWED SCTLR_EL1/EL2.TWEDEn bit 45 and TWEDEL bits [49:46]. -/
def sctlrTwedEnBit : UInt64 := (1 : UInt64) <<< 45
def sctlrTwedelShift : Nat := 46
def sctlrTwedelMask : UInt64 := (0xF : UInt64) <<< 46

/-- SCTLR_EL1.DZE enables DC ZVA at EL0. -/
def sctlrDzeBit : UInt64 := (1 : UInt64) <<< 14

/-- HCR_EL2 asynchronous exception routing bits. -/
def hcrFmoBit : UInt64 := (1 : UInt64) <<< 3
def hcrImoBit : UInt64 := (1 : UInt64) <<< 4
def hcrAmoBit : UInt64 := (1 : UInt64) <<< 5

/-- HCR_EL2.PTW protected table walk control bit [2]. -/
def hcrPtwBit : UInt64 := (1 : UInt64) <<< 2

/-- HCR_EL2 forced virtual interrupt bits. -/
def hcrVfBit : UInt64 := (1 : UInt64) <<< 6
def hcrViBit : UInt64 := (1 : UInt64) <<< 7
def hcrVseBit : UInt64 := (1 : UInt64) <<< 8

/-- HCR_EL2 force-broadcast and barrier shareability upgrade controls. -/
def hcrFbBit : UInt64 := (1 : UInt64) <<< 9
def hcrBsuShift : Nat := 10
def hcrBsuMask : UInt64 := 0xC00

/-- HCRX_EL2 modeled fields and writable mask. -/
def hcrxEnas0Bit : UInt64 := (1 : UInt64) <<< 0
def hcrxEnalsBit : UInt64 := (1 : UInt64) <<< 1
def hcrxEnasrBit : UInt64 := (1 : UInt64) <<< 2
def hcrxFnxsBit : UInt64 := (1 : UInt64) <<< 3
def hcrxFgtnxsBit : UInt64 := (1 : UInt64) <<< 4
def hcrxSmpmeBit : UInt64 := (1 : UInt64) <<< 5
def hcrxTallintBit : UInt64 := (1 : UInt64) <<< 6
def hcrxVinmiBit : UInt64 := (1 : UInt64) <<< 7
def hcrxVfnmiBit : UInt64 := (1 : UInt64) <<< 8
def hcrxCmowBit : UInt64 := (1 : UInt64) <<< 9
def hcrxMce2Bit : UInt64 := (1 : UInt64) <<< 10
def hcrxMscenBit : UInt64 := (1 : UInt64) <<< 11
def hcrxTmeaBit : UInt64 := (1 : UInt64) <<< 12
def hcrxTcr2enBit : UInt64 := (1 : UInt64) <<< 14
def hcrxSctlr2enBit : UInt64 := (1 : UInt64) <<< 15
def hcrxGcsenBit : UInt64 := (1 : UInt64) <<< 22
def hcrxEnfpmBit : UInt64 := (1 : UInt64) <<< 23
def hcrxPacmenBit : UInt64 := (1 : UInt64) <<< 24
def hcrxD128enBit : UInt64 := (1 : UInt64) <<< 17
def hcrxSrmaskenBit : UInt64 := (1 : UInt64) <<< 26

def hcrxEl2ValidMask : UInt64 := 0x5C2DFFF

/-- HSTR_EL2 modeled CP15 trap bits [15:0] plus TEE/TJDBX [17:16]. -/
def hstrEl2ValidMask : UInt64 := 0x3FFFF

/-- FEAT_FGT fine-grained trap registers: architectural implemented fields. -/
def hfgrtrEl2ValidMask : UInt64 := 0xFFF7FFFFFFFFFFFF
def hfgwtrEl2ValidMask : UInt64 := 0xFFF7BAFFE9DB39FB

/-- FEAT_THE RCWMASK_EL1/RCWSMASK_EL1 low 64-bit writable masks:
    bits [49:18] and bit [0] are RES0; RCWMASK_EL1 bit [52] is RES0. -/
def rcwMaskWritableMask : UInt64 := 0xFFEC00000003FFFE
def rcwSmaskWritableMask : UInt64 := 0xFFFC00000003FFFE

def rcwMaskHiWritableMask : UInt64 := 0x9E7BF01FF8000000
def rcwSmaskHiWritableMask : UInt64 := 0x9E7BF01FF8000000

/-- FEAT_D128 TTBR/VTTBR 128-bit high-word writable mask:
    bits [23:16] are BADDR[55:48]; all other bits are RES0. -/
def ttbr128HiWritableMask : UInt64 := 0x00FF0000
/-- PAR_EL1 128-bit format bit (register bit 64, high-word bit 0). -/
def parEl1D128Bit : UInt64 := 1

/-- Reset management registers: RMR_EL3 RR bit, RAO/WI AA64 bit, and the
    implementation-defined aligned RVBAR_EL3 reset vector address. -/
def rmrEl3RrBit : UInt64 := 2
def rmrEl3Aa64Bit : UInt64 := 1
def rvbarEl3ResetAddress : UInt64 := 0

/-- AArch32 Media and VFP feature register values reported in AArch64. -/
def mvfr0Value : UInt64 := 0x10110222
def mvfr1Fp16Value : UInt64 := 0x13211111
def mvfr1NoFp16Value : UInt64 := 0x12111111
def mvfr2Value : UInt64 := 0x43

/-- DSPSR_EL0 writable AArch64 PSTATE fields for modeled features. -/
def dspsrWritableMask : UInt64 := 0x5FBF03FDF
def hdfgrtrEl2ValidMask : UInt64 := 0xFFFDFB3FFFCFFEFF
def hdfgwtrEl2ValidMask : UInt64 := 0x73F7763BBFBFFDBF
def hfgitrEl2ValidMask : UInt64 := 0xDFFFFFFFFFFFFFFF

/-- FEAT_FGT2 fine-grained trap registers and FGWTE3_EL3 write-trap mask. -/
def hdfgrtr2El2ValidMask : UInt64 := 0x1DFFFFF
def hdfgwtr2El2ValidMask : UInt64 := 0x1F9FFBF
def hfgrtr2El2ValidMask : UInt64 := 0x7FFF
def hfgwtr2El2ValidMask : UInt64 := 0x7FFD
def hfgitr2El2ValidMask : UInt64 := 0x3
def fgwte3El3ValidMask : UInt64 := 0x7FFFFF
def actlrEl3Fgwte3Bit : Nat := 0
def afsr0El3Fgwte3Bit : Nat := 1
def afsr1El3Fgwte3Bit : Nat := 2
def amairEl3Fgwte3Bit : Nat := 3
def vsesrSyndromeMask : UInt64 := 0x1FFFFFF
def disrDeferredABit : UInt64 := 0x80000000

def hfgitr2TsbcsyncBit : Nat := 0
def hfgitr2NdccivapsBit : Nat := 1

/-- HCR_EL2 virtual-memory control-register trap bits (write/read). -/
def hcrTvmBit : UInt64 := (1 : UInt64) <<< 26
def hcrTrvmBit : UInt64 := (1 : UInt64) <<< 30

/-- HCR_EL2 SMC and TLB-maintenance trap bits. -/
def hcrTscBit : UInt64 := (1 : UInt64) <<< 19
def hcrTtlbBit : UInt64 := (1 : UInt64) <<< 25

/-- HCR_EL2 WFI/WFE trap bits. -/
def hcrTacrBit : UInt64 := (1 : UInt64) <<< 21

def hcrTwiBit : UInt64 := (1 : UInt64) <<< 13
def hcrTweBit : UInt64 := (1 : UInt64) <<< 14
/-- FEAT_TWED HCR_EL2.TWEDEn bit 59 and TWEDEL bits [63:60]. -/
def hcrTwedEnBit : UInt64 := (1 : UInt64) <<< 59
def hcrTwedelShift : Nat := 60
def hcrTwedelMask : UInt64 := (0xF : UInt64) <<< 60

/-- HCR_EL2 Trap General Exceptions bit: route EL0 exceptions to EL2. -/
def hcrTgeBit : UInt64 := (1 : UInt64) <<< 27

/-- HCR_EL2 DC ZVA trap bit: trap EL0/EL1 DC ZVA to EL2. -/
def hcrTdzBit : UInt64 := (1 : UInt64) <<< 28

/-- HCR_EL2 TID0 trap bit: trap EL1 ID group 0 reads to EL2. -/
def hcrTid0Bit : UInt64 := (1 : UInt64) <<< 15

/-- HCR_EL2 TID3 trap bit: trap EL1 ID group 3 reads to EL2. -/
def hcrTid3Bit : UInt64 := (1 : UInt64) <<< 18

/-- HCR_EL2 TID1 trap bit: trap EL1 REVIDR_EL1/AIDR_EL1/SMIDR_EL1 reads to EL2. -/
def hcrTid1Bit : UInt64 := (1 : UInt64) <<< 16

/-- HCR_EL2 TID2 trap bit: trap EL1 cache ID registers and CTR_EL0 to EL2. -/
def hcrTid2Bit : UInt64 := (1 : UInt64) <<< 17

/-- HCR_EL2 TID4 trap bit: trap EL1 ID group 4 cache identification
    registers (CCSIDR/CCSIDR2/CLIDR/CSSELR) to EL2. -/
def hcrTid4Bit : UInt64 := (1 : UInt64) <<< 49

/-- HCR_EL2 TID5 trap bit: trap EL1 GMID_EL1 accesses to EL2. -/
def hcrTid5Bit : UInt64 := (1 : UInt64) <<< 58

/-- HCR_EL2 FIEN trap bit: trap EL1 ERXPFG fault-injection accesses to EL2
    when clear. -/
def hcrFienBit : UInt64 := (1 : UInt64) <<< 47

/-- HCR_EL2 AT trap bit: trap EL1 AT S1E0/S1E1 translation instructions. -/
def hcrAtBit : UInt64 := (1 : UInt64) <<< 44

/-- HCR_EL2 TICAB trap bit: trap EL1 IC IALLUIS to EL2. -/
def hcrTicabBit : UInt64 := (1 : UInt64) <<< 50

/-- HCR_EL2 TOCU trap bit: trap EL0/EL1 Point-of-Unification cache
    maintenance operations to EL2. -/
def hcrTocuBit : UInt64 := (1 : UInt64) <<< 52

/-- HCR_EL2 TTLBIS trap bit: trap EL1 Inner Shareable TLBI to EL2. -/
def hcrTtlbisBit : UInt64 := (1 : UInt64) <<< 54

/-- HCR_EL2 TTLBOS trap bit: trap EL1 Outer Shareable TLBI to EL2. -/
def hcrTtlbbosBit : UInt64 := (1 : UInt64) <<< 55

/-- HCR_EL2 TIDCP trap bit: trap EL1 implementation-defined sysreg accesses. -/
def hcrTidcpBit : UInt64 := (1 : UInt64) <<< 20

/-- HCR_EL2 TSW trap bit: trap EL1 DC ISW/CSW/CISW cache set/way ops to EL2. -/
def hcrTswBit : UInt64 := (1 : UInt64) <<< 22

/-- HCR_EL2 TPCP trap bit: trap cache maintenance to Point of Coherency. -/
def hcrTpcpBit : UInt64 := (1 : UInt64) <<< 23

/-- HCR_EL2 TPU trap bit: trap cache maintenance to Point of Unification. -/
def hcrTpuBit : UInt64 := (1 : UInt64) <<< 24

/-- HCR_EL2 TLOR trap bit: trap LORegion register accesses to EL2. -/
def hcrTlorBit : UInt64 := (1 : UInt64) <<< 35

/-- HCR_EL2 TERR trap bit: trap RAS error-record register accesses to EL2. -/
def hcrTerrBit : UInt64 := (1 : UInt64) <<< 36

/-- HCR_EL2 TEA trap bit for synchronous external aborts. -/
def hcrTeaBit : UInt64 := (1 : UInt64) <<< 37

/-- HCR_EL2 E2H bit: Virtualization Host Extensions enable. -/
def hcrE2hBit : UInt64 := (1 : UInt64) <<< 34
def hcrAmvoffenBit : UInt64 := (1 : UInt64) <<< 51
def hcrApkBit : UInt64 := (1 : UInt64) <<< 40
def hcrApiBit : UInt64 := (1 : UInt64) <<< 41
def hcrAtaBit : UInt64 := (1 : UInt64) <<< 56
def hcrEnscxtBit : UInt64 := (1 : UInt64) <<< 53
def hcrNvBit : UInt64 := (1 : UInt64) <<< 42
def hcrNv1Bit : UInt64 := (1 : UInt64) <<< 43
def hcrNv2Bit : UInt64 := (1 : UInt64) <<< 45

/-- HCR_EL2 memory/cacheability controls: SWIO, DC, CD, ID, FWB and DCT. -/
def hcrSwioBit : UInt64 := (1 : UInt64) <<< 1
def hcrDcBit : UInt64 := (1 : UInt64) <<< 12
def hcrCdBit : UInt64 := (1 : UInt64) <<< 32
def hcrIdBit : UInt64 := (1 : UInt64) <<< 33
def hcrFwbBit : UInt64 := (1 : UInt64) <<< 46
def hcrDctBit : UInt64 := (1 : UInt64) <<< 57

def hcrEl2ValidMask : UInt64 :=
  hcrPtwBit ||| hcrSwioBit ||| hcrDcBit ||| hcrVmBit ||| hcrFmoBit ||| hcrImoBit ||| hcrAmoBit |||
    hcrVfBit ||| hcrViBit ||| hcrVseBit ||| hcrFbBit ||| hcrBsuMask |||
    hcrTwedEnBit ||| hcrTwedelMask |||
    hcrTwiBit ||| hcrTweBit ||| hcrTid0Bit ||| hcrTid1Bit |||
    hcrTid2Bit ||| hcrTid3Bit ||| hcrTid4Bit ||| hcrTid5Bit |||
    hcrFienBit ||| hcrAtBit |||
    hcrTicabBit ||| hcrTocuBit ||| hcrTtlbisBit ||| hcrTtlbbosBit |||
    hcrTscBit ||| hcrTidcpBit |||
    hcrTacrBit ||| hcrTswBit ||| hcrTpcpBit ||| hcrTpuBit |||
    hcrTtlbBit ||| hcrTvmBit ||| hcrTgeBit ||| hcrTdzBit |||
    ((1 : UInt64) <<< 31) ||| hcrE2hBit ||| hcrTlorBit |||
    hcrTerrBit ||| hcrTeaBit ||| hcrNvBit ||| hcrNv1Bit ||| hcrNv2Bit |||
    hcrApkBit ||| hcrApiBit ||| hcrAtaBit ||| hcrEnscxtBit |||
    hcrAmvoffenBit ||| hcrCdBit ||| hcrIdBit ||| hcrFwbBit ||| hcrDctBit

/-- Effective HCR_EL2.DC: ignored when Effective {E2H,TGE} == {1,1}. -/
def hcrDcActive (hcr : UInt64) : Bool :=
  (hcr &&& hcrDcBit) != 0 &&
    !((hcr &&& hcrE2hBit) != 0 && (hcr &&& hcrTgeBit) != 0)

/-- Whether EL1&0 stage-1 translation is enabled, treating HCR_EL2.DC as
    forcing SCTLR_EL1.M to zero for translation purposes. -/
def mmuEnabledForMachine (m : MachineState) : Bool :=
  !hcrDcActive m.sys.hcrEl2 && mmuEnabled m.sys.sctlrEl1

inductive MemCacheType where
  | nonCacheable | writeThrough | writeBack
deriving DecidableEq, Repr, Inhabited

/-- Combined effective stage-1/stage-2 memory attributes. -/
structure EffectiveMemAttrs where
  kind : MemKind := .normal
  inner : MemCacheType := .nonCacheable
  outer : MemCacheType := .nonCacheable
  shareability : UInt64 := 0
  tagged : Bool := false
deriving DecidableEq, Repr, Inhabited

def decodeLdfCacheType (n : UInt64) : MemCacheType :=
  if n == 4 then .nonCacheable
  else if n == 10 then .writeThrough
  else .writeBack

def decodeStage1MemAttrs (mair desc : UInt64) : EffectiveMemAttrs :=
  let a := decodeMemAttributes desc
  let bv : UInt64 := UInt64.ofNat (mairByte mair a.attrIndx.toNat).toNat
  if (bv &&& 0xF0) == 0 then
    { kind := .device, shareability := a.shareability }
  else if bv == 0xF0 then
    { kind := .normal, inner := .writeBack, outer := .writeBack,
      shareability := a.shareability, tagged := true }
  else if bv == 0x44 then
    { kind := .normal, inner := .nonCacheable, outer := .nonCacheable,
      shareability := a.shareability }
  else
    { kind := .normal
      inner := decodeLdfCacheType (bv &&& 0xF)
      outer := decodeLdfCacheType ((bv >>> 4) &&& 0xF)
      shareability := a.shareability }

def decodeS2CacheType (n : UInt64) : MemCacheType :=
  if n == 1 then .nonCacheable
  else if n == 2 then .writeThrough
  else .writeBack

/-- Decode stage-2 Normal/Device cacheability when HCR_EL2.FWB=0. -/
def decodeStage2MemAttrs (desc : UInt64) : EffectiveMemAttrs :=
  let attr := (desc >>> 2) &&& 0xF
  let sh := (desc >>> 8) &&& 3
  if (attr >>> 2) == 0 then
    { kind := .device, shareability := sh }
  else
    { kind := .normal
      outer := decodeS2CacheType ((attr >>> 2) &&& 3)
      inner := decodeS2CacheType (attr &&& 3)
      shareability := sh }

def combineShareability (a b : UInt64) : UInt64 :=
  if a == 3 || b == 3 then 3
  else if a == 2 || b == 2 then 2
  else 0

private def combineCacheType (a b : MemCacheType) : MemCacheType :=
  if a == .nonCacheable || b == .nonCacheable then .nonCacheable
  else if a == .writeThrough || b == .writeThrough then .writeThrough
  else .writeBack

def combineStage1Stage2MemAttrs (s1 s2 : EffectiveMemAttrs) :
    EffectiveMemAttrs :=
  let base : EffectiveMemAttrs :=
    if s1.kind == .device && s2.kind == .device then
      { kind := .device, shareability := s1.shareability }
    else if s1.kind == .device then s1
    else if s2.kind == .device then s2
    else
      { kind := .normal
        inner := combineCacheType s1.inner s2.inner
        outer := combineCacheType s1.outer s2.outer
        shareability := s1.shareability }
  { base with shareability := combineShareability s1.shareability s2.shareability, tagged := base.kind == .normal && base.inner == .writeBack && base.outer == .writeBack && s1.tagged }

/-- Apply stage-2 forced Write-Back attributes (HCR_EL2.FWB=1). -/
def applyFwbStage2MemAttrs (s1 : EffectiveMemAttrs) (desc : UInt64) :
    EffectiveMemAttrs :=
  let attr := (desc >>> 2) &&& 0xF
  let sh := (desc >>> 8) &&& 3
  let base : EffectiveMemAttrs :=
    if (attr &&& 4) == 0 then
      { kind := .device, shareability := s1.shareability }
    else if (attr &&& 3) == 3 then s1
    else if (attr &&& 3) == 2 then
      { kind := .normal, inner := .writeBack, outer := .writeBack,
        shareability := s1.shareability }
    else if s1.kind == .device then s1
    else
      { kind := .normal, inner := .nonCacheable, outer := .nonCacheable,
        shareability := s1.shareability }
  { base with shareability := combineShareability s1.shareability sh, tagged := base.kind == .normal && base.inner == .writeBack && base.outer == .writeBack && s1.tagged }

/-- AArch64_S2TreatAsNormalNC for HCR_EL2.CD/ID. -/
def stage2TreatAsNormalNC (hcr : UInt64) (isExecute : Bool)
    (attrs : EffectiveMemAttrs) : EffectiveMemAttrs :=
  let cd := (hcr &&& hcrCdBit) != 0
  let id := (hcr &&& hcrIdBit) != 0
  if isExecute && (attrs.kind == .device || id) then
    { attrs with kind := .normal, inner := .nonCacheable, outer := .nonCacheable, tagged := false }
  else if !isExecute && attrs.kind == .normal && cd then
    { attrs with inner := .nonCacheable, outer := .nonCacheable, tagged := false }
  else attrs

/-- Combine stage-1 and stage-2 leaf memory attributes under HCR_EL2
    FWB/CD/ID controls for an EL1&0 translation. -/
def combineStage1Stage2Attrs (mair hcr s1Desc s2Desc : UInt64)
    (isExecute : Bool) : EffectiveMemAttrs :=
  let s1 := decodeStage1MemAttrs mair s1Desc
  let combined :=
    if (hcr &&& hcrFwbBit) != 0 then applyFwbStage2MemAttrs s1 s2Desc
    else combineStage1Stage2MemAttrs s1 (decodeStage2MemAttrs s2Desc)
  stage2TreatAsNormalNC hcr isExecute combined

/-- Effective HCR_EL2.PTW: ignored when HCR_EL2.TGE is 1. -/
def hcrPtwActive (hcr : UInt64) (tge : Bool) : Bool :=
  ((hcr &&& hcrPtwBit) != 0) && !tge

/-- Effective HCR_EL2.PTW for the current machine state. -/
def hcrPtwEffective (m : MachineState) : Bool :=
  hcrPtwActive m.sys.hcrEl2 ((m.sys.hcrEl2 &&& hcrTgeBit) != 0)

/-- Combined memory attributes for a stage-1 translation table walk access
    subject to stage-2 translation. The stage-1 table walk attributes are
    Normal Non-cacheable; FWB/CD/ID controls and the stage-2 descriptor
    determine the combined type. -/
def stage2TableWalkMemAttrs (hcr : UInt64) (desc : UInt64) :
    EffectiveMemAttrs :=
  let s1 : EffectiveMemAttrs :=
    { kind := .normal, inner := .nonCacheable, outer := .nonCacheable,
      shareability := 0, tagged := false }
  let base :=
    if (hcr &&& hcrFwbBit) != 0 then applyFwbStage2MemAttrs s1 desc
    else combineStage1Stage2MemAttrs s1 (decodeStage2MemAttrs desc)
  stage2TreatAsNormalNC hcr false base

/-- Protected table walk permission-fault predicate: with PTW=1 (and TGE=0),
    a stage-1 table walk access whose combined stage-2 memory type is Device
    generates a stage-2 Permission fault. -/
def protectedTableWalkPermissionFaultFor (hcr : UInt64) (tge : Bool)
    (desc : UInt64) : Bool :=
  let attrs := stage2TableWalkMemAttrs hcr desc
  hcrPtwActive hcr tge && attrs.kind == .device

def protectedTableWalkPermissionFault (m : MachineState) (desc : UInt64) :
    Bool :=
  protectedTableWalkPermissionFaultFor m.sys.hcrEl2 ((m.sys.hcrEl2 &&& hcrTgeBit) != 0) desc

/-- Effective attributes seen by a stage-1 table walk access: when PTW=0 a
    Device combined type is treated as Normal Non-cacheable; with PTW=1 the
    access instead faults as checked by protectedTableWalkPermissionFault. -/
def stage2TableWalkEffectiveAttrs (hcr : UInt64) (tge : Bool)
    (desc : UInt64) : EffectiveMemAttrs :=
  let attrs := stage2TableWalkMemAttrs hcr desc
  if attrs.kind == .device && !hcrPtwActive hcr tge then
    { attrs with kind := .normal, inner := .nonCacheable, outer := .nonCacheable, tagged := false }
  else attrs

/-- Stage-1-disabled default memory attributes, including HCR_EL2.DC/DCT. -/
def disabledStage1MemAttrs (hcr : UInt64) (isExecute : Bool) :
    EffectiveMemAttrs :=
  if hcrDcActive hcr then
    { kind := .normal, inner := .writeBack, outer := .writeBack,
      shareability := 0, tagged := (hcr &&& hcrDctBit) != 0 }
  else if isExecute then
    { kind := .normal, inner := .nonCacheable, outer := .nonCacheable,
      shareability := 3 }
  else
    { kind := .device, shareability := 3 }

/-- Effective set/way cache operation after HCR_EL2.SWIO or DC/VM override:
    DC ISW (op 0) becomes DC CISW (op 2) at EL1. -/
def dcSetWayEffectiveOp (m : MachineState) (op : UInt32) : UInt32 :=
  if op == 0 && m.sys.currentEl == .el1 &&
      ((m.sys.hcrEl2 &&& hcrSwioBit) != 0 ||
        (m.sys.hcrEl2 &&& (hcrDcBit ||| hcrVmBit)) != 0) then 2
  else op

/-- SCTLR_EL1.UCT controls EL0 access to CTR_EL0. -/
def sctlrUctBit : UInt64 := (1 : UInt64) <<< 15

/-- SCTLR_EL1.UMA permits EL0 MSR DAIFSet/DAIFClr immediate writes. -/
def sctlrUmaBit : UInt64 := (1 : UInt64) <<< 9

/-- SCTLR_EL1.UCI controls EL0 access to cache maintenance instructions. -/
def sctlrUciBit : UInt64 := (1 : UInt64) <<< 26

def smcTrapsToEl2 (m : MachineState) : Bool :=
  m.sys.currentEl == .el1 && (m.sys.hcrEl2 &&& hcrTscBit) != 0

def ttlbTrapsToEl2 (m : MachineState) : Bool :=
  m.sys.currentEl == .el1 && (m.sys.hcrEl2 &&& hcrTtlbBit) != 0

/-- Target EL for WFI/WFE trap resolution following the architectural
    precedence: EL0 SCTLR_EL1.nTWI/nTWE trap to EL1, then HCR_EL2.TWI/TWE
    trap EL0/EL1 to EL2, then SCR_EL3.TWI/TWE trap lower ELs to EL3. -/
inductive WaitTrapTarget where
  | none | toEl1 | toEl2 | toEl3
deriving DecidableEq, Repr, Inhabited

def waitTrapTarget (m : MachineState) (isWfe : Bool) : WaitTrapTarget :=
  let el := m.sys.currentEl
  let sctlrBit := if isWfe then sctlrNtweBit else sctlrNtwiBit
  let hcrBit := if isWfe then hcrTweBit else hcrTwiBit
  let scrBit := if isWfe then scrTweBit else scrTwiBit
  if el == .el0 && (m.sys.sctlrEl1 &&& sctlrBit) == 0 then .toEl1
  else if (el == .el0 || el == .el1) && (m.sys.hcrEl2 &&& hcrBit) != 0 then
    .toEl2
  else if el != .el3 && (m.sys.scrEl3 &&& scrBit) != 0 then .toEl3
  else .none

def waitTrapsToEl2 (m : MachineState) (isWfe : Bool) : Bool :=
  waitTrapTarget m isWfe == .toEl2

/-- EL1 virtual-memory control registers trapped by HCR_EL2.TVM/TRVM. -/
def isEl1VmControlReg : SysRegId → Bool
  | .sctlrEl1 | .sctlr2El1 | .ttbr0El1 | .ttbr1El1 | .tcrEl1 | .mairEl1
  | .esrEl1 | .farEl1 | .afsr0El1 | .afsr1El1 | .amairEl1 | .contextidrEl1
  | .prselrEl1 | .prbarEl1 | .prlarEl1 | .prenrEl1 => true
  | _ => false

def SystemRegs.lowerSecurity (sys : SystemRegs) : SecurityState :=
  if (sys.scrEl3 &&& scrNsBit) == 0 then .secure
  else if (sys.scrEl3 &&& scrNseBit) != 0 then .root
  else .nonSecure

/-- Exceptions routed to EL3: all exceptions taken from EL3, plus lower-EL
    IRQ/FIQ/SError when the corresponding SCR_EL3 routing bit is set. -/
def exceptionTargetsEl3 (m : MachineState) (kind : ExceptionKind) : Bool :=
  m.sys.currentEl == .el3 ||
  match kind with
  | .irq => (m.sys.scrEl3 &&& scrIrqBit) != 0
  | .fiq => (m.sys.scrEl3 &&& scrFiqBit) != 0
  | .serror => (m.sys.scrEl3 &&& scrEaBit) != 0
  | .synchronous => false

/-- Exceptions routed to EL2: exceptions taken while executing at EL2 (unless
    routed to EL3), and lower-EL IRQ/FIQ/SError when HCR_EL2.IMO/FMO/AMO is set. -/
def exceptionTargetsEl2 (m : MachineState) (kind : ExceptionKind) : Bool :=
  if m.sys.currentEl == .el3 then false
  else if m.sys.currentEl == .el2 then true
  else if m.sys.currentEl == .el0 && (m.sys.hcrEl2 &&& hcrTgeBit) != 0 then true
  else
    match kind with
    | .irq => (m.sys.hcrEl2 &&& hcrImoBit) != 0
    | .fiq => (m.sys.hcrEl2 &&& hcrFmoBit) != 0
    | .serror => (m.sys.hcrEl2 &&& hcrAmoBit) != 0
    | .synchronous => false

/-- Target EL for a synchronous exception under the ordinary EL3/EL2 routing
    rules (before SyncExternalAbortTarget precedence). -/
def synchronousExceptionTarget (m : MachineState) : ExceptionLevel :=
  if exceptionTargetsEl3 m .synchronous then .el3
  else if exceptionTargetsEl2 m .synchronous then .el2
  else .el1

/-- Number of physical asynchronous SError target exception levels modeled
    (EL1, EL2 and EL3). -/
def physicalSerrorTargets : Nat := 3

/-- Latch an asynchronous physical SError as pending (ISR_EL1.A). -/
def setAsyncSerrorPending (m : MachineState) : MachineState :=
  { m with serrorPending := true }

def clearAsyncSerrorPending (m : MachineState) : MachineState :=
  { m with serrorPending := false }

def physicalSerrorPending (m : MachineState) : Bool := m.serrorPending

/-- Effective HCR_EL2.E2H for this model (FEAT_VHE without FEAT_E2H0). -/
def effectiveHcrE2H (m : MachineState) : Bool :=
  (m.sys.hcrEl2 &&& hcrE2hBit) != 0

/-- Effective HCR_EL2.TGE. -/
def effectiveTge (m : MachineState) : Bool :=
  (m.sys.hcrEl2 &&& hcrTgeBit) != 0

/-- Target Exception level for an Undefined Instruction exception taken from
    the current execution state (EL0 targets EL1, or EL2 under TGE). -/
def undefinedInstructionTrapTarget (m : MachineState) : ExceptionLevel :=
  match m.sys.currentEl with
  | .el0 => if effectiveTge m then .el2 else .el1
  | el => el

/-- Effective HCR_EL2.BSU field: forced to zero when Effective
    HCR_EL2.{E2H,TGE} == {1,1}. -/
def hcrBsuEffective (m : MachineState) : UInt64 :=
  if effectiveHcrE2H m && effectiveTge m then 0
  else (m.sys.hcrEl2 >>> UInt64.ofNat hcrBsuShift) &&& 3

/-- Shareability encoded in DMB/DSB option bits [3:2], normalized to
    0=Non-shareable, 1=Inner, 2=Outer, 3=Full system. -/
def barrierOptionShareability (option : UInt32) : UInt64 :=
  let f := (option >>> 2) &&& 3
  if f == 0 then 2
  else if f == 1 then 0
  else if f == 2 then 1
  else 3

/-- Shareability level specified by a barrier instruction before BSU. -/
def barrierBaseShareability (kind : BarrierKind) (option : UInt32) : UInt64 :=
  match kind with
  | .dmb | .dsb => barrierOptionShareability option
  | .isb | .sb => 3
  | _ => 0

/-- Effective barrier shareability: EL0/EL1 barrier instructions combine
    their instruction shareability with HCR_EL2.BSU (stronger domain wins). -/
def barrierEffectiveShareability (m : MachineState) (kind : BarrierKind)
    (option : UInt32) : UInt64 :=
  let base := barrierBaseShareability kind option
  if m.sys.currentEl == .el0 || m.sys.currentEl == .el1 then
    let bsu := hcrBsuEffective m
    if bsu > base then bsu else base
  else base

/-- Instruction-specified broadcast domain of an extended TLBI operation. -/
def tlbiOpInstrBroadcast (op2 : UInt32) (isInner : Bool) : TlbiBroadcast :=
  if op2 >= 0x500 && op2 <= 0x502 then
    if op2 == 0x501 then .innerShareable
    else if op2 == 0x502 then .outerShareable
    else .nonShareable
  else if op2 >= 0x400 && op2 < 0x500 then .outerShareable
  else if op2 >= 0x100 && op2 < 0x200 then
    let share := (op2 - 0x100) / 16
    if share == 0 then .innerShareable
    else if share == 1 then .outerShareable else .nonShareable
  else if op2 >= 0x200 && op2 < 0x300 then
    let share := (op2 - 0x200) / 16
    if share == 0 then .innerShareable
    else if share == 1 then .outerShareable else .nonShareable
  else if isInner then .innerShareable else .nonShareable

/-- Effective TLBI broadcast domain after HCR_EL2.FB: EL1 Non-shareable
    TLBI instructions are forced Inner Shareable unless TGE=1 ignores FB. -/
def tlbiEffectiveBroadcast (m : MachineState) (instr : TlbiBroadcast) :
    TlbiBroadcast :=
  match instr with
  | .nonShareable =>
      if m.sys.currentEl == .el1 &&
          (m.sys.hcrEl2 &&& hcrFbBit) != 0 && !effectiveTge m then
        .forcedInnerShareable
      else .nonShareable
  | other => other

/-- Arm ELIsInHost predicate for the exception level argument. -/
def elIsInHost (m : MachineState) (el : ExceptionLevel) : Bool :=
  match el with
  | .el2 => effectiveHcrE2H m
  | .el0 => effectiveHcrE2H m && effectiveTge m
  | _ => false

/-- Minimum WFE* trap delay in cycles from FEAT_TWED: 2^(TWEDEL + 8)
    when TWEDEn is set for the trap target, otherwise zero. -/
def wfeTrapDelayFor (m : MachineState) (target : WaitTrapTarget) : UInt64 :=
  match target with
  | .none => 0
  | .toEl1 =>
      let inHost := elIsInHost m m.sys.currentEl
      let sctlr := if inHost then m.sys.sctlrEl2 else m.sys.sctlrEl1
      if (sctlr &&& sctlrTwedEnBit) != 0 then
        (1 : UInt64) <<<
          (((sctlr >>> UInt64.ofNat sctlrTwedelShift) &&& 0xF) + 8)
      else 0
  | .toEl2 =>
      if (m.sys.hcrEl2 &&& hcrTwedEnBit) != 0 then
        (1 : UInt64) <<<
          (((m.sys.hcrEl2 >>> UInt64.ofNat hcrTwedelShift) &&& 0xF) + 8)
      else 0
  | .toEl3 =>
      if (m.sys.scrEl3 &&& scrTwedEnBit) != 0 then
        (1 : UInt64) <<<
          (((m.sys.scrEl3 >>> UInt64.ofNat scrTwedelShift) &&& 0xF) + 8)
      else 0

/-- MAP_vPARTID(): reduce a virtual PARTID to the implemented VPMR range and
    map it through MPAMVPMV_EL2/MPAMVPM0_EL2, with the vPARTID=0 default
    mapping fallback. Returns (physical PARTID, error). -/
def mpamMapVpartid (m : MachineState) (vpartid : UInt64) : UInt64 × Bool :=
  let vpartidMax := (mpamVpmrMaxValue <<< 2) + 3
  let virt :=
    if vpartid > vpartidMax then vpartid % (vpartidMax + 1) else vpartid
  let vpmv := m.sys.fgt2.mpamVpmvEl2
  let vpmReg := mpamVpmValue m (virt / 4).toNat
  let field := (vpmReg >>> ((virt % 4) * 16)) &&& 0xFFFF
  if ((vpmv >>> virt) &&& 1) != 0 then
    if field <= mpamPartidMaxValue then (field, false) else (0, true)
  else if (vpmv &&& 1) != 0 then
    let dflt := m.sys.fgt2.mpamVpm0El2 &&& 0xFFFF
    if dflt <= mpamPartidMaxValue then (dflt, false) else (0, true)
  else (0, true)

/-- MPAMIsVirtual(): whether the given EL's PARTID is virtualized at EL2. -/
def mpamIsVirtual (m : MachineState) (el : ExceptionLevel) : Bool :=
  let hasHcr := (mpamIdrValue &&& mpamIdrHasHcrBit) != 0
  let hcr := m.sys.fgt2.mpamHcrEl2
  hasHcr &&
    ((el == .el0 && (hcr &&& mpamHcrEl0VpmenBit) != 0 &&
        !elIsInHost m .el0) ||
      (el == .el1 && (hcr &&& mpamHcrEl1VpmenBit) != 0))

/-- Generate the MPAM access label (PARTID, PMG, PARTID space) for an
    instruction fetch, data access, or streaming SME/SVE access. -/
def mpamAccessLabel (m : MachineState) (isInstruction sm : Bool) :
    MpamAccessLabel :=
  let space := m.sys.security
  let dflt : MpamAccessLabel := { partid := 0, pmg := 0, space := space }
  if (m.sys.fgt2.mpam3El3 &&& mpamMpamEnBit) == 0 then dflt
  else
    let lockedEl0 :=
      m.sys.currentEl == .el0 &&
        (m.sys.fgt2.mpamHcrEl2 &&& mpamHcrGstappPlkBit) != 0 &&
        !effectiveTge m
    let el := if lockedEl0 then .el1 else m.sys.currentEl
    let (rawPartid, rawPmg) : UInt64 × UInt64 :=
      if sm then
        let v := m.sys.fgt2.mpamSmEl1
        ((v >>> 16) &&& 0xFFFF, (v >>> 40) &&& 0xFF)
      else
        let v :=
          match el with
          | .el0 => m.sys.fgt2.mpam0El1
          | .el1 => m.sys.fgt2.mpam1El1
          | .el2 => m.sys.fgt2.mpam2El2
          | .el3 => m.sys.fgt2.mpam3El3
        if isInstruction then
          (v &&& 0xFFFF, (v >>> 32) &&& 0xFF)
        else
          ((v >>> 16) &&& 0xFFFF, (v >>> 40) &&& 0xFF)
    if rawPartid > mpamPartidMaxValue then dflt
    else
      let (partid, partidErr) :=
        if mpamIsVirtual m el then mpamMapVpartid m rawPartid
        else (rawPartid, false)
      let pmg :=
        if partidErr || rawPmg > mpamPmgMaxValue then 0 else rawPmg
      { partid := partid, pmg := pmg, space := space }

def mpamInstructionLabel (m : MachineState) : MpamAccessLabel :=
  mpamAccessLabel m true false

def mpamDataLabel (m : MachineState) : MpamAccessLabel :=
  mpamAccessLabel m false false

def mpamStreamingLabel (m : MachineState) : MpamAccessLabel :=
  mpamAccessLabel m false true

/-- FEAT_FGT fine-grained traps are active for AArch64 EL0/EL1 when EL2 is
    present, the regime is not VHE host (E2H&TGE), and SCR_EL3.FGTEn=1. -/
def fgtActive (m : MachineState) : Bool :=
  (m.sys.currentEl == .el0 || m.sys.currentEl == .el1) &&
    !(effectiveHcrE2H m && effectiveTge m) &&
    (m.sys.scrEl3 &&& scrFgtenBit) != 0

/-- FEAT_FGT2 fine-grained traps use SCR_EL3.FGTEn2 for the same regimes. -/
def fgt2Active (m : MachineState) : Bool :=
  (m.sys.currentEl == .el0 || m.sys.currentEl == .el1) &&
    !(effectiveHcrE2H m && effectiveTge m) &&
    (m.sys.scrEl3 &&& scrFgten2Bit) != 0

/-- One bit in HFGITR_EL2. -/
def hfgitrBit (m : MachineState) (bit : Nat) : Bool :=
  ((m.sys.hfgitrEl2 >>> UInt64.ofNat bit) &&& 1) != 0

/-- Whether a fine-grained HFGITR_EL2 bit traps the current instruction to EL2. -/
def hfgitrTrapsToEl2 (m : MachineState) (bit : Nat) : Bool :=
  fgtActive m && hfgitrBit m bit

/-- Access trap target for CFPRCTX/DVPRCTX/CPPRCTX/COSPRCTX. -/
def predRctxTrapTarget (m : MachineState) (kind : PredRctxKind) :
    Option ExceptionLevel :=
  let el := m.sys.currentEl
  let fgtBit := predRctxFgtBit kind
  if el == .el0 then
    let host := elIsInHost m .el0
    let sctlr := if host then m.sys.sctlrEl2 else m.sys.sctlrEl1
    if (sctlr &&& sctlrEnRctxBit) == 0 then
      some (if host || effectiveTge m then .el2 else .el1)
    else if hfgitrTrapsToEl2 m fgtBit then some .el2
    else none
  else if el == .el1 then
    if hfgitrTrapsToEl2 m fgtBit then some .el2
    else if (m.sys.hcrEl2 &&& hcrNvBit) != 0 then some .el2
    else none
  else none

/-- One bit in HFGITR2_EL2. -/
def hfgitr2Bit (m : MachineState) (bit : Nat) : Bool :=
  ((m.sys.hfgitr2El2 >>> UInt64.ofNat bit) &&& 1) != 0

/-- Whether an HFGITR2_EL2 active-high bit traps the current instruction. -/
def hfgitr2TrapsToEl2 (m : MachineState) (bit : Nat) : Bool :=
  fgt2Active m && hfgitr2Bit m bit

/-- CNTHCTL_EL2.CNT[VP]MASK hides timer interrupt lines in Root/Realm state. -/
def timerMaskedByCnthctl (m : MachineState) (isVirtual : Bool) : Bool :=
  (m.sys.security == .root || m.sys.security == .secure) &&
    (m.sys.cnthctlEl2 &&&
      (if isVirtual then cnthctlCntvMaskBit else cnthctlCntpMaskBit)) != 0

/-- CNTPOFF_EL2 is applied when FEAT_ECV offset is enabled (CNTHCTL_EL2.ECV
    and SCR_EL3.ECVEn) and not executing as host EL0. -/
def cntscaleEl2Mask : UInt64 := 0xFFFFFFFFFFFFFFFF
def cntiscaleEl2Mask : UInt64 := 0xFFFFFFFFFFFFFFFF
def cntvfrqEl2Mask : UInt64 := 0xFFFFFFFFFFFFFFFF

def physicalTimerOffset (m : MachineState) : UInt64 :=
  if !(m.sys.hcrEl2 &&& hcrE2hBit != 0 && m.sys.hcrEl2 &&& hcrTgeBit != 0) &&
      (m.sys.cnthctlEl2 &&& cnthctlEcvBit) != 0 &&
      (m.sys.scrEl3 &&& scrEcvenBit) != 0 then
    m.sys.cntpoffEl2
  else 0

/-- Physical counter view for direct counter/TVAL reads: EL0/EL1 subtract
    the active CNTPOFF_EL2 offset, EL2/EL3 observe the raw physical count. -/
def physicalCounterValue (m : MachineState) : UInt64 :=
  if m.sys.currentEl == .el2 || m.sys.currentEl == .el3 then
    m.timer.cntpct
  else
    m.timer.cntpct - physicalTimerOffset m

def physicalTimerStatusMet (m : MachineState) : Bool :=
  (m.timer.cntpct - physicalTimerOffset m) >= m.timer.cntpCval

/-- Synchronize CNTP_CTL_EL0.ISTATUS with the effective CNTPOFF_EL2 view. -/
def syncPhysicalTimerStatus (m : MachineState) : MachineState :=
  let ctl :=
    if physicalTimerStatusMet m then
      m.timer.cntpCtl ||| GenericTimer.istatusBit
    else
      m.timer.cntpCtl &&& ~~~GenericTimer.istatusBit
  { m with timer := { m.timer with cntpCtl := ctl } }

/-- EL2 hypervisor physical timer: raw physical counter vs CNTHP_CVAL_EL2. -/
def hypervisorPhysicalTimerPending (m : MachineState) : Bool :=
  m.hptimer.enabled && !m.hptimer.masked &&
    m.timer.cntpct >= m.hptimer.cntpCval

/-- EL2 hypervisor virtual timer: virtual counter vs CNTHV_CVAL_EL2. -/
def hypervisorVirtualTimerPending (m : MachineState) : Bool :=
  m.hvtimer.enabled && !m.hvtimer.masked &&
    m.vtimer.cntpct >= m.hvtimer.cntpCval

/-- Secure EL2 hypervisor physical timer: raw physical counter vs CNTHPS_CVAL_EL2. -/
def hypervisorSecurePhysicalTimerPending (m : MachineState) : Bool :=
  m.hpsTimer.enabled && !m.hpsTimer.masked &&
    m.timer.cntpct >= m.hpsTimer.cntpCval

/-- Secure EL2 hypervisor virtual timer: virtual counter vs CNTHVS_CVAL_EL2. -/
def hypervisorSecureVirtualTimerPending (m : MachineState) : Bool :=
  m.hvsTimer.enabled && !m.hvsTimer.masked &&
    m.vtimer.cntpct >= m.hvsTimer.cntpCval

/-- Secure EL1 physical timer: raw physical counter vs CNTPS_CVAL_EL1. -/
def securePhysicalTimerPending (m : MachineState) : Bool :=
  m.sptimer.enabled && !m.sptimer.masked &&
    m.timer.cntpct >= m.sptimer.cntpCval

/-- Effective physical EL1 timer interrupt request after CNTPOFF_EL2 and
    CNTHCTL masking. -/
def physicalTimerPending (m : MachineState) : Bool :=
  m.timer.enabled && !m.timer.masked &&
    physicalTimerStatusMet m &&
    !timerMaskedByCnthctl m false

/-- Effective virtual timer interrupt request after CNTHCTL masking. -/
def virtualTimerPending (m : MachineState) : Bool :=
  m.vtimer.pendingIrq && !timerMaskedByCnthctl m true

/-- Virtual interrupts are only enabled to EL0/EL1 when HCR_EL2.TGE=0. -/
def virtualInterruptsEnabled (m : MachineState) : Bool :=
  (m.sys.currentEl == .el0 || m.sys.currentEl == .el1) && !effectiveTge m

def virtualIrqRoutingEnabled (m : MachineState) : Bool :=
  virtualInterruptsEnabled m && (m.sys.hcrEl2 &&& hcrImoBit) != 0

def virtualFiqRoutingEnabled (m : MachineState) : Bool :=
  virtualInterruptsEnabled m && (m.sys.hcrEl2 &&& hcrFmoBit) != 0

/-- IsHCRXEL2Enabled: HCRX_EL2 bits are effective only when SCR_EL3.HXEn=1. -/
def isHcrxEl2Enabled (m : MachineState) : Bool :=
  (m.sys.scrEl3 &&& scrHxenBit) != 0

def effectiveHcrxEl2 (m : MachineState) : UInt64 :=
  if isHcrxEl2Enabled m then m.sys.hcrxEl2 else 0

/-- GCSCR_ELx selected by an exception level (EL0 uses GCSCRE0_EL1). -/
def GcsRegs.gcscrFor (g : GcsRegs) : ExceptionLevel → UInt64
  | .el0 => g.gcscre0El1
  | .el1 => g.gcscrEl1
  | .el2 => g.gcscrEl2
  | .el3 => g.gcscrEl3

/-- GCSPR_ELx selected by an exception level. -/
def GcsRegs.gcsprFor (g : GcsRegs) : ExceptionLevel → UInt64
  | .el0 => g.gcsprEl0
  | .el1 => g.gcsprEl1
  | .el2 => g.gcsprEl2
  | .el3 => g.gcsprEl3

def GcsRegs.setGcsprFor (g : GcsRegs) (el : ExceptionLevel) (v : UInt64) :
    GcsRegs :=
  let ptr := v &&& gcsprPtrMask
  match el with
  | .el0 => { g with gcsprEl0 := ptr }
  | .el1 => { g with gcsprEl1 := ptr }
  | .el2 => { g with gcsprEl2 := ptr }
  | .el3 => { g with gcsprEl3 := ptr }

def currentGcscr (m : MachineState) : UInt64 :=
  m.sys.fgt2.gcs.gcscrFor m.sys.currentEl

def getCurrentGcsPointer (m : MachineState) : UInt64 :=
  (m.sys.fgt2.gcs.gcsprFor m.sys.currentEl) &&& gcsprPtrMask

def setCurrentGcsPointer (m : MachineState) (ptr : UInt64) : MachineState :=
  { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with
        gcs := m.sys.fgt2.gcs.setGcsprFor m.sys.currentEl ptr } } }

/-- GCSEnabled(el): SCR_EL3.GCSEn, HCRX_EL2.GCSEn and GCSCR_ELx.PCRSEL. -/
def gcsEnabledAt (m : MachineState) (el : ExceptionLevel) : Bool :=
  let pcrSelected :=
    (m.sys.fgt2.gcs.gcscrFor el &&& gcscrPcrselBit) != 0
  let scrOk := el == .el3 || (m.sys.scrEl3 &&& scrGcsenBit) != 0
  let hcrxOk :=
    !(el == .el0 || el == .el1) || elIsInHost m .el0 ||
      (isHcrxEl2Enabled m && (m.sys.hcrxEl2 &&& hcrxGcsenBit) != 0)
  pcrSelected && scrOk && hcrxOk

def gcsCurrentEnabled (m : MachineState) : Bool :=
  gcsEnabledAt m m.sys.currentEl

def gcsReturnValueCheckEnabled (m : MachineState) : Bool :=
  (currentGcscr m &&& gcscrRvchkenBit) != 0

/-- GetCurrentEXLOCKEN: GCSCR_ELx.EXLOCKEN at EL1/EL2/EL3, false at EL0. -/
def gcsExlockEnabled (m : MachineState) : Bool :=
  match m.sys.currentEl with
  | .el0 => false
  | _ => (currentGcscr m &&& gcscrExlockenBit) != 0

/-- PSTATE.EXLOCK update on exception entry: preserve only for same-EL
    exception when GetCurrentEXLOCKEN is true. -/
def gcsExceptionEntryExlock (m : MachineState) (target : ExceptionLevel) : Bool :=
  m.sys.currentEl == target && gcsExlockEnabled m

def hcrxTmeaEnabled (m : MachineState) : Bool :=
  isHcrxEl2Enabled m && (m.sys.hcrxEl2 &&& hcrxTmeaBit) != 0

/-- FEAT_NMI HCRX_EL2.TALLINT: traps EL1 ALLINT writes to EL2. -/
def hcrxTallintEnabled (m : MachineState) : Bool :=
  isHcrxEl2Enabled m && (m.sys.hcrxEl2 &&& hcrxTallintBit) != 0

/-- FEAT_NMI HCRX_EL2.VINMI: a forced virtual IRQ (VI=1) has Superpriority. -/
def hcrxVinmiEnabled (m : MachineState) : Bool :=
  isHcrxEl2Enabled m && (m.sys.hcrxEl2 &&& hcrxVinmiBit) != 0

/-- FEAT_NMI HCRX_EL2.VFNMI: a forced virtual FIQ (VF=1) has Superpriority. -/
def hcrxVfnmiEnabled (m : MachineState) : Bool :=
  isHcrxEl2Enabled m && (m.sys.hcrxEl2 &&& hcrxVfnmiBit) != 0

/-- HSTR_EL2 coarse AArch32 CP15 trap check: HSTR_EL2[major] where major is
    CRn for single-register transfers and CRm for register-pair transfers,
    except CRn/CRm 4 and 14 which are never trapped by HSTR_EL2. -/
def hstrEl2Traps (m : MachineState) (crn crm nreg : Nat) : Bool :=
  let major := if nreg == 1 then crn else crm
  if major == 4 || major == 14 || major >= 16 then false
  else ((m.sys.hstrEl2 >>> UInt64.ofNat major) &&& 1) != 0

def virtualSerrorRoutingEnabled (m : MachineState) : Bool :=
  virtualInterruptsEnabled m &&
    ((m.sys.hcrEl2 &&& hcrAmoBit) != 0 || hcrxTmeaEnabled m)

/-- Virtual IRQ pending: IMO=1 and either HCR_EL2.VI is set or the virtual
    timer/vGIC IRQ line is asserted (implementation-defined VirtualIRQPending). -/
def virtualIrqPending (m : MachineState) : Bool :=
  virtualIrqRoutingEnabled m &&
    ((m.sys.hcrEl2 &&& hcrViBit) != 0 || virtualTimerPending m)

/-- Virtual FIQ pending: FMO=1 and HCR_EL2.VF is set. -/
def virtualFiqPending (m : MachineState) : Bool :=
  virtualFiqRoutingEnabled m && (m.sys.hcrEl2 &&& hcrVfBit) != 0

/-- Virtual SError pending: HCR_EL2.VSE is set and either AMO=1 or
    HCRX_EL2.TMEA=1 with SCR_EL3.HXEn=1. -/
def virtualSerrorPending (m : MachineState) : Bool :=
  virtualSerrorRoutingEnabled m && (m.sys.hcrEl2 &&& hcrVseBit) != 0

/-- Effective SCR_EL3.EnDSE (FEAT_E3DSE): requires SCR_EL3.EA or TMEA. -/
def effectiveEnDse (m : MachineState) : Bool :=
  (m.sys.scrEl3 &&& scrEnDseBit) != 0 &&
    ((m.sys.scrEl3 &&& scrEaBit) != 0 ||
      (m.sys.scrEl3 &&& scrTmeaBit) != 0)

/-- Delegated SError pending from SCR_EL3.[EnDSE,DSE] below EL3. -/
def delegatedSerrorPending (m : MachineState) : Bool :=
  m.sys.currentEl != .el3 && effectiveEnDse m &&
    (m.sys.scrEl3 &&& scrDseBit) != 0

/-- DISR_EL1 access redirection to VDISR_EL2 at EL1 when HCR_EL2.AMO or
    HCRX_EL2.TMEA is active (FEAT_DoubleFault2). -/
def disrEl1MapsToVdisrEl2 (m : MachineState) : Bool :=
  m.sys.currentEl == .el1 &&
    ((m.sys.hcrEl2 &&& hcrAmoBit) != 0 || hcrxTmeaEnabled m)

/-- DISR_EL1 access redirection to VDISR_EL3 at EL1/EL2 when FEAT_E3DSE
    effective delegation is enabled. -/
def disrEl1MapsToVdisrEl3 (m : MachineState) : Bool :=
  (m.sys.currentEl == .el1 || m.sys.currentEl == .el2) &&
    effectiveEnDse m

def disrEl1ReadsZero (m : MachineState) : Bool :=
  (m.sys.currentEl == .el1 || m.sys.currentEl == .el2) &&
    (m.sys.scrEl3 &&& scrEaBit) != 0

def clearVirtualSerrorPending (m : MachineState) : MachineState :=
  { m with sys := { m.sys with
      hcrEl2 := m.sys.hcrEl2 &&& ~~~hcrVseBit } }

/-- Effective HCR_EL2.AMO used by the delegated SError target rules. -/
def effectiveHcrAmo (m : MachineState) : Bool :=
  if effectiveTge m then !effectiveHcrE2H m
  else (m.sys.hcrEl2 &&& hcrAmoBit) != 0

inductive DelegatedSerrorTarget where
  | masked | toEl1 | toEl2
deriving DecidableEq, Repr, Inhabited

/-- FEAT_E3DSE delegated SError target and masking, following
    AArch64_DelegatedSErrorTarget for the deterministic non-debug state. -/
def delegatedSerrorTargetOf (m : MachineState) : DelegatedSerrorTarget :=
  let el := m.sys.currentEl
  if m.cpu.halted || el == .el3 then .masked
  else
    let effectiveAmo := effectiveHcrAmo m
    let effectiveTge := effectiveTge m
    let inHost := elIsInHost m el
    let aMasked := m.sys.pstate.a
    let masked0 :=
      match el with
      | .el2 => (!effectiveTge && !effectiveAmo) || aMasked
      | .el1 | .el0 => !effectiveAmo && aMasked
      | .el3 => true
    if effectiveAmo && (el == .el0 || el == .el1) then .toEl2
    else if hcrxTmeaEnabled m &&
        ((el == .el1 && aMasked) ||
          (el == .el0 && masked0 && !inHost)) then .toEl2
    else if el == .el2 || inHost then
      if !masked0 then .toEl2 else .masked
    else if !masked0 then .toEl1
    else .masked

/-- Clear the pending delegated SError by clearing SCR_EL3.DSE. -/
def clearDelegatedSerrorPending (m : MachineState) : MachineState :=
  { m with sys := { m.sys with
      scrEl3 := m.sys.scrEl3 &&& ~~~scrDseBit } }

/-- AArch64 ESB instruction encoding (Hint #16). -/
def esbEncoding : UInt32 := 0xD503221F

/-- FEAT_SPE PSB CSYNC profiling synchronization barrier (Hint #17). -/
def psbEncoding : UInt32 := 0xD503223F

/-- FEAT_CSV2 CSDB consumption of speculative data barrier (Hint #20). -/
def csdbEncoding : UInt32 := 0xD503229F

/-- FEAT_CLRBHB CLRBHB clear branch history (Hint #22). -/
def clrbhbEncoding : UInt32 := 0xD50322DF

/-- FEAT_PCDPHINT STSHH KEEP and STRM store-shared hints (Hints #48/#49). -/
def stshhKeepEncoding : UInt32 := 0xD503261F
def stshhStrmEncoding : UInt32 := 0xD503263F

/-- FEAT_CSV2 SSBB and PSSBB (DSB #0 and DSB #4 aliases). -/
def ssbbEncoding : UInt32 := 0xD503309F
def pssbbEncoding : UInt32 := 0xD503349F

/-- AArch64 ESB operation: defer a masked pending physical SError into
    DISR_EL1, a masked virtual SError into VDISR_EL2 (using VSESR_EL2),
    or a masked delegated SError into VDISR_EL3 (using VSESR_EL3), clearing
    the corresponding pending source. The model uses the deterministic
    uncategorized physical syndrome (zero ISS/IDS) with DISR.A set. -/
def esbOperation (m : MachineState) : MachineState :=
  let physMasked :=
    m.serrorPending && m.sys.pstate.a &&
      !(m.sys.currentEl == .el3 && (m.sys.scrEl3 &&& scrNmeaBit) != 0)
  if physMasked then
    { m with serrorPending := false, sys := { m.sys with fgt2 :=
        { m.sys.fgt2 with disrEl1 := disrDeferredABit } } }
  else if virtualSerrorPending m && (m.sys.pstate.a || m.cpu.halted) then
    let syn := disrDeferredABit |||
      (m.sys.fgt2.vsesrEl2 &&& vsesrSyndromeMask)
    let m1 := { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with vdisrEl2 := syn } } }
    clearVirtualSerrorPending m1
  else if delegatedSerrorPending m &&
      delegatedSerrorTargetOf m == .masked then
    let syn := disrDeferredABit |||
      (m.sys.fgt2.vsesrEl3 &&& vsesrSyndromeMask)
    let m1 := { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with vdisrEl3 := syn } } }
    clearDelegatedSerrorPending m1
  else m

def virtualInterruptPending (m : MachineState) : Bool :=
  virtualSerrorPending m || virtualFiqPending m || virtualIrqPending m

/-- Effective value of HCR_EL2.[NV2,NV1,NV] (bits [2:0]). The model uses the
    deterministic '000' choice when NV=0 rather than an unpredictable value. -/
def effectiveHcrNvx (m : MachineState) : UInt32 :=
  let h := m.sys.hcrEl2
  if (h &&& hcrNvBit) == 0 then 0
  else
    (if (h &&& hcrNv2Bit) != 0 then (4 : UInt32) else 0) |||
    (if (h &&& hcrNv1Bit) != 0 then (2 : UInt32) else 0) |||
    (1 : UInt32)

def nv2ActiveAtEl1 (m : MachineState) : Bool :=
  m.sys.currentEl == .el1 && (effectiveHcrNvx m &&& (4 : UInt32)) != 0

def nv1ActiveAtEl1 (m : MachineState) : Bool :=
  m.sys.currentEl == .el1 && (effectiveHcrNvx m &&& (2 : UInt32)) != 0


def trfcrEeField (v : UInt64) : UInt64 := (v >>> 8) &&& 3

def trfcrEl1EeActive (m : MachineState) : Bool :=
  trfcrEeField m.sys.fgt2.trfcrEl1 != 0

def trfcrEl2EeActive (m : MachineState) : Bool :=
  (((m.sys.mdcrEl3 >>> 53) &&& 3) != 0) &&
    trfcrEeField m.sys.fgt2.trfcrEl2 != 0

/-- FEAT_NV2 redirect-to-memory offsets for the modeled system registers.
    Offsets marked NV1 are only redirected when HCR_EL2.NV1 is effective. -/
def nv2RedirectOffset? (m : MachineState) (id : SysRegId) : Option UInt64 :=
  if !nv2ActiveAtEl1 m then none
  else
    let nv1 := nv1ActiveAtEl1 m
    match id with
    | .vmpidrEl2 => some 0x50
    | .hstrEl2 => some 0x80
    | .vpidrEl2 => some 0x88
    | .tpidrEl2 => some 0x90
    | .hcrxEl2 => some 0xA0
    | .hfgrtrEl2 => some 0x1B8
    | .hfgwtrEl2 => some 0x1C0
    | .hfgitrEl2 => some 0x1C8
    | .hdfgrtrEl2 => some 0x1D0
    | .hdfgwtrEl2 => some 0x1D8
    | .hdfgrtr2El2 => some 0x1A0
    | .hdfgwtr2El2 => some 0x1B0
    | .hfgrtr2El2 => some 0x2C0
    | .hfgwtr2El2 => some 0x2C8
    | .hfgitr2El2 => some 0x310
    | .cntpoffEl2 => some 0x1A8
    | .mdscrEl1 => some 0x158
    | .trfcrEl1 => if nv1 then some nv2TrfcrEl1Offset else none
    | .trfcrEl12 =>
        if effectiveHcrNvx m == (5 : UInt32) then
          some nv2TrfcrEl1Offset
        else none
    | .trcitecrEl1 => if nv1 then some nv2TrcitecrEl1Offset else none
    | .trcitecrEl12 =>
        if effectiveHcrNvx m == (5 : UInt32) then
          some nv2TrcitecrEl1Offset
        else none
    | .trbsrEl1 =>
        if nv1 && trfcrEl2EeActive m && trfcrEl1EeActive m then
          some nv2TrbsrOffset
        else none
    | .trbsrEl12 =>
        if effectiveHcrNvx m == (5 : UInt32) then some nv2TrbsrOffset
        else none
    | .mair2El1 => if nv1 then some nv2Mair2El1Offset else none
    | .amair2El1 => if nv1 then some nv2Amair2El1Offset else none
    | .mair2El12 =>
        if effectiveHcrNvx m == (5 : UInt32) then some nv2Mair2El1Offset
        else none
    | .amair2El12 =>
        if effectiveHcrNvx m == (5 : UInt32) then some nv2Amair2El1Offset
        else none
    | .hacdbsbrEl2 => some nv2HacdbsbrOffset
    | .hacdbsconsEl2 => some nv2HacdbsconsOffset
    | .hdbssbrEl2 => some nv2HdbssbrOffset
    | .hdbssprodEl2 => some nv2HdbssprodOffset
    | .spmaccessrEl1 =>
        if effectiveHcrNvx m == (7 : UInt32) then some nv2SpmaccessrOffset
        else none
    | .pmsdsfrEl1 => some nv2PmsdsfrOffset
    | .vdisrEl2 => some 0x500
    | .vsesrEl2 => some 0x508
    | .vsttbrEl2 => some 0x30
    | .vstcrEl2 => some 0x48
    | .mpambwCapEl2 => some 0x910
    | .mpambw1El1 =>
        if effectiveHcrNvx m == (7 : UInt32) then some 0x908 else none
    | .mpamVpmvEl2 => some 0x938
    | .mpamVpm n =>
        if n <= 7 then some (0x940 + (n.toUInt64 * 8)) else none
    | .gcscrEl1 => if nv1 then some nv2GcscrEl1Offset else none
    | .gcsprEl1 => if nv1 then some nv2GcsprEl1Offset else none
    | .tcr2El1 => if nv1 then some 0x270 else none
    | .pire0El1 => if nv1 then some 0x290 else none
    | .pirEl1 => if nv1 then some 0x2A0 else none
    | .s2pirEl2 => some 0x2B0
    | .gcscrEl12 =>
        if effectiveHcrNvx m == (5 : UInt32) then some nv2GcscrEl1Offset else none
    | .gcsprEl12 =>
        if effectiveHcrNvx m == (5 : UInt32) then some nv2GcsprEl1Offset else none
    | .spEl1 => some 0x240
    | .contextidrEl1 => if nv1 then some 0x108 else none
    | .afsr0El1 => if nv1 then some 0x128 else none
    | .afsr1El1 => if nv1 then some 0x130 else none
    | .tfsrEl1 => if nv1 then some 0x190 else none
    | .zcrEl1 => if nv1 then some 0x1E0 else none
    | .amairEl1 => if nv1 then some 0x148 else none
    | .vttbrEl2 => some 0x20
    | .vtcrEl2 => some 0x40
    | .cntvoffEl2 => some 0x60
    | .hcrEl2 => some 0x78
    | .vncrEl2 => some 0xB0
    | .cpacrEl1 => if nv1 then some 0x100 else none
    | .sctlrEl1 => if nv1 then some 0x110 else none
    | .actlrEl1 => if nv1 then some 0x118 else none
    | .tcrEl1 => if nv1 then some 0x120 else none
    | .mairEl1 => if nv1 then some 0x140 else none
    | .esrEl1 => if nv1 then some 0x138 else none
    | .spsrEl1 => if nv1 then some 0x160 else none
    | .ttbr0El1 =>
        if effectiveHcrNvx m == (7 : UInt32) then some 0x200 else none
    | .ttbr1El1 =>
        if effectiveHcrNvx m == (7 : UInt32) then some 0x210 else none
    | .ttbr0El12 =>
        if effectiveHcrNvx m == (5 : UInt32) then some 0x200 else none
    | .ttbr1El12 =>
        if effectiveHcrNvx m == (5 : UInt32) then some 0x210 else none
    | .sctlrEl12 =>
        if effectiveHcrNvx m == (5 : UInt32) then some 0x110 else none
    | .sctlr2El12 =>
        if effectiveHcrNvx m == (5 : UInt32) then some 0x278 else none
    | .cpacrEl12 =>
        if effectiveHcrNvx m == (5 : UInt32) then some 0x100 else none
    | .tcrEl12 =>
        if effectiveHcrNvx m == (5 : UInt32) then some 0x120 else none
    | .mairEl12 =>
        if effectiveHcrNvx m == (5 : UInt32) then some 0x140 else none
    | .smcrEl12 =>
        if effectiveHcrNvx m == (5 : UInt32) then some 0x1F0 else none
    | .vbarEl12 =>
        if effectiveHcrNvx m == (5 : UInt32) then some 0x250 else none
    | .elrEl12 =>
        if effectiveHcrNvx m == (5 : UInt32) then some 0x230 else none
    | .spsrEl12 =>
        if effectiveHcrNvx m == (5 : UInt32) then some 0x160 else none
    | .esrEl12 =>
        if effectiveHcrNvx m == (5 : UInt32) then some 0x138 else none
    | .farEl12 =>
        if effectiveHcrNvx m == (5 : UInt32) then some 0x220 else none
    | .contextidrEl12 =>
        if effectiveHcrNvx m == (5 : UInt32) then some 0x108 else none
    | .afsr0El12 =>
        if effectiveHcrNvx m == (5 : UInt32) then some 0x128 else none
    | .afsr1El12 =>
        if effectiveHcrNvx m == (5 : UInt32) then some 0x130 else none
    | .amairEl12 =>
        if effectiveHcrNvx m == (5 : UInt32) then some 0x148 else none
    | .zcrEl12 =>
        if effectiveHcrNvx m == (5 : UInt32) then some 0x1E0 else none
    | .tfsrEl12 =>
        if effectiveHcrNvx m == (5 : UInt32) then some 0x190 else none
    | .scxtnumEl12 =>
        if effectiveHcrNvx m == (5 : UInt32) then some 0x188 else none
    | .pfarEl12 =>
        if effectiveHcrNvx m == (5 : UInt32) then some 0x2D0 else none
    | .brbcrEl12 =>
        if effectiveHcrNvx m == (5 : UInt32) then some 0x8E0 else none
    | .pmscrEl12 =>
        if effectiveHcrNvx m == (5 : UInt32) then some 0x828 else none
    | .mpam1El12 =>
        if effectiveHcrNvx m == (5 : UInt32) then some 0x900 else none
    | .spmaccessrEl12 =>
        if effectiveHcrNvx m == (5 : UInt32) then some 0x8E8 else none
    | .farEl1 => if nv1 then some 0x220 else none
    | .elrEl1 => if nv1 then some 0x230 else none
    | .vbarEl1 => if nv1 then some 0x250 else none
    | .smcrEl1 => if nv1 then some 0x1F0 else none
    | .smprimapEl2 => some 0x1F8
    | .cntvCvalEl0 => if nv1 then some 0x168 else none
    | .cntvCtlEl0 => if nv1 then some 0x170 else none
    | .cntpCvalEl0 => if nv1 then some 0x178 else none
    | .cntpCtlEl0 => if nv1 then some 0x180 else none
    -- EL02 alias offsets carry NV2_REDIR_NO_NV1: active when NV1=0,
    -- except that CNTHCTL_EL2.EL1NVC[TV]T traps take precedence.
    | .cntvCvalEl02 =>
        if !nv1 && (m.sys.cnthctlEl2 &&& cnthctlEl1NvvctBit) == 0 then
          some 0x168 else none
    | .cntvCtlEl02 =>
        if !nv1 && (m.sys.cnthctlEl2 &&& cnthctlEl1NvvctBit) == 0 then
          some 0x170 else none
    | .cntpCvalEl02 =>
        if !nv1 && (m.sys.cnthctlEl2 &&& cnthctlEl1NvpctBit) == 0 then
          some 0x178 else none
    | .cntpCtlEl02 =>
        if !nv1 && (m.sys.cnthctlEl2 &&& cnthctlEl1NvpctBit) == 0 then
          some 0x180 else none
    | _ => none

def nv2RedirectAddress? (m : MachineState) (id : SysRegId) : Option UInt64 :=
  match nv2RedirectOffset? m id with
  | some off => some ((m.sys.vncrEl2 &&& ~~~(0xFFF : UInt64)) + off)
  | none => none

/-- CPACR_EL1/CPTR_EL2 field encodings. -/
def cpacrFpenBits (v : UInt64) : UInt64 := (v >>> 20) &&& 3
def cpacrZenBits (v : UInt64) : UInt64 := (v >>> 16) &&& 3
def cpacrSmenBits (v : UInt64) : UInt64 := (v >>> 24) &&& 3

/-- CPTR_EL2 uses the VHE FPEN/ZEN/SMEN layout when HCR_EL2.E2H=1,
    otherwise the classic TFP/TZ/TSM trap-bit layout. -/
def cptrEl2FormatVhe (m : MachineState) : Bool := effectiveHcrE2H m

def cptrEl2FpField (m : MachineState) : UInt64 :=
  if effectiveHcrE2H m then cpacrFpenBits m.sys.cptrEl2
  else if (m.sys.cptrEl2 &&& ((1 : UInt64) <<< 10)) != 0 then 0 else 3

def cptrEl2ZenField (m : MachineState) : UInt64 :=
  if effectiveHcrE2H m then cpacrZenBits m.sys.cptrEl2
  else if (m.sys.cptrEl2 &&& ((1 : UInt64) <<< 8)) != 0 then 0 else 3

def cptrEl2SmenField (m : MachineState) : UInt64 :=
  if effectiveHcrE2H m then cpacrSmenBits m.sys.cptrEl2
  else if (m.sys.cptrEl2 &&& ((1 : UInt64) <<< 12)) != 0 then 0 else 3

/-- CPTR_EL3 trap/enable bits. -/
def cptrEl3EzBit : UInt64 := (1 : UInt64) <<< 8
def cptrEl3TfpBit : UInt64 := (1 : UInt64) <<< 10
def cptrEl3EsmBit : UInt64 := (1 : UInt64) <<< 12
def cptrTcpacBit : UInt64 := (1 : UInt64) <<< 31
/-- CPTR_EL2/CPTR_EL3.TAM: trap Activity Monitor register accesses. -/
def cptrTamBit : UInt64 := (1 : UInt64) <<< 30

/-- Decode the two-enable field convention shared by CPACR_EL1 and the
    VHE-format CPTR_EL2. -/
def accessFieldDisabled (field : UInt64) (el0Trapped : Bool) : Bool :=
  if (field &&& 1) == 0 then true
  else el0Trapped && (field &&& 2) == 0

def cpacrEl1FpDisabledAt (m : MachineState) (el : ExceptionLevel) : Bool :=
  accessFieldDisabled (cpacrFpenBits m.sys.cpacrEl1) (el == .el0)

def cpacrEl1ZenDisabledAt (m : MachineState) (el : ExceptionLevel) : Bool :=
  accessFieldDisabled (cpacrZenBits m.sys.cpacrEl1) (el == .el0)

def cpacrEl1SmenDisabledAt (m : MachineState) (el : ExceptionLevel) : Bool :=
  accessFieldDisabled (cpacrSmenBits m.sys.cpacrEl1) (el == .el0)

def cptrEl2FpDisabledAt (m : MachineState) (el : ExceptionLevel) : Bool :=
  if effectiveHcrE2H m then
    accessFieldDisabled (cpacrFpenBits m.sys.cptrEl2)
      (el == .el0 && effectiveTge m)
  else (m.sys.cptrEl2 &&& ((1 : UInt64) <<< 10)) != 0

def cptrEl2ZenDisabledAt (m : MachineState) (el : ExceptionLevel) : Bool :=
  if effectiveHcrE2H m then
    accessFieldDisabled (cpacrZenBits m.sys.cptrEl2)
      (el == .el0 && effectiveTge m)
  else (m.sys.cptrEl2 &&& ((1 : UInt64) <<< 8)) != 0

def cptrEl2SmenDisabledAt (m : MachineState) (el : ExceptionLevel) : Bool :=
  if effectiveHcrE2H m then
    accessFieldDisabled (cpacrSmenBits m.sys.cptrEl2)
      (el == .el0 && effectiveTge m)
  else (m.sys.cptrEl2 &&& ((1 : UInt64) <<< 12)) != 0

/-- Combined CPACR_EL1/CPTR_EL2 permission checks for FP/SIMD, SVE and SME. -/
def fpAccessEnabledAt (m : MachineState) (el : ExceptionLevel) : Bool :=
  let cpacrChecked := (el == .el0 || el == .el1) &&
    !(el == .el0 && elIsInHost m .el0)
  if cpacrChecked && cpacrEl1FpDisabledAt m el then false
  else if (el == .el0 || el == .el1 || el == .el2) &&
      cptrEl2FpDisabledAt m el then false
  else true

def sveAccessEnabledAt (m : MachineState) (el : ExceptionLevel) : Bool :=
  let cpacrChecked := (el == .el0 || el == .el1) &&
    !(el == .el0 && elIsInHost m .el0)
  if cpacrChecked &&
      (cpacrEl1ZenDisabledAt m el || cpacrEl1FpDisabledAt m el) then false
  else if (el == .el0 || el == .el1 || el == .el2) &&
      (cptrEl2ZenDisabledAt m el || cptrEl2FpDisabledAt m el) then false
  else true

def smeAccessEnabledAt (m : MachineState) (el : ExceptionLevel) : Bool :=
  let cpacrChecked := (el == .el0 || el == .el1) &&
    !(el == .el0 && elIsInHost m .el0)
  if cpacrChecked &&
      (cpacrEl1SmenDisabledAt m el || cpacrEl1FpDisabledAt m el) then false
  else if (el == .el0 || el == .el1 || el == .el2) &&
      (cptrEl2SmenDisabledAt m el || cptrEl2FpDisabledAt m el) then false
  else true

/-- Whether an exception from EL1 to EL1 reports virtual EL2 (M[3:2] = '10')
    in SPSR_EL1: EffectiveHCR_EL2_NVx() in {'x01', '111'}. -/
def nvxReportsVirtualEl2 (m : MachineState) : Bool :=
  let nvx := effectiveHcrNvx m
  (nvx &&& (1 : UInt32)) != 0 &&
    ((nvx &&& (2 : UInt32)) == 0 || (nvx &&& (4 : UInt32)) != 0)

/-- ERET from EL1 traps to EL2 with Exception_ERetTrap when HCR_EL2.NV is effective. -/
def eretTrapsToEl2 (m : MachineState) : Bool :=
  m.sys.currentEl == .el1 && (effectiveHcrNvx m &&& (1 : UInt32)) != 0

def esrForEretTrap : UInt32 := 0x6A000000

/-- FEAT_NV2 EL2-to-EL1 register redirection for EL1 accesses to selected EL2
    registers (QEMU ARM_CP_NV2_REDIRECT). -/
def nv2RegRedirect? (m : MachineState) (id : SysRegId) : Option SysRegId :=
  if !nv2ActiveAtEl1 m then none
  else
    match id with
    | .elrEl2 => some .elrEl1
    | .esrEl2 => some .esrEl1
    | .farEl2 => some .farEl1
    | .spsrEl2 => some .spsrEl1
    | .tfsrEl2 => some .tfsrEl1
    | _ => none

/-- HCR_EL2 implemented/valid bit writable mask for this model. -/
def gcrEl1ExcludeMask : UInt64 := 0xFFFF
def gcrEl1RrndBit : UInt64 := (1 : UInt64) <<< 16
def gcrEl1WritableMask : UInt64 := 0x1FFFF
def rgsrEl1TagMask : UInt64 := 0xF
def rgsrEl1SeedShift : Nat := 8
def rgsrEl1SeedMask : UInt64 := 0x00FFFF0F

def mteEnabledAt (m : MachineState) : Bool :=
  let el := m.sys.currentEl
  let hcr := m.sys.hcrEl2
  let host0 := (hcr &&& hcrE2hBit) != 0 && (hcr &&& hcrTgeBit) != 0
  let scrOk := el == .el3 || (m.sys.scrEl3 &&& scrAtaBit) != 0
  let hcrOk :=
    if el == .el0 || el == .el1 then
      (hcr &&& hcrAtaBit) != 0 || host0
    else true
  let sctlrOk :=
    if el == .el3 then (m.sys.sctlrEl3 &&& sctlrAtaBit) != 0
    else if el == .el2 then (m.sys.sctlrEl2 &&& sctlrAtaBit) != 0
    else if el == .el0 && host0 then
      (m.sys.sctlrEl2 &&& sctlrAta0Bit) != 0
    else if el == .el0 then (m.sys.sctlrEl1 &&& sctlrAta0Bit) != 0
    else (m.sys.sctlrEl1 &&& sctlrAtaBit) != 0
  scrOk && hcrOk && sctlrOk

/-- StoreOnlyTagCheckingEnabled: when set for the current regime, only
    stores perform allocation-tag checks; loads are tag unchecked. -/
def mteStoreOnlyEnabledAt (m : MachineState) : Bool :=
  let el := m.sys.currentEl
  if el == .el0 then
    if elIsInHost m .el0 then (m.sys.sctlrEl2 &&& sctlrTcso0Bit) != 0
    else (m.sys.sctlrEl1 &&& sctlrTcso0Bit) != 0
  else if el == .el1 then (m.sys.sctlrEl1 &&& sctlrTcsoBit) != 0
  else if el == .el2 then (m.sys.sctlrEl2 &&& sctlrTcsoBit) != 0
  else (m.sys.sctlrEl3 &&& sctlrTcsoBit) != 0

/-- HCR_EL2.ATA=0 traps EL1 accesses to GCR_EL1/RGSR_EL1/TFSR_EL1/TFSRE0_EL1
    to EL2, except when Effective HCR_EL2.{E2H,TGE} == {1,1}. -/
def mteAtaTrapsToEl2 (m : MachineState) (id : SysRegId) : Bool :=
  m.sys.currentEl == .el1 &&
    (id == .gcrEl1 || id == .rgsrEl1 || id == .tfsrEl1 ||
      id == .tfsre0El1) &&
    (m.sys.hcrEl2 &&& hcrAtaBit) == 0 &&
    !(effectiveHcrE2H m && effectiveTge m)

/-- SCR_EL3.ATA=0 traps EL1/EL2 accesses to the MTE system registers to EL3
    when they are not trapped to EL2 first. -/
def mteScrAtaTrapsToEl3 (m : MachineState) (id : SysRegId) : Bool :=
  (m.sys.scrEl3 &&& scrAtaBit) == 0 &&
    if m.sys.currentEl == .el1 then
      id == .gcrEl1 || id == .rgsrEl1 || id == .tfsrEl1 ||
        id == .tfsre0El1
    else if m.sys.currentEl == .el2 then
      id == .gcrEl1 || id == .rgsrEl1 || id == .tfsrEl1 ||
        id == .tfsre0El1 || id == .tfsrEl2
    else false

/-- First allocation-tag granule address that fails the MTE tag check for a
    scalar/FP access, or `none` when checking is disabled, overridden by TCO,
    or all granules match the logical address tag. -/
def mteTagMismatchAddr? (m : MachineState) (va : UInt64) (size : Nat) :
    Option UInt64 :=
  if !mteEnabledAt m || m.sys.pstate.tco || m.cpu.tco then none
  else if size == 0 then none
  else
    let ltag := mteTagOfAddress va
    let firstGran := mteGranuleAlign va
    let lastGran := mteGranuleAlign (va + UInt64.ofNat (size - 1))
    let count := ((lastGran - firstGran) >>> 4).toNat + 1
    let rec go (g : UInt64) (fuel : Nat) : Option UInt64 :=
      match fuel with
      | 0 => none
      | f + 1 =>
          if g > lastGran then none
          else if m.cpu.getMteTag g != ltag then some g
          else go (g + 16) f
    go firstGran count

/-- Boolean allocation-tag check used by the MTE tests and helpers. -/
def mteTagCheckPasses (m : MachineState) (va : UInt64) (size : Nat) : Bool :=
  (mteTagMismatchAddr? m va size).isNone

/-- Effective two-bit SCTLR_ELx.TCF/TCF0 field for the current regime. -/
def mteEffectiveTcfField (m : MachineState) : UInt64 :=
  let el := m.sys.currentEl
  if el == .el3 then (m.sys.sctlrEl3 >>> UInt64.ofNat sctlrTcfShift) &&& 3
  else if el == .el2 then (m.sys.sctlrEl2 >>> UInt64.ofNat sctlrTcfShift) &&& 3
  else if el == .el0 && elIsInHost m .el0 then
    (m.sys.sctlrEl2 >>> UInt64.ofNat sctlrTcf0Shift) &&& 3
  else if el == .el0 then
    (m.sys.sctlrEl1 >>> UInt64.ofNat sctlrTcf0Shift) &&& 3
  else (m.sys.sctlrEl1 >>> UInt64.ofNat sctlrTcfShift) &&& 3

/-- Report an asynchronously accumulated MTE tag check fault into the
    appropriate TFSR/TFSRE0 register, selected by EL and address bit 55. -/
def mteReportTagCheckFault (m : MachineState) (va : UInt64) : MachineState :=
  let bit :=
    if ((va >>> 55) &&& 1) != 0 then tfsrTf1Bit else tfsrTf0Bit
  let el := m.sys.currentEl
  if el == .el3 then
    { m with sys := { m.sys with
        mte := { m.sys.mte with
          tfsrEl3 := (m.sys.mte.tfsrEl3 ||| tfsrTf0Bit) &&& tfsrWritableMask } } }
  else if el == .el2 then
    { m with sys := { m.sys with
        tfsrEl2 := (m.sys.tfsrEl2 ||| bit) &&& tfsrWritableMask } }
  else if el == .el1 then
    { m with sys := { m.sys with
        mte := { m.sys.mte with
          tfsrEl1 := (m.sys.mte.tfsrEl1 ||| bit) &&& tfsrWritableMask } } }
  else
    { m with sys := { m.sys with
        mte := { m.sys.mte with
          tfsrEl0 := (m.sys.mte.tfsrEl0 ||| bit) &&& tfsrWritableMask } } }

def esrForTagCheckFault (isWrite : Bool) : UInt32 :=
  (0x90000011 : UInt32) ||| (if isWrite then (0x40 : UInt32) else 0)

/-- Data Abort ESR for an alignment fault on a store (WnR=1), used by SETG*. -/
def dataAbortEsrAlignmentWrite : UInt32 := 0x90000061

/-- CheckMOPSEnabled: CPY*/SET* undefined when the controlling HCRX/SCTLR
    MSCEn bits are not enabled for the current execution regime. -/
def mopsEnabledAt (m : MachineState) : Bool :=
  let el := m.sys.currentEl
  let inHost0 := elIsInHost m .el0
  if (el == .el0 || el == .el1) && !inHost0 &&
      (!isHcrxEl2Enabled m || (m.sys.hcrxEl2 &&& hcrxMscenBit) == 0) then
    false
  else if el == .el0 && !inHost0 &&
      (m.sys.sctlrEl1 &&& sctlrMscenBit) == 0 then
    false
  else if el == .el0 && inHost0 &&
      (m.sys.sctlrEl2 &&& sctlrMscenBit) == 0 then
    false
  else true

def mopsCpyRegsValid (rd rs rn : Reg) : Bool :=
  rd.val != 31 && rs.val != 31 && rn.val != 31 &&
    rd.val != rs.val && rd.val != rn.val && rs.val != rn.val

def mopsSetRegsValid (rd rs rn : Reg) : Bool :=
  rd.val != 31 && rn.val != 31 &&
    rd.val != rs.val && rd.val != rn.val && rs.val != rn.val

/-- Target EL for a MSTRICT MOPS mismatched-parameters exception (EC=0x27). -/
def mopsMismatchTargetEl (m : MachineState) : ExceptionLevel :=
  let el := m.sys.currentEl
  if el == .el3 || el == .el2 then el
  else if el == .el0 && effectiveTge m then .el2
  else if el == .el1 && isHcrxEl2Enabled m &&
      (m.sys.hcrxEl2 &&& hcrxMce2Bit) != 0 then .el2
  else .el1

def syncMteToCpu (m : MachineState) : MachineState :=
  { m with cpu := { m.cpu with
      mteEnabled := mteEnabledAt m
      tco := m.sys.pstate.tco
      gcrEl1Exclude := m.sys.mte.gcrEl1 &&& 0xFFFF
      rgsrEl1Tag := m.sys.mte.rgsrEl1 &&& 0xF
      gmidEl1 := m.sys.mte.gmidEl1 &&& 0xF } }

def syncMteFromCpu (m : MachineState) : MachineState :=
  { m with sys := { m.sys with
      pstate := { m.sys.pstate with tco := m.cpu.tco }
      mte := { m.sys.mte with
        rgsrEl1 := (m.sys.mte.rgsrEl1 &&& ~~~(0xF : UInt64)) |||
          (m.cpu.rgsrEl1Tag &&& 0xF) } } }

/-- SCTLR_ELx supplying PAuth EnIA/EnIB/EnDA/EnDB for the current execution
    regime (EL0 in host uses SCTLR_EL2, as in VHE). -/
def pauthSctlrForEl (m : MachineState) : UInt64 :=
  let el := m.sys.currentEl
  if el == .el3 then m.sys.sctlrEl3
  else if el == .el2 then m.sys.sctlrEl2
  else if el == .el0 && elIsInHost m .el0 then m.sys.sctlrEl2
  else m.sys.sctlrEl1

def pauthEnableBit : PauthKeyKind → UInt64
  | .ia => sctlrEnIaBit
  | .ib => sctlrEnIbBit
  | .da => sctlrEnDaBit
  | .db => sctlrEnDbBit
  | .ga => 0

/-- Effective SCTLR EnIA/EnIB/EnDA/EnDB gate for a PAuth key class. PACGA has
    no enable bit and is controlled only by the API trap. -/
def pauthKeyEnabledAt (m : MachineState) (k : PauthKeyKind) : Bool :=
  match k with
  | .ga => true
  | _ => (pauthSctlrForEl m &&& pauthEnableBit k) != 0

def pauthBitAt (v : UInt64) (n : Nat) : Bool :=
  ((v >>> UInt64.ofNat n) &&& 1) != 0

/-- TCR and two-range flag governing the current stage-1 PAuth/TBI regime.
    EL1/EL0 non-host and VHE host use the two-range layout (TBI0/1 at
    37/38, TBID0/1 at 51/52, MTX0/1 at 60/61); EL2 non-VHE and EL3 use the
    single-range layout (TBI 20, TBID 29, MTX 33). -/
def pauthTcrForEl (m : MachineState) : UInt64 × Bool :=
  let el := m.sys.currentEl
  if el == .el3 then (m.sys.tcrEl3, false)
  else if el == .el2 then
    if effectiveHcrE2H m then (m.sys.tcrEl2, true)
    else (m.sys.tcrEl2, false)
  else if el == .el0 && elIsInHost m .el0 then (m.sys.tcrEl2, true)
  else (m.sys.tcrEl1, true)

/-- Copy architectural PAuth enable state and TCR TBI/TBID/MTX bits into the
    pure execution State, preserving configured FPAC/PAuth2 mode flags. -/
def syncPauthToCpu (m : MachineState) : MachineState :=
  let sctlr := pauthSctlrForEl m
  let (tcr, twoRanges) := pauthTcrForEl m
  let mode :=
    { m.cpu.pauth.mode with
      tbi0 := if twoRanges then pauthBitAt tcr 37 else pauthBitAt tcr 20
      tbi1 := if twoRanges then pauthBitAt tcr 38 else pauthBitAt tcr 20
      tbid0 := if twoRanges then pauthBitAt tcr 51 else pauthBitAt tcr 29
      tbid1 := if twoRanges then pauthBitAt tcr 52 else pauthBitAt tcr 29
      mtx0 := if twoRanges then pauthBitAt tcr 60 else pauthBitAt tcr 33
      mtx1 := if twoRanges then pauthBitAt tcr 61 else pauthBitAt tcr 33 }
  { m with cpu := { m.cpu with
      pauth := { m.cpu.pauth with
        mode := mode
        enIA := (sctlr &&& sctlrEnIaBit) != 0
        enIB := (sctlr &&& sctlrEnIbBit) != 0
        enDA := (sctlr &&& sctlrEnDaBit) != 0
        enDB := (sctlr &&& sctlrEnDbBit) != 0 } } }

/-- FCAT_S1PIE / FEAT_S1POE, FEAT_TCR2 and FEAT_D128 control bits. -/
def tcr2PieBit : UInt64 := (1 : UInt64) <<< 1
def tcr2E0poeBit : UInt64 := (1 : UInt64) <<< 2
def tcr2PoeBit : UInt64 := (1 : UInt64) <<< 3
def tcr2D128Bit : UInt64 := (1 : UInt64) <<< 5
def tcr2DisCH0Bit : UInt64 := (1 : UInt64) <<< 14
def tcr2DisCH1Bit : UInt64 := (1 : UInt64) <<< 15
def tcr2WritableMask : UInt64 := 0xC83F
def tcr3PnchBit : UInt64 := (1 : UInt64) <<< 34
def tcr3PieBit : UInt64 := (1 : UInt64) <<< 35
def tcr3PoeBit : UInt64 := (1 : UInt64) <<< 36
def tcr3D128Bit : UInt64 := (1 : UInt64) <<< 38
def tcr3DsBit : UInt64 := (1 : UInt64) <<< 32
def tcr3DisCH0Bit : UInt64 := (1 : UInt64) <<< 43
def porWritableMask : UInt64 := 0xFFFFFFFF
def cpacrE0poeBit : UInt64 := (1 : UInt64) <<< 29

def isTcr2El2Enabled (m : MachineState) : Bool :=
  (m.sys.scrEl3 &&& scrTcr2enBit) != 0

def isTcr2El1Enabled (m : MachineState) : Bool :=
  (m.sys.scrEl3 &&& scrTcr2enBit) != 0 && isHcrxEl2Enabled m &&
    (m.sys.hcrxEl2 &&& hcrxTcr2enBit) != 0

/-- Effective TCR2_EL1 value (zero when TCR2_EL1 is not enabled). -/
private def tcr2EffectiveBits (mask raw : UInt64) : UInt64 :=
  let v := raw &&& mask
  if (v &&& tcr2D128Bit) != 0 then
    (v &&& ~~~tcr2PnchBit) ||| tcr2PieBit ||| tcr2AieBit
  else
    v &&& ~~~(tcr2DisCH0Bit ||| tcr2DisCH1Bit)

def effectiveTcr2El1 (m : MachineState) : UInt64 :=
  if isTcr2El1Enabled m then
    tcr2EffectiveBits tcr2WritableMask m.sys.fgt2.s1pie.tcr2El1 else 0

def effectiveTcr2El2 (m : MachineState) : UInt64 :=
  if isTcr2El2Enabled m then
    tcr2EffectiveBits tcr2El2WritableMask m.sys.fgt2.s1pie.tcr2El2 else 0

/-- Effective TCR_EL3 value with FEAT_D128-dependent fields: when D128=1,
    PIE is RES1 and PnCH/DS are RES0; when D128=0, DisCH0 is RES0. -/
def effectiveTcrEl3 (m : MachineState) : UInt64 :=
  let v := m.sys.tcrEl3
  if (v &&& tcr3D128Bit) != 0 then
    (v &&& ~~~(tcr3PnchBit ||| tcr3DsBit)) ||| tcr3PieBit
  else
    v &&& ~~~tcr3DisCH0Bit

/-- Effective stage-1 HAFDBS controls `(HA, HD, HAFT)` for the current
    translation regime. EL1/EL0 use TCR_EL1.HA[39]/HD[40] and
    TCR2_EL1.HAFT[11] (when TCR2_EL1 is enabled); VHE host EL2 uses the
    TCR_EL2 VHE layout at bits 39/40 with TCR2_EL2.HAFT; non-VHE EL2 and EL3
    use bits 21/22 (with TCR_EL3.HAFT bit 42 for EL3 and TCR2_EL2.HAFT for
    non-VHE EL2). HD and HAFT are effective only when HA=1. -/
def stage1HafControls (m : MachineState) : Bool × Bool × Bool :=
  let el := m.sys.currentEl
  if el == .el3 then
    let tcr := m.sys.tcrEl3
    let ha := (tcr &&& tcrSingleRangeHaBit) != 0
    (ha, ha && (tcr &&& tcrSingleRangeHdBit) != 0,
      ha && (tcr &&& tcrEl3HaftBit) != 0)
  else if el == .el2 || (el == .el0 && elIsInHost m .el0) then
    let tcr := m.sys.tcrEl2
    let haBit := if effectiveHcrE2H m then tcrHaBit else tcrSingleRangeHaBit
    let hdBit := if effectiveHcrE2H m then tcrHdBit else tcrSingleRangeHdBit
    let ha := (tcr &&& haBit) != 0
    let hd := ha && (tcr &&& hdBit) != 0
    let haft := ha && isTcr2El2Enabled m &&
      (effectiveTcr2El2 m &&& tcr2HaftBit) != 0
    (ha, hd, haft)
  else
    let tcr := m.sys.tcrEl1
    let ha := (tcr &&& tcrHaBit) != 0
    let hd := ha && (tcr &&& tcrHdBit) != 0
    let haft := ha && isTcr2El1Enabled m &&
      (effectiveTcr2El1 m &&& tcr2HaftBit) != 0
    (ha, hd, haft)

def stage1HwUpdateActive (m : MachineState) : Bool :=
  (stage1HafControls m).1

/-- Arm IsD128Enabled for a specific exception level, including the VHE host
    EL2 requirement that HCR_EL2.E2H is active. -/
def isD128EnabledAt (m : MachineState) (el : ExceptionLevel) : Bool :=
  match el with
  | .el0 =>
      if !elIsInHost m .el0 then
        (effectiveTcr2El1 m &&& tcr2D128Bit) != 0
      else
        (effectiveTcr2El2 m &&& tcr2D128Bit) != 0
  | .el1 => (effectiveTcr2El1 m &&& tcr2D128Bit) != 0
  | .el2 =>
      isTcr2El2Enabled m && elIsInHost m .el2 &&
        (effectiveTcr2El2 m &&& tcr2D128Bit) != 0
  | .el3 => (m.sys.tcrEl3 &&& tcr3D128Bit) != 0

/-- Whether VMSAv9-128 descriptors are active at the current exception level. -/
def d128Enabled (m : MachineState) : Bool :=
  isD128EnabledAt m m.sys.currentEl

/-- Whether FEAT_LPA2 DS is effective for the stage-1 translation regime at
    `el`: 4 KiB/16 KiB only, disabled by D128, TCR_EL3 bit 32, non-VHE
    TCR_EL2 bit 32, and VHE TCR_EL2 / TCR_EL1 bit 59. -/
def isDsEnabledAt (m : MachineState) (el : ExceptionLevel) : Bool :=
  match el with
  | .el3 =>
      match decodeTcrGranule m.sys.tcrEl3 with
      | some g =>
          let tcr := effectiveTcrEl3 m
          dsEnabledForTranslation g ((tcr &&& tcr3DsBit) != 0)
            (isD128EnabledAt m .el3)
      | none => false
  | .el2 =>
      let tcr := m.sys.tcrEl2
      let dsBit := if effectiveHcrE2H m then tcrDsBit else tcrEl2DsBit
      match decodeTcrGranule tcr with
      | some g =>
          dsEnabledForTranslation g ((tcr &&& dsBit) != 0)
            (isD128EnabledAt m .el2)
      | none => false
  | .el1 =>
      let tcr := m.sys.tcrEl1
      match decodeTcrGranule tcr with
      | some g =>
          dsEnabledForTranslation g ((tcr &&& tcrDsBit) != 0)
            (isD128EnabledAt m .el1)
      | none => false
  | .el0 =>
      if elIsInHost m .el0 then
        let tcr := m.sys.tcrEl2
        match decodeTcrGranule tcr with
        | some g =>
            dsEnabledForTranslation g ((tcr &&& tcrDsBit) != 0)
              (isD128EnabledAt m .el0)
        | none => false
      else
        let tcr := m.sys.tcrEl1
        match decodeTcrGranule tcr with
        | some g =>
            dsEnabledForTranslation g ((tcr &&& tcrDsBit) != 0)
              (isD128EnabledAt m .el0)
        | none => false

/-- Effective DS enable for the current exception level. -/
def dsEnabled (m : MachineState) : Bool := isDsEnabledAt m m.sys.currentEl

def tcrEl1DsEnabled (m : MachineState) : Bool := isDsEnabledAt m .el1
def tcrEl2DsEnabled (m : MachineState) : Bool := isDsEnabledAt m .el2
def tcrEl3DsEnabled (m : MachineState) : Bool := isDsEnabledAt m .el3

/-- Whether FEAT_LPA2 VTCR_EL2.DS is effective for the stage-2 regime. -/
def vtcrEl2DsEnabled (m : MachineState) : Bool :=
  let vtcr := m.sys.vtcrEl2
  match decodeTcrGranule vtcr with
  | some g =>
      dsEnabledForTranslation g ((vtcr &&& vtcrEl2DsBit) != 0)
        ((vtcr &&& vtcrEl2D128Bit) != 0)
  | none => false

/-- Resolve the current translation regime's TCR/TTBR values into D128 walk
    parameters. Returns `none` for an invalid TG0 encoding. -/
def stage1D128Setup (m : MachineState) :
    Option (TranslationGranule × UInt64 × D128WalkConfig) :=
  let el := m.sys.currentEl
  let build (tcr ttbr disch : UInt64) :=
    match decodeTcrGranule tcr with
    | none => none
    | some g =>
        let iaBits := 64 - (tcr &&& 0x3F).toNat
        let skl := ttbrPrimarySkl ttbr
        let startLevel := d128StartLevel g iaBits skl
        let paBits := paBitsFromPs ((tcr >>> 16) &&& 7).toNat
        some (g, ttbr, { startLevel := startLevel
                         disch := disch != 0
                         iaBits := iaBits
                         paBits := paBits })
  if el == .el3 then
    build m.sys.tcrEl3 m.sys.ttbr0El3 (m.sys.tcrEl3 &&& tcr3DisCH0Bit)
  else if el == .el2 || (el == .el0 && elIsInHost m .el0) then
    build m.sys.tcrEl2 m.sys.ttbr0El2 (effectiveTcr2El2 m &&& tcr2DisCH0Bit)
  else
    build m.sys.tcrEl1 m.sys.ttbr0El1 (effectiveTcr2El1 m &&& tcr2DisCH0Bit)


/-- Stage-1 permission configuration for the active translation regime,
    selecting PIR/PIRE0/POR and TCR2_EL1/EL2 or TCR_EL3 controls. SCR_EL3.PIEn
    is modeled as forcing PIR/POR to zero for non-EL3 regimes. -/
def s1PermConfig (m : MachineState) : S1PermConfig :=
  let s := m.sys.fgt2.s1pie
  let scrPien := (m.sys.scrEl3 &&& scrPienBit) != 0
  let d128 := d128Enabled m
  if m.sys.currentEl == .el3 then
    let tcr3 := effectiveTcrEl3 m
    let tcr3Raw := m.sys.tcrEl3
    { pie := d128 || (tcr3 &&& tcr3PieBit) != 0
      poePriv := (tcr3 &&& tcr3PoeBit) != 0
      poeUser := false
      pir := s.pirEl3
      pire0 := 0
      porPriv := s.porEl3
      porUser := 0
      d128 := d128
      pnch := (tcr3 &&& tcr3PnchBit) != 0
      ds := !d128 && (tcr3 &&& tcr3DsBit) != 0
      t0sz := (tcr3Raw &&& 0x3F).toNat
      sh0 := (tcr3Raw >>> 12) &&& 3 }
  else if m.sys.currentEl == .el2 ||
      (m.sys.currentEl == .el0 && elIsInHost m .el0) then
    let tcr2 := effectiveTcr2El2 m
    let tcr2Raw := m.sys.tcrEl2
    let dsBit := if effectiveHcrE2H m then tcrDsBit else tcrEl2DsBit
    { pie := d128 || (tcr2 &&& tcr2PieBit) != 0
      poePriv := (tcr2 &&& tcr2PoeBit) != 0
      poeUser := (tcr2 &&& tcr2E0poeBit) != 0
      pir := if scrPien then s.pirEl2 else 0
      pire0 := if scrPien then s.pire0El2 else 0
      porPriv := if scrPien then s.porEl2 else 0
      porUser := if scrPien then s.porEl0 else 0
      d128 := d128
      pnch := (tcr2 &&& tcr2PnchBit) != 0
      ds := !d128 && (tcr2Raw &&& dsBit) != 0
      t0sz := (tcr2Raw &&& 0x3F).toNat
      sh0 := (tcr2Raw >>> 12) &&& 3 }
  else
    let tcr2 := effectiveTcr2El1 m
    let tcr1Raw := m.sys.tcrEl1
    let nv1 := (effectiveHcrNvx m &&& (2 : UInt32)) != 0
    { pie := d128 || (tcr2 &&& tcr2PieBit) != 0
      poePriv := (tcr2 &&& tcr2PoeBit) != 0
      poeUser := !nv1 && (tcr2 &&& tcr2E0poeBit) != 0
      pir := if scrPien then s.pirEl1 else 0
      pire0 := if scrPien && !nv1 then s.pire0El1 else 0
      porPriv := if scrPien then s.porEl1 else 0
      porUser := if scrPien then s.porEl0 else 0
      d128 := d128
      pnch := (tcr2 &&& tcr2PnchBit) != 0
      ds := !d128 && (tcr1Raw &&& tcrDsBit) != 0
      t0sz := (tcr1Raw &&& 0x3F).toNat
      sh0 := (tcr1Raw >>> 12) &&& 3 }
/-- Stage-2 permission configuration from VTCR_EL2, S2PIR_EL2 and S2POR_EL1. -/
def s2PermConfig (m : MachineState) : S2PermConfig :=
  S2PermConfig.make ((m.sys.scrEl3 &&& scrPienBit) != 0)
    m.sys.vtcrEl2 m.sys.fgt2.s1pie.s2pirEl2 m.sys.fgt2.s1pie.s2porEl1

/-- FEAT_SCTLR2 enable controls for SCTLR2_EL1/EL2 access and EffectiveCPTA/CPTM. -/
def isSctlr2El2Enabled (m : MachineState) : Bool :=
  (m.sys.scrEl3 &&& scrSctlr2enBit) != 0

def isSctlr2El1Enabled (m : MachineState) : Bool :=
  (m.sys.scrEl3 &&& scrSctlr2enBit) != 0 &&
    isHcrxEl2Enabled m && (m.sys.hcrxEl2 &&& hcrxSctlr2enBit) != 0

/-- EffectiveCPTA for the current translation regime. -/
def effectiveCpta (m : MachineState) : Bool :=
  let el := m.sys.currentEl
  if el == .el3 then (m.sys.fgt2.sctlr2El3 &&& sctlr2CptaBit) != 0
  else if el == .el0 && elIsInHost m .el0 then
    isSctlr2El2Enabled m &&
      (m.sys.fgt2.sctlr2El2 &&& sctlr2Cpta0Bit) != 0
  else if el == .el2 then
    isSctlr2El2Enabled m &&
      (m.sys.fgt2.sctlr2El2 &&& sctlr2CptaBit) != 0
  else
    isSctlr2El1Enabled m &&
      (m.sys.fgt2.sctlr2El1 &&&
        (if el == .el0 then sctlr2Cpta0Bit else sctlr2CptaBit)) != 0

/-- EffectiveCPTM is zero unless EffectiveCPTA is also enabled. -/
def effectiveCptm (m : MachineState) : Bool :=
  if !effectiveCpta m then false
  else
    let el := m.sys.currentEl
    if el == .el3 then (m.sys.fgt2.sctlr2El3 &&& sctlr2CptmBit) != 0
    else if el == .el0 && elIsInHost m .el0 then
      isSctlr2El2Enabled m &&
        (m.sys.fgt2.sctlr2El2 &&& sctlr2Cptm0Bit) != 0
    else if el == .el2 then
      isSctlr2El2Enabled m &&
        (m.sys.fgt2.sctlr2El2 &&& sctlr2CptmBit) != 0
    else
      isSctlr2El1Enabled m &&
        (m.sys.fgt2.sctlr2El1 &&&
          (if el == .el0 then sctlr2Cptm0Bit else sctlr2CptmBit)) != 0

/-- FEAT_PAuth_LR IsPACMEnabled() at an exception level: HCRX_EL2.PACMEn
    gates EL1 and non-host EL0, then SCTLR2_ELx.EnPACM/EnPACM0 selects the
    behaviour (EL0 host and non-host use the *0 fields of EL2/EL1). -/
def isPacmEnabledAt (m : MachineState) (el : ExceptionLevel) : Bool :=
  let hostEl0 := el == .el0 && elIsInHost m .el0
  let enabled :=
    if (el == .el0 || el == .el1) && !hostEl0 then
      isHcrxEl2Enabled m && (m.sys.hcrxEl2 &&& hcrxPacmenBit) != 0
    else true
  if !enabled then false
  else if el == .el3 then
    (m.sys.fgt2.sctlr2El3 &&& sctlr2EnPacmBit) != 0
  else if el == .el2 then
    isSctlr2El2Enabled m &&
      (m.sys.fgt2.sctlr2El2 &&& sctlr2EnPacmBit) != 0
  else if hostEl0 then
    isSctlr2El2Enabled m &&
      (m.sys.fgt2.sctlr2El2 &&& sctlr2EnPacm0Bit) != 0
  else
    isSctlr2El1Enabled m &&
      (m.sys.fgt2.sctlr2El1 &&&
        (if el == .el0 then sctlr2EnPacm0Bit else sctlr2EnPacmBit)) != 0

def isPacmEnabled (m : MachineState) : Bool :=
  isPacmEnabledAt m m.sys.currentEl

def syncCpaToCpu (m : MachineState) : MachineState :=
  { m with cpu := { m.cpu with
      cpaCpta := effectiveCpta m
      cpaCptm := effectiveCptm m } }

def syncLs64ToCpu (m : MachineState) : MachineState :=
  { m with cpu := { m.cpu with
      accdataEl1 := m.sys.fgt2.accdataEl1 &&& 0xFFFFFFFF } }

/-- LS64 LS64 instruction access check (OtherInstrTrap EC=0x0A).
    `kind`: 0 = LD64B/ST64B (EnALS/ISS 2), 1 = ST64BV (EnASR/ISS 0),
    2 = ST64BV0 (EnAS0/ISS 1). -/
def ls64TrapTarget? (m : MachineState) (kind : Nat) : Option ExceptionLevel :=
  let el := m.sys.currentEl
  let inHost0 := elIsInHost m .el0
  let sctlrBit : UInt64 :=
    if kind == 0 then sctlrEnAlsBit
    else if kind == 1 then sctlrEnAsrBit else sctlrEnAs0Bit
  let hcrxBit : UInt64 :=
    if kind == 0 then hcrxEnalsBit
    else if kind == 1 then hcrxEnasrBit else hcrxEnas0Bit
  let base : Option ExceptionLevel :=
    if el == .el0 then
      if !inHost0 then
        if (m.sys.sctlrEl1 &&& sctlrBit) == 0 then
          some (if effectiveTge m then .el2 else .el1)
        else if !isHcrxEl2Enabled m || (m.sys.hcrxEl2 &&& hcrxBit) == 0 then
          some .el2
        else none
      else
        if (m.sys.sctlrEl2 &&& sctlrBit) == 0 then some .el2 else none
    else if el == .el1 then
      if !isHcrxEl2Enabled m || (m.sys.hcrxEl2 &&& hcrxBit) == 0 then
        some .el2
      else none
    else none
  if kind == 2 then
    match base with
    | some t => some t
    | none =>
        if el != .el3 && (m.sys.scrEl3 &&& scrEnas0Bit) == 0 then
          some .el3
        else none
  else base

/-- ESR value for a PAuth instruction trap: EC=0x09, IL=1. -/
def esrForPacTrap : UInt32 := 0x26000000

/-- ESR value for a PAuth authentication failure exception: EC=0x1C, IL=1. -/
def esrForPacFail (syndrome : UInt32) : UInt32 :=
  (0x72000000 : UInt32) ||| (syndrome &&& 3)

/-- PAC instruction trap to EL2 via HCR_EL2.API (EL0 in host excluded). -/
def pauthTrapEl2 (m : MachineState) : Bool :=
  let el := m.sys.currentEl
  ((el == .el0 && !elIsInHost m .el0) || el == .el1) &&
    (m.sys.hcrEl2 &&& hcrApiBit) == 0

/-- PAC instruction trap to EL3 via SCR_EL3.API. -/
def pauthTrapEl3 (m : MachineState) : Bool :=
  m.sys.currentEl != .el3 && (m.sys.scrEl3 &&& scrApiBit) == 0

/-- Pre-execution trap target for a pointer-authentication instruction. -/
def pauthTrapTarget? (m : MachineState) (op : PauthOp) : Option ExceptionLevel :=
  match op with
  | .xpaci | .xpacd => none
  | .pacga =>
      if pauthTrapEl2 m then some .el2
      else if pauthTrapEl3 m then some .el3
      else none
  | _ =>
      match op.keyKind? with
      | none => none
      | some k =>
          if !pauthKeyEnabledAt m k then none
          else if pauthTrapEl2 m then some .el2
          else if pauthTrapEl3 m then some .el3
          else none

/-- Pre-execution PACTrap target for a branch-authentication instruction
    using the IA (keyB=false) or IB (keyB=true) key. -/
def pauthBranchTrapTarget? (m : MachineState) (keyB : Bool) : Option ExceptionLevel :=
  let k : PauthKeyKind := if keyB then .ib else .ia
  if !pauthKeyEnabledAt m k then none
  else if pauthTrapEl2 m then some .el2
  else if pauthTrapEl3 m then some .el3
  else none


/-- AArch64_IsUnprivAccessPriv: whether an unprivileged load/store is treated
    as privileged at the current exception level (FEAT_NV1/NVx and VHE host). -/
def aarch64IsUnprivAccessPriv (m : MachineState) : Bool :=
  let base :=
    match m.sys.currentEl with
    | .el0 => false
    | .el1 => (effectiveHcrNvx m &&& (3 : UInt32)) == 3
    | .el2 => !(effectiveHcrE2H m && effectiveTge m)
    | .el3 => true
  if m.sys.pstate.uao then m.sys.currentEl != .el0 else base

/-- NV1 stage-1 translation permission mode: effective NVx[1]. -/
def nv1Stage1Enabled (m : MachineState) : Bool :=
  (effectiveHcrNvx m &&& (2 : UInt32)) != 0

/-- Privilege of an ordinary (privileged/user) data access at the current EL. -/
def dataAccessPrivilege (m : MachineState) : AccessPrivilege :=
  if m.sys.pstate.el == .el0 then .user else .kernel

/-- Privilege of an unprivileged load/store (LDTR/STTR/GCSSTTR):
    AArch64.IsUnprivAccessPriv, including FEAT_UAO at EL1/EL2/EL3. -/
def unprivAccessPrivilege (m : MachineState) : AccessPrivilege :=
  if aarch64IsUnprivAccessPriv m then .kernel else .user

/-- PSTATE.PAN applies to privileged data accesses in the EL1&0 regime
    (EL1 unless FEAT_NV1 stage-1 is active) and the VHE host EL2&0 regime. -/
def panAppliesToData (m : MachineState) : Bool :=
  match m.sys.currentEl with
  | .el1 => !nv1Stage1Enabled m
  | .el2 => effectiveHcrE2H m
  | _ => false

/-- Effective PSTATE.PAN gate on data accesses. -/
def dataPanEnabled (m : MachineState) : Bool :=
  m.sys.pstate.pan && panAppliesToData m

/-- SCTLR_ELx supplying EPAN for the active translation regime. -/
def panSctlrForEl (m : MachineState) : UInt64 :=
  if m.sys.currentEl == .el2 then m.sys.sctlrEl2 else m.sys.sctlrEl1

/-- Effective FEAT_PAN3 EPAN gate: PAN also blocks EL0-executable pages. -/
def dataEpanEnabled (m : MachineState) : Bool :=
  dataPanEnabled m && (panSctlrForEl m &&& sctlrEpanBit) != 0

/-- SCTLR_ELx supplying FEAT_BTI BT/BT0 fields for the current EL. -/
def btiSctlrForEl (m : MachineState) : UInt64 :=
  let el := m.sys.currentEl
  if el == .el3 then m.sys.sctlrEl3
  else if el == .el2 then m.sys.sctlrEl2
  else if el == .el0 && elIsInHost m .el0 then m.sys.sctlrEl2
  else m.sys.sctlrEl1

/-- BTypeCompatible_PACIXSP: at BTYPE=3, PACIASP/PACIBSP are compatible
    only when the ELx BT/BT0 bit is clear. -/
def btiPacCompatible (m : MachineState) : Bool :=
  if (m.sys.pstate.btype &&& (3 : UInt32)) != 3 then true
  else
    let bit := if m.sys.currentEl == .el0 then sctlrBt0Bit else sctlrBt1Bit
    (btiSctlrForEl m &&& bit) == 0

/-- BTypeCompatible_BTI for the four BTI hint kinds. -/
def btiHintCompatible (btype hintcode : UInt32) : Bool :=
  if hintcode == 0 then btype == 0
  else if hintcode == 1 then btype != 3
  else if hintcode == 2 then btype != 2
  else true

/-- Whether the instruction word at a branch target is compatible with
    PSTATE.BTYPE (BTI hints, implicit PACIASP/PACIBSP, BRK/HLT). -/
def btiTargetCompatible (m : MachineState) (w : UInt32) : Bool :=
  let btype := m.sys.pstate.btype &&& (3 : UInt32)
  if (w &&& (0xFFFFF01F : UInt32)) == (0xD503201F : UInt32) then
    let imm := (w >>> 5) &&& (0x7F : UInt32)
    if imm == 32 || imm == 34 || imm == 36 || imm == 38 then
      btiHintCompatible btype ((imm >>> 1) &&& (3 : UInt32))
    else if imm == 25 || imm == 27 then
      btiPacCompatible m
    else false
  else if w == 0xDAC1A3FE || w == 0xDAC1A7FE then
    btiPacCompatible m
  else
    ((w &&& (0xFFE0001F : UInt32)) == (0xD4200000 : UInt32)) ||
    ((w &&& (0xFFE0001F : UInt32)) == (0xD4400000 : UInt32))

/-- Whether the stage-1 fetch for `pc` is from a guarded page (GP bit 50),
    using the model's 4 KiB TTBR0_EL1 translation when EL1 MMU is enabled. -/
def guardedPageAt (m : MachineState) (pc : UInt64) : Bool :=
  if !mmuEnabledForMachine m then false
  else
    let priv : AccessPrivilege :=
      if m.sys.pstate.el == .el0 then .user else .kernel
    if d128Enabled m then
      match stage1D128Setup m with
      | some (g, ttbr, w) =>
          match translateAccessD128 g ttbr m.cpu.mem pc .execute priv
              (nv1Stage1Enabled m) (dataPanEnabled m) (dataEpanEnabled m)
              (s1PermConfig m) w with
          | .ok _ attrs => isGuardedAttrs attrs
          | .fault _ => false
      | none => false
    else
      match translateAccessWithNv1 .g4k m.sys.ttbr0El1 m.cpu.mem pc .execute priv
          (nv1Stage1Enabled m) with
      | .ok _ attrs => isGuardedAttrs attrs
      | .fault _ => false

/-- Copy PSTATE.BTYPE and source-page guarded state into the pure CPU state
    so branch instructions can compute BTypeNext. -/
def syncBtiToCpu (m : MachineState) : MachineState :=
  { m with cpu := { m.cpu with
      btype := m.sys.pstate.btype &&& (3 : UInt32)
      inGuardedPage := guardedPageAt m m.cpu.pc } }

/-- Commit BTypeNext from the pure CPU state back to PSTATE.BTYPE. -/
def syncBtiFromCpu (m : MachineState) : MachineState :=
  { m with sys := { m.sys with
      pstate := { m.sys.pstate with btype := m.cpu.btype &&& (3 : UInt32) } } }

/-- Copy PAN/UAO/DIT/SSBS PSTATE bits into the pure CPU state. -/
def pstateDaifBits (p : PState) : UInt32 :=
  (if p.d then (0x200 : UInt32) else 0) |||
  (if p.a then (0x100 : UInt32) else 0) |||
  (if p.i then (0x80 : UInt32) else 0) |||
  (if p.f then (0x40 : UInt32) else 0)

def syncPstateToCpu (m : MachineState) : MachineState :=
  { m with cpu := { m.cpu with
      pan := m.sys.pstate.pan
      uao := m.sys.pstate.uao
      dit := m.sys.pstate.dit
      ssbs := m.sys.pstate.ssbs
      allint := m.sys.pstate.allint
      pacm := m.sys.pstate.pacm
      pacmEnabled := isPacmEnabled m
      daif := pstateDaifBits m.sys.pstate
      spSel := m.sys.pstate.spSel } }

/-- Commit PAN/UAO/DIT/SSBS/DAIF/SPSel from the pure CPU state back to PSTATE. -/
def syncPstateFromCpu (m : MachineState) : MachineState :=
  { m with sys := { m.sys with
      pstate := { m.sys.pstate with
        d := (m.cpu.daif &&& (0x200 : UInt32)) != 0
        a := (m.cpu.daif &&& (0x100 : UInt32)) != 0
        i := (m.cpu.daif &&& (0x80 : UInt32)) != 0
        f := (m.cpu.daif &&& (0x40 : UInt32)) != 0
        spSel := m.cpu.spSel
        pan := m.cpu.pan
        uao := m.cpu.uao
        dit := m.cpu.dit
        ssbs := m.cpu.ssbs
        allint := m.cpu.allint
        pacm := m.cpu.pacm } } }

/-- EL2 is executing in host mode with HCR_EL2.E2H=1. -/
def vheActive (m : MachineState) : Bool :=
  m.sys.currentEl == .el2 && effectiveHcrE2H m

/-- VHE redirects EL1 register accesses at EL2 to their EL2 bank equivalents. -/
def vheSysRegRedirect (m : MachineState) (id : SysRegId) : SysRegId :=
  if vheActive m then
    match id with
    | .sctlrEl1 => .sctlrEl2
    | .sctlr2El1 => .sctlr2El2
    | .tcr2El1 => .tcr2El2
    | .pirEl1 => .pirEl2
    | .pire0El1 => .pire0El2
    | .porEl1 => .porEl2
    | .ttbr0El1 => .ttbr0El2
    | .tcrEl1 => .tcrEl2
    | .mairEl1 => .mairEl2
    | .smcrEl1 => .smcrEl2
    | .zcrEl1 => .zcrEl2
    | .vbarEl1 => .vbarEl2
    | .elrEl1 => .elrEl2
    | .spsrEl1 => .spsrEl2
    | .esrEl1 => .esrEl2
    | .farEl1 => .farEl2
    | .spEl1 => .spEl2
    | .cntkctlEl1 => .cnthctlEl2
    | .scxtnumEl1 => .scxtnumEl2
    | .contextidrEl1 => .contextidrEl2
    | .ttbr1El1 => .ttbr1El2
    | .mpambw1El1 => .mpambw2El2
    | .afsr0El1 => .afsr0El2
    | .afsr1El1 => .afsr1El2
    | .amairEl1 => .amairEl2
    | _ => id
  else id

/-- Synchronous external abort target per Arm SyncExternalAbortTarget:
    SCR_EL3.EA takes priority, then HCR_EL2.TEA / EL0 host TGE route to EL2. -/
def syncExternalAbortTarget (m : MachineState) : ExceptionLevel :=
  if (m.sys.scrEl3 &&& scrEaBit) != 0 || m.sys.currentEl == .el3 then .el3
  else if (m.sys.currentEl == .el0 || m.sys.currentEl == .el1) &&
      (((m.sys.hcrEl2 &&& hcrTeaBit) != 0) ||
       (m.sys.currentEl == .el0 && effectiveTge m)) then .el2
  else if (m.sys.scrEl3 &&& scrTmeaBit) != 0 && m.sys.pstate.a &&
      m.sys.currentEl != .el3 then .el3
  else if m.sys.currentEl == .el2 then .el2
  else .el1

/-- Vector tables are aligned to 2 KiB; hardware ignores the low 11 bits of VBAR. -/
def vectorBase (vbar : UInt64) : UInt64 := vbar &&& ~~~(0x7FF : UInt64)

def vectorOffset (kind : ExceptionKind) (source : ExceptionSource) : UInt64 :=
  let group :=
    match source with
    | .currentSP0 => (0x000 : UInt64)
    | .currentSPx => (0x200 : UInt64)
    | .lowerA64 => (0x400 : UInt64)
    | .lowerA32 => (0x600 : UInt64)
  let entry :=
    match kind with
    | .synchronous => (0x000 : UInt64)
    | .irq => (0x080 : UInt64)
    | .fiq => (0x100 : UInt64)
    | .serror => (0x180 : UInt64)
  group + entry

def exceptionTarget (vbar : UInt64) (kind : ExceptionKind) (source : ExceptionSource) : UInt64 :=
  vectorBase vbar + vectorOffset kind source

/-- SCTLR_ELx supplying FEAT_NMI NMI/SPINTMASK for execution at the
    current exception level/regime. -/
def nmiSctlrForCurrentEl (m : MachineState) : UInt64 :=
  if m.sys.currentEl == .el3 then m.sys.sctlrEl3
  else if m.sys.currentEl == .el2 then m.sys.sctlrEl2
  else if m.sys.currentEl == .el0 && elIsInHost m .el0 then m.sys.sctlrEl2
  else m.sys.sctlrEl1

/-- SCTLR_ELx belonging to an exception target level. -/
def sctlrForExceptionTarget (m : MachineState) (target : ExceptionLevel) : UInt64 :=
  match target with
  | .el0 => 0
  | .el1 => m.sys.sctlrEl1
  | .el2 => m.sys.sctlrEl2
  | .el3 => m.sys.sctlrEl3

/-- Whether an IRQ/FIQ targeted at `target` is masked by FEAT_NMI at the
    current execution state: requires execution at `target` and NMI=1, with
    either ALLINT=1 or (SPINTMASK=1 and PSTATE.SP=1). -/
def nmiMasksInterruptAt (m : MachineState) (target : ExceptionLevel) : Bool :=
  if target != m.sys.currentEl || target == .el0 then false
  else
    let sctlr := sctlrForExceptionTarget m target
    (sctlr &&& sctlrNmiBit) != 0 &&
      (m.sys.pstate.allint ||
        ((sctlr &&& sctlrSpintmaskBit) != 0 && m.sys.pstate.spSel))

/-- SCTLR_ELx.NMI for an interrupt target EL (EL0 has no SCTLR/NMI control). -/
def nmiEnabledForTarget (m : MachineState) (target : ExceptionLevel) : Bool :=
  target != .el0 && (sctlrForExceptionTarget m target &&& sctlrNmiBit) != 0

/-- Whether an IRQ/FIQ targeted at `target` is masked. PSTATE.I/F mask normal
    interrupts; a Superpriority interrupt bypasses PSTATE.I/F only when the
    target EL's SCTLR_ELx.NMI=1. ALLINT=1 and SPINTMASK=1&PSTATE.SP=1 mask both
    normal and Superpriority interrupts when executing at the target EL.
    SError is not controlled by ALLINT. -/
def interruptBlockedAt (m : MachineState) (kind : ExceptionKind)
    (target : ExceptionLevel) (superpriority : Bool) : Bool :=
  match kind with
  | .irq =>
      (m.sys.pstate.i && !(superpriority && nmiEnabledForTarget m target)) ||
        nmiMasksInterruptAt m target
  | .fiq =>
      (m.sys.pstate.f && !(superpriority && nmiEnabledForTarget m target)) ||
        nmiMasksInterruptAt m target
  | _ => false

/-- Whether a pending virtual IRQ has Superpriority via HCRX_EL2.VINMI and
    HCR_EL2.VI=1 (with HCR_EL2.IMO=1 and TGE=0 already required). -/
def virtualIrqSuperpriority (m : MachineState) : Bool :=
  virtualIrqPending m && hcrxVinmiEnabled m && (m.sys.hcrEl2 &&& hcrViBit) != 0

/-- Whether a pending virtual FIQ has Superpriority via HCRX_EL2.VFNMI and
    HCR_EL2.VF=1. -/
def virtualFiqSuperpriority (m : MachineState) : Bool :=
  virtualFiqPending m && hcrxVfnmiEnabled m && (m.sys.hcrEl2 &&& hcrVfBit) != 0

/-- ISR_EL1 value: pending status for IRQ/FIQ/SError, plus FEAT_NMI IS/FS
    Superpriority bits. At EL1 with HCR_EL2.IMO/FMO/AMO set, the corresponding
    fields report virtual interrupts (including GIC NMI pending state). -/
def isrEl1Value (m : MachineState) : UInt64 :=
  let el := m.sys.currentEl
  let irqVirtualView := el == .el1 && (m.sys.hcrEl2 &&& hcrImoBit) != 0
  let fiqVirtualView := el == .el1 && (m.sys.hcrEl2 &&& hcrFmoBit) != 0
  let serrVirtualView := el == .el1 && virtualSerrorRoutingEnabled m
  let serrDelegatedView :=
    (el == .el1 || el == .el2) && effectiveEnDse m
  let gicNmiPending := m.gic.pendingNmi?.isSome
  let gicVlpiNmiPending := m.gic.pendingNmiVlpi?.isSome
  let gicIrqPending := gicNmiPending || m.gic.pendingIrq?.isSome
  let virtIrqPending :=
    virtualIrqPending m ||
      ((m.sys.hcrEl2 &&& hcrImoBit) != 0 &&
        (gicIrqPending || gicVlpiNmiPending))
  let virtIrqSuper :=
    (virtualIrqPending m && hcrxVinmiEnabled m &&
        (m.sys.hcrEl2 &&& hcrViBit) != 0) ||
      gicNmiPending || gicVlpiNmiPending
  let irqPend := if irqVirtualView then virtIrqPending else gicIrqPending
  let irqSuper := if irqVirtualView then virtIrqSuper else gicNmiPending
  let gicFiqPending := m.gic.pendingFiq?.isSome
  let fiqPend := if fiqVirtualView then virtualFiqPending m else gicFiqPending
  let fiqSuper := if fiqVirtualView then virtualFiqSuperpriority m else false
  let serrPend :=
    if serrVirtualView then virtualSerrorPending m
    else if serrDelegatedView then delegatedSerrorPending m
    else m.serrorPending
  (if irqSuper then isrIsBit else 0) |||
    (if fiqSuper then isrFsBit else 0) |||
    (if serrPend then isrABit else 0) |||
    (if irqPend then isrIBit else 0) |||
    (if fiqPend then isrFBit else 0)

/-- Interrupt target routed for a physical IRQ/FIQ exception. -/
def physicalInterruptTarget (m : MachineState) (kind : ExceptionKind) : ExceptionLevel :=
  if exceptionTargetsEl3 m kind then .el3
  else if exceptionTargetsEl2 m kind then .el2
  else .el1

/-- Compute PSTATE on exception entry to `target`: mask DAIF, set TCO,
    clear BTYPE and UAO, load SSBS from SCTLR_ELx.DSSBS, set ALLINT from
    NOT SCTLR_ELx.SPINTMASK, set SP=1, and set PAN when
    SCTLR_ELx.SPAN=0 for EL1 or VHE host EL2. -/
def exceptionEntryPstate (m : MachineState) (target : ExceptionLevel)
    (saved : PState) : PState :=
  let ssbs :=
    match target with
    | .el1 => (m.sys.sctlrEl1 &&& sctlrDssbsBit) != 0
    | .el2 => (m.sys.sctlrEl2 &&& sctlrDssbsBit) != 0
    | .el3 => (m.sys.sctlrEl3 &&& sctlrDssbsBit) != 0
    | .el0 => saved.ssbs
  let pan :=
    match target with
    | .el1 => if (m.sys.sctlrEl1 &&& sctlrSpanBit) == 0 then true else saved.pan
    | .el2 =>
        if effectiveHcrE2H m && effectiveTge m &&
            (m.sys.sctlrEl2 &&& sctlrSpanBit) == 0 then true else saved.pan
    | _ => saved.pan
  let allint :=
    if target == .el0 then saved.allint
    else (sctlrForExceptionTarget m target &&& sctlrSpintmaskBit) == 0
  { saved with
      d := true, a := true, i := true, f := true, el := target,
      spSel := true, tco := true, btype := 0, pacm := false,
      exlock := (gcsExceptionEntryExlock m target),
      uao := false, ssbs := ssbs, pan := pan, allint := allint, pm := true }

/-- Take an exception directly to EL1, bypassing EL3/EL2 routing. This is
    used by virtual interrupt delivery, which always targets EL1. -/
def takeExceptionToEl1 (m : MachineState) (kind : ExceptionKind)
    (source : ExceptionSource) (esr : UInt32 := 0) (far : UInt64 := 0) : MachineState :=
  let savedPstate := PState.ofFlags m.cpu.flags m.sys.pstate
  let pstate : PState := exceptionEntryPstate m .el1 savedPstate
  let spsrPstate :=
    if m.sys.currentEl == .el1 && nvxReportsVirtualEl2 m then
      { savedPstate with virtualEl2 := true }
    else savedPstate
  let sys :=
    { m.sys with
        currentEl := .el1
        pstate := pstate
        elrEl1 := m.cpu.pc
        spsrEl1 := spsrPstate
        esrEl1 := esr
        farEl1 := far }
  let cpu := { m.cpu with pc := exceptionTarget m.sys.vbarEl1 kind source }
  { m with cpu := cpu, sys := sys }

/-- Enter the selected target exception level, saving ELR/SPSR/ESR and masking DAIF. -/
def takeException (m : MachineState) (kind : ExceptionKind) (source : ExceptionSource)
    (esr : UInt32 := 0) (far : UInt64 := 0) : MachineState :=
  let savedPstate := PState.ofFlags m.cpu.flags m.sys.pstate
  if exceptionTargetsEl3 m kind then
    let pstate : PState := exceptionEntryPstate m .el3 savedPstate
    let sys :=
      { m.sys with
          currentEl := .el3
          pstate := pstate
          elrEl3 := m.cpu.pc
          spsrEl3 := savedPstate
          esrEl3 := esr
          farEl3 := far
          security := .secure }
    let cpu := { m.cpu with pc := exceptionTarget m.sys.vbarEl3 kind source }
    { m with cpu := cpu, sys := sys }
  else if exceptionTargetsEl2 m kind then
    let pstate : PState := exceptionEntryPstate m .el2 savedPstate
    let sys :=
      { m.sys with
          currentEl := .el2
          pstate := pstate
          elrEl2 := m.cpu.pc
          spsrEl2 := savedPstate
          esrEl2 := esr
          farEl2 := far }
    let cpu := { m.cpu with pc := exceptionTarget m.sys.vbarEl2 kind source }
    { m with cpu := cpu, sys := sys }
  else
    takeExceptionToEl1 m kind source esr far

/-- Take an exception directly into EL3, saving the EL3 bank and forcing Secure state. -/
def takeExceptionToEl3 (m : MachineState) (kind : ExceptionKind)
    (source : ExceptionSource) (esr : UInt32 := 0) (far : UInt64 := 0) : MachineState :=
  let savedPstate := PState.ofFlags m.cpu.flags m.sys.pstate
  let pstate : PState := exceptionEntryPstate m .el3 savedPstate
  let sys :=
    { m.sys with
        currentEl := .el3
        pstate := pstate
        elrEl3 := m.cpu.pc
        spsrEl3 := savedPstate
        esrEl3 := esr
        farEl3 := far
        security := .secure }
  let cpu := { m.cpu with pc := exceptionTarget m.sys.vbarEl3 kind source }
  { m with cpu := cpu, sys := sys }

/-- Take an exception directly into EL2, saving the EL2 bank. -/
def takeExceptionToEl2 (m : MachineState) (kind : ExceptionKind)
    (source : ExceptionSource) (esr : UInt32 := 0) (far : UInt64 := 0) : MachineState :=
  let savedPstate := PState.ofFlags m.cpu.flags m.sys.pstate
  let pstate : PState := exceptionEntryPstate m .el2 savedPstate
  let sys :=
    { m.sys with
        currentEl := .el2
        pstate := pstate
        elrEl2 := m.cpu.pc
        spsrEl2 := savedPstate
        esrEl2 := esr
        farEl2 := far }
  let cpu := { m.cpu with pc := exceptionTarget m.sys.vbarEl2 kind source }
  { m with cpu := cpu, sys := sys }

/-- Route a synchronous exception to an explicit target EL, choosing the
    current-SP vector when the target is the current EL and lower-A64 otherwise. -/
def takeExplicitSynchronous (m : MachineState) (target : ExceptionLevel)
    (esr : UInt32) : MachineState :=
  let p := m.sys.pstate
  let sameElSource : ExceptionSource :=
    if p.el == .el0 then .lowerA64
    else if p.spSel then .currentSPx else .currentSP0
  let source : ExceptionSource :=
    if m.sys.currentEl == target then sameElSource else .lowerA64
  match target with
  | .el3 => takeExceptionToEl3 m .synchronous source esr
  | .el2 => takeExceptionToEl2 m .synchronous source esr
  | .el1 => takeException m .synchronous source esr
  | .el0 => m

/-- AArch64_Undefined: undefined instruction routed at the current EL (EL0
    routes to EL2 when TGE=1, otherwise EL1). -/
def raiseUndefinedInstruction (m : MachineState) : MachineState :=
  let target : ExceptionLevel :=
    if m.sys.currentEl == .el3 then .el3
    else if m.sys.currentEl == .el2 then .el2
    else if m.sys.currentEl == .el0 && effectiveTge m then .el2
    else .el1
  takeExplicitSynchronous m target esrForUndefinedInstruction

/-- Target EL for a GCS Data Check or GCSSTR trap from the current EL. -/
def gcsExceptionTargetEl (m : MachineState) : ExceptionLevel :=
  if m.sys.currentEl == .el0 then
    if effectiveTge m then .el2 else .el1
  else m.sys.currentEl

/-- Enter a GCSFail exception at the given target EL. -/
def takeGcsFailTo (m : MachineState) (target : ExceptionLevel)
    (esr : UInt32) : MachineState :=
  takeExplicitSynchronous m target esr

/-- Take a GCS Data Check exception (EC=0x2D, EXTYPE=0). -/
def takeGcsDataCheck (m : MachineState) (it : UInt32) (rn : Reg) : MachineState :=
  takeGcsFailTo m (gcsExceptionTargetEl m) (esrForGcsDataCheck it rn.val.toUInt32)

/-- Take a GCSSTR/GCSSTTR trap exception (EC=0x2D, EXTYPE=2). -/
def takeGcsStrTrap (m : MachineState) (target : ExceptionLevel)
    (rn rt : Reg) : MachineState :=
  takeGcsFailTo m target (esrForGcsStrtrap rn rt)

/-- Take an EXLOCK exception (EC=0x2D, EXTYPE=1) at the current EL. -/
def takeGcsExlockException (m : MachineState) : MachineState :=
  takeGcsFailTo m m.sys.currentEl esrForGcsExlock

/-- ESR value for a Branch Target exception: EC=0x0D, IL=1, ISS=btype. -/
def esrForBranchTarget (btype : UInt32) : UInt32 :=
  esrForBranchTargetBase ||| (btype &&& (3 : UInt32))

/-- Target EL for a Branch Target exception: EL2/EL3 to same EL, EL0 TGE
    to EL2, otherwise EL1. -/
def branchTargetExceptionTarget (m : MachineState) : ExceptionLevel :=
  let el := m.sys.currentEl
  if el == .el3 then .el3
  else if el == .el2 then .el2
  else if el == .el0 && effectiveTge m then .el2
  else .el1

def takeBranchTargetException (m : MachineState) : MachineState :=
  takeExplicitSynchronous m (branchTargetExceptionTarget m)
    (esrForBranchTarget m.sys.pstate.btype)

/-- Take a PACFail exception (EC=0x1C) targeting the current EL, with EL0
    routing to EL2 when HCR_EL2.E2H&TGE is set, otherwise EL1. -/
def pacFailException (m : MachineState) (syndrome : UInt32) : MachineState :=
  let esr := esrForPacFail syndrome
  let el := m.sys.currentEl
  if el == .el0 then
    if effectiveHcrE2H m && effectiveTge m then
      takeExceptionToEl2 m .synchronous .lowerA64 esr
    else
      takeExceptionToEl1 m .synchronous .lowerA64 esr
  else
    let source : ExceptionSource :=
      if m.sys.pstate.el == .el0 then .lowerA64
      else if m.sys.pstate.spSel then .currentSPx else .currentSP0
    if el == .el1 then
      takeExceptionToEl1 m .synchronous source esr
    else if el == .el2 then
      takeExceptionToEl2 m .synchronous source esr
    else
      takeExceptionToEl3 m .synchronous source esr

/-- Debug exception ESR builder. Events are encoded in EC bits [29:27]:
    HWBP=0, HWSS=1, HWWP=2, BRK=6; bit 26 selects same-EL vs lower-EL. -/
def esrForDebugEvent (event : Nat) (sameEl : Bool) : UInt32 :=
  (0xC0000000 : UInt32) ||| (UInt32.ofNat event <<< 27) |||
    (if sameEl then (0x04000000 : UInt32) else 0)

def dbgDebugRoutesToEl2 (m : MachineState) : Bool :=
  (m.sys.currentEl == .el0 || m.sys.currentEl == .el1) &&
    (m.sys.mdcrEl2 &&& mdcrTdeBit) != 0

def dbgSameEl (m : MachineState) : Bool :=
  if m.sys.currentEl == .el0 then false
  else if m.sys.currentEl == .el1 && dbgDebugRoutesToEl2 m then false
  else true

def esrForHwBreakpoint (sameEl : Bool) : UInt32 :=
  esrForDebugEvent 0 sameEl

def esrForSoftwareStep (sameEl : Bool) : UInt32 :=
  esrForDebugEvent 1 sameEl

def esrForWatchpoint (sameEl isWrite : Bool) : UInt32 :=
  esrForDebugEvent 2 sameEl ||| (if isWrite then (0x40 : UInt32) else 0)

def esrForBrk (imm16 : UInt32) : UInt32 :=
  (0xF0000000 : UInt32) ||| (imm16 &&& 0xFFFF)

/-- Enter a debug exception through the synchronous vector, clearing
    MDSCR_EL1.SS so the debug handler is not recursively stepped. -/
def takeDebugException (m : MachineState) (esr : UInt32)
    (far : UInt64 := 0) : MachineState :=
  let m' := { m with sys := { m.sys with
    mdscrEl1 := m.sys.mdscrEl1 &&& ~~~dbgMdscrSsBit } }
  let source : ExceptionSource :=
    match m'.sys.pstate.el with
    | .el0 => .lowerA64
    | _ => if m'.sys.pstate.spSel then .currentSPx else .currentSP0
  if dbgDebugRoutesToEl2 m' then
    takeExceptionToEl2 m' .synchronous .lowerA64 esr far
  else
    takeException m' .synchronous source esr far

/-- Enter the target selected by SyncExternalAbortTarget with a synchronous
    external abort, bypassing generic exception kind routing. The source group
    is derived from whether the target EL equals the current EL. -/
def takeSynchronousExternalAbort (m : MachineState)
    (esr : UInt32 := 0) (far : UInt64 := 0) : MachineState :=
  let target := syncExternalAbortTarget m
  let source : ExceptionSource :=
    if target == m.sys.currentEl then
      match m.sys.pstate.el with
      | .el0 => .lowerA64
      | _ => if m.sys.pstate.spSel then .currentSPx else .currentSP0
    else .lowerA64
  match target with
  | .el3 =>
      let kind : ExceptionKind :=
        if (m.sys.scrEl3 &&& scrEaseBit) != 0 then .serror else .synchronous
      takeExceptionToEl3 m kind source esr far
  | .el2 => takeExceptionToEl2 m .synchronous source esr far
  | .el1 => takeException m .synchronous source esr far
  | .el0 => m

/-- Return from exception: restore PC, PSTATE/NZCV/EL from EL3/EL2/EL1 banked state. -/
def currentElElr (m : MachineState) : UInt64 :=
  if m.sys.currentEl == .el3 then m.sys.elrEl3
  else if m.sys.currentEl == .el2 then m.sys.elrEl2
  else m.sys.elrEl1

private def eretPstate (m : MachineState) (spsr : PState) : PState :=
  { spsr with
      pacm := if isPacmEnabledAt m spsr.el then spsr.pacm else false }

def eretWithTarget (m : MachineState) (target : UInt64) : MachineState :=
  if m.sys.currentEl == .el3 then
    let spsr := m.sys.spsrEl3
    let pstate := eretPstate m spsr
    let cpu := { m.cpu with pc := target, flags := spsr.toFlags }
    let security :=
      if pstate.el == .el3 then .secure else m.sys.lowerSecurity
    let sys := { m.sys with currentEl := pstate.el, pstate := pstate, security := security }
    { m with cpu := cpu, sys := sys }
  else if m.sys.currentEl == .el2 then
    let spsr := m.sys.spsrEl2
    let pstate := eretPstate m spsr
    let cpu := { m.cpu with pc := target, flags := spsr.toFlags }
    let sys := { m.sys with currentEl := pstate.el, pstate := pstate }
    { m with cpu := cpu, sys := sys }
  else
    let spsr := m.sys.spsrEl1
    let pstate := eretPstate m spsr
    let cpu := { m.cpu with pc := target, flags := spsr.toFlags }
    let sys := { m.sys with currentEl := pstate.el, pstate := pstate }
    { m with cpu := cpu, sys := sys }

def eret (m : MachineState) : MachineState :=
  eretWithTarget m (currentElElr m)

def eretFgtTrapsToEl2 (m : MachineState) : Bool :=
  m.sys.currentEl == .el1 && fgtActive m && hfgitrBit m 51

def eretSystem (m : MachineState) : MachineState :=
  if eretFgtTrapsToEl2 m then
    takeExceptionToEl2 m .synchronous .lowerA64 esrForEretTrap
  else if eretTrapsToEl2 m then
    takeExceptionToEl2 m .synchronous .lowerA64 esrForEretTrap
  else eret m

/-- ERETAA/ERETAB: FGT/ERET traps take precedence, then PACTrap, then the
    authenticated ELR target is restored as the exception-return PC. -/
def eretPacSystem (m : MachineState) (keyB : Bool) : MachineState :=
  if eretFgtTrapsToEl2 m then
    takeExceptionToEl2 m .synchronous .lowerA64 esrForEretTrap
  else if eretTrapsToEl2 m then
    takeExceptionToEl2 m .synchronous .lowerA64 esrForEretTrap
  else
    match pauthBranchTrapTarget? m keyB with
    | some target =>
        if target == .el3 then
          takeExceptionToEl3 m .synchronous .lowerA64 esrForPacTrap
        else if target == .el2 then
          takeExceptionToEl2 m .synchronous .lowerA64 esrForPacTrap
        else m
    | none =>
        let k : PauthKeyKind := if keyB then .ib else .ia
        let elr := currentElElr m
        let sp := m.cpu.getReg (x 31) true
        if !pauthKeyEnabledAt m k then eretWithTarget m elr
        else
          let res := pauthAuthPointerMode m.cpu.pauth.mode false
            elr sp (m.cpu.pauth.keyHi k) (m.cpu.pauth.keyLo k) k.keyNumber
          if res.failed && m.cpu.pauth.mode.fpacCombine then
            pacFailException m (pauthFailSyndrome false k.keyNumber)
          else eretWithTarget m res.value

/-- Source group used by an SVC from the current exception level. -/
def svcSource (p : PState) : ExceptionSource :=
  match p.el with
  | .el0 => .lowerA64
  | _ => if p.spSel then .currentSPx else .currentSP0

/-- Deliver a latched asynchronous physical SError when unmasked by
    PSTATE.A, routing through SCR_EL3.EA and HCR_EL2.AMO/TGE precedence via
    `takeException`, and clearing the pending latch on delivery. -/
def deliverPendingPhysicalSerror (m : MachineState) : MachineState :=
  if !m.serrorPending then m
  else if m.sys.pstate.a &&
      !(m.sys.currentEl == .el3 && (m.sys.scrEl3 &&& scrNmeaBit) != 0) then
    if (m.sys.scrEl3 &&& scrTmeaBit) != 0 && m.sys.currentEl != .el3 then
      let routeEl2 :=
        (m.sys.currentEl == .el0 || m.sys.currentEl == .el1) &&
          physicalInterruptTarget m .serror == .el2
      let target : ExceptionLevel := if routeEl2 then .el2 else .el3
      let m' := clearAsyncSerrorPending m
      match target with
      | .el2 => takeExceptionToEl2 m' .serror .lowerA64
      | .el3 => takeExceptionToEl3 m' .serror .lowerA64
      | _ => m'
    else m
  else
    let target := physicalInterruptTarget m .serror
    let source : ExceptionSource :=
      if m.sys.currentEl == .el0 || target != m.sys.currentEl then .lowerA64
      else if m.sys.pstate.spSel then .currentSPx else .currentSP0
    let m' := clearAsyncSerrorPending m
    takeException m' .serror source

/-- Deliver a pending delegated SError (SCR_EL3.[EnDSE,DSE]) to the target
    selected by AArch64_DelegatedSErrorTarget, clearing SCR_EL3.DSE. -/
def deliverPendingDelegatedSerror (m : MachineState) : MachineState :=
  if !delegatedSerrorPending m then m
  else
    match delegatedSerrorTargetOf m with
    | .masked => m
    | .toEl2 =>
        let m' := clearDelegatedSerrorPending m
        let source : ExceptionSource :=
          if m.sys.currentEl == .el2 then svcSource m.sys.pstate
          else .lowerA64
        let esr :=
          (m.sys.fgt2.vsesrEl3 &&& vsesrSyndromeMask).toUInt32
        takeExceptionToEl2 m' .serror source esr
    | .toEl1 =>
        let m' := clearDelegatedSerrorPending m
        let esr :=
          (m.sys.fgt2.vsesrEl3 &&& vsesrSyndromeMask).toUInt32
        takeExceptionToEl1 m' .serror (svcSource m.sys.pstate) esr


/-- ESR value for an AArch64 SVC exception: EC=0x15, IL=1, ISS=imm16. -/
def esrForSvc (imm : UInt32) : UInt32 :=
  (0x56000000 : UInt32) ||| (imm &&& 0xFFFF)

/-- ESR value for an AArch64 HVC exception: EC=0x16, IL=1, ISS=imm16. -/
def esrForHvc (imm : UInt32) : UInt32 :=
  (0x5A000000 : UInt32) ||| (imm &&& 0xFFFF)

/-- ESR value for an AArch64 SMC exception: EC=0x17, IL=1, ISS=imm16. -/
def esrForSmc (imm : UInt32) : UInt32 :=
  (0x5E000000 : UInt32) ||| (imm &&& 0xFFFF)

/-- SME access-trap reasons (SMEExceptionType encoding in ISS[2:0]). -/
inductive SmeAccessTrapType where
  | accessTrap | streaming | notStreaming | inactiveZA | inaccessibleZT0
deriving DecidableEq, Repr, Inhabited

/-- Kinds of synchronous access trap produced by SVE/SME/FP checks. -/
inductive AccessTrapKind where
  | fpAccess
  | sveAccess
  | sme (etype : SmeAccessTrapType)
  | undefinedInstruction
  | pacTrap
  | otherInstr (iss : UInt32)
  | systemRegisterTrap (esr : UInt32)
deriving DecidableEq, Repr, Inhabited

/-- An access trap plus the architectural target EL passed to the trap helper. -/
structure AccessTrap where
  kind : AccessTrapKind
  target : ExceptionLevel
deriving DecidableEq, Repr, Inhabited

def smeTrapIss : SmeAccessTrapType → UInt32
  | .accessTrap => 0
  | .streaming => 1
  | .notStreaming => 2
  | .inactiveZA => 3
  | .inaccessibleZT0 => 4

/-- ESR value for an SME access trap: EC=0x1D, IL=1, ISS[2:0]=trap type. -/
def esrForSmeAccessTrap (etype : SmeAccessTrapType) : UInt32 :=
  (0x76000000 : UInt32) ||| smeTrapIss etype

/-- ESR value for an SVE access trap: EC=0x19, IL=1. -/
def esrForSveAccessTrap : UInt32 := 0x66000000

/-- ESR value for an AdvSIMD/FP access trap: EC=0x07, IL=1. -/
def esrForFpAccessTrap : UInt32 := 0x1E000000

def cpacrCheckedAt (m : MachineState) (el : ExceptionLevel) : Bool :=
  (el == .el0 || el == .el1) && !(el == .el0 && elIsInHost m .el0)

def cptrCheckedAt (el : ExceptionLevel) : Bool :=
  el == .el0 || el == .el1 || el == .el2

def firstAccessTrap (a b : Option AccessTrap) : Option AccessTrap :=
  match a with
  | some t => some t
  | none => b

/-- CheckSMEEnabled: CPACR_EL1/CPTR_EL2 SMEN and FPEN availability. -/
def checkSmeEnabledTarget (m : MachineState) : Option AccessTrap :=
  let el := m.sys.currentEl
  if cpacrCheckedAt m el && cpacrEl1SmenDisabledAt m el then
    some { kind := .sme .accessTrap, target := .el1 }
  else if cpacrCheckedAt m el && cpacrEl1FpDisabledAt m el then
    some { kind := .fpAccess, target := .el1 }
  else if cptrCheckedAt el && cptrEl2SmenDisabledAt m el then
    some { kind := .sme .accessTrap, target := .el2 }
  else if cptrCheckedAt el && cptrEl2FpDisabledAt m el then
    some { kind := .fpAccess, target := .el2 }
  else if (m.sys.cptrEl3 &&& cptrEl3EsmBit) == 0 then
    some { kind := .sme .accessTrap, target := .el3 }
  else if (m.sys.cptrEl3 &&& cptrEl3TfpBit) != 0 then
    some { kind := .fpAccess, target := .el3 }
  else none

/-- CheckOriginalSVEEnabled: CPACR_EL1/CPTR_EL2 ZEN and FPEN availability. -/
def checkOriginalSveEnabledTarget (m : MachineState) : Option AccessTrap :=
  let el := m.sys.currentEl
  if cpacrCheckedAt m el && cpacrEl1ZenDisabledAt m el then
    some { kind := .sveAccess, target := .el1 }
  else if cpacrCheckedAt m el && cpacrEl1FpDisabledAt m el then
    some { kind := .fpAccess, target := .el1 }
  else if cptrCheckedAt el && cptrEl2ZenDisabledAt m el then
    some { kind := .sveAccess, target := .el2 }
  else if cptrCheckedAt el && cptrEl2FpDisabledAt m el then
    some { kind := .fpAccess, target := .el2 }
  else if (m.sys.cptrEl3 &&& cptrEl3EzBit) == 0 then
    some { kind := .sveAccess, target := .el3 }
  else if (m.sys.cptrEl3 &&& cptrEl3TfpBit) != 0 then
    some { kind := .fpAccess, target := .el3 }
  else none

/-- CheckSVEEnabled: streaming uses SME checks, non-streaming uses SVE checks. -/
def checkSveEnabledTarget (m : MachineState) : Option AccessTrap :=
  if m.cpu.sme.sm then checkSmeEnabledTarget m
  else checkOriginalSveEnabledTarget m

/-- CheckStreamingSVEEnabled: SME enabled and PSTATE.SM=1. -/
def checkStreamingSveEnabledTarget (m : MachineState) : Option AccessTrap :=
  match checkSmeEnabledTarget m with
  | some t => some t
  | none =>
      if !m.cpu.sme.sm then
        some { kind := .sme .notStreaming, target := m.sys.currentEl }
      else none

/-- CheckStreamingSVEAndZAEnabled: streaming SVE and PSTATE.ZA=1. -/
def checkStreamingSveAndZaEnabledTarget (m : MachineState) : Option AccessTrap :=
  match checkStreamingSveEnabledTarget m with
  | some t => some t
  | none =>
      if !m.cpu.sme.zaActive then
        some { kind := .sme .inactiveZA, target := m.sys.currentEl }
      else none

/-- CheckSMEAndZAEnabled: SME enabled and PSTATE.ZA=1. -/
def checkSmeAndZaEnabledTarget (m : MachineState) : Option AccessTrap :=
  match checkSmeEnabledTarget m with
  | some t => some t
  | none =>
      if !m.cpu.sme.zaActive then
        some { kind := .sme .inactiveZA, target := m.sys.currentEl }
      else none

/-- CheckFPEnabled: CPACR_EL1/CPTR_EL2/CPTR_EL3 FP access controls. -/
def checkFpEnabledTarget (m : MachineState) : Option AccessTrap :=
  let el := m.sys.currentEl
  if cpacrCheckedAt m el && cpacrEl1FpDisabledAt m el then
    some { kind := .fpAccess, target := .el1 }
  else if cptrCheckedAt el && cptrEl2FpDisabledAt m el then
    some { kind := .fpAccess, target := .el2 }
  else if (m.sys.cptrEl3 &&& cptrEl3TfpBit) != 0 then
    some { kind := .fpAccess, target := .el3 }
  else none

/-- CheckFPMREnabled: indirect FPMR accesses are undefined when SCTLR_ELx/
    HCRX_EL2/SCR_EL3.EnFPM are disabled at the current execution regime. -/
def checkFpmrEnabledTarget (m : MachineState) : Option AccessTrap :=
  let el := m.sys.currentEl
  let inHost0 := elIsInHost m .el0
  let target : ExceptionLevel :=
    if el == .el3 then .el3 else if el == .el2 then .el2 else .el1
  let undef : AccessTrap := { kind := .undefinedInstruction, target := target }
  if el == .el0 && !inHost0 &&
      (m.sys.sctlrEl1 &&& sctlrEnfpmBit) == 0 then
    some undef
  else if el == .el0 && inHost0 &&
      (m.sys.sctlrEl2 &&& sctlrEnfpmBit) == 0 then
    some undef
  else if (el == .el0 || el == .el1) && !(el == .el0 && inHost0) &&
      (!isHcrxEl2Enabled m || (m.sys.hcrxEl2 &&& hcrxEnfpmBit) == 0) then
    some undef
  else if el != .el3 && (m.sys.scrEl3 &&& scrEnfpmBit) == 0 then
    some undef
  else none

/-- CheckSMEZT0Enabled: ZA active and SMCR_EL1/2/3.EZT0 availability. -/
def checkSmeZt0EnabledTarget (m : MachineState) : Option AccessTrap :=
  let el := m.sys.currentEl
  if !m.cpu.sme.zaActive then
    some { kind := .sme .inactiveZA, target := m.sys.currentEl }
  else if cpacrCheckedAt m el && (m.sys.smcrEl1 &&& smcrEzt0Bit) == 0 then
    some { kind := .sme .inaccessibleZT0, target := .el1 }
  else if cptrCheckedAt el && (m.sys.smcrEl2 &&& smcrEzt0Bit) == 0 then
    some { kind := .sme .inaccessibleZT0, target := .el2 }
  else if (m.sys.smcrEl3 &&& smcrEzt0Bit) == 0 then
    some { kind := .sme .inaccessibleZT0, target := .el3 }
  else none

/-- SMCR_ELx.LEN field value (LEN+1 units of 128 bits). -/
def smcrLenField (v : UInt64) : Nat := (v &&& smcrLenMask).toNat

/-- Effective SMCR_ELx.LEN for CurrentSVL according to exception level and
    VHE host state: EL0/EL1 non-host min-constrain EL1, EL2 and EL3; EL2 or
    host EL0 min-constrain EL2 and EL3; EL3 uses SMCR_EL3 only. -/
def effectiveSmcrLen (m : MachineState) : Nat :=
  let el := m.sys.currentEl
  let l1 := smcrLenField m.sys.smcrEl1
  let l2 := smcrLenField m.sys.smcrEl2
  let l3 := smcrLenField m.sys.smcrEl3
  if el == .el3 then l3
  else if el == .el2 || (el == .el0 && elIsInHost m .el0) then min l2 l3
  else min l1 (min l2 l3)

/-- Current streaming vector length bounded by the implemented/base VL. -/
def effectiveStreamingVl (m : MachineState) : Nat :=
  min m.cpu.sve.vl ((effectiveSmcrLen m + 1) * 128)

/-- ZCR_EL1.LEN field value (LEN+1 units of 128 bits). -/
def zcrLenField (v : UInt64) : Nat := (v &&& smcrLenMask).toNat

/-- Effective non-streaming SVE vector length. ZCR_EL1 constrains EL0/EL1
    non-host execution; EL2/EL3 and VHE host EL0 use their own regime. -/
def effectiveNonStreamingVl (m : MachineState) : Nat :=
  let el := m.sys.currentEl
  let zcr :=
    if el == .el3 then m.zcrEl3
    else if el == .el2 || (el == .el0 && elIsInHost m .el0) then m.zcrEl2
    else m.sys.zcrEl1
  min m.cpu.sve.vl ((zcrLenField zcr + 1) * 128)

/-- IsFullA64Enabled: SMCR_EL1/EL2/EL3.FA64 availability per EL. -/
def isFullA64Enabled (m : MachineState) : Bool :=
  let el := m.sys.currentEl
  let check1 :=
    (el == .el0 || el == .el1) && !(el == .el0 && elIsInHost m .el0)
  let check2 := el == .el0 || el == .el1 || el == .el2
  if check1 && (m.sys.smcrEl1 &&& smcrFa64Bit) == 0 then false
  else if check2 && (m.sys.smcrEl2 &&& smcrFa64Bit) == 0 then false
  else if (m.sys.smcrEl3 &&& smcrFa64Bit) == 0 then false
  else true

/-- CheckNonStreamingSVEEnabled: CheckSVEEnabled plus FA64 streaming check. -/
def checkNonStreamingSveEnabledTarget (m : MachineState) : Option AccessTrap :=
  match checkSveEnabledTarget m with
  | some t => some t
  | none =>
      if m.cpu.sme.sm && !isFullA64Enabled m then
        some { kind := .sme .streaming, target := m.sys.currentEl }
      else none

/-- FA64 streaming restriction for full-A64 SIMD/NEON instructions. -/
def checkFa64StreamingTarget (m : MachineState) : Option AccessTrap :=
  if m.cpu.sme.sm && !isFullA64Enabled m then
    some { kind := .sme .streaming, target := m.sys.currentEl }
  else none

/-- Take an access trap, implementing the SME/SVE/FP route-to-EL2 rules and
    exception-bank selection. -/
def takeAccessTrap (m : MachineState) (trap : AccessTrap) : MachineState :=
  let target0 := if trap.target == .el0 then .el1 else trap.target
  let routeToEl2 : Bool :=
    match trap.kind with
    | .sme _ =>
        m.sys.currentEl == .el0 && target0 == .el1 && effectiveTge m
    | .sveAccess => target0 == .el1 && effectiveTge m
    | .fpAccess => target0 == .el1 && effectiveTge m
    | .undefinedInstruction => false
    | .pacTrap => false
    | .otherInstr _ => false
    | .systemRegisterTrap _ => false
  let target := if routeToEl2 then .el2 else target0
  let esr :=
    match trap.kind with
    | .sme etype => esrForSmeAccessTrap etype
    | .sveAccess => esrForSveAccessTrap
    | .fpAccess =>
        if routeToEl2 then (0 : UInt32) else esrForFpAccessTrap
    | .undefinedInstruction => esrForUndefinedInstruction
    | .pacTrap => esrForPacTrap
    | .otherInstr iss => otherInstrTrapEsrBase ||| (iss &&& 0x1FFFFFF)
    | .systemRegisterTrap esr => esr
  let source :=
    if m.sys.currentEl == target then svcSource m.sys.pstate else .lowerA64
  match target with
  | .el3 => takeExceptionToEl3 m .synchronous source esr
  | .el2 => takeExceptionToEl2 m .synchronous source esr
  | .el1 => takeException m .synchronous source esr
  | .el0 => m

def ls64AccessTrap? (m : MachineState) (kind : Nat) : Option AccessTrap :=
  match ls64TrapTarget? m kind with
  | some target =>
      let iss : UInt32 :=
        if kind == 0 then 2 else if kind == 1 then 0 else 1
      some { kind := .otherInstr iss, target := target }
  | none => none

/-- Architectural privilege/access class of a modeled system register. -/
inductive SysRegClass where
  | el0 | el0Timer | el1 | el2 | el3
deriving DecidableEq, Repr, Inhabited

def sysRegClassAux : SysRegId → SysRegClass
  | .tpidrEl0 | .tpidr2El0 | .tpidrroEl0 | .scxtnumEl0 | .nzcv | .daif
  | .fpcr | .fpsr
  | .svcr | .fpmr | .tco | .dit | .ssbs | .porEl0
  | .mdccsrEl0 | .dbgdtrEl0 | .dbgdtrrxEl0 | .dbgdtrtxEl0
  | .pmcrEl0 | .pmcntensetEl0 | .pmcntenclrEl0 | .pmovsclrEl0 | .pmovssetEl0
  | .pmswincEl0 | .pmselrEl0 | .pmceid0El0 | .pmceid1El0 | .pmccntrEl0
  | .pmccfiltrEl0 | .pmuserenrEl0 | .pmzrEl0
  | .pmicntrEl0 | .pmicfiltrEl0
  | .spmcrEl0 | .spmcntensetEl0 | .spmcntenclrEl0 | .spmovsclrEl0
  | .spmovssetEl0 | .spmselrEl0 | .spmzrEl0 | .spmSpec .evcntr _ | .spmSpec .evtyper _
  | .spmSpec .evfiltr _ | .spmSpec .evfilt2r _
  | .pmevcntr _ | .pmevtyper _ | .pmxevcntrEl0 | .pmxevtyperEl0
  | .amcrEl0 | .amcfgrEl0 | .amcgcrEl0 | .amuserenrEl0
  | .amcntenclr0El0 | .amcntenset0El0 | .amcntenclr1El0 | .amcntenset1El0
  | .amevcntr0 _ | .amevtyper0 _ | .amevcntr1 _ | .amevtyper1 _
  | .amcg1idrEl0 => .el0
  | .cntpctEl0 | .cntpctssEl0 | .cntpCvalEl0 | .cntpCtlEl0 | .cntpTvalEl0
  | .cntvctEl0 | .cntvctssEl0 | .cntvCvalEl0 | .cntvCtlEl0 | .cntvTvalEl0 | .cntfrqEl0 => .el0Timer
  | .dczidEl0 | .ctrEl0 | .rndr | .rndrrs | .dlrEl0 | .dspsrEl0 => .el0
  | .gmidEl1 | .parEl1 | .rmrEl1 | .rvbarEl1 => .el1
  | .midrEl1 | .mpidrEl1 | .spsel
  | .idAa64Pfr0El1 | .idAa64Mmfr0El1 | .idAa64Isar0El1 | .idAa64Mmfr3El1
  | .idAa64Pfr1El1 | .idAa64Dfr0El1 | .idAa64Dfr1El1 | .idAa64Dfr2El1 | .idAa64Isar1El1 | .idAa64Isar2El1
  | .idAa64Pfr2El1 | .idAa64Isar3El1 | .idAa64Mmfr4El1
  | .idAa64Mmfr1El1 | .idAa64Mmfr2El1 | .idAa64Zfr0El1 | .idAa64Smfr0El1
  | .idAa64Afr0El1 | .idAa64Afr1El1 | .idAfr0El1 | .idAa64Fpfr0El1
  | .mvfr0El1 | .mvfr1El1 | .mvfr2El1
  | .idPfr1El1
  | .idPfr2El1
  | .idDfr0El1
  | .idDfr1El1
  | .idMmfr0El1
  | .idMmfr1El1
  | .idMmfr2El1
  | .idMmfr3El1
  | .idMmfr4El1
  | .idMmfr5El1
  | .idIsar0El1
  | .idIsar1El1
  | .idIsar2El1
  | .idIsar3El1
  | .idIsar4El1
  | .idIsar5El1
  | .idIsar6El1
  | .revidrEl1 | .aidrEl1 | .smidrEl1
  | .idPfr0El1 | .impDefCrn11El1 | .impDefCrn15El1
  | .lorSaEl1 | .lorEaEl1 | .lorNEl1 | .lorCEl1 | .lorIdEl1
  | .errIdrEl1 | .errSelrEl1 | .erxFrEl1 | .erxCtlrEl1 | .erxStatusEl1
  | .erxAddrEl1 | .erxMisc0El1 | .erxMisc1El1 | .erxMisc2El1 | .erxMisc3El1
  | .erxPfGfEl1 | .erxPfGctlEl1 | .erxPfGcdnEl1
  | .spmaccessrEl1 | .spmiidrEl1 | .spmdevarchEl1 | .spmdevaffEl1 | .spmcfgrEl1
  | .spmintensetEl1 | .spmintenclrEl1 | .spmscrEl1 | .spmSpec .cgcr _
  | .pmbmarEl1 | .pmsdsfrEl1 | .disrEl1
  | .cntpsCtlEl1 | .cntpsCvalEl1 | .cntpsTvalEl1
  | .mpambwIdrEl1 | .mpambw0El1 | .mpambw1El1 | .mpambwSmEl1
  | .ccsidrEl1 | .clidrEl1 | .ccsidr2El1 | .csselrEl1 => .el1
  | .actlrEl1 | .ttbr0El1 | .ttbr1El1 | .sctlrEl1 | .sctlr2El1 | .tcrEl1 | .mairEl1 | .cpacrEl1 | .smcrEl1 | .smpriEl1
  | .tcr2El1 | .pirEl1 | .pire0El1 | .porEl1 | .s2porEl1
  | .vbarEl1 | .elrEl1 | .spsrEl1 | .esrEl1 | .farEl1
  | .contextidrEl1 | .afsr0El1 | .afsr1El1 | .amairEl1 | .zcrEl1 | .tfsrEl1 | .scxtnumEl1
  | .pan | .uao | .allint
  | .tfsre0El1 | .accdataEl1
  | .gcscre0El1 | .gcscrEl1 | .gcsprEl0 | .gcsprEl1
  | .gcrEl1 | .rgsrEl1
  | .apiaKeyLoEl1 | .apiaKeyHiEl1 | .apibKeyLoEl1 | .apibKeyHiEl1
  | .apdaKeyLoEl1 | .apdaKeyHiEl1 | .apdbKeyLoEl1 | .apdbKeyHiEl1
  | .apgaKeyLoEl1 | .apgaKeyHiEl1
  | .iccIar1El1 | .iccEoir1El1 | .iccPmrEl1 | .iccSreEl1
  | .iccIgrpen1El1 | .iccBpr1El1 | .iccCtlrEl1 | .iccRprEl1
  | .iccHppir1El1 | .iccDirEl1 | .iccNmiar1El1 | .isrEl1 | .tpidrEl1 | .cntkctlEl1 | .spEl1 | .spEl0 | .currentEl
  | .iccIar0El1 | .iccEoir0El1 | .iccHppir0El1 | .iccBpr0El1 | .iccIgrpen0El1
  | .mpuirEl1 | .prenrEl1 | .prselrEl1 | .prbarEl1 | .prlarEl1
  | .trcSeqrstevr | .trcSeqstr
  | .trcPrgctlr | .trcStatr | .trcConfigr | .trcEventctl0r | .trcEventctl1r | .trcStallctlr | .trcTsctlr | .trcSyncpr | .trcCcctlr | .trcBbctlr | .trcTraceidr | .trcVictlr | .trcIdr0 | .trcIdr1 | .trcIdr2 | .trcIdr3 | .trcIdr4 | .trcIdr5 | .trcIdr6 | .trcIdr7 | .trcIdr8 | .trcIdr9 | .trcIdr10 | .trcIdr11 | .trcIdr12 | .trcIdr13
  | .iccAp0r0El1 | .iccAp0r1El1 | .iccAp0r2El1 | .iccAp0r3El1
  | .iccAp1r0El1 | .iccAp1r1El1 | .iccAp1r2El1 | .iccAp1r3El1
  | .iccSgi0rEl1 | .iccSgi1rEl1 | .iccAsgi1rEl1
  | .pmintensetEl1 | .pmintenclrEl1 | .pmmirEl1
  | .mdscrEl1 | .mdccintEl1 | .osdtrrxEl1 | .osdtrtxEl1 | .oseccrEl1
  | .trfcrEl1 | .trcitecrEl1 | .trblimitrEl1 | .trbbaserEl1 | .trbptrEl1 | .trbtrgEl1
  | .trbmarEl1 | .trbidrEl1 | .trbsrEl1 | .trbmpamEl1 | .mair2El1 | .amair2El1
  | .mdrarEl1 | .dbgclaimsetEl1 | .dbgclaimclrEl1 | .dbgauthstatusEl1
  | .oslarEl1 | .oslsrEl1 | .osdlrEl1 | .dbgprcrEl1
  | .dbgbvr _ | .dbgbcr _ | .dbgwvr _ | .dbgwcr _
  | .pfarEl1 | .erxgsrEl1 | .rcwSmaskEl1 | .rcwMaskEl1 | .cpacrmaskEl1 | .sctlrMaskEl1 | .sctlr2MaskEl1 | .tcrMaskEl1 | .tcr2MaskEl1 | .cpacrAliasEl1 | .sctlrAliasEl1 | .sctlr2AliasEl1 | .tcrAliasEl1 | .tcr2AliasEl1 | .actlrMaskEl1 | .actlrAliasEl1 | .pmecrEl1 | .pmiarEl1 | .pmuacrEl1 | .mdselrEl1 | .mdstepopEl1 | .mpamidrEl1 | .mpam0El1 | .mpam1El1 | .mpamSmEl1 | .brbcrEl1 | .brbfcrEl1 | .brbidr0El1 | .brbtsEl1 | .brbInj _ | .brbRec _ _ | .pmscrEl1 | .pmblimitrEl1 | .pmbptrEl1 | .pmbsrEl1 | .pmbidrEl1 | .pmsidrEl1 | .pmsicrEl1 | .pmsirrEl1 | .pmsfcrEl1 | .pmsevfrEl1 | .pmslatfrEl1 | .pmsnevfrEl1 | .pmccntsvrEl1 | .pmevcntsvr _ | .pmicntsvrEl1 | .pmsscrEl1 => .el1
  | .tcr2El12 | .pirEl12 | .pire0El12 | .porEl12
  | .ttbr0El12 | .ttbr1El12
  | .sctlrEl12
  | .sctlr2El12
  | .cpacrEl12
  | .tcrEl12
  | .mairEl12
  | .smcrEl12
  | .vbarEl12
  | .elrEl12
  | .spsrEl12
  | .esrEl12
  | .farEl12
  | .contextidrEl12
  | .afsr0El12
  | .afsr1El12
  | .amairEl12
  | .zcrEl12
  | .tfsrEl12
  | .cntkctlEl12
  | .scxtnumEl12
  | .pfarEl12
  | .brbcrEl12
  | .pmscrEl12
  | .mpam1El12
  | .spmaccessrEl12
  | .tcr2El2 | .pirEl2 | .pire0El2 | .porEl2 | .s2pirEl2
  | .hcrEl2 | .cptrEl2 | .smcrEl2 | .smprimapEl2 | .scxtnumEl2 | .vttbrEl2 | .vncrEl2 | .vtcrEl2 | .vbarEl2 | .elrEl2 | .spsrEl2
  | .esrEl2 | .farEl2 | .spEl2 | .cntvoffEl2 | .cnthctlEl2
  | .sctlrEl2 | .sctlr2El2 | .ttbr0El2 | .tcrEl2 | .mairEl2 | .vpidrEl2 | .zcrEl2
  | .tpidrEl2 | .vmpidrEl2 | .cntpoffEl2 | .cntscaleEl2 | .cntiscaleEl2 | .cntvfrqEl2 | .hcrxEl2 | .hstrEl2 | .tfsrEl2
  | .cnthpCtlEl2 | .cnthpTvalEl2 | .cnthpCvalEl2
  | .cnthvCtlEl2 | .cnthvTvalEl2 | .cnthvCvalEl2
  | .cnthpsCtlEl2 | .cnthpsTvalEl2 | .cnthpsCvalEl2
  | .cnthvsCtlEl2 | .cnthvsTvalEl2 | .cnthvsCvalEl2
  | .mdcrEl2 | .gcscrEl2 | .gcsprEl2 | .gcscrEl12 | .gcsprEl12
  | .afsr0El2 | .afsr1El2 | .amairEl2 | .actlrEl2 | .hpfarEl2
  | .pfarEl2 | .vdisrEl2 | .vsesrEl2 | .hacrEl2
  | .sctlrMaskEl2 | .actlrMaskEl2 | .cptrMaskEl2 | .sctlr2MaskEl2
  | .tcrMaskEl2 | .tcr2MaskEl2 | .ttbr1El2 | .vsttbrEl2 | .vstcrEl2
  | .mpambwCapEl2 | .mpambw2El2 | .iccSreEl2
  | .mpuirEl2 | .prenrEl2 | .prselrEl2 | .prbarEl2 | .prlarEl2
  | .trfcrEl2 | .trfcrEl12 | .trcitecrEl2 | .trcitecrEl12
  | .trbsrEl2 | .trbsrEl12 | .mair2El2 | .mair2El12
  | .amair2El2 | .amair2El12 | .mecidP0El2 | .mecidA0El2 | .mecidP1El2
  | .mecidA1El2 | .vmecidPEl2 | .vmecidAEl2 | .mecidrEl2
  | .hacdbsbrEl2 | .hacdbsconsEl2 | .hdbssbrEl2 | .hdbssprodEl2
  | .spmaccessrEl2
  | .amevcntvoff0 _ | .amevcntvoff1 _
  | .hfgrtrEl2 | .hfgwtrEl2 | .hdfgrtrEl2 | .hdfgwtrEl2 | .hfgitrEl2
  | .hafgrtrEl2
  | .hdfgrtr2El2 | .hdfgwtr2El2 | .hfgrtr2El2 | .hfgwtr2El2 | .hfgitr2El2
  | .ichHcrEl2 | .ichVmcrEl2
  | .ichVtrEl2 | .ichMisrEl2 | .ichEisrEl2 | .ichElrsrEl2
  | .ichAp0r0El2 | .ichAp0r1El2 | .ichAp0r2El2 | .ichAp0r3El2
  | .ichAp1r0El2 | .ichAp1r1El2 | .ichAp1r2El2 | .ichAp1r3El2
  | .ichLr0El2 | .ichLr1El2 | .ichLr2El2 | .ichLr3El2
  | .ichLr4El2 | .ichLr5El2 | .ichLr6El2 | .ichLr7El2 | .ichLr8El2
  | .ichLr9El2 | .ichLr10El2 | .ichLr11El2 | .ichLr12El2
  | .ichLr13El2 | .ichLr14El2 | .ichLr15El2
  | .cntpTvalEl02 | .cntpCtlEl02 | .cntpCvalEl02
  | .cntvTvalEl02 | .cntvCtlEl02 | .cntvCvalEl02
  | .mpam2El2 | .mpamHcrEl2 | .mpamVpm _ | .mpamVpmvEl2
  | .contextidrEl2 | .brbcrEl2 | .pmscrEl2 | .pmbsrEl2 | .dbgvcr32El2
  | .spsrIrq  | .spsrAbt  | .spsrUnd  | .spsrFiq  | .dacr32El2  | .fpexc32El2  | .ifsr32El2  | .sder32El2  | .sder32El3
  | .rmrEl2 | .rvbarEl2 => .el2
  | .scrEl3 | .vbarEl3 | .elrEl3 | .spsrEl3 | .esrEl3 | .farEl3
  | .sctlrEl3 | .sctlr2El3 | .ttbr0El3 | .tcrEl3 | .mairEl3 | .cptrEl3 | .smcrEl3 | .zcrEl3
  | .fgwte3El3 | .mdcrEl3 | .tfsrEl3 | .gcscrEl3 | .gcsprEl3 | .tpidrEl3 | .scxtnumEl3
  | .pirEl3 | .porEl3 | .mpam3El3 | .pmbsrEl3 | .trbsrEl3
  | .mair2El3 | .amair2El3 | .mecidRlAEl3 | .gpccrEl3 | .gptbrEl3
  | .gpcbwEl3 | .spmaccessrEl3 | .spmrootcrEl3
  | .afsr0El3 | .afsr1El3 | .amairEl3
  | .actlrEl3 | .mfarEl3 | .vdisrEl3 | .vsesrEl3
  | .mpambw3El3 | .rmrEl3 | .rvbarEl3
  | .iccCtlrEl3 | .iccSreEl3 | .iccIgrpen1El3 => .el3

def sysRegClass (id : SysRegId) : SysRegClass :=
  match id with
  | .mpamVpm n => if n <= 7 then .el2 else .el1
  | _ => sysRegClassAux id

/-- Whether a system register is only accessible from EL3. -/
def isEl3OnlySysReg (id : SysRegId) : Bool := sysRegClass id == .el3

/-- Whether an EL0 access to a timer/counter register is permitted by CNTKCTL_EL1. -/
def el0TimerAccessAllowed (sys : SystemRegs) (id : SysRegId) (isWrite : Bool) : Bool :=
  match id with
  | .cntpctEl0 | .cntpctssEl0 => (sys.cntkctlEl1 &&& cntkctlEl0PctenBit) != 0
  | .cntvctEl0 | .cntvctssEl0 => (sys.cntkctlEl1 &&& cntkctlEl0VctenBit) != 0
  | .cntpCvalEl0 | .cntpCtlEl0 | .cntpTvalEl0 =>
      (sys.cntkctlEl1 &&& cntkctlEl0PtenBit) != 0
  | .cntvCvalEl0 | .cntvCtlEl0 | .cntvTvalEl0 =>
      (sys.cntkctlEl1 &&& cntkctlEl0VtenBit) != 0
  | .cntfrqEl0 => !isWrite
  | _ => true

/-- HCR_EL2.E2H&TGE host EL0 timer/counter access uses the CNTHCTL_EL2
    E2H layout (EL0PCTEN/VCTEN bits 0/1, EL0PTEN/VTEN bits 9/8). -/
def hostEl0TimerAccessAllowed (m : MachineState) (id : SysRegId)
    (isWrite : Bool) : Bool :=
  match id with
  | .cntpctEl0 | .cntpctssEl0 => (m.sys.cnthctlEl2 &&& cnthctlEl0PctenBit) != 0
  | .cntvctEl0 | .cntvctssEl0 => (m.sys.cnthctlEl2 &&& cnthctlEl0VctenBit) != 0
  | .cntpCvalEl0 | .cntpCtlEl0 | .cntpTvalEl0 =>
      (m.sys.cnthctlEl2 &&& cnthctlEl0PtenBit) != 0
  | .cntvCvalEl0 | .cntvCtlEl0 | .cntvTvalEl0 =>
      (m.sys.cnthctlEl2 &&& cnthctlEl0VtenBit) != 0
  | .cntfrqEl0 => !isWrite
  | _ => true

def isLorReg : SysRegId → Bool
  | .lorSaEl1 | .lorEaEl1 | .lorNEl1 | .lorCEl1 | .lorIdEl1 => true
  | _ => false

def isPauthKeyReg : SysRegId → Bool
  | .apiaKeyLoEl1 | .apiaKeyHiEl1 | .apibKeyLoEl1 | .apibKeyHiEl1
  | .apdaKeyLoEl1 | .apdaKeyHiEl1 | .apdbKeyLoEl1 | .apdbKeyHiEl1
  | .apgaKeyLoEl1 | .apgaKeyHiEl1 => true
  | _ => false

def isRasReg : SysRegId → Bool
  | .errIdrEl1 | .errSelrEl1 | .erxFrEl1 | .erxCtlrEl1 | .erxStatusEl1
  | .erxAddrEl1 | .erxMisc0El1 | .erxMisc1El1 | .erxMisc2El1 | .erxMisc3El1
  | .erxPfGfEl1 | .erxPfGctlEl1 | .erxPfGcdnEl1 => true
  | _ => false

/-- Error Record registers whose writes are trapped by SCR_EL3.TWERR. -/
def isRasTwerrReg : SysRegId → Bool
  | .errSelrEl1 | .erxCtlrEl1 | .erxStatusEl1 | .erxAddrEl1
  | .erxMisc0El1 | .erxMisc1El1 | .erxMisc2El1 | .erxMisc3El1 => true
  | _ => false

/-- EL02 alias timer registers and their CNTHCTL_EL2 NV trap bits. -/
def isTimerEl02Reg : SysRegId → Bool
  | .cntpTvalEl02 | .cntpCtlEl02 | .cntpCvalEl02
  | .cntvTvalEl02 | .cntvCtlEl02 | .cntvCvalEl02 => true
  | _ => false

def timerEl02TrapBit : SysRegId → UInt64
  | .cntpCtlEl02 | .cntpCvalEl02 => cnthctlEl1NvpctBit
  | .cntvCtlEl02 | .cntvCvalEl02 => cnthctlEl1NvvctBit
  | _ => 0

def isTimerEl02CtlCval : SysRegId → Bool
  | .cntpCtlEl02 | .cntpCvalEl02 | .cntvCtlEl02 | .cntvCvalEl02 => true
  | _ => false

/-- CNTHCTL_EL2.EL1NVC[TV]T traps EL1 EL02 alias accesses to EL2, taking
    priority over NV2 memory redirection. -/
def timerEl02TrapsToEl2 (m : MachineState) (id : SysRegId) : Bool :=
  m.sys.currentEl == .el1 && isTimerEl02Reg id &&
    (m.sys.cnthctlEl2 &&& timerEl02TrapBit id) != 0

/-- Target EL for a trapped system-register access, if any. -/
inductive SysRegTrapTarget where
  | none | toEl1 | toEl2 | toEl3
deriving DecidableEq, Repr, Inhabited

/-- Direct MRS/MSR FPMR trap target selected by the first failing EnFPM
    control (SystemRegisterTrap), unlike indirect accesses which Undefined. -/
def fpmrDirectTrapTarget (m : MachineState) : SysRegTrapTarget :=
  let el := m.sys.currentEl
  let inHost0 := elIsInHost m .el0
  if el == .el0 && !inHost0 &&
      (m.sys.sctlrEl1 &&& sctlrEnfpmBit) == 0 then .toEl1
  else if el == .el0 && inHost0 &&
      (m.sys.sctlrEl2 &&& sctlrEnfpmBit) == 0 then .toEl2
  else if (el == .el0 || el == .el1) && !(el == .el0 && inHost0) &&
      (!isHcrxEl2Enabled m || (m.sys.hcrxEl2 &&& hcrxEnfpmBit) == 0) then .toEl2
  else if el != .el3 && (m.sys.scrEl3 &&& scrEnfpmBit) == 0 then .toEl3
  else .none

def isFgtEl2Reg : SysRegId → Bool
  | .hfgrtrEl2 | .hfgwtrEl2 | .hdfgrtrEl2 | .hdfgwtrEl2 | .hfgitrEl2
  | .hafgrtrEl2 => true
  | _ => false

def isFgt2El2Reg : SysRegId → Bool
  | .hdfgrtr2El2 | .hdfgwtr2El2 | .hfgrtr2El2 | .hfgwtr2El2
  | .hfgitr2El2 => true
  | _ => false

def fgtTrapBitSet (reg : UInt64) (bit : Nat) : Bool :=
  ((reg >>> UInt64.ofNat bit) &&& 1) != 0

/-- FEAT_GCS system registers. -/
def isGcsSysReg : SysRegId → Bool
  | .gcscre0El1 | .gcscrEl1 | .gcscrEl2 | .gcscrEl3 | .gcscrEl12
  | .gcsprEl0 | .gcsprEl1 | .gcsprEl2 | .gcsprEl3 | .gcsprEl12 => true
  | _ => false

def isGcsEl0ClassReg : SysRegId → Bool
  | .gcscre0El1 | .gcsprEl0 => true
  | _ => false

/-- Whether an MRS/MSR access to a GCS register is architecturally UNDEFINED
    at the current exception level (before trap-to-higher-EL checks). -/
def isGcsUndefinedAccess (m : MachineState) (id : SysRegId)
    (isWrite : Bool) : Bool :=
  if !isGcsSysReg id then false
  else if id == .gcscrEl12 || id == .gcsprEl12 then
    match m.sys.currentEl with
    | .el0 => true
    | .el1 => (effectiveHcrNvx m &&& (1 : UInt32)) == 0
    | .el2 => !effectiveHcrE2H m
    | .el3 => !effectiveHcrE2H m
  else
    match m.sys.currentEl with
    | .el0 => !(id == .gcsprEl0 && !isWrite)
    | .el1 =>
        !(isGcsEl0ClassReg id || id == .gcscrEl1 || id == .gcsprEl1)
    | .el2 =>
        !(isGcsEl0ClassReg id || id == .gcscrEl1 || id == .gcsprEl1 ||
          id == .gcscrEl2 || id == .gcsprEl2)
    | .el3 => false

/-- Access trap target for GCS control/pointer registers (EC=0x18). -/
def gcsSysRegTrapTarget (m : MachineState) (id : SysRegId)
    (isWrite : Bool) : SysRegTrapTarget :=
  if !isGcsSysReg id || isGcsUndefinedAccess m id isWrite then .none
  else if id == .gcscrEl12 || id == .gcsprEl12 then
    let el := m.sys.currentEl
    if el == .el1 then
      if effectiveHcrNvx m == (5 : UInt32) then .none else .toEl2
    else if el == .el2 then
      if (m.sys.scrEl3 &&& scrGcsenBit) == 0 then .toEl3 else .none
    else .none
  else
    let el := m.sys.currentEl
    let fgtr := if isWrite then m.sys.hfgwtrEl2 else m.sys.hfgrtrEl2
    let fgtBit :=
      if isGcsEl0ClassReg id then hfgrtrNgcsEl0Bit else hfgrtrNgcsEl1Bit
    let fgtBlocks := fgtActive m && !fgtTrapBitSet fgtr fgtBit
    if el == .el0 then
      -- Only GCSPR_EL0 reads reach here.
      if !((m.sys.fgt2.gcs.gcscre0El1 &&& gcscre0NtrBit) != 0) then
        if effectiveTge m then .toEl2 else .toEl1
      else if fgtBlocks then .toEl2
      else if (m.sys.scrEl3 &&& scrGcsenBit) == 0 then .toEl3
      else .none
    else if el == .el1 then
      if fgtBlocks then .toEl2
      else if (m.sys.scrEl3 &&& scrGcsenBit) == 0 then .toEl3
      else .none
    else if el == .el2 then
      if (m.sys.scrEl3 &&& scrGcsenBit) == 0 then .toEl3
      else .none
    else
      if isWrite && id == .gcscrEl3 &&
          fgtTrapBitSet m.sys.fgwte3El3 5 then .toEl3
      else if isWrite && id == .gcsprEl3 &&
          fgtTrapBitSet m.sys.fgwte3El3 6 then .toEl3
      else .none

/-- EXLOCK blocks MSR writes to the current EL's ELR/SPSR when PSTATE.EXLOCK
    and GCSCR_ELx.EXLOCKEN are both set. -/
def gcsExlockBlocksWrite (m : MachineState) (id : SysRegId) : Bool :=
  if !m.sys.pstate.exlock || !gcsExlockEnabled m then false
  else
    match m.sys.currentEl with
    | .el1 => id == .elrEl1 || id == .spsrEl1
    | .el2 =>
        id == .elrEl2 || id == .spsrEl2 ||
          (effectiveHcrE2H m && (id == .elrEl1 || id == .spsrEl1))
    | .el3 => id == .elrEl3 || id == .spsrEl3
    | .el0 => false

/-- FEAT_FGT2 HFGRTR2/HFGWTR2 read trap bits. Fields are n-prefixed
    (active-low): 0 traps and 1 suppresses the trap. -/
def fgt2ReadBit? : SysRegId → Option Nat
  | .pfarEl1 => some 0
  | .erxgsrEl1 => some 1
  | .rcwSmaskEl1 => some 2
  | .cpacrmaskEl1 => some 3
  | .sctlrMaskEl1 => some 4
  | .sctlr2MaskEl1 => some 5
  | .tcrMaskEl1 => some 6
  | .tcr2MaskEl1 => some 7
  | .cpacrAliasEl1 => some 8
  | .sctlrAliasEl1 => some 9
  | .sctlr2AliasEl1 => some 10
  | .tcrAliasEl1 => some 11
  | .tcr2AliasEl1 => some 12
  | .actlrMaskEl1 => some 13
  | .actlrAliasEl1 => some 14
  | _ => none

def fgt2WriteBit? : SysRegId → Option Nat
  | .pfarEl1 => some 0
  | .rcwSmaskEl1 => some 2
  | .cpacrmaskEl1 => some 3
  | .sctlrMaskEl1 => some 4
  | .sctlr2MaskEl1 => some 5
  | .tcrMaskEl1 => some 6
  | .tcr2MaskEl1 => some 7
  | .cpacrAliasEl1 => some 8
  | .sctlrAliasEl1 => some 9
  | .sctlr2AliasEl1 => some 10
  | .tcrAliasEl1 => some 11
  | .tcr2AliasEl1 => some 12
  | .actlrMaskEl1 => some 13
  | .actlrAliasEl1 => some 14
  | _ => none

/-- FEAT_FGT2 HDFGRTR2/HDFGWTR2 PMU/debug read trap bits (active-low). -/
def fgt2DebugReadBit? : SysRegId → Option Nat
  | .pmecrEl1 => some 0
  | .pmiarEl1 => some 1
  | .pmicntrEl0 => some 2
  | .pmicfiltrEl0 => some 3
  | .pmuacrEl1 => some 4
  | .mdselrEl1 => some 5
  | .mdstepopEl1 => some 23
  | .pmsscrEl1 => some 7
  | .pmccntsvrEl1 | .pmevcntsvr _ | .pmicntsvrEl1 => some 6
  | .trbmpamEl1 => some 22
  | .spmdevaffEl1 => some 18
  | .spmiidrEl1 | .spmdevarchEl1 | .spmcfgrEl1 => some 17
  | .spmscrEl1 => some 16
  | .spmaccessrEl1 => some 15
  | .spmcrEl0 => some 14
  | .spmovssetEl0 | .spmovsclrEl0 => some 13
  | .spmintensetEl1 | .spmintenclrEl1 => some 12
  | .spmcntensetEl0 | .spmcntenclrEl0 => some 11
  | .spmselrEl0 => some 10
  | .spmSpec .evtyper _ | .spmSpec .evfiltr _ | .spmSpec .evfilt2r _ => some 9
  | .spmSpec .evcntr _ | .spmzrEl0 => some 8
  | .spmSpec .cgcr _ => some 17
  | .pmbmarEl1 => some 24
  | .pmsdsfrEl1 => some 19
  | .trcitecrEl1 => some 20
  | _ => none

def fgt2DebugWriteBit? : SysRegId → Option Nat
  | .pmecrEl1 => some 0
  | .pmiarEl1 => some 1
  | .pmicntrEl0 => some 2
  | .pmicfiltrEl0 => some 3
  | .pmuacrEl1 => some 4
  | .mdselrEl1 => some 5
  | .mdstepopEl1 => some 23
  | .pmsscrEl1 => some 7
  | .trbmpamEl1 => some 22
  | .spmscrEl1 => some 16
  | .spmaccessrEl1 => some 15
  | .spmcrEl0 => some 14
  | .spmovssetEl0 | .spmovsclrEl0 => some 13
  | .spmintensetEl1 | .spmintenclrEl1 => some 12
  | .spmcntensetEl0 | .spmcntenclrEl0 => some 11
  | .spmselrEl0 => some 10
  | .spmSpec .evtyper _ | .spmSpec .evfiltr _ | .spmSpec .evfilt2r _ => some 9
  | .spmSpec .evcntr _ | .spmzrEl0 => some 8
  | .pmbmarEl1 => some 24
  | .pmsdsfrEl1 => some 19
  | .pmzrEl0 => some 21
  | .trcitecrEl1 => some 20
  | _ => none

def fgt2TrapBitSet (reg : UInt64) (bit : Nat) : Bool :=
  !(fgtTrapBitSet reg bit)

def fgt2SystemRegTrapBit (m : MachineState) (id : SysRegId)
    (isWrite : Bool) : Bool :=
  match (if isWrite then fgt2WriteBit? id else fgt2ReadBit? id) with
  | some bit =>
      fgt2TrapBitSet (if isWrite then m.sys.hfgwtr2El2
                      else m.sys.hfgrtr2El2) bit
  | none =>
      match (if isWrite then fgt2DebugWriteBit? id
             else fgt2DebugReadBit? id) with
      | some bit =>
          fgt2TrapBitSet (if isWrite then m.sys.hdfgwtr2El2
                          else m.sys.hdfgrtr2El2) bit
      | none => false

/-- Fine-grained read trap bit (HFGRTR/HDFGRTR) for modeled EL1/EL0 registers. -/
def fgtReadBit? : SysRegId → Option Nat
  | .rcwMaskEl1 => some 56
  | .pire0El1 => some 57
  | .pirEl1 => some 58
  | .porEl0 => some 59
  | .porEl1 => some 60
  | .s2porEl1 => some 61
  | .mair2El1 => some 62
  | .amair2El1 => some 63
  | .afsr0El1 => some 0
  | .afsr1El1 => some 1
  | .aidrEl1 => some 2
  | .amairEl1 => some 3
  | .ccsidrEl1 => some 9
  | .clidrEl1 => some 10
  | .contextidrEl1 => some 11
  | .cpacrEl1 => some 12
  | .csselrEl1 => some 13
  | .ctrEl0 => some 14
  | .dczidEl0 => some 15
  | .esrEl1 => some 16
  | .farEl1 => some 17
  | .lorCEl1 => some 19
  | .lorEaEl1 => some 20
  | .lorIdEl1 => some 21
  | .lorNEl1 => some 22
  | .lorSaEl1 => some 23
  | .mairEl1 => some 24
  | .midrEl1 => some 25
  | .mpidrEl1 => some 26
  | .parEl1 => some 27
  | .revidrEl1 => some 28
  | .sctlrEl1 | .sctlr2El1 => some 29
  | .accdataEl1 => some 50
  | .gcscre0El1 | .gcsprEl0 => some 52
  | .gcscrEl1 | .gcsprEl1 => some 53
  | .tcrEl1 => some 32
  | .tpidrEl1 => some 33
  | .tpidrroEl0 => some 34
  | .tpidrEl0 => some 35
  | .tpidr2El0 => some 55
  | .smpriEl1 => some 54
  | .scxtnumEl0 => some 31
  | .scxtnumEl1 => some 30
  | .ttbr0El1 => some 36
  | .ttbr1El1 => some 37
  | .vbarEl1 => some 38
  | .iccIgrpen1El1 => some 39
  | .errIdrEl1 => some 40
  | .errSelrEl1 => some 41
  | .erxFrEl1 => some 42
  | .erxCtlrEl1 => some 43
  | .erxStatusEl1 => some 44
  | .erxMisc0El1 | .erxMisc1El1 | .erxMisc2El1 | .erxMisc3El1 => some 45
  | .erxPfGfEl1 => some 46
  | .erxPfGctlEl1 => some 47
  | .erxPfGcdnEl1 => some 48
  | .erxAddrEl1 => some 49
  | _ => none

/-- Fine-grained write trap bit (HFGWTR/HDFGWTR) for modeled EL1/EL0 registers. -/
def fgtWriteBit? : SysRegId → Option Nat
  | .rcwMaskEl1 => some 56
  | .pire0El1 => some 57
  | .pirEl1 => some 58
  | .porEl0 => some 59
  | .porEl1 => some 60
  | .s2porEl1 => some 61
  | .mair2El1 => some 62
  | .amair2El1 => some 63
  | .afsr0El1 => some 0
  | .afsr1El1 => some 1
  | .amairEl1 => some 3
  | .contextidrEl1 => some 11
  | .cpacrEl1 => some 12
  | .csselrEl1 => some 13
  | .esrEl1 => some 16
  | .farEl1 => some 17
  | .lorCEl1 => some 19
  | .lorEaEl1 => some 20
  | .lorNEl1 => some 22
  | .lorSaEl1 => some 23
  | .mairEl1 => some 24
  | .parEl1 => some 27
  | .sctlrEl1 | .sctlr2El1 => some 29
  | .accdataEl1 => some 50
  | .gcscre0El1 | .gcsprEl0 => some 52
  | .gcscrEl1 | .gcsprEl1 => some 53
  | .tcrEl1 => some 32
  | .tpidrEl1 => some 33
  | .tpidrroEl0 => some 34
  | .tpidrEl0 => some 35
  | .tpidr2El0 => some 55
  | .smpriEl1 => some 54
  | .scxtnumEl0 => some 31
  | .scxtnumEl1 => some 30
  | .ttbr0El1 => some 36
  | .ttbr1El1 => some 37
  | .vbarEl1 => some 38
  | .iccIgrpen1El1 => some 39
  | .errSelrEl1 => some 41
  | .erxCtlrEl1 => some 43
  | .erxStatusEl1 => some 44
  | .erxMisc0El1 | .erxMisc1El1 | .erxMisc2El1 | .erxMisc3El1 => some 45
  | .erxPfGctlEl1 => some 47
  | .erxPfGcdnEl1 => some 48
  | .erxAddrEl1 => some 49
  | _ => none

/-- Fine-grained debug/PMU read trap bits in HDFGRTR_EL2. -/
def fgtDebugReadBit? : SysRegId → Option Nat
  | .mdscrEl1 => some 4
  | .trbbaserEl1 => some 50
  | .trbidrEl1 => some 51
  | .trblimitrEl1 => some 52
  | .trbmarEl1 => some 53
  | .trbptrEl1 => some 54
  | .trbsrEl1 => some 55
  | .trbtrgEl1 => some 56
  | .dbgclaimsetEl1 | .dbgclaimclrEl1 => some 5
  | .dbgauthstatusEl1 => some 6
  | .dbgprcrEl1 => some 7
  | .oslsrEl1 => some 9
  | .oseccrEl1 => some 10
  | .osdlrEl1 => some 11
  | .pmccfiltrEl0 => some 14
  | .pmccntrEl0 => some 15
  | .pmcntensetEl0 | .pmcntenclrEl0 => some 16
  | .pmintensetEl1 | .pmintenclrEl1 => some 17
  | .pmovsclrEl0 | .pmovssetEl0 => some 18
  | .pmselrEl0 => some 19
  | .pmmirEl1 => some 22
  | .pmuserenrEl0 => some 57
  | .pmceid0El0 | .pmceid1El0 => some 58
  | _ => none

/-- Fine-grained debug/PMU write trap bits in HDFGWTR_EL2. -/
def fgtDebugWriteBit? : SysRegId → Option Nat
  | .mdscrEl1 => some 4
  | .trfcrEl1 => some 49
  | .trbbaserEl1 => some 50
  | .trblimitrEl1 => some 52
  | .trbmarEl1 => some 53
  | .trbptrEl1 => some 54
  | .trbsrEl1 => some 55
  | .trbtrgEl1 => some 56
  | .dbgclaimsetEl1 | .dbgclaimclrEl1 => some 5
  | .dbgprcrEl1 => some 7
  | .oslarEl1 => some 8
  | .oseccrEl1 => some 10
  | .osdlrEl1 => some 11
  | .pmccfiltrEl0 => some 14
  | .pmccntrEl0 => some 15
  | .pmcntensetEl0 | .pmcntenclrEl0 => some 16
  | .pmintensetEl1 | .pmintenclrEl1 => some 17
  | .pmovsclrEl0 | .pmovssetEl0 => some 18
  | .pmselrEl0 => some 19
  | .pmswincEl0 => some 20
  | .pmcrEl0 => some 21
  | .pmuserenrEl0 => some 57
  | _ => none

/-- Whether a modeled EL1/EL0 system register has its fine-grained trap bit set
    in HFGRTR/HFGWTR or HDFGRTR/HDFGWTR. -/
def fgtSystemRegTrapBit (m : MachineState) (id : SysRegId)
    (isWrite : Bool) : Bool :=
  match (if isWrite then fgtWriteBit? id else fgtReadBit? id) with
  | some bit =>
      fgtTrapBitSet (if isWrite then m.sys.hfgwtrEl2 else m.sys.hfgrtrEl2) bit
  | none =>
      match (if isWrite then fgtDebugWriteBit? id
             else fgtDebugReadBit? id) with
      | some bit =>
          fgtTrapBitSet (if isWrite then m.sys.hdfgwtrEl2
                         else m.sys.hdfgrtrEl2) bit
      | none => false

def isDebugOsLockReg : SysRegId → Bool
  | .oslarEl1 | .oslsrEl1 | .osdlrEl1 => true
  | _ => false

def isGeneralDebugReg : SysRegId → Bool
  | .mdscrEl1 | .dbgprcrEl1 | .oseccrEl1
  | .dbgclaimsetEl1 | .dbgclaimclrEl1 | .dbgauthstatusEl1
  | .dbgbvr _ | .dbgbcr _ | .dbgwvr _ | .dbgwcr _ => true
  | _ => false

def isDccSysReg : SysRegId → Bool
  | .mdccintEl1 | .mdccsrEl0 | .dbgdtrEl0 | .dbgdtrrxEl0 | .dbgdtrtxEl0
  | .osdtrrxEl1 | .osdtrtxEl1 => true
  | _ => false

/-- Debug Communications Channel access traps: MDSCR_EL1.TDCC traps EL0
    accesses to EL1 (or EL2 under HCR_EL2.TGE); MDCR_EL2.TDCC/TDA/TDE trap
    EL0/EL1 accesses to EL2 (with TGE trapping host EL0); MDCR_EL3.TDCC/TDA
    trap EL0-EL2 accesses to EL3. -/
def dccTrapTarget (m : MachineState) (id : SysRegId) : SysRegTrapTarget :=
  let el := m.sys.currentEl
  if !isDccSysReg id || el == .el3 then .none
  else if el == .el0 && (m.sys.mdscrEl1 &&& dbgMdscrTdccBit) != 0 then
    if effectiveTge m then .toEl2 else .toEl1
  else if (el == .el0 || el == .el1) &&
      (m.sys.mdcrEl2 &&& mdcrTdccBit) != 0 then .toEl2
  else if (el == .el0 || el == .el1) &&
      ((m.sys.mdcrEl2 &&& (mdcrTdeBit ||| mdcrTdaBit)) != 0 ||
        (el == .el0 && effectiveTge m)) then .toEl2
  else if (m.sys.mdcrEl3 &&& mdcrTdccBit) != 0 then .toEl3
  else if (m.sys.mdcrEl3 &&& mdcrTdaBit) != 0 then .toEl3
  else .none

def trbeMdcrEl3EnTb2Zero (m : MachineState) : Bool :=
  (m.sys.mdcrEl3 &&& mdcrEl3EnTb2Bit) == 0

def isTrbeSysReg : SysRegId → Bool
  | .trblimitrEl1 | .trbbaserEl1 | .trbptrEl1 | .trbtrgEl1 | .trbmarEl1
  | .trbidrEl1 | .trbsrEl1 | .trbsrEl2 | .trbsrEl3 | .trbsrEl12
  | .trbmpamEl1 => true
  | _ => false

/-- Trap to EL3 from TRBE register accesses when MDCR_EL3.NSTB[0]==0,
    NSTB[1] differs from SCR_EL3.NS, or MDCR_EL3.NSTBE differs from
    SCR_EL3.NSE. -/
def trbeNstbTraps (m : MachineState) : Bool :=
  let nstb := (m.sys.mdcrEl3 >>> UInt64.ofNat mdcrEl3NstbShift) &&& 3
  let nstb0 := (nstb &&& 1) != 0
  let nstb1 := ((nstb >>> 1) &&& 1) != 0
  let ns := (m.sys.scrEl3 &&& scrNsBit) != 0
  let nse := (m.sys.scrEl3 &&& scrNseBit) != 0
  let nstbe := (m.sys.mdcrEl3 &&& mdcrEl3NstbeBit) != 0
  !nstb0 || (nstb1 != ns) || (nstbe != nse)

/-- Trap to EL2 from EL1 TRBE accesses when MDCR_EL2.E2TB[0]==0. -/
def trbeEl2E2tbTrap (m : MachineState) : Bool :=
  (m.sys.mdcrEl2 &&& mdcrEl2E2tbBit) == 0

/-- Trap to EL3 from TRBSR_EL2 accesses when MDCR_EL3.TRBEE==0b00. -/
def trbeMdcrEl3Trbee00 (m : MachineState) : Bool :=
  ((m.sys.mdcrEl3 >>> UInt64.ofNat mdcrEl3TrbeeShift) &&& 3) == 0

def trbeUndefinedAccess (m : MachineState) (id : SysRegId) : Bool :=
  let el := m.sys.currentEl
  let nvx := effectiveHcrNvx m
  match id with
  | .trbsrEl2 =>
      if el == .el0 then true
      else if el == .el1 then (nvx &&& (1 : UInt32)) == 0
      else false
  | .trbsrEl3 => el != .el3
  | .trbsrEl12 =>
      if el == .el0 then true
      else if el == .el1 then (nvx &&& (1 : UInt32)) == 0
      else !effectiveHcrE2H m
  | _ => el == .el0

def trbeTrapTarget (m : MachineState) (id : SysRegId) : SysRegTrapTarget :=
  let el := m.sys.currentEl
  let nvx := effectiveHcrNvx m
  if id == .trbsrEl2 then
    if el == .el1 && (nvx &&& (1 : UInt32)) != 0 then .toEl2
    else if el == .el2 &&
        (trbeNstbTraps m || trbeMdcrEl3Trbee00 m) then .toEl3
    else .none
  else if id == .trbsrEl3 || id == .trbidrEl1 then .none
  else if id == .trbsrEl12 then
    if el == .el1 && (nvx &&& (1 : UInt32)) != 0 then .toEl2
    else if el == .el2 && trbeNstbTraps m then .toEl3
    else .none
  else if id == .trbmpamEl1 then
    if el == .el3 then .none
    else if el == .el1 && trbeEl2E2tbTrap m then .toEl2
    else if (el == .el1 || el == .el2) &&
        (trbeNstbTraps m || trbeMdcrEl3EnTb2Zero m) then .toEl3
    else .none
  else if el == .el1 then
    if trbeEl2E2tbTrap m then .toEl2
    else if trbeNstbTraps m then .toEl3
    else .none
  else if el == .el2 then
    if trbeNstbTraps m then .toEl3 else .none
  else .none

def trfcrEl2Dnvm (m : MachineState) : Bool :=
  (m.sys.fgt2.trfcrEl2 &&& ((1 : UInt64) <<< 11)) != 0

/-- TRBIDR_EL1.P programming-not-allowed status. -/
def trbidrP (m : MachineState) : Bool :=
  let el := m.sys.currentEl
  if el == .el3 then false
  else if el == .el1 && trbeEl2E2tbTrap m then true
  else if (el == .el1 || el == .el2) && trbeNstbTraps m then true
  else false

/-- TRBIDR_EL1 read value: EA=1, F=1, 64-byte alignment (Align=6), dynamic P
    and AddrMode under TRFCR_EL2.DnVM. -/
def trbidrValue (m : MachineState) : UInt64 :=
  let p := trbidrP m
  let mode : UInt64 :=
    if trfcrEl2Dnvm m && !p then ((1 : UInt64) <<< 6) else 0
  trbidrFixedValue ||| (if p then ((1 : UInt64) <<< 4) else 0) ||| mode

def isAieReg : SysRegId → Bool
  | .mair2El1 | .mair2El2 | .mair2El3 | .mair2El12
  | .amair2El1 | .amair2El2 | .amair2El3 | .amair2El12 => true
  | _ => false

def aieUndefinedAccess (m : MachineState) (id : SysRegId) : Bool :=
  let el := m.sys.currentEl
  let nvx := effectiveHcrNvx m
  match id with
  | .mair2El2 | .amair2El2 =>
      if el == .el0 then true
      else if el == .el1 then (nvx &&& (1 : UInt32)) == 0
      else false
  | .mair2El12 | .amair2El12 =>
      if el == .el0 then true
      else if el == .el1 then (nvx &&& (1 : UInt32)) == 0
      else if el == .el2 || el == .el3 then !effectiveHcrE2H m
      else true
  | .mair2El3 | .amair2El3 => el != .el3
  | _ => el == .el0

def aieTrapTarget (m : MachineState) (id : SysRegId) (isWrite : Bool) :
    SysRegTrapTarget :=
  let el := m.sys.currentEl
  let nvx := effectiveHcrNvx m
  let aien := (m.sys.scrEl3 &&& scrAienBit) != 0
  let tvm := (m.sys.hcrEl2 &&& hcrTvmBit) != 0
  let trvm := (m.sys.hcrEl2 &&& hcrTrvmBit) != 0
  if id == .mair2El1 || id == .amair2El1 then
    if el == .el1 then
      if (isWrite && tvm) || (!isWrite && trvm) then .toEl2
      else if !aien then .toEl3 else .none
    else if el == .el2 then if !aien then .toEl3 else .none
    else .none
  else if id == .mair2El2 || id == .amair2El2 then
    if el == .el1 && (nvx &&& (1 : UInt32)) != 0 then .toEl2
    else if el == .el2 && !aien then .toEl3
    else .none
  else if id == .mair2El12 || id == .amair2El12 then
    if el == .el1 && (nvx &&& (1 : UInt32)) != 0 then .toEl2
    else if el == .el2 && !aien then .toEl3
    else .none
  else if id == .mair2El3 then
    if el == .el3 && isWrite && fgtTrapBitSet m.sys.fgwte3El3 10 then .toEl3
    else .none
  else if id == .amair2El3 then
    if el == .el3 && isWrite && fgtTrapBitSet m.sys.fgwte3El3 4 then .toEl3
    else .none
  else .none

def aieEnabledEl1 (m : MachineState) : Bool :=
  (m.sys.scrEl3 &&& scrAienBit) != 0 &&
    (effectiveTcr2El1 m &&& tcr2AieBit) != 0

def aieEnabledEl2 (m : MachineState) : Bool :=
  (m.sys.scrEl3 &&& scrAienBit) != 0 &&
    (effectiveTcr2El2 m &&& tcr2AieBit) != 0

def aieEnabledEl3 (m : MachineState) : Bool :=
  (m.sys.tcrEl3 &&& tcr3AieBit) != 0

def mairAttrByteAie (mair mair2 : UInt64) (idx : Nat) : UInt8 :=
  if idx >= 8 then mairByte mair2 (idx - 8) else mairByte mair idx

/-- Decode stage-1 memory attributes with FEAT_AIE 4-bit AttrIndx selection
    (descriptor bit 59 supplies AttrIndx[3]), reading indices 8..15 from
    MAIR2_ELx. -/
def decodeStage1MemAttrsAie (mair mair2 : UInt64) (aie : Bool)
    (desc : UInt64) : EffectiveMemAttrs :=
  let a := decodeMemAttributes desc
  let idx : Nat :=
    if aie then a.attrIndx.toNat + (if ((desc >>> 59) &&& 1) != 0 then 8 else 0)
    else a.attrIndx.toNat
  let bv : UInt64 := UInt64.ofNat (mairAttrByteAie mair mair2 idx).toNat
  if (bv &&& 0xF0) == 0 then
    { kind := .device, shareability := a.shareability }
  else if bv == 0xF0 then
    { kind := .normal, inner := .writeBack, outer := .writeBack,
      shareability := a.shareability, tagged := true }
  else if bv == 0x44 then
    { kind := .normal, inner := .nonCacheable, outer := .nonCacheable,
      shareability := a.shareability }
  else
    { kind := .normal
      inner := decodeLdfCacheType (bv &&& 0xF)
      outer := decodeLdfCacheType ((bv >>> 4) &&& 0xF)
      shareability := a.shareability }

/-- Decode stage-1 memory attributes for VMSAv9-128 descriptors with
    FEAT_AIE: descriptor[5:2] supplies the full 4-bit AttrIndx. -/
def decodeStage1MemAttrsAieD128 (mair mair2 : UInt64) (aie : Bool)
    (desc : UInt64) : EffectiveMemAttrs :=
  let a := decodeMemAttributes desc
  let idx : Nat :=
    if aie then a.attrIndx.toNat + (if ((desc >>> 5) &&& 1) != 0 then 8 else 0)
    else a.attrIndx.toNat
  let bv : UInt64 := UInt64.ofNat (mairAttrByteAie mair mair2 idx).toNat
  if (bv &&& 0xF0) == 0 then
    { kind := .device, shareability := a.shareability }
  else if bv == 0xF0 then
    { kind := .normal, inner := .writeBack, outer := .writeBack,
      shareability := a.shareability, tagged := true }
  else if bv == 0x44 then
    { kind := .normal, inner := .nonCacheable, outer := .nonCacheable,
      shareability := a.shareability }
  else
    { kind := .normal
      inner := decodeLdfCacheType (bv &&& 0xF)
      outer := decodeLdfCacheType ((bv >>> 4) &&& 0xF)
      shareability := a.shareability }

/-- Combined stage-1/stage-2 leaf attributes with FEAT_AIE MAIR2 selection. -/
def combineStage1Stage2AttrsAie (mair mair2 hcr s1Desc s2Desc : UInt64)
    (aie isExecute : Bool) : EffectiveMemAttrs :=
  let s1 := decodeStage1MemAttrsAie mair mair2 aie s1Desc
  let combined :=
    if (hcr &&& hcrFwbBit) != 0 then applyFwbStage2MemAttrs s1 s2Desc
    else combineStage1Stage2MemAttrs s1 (decodeStage2MemAttrs s2Desc)
  stage2TreatAsNormalNC hcr isExecute combined

/-- FEAT_MEC system registers. -/
def isMecSysReg : SysRegId → Bool
  | .mecidP0El2 | .mecidA0El2 | .mecidP1El2 | .mecidA1El2
  | .vmecidPEl2 | .vmecidAEl2 | .mecidRlAEl3 | .mecidrEl2 => true
  | _ => false

def mecUndefinedAccess (m : MachineState) (id : SysRegId) : Bool :=
  if !isMecSysReg id then false
  else match m.sys.currentEl with
  | .el0 => true
  | .el1 => true
  | .el2 =>
      if id == .mecidrEl2 then false
      else if id == .mecidRlAEl3 then true
      else m.sys.security != .root
  | .el3 => false

/-- FEAT_MEC access traps: EL2 MECID register accesses are trapped to EL3
    when SCR_EL3.MECEn=0, and FGWTE3_EL3.MECID_RL_A_EL3 (bit 12) traps EL3
    writes to MECID_RL_A_EL3 to EL3. -/
def mecTrapTarget (m : MachineState) (id : SysRegId) (isWrite : Bool) :
    SysRegTrapTarget :=
  let el := m.sys.currentEl
  if !isMecSysReg id then .none
  else if id == .mecidrEl2 then .none
  else if el == .el2 then
    if m.sys.security != .root then .none
    else if (m.sys.scrEl3 &&& scrMecenBit) == 0 then .toEl3
    else .none
  else if el == .el3 then
    if id == .mecidRlAEl3 && isWrite &&
        fgtTrapBitSet m.sys.fgwte3El3 12 then .toEl3
    else .none
  else .none

inductive MecRegime where
  | el10 | el2 | el20 | el3
deriving DecidableEq, Repr, Inhabited

def mecidField (raw : UInt64) : UInt64 := raw &&& mecidWritableMask

/-- Effective SCTLR2_EL2.EMEC (gated by SCR_EL3.SCTLR2En). -/
def emecActiveEl2 (m : MachineState) : Bool :=
  (m.sys.scrEl3 &&& scrSctlr2enBit) != 0 &&
    (m.sys.fgt2.sctlr2El2 &&& sctlr2EmecBit) != 0

/-- Effective SCTLR2_EL3.EMEC. -/
def emecActiveEl3 (m : MachineState) : Bool :=
  (m.sys.fgt2.sctlr2El3 &&& sctlr2EmecBit) != 0

def emecActiveFor (m : MachineState) (regime : MecRegime) : Bool :=
  if regime == .el3 then emecActiveEl3 m else emecActiveEl2 m

/-- Effective TCR2_EL2.AMEC0/AMEC1: zero outside Realm state, when
    SCR_EL3.TCR2En=0, or when SCTLR2_EL2.EMEC=0. -/
def tcr2Amec0Effective (m : MachineState) : Bool :=
  isTcr2El2Enabled m && emecActiveEl2 m && m.sys.security == .root &&
    (effectiveTcr2El2 m &&& tcr2Amec0Bit) != 0

def tcr2Amec1Effective (m : MachineState) : Bool :=
  isTcr2El2Enabled m && emecActiveEl2 m && m.sys.security == .root &&
    (effectiveTcr2El2 m &&& tcr2Amec1Bit) != 0

/-- Descriptor AMEC bit: D128 descriptor[108] (high word bit 44) or
    64-bit descriptor[63]. -/
def mecDescriptorAmec (d128 : Bool) (descLo descHi : UInt64) : Bool :=
  if d128 then ((descHi >>> 44) &&& 1) != 0
  else ((descLo >>> 63) &&& 1) != 0

/-- AArch64_S1AMECFault: Realm EL2/EL2&0 stage-1 descriptors with AMEC=1
    fault when the corresponding TCR2_EL2.AMEC0/AMEC1 control is zero. -/
def mecS1AmecFault (m : MachineState) (regime : MecRegime)
    (varangeHigh : Bool) (ss : SecurityState) (d128 : Bool)
    (descLo descHi : UInt64) : Bool :=
  let emec := emecActiveFor m regime
  let descriptorAmec := mecDescriptorAmec d128 descLo descHi
  if !emec || ss != .root || !(regime == .el2 || regime == .el20) then false
  else if !descriptorAmec then false
  else
    let amecEnabled :=
      if regime == .el2 then tcr2Amec0Effective m
      else if varangeHigh then tcr2Amec1Effective m
      else tcr2Amec0Effective m
    !amecEnabled

/-- AArch64_S1OutputMECID for FEAT_MEC stage-1 output. -/
def mecS1OutputMecid (m : MachineState) (regime : MecRegime)
    (varangeHigh : Bool) (ss : SecurityState) (d128 : Bool)
    (descLo descHi : UInt64) : UInt64 :=
  let emec := emecActiveFor m regime
  let descriptorAmec := mecDescriptorAmec d128 descLo descHi
  if !emec || ss != .root then defaultMecid
  else
    match regime with
    | .el3 => mecidField m.sys.fgt2.mecidRlAEl3
    | .el2 =>
        if !descriptorAmec then mecidField m.sys.fgt2.mecidP0El2
        else mecidField m.sys.fgt2.mecidA0El2
    | .el20 =>
        if !varangeHigh then
          if !descriptorAmec then mecidField m.sys.fgt2.mecidP0El2
          else mecidField m.sys.fgt2.mecidA0El2
        else
          if !descriptorAmec then mecidField m.sys.fgt2.mecidP1El2
          else mecidField m.sys.fgt2.mecidA1El2
    | .el10 => mecidField m.sys.fgt2.vmecidPEl2

/-- AArch64_S1DisabledOutputMECID for stage-1 translation disabled. -/
def mecS1DisabledOutputMecid (m : MachineState) (regime : MecRegime)
    (ss : SecurityState) : UInt64 :=
  if !emecActiveFor m regime then defaultMecid
  else if !(regime == .el10 || regime == .el2 || regime == .el20) then
    defaultMecid
  else if ss != .root then defaultMecid
  else if regime == .el10 then mecidField m.sys.fgt2.vmecidPEl2
  else mecidField m.sys.fgt2.mecidP0El2

/-- AArch64_S1TTWalkMECID for stage-1 table walk accesses. -/
def mecS1TTWalkMecid (m : MachineState) (regime : MecRegime)
    (ss : SecurityState) : UInt64 :=
  if !emecActiveFor m regime || ss != .root then defaultMecid
  else
    match regime with
    | .el2 => mecidField m.sys.fgt2.mecidP0El2
    | .el20 =>
        if (m.sys.tcrEl2 &&& tcrEl2A1Bit) == 0 then
          mecidField m.sys.fgt2.mecidP1El2
        else mecidField m.sys.fgt2.mecidP0El2
    | .el10 => mecidField m.sys.fgt2.vmecidPEl2
    | .el3 => defaultMecid

/-- AArch64_S2OutputMECID for Realm stage-2 output. -/
def mecS2OutputMecid (m : MachineState) (ss : SecurityState)
    (d128 : Bool) (descLo descHi : UInt64) : UInt64 :=
  let descriptorAmec := mecDescriptorAmec d128 descLo descHi
  if !emecActiveEl2 m || ss != .root then defaultMecid
  else if !descriptorAmec then mecidField m.sys.fgt2.vmecidPEl2
  else mecidField m.sys.fgt2.vmecidAEl2

/-- AArch64_S2TTWalkMECID for Realm stage-2 table walk accesses. -/
def mecS2TTWalkMecid (m : MachineState) (ss : SecurityState) : UInt64 :=
  if !emecActiveEl2 m || ss != .root then defaultMecid
  else mecidField m.sys.fgt2.vmecidPEl2

/-- FEAT_HACDBS system registers. -/
def isHacdbsSysReg : SysRegId → Bool
  | .hacdbsbrEl2 | .hacdbsconsEl2 => true
  | _ => false

/-- HACDBSBR_EL2 BADDR alignment mask for an SZ encoding: bits
    [(SZ+11):12] are RES0 for SZ encodings greater than 4KB. -/
def hacdbsBaddrMaskForSz (sz : UInt64) : UInt64 :=
  if sz == 0 then hacdbsBaddrMask
  else if sz <= 9 then
    hacdbsBaddrMask &&& ~~~(((1 : UInt64) <<< (sz + (12 : UInt64))) - 1)
  else hacdbsBaddrMask

/-- HACDBSBR_EL2 writable bits with SZ-dependent BADDR alignment. -/
def hacdbsbrWritableValue (v : UInt64) : UInt64 :=
  let sz := v &&& hacdbsSzMask
  (v &&& hacdbsBaddrMaskForSz sz) ||| (v &&& hacdbsEnBit) ||| sz

def hacdbsUndefinedAccess (m : MachineState) (id : SysRegId) : Bool :=
  if !isHacdbsSysReg id then false
  else
    let el := m.sys.currentEl
    let nvx := effectiveHcrNvx m
    match el with
    | .el0 => true
    | .el1 => (nvx &&& (1 : UInt32)) == 0
    | .el2 => false
    | .el3 => false

/-- HACDBS access traps: EL2 accesses trap to EL3 when SCR_EL3.HACDBSEn=0;
    EL1 accesses trap to EL2 when EffectiveHcrNvx is 'xx1' but not '1x1'
    (the '1x1' NVMem redirection is handled by nv2RedirectOffset?). -/
def hacdbsTrapTarget (m : MachineState) (id : SysRegId)
    (isWrite : Bool) : SysRegTrapTarget :=
  let el := m.sys.currentEl
  let nvx := effectiveHcrNvx m
  if !isHacdbsSysReg id then .none
  else if el == .el1 then
    if (nvx &&& (1 : UInt32)) != 0 && (nvx &&& (4 : UInt32)) == 0 then
      .toEl2
    else .none
  else if el == .el2 then
    if (m.sys.scrEl3 &&& scrHacdbsenBit) == 0 then .toEl3 else .none
  else .none

/-- Effective HACDBS enable: requires SCR_EL3.HACDBSEn and HACDBSBR_EL2.EN. -/
def hacdbsEnabled (m : MachineState) : Bool :=
  (m.sys.scrEl3 &&& scrHacdbsenBit) != 0 &&
    (m.sys.fgt2.hacdbsbrEl2 &&& hacdbsEnBit) != 0

/-- Effective HACDBS base address after SZ alignment masking. -/
def hacdbsBaseAddress (m : MachineState) : UInt64 :=
  hacdbsbrWritableValue m.sys.fgt2.hacdbsbrEl2 &&& hacdbsBaddrMask

/-- FEAT_RME granule protection check system registers. -/
def isRmeSysReg : SysRegId → Bool
  | .gpccrEl3 | .gptbrEl3 | .gpcbwEl3 => true
  | _ => false

def rmeUndefinedAccess (m : MachineState) (id : SysRegId) : Bool :=
  if !isRmeSysReg id then false
  else m.sys.currentEl != .el3

/-- FGWTE3_EL3 write traps for GPCCR_EL3 (bit 7), GPTBR_EL3 (bit 8) and
    GPCBW_EL3 (bit 22). -/
def rmeTrapTarget (m : MachineState) (id : SysRegId) (isWrite : Bool) :
    SysRegTrapTarget :=
  let el := m.sys.currentEl
  if !isRmeSysReg id then .none
  else if el == .el3 then
    let bit :=
      if id == .gpccrEl3 then 7
      else if id == .gptbrEl3 then 8
      else 22
    if isWrite && fgtTrapBitSet m.sys.fgwte3El3 bit then .toEl3 else .none
  else .none

/-- Effective GPCCR_EL3 value with the read-only L0GPTSZ field reporting
    34-bit (0b0100) level-0 GPT entries. -/
def gpccrValue (m : MachineState) : UInt64 :=
  (m.sys.fgt2.gpccrEl3 &&& gpccrWritableMask) ||| gpccrL0gptszEncoded

def gpccrPpsBitsOfField (field : UInt64) : Nat :=
  match (field &&& 0xF).toNat with
  | 0 => 32 | 1 => 36 | 2 => 40 | 3 => 42 | 4 => 44
  | 5 => 48 | 6 => 52 | 7 => 56 | 8 => 46 | 9 => 47
  | _ => 0

def gpccrPpsValid (field : UInt64) : Bool := (field &&& 0xF) <= 9

def gpccrL0gptszBitsOfField (field : UInt64) : Nat :=
  match (field &&& 0xF).toNat with
  | 0 => 30 | 4 => 34 | 6 => 36 | 9 => 39
  | _ => 0

def gpccrPpsBits (m : MachineState) : Nat :=
  gpccrPpsBitsOfField (gpccrValue m &&& 0xF)

def gpccrL0gptszBits (m : MachineState) : Nat :=
  gpccrL0gptszBitsOfField ((gpccrValue m >>> 20) &&& 0xF)

/-- GPTBR_EL3 BADDR alignment mask: bits below x = Max(pps - l0gptsz + 2, 11)
    of the base address, expressed as BADDR low bits, are RES0. -/
def gptbrWritableMaskForGpccr (gpccr : UInt64) : UInt64 :=
  let pps := gpccrPpsBitsOfField (gpccr &&& 0xF)
  let l0 := gpccrL0gptszBitsOfField ((gpccr >>> 20) &&& 0xF)
  let x := Nat.max (pps + 2 - l0) 11
  if x <= 11 then gptbrFieldMask
  else
    gptbrFieldMask &&&
      ~~~(((1 : UInt64) <<< UInt64.ofNat (x - 11)) - 1)

def gptbrValue (m : MachineState) : UInt64 :=
  m.sys.fgt2.gptbrEl3 &&& gptbrWritableMaskForGpccr (gpccrValue m)

def gptbrBaseAddress (m : MachineState) : UInt64 :=
  gptbrValue m <<< 12

def gpcbwBwsizeValid (enc : UInt64) : Bool :=
  let e := enc &&& 7
  e == 0 || e == 1 || e == 2 || e == 4 || e == 6

def gpcbwBwstrideValid (enc : UInt64) : Bool :=
  let e := enc &&& 0x1F
  e == 0 || e == 2 || e == 4 || e == 6 || e == 7 ||
    e == 8 || e == 9 || e == 10 || e == 16

def gpcbwBwsizeBits (enc : UInt64) : Nat := 30 + (enc &&& 7).toNat
def gpcbwBwstrideBits (enc : UInt64) : Nat := 39 + (enc &&& 0x1F).toNat

/-- GPCRegistersConsistent partial model: validates PPS and, when GPCBW=1,
    GPCBW_EL3 BWSIZE/BWSTRIDE encodings, window base below stride and
    BWSIZE alignment. -/
def gpcrRegistersConsistent (m : MachineState) : Bool :=
  let gpccr := gpccrValue m
  if !gpccrPpsValid (gpccr &&& 0xF) then false
  else if (gpccr &&& gpccrGpcbwBit) == 0 then true
  else
    let bw := m.sys.fgt2.gpcbwEl3 &&& gpcbwFieldMask
    let bsize := (bw >>> 37) &&& 7
    let bstride := (bw >>> 32) &&& 0x1F
    let bwaddr := bw &&& 0x3FFFFFF
    if !gpcbwBwsizeValid bsize || !gpcbwBwstrideValid bstride then false
    else
      let strideVal : UInt64 :=
        (1 : UInt64) <<< UInt64.ofNat (40 + bstride.toNat)
      let bwaddrVal : UInt64 := bwaddr <<< 30
      if strideVal <= bwaddrVal then false
      else
        let alignBits := bsize.toNat
        let alignMask : UInt64 :=
          if alignBits == 0 then 0
          else ((1 : UInt64) <<< UInt64.ofNat alignBits) - 1
        (bwaddr &&& alignMask) == 0

/-- PAWithinGPCBypassWindow: compares PA bits [39+BWSTRIDE:30+BWSIZE]
    against GPCBW_EL3.BWADDR. -/
def paWithinGpcBypassWindow (m : MachineState) (pa : UInt64) : Bool :=
  let bw := m.sys.fgt2.gpcbwEl3 &&& gpcbwFieldMask
  let bsize := (bw >>> 37) &&& 7
  let bstride := (bw >>> 32) &&& 0x1F
  if !gpcbwBwsizeValid bsize || !gpcbwBwstrideValid bstride then false
  else
    let lo := bsize.toNat
    let hi := 9 + bstride.toNat
    let width := hi - lo + 1
    let mask : UInt64 :=
      ((1 : UInt64) <<< UInt64.ofNat width) - 1
    let paSlice := ((pa >>> 30) >>> UInt64.ofNat lo) &&& mask
    let bwAddr := bw &&& 0x3FFFFFF
    let bwSlice := (bwAddr >>> UInt64.ofNat lo) &&& mask
    paSlice == bwSlice

def gpcBypassWindowActive (m : MachineState) (pa : UInt64) : Bool :=
  (gpccrValue m &&& gpccrGpcbwBit) != 0 &&
    paWithinGpcBypassWindow m pa

/-- AbovePPS check using GPCCR_EL3.PPS[3:0] protected physical address size. -/
def gpccrAbovePps (m : MachineState) (pa : UInt64) : Bool :=
  let bits := gpccrPpsBits m
  if bits == 0 then true
  else (pa >>> UInt64.ofNat bits) != 0

def gpcEnabled (m : MachineState) : Bool :=
  (gpccrValue m &&& gpccrGpcBit) != 0

def gpcFaultRoutesToEl3 (m : MachineState) : Bool :=
  (m.sys.scrEl3 &&& scrGpfBit) != 0 && m.sys.currentEl != .el3

/-- FEAT_HDBSS hardware dirty state tracking structure registers. -/
def isHdbssSysReg : SysRegId → Bool
  | .hdbssbrEl2 | .hdbssprodEl2 => true
  | _ => false

def hdbssUndefinedAccess (m : MachineState) (id : SysRegId) : Bool :=
  if !isHdbssSysReg id then false
  else
    let el := m.sys.currentEl
    let nvx := effectiveHcrNvx m
    match el with
    | .el0 => true
    | .el1 => (nvx &&& (1 : UInt32)) == 0
    | .el2 => false
    | .el3 => false

def hdbssTrapTarget (m : MachineState) (id : SysRegId)
    (isWrite : Bool) : SysRegTrapTarget :=
  let el := m.sys.currentEl
  let nvx := effectiveHcrNvx m
  if !isHdbssSysReg id then .none
  else if el == .el1 then
    if (nvx &&& (1 : UInt32)) != 0 && (nvx &&& (4 : UInt32)) == 0 then
      .toEl2
    else .none
  else if el == .el2 then
    if (m.sys.scrEl3 &&& scrHdbssenBit) == 0 then .toEl3 else .none
  else .none

def hdbssBaddrMaskForSz (sz : UInt64) : UInt64 :=
  if sz == 0 then hdbssBaddrMask
  else if sz <= 9 then
    hdbssBaddrMask &&& ~~~(((1 : UInt64) <<< (sz + (12 : UInt64))) - 1)
  else hdbssBaddrMask

def hdbssbrWritableValue (v : UInt64) : UInt64 :=
  let sz := v &&& hdbssSzMask
  (v &&& hdbssBaddrMaskForSz sz) ||| sz

def hdbssBaseAddress (m : MachineState) : UInt64 :=
  hdbssbrWritableValue m.sys.fgt2.hdbssbrEl2 &&& hdbssBaddrMask

def hdbssEnabled (m : MachineState) : Bool :=
  (m.sys.scrEl3 &&& scrHdbssenBit) != 0

def hdbssVtcrEffective (m : MachineState) : Bool :=
  hdbssEnabled m && (m.sys.vtcrEl2 &&& vtcrEl2HdbssBit) != 0

def hdbssTranslationActive (m : MachineState) : Bool :=
  hdbssVtcrEffective m &&
    (m.sys.vtcrEl2 &&& vtcrEl2HaBit) != 0 &&
    (m.sys.vtcrEl2 &&& vtcrEl2HdBit) != 0

def hdbssProdFsc (m : MachineState) : UInt64 :=
  m.sys.fgt2.hdbssprodEl2 &&& hdbssProdFscMask

def hdbssProdIndex (m : MachineState) : UInt64 :=
  m.sys.fgt2.hdbssprodEl2 &&& hdbssProdIndexMask

/-- FEAT_SPMU fixed register subset. -/
def isSpmuReg : SysRegId → Bool
  | .spmaccessrEl1 | .spmaccessrEl2 | .spmaccessrEl3
  | .spmiidrEl1 | .spmdevarchEl1 | .spmdevaffEl1 | .spmcfgrEl1
  | .spmintensetEl1 | .spmintenclrEl1
  | .spmcrEl0 | .spmcntensetEl0 | .spmcntenclrEl0 | .spmovsclrEl0
  | .spmselrEl0 | .spmovssetEl0 | .spmscrEl1 | .spmrootcrEl3
  | .spmzrEl0 | .spmSpec _ _ => true
  | _ => false

def spmSelected (m : MachineState) : UInt64 :=
  (m.sys.fgt2.spmu.spmselrEl0 >>> UInt64.ofNat spmSelShift) &&& spmSelMask

def spmSelectedImplemented (m : MachineState) : Bool :=
  spmSelected m == 0

def spmBank (m : MachineState) : Nat :=
  (m.sys.fgt2.spmu.spmselrEl0 &&& spmBankMask).toNat

def spmCounterIndex (m : MachineState) (m0 : UInt32) : Nat :=
  spmBank m * 16 + m0.toNat

def spmCounterImplemented (m : MachineState) (idx : Nat) : Bool :=
  spmSelectedImplemented m && idx < 16

def spmCounterValue (m : MachineState) (idx : Nat) : UInt64 :=
  m.sys.fgt2.spmu.spmevcntr.getD idx 0

def spmEvTyperValue (m : MachineState) (idx : Nat) : UInt64 :=
  m.sys.fgt2.spmu.spmevtyper.getD idx 0

def spmEvFiltrValue (m : MachineState) (idx : Nat) : UInt64 :=
  m.sys.fgt2.spmu.spmevfiltr.getD idx 0

def spmEvFilt2RValue (m : MachineState) (idx : Nat) : UInt64 :=
  m.sys.fgt2.spmu.spmevfilt2r.getD idx 0

def spmSetCounterValue (m : MachineState) (idx : Nat) (v : UInt64) : MachineState :=
  if idx < 16 then
    { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with spmu :=
        { m.sys.fgt2.spmu with
          spmevcntr := pmuListSetAux m.sys.fgt2.spmu.spmevcntr idx v } } } }
  else m

def spmSetEvTyperValue (m : MachineState) (idx : Nat) (v : UInt64) : MachineState :=
  if idx < 16 then
    { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with spmu :=
        { m.sys.fgt2.spmu with
          spmevtyper := pmuListSetAux m.sys.fgt2.spmu.spmevtyper idx v } } } }
  else m

def spmSetEvFiltrValue (m : MachineState) (idx : Nat) (v : UInt64) : MachineState :=
  if idx < 16 then
    { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with spmu :=
        { m.sys.fgt2.spmu with
          spmevfiltr := pmuListSetAux m.sys.fgt2.spmu.spmevfiltr idx v } } } }
  else m

def spmSetEvFilt2RValue (m : MachineState) (idx : Nat) (v : UInt64) : MachineState :=
  if idx < 16 then
    { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with spmu :=
        { m.sys.fgt2.spmu with
          spmevfilt2r := pmuListSetAux m.sys.fgt2.spmu.spmevfilt2r idx v } } } }
  else m

private def spmZeroCountersAux (mask : UInt64) : List UInt64 → Nat → List UInt64
  | [], _ => []
  | x :: xs, i =>
      (if ((mask >>> UInt64.ofNat i) &&& 1) != 0 then 0 else x) ::
        spmZeroCountersAux mask xs (i + 1)

/-- Zero counters selected by a SPMZR_EL0 write mask. -/
def spmZeroCounters (cs : List UInt64) (mask : UInt64) : List UInt64 :=
  spmZeroCountersAux mask cs 0

def spmAccessPair (reg sel : UInt64) : UInt64 :=
  if sel == 0 then reg &&& spmAccessrWritableMask else 0

def spmAccessAllowed (m : MachineState) (reg : UInt64)
    (isWrite : Bool) : Bool :=
  let pair := spmAccessPair reg (spmSelected m)
  if isWrite then pair == 3 else pair != 0

def spmMdcr2EnSpm (m : MachineState) : Bool :=
  (m.sys.mdcrEl2 &&& mdcrEl2EnSpmBit) != 0

def spmMdcr3EnPm2 (m : MachineState) : Bool :=
  (m.sys.mdcrEl3 &&& mdcrEl3EnPm2Bit) != 0

def spmMdscrEnSpm (m : MachineState) : Bool :=
  (m.sys.mdscrEl1 &&& dbgMdscrEnSpmBit) != 0

def spmUsesAccessR1 : SysRegId → Bool
  | .spmcrEl0 | .spmcntensetEl0 | .spmcntenclrEl0
  | .spmovssetEl0 | .spmovsclrEl0 | .spmzrEl0
  | .spmSpec .evcntr _ | .spmSpec .evtyper _
  | .spmSpec .evfiltr _ | .spmSpec .evfilt2r _ => true
  | _ => false

def spmUsesAccessR2 : SysRegId → Bool
  | .spmcrEl0 | .spmcntensetEl0 | .spmcntenclrEl0
  | .spmovssetEl0 | .spmovsclrEl0 | .spmzrEl0 | .spmSpec _ _
  | .spmintensetEl1 | .spmintenclrEl1
  | .spmcfgrEl1 | .spmiidrEl1 | .spmdevarchEl1 | .spmdevaffEl1
  | .spmscrEl1 => true
  | _ => false

def spmUndefinedAccess (m : MachineState) (id : SysRegId)
    (isWrite : Bool) : Bool :=
  if !isSpmuReg id then false
  else
    let el := m.sys.currentEl
    match id with
    | .spmaccessrEl1 => el == .el0
    | .spmaccessrEl2 =>
        if el == .el0 then true
        else if el == .el1 then
          (effectiveHcrNvx m &&& (1 : UInt32)) == 0
        else false
    | .spmaccessrEl3 | .spmrootcrEl3 => el != .el3
    | .spmscrEl1 => m.sys.security != .secure || el == .el0
    | .spmcfgrEl1 | .spmiidrEl1 | .spmdevarchEl1 | .spmdevaffEl1
    | .spmintensetEl1 | .spmintenclrEl1 => el == .el0
    | .spmSpec .cgcr _ => el == .el0
    | _ => false

def spmTrapTarget (m : MachineState) (id : SysRegId)
    (isWrite : Bool) : SysRegTrapTarget :=
  let el := m.sys.currentEl
  let r1 := m.sys.fgt2.spmu.spmaccessrEl1
  let r2 := m.sys.fgt2.spmu.spmaccessrEl2
  let r3 := m.sys.fgt2.spmu.spmaccessrEl3
  if !isSpmuReg id then .none
  else if id == .spmrootcrEl3 then
    if el == .el3 && isWrite &&
        fgtTrapBitSet m.sys.fgwte3El3 spmrootcrFgwte3Bit
    then .toEl3 else .none
  else if id == .spmaccessrEl3 then .none
  else if id == .spmaccessrEl2 then
    if el == .el1 then
      if (effectiveHcrNvx m &&& (1 : UInt32)) != 0 then .toEl2 else .none
    else if el == .el2 then
      if !spmMdcr3EnPm2 m then .toEl3 else .none
    else .none
  else if id == .spmaccessrEl1 then
    if el == .el1 then
      if fgt2Active m && fgt2SystemRegTrapBit m id isWrite then .toEl2
      else if !spmMdcr2EnSpm m then .toEl2
      else if !spmMdcr3EnPm2 m then .toEl3 else .none
    else if el == .el2 then
      if !spmMdcr3EnPm2 m then .toEl3 else .none
    else .none
  else
    let usesR1 := spmUsesAccessR1 id
    let usesR2 := spmUsesAccessR2 id
    let tge := (m.sys.hcrEl2 &&& hcrTgeBit) != 0
    match el with
    | .el0 =>
        let block1 := usesR1 && !spmAccessAllowed m r1 isWrite
        if !spmMdscrEnSpm m then (if tge then .toEl2 else .toEl1)
        else if !elIsInHost m .el0 && block1 then
          (if tge then .toEl2 else .toEl1)
        else if fgt2Active m && fgt2SystemRegTrapBit m id isWrite then .toEl2
        else if !spmMdcr2EnSpm m then .toEl2
        else if usesR2 && !spmAccessAllowed m r2 isWrite then .toEl2
        else if !spmMdcr3EnPm2 m then .toEl3
        else if usesR2 && !spmAccessAllowed m r3 isWrite then .toEl3
        else .none
    | .el1 =>
        if fgt2Active m && fgt2SystemRegTrapBit m id isWrite then .toEl2
        else if !spmMdcr2EnSpm m then .toEl2
        else if usesR2 && !spmAccessAllowed m r2 isWrite then .toEl2
        else if !spmMdcr3EnPm2 m then .toEl3
        else if usesR2 && !spmAccessAllowed m r3 isWrite then .toEl3
        else .none
    | .el2 =>
        if !spmMdcr3EnPm2 m then .toEl3
        else if usesR2 && !spmAccessAllowed m r3 isWrite then .toEl3
        else .none
    | .el3 => .none

def isTrfcrReg : SysRegId → Bool
  | .trfcrEl1 | .trfcrEl2 | .trfcrEl12 => true
  | _ => false

/-- Architectural UNDEFINED access checks for FEAT_TRF TRFCR registers:
    EL0 has no access, TRFCR_EL2/TRFCR_EL12 at EL1 require Effective
    HCR_EL2.NVx bit 0 set, and TRFCR_EL12 requires ELIsInHost(EL2). -/
def trfcrUndefinedAccess (m : MachineState) (id : SysRegId) : Bool :=
  let el := m.sys.currentEl
  let nvx := effectiveHcrNvx m
  match id with
  | .trfcrEl1 => el == .el0
  | .trfcrEl2 =>
      if el == .el0 then true
      else if el == .el1 then (nvx &&& (1 : UInt32)) == 0
      else false
  | .trfcrEl12 =>
      if el == .el0 then true
      else if el == .el1 then (nvx &&& (1 : UInt32)) == 0
      else if el == .el2 || el == .el3 then !effectiveHcrE2H m
      else true
  | _ => false

/-- TRFCR access traps: MDCR_EL2.TTRF traps EL1 to EL2, MDCR_EL3.TTRF
    traps EL1/EL2 to EL3, and EL1 TRFCR_EL2/EL12 accesses trap to EL2 under
    Effective HCR_EL2.NVx bit 0. -/
def trfcrTrapTarget (m : MachineState) (id : SysRegId) : SysRegTrapTarget :=
  let el := m.sys.currentEl
  let nvx := effectiveHcrNvx m
  let ttrf2 := (m.sys.mdcrEl2 &&& mdcrEl2TtrfBit) != 0
  let ttrf3 := (m.sys.mdcrEl3 &&& mdcrEl3TtrfBit) != 0
  if id == .trfcrEl1 then
    if el == .el1 then
      if ttrf2 then .toEl2 else if ttrf3 then .toEl3 else .none
    else if el == .el2 then
      if ttrf3 then .toEl3 else .none
    else .none
  else if el == .el1 && (nvx &&& (1 : UInt32)) != 0 then .toEl2
  else if el == .el2 && ttrf3 then .toEl3
  else .none

def isTrcitecrReg : SysRegId → Bool
  | .trcitecrEl1 | .trcitecrEl2 | .trcitecrEl12 => true
  | _ => false

/-- Architectural UNDEFINED access checks for FEAT_ITE TRCITECR registers:
    EL0 has no access, EL1 TRCITECR_EL2/EL12 require Effective HCR_EL2.NVx
    bit 0 set, and TRCITECR_EL12 requires ELIsInHost(EL2). -/
def trcitecrUndefinedAccess (m : MachineState) (id : SysRegId) : Bool :=
  let el := m.sys.currentEl
  let nvx := effectiveHcrNvx m
  match id with
  | .trcitecrEl1 => el == .el0
  | .trcitecrEl2 =>
      if el == .el0 then true
      else if el == .el1 then (nvx &&& (1 : UInt32)) == 0
      else false
  | .trcitecrEl12 =>
      if el == .el0 then true
      else if el == .el1 then (nvx &&& (1 : UInt32)) == 0
      else if el == .el2 || el == .el3 then !effectiveHcrE2H m
      else true
  | _ => false

/-- TRCITECR access traps: MDCR_EL3.EnITE==0 traps EL1/EL2 accesses to EL3,
    EL1 TRCITECR_EL2/EL12 NVx traps go to EL2, and EL2-host TRCITECR_EL12
    honours EnITE. FGT2 bit 20 is applied by the generic FGT2 wrapper. -/
def trcitecrTrapTarget (m : MachineState) (id : SysRegId) :
    SysRegTrapTarget :=
  let el := m.sys.currentEl
  let nvx := effectiveHcrNvx m
  let enIt := (m.sys.mdcrEl3 &&& mdcrEl3EnItBit) != 0
  if id == .trcitecrEl1 then
    if (el == .el1 || el == .el2) && !enIt then .toEl3 else .none
  else if id == .trcitecrEl2 then
    if el == .el1 && (nvx &&& (1 : UInt32)) != 0 then .toEl2
    else if el == .el2 && !enIt then .toEl3
    else .none
  else if id == .trcitecrEl12 then
    if el == .el1 && (nvx &&& (1 : UInt32)) != 0 then .toEl2
    else if el == .el2 && effectiveHcrE2H m && !enIt then .toEl3
    else .none
  else .none

/-- MDCR_EL2/MDCR_EL3 debug-register access trap target. TDOSA controls the
    OS Lock registers; TDA controls general debug registers; MDCR_EL2.TDE
    traps both classes. TDCC controls DCC registers. EL2 traps take priority
    over EL3. -/
def mdcrDebugTrapTarget? (m : MachineState) (id : SysRegId) :
    Option SysRegTrapTarget :=
  let el := m.sys.currentEl
  if isDccSysReg id then
    match dccTrapTarget m id with
    | .toEl1 => some .toEl1
    | .toEl2 => some .toEl2
    | .toEl3 => some .toEl3
    | .none => none
  else if id == .mdrarEl1 then
    if (el == .el0 || el == .el1) &&
        ((m.sys.mdcrEl2 &&& (mdcrTdraBit ||| mdcrTdeBit)) != 0 ||
          effectiveTge m) then some .toEl2
    else if el != .el3 &&
        (m.sys.mdcrEl3 &&& mdcrTdaBit) != 0 then some .toEl3
    else none
  else if id == .dbgvcr32El2 then
    if el != .el3 && (m.sys.mdcrEl3 &&& mdcrTdaBit) != 0 then some .toEl3
    else none
  else if (id == .mdselrEl1 || id == .mdstepopEl1) && el != .el3 && el != .el0 then
    let enableBit : UInt64 :=
      if id == .mdselrEl1 then mdcrEl3EbweBit else mdcrEl3EnStepopBit
    if el == .el1 &&
        ((m.sys.mdcrEl2 &&& (mdcrTdaBit ||| mdcrTdeBit)) != 0 ||
          effectiveTge m) then some .toEl2
    else if (m.sys.mdcrEl3 &&& enableBit) == 0 then some .toEl3
    else if (m.sys.mdcrEl3 &&& mdcrTdaBit) != 0 then some .toEl3
    else none
  else if isDebugOsLockReg id then
    if (el == .el0 || el == .el1) &&
        ((m.sys.mdcrEl2 &&& (mdcrTdosaBit ||| mdcrTdeBit)) != 0 ||
          effectiveTge m) then some .toEl2
    else if el != .el3 &&
        (m.sys.mdcrEl3 &&& mdcrTdosaBit) != 0 then some .toEl3
    else none
  else if isGeneralDebugReg id then
    if (el == .el0 || el == .el1) &&
        ((m.sys.mdcrEl2 &&& (mdcrTdaBit ||| mdcrTdeBit)) != 0 ||
          effectiveTge m) then some .toEl2
    else if el != .el3 &&
        (m.sys.mdcrEl3 &&& mdcrTdaBit) != 0 then some .toEl3
    else none
  else none

/-- FEAT_S1PIE / FEAT_S1POE system registers. -/
def isPieSysReg : SysRegId → Bool
  | .tcr2El1 | .tcr2El2 | .tcr2El12
  | .pirEl1 | .pire0El1 | .porEl0 | .porEl1
  | .pirEl12 | .pire0El12 | .porEl12
  | .pirEl2 | .pire0El2 | .porEl2
  | .pirEl3 | .porEl3 | .s2pirEl2 | .s2porEl1 => true
  | _ => false

/-- Access trap target for FEAT_S1PIE/FEAT_S1POE registers, covering
    SCR_EL3.PIEn/TCR2En gating, CPACR_EL1.E0POE, HCR_EL2.TVM/TRVM and EL12
    aliases. Fine-grained traps are applied by sysRegTrapTarget on top. -/
def pieSysRegTrapTarget (m : MachineState) (id : SysRegId)
    (isWrite : Bool) : SysRegTrapTarget :=
  let el := m.sys.currentEl
  let pien := (m.sys.scrEl3 &&& scrPienBit) != 0
  let tcr2en := (m.sys.scrEl3 &&& scrTcr2enBit) != 0
  if !isPieSysReg id then .none
  else match id with
  | .tcr2El1 =>
      if el == .el0 then .toEl1
      else if el == .el1 then
        let tvm := (m.sys.hcrEl2 &&& hcrTvmBit) != 0
        let trvm := (m.sys.hcrEl2 &&& hcrTrvmBit) != 0
        if (isWrite && tvm) || (!isWrite && trvm) then .toEl2
        else if !isHcrxEl2Enabled m ||
            (m.sys.hcrxEl2 &&& hcrxTcr2enBit) == 0 then .toEl2
        else if !tcr2en then .toEl3
        else .none
      else if el == .el2 then if !tcr2en then .toEl3 else .none
      else .none
  | .tcr2El2 =>
      if el != .el3 && !tcr2en then .toEl3
      else if el == .el0 || el == .el1 then .toEl2
      else .none
  | .tcr2El12 | .pirEl12 | .pire0El12 | .porEl12 =>
      if el == .el0 then .toEl1
      else if el == .el1 then
        if effectiveHcrNvx m == (5 : UInt32) then .none else .toEl2
      else .none
  | .porEl0 =>
      if el == .el0 then
        if elIsInHost m .el0 then .none
        else
          let tvm := (m.sys.hcrEl2 &&& hcrTvmBit) != 0
          let trvm := (m.sys.hcrEl2 &&& hcrTrvmBit) != 0
          if (isWrite && tvm) || (!isWrite && trvm) then .toEl2
          else if (m.sys.cpacrEl1 &&& cpacrE0poeBit) == 0 then
            if effectiveTge m then .toEl2 else .toEl1
          else if !pien then .toEl3
          else .none
      else if (el == .el1 || el == .el2) && !pien then .toEl3
      else .none
  | .pirEl1 | .pire0El1 | .porEl1 =>
      if el == .el0 then .toEl1
      else if el == .el1 then
        let tvm := (m.sys.hcrEl2 &&& hcrTvmBit) != 0
        let trvm := (m.sys.hcrEl2 &&& hcrTrvmBit) != 0
        if (isWrite && tvm) || (!isWrite && trvm) then .toEl2
        else if !pien then .toEl3
        else .none
      else if el == .el2 then if !pien then .toEl3 else .none
      else .none
  | .pirEl2 | .pire0El2 | .porEl2 =>
      if el != .el3 && !pien then .toEl3
      else if el == .el0 || el == .el1 then .toEl2
      else .none
  | .pirEl3 =>
      if el != .el3 then .toEl3
      else if isWrite && fgtTrapBitSet m.sys.fgwte3El3 14 then .toEl3
      else .none
  | .porEl3 => if el != .el3 then .toEl3 else .none
  | .s2pirEl2 =>
      if el != .el3 && !pien then .toEl3
      else if el == .el0 || el == .el1 then .toEl2
      else .none
  | .s2porEl1 =>
      if el == .el0 then .toEl1
      else if el == .el1 then
        let tvm := (m.sys.hcrEl2 &&& hcrTvmBit) != 0
        let trvm := (m.sys.hcrEl2 &&& hcrTrvmBit) != 0
        if (isWrite && tvm) || (!isWrite && trvm) then .toEl2
        else if !pien then .toEl3
        else .none
      else .none
  | _ => .none

def isScxtnumReg : SysRegId → Bool
  | .scxtnumEl0 | .scxtnumEl1 | .scxtnumEl2 | .scxtnumEl3 => true
  | _ => false

def scxtnumClassTarget (el : ExceptionLevel) (id : SysRegId) : SysRegTrapTarget :=
  match id with
  | .scxtnumEl0 => .none
  | .scxtnumEl1 => if el == .el0 then .toEl1 else .none
  | .scxtnumEl2 =>
      if el == .el0 || el == .el1 then .toEl2 else .none
  | .scxtnumEl3 => if el == .el3 then .none else .toEl3
  | _ => .none

def scxtnumTrapTarget (m : MachineState) (id : SysRegId) : SysRegTrapTarget :=
  let el := m.sys.currentEl
  if (el == .el0 || el == .el1) &&
      (m.sys.hcrEl2 &&& hcrEnscxtBit) == 0 then .toEl2
  else if el != .el3 && (m.sys.scrEl3 &&& scrEnscxtBit) == 0 then .toEl3
  else scxtnumClassTarget el id

/-- Mask registers controlled by SCR_EL3.SRMASKEn. -/
def isSrmaskReg : SysRegId → Bool
  | .cpacrmaskEl1 | .sctlrMaskEl1 | .sctlr2MaskEl1 | .tcrMaskEl1
  | .tcr2MaskEl1 | .actlrMaskEl1 => true
  | _ => false

/-- Modeled SCR_EL3.TID3 ID group 3 registers (EL1 and EL2 reads). -/
def isScrTid3Reg : SysRegId → Bool
  | .idPfr0El1 | .idAa64Pfr0El1 | .idAa64Mmfr0El1 | .idAa64Isar0El1
  | .idAa64Mmfr3El1 | .idAa64Pfr1El1 | .idAa64Dfr0El1 | .idAa64Dfr1El1 | .idAa64Dfr2El1
  | .idAa64Isar1El1 | .idAa64Isar2El1 | .idAa64Pfr2El1
  | .idAa64Isar3El1 | .idAa64Mmfr4El1 | .idAa64Mmfr1El1
  | .idAa64Mmfr2El1 | .idAa64Zfr0El1 | .idAa64Smfr0El1
  | .idAa64Afr0El1 | .idAa64Afr1El1 | .idAfr0El1 | .idAa64Fpfr0El1
  | .mvfr0El1 | .mvfr1El1 | .mvfr2El1
  | .idPfr1El1
  | .idPfr2El1
  | .idDfr0El1
  | .idDfr1El1
  | .idMmfr0El1
  | .idMmfr1El1
  | .idMmfr2El1
  | .idMmfr3El1
  | .idMmfr4El1
  | .idMmfr5El1
  | .idIsar0El1
  | .idIsar1El1
  | .idIsar2El1
  | .idIsar3El1
  | .idIsar4El1
  | .idIsar5El1
  | .idIsar6El1 => true
  | _ => false

def tpidr2TrapTarget (m : MachineState) : SysRegTrapTarget :=
  let el := m.sys.currentEl
  if el != .el3 && (m.sys.scrEl3 &&& scrEntp2Bit) == 0 then .toEl3
  else if el == .el0 then
    let host := elIsInHost m .el0
    let sctlr := if host then m.sys.sctlrEl2 else m.sys.sctlrEl1
    if (sctlr &&& sctlrEntp2Bit) == 0 then
      if host || effectiveTge m then .toEl2 else .toEl1
    else .none
  else .none

def isAmuSysReg : SysRegId → Bool
  | .amcrEl0 | .amcfgrEl0 | .amcgcrEl0 | .amuserenrEl0
  | .amcntenclr0El0 | .amcntenset0El0 | .amcntenclr1El0 | .amcntenset1El0
  | .amevcntr0 _ | .amevtyper0 _ | .amevcntr1 _ | .amevtyper1 _
  | .amcg1idrEl0 => true
  | _ => false

def isAmuVoffSysReg : SysRegId → Bool
  | .amevcntvoff0 _ | .amevcntvoff1 _ => true
  | _ => false

/-- Architectural UNDEFINED access checks for FEAT_AMUv1 registers: writes to
    read-only configuration/group-0 event-type registers, EL0 writes to
    AMUSERENR_EL0, non-highest-EL writes to the control/counter registers,
    and accesses to non-existent counter/event-type indices. -/
def amuUndefinedAccess (m : MachineState) (id : SysRegId)
    (isWrite : Bool) : Bool :=
  let el := m.sys.currentEl
  if isAmuVoffSysReg id then
    match id with
    | .amevcntvoff0 n =>
        n.toNat >= amuGroup0CounterCount || n.toNat == 1 ||
          (el != .el2 && el != .el3)
    | .amevcntvoff1 n =>
        n.toNat >= amuGroup1CounterCount || (el != .el2 && el != .el3)
    | _ => false
  else if !isAmuSysReg id then false
  else match id with
  | .amcfgrEl0 | .amcgcrEl0 | .amcg1idrEl0 => isWrite
  | .amuserenrEl0 => isWrite && el == .el0
  | .amevtyper0 n => n.toNat >= amuGroup0CounterCount || isWrite
  | .amevcntr0 n =>
      n.toNat >= amuGroup0CounterCount || (isWrite && el != .el3)
  | .amevcntr1 n | .amevtyper1 n =>
      n.toNat >= amuGroup1CounterCount || (isWrite && el != .el3)
  | .amcrEl0 | .amcntenclr0El0 | .amcntenset0El0
  | .amcntenclr1El0 | .amcntenset1El0 => isWrite && el != .el3
  | _ => false

/-- Whether EL0/EL1 AMEVCNTR reads subtract the FEAT_AMUv1p1 virtual offset:
    HCR_EL2.AMVOFFEN and SCR_EL3.AMVOFFEN must be set and the effective
    {E2H, TGE} pair must not be {1, 1}. -/
def amuVirtualOffsetActive (m : MachineState) : Bool :=
  (m.sys.hcrEl2 &&& hcrAmvoffenBit) != 0 &&
    (m.sys.scrEl3 &&& scrAmvoffenBit) != 0 &&
    !(effectiveHcrE2H m && effectiveTge m)

def amuHafgrtrReadTrapBit (m : MachineState) (id : SysRegId) : Bool :=
  let r := m.sys.fgt2.hafgrtrEl2
  let bitSet (b : Nat) : Bool := ((r >>> UInt64.ofNat b) &&& 1) != 0
  match id with
  | .amevcntr0 n =>
      if n.toNat < amuGroup0CounterCount then bitSet (n.toNat + 1) else false
  | .amevcntr1 n =>
      if n.toNat < amuGroup1CounterCount then bitSet (18 + 2 * n.toNat) else false
  | .amevtyper1 n =>
      if n.toNat < amuGroup1CounterCount then bitSet (19 + 2 * n.toNat) else false
  | .amcntenclr0El0 | .amcntenset0El0 => bitSet 16
  | .amcntenclr1El0 | .amcntenset1El0 => bitSet 17
  | _ => false

/-- Trap target for FEAT_AMUv1 registers: AMUSERENR_EL0.EN user-access trap,
    CPTR_EL2/CPTR_EL3.TAM activity-monitor traps, and HAFGRTR_EL2 fine-grained
    read traps. -/
def amuTrapTarget (m : MachineState) (id : SysRegId)
    (isWrite : Bool) : SysRegTrapTarget :=
  let el := m.sys.currentEl
  let en := (m.sys.pmuEvents.amUserEnrEl0 &&& amuAmuserenrEnBit) != 0
  if !isAmuSysReg id then .none
  else if el == .el0 && id != .amuserenrEl0 && !en then
    if effectiveTge m then .toEl2 else .toEl1
  else if (el == .el0 || el == .el1) &&
      (m.sys.cptrEl2 &&& cptrTamBit) != 0 then .toEl2
  else if (el == .el0 || el == .el1) && !isWrite &&
      fgtActive m && amuHafgrtrReadTrapBit m id then .toEl2
  else if el != .el3 && (m.sys.cptrEl3 &&& cptrTamBit) != 0 then .toEl3
  else .none

/-- FEAT_AMUv1p1 virtual offset register access: EL2 accesses trap to EL3
    when SCR_EL3.AMVOFFEN=0 or CPTR_EL3.TAM=1; EL0/EL1 accesses are handled
    as UNDEFINED by `amuUndefinedAccess`. -/
def amuVoffTrapTarget (m : MachineState) (id : SysRegId) : SysRegTrapTarget :=
  let el := m.sys.currentEl
  if !isAmuVoffSysReg id || el == .el3 then .none
  else if el == .el2 then
    if (m.sys.scrEl3 &&& scrAmvoffenBit) == 0 ||
        (m.sys.cptrEl3 &&& cptrTamBit) != 0 then .toEl3
    else .none
  else .none

def isMpamSysReg : SysRegId → Bool
  | .mpamidrEl1 | .mpam0El1 | .mpam1El1 | .mpamSmEl1
  | .mpam2El2 | .mpam3El3 | .mpamHcrEl2 | .mpamVpmvEl2 => true
  | .mpamVpm n => n <= 7
  | _ => false

def isMpamVpmSysReg : SysRegId → Bool
  | .mpamVpm n => n <= 7
  | .mpamVpmvEl2 => true
  | _ => false

/-- Architectural UNDEFINED access checks for FEAT_MPAM v1.0 registers:
    EL0 cannot access MPAM registers, MPAMIDR_EL1 is read-only, MPAM2_EL2/
    MPAMHCR_EL2/MPAMVPM*_EL2 are EL2+ only, and MPAM3_EL3 is EL3-only. -/
def mpamUndefinedAccess (m : MachineState) (id : SysRegId)
    (isWrite : Bool) : Bool :=
  let el := m.sys.currentEl
  match id with
  | .mpamidrEl1 => isWrite || el == .el0
  | .mpam0El1 | .mpam1El1 | .mpamSmEl1 => el == .el0
  | .mpamVpm n =>
      n <= 7 &&
        (el == .el0 ||
          (el == .el1 && (effectiveHcrNvx m &&& (1 : UInt32)) == 0))
  | .mpamVpmvEl2 =>
      el == .el0 ||
        (el == .el1 && (effectiveHcrNvx m &&& (1 : UInt32)) == 0)
  | .mpam2El2 | .mpamHcrEl2 => el == .el0 || el == .el1
  | .mpam3El3 => el != .el3
  | _ => false

/-- FEAT_MPAM v1.0 access trap target: MPAM3_EL3.TRAPLOWER traps lower-EL
    accesses to EL3; otherwise MPAMHCR_EL2.TRAP_MPAMIDR_EL1 and MPAM2_EL2
    TRAPMPAM0EL1/TRAPMPAM1EL1/EnMPAMSM trap EL1 accesses to EL2. -/
def mpamTrapTarget (m : MachineState) (id : SysRegId) : SysRegTrapTarget :=
  let el := m.sys.currentEl
  let mpam3 := m.sys.fgt2.mpam3El3
  let mpam2 := m.sys.fgt2.mpam2El2
  let trapLower := (mpam3 &&& mpam3TrapLowerBit) != 0
  if !isMpamSysReg id || el == .el3 then .none
  else if isMpamVpmSysReg id then
    if el == .el1 then
      let nvx := effectiveHcrNvx m
      if (nvx &&& (4 : UInt32)) != 0 then .none
      else if (nvx &&& (1 : UInt32)) != 0 then
        if trapLower then .toEl3 else .toEl2
      else .none
    else if el == .el2 then
      if trapLower then .toEl3 else .none
    else .none
  else if trapLower then .toEl3
  else if el == .el1 && id == .mpamidrEl1 then
    if (m.sys.fgt2.mpamHcrEl2 &&& mpamHcrTrapIdrBit) != 0 then .toEl2 else .none
  else if el == .el1 && id == .mpam0El1 then
    if (mpam2 &&& mpam2TrapMpam0Bit) != 0 then .toEl2 else .none
  else if el == .el1 && id == .mpam1El1 then
    if (mpam2 &&& mpam2TrapMpam1Bit) != 0 then .toEl2 else .none
  else if el == .el1 && id == .mpamSmEl1 then
    if (mpam2 &&& mpam2EnMpamSmBit) == 0 then .toEl2 else .none
  else .none

def isBrbSysReg : SysRegId → Bool
  | .brbcrEl1 | .brbcrEl2 | .brbfcrEl1 | .brbidr0El1 | .brbtsEl1
  | .brbInj _ | .brbRec _ _ => true
  | _ => false

/-- Architectural UNDEFINED access checks for FEAT_BRBE registers: EL0 has no
    access, BRBIDR0_EL1 is read-only, BRBCR_EL2 is EL2+ only, and BRBCR_EL1/
    BRBFCR_EL1/BRBTS_EL1 are EL1+ only. -/
def brbUndefinedAccess (m : MachineState) (id : SysRegId)
    (isWrite : Bool) : Bool :=
  let el := m.sys.currentEl
  match id with
  | .brbcrEl1 | .brbfcrEl1 | .brbtsEl1 | .brbInj _ => el == .el0
  | .brbidr0El1 | .brbRec _ _ => isWrite || el == .el0
  | .brbcrEl2 => el == .el0 || el == .el1
  | _ => false

/-- FEAT_FGT HDFGRTR_EL2/HDFGWTR_EL2 active-low traps for EL1 BRBE accesses:
    nBRBCTL bit 60 (BRBCR_EL1/BRBFCR_EL1), nBRBIDR bit 59 (BRBIDR0_EL1 read)
    and nBRBDATA bit 61 (BRBTS_EL1). -/
def brbFgtTrapsToEl2 (m : MachineState) (id : SysRegId)
    (isWrite : Bool) : Bool :=
  if m.sys.currentEl != .el1 || !fgtActive m then false
  else
    let nBit? : Option Nat :=
      match id with
      | .brbidr0El1 => if isWrite then none else some brbHdfgrtrBrbidrBit
      | .brbtsEl1 | .brbInj _ => some brbHdfgrtrBrbdataBit
      | .brbRec _ _ =>
          if isWrite then none else some brbHdfgrtrBrbdataBit
      | .brbcrEl1 | .brbfcrEl1 => some brbHdfgrtrBrbctlBit
      | _ => none
    match nBit? with
    | some b =>
        let reg := if isWrite then m.sys.hdfgwtrEl2 else m.sys.hdfgrtrEl2
        ((reg >>> UInt64.ofNat b) &&& 1) == 0
    | none => false

def brbSbrbeTrapsToEl3 (m : MachineState) : Bool :=
  let sbrbe := (m.sys.mdcrEl3 >>> UInt64.ofNat brbSbrbeShift) &&& 3
  if sbrbe == 3 then false
  else if sbrbe == 0 || sbrbe == 2 then true
  else m.sys.security == .secure

/-- FEAT_BRBE access trap target: FGT EL1 traps to EL2 take priority over
    MDCR_EL3.SBRBE traps to EL3. -/
def brbTrapTarget (m : MachineState) (id : SysRegId)
    (isWrite : Bool) : SysRegTrapTarget :=
  let el := m.sys.currentEl
  if !isBrbSysReg id || el == .el3 then .none
  else if brbFgtTrapsToEl2 m id isWrite then .toEl2
  else if brbSbrbeTrapsToEl3 m then .toEl3
  else .none

/-- BranchRecordAllowed(): BRBCR/BRBFCR/SBRBE enable and PAUSED checks. -/
def brbBranchRecordAllowed (m : MachineState) (el : ExceptionLevel) : Bool :=
  let p := m.sys.fgt2
  let sbrbe := (m.sys.mdcrEl3 >>> UInt64.ofNat brbSbrbeShift) &&& 3
  if (p.brbfcrEl1 &&& 0x80) != 0 then false
  else if el == .el3 then false
  else if sbrbe == 0 || sbrbe == 2 then false
  else if m.sys.security == .secure && sbrbe == 1 then false
  else match el with
    | .el0 =>
        if effectiveTge m then (p.brbcrEl2 &&& 1) != 0
        else (p.brbcrEl1 &&& 1) != 0
    | .el1 => (p.brbcrEl1 &&& 2) != 0
    | .el2 => (p.brbcrEl2 &&& 2) != 0
    | .el3 => false

/-- FilterBranchRecord() for modeled branch type encodings. -/
def brbFilterBranchRecord (fcr : UInt64) (typeBits : UInt64) : Bool :=
  let bit? : Option Nat :=
    match typeBits with
    | 0 => some 17
    | 1 => some 18
    | 2 => some 21
    | 3 => some 20
    | 5 => some 19
    | 8 => some 22
    | _ => none
  match bit? with
  | none => true
  | some b =>
      let field := ((fcr >>> UInt64.ofNat b) &&& 1) != 0
      let eni := ((fcr >>> 16) &&& 1) != 0
      field != eni

def brbCycleCountingEnabled (m : MachineState) : Bool :=
  let p := m.sys.fgt2
  (p.brbcrEl2 &&& 8) != 0 && (p.brbcrEl1 &&& 8) != 0

/-- Build a BRBINF record for a branch event; cycle-count field is encoded
    as 0 when counting is enabled and CCU=1 when disabled. -/
def brbBranchRecordInf (m : MachineState) (typeBits : UInt64)
    (valid : UInt64) : UInt64 :=
  let ccField : UInt64 := if brbCycleCountingEnabled m then 0 else (1 : UInt64) <<< 46
  let elBits : UInt64 :=
    match m.sys.currentEl with
    | .el0 => 0
    | .el1 => 1
    | .el2 => 2
    | .el3 => 3
  ccField ||| ((typeBits &&& 0x3F) <<< 8) ||| (elBits <<< 6) ||| (valid &&& 3)

/-- Append a branch record when recording is allowed and the BRBFCR filter
    accepts the branch type/value. -/
def brbRecordBranchState (m : MachineState) (mAfter : MachineState)
    (typeBits : UInt64) (source target : UInt64) : MachineState :=
  if !brbBranchRecordAllowed m m.sys.currentEl then mAfter
  else if !brbFilterBranchRecord m.sys.fgt2.brbfcrEl1 typeBits then mAfter
  else
    let inf := brbBranchRecordInf m typeBits 3
    let b := mAfter.sys.fgt2.brbe
    let b' := brbShiftRecordBuffer b inf source target
    { mAfter with sys := { mAfter.sys with fgt2 :=
        { mAfter.sys.fgt2 with brbe := b' } } }

/-- BRB IALL/INJ instruction trap target (EL1 FGT HFGITR active-low bits,
    then MDCR_EL3.SBRBE). -/
def brbInstructionTrapTarget (m : MachineState) (isInj : Bool) :
    Option ExceptionLevel :=
  let bit := if isInj then brbFgtNbrbInjBit else brbFgtNbrbIallBit
  if m.sys.currentEl == .el3 then none
  else if m.sys.currentEl == .el1 && fgtActive m && !hfgitrBit m bit then
    some .el2
  else if brbSbrbeTrapsToEl3 m then some .el3
  else none


/-- FEAT_PMUv3_SS effective capture mode selected through MDCR_EL3.PMSSE,
    MDCR_EL2.PMSSE and PMECR_EL1.SSE. Values: 00 disabled, 01 delegated,
    10 enabled/prohibited, 11 enabled/allowed. The reserved SSE=01 encoding
    is modeled deterministically as disabled (00). -/
def pmuCaptureEffectiveMode (m : MachineState) : UInt64 :=
  let p3 := (m.sys.mdcrEl3 >>> UInt64.ofNat pmuSnapshotPmseeShift) &&& 3
  if p3 != 1 then p3
  else
    let p2 := (m.sys.mdcrEl2 >>> UInt64.ofNat pmuSnapshotPmseeShift) &&& 3
    if p2 != 1 then p2
    else
      let sse := (m.sys.fgt2.pmecrEl1 >>> UInt64.ofNat pmecrSseShift) &&& 3
      if sse == 1 then 0 else sse

def pmuCaptureEventEnabled (m : MachineState) : Bool :=
  let mode := pmuCaptureEffectiveMode m
  mode == 2 || mode == 3

def pmuCaptureEventAllowed (m : MachineState) : Bool :=
  pmuCaptureEventEnabled m && !dbgOsLocked m &&
    pmuCaptureEffectiveMode m == 3

/-- BRBETimeStamp selection from BRBCR_EL2.TS (falling back to BRBCR_EL1.TS
    when zero): virtual, guest-physical, or physical counter. -/
def brbTimestampValue (m : MachineState) : UInt64 :=
  let ts2 := (m.sys.fgt2.brbcrEl2 >>> 5) &&& 3
  let ts1 := (m.sys.fgt2.brbcrEl1 >>> 5) &&& 3
  let ts := if ts2 != 0 then ts2 else ts1
  if ts == 1 then m.vtimer.cntpct
  else if ts == 2 then m.timer.cntpct - physicalTimerOffset m
  else m.timer.cntpct

/-- BRBEFreeze(): pause branch recording and latch the BRBE timestamp. -/
def brbFreeze (m : MachineState) : MachineState :=
  { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with
      brbfcrEl1 := m.sys.fgt2.brbfcrEl1 ||| brbfcrPausedBit,
      brbtsEl1 := brbTimestampValue m } } }

/-- ShouldBRBEFreeze(): PMU overflow flags in a range enabled by
    BRBCR_EL1.FZP/BRBCR_EL2.FZP freeze BRBE while branch recording is
    allowed. -/
def brbPmuOverflowFreezeCondition (m : MachineState) : Bool :=
  if !brbBranchRecordAllowed m m.sys.currentEl then false
  else
    let ov := m.sys.pmovssetEl0
    let fzp1 := (m.sys.fgt2.brbcrEl1 &&& brbcrFzpBit) != 0
    let fzp2 := (m.sys.fgt2.brbcrEl2 &&& brbcrFzpBit) != 0
    let firstOv :=
      (ov &&& (pmuFirstRangeMask m ||| pmuInstrCounterBit)) != 0
    let secondOv := (ov &&& pmuSecondRangeMask m) != 0
    (fzp1 && firstOv) || (fzp2 && secondOv)

def brbFreezeOnPmuOverflow (m : MachineState) : MachineState :=
  if brbPmuOverflowFreezeCondition m then brbFreeze m else m

/-- Complete a successful PMU Capture event: copy the cycle and event
    counters into the saved-value registers, clear PMSSCR NC/SS, and freeze
    BRBE when BRBCR FZPSS and branch-record permission select it. -/
def pmuCaptureSuccess (m : MachineState) : MachineState :=
  let p := m.sys.pmuEvents
  let m1 := { m with sys := { m.sys with pmuEvents := { p with
      savedCounters := p.counters
      savedCycle := m.sys.pmccntrEl0
      savedInstr := m.sys.fgt2.pmicntrEl0
      pmsscrEl1 := 0 } } }
  if brbBranchRecordAllowed m m.sys.currentEl &&
      (m.sys.fgt2.brbcrEl1 &&& brbcrFzPssBit) != 0 &&
      (m.sys.fgt2.brbcrEl2 &&& brbcrFzPssBit) != 0 then
    brbFreeze m1
  else m1

/-- Write PMSSCR_EL1: SS is read-only when capture events are disabled;
    writing SS=1 requests a Capture event. Success provides saved counters
    and NC=SS=0, while a prohibited/OS-locked capture reports NC=1,SS=0. -/
def writePmsScrEl1 (m : MachineState) (v : UInt64) : MachineState :=
  if !pmuCaptureEventEnabled m then m
  else if (v &&& pmsscrSSBit) == 0 then m
  else if !pmuCaptureEventAllowed m then
    { m with sys := { m.sys with pmuEvents :=
        { m.sys.pmuEvents with pmsscrEl1 := pmsscrNCBit } } }
  else pmuCaptureSuccess m

def isPmuSnapshotSysReg : SysRegId → Bool
  | .pmccntsvrEl1 | .pmevcntsvr _ | .pmicntsvrEl1 | .pmsscrEl1 => true
  | _ => false

/-- Architectural UNDEFINED checks for FEAT_PMUv3_SS registers: EL0 has no
    access, saved-value registers are read-only, and indices above 30 are
    invalid. -/
def pmuSnapshotUndefinedAccess (m : MachineState) (id : SysRegId)
    (isWrite : Bool) : Bool :=
  let el := m.sys.currentEl
  match id with
  | .pmccntsvrEl1 | .pmicntsvrEl1 => isWrite || el == .el0
  | .pmevcntsvr n => isWrite || el == .el0 || n.toNat >= pmuNumEventCounters
  | .pmsscrEl1 => el == .el0
  | _ => false

/-- Number of saved event counter registers accessible at EL1 under
    MDCR_EL2.HPMN; 0 is a reserved encoding modeled as all counters. -/
def pmuSnapshotAccessibleCount (m : MachineState) : Nat :=
  let hpmn := (m.sys.mdcrEl2 &&& pmuSnapshotHpmnMask).toNat
  if hpmn != 0 && hpmn < pmuNumEventCounters then hpmn else pmuNumEventCounters

/-- FEAT_PMUv3_SS trap target from MDCR_EL3.EnPMSS (EL3) and
    MDCR_EL2.HPMN (second-range saved counters to EL2). -/
def pmuSnapshotTrapTarget (m : MachineState) (id : SysRegId)
    (_isWrite : Bool) : SysRegTrapTarget :=
  let el := m.sys.currentEl
  if el == .el3 then .none
  else
    match id with
    | .pmevcntsvr n =>
        if el == .el1 && n.toNat >= pmuSnapshotAccessibleCount m then .toEl2
        else if (m.sys.mdcrEl3 &&& mdcrEl3EnPmssBit) == 0 then .toEl3
        else .none
    | _ =>
        if (el == .el1 || el == .el2) &&
            (m.sys.mdcrEl3 &&& mdcrEl3EnPmssBit) == 0 then .toEl3
        else .none

/-- GetPMUAccessMask/GetPMUWriteMask combined for a PMZR_EL0 write:
    FEAT_PMUv3p9 EL0 UEN/PMUACR/read-only restrictions, EnPM2 F0 masking,
    and FGT2 nPMICNTR_EL0 blocking of the indirect instruction-counter zero. -/
def pmzrWriteMask (m : MachineState) (v : UInt64) : UInt64 :=
  let el := m.sys.currentEl
  let pmu := m.sys.pmuserenrEl0
  let uen := (pmu &&& pmuserenrUenBit) != 0
  let base : UInt64 :=
    if el == .el0 && !uen then
      pmzrEventMask ||| pmzrCycleBit
    else
      pmzrEventMask ||| pmzrCycleBit ||| pmzrInstrBit
  let access :=
    if el == .el0 && uen then base &&& m.sys.fgt2.pmuacrEl1 else base
  let withIgnores :=
    if el == .el0 && uen then
      let m1 := if (pmu &&& pmuserenrIrBit) != 0 then
                  access &&& ~~~pmzrInstrBit else access
      let m2 := if (pmu &&& pmuserenrCrBit) != 0 then
                  m1 &&& ~~~pmzrCycleBit else m1
      if (pmu &&& pmuserenrErBit) != 0 then
        m2 &&& ~~~pmzrEventMask
      else m2
    else access
  let enPm2 := (m.sys.mdcrEl3 &&& mdcrEl3EnPm2Bit) != 0
  let afterPm2 :=
    if el != .el3 && !enPm2 then withIgnores &&& ~~~pmzrInstrBit
    else withIgnores
  let fgt2BlocksInstr :=
    (el == .el0 || el == .el1) && !elIsInHost m .el0 &&
      (m.sys.scrEl3 &&& scrFgten2Bit) != 0 &&
      ((m.sys.hdfgwtr2El2 >>> 2) &&& 1) == 0
  let afterFgt :=
    if fgt2BlocksInstr then afterPm2 &&& ~~~pmzrInstrBit else afterPm2
  v &&& afterFgt

private def pmuZeroMaskedAux (mask : UInt64) (n : Nat) :
    List UInt64 → List UInt64
  | [] => []
  | x :: xs =>
      (if ((mask >>> UInt64.ofNat n) &&& 1) != 0 then 0 else x) ::
        pmuZeroMaskedAux mask (n + 1) xs

/-- Write PMZR_EL0: zero selected event/cycle/instruction counters according
    to the effective PMU write mask. -/
def writePmzrEl0 (m : MachineState) (v : UInt64) : MachineState :=
  let mask := pmzrWriteMask m v
  let p := m.sys.pmuEvents
  let cyc := if (mask &&& pmzrCycleBit) != 0 then 0 else m.sys.pmccntrEl0
  let instr := if (mask &&& pmzrInstrBit) != 0 then 0 else
      m.sys.fgt2.pmicntrEl0
  { m with sys := { m.sys with
      pmccntrEl0 := cyc,
      pmuEvents := { p with
        counters := pmuZeroMaskedAux mask 0 p.counters },
      fgt2 := { m.sys.fgt2 with pmicntrEl0 := instr } } }

/-- GetPMUReadMask equivalent for PMCNTEN/PMINTEN/PMOVS read visibility:
    PMUSERENR.UEN/PMUACR at EL0, EnPM2 F0 masking, and FGT2 read blocking
    of the instruction counter through HDFGRTR2.nPMICFILTR_EL0. -/
def pmuControlReadMask (m : MachineState) : UInt64 :=
  let base :=
    if pmuUenActive m then
      m.sys.fgt2.pmuacrEl1 &&& pmuAllCounterMask
    else pmuAllCounterMask
  let afterPm2 :=
    if m.sys.currentEl != .el3 &&
        (m.sys.mdcrEl3 &&& mdcrEl3EnPm2Bit) == 0 then
      base &&& ~~~pmuInstrCounterBit
    else base
  if fgt2Active m &&
      ((m.sys.hdfgrtr2El2 >>> 3) &&& 1) == 0 then
    afterPm2 &&& ~~~pmuInstrCounterBit
  else afterPm2

/-- GetPMUWriteMask equivalent for PMCNTEN/PMINTEN/PMOVS writes:
    PMUSERENR.UEN/PMUACR at EL0, IR/CR/ER read-only write suppression,
    EnPM2 F0 masking, and FGT2 write blocking through
    HDFGWTR2.nPMICNTR_EL0. -/
def pmuControlWriteMask (m : MachineState) : UInt64 :=
  let base :=
    if pmuUenActive m then
      m.sys.fgt2.pmuacrEl1 &&& pmuAllCounterMask
    else pmuAllCounterMask
  let afterRo :=
    if pmuUenActive m then
      let p := m.sys.pmuserenrEl0
      let m1 := if (p &&& pmuserenrIrBit) != 0 then
                  base &&& ~~~pmuInstrCounterBit else base
      let m2 := if (p &&& pmuserenrCrBit) != 0 then
                  m1 &&& ~~~pmuCycleCounterBit else m1
      if (p &&& pmuserenrErBit) != 0 then
        m2 &&& ~~~pmuEventCounterMask
      else m2
    else base
  let afterPm2 :=
    if m.sys.currentEl != .el3 &&
        (m.sys.mdcrEl3 &&& mdcrEl3EnPm2Bit) == 0 then
      afterRo &&& ~~~pmuInstrCounterBit
    else afterRo
  if fgt2Active m &&
      ((m.sys.hdfgwtr2El2 >>> 2) &&& 1) == 0 then
    afterPm2 &&& ~~~pmuInstrCounterBit
  else afterPm2

def isPmuTpmSysReg : SysRegId → Bool
  | .pmcrEl0 | .pmcntensetEl0 | .pmcntenclrEl0 | .pmovsclrEl0
  | .pmovssetEl0 | .pmswincEl0 | .pmselrEl0 | .pmceid0El0 | .pmceid1El0
  | .pmccntrEl0 | .pmccfiltrEl0 | .pmuserenrEl0
  | .pmevcntr _ | .pmevtyper _ | .pmxevcntrEl0 | .pmxevtyperEl0
  | .pmintensetEl1 | .pmintenclrEl1 | .pmmirEl1
  | .pmicntrEl0 | .pmicfiltrEl0 | .pmecrEl1 | .pmzrEl0 => true
  | _ => false

def isPmuEnPm2SysReg : SysRegId → Bool
  | .pmecrEl1 | .pmicntrEl0 | .pmicfiltrEl0 | .pmuacrEl1 => true
  | _ => false

def pmuTpmCovers (id : SysRegId) (isWrite : Bool) (mdcr3 : Bool) : Bool :=
  match id with
  | .pmceid0El0 | .pmceid1El0 | .pmmirEl1 => !isWrite
  | .pmicfiltrEl0 | .pmicntrEl0 => if mdcr3 then true else !isWrite
  | .pmcrEl0 | .pmcntensetEl0 | .pmcntenclrEl0 | .pmovsclrEl0
  | .pmovssetEl0 | .pmswincEl0 | .pmselrEl0 | .pmccntrEl0
  | .pmccfiltrEl0 | .pmuserenrEl0 | .pmevcntr _ | .pmevtyper _
  | .pmxevcntrEl0 | .pmxevtyperEl0 | .pmintensetEl1 | .pmintenclrEl1
  | .pmecrEl1 | .pmzrEl0 => true
  | _ => false

def pmuTrapTarget (m : MachineState) (id : SysRegId)
    (isWrite : Bool) : SysRegTrapTarget :=
  let el := m.sys.currentEl
  if el == .el0 &&
      (!pmuEl0AccessAllowed m id isWrite || pmuTidTraps m id isWrite) then
    if effectiveTge m then .toEl2 else .toEl1
  else if (!isPmuTpmSysReg id && !isPmuEnPm2SysReg id) || el == .el3 then .none
  else
    let tpm3 := (m.sys.mdcrEl3 &&& mdcrEl3TpmBit) != 0
    let enPm2 := (m.sys.mdcrEl3 &&& mdcrEl3EnPm2Bit) != 0
    let tpm2 := (m.sys.mdcrEl2 &&& mdcrEl2TpmBit) != 0
    let tpmcr := (m.sys.mdcrEl2 &&& mdcrEl2TpmcrBit) != 0
    let enPm2Reg := isPmuEnPm2SysReg id
    if el == .el2 then
      if enPm2Reg && !enPm2 then .toEl3
      else if tpm3 && pmuTpmCovers id isWrite true then .toEl3
      else .none
    else if el == .el1 || el == .el0 then
      if tpm2 && pmuTpmCovers id isWrite false then .toEl2
      else if id == .pmcrEl0 && tpmcr then .toEl2
      else if enPm2Reg && !enPm2 then .toEl3
      else if tpm3 && pmuTpmCovers id isWrite true then .toEl3
      else .none
    else .none

def isSpeSysReg : SysRegId → Bool
  | .pmscrEl1 | .pmscrEl2 | .pmblimitrEl1 | .pmbptrEl1 | .pmbsrEl1
  | .pmbidrEl1 | .pmsidrEl1
  | .pmsicrEl1 | .pmsirrEl1 | .pmsfcrEl1 | .pmsevfrEl1 | .pmslatfrEl1
  | .pmsnevfrEl1 | .pmbmarEl1 | .pmsdsfrEl1
  | .pmbsrEl2 | .pmbsrEl3 => true
  | _ => false

/-- Architectural UNDEFINED access checks for FEAT_SPE controls: EL0 has no
    access, PMBIDR0/PMSIDR are read-only, PMSCR_EL2 is EL2+ only, and the
    remaining SPE registers are EL1+ only. -/
def speUndefinedAccess (m : MachineState) (id : SysRegId)
    (isWrite : Bool) : Bool :=
  let el := m.sys.currentEl
  match id with
  | .pmbidrEl1 | .pmsidrEl1 => isWrite || el == .el0
  | .pmscrEl2 => el == .el0 || el == .el1
  | .pmbsrEl2 => el == .el0 || el == .el1
  | .pmbsrEl3 => el != .el3
  | .pmscrEl1 | .pmblimitrEl1 | .pmbptrEl1 | .pmbsrEl1
  | .pmsicrEl1 | .pmsirrEl1 | .pmsfcrEl1 | .pmsevfrEl1
  | .pmslatfrEl1 | .pmsnevfrEl1 | .pmbmarEl1 | .pmsdsfrEl1 => el == .el0
  | _ => false

/-- FEAT_FGT HDFGRTR_EL2/HDFGWTR_EL2 traps for EL1 SPE accesses (active-high
    trap bits): PMSCR_EL1 26, PMBSR_EL1 25, PMBPTR_EL1 24, PMBLIMITR_EL1 23,
    PMSIDR_EL1 30 and PMBIDR_EL1 63. -/
def speFgtTrapsToEl2 (m : MachineState) (id : SysRegId)
    (isWrite : Bool) : Bool :=
  if m.sys.currentEl != .el1 || !fgtActive m then false
  else
    let nBit? : Option Nat :=
      match id with
      | .pmbidrEl1 => if isWrite then none else some 63
      | .pmsidrEl1 => if isWrite then none else some 30
      | .pmslatfrEl1 => some 32
      | .pmsirrEl1 => some 31
      | .pmsicrEl1 => some 29
      | .pmsfcrEl1 => some 28
      | .pmsevfrEl1 => some 27
      | .pmscrEl1 => some 26
      | .pmsnevfrEl1 => some 62
      | .pmbsrEl1 => some 25
      | .pmbptrEl1 => some 24
      | .pmblimitrEl1 => some 23
      | _ => none
    match nBit? with
    | some b =>
        let reg := if isWrite then m.sys.hdfgwtrEl2 else m.sys.hdfgrtrEl2
        let bit := ((reg >>> UInt64.ofNat b) &&& 1) != 0
        if id == .pmsnevfrEl1 then !bit else bit
    | none => false

def speMdcrEl2TrapsToEl2 (m : MachineState) (id : SysRegId)
    (isWrite : Bool) : Bool :=
  if m.sys.currentEl != .el1 then false
  else
    let tpms := (m.sys.mdcrEl2 &&& mdcrEl2TpmsBit) != 0
    let e2pb := (m.sys.mdcrEl2 >>> 12) &&& 3
    match id with
    | .pmscrEl1 | .pmsicrEl1 | .pmsirrEl1 | .pmsfcrEl1
    | .pmsevfrEl1 | .pmslatfrEl1 | .pmsnevfrEl1 => tpms
    | .pmsidrEl1 => !isWrite && tpms
    | .pmblimitrEl1 | .pmbptrEl1 | .pmbsrEl1 | .pmbmarEl1 =>
        e2pb == 0 || e2pb == 2
    | .pmsdsfrEl1 => tpms
    | _ => false

/-- MDCR_EL3.NSPB (bits [13:12]) without FEAT_RME: 00/10 trap all EL1/EL2
    accesses, 01 traps Non-secure, 11 traps Secure. -/
def speNspbTrapsToEl3 (m : MachineState) : Bool :=
  let nspb := (m.sys.mdcrEl3 >>> 12) &&& 3
  let nspbe := (m.sys.mdcrEl3 &&& mdcrEl3NspbeBit) != 0
  let nse := (m.sys.scrEl3 &&& scrNseBit) != 0
  if nspbe != nse then true
  else if nspb == 0 || nspb == 2 then true
  else if nspb == 1 then m.sys.security == .nonSecure
  else m.sys.security == .secure

def speTrapTarget (m : MachineState) (id : SysRegId)
    (isWrite : Bool) : SysRegTrapTarget :=
  let el := m.sys.currentEl
  if !isSpeSysReg id || el == .el3 then .none
  else if el == .el1 && speFgtTrapsToEl2 m id isWrite then .toEl2
  else if el == .el1 && speMdcrEl2TrapsToEl2 m id isWrite then .toEl2
  else if el == .el1 && id == .pmbmarEl1 &&
      (m.sys.mdcrEl3 &&& mdcrEl3EnPms4Bit) == 0 then .toEl3
  else if el == .el1 && id == .pmsdsfrEl1 &&
      (m.sys.mdcrEl3 &&& mdcrEl3EnPms3Bit) == 0 then .toEl3
  else if id != .pmbidrEl1 && (el == .el1 || el == .el2) &&
      speNspbTrapsToEl3 m then .toEl3
  else if el == .el2 && id == .pmbmarEl1 &&
      (m.sys.mdcrEl3 &&& mdcrEl3EnPms4Bit) == 0 then .toEl3
  else if el == .el2 && id == .pmsdsfrEl1 &&
      (m.sys.mdcrEl3 &&& mdcrEl3EnPms3Bit) == 0 then .toEl3
  else if id == .pmsnevfrEl1 && (el == .el1 || el == .el2) &&
      (m.sys.mdcrEl3 &&& mdcrEl3EnPmsnBit) == 0 then .toEl3
  else .none

/-- Whether SPE sampling is enabled at the current Exception level by the
    effective PMSCR controls. -/
def speSamplingEnabled (m : MachineState) : Bool :=
  let p := m.sys.fgt2
  match m.sys.currentEl with
  | .el0 =>
      if effectiveHcrE2H m && effectiveTge m then
        (p.pmscrEl2 &&& 1) != 0
      else (p.pmscrEl1 &&& 1) != 0
  | .el1 => (p.pmscrEl1 &&& 2) != 0
  | .el2 => (p.pmscrEl2 &&& 2) != 0
  | .el3 => false

def speReloadInterval (m : MachineState) : UInt64 :=
  m.sys.fgt2.pmsirrEl1 &&& pmsirrWritableMask &&& 0xFFFFFF00

/-- Evaluate PMSFCR_EL1/PMSEVFR_EL1/PMSLATFR_EL1 filters for a candidate SPE
    sample. `eventBits` uses PMSEVFR event positions, `opTypeBits` bit 0/1/2
    selects branch/load/store and `latency` is the total latency count. -/
def speAcceptSample (m : MachineState) (eventBits opTypeBits latency : UInt64) : Bool :=
  let p := m.sys.fgt2
  let fcr := p.pmsfcrEl1
  let fe := (fcr &&& 1) != 0
  let ft := (fcr &&& 2) != 0
  let fl := (fcr &&& 4) != 0
  let eventOk :=
    if fe then (eventBits &&& p.pmsevfrEl1) == p.pmsevfrEl1 else true
  let fne := (fcr &&& pmsfcrFnEBit) != 0
  let nevtOk :=
    if fne && p.pmsnevfrEl1 != 0 then
      (eventBits &&& p.pmsnevfrEl1) == 0
    else true
  let typeSel := (fcr >>> 16) &&& 7
  let typeOk := if ft then (opTypeBits &&& typeSel) != 0 else true
  let latOk :=
    if fl then latency >= (p.pmslatfrEl1 &&& pmslatfrWritableMask) else true
  eventOk && nevtOk && typeOk && latOk

/-- FEAT_SPE_FDS data source filter: when PMSFCR_EL1.FDS=1, a load with
    low six-bit data source code m is recorded only if PMSDSFR_EL1.S[m]=1. -/
def speDataSourceAccepted (m : MachineState) (dataSource : UInt64) : Bool :=
  if (m.sys.fgt2.pmsfcrEl1 &&& pmsfcrFdsBit) == 0 then true
  else
    let bit := dataSource &&& 0x3F
    ((m.sys.fgt2.pmsdsfrEl1 >>> UInt64.ofNat bit.toNat) &&& 1) != 0

/-- Select the timestamp packet value from PMSCR_EL1.PCT: virtual counter,
    physical counter, or physical counter minus the active physical offset. -/
def speTimestampValue (m : MachineState) : UInt64 :=
  let pct :=
    (m.sys.fgt2.pmscrEl1 >>> UInt64.ofNat pmscrPctShift) &&& 3
  if pct == 0 then m.vtimer.cntpct
  else if pct == 3 then m.timer.cntpct - physicalTimerOffset m
  else m.timer.cntpct

/-- Emit a default "Other" sample record when a tick interval expires and
    the sample filters accept it. -/
def speEmitTickSample (m : MachineState) : MachineState :=
  if speAcceptSample m 0 0 0 then
    speWriteSampleRecord m 0 0 0 (speTimestampValue m)
  else m

/-- Advance PMSICR_EL1 while SPE sampling is enabled; a zero counter reloads
    from PMSIRR_EL1.INTERVAL and reaching zero within a tick reloads the
    interval and emits a sample record into the profiling buffer when enabled. -/
def speAdvanceTick (m : MachineState) (delta : UInt64) : MachineState :=
  if delta == 0 || !speSamplingEnabled m then m
  else
    let p := m.sys.fgt2
    let count0 := p.pmsicrEl1 &&& pmsicrWritableMask
    let load := speReloadInterval m
    let fires := count0 != 0 && delta >= count0
    let step0 := if count0 == 0 then load else count0
    let count1 := if delta >= step0 then load else step0 - delta
    let collision := fires && load != 0 && delta >= step0 + load
    let m1 := { m with sys := { m.sys with fgt2 :=
        { p with pmsicrEl1 := count1 } } }
    let m2 := if fires then speEmitTickSample m1 else m1
    if collision then speSetCollisionEvent m2 else m2

def speInterruptEnabled (m : MachineState) : Bool :=
  speEffectivePmscrEl1Ee m == 0

/-- Assert PMBIRQ when SPE profiling exceptions are disabled and PMBSR_EL1.S
    is set; otherwise leave the GIC state unchanged. -/
def speUpdatePmbirq (m : MachineState) : MachineState :=
  if speInterruptEnabled m && (m.sys.fgt2.pmbsrEl1 &&& pmbsrSBit) != 0 then
    { m with gic := m.gic.raiseIrq pmbirqNum }
  else m

/-- Routing for a pending SPE Profiling exception per PMSCR_EE/KE,
    MDCR_EL3.PMSEE and PSTATE.PM masking. -/
def speProfilingExceptionTarget? (m : MachineState) :
    Option ExceptionLevel :=
  let pmsee := (m.sys.mdcrEl3 >>> UInt64.ofNat mdcrEl3PmseeShift) &&& 3
  let ee2 := speEffectivePmscrEl2Ee m
  let ee1 := speEffectivePmscrEl1Ee m
  let p := m.sys.fgt2
  let el := m.sys.currentEl
  let pmMasked := m.sys.pstate.pm
  if (pmsee == 2 || pmsee == 3) &&
      (p.pmbsrEl3 &&& pmbsrSBit) != 0 && el != .el3 then
    some .el3
  else if (ee2 == 2 || ee2 == 3) &&
      (p.pmbsrEl2 &&& pmbsrSBit) != 0 && el != .el3 &&
      !(el == .el2 &&
        ((((p.pmscrEl2 >>> UInt64.ofNat pmscrEeShift) &&& 3) != 3) ||
          (p.pmscrEl2 &&& pmscrKeBit) == 0 || pmMasked)) then
    some .el2
  else if ee1 == 3 && (p.pmbsrEl1 &&& pmbsrSBit) != 0 &&
      el != .el3 && el != .el2 &&
      !(el == .el1 &&
        ((p.pmscrEl1 &&& pmscrKeBit) == 0 || pmMasked)) then
    if effectiveTge m then some .el2 else some .el1
  else none

def speTakeProfilingException (m : MachineState) (target : ExceptionLevel) :
    MachineState :=
  let source :=
    if m.sys.currentEl == target then svcSource m.sys.pstate else .lowerA64
  let esr := esrForProfilingException 1 false
  match target with
  | .el3 => takeExceptionToEl3 m .synchronous source esr
  | .el2 => takeExceptionToEl2 m .synchronous source esr
  | .el1 => takeExceptionToEl1 m .synchronous source esr
  | .el0 => m

/-- Service pending PMBIRQ or take a pending enabled SPE Profiling exception. -/
def speServicePending (m : MachineState) : MachineState :=
  let m1 := speUpdatePmbirq m
  match speProfilingExceptionTarget? m1 with
  | some target => speTakeProfilingException m1 target
  | none => m1

/-- Target EL of a PMU Profiling exception when FEAT_EBEP PMEE selects it. -/
def pmuExceptionTarget? (m : MachineState) : Option ExceptionLevel :=
  if pmuSelectedPmee m != 3 then none
  else
    let p3 := (m.sys.mdcrEl3 >>> UInt64.ofNat mdcrPmeeShift) &&& 3
    if p3 == 3 then some .el3
    else
      let p2 := (m.sys.mdcrEl2 >>> UInt64.ofNat mdcrPmeeShift) &&& 3
      if p2 == 3 then some .el2
      else if effectiveTge m then some .el2 else some .el1

def pmuElRank : ExceptionLevel → Nat
  | .el0 => 0 | .el1 => 1 | .el2 => 2 | .el3 => 3

/-- PMU Profiling exception masking: lower target EL is masked, same-EL
    requires PMECR_EL1.KPME=1 and PSTATE.PM=0. -/
def pmuExceptionMasked (m : MachineState) (target : ExceptionLevel) : Bool :=
  let srcEl := m.sys.currentEl
  if pmuElRank target < pmuElRank srcEl then true
  else if target == srcEl then
    (m.sys.fgt2.pmecrEl1 &&& pmecrKpmeBit) == 0 || m.sys.pstate.pm
  else false

/-- Service a pending PMU overflow according to FEAT_EBEP PMEE: raise PMUIRQ
    when PMEE selects interrupt mode, take a PMU Profiling exception
    (EC=0x3D, FSC=0) when enabled and unmasked, or suppress both when PMEE=10
    or the exception is masked. -/
def pmuServicePending (m : MachineState) : MachineState :=
  if !pmuInterruptPending m then m
  else
    let pmee := pmuSelectedPmee m
    if pmee == 3 then
      match pmuExceptionTarget? m with
      | some target =>
          if pmuExceptionMasked m target then m
          else
            let source :=
              if m.sys.currentEl == target then svcSource m.sys.pstate
              else .lowerA64
            let esr := esrForProfilingException 0 false
            match target with
            | .el3 => takeExceptionToEl3 m .synchronous source esr
            | .el2 => takeExceptionToEl2 m .synchronous source esr
            | .el1 => takeExceptionToEl1 m .synchronous source esr
            | .el0 => m
      | none => m
    else if pmee == 0 then
      { m with gic := m.gic.raiseIrq pmuIrqNum }
    else m

/-- AFSR0/1_EL2, AMAIR_EL2 and AFSR0/1_EL3, AMAIR_EL3 register family. -/
def isAuxFaultEl2Reg : SysRegId → Bool
  | .afsr0El2 | .afsr1El2 | .amairEl2 | .actlrEl2 | .hpfarEl2
  | .pfarEl2 | .vdisrEl2 | .vsesrEl2 | .hacrEl2 | .ttbr1El2 => true
  | _ => false

def isAuxFaultEl3Reg : SysRegId → Bool
  | .afsr0El3 | .afsr1El3 | .amairEl3 | .actlrEl3 | .mfarEl3
  | .vdisrEl3 | .vsesrEl3 => true
  | _ => false

def isAuxFaultReg (id : SysRegId) : Bool :=
  isAuxFaultEl2Reg id || isAuxFaultEl3Reg id

/-- Architectural UNDEFINED checks for auxiliary fault/attribute EL2/EL3
    registers: EL0/EL1 EL2 registers are UNDEFINED without NVx bit 0
    trapping, and EL3 registers are UNDEFINED below EL3. -/
def auxFaultUndefinedAccess (m : MachineState) (id : SysRegId) : Bool :=
  let el := m.sys.currentEl
  if isAuxFaultEl2Reg id then
    el == .el0 || (el == .el1 && (effectiveHcrNvx m &&& (1 : UInt32)) == 0)
  else if isAuxFaultEl3Reg id then el != .el3
  else false

/-- Trap targets for auxiliary fault/attribute registers: EL1 access to the
    EL2 bank traps to EL2 when EffectiveHCR_EL2_NVx bit 0 is set, and EL3
    writes are trapped by the matching FGWTE3_EL3 bits. -/
def auxFaultEl3Fgwte3Bit? : SysRegId → Option Nat
  | .actlrEl3 => some actlrEl3Fgwte3Bit
  | .afsr0El3 => some afsr0El3Fgwte3Bit
  | .afsr1El3 => some afsr1El3Fgwte3Bit
  | .amairEl3 => some amairEl3Fgwte3Bit
  | _ => none

def auxFaultTrapTarget (m : MachineState) (id : SysRegId)
    (isWrite : Bool) : SysRegTrapTarget :=
  let el := m.sys.currentEl
  if isAuxFaultEl2Reg id && el == .el1 &&
      (effectiveHcrNvx m &&& (1 : UInt32)) != 0 then .toEl2
  else if id == .pfarEl2 && el == .el2 &&
      (m.sys.scrEl3 &&& scrPfarenBit) == 0 then .toEl3
  else if isAuxFaultEl3Reg id && el == .el3 && isWrite then
    match auxFaultEl3Fgwte3Bit? id with
    | some bit =>
        if fgtTrapBitSet m.sys.fgwte3El3 bit then .toEl3 else .none
    | none => .none
  else .none

/-- FEAT_SRMASK EL2 mask registers: SCTLRMASK_EL2, ACTLRMASK_EL2,
    CPTRMASK_EL2, SCTLR2MASK_EL2, TCRMASK_EL2 and TCR2MASK_EL2. -/
def isSrmaskEl2Reg : SysRegId → Bool
  | .sctlrMaskEl2 | .actlrMaskEl2 | .cptrMaskEl2 | .sctlr2MaskEl2
  | .tcrMaskEl2 | .tcr2MaskEl2 => true
  | _ => false

def srmaskEl2StoredValue (m : MachineState) (id : SysRegId) : UInt64 :=
  match id with
  | .sctlrMaskEl2 => m.sys.fgt2.sctlrMaskEl2
  | .actlrMaskEl2 => m.sys.fgt2.actlrMaskEl2
  | .cptrMaskEl2 => m.sys.fgt2.cptrMaskEl2
  | .sctlr2MaskEl2 => m.sys.fgt2.sctlr2MaskEl2
  | .tcrMaskEl2 => m.sys.fgt2.tcrMaskEl2
  | .tcr2MaskEl2 => m.sys.fgt2.tcr2MaskEl2
  | _ => 0

def srmaskEl2UndefinedAccess (m : MachineState) (id : SysRegId)
    (isWrite : Bool) : Bool :=
  let el := m.sys.currentEl
  if !isSrmaskEl2Reg id then false
  else if el == .el0 then true
  else if el == .el1 then (effectiveHcrNvx m &&& (1 : UInt32)) == 0
  else if el == .el2 then
    (m.sys.scrEl3 &&& scrSrmaskenBit) != 0 && isWrite &&
      srmaskEl2StoredValue m id != 0
  else false

def srmaskEl2TrapTarget (m : MachineState) (id : SysRegId)
    (_isWrite : Bool) : SysRegTrapTarget :=
  let el := m.sys.currentEl
  if !isSrmaskEl2Reg id then .none
  else if el == .el1 && (effectiveHcrNvx m &&& (1 : UInt32)) != 0 then .toEl2
  else if el == .el2 && (m.sys.scrEl3 &&& scrSrmaskenBit) == 0 then .toEl3
  else .none

/-- Secure EL1 physical timer registers CNTPS_CTL/CVAL/TVAL_EL1. -/
def isCntpsReg : SysRegId → Bool
  | .cntpsCtlEl1 | .cntpsCvalEl1 | .cntpsTvalEl1 => true
  | _ => false

def cntpsSecureState (m : MachineState) : Bool :=
  m.sys.security == .secure || m.sys.security == .root

/-- Architectural UNDEFINED checks for CNTPS_*_EL1: non-Secure or EL0/EL2
    access and secure EL1 access when SCR_EL3.EEL2 is set. -/
def cntpsUndefinedAccess (m : MachineState) (id : SysRegId) : Bool :=
  if !isCntpsReg id then false
  else
    let el := m.sys.currentEl
    if el == .el0 then true
    else if el == .el1 then
      !(m.sys.security == .secure) ||
        (m.sys.scrEl3 &&& scrEel2Bit) != 0
    else if el == .el2 then true
    else false

def cntpsTrapTarget (m : MachineState) (id : SysRegId) : SysRegTrapTarget :=
  if !isCntpsReg id then .none
  else if m.sys.currentEl == .el1 && m.sys.security == .secure &&
      (m.sys.scrEl3 &&& scrEel2Bit) == 0 &&
      (m.sys.scrEl3 &&& scrStBit) == 0 then .toEl3
  else .none

/-- FEAT_SEL2 secure EL2 stage-2 translation registers VSTTBR_EL2/VSTCR_EL2. -/
def isVstEl2Reg : SysRegId → Bool
  | .vsttbrEl2 | .vstcrEl2 => true
  | _ => false

def vstEl2UndefinedAccess (m : MachineState) (id : SysRegId) : Bool :=
  if !isVstEl2Reg id then false
  else
    let el := m.sys.currentEl
    if el == .el0 then true
    else if el == .el1 then
      m.sys.security != .secure ||
        (effectiveHcrNvx m &&& (1 : UInt32)) == 0
    else if el == .el2 then m.sys.security != .secure
    else if el == .el3 then (m.sys.scrEl3 &&& scrEel2Bit) == 0
    else false

def vstEl2TrapTarget (m : MachineState) (id : SysRegId) : SysRegTrapTarget :=
  if !isVstEl2Reg id then .none
  else if m.sys.currentEl == .el1 && m.sys.security == .secure &&
      (effectiveHcrNvx m &&& (1 : UInt32)) != 0 then .toEl2
  else .none

/-- FEAT_MPAM_PE_BW_CTRL bandwidth control registers. -/
def isMpambwSysReg : SysRegId → Bool
  | .mpambwIdrEl1 | .mpambwCapEl2 | .mpambwSmEl1
  | .mpambw0El1 | .mpambw1El1 | .mpambw2El2 | .mpambw3El3 => true
  | _ => false

def mpambwUndefinedAccess (m : MachineState) (id : SysRegId) : Bool :=
  if !isMpambwSysReg id then false
  else
    let el := m.sys.currentEl
    if el == .el0 then true
    else if id == .mpambw3El3 then el != .el3
    else if el == .el1 && (id == .mpambwCapEl2 || id == .mpambw2El2) then
      (effectiveHcrNvx m &&& (1 : UInt32)) == 0
    else false

def mpambwLowerTrapsToEl3 (m : MachineState) : Bool :=
  ((m.sys.fgt2.mpam3El3 &&& mpam3TrapLowerBit) != 0) ||
    ((m.sys.mte.mpambw3El3 &&& mpambw3NTrapLowerBit) == 0)

def mpambwTrapTarget (m : MachineState) (id : SysRegId) : SysRegTrapTarget :=
  let el := m.sys.currentEl
  let bw2 := m.sys.mte.mpambw2El2
  if !isMpambwSysReg id || el == .el3 then .none
  else if el == .el1 || el == .el2 then
    if mpambwLowerTrapsToEl3 m then .toEl3
    else if el == .el1 && id == .mpambwIdrEl1 &&
        (bw2 &&& mpambw2TrapIdrBit) == 0 then .toEl2
    else if el == .el1 && id == .mpambw0El1 &&
        (bw2 &&& mpambw2Trap0Bit) == 0 then .toEl2
    else if el == .el1 && id == .mpambw1El1 &&
        (bw2 &&& mpambw2Trap1Bit) == 0 then .toEl2
    else if el == .el1 && id == .mpambwSmEl1 &&
        (bw2 &&& mpambw2TrapSmBit) == 0 then .toEl2
    else if el == .el1 && id == .mpambwCapEl2 &&
        (effectiveHcrNvx m &&& (1 : UInt32)) != 0 then .toEl2
    else .none
  else .none

/-- Reset management registers RMR_EL1/2/3 and RVBAR_EL1/2/3.  The model's
    highest implemented EL is EL3, so only RMR_EL3 and RVBAR_EL3 are present;
    RVBAR_EL3 has no MSR encoding and writes are UNDEFINED. -/
def isResetMgmtReg : SysRegId → Bool
  | .rmrEl1 | .rmrEl2 | .rmrEl3 | .rvbarEl1 | .rvbarEl2 | .rvbarEl3 => true
  | _ => false

def resetMgmtUndefinedAccess (m : MachineState) (id : SysRegId)
    (isWrite : Bool) : Bool :=
  if !isResetMgmtReg id then false
  else
    match id with
    | .rmrEl1 | .rmrEl2 | .rvbarEl1 | .rvbarEl2 => true
    | .rmrEl3 => m.sys.currentEl != .el3
    | .rvbarEl3 => m.sys.currentEl != .el3 || isWrite
    | _ => false

/-- Debug-state registers DLR_EL0/DSPSR_EL0, accessible only while the PE
    is halted (Halted(), modeled by cpu.halted). -/
def isDebugSavedReg : SysRegId → Bool
  | .dlrEl0 | .dspsrEl0 => true
  | _ => false

def debugSavedUndefinedAccess (m : MachineState) (id : SysRegId) : Bool :=
  isDebugSavedReg id && !m.cpu.halted

/-- AArch32 compatibility registers.  The modeled EL1 profile is AArch64-only,
    so DACR32_EL2/FPEXC32_EL2/IFSR32_EL2/SDER32_EL2/SDER32_EL3 are absent and
    UNDEFINED.  SPSR_abt/SPSR_fiq/SPSR_irq/SPSR_und are present (RES0) at
    EL2/EL3, trap to EL2 under NVx bit 0 at EL1, and are otherwise UNDEFINED. -/
def isA32BankedSpsr : SysRegId → Bool
  | .spsrAbt | .spsrFiq | .spsrIrq | .spsrUnd => true
  | _ => false

def isA32AbsentCompatReg : SysRegId → Bool
  | .dacr32El2 | .fpexc32El2 | .ifsr32El2 | .sder32El2 | .sder32El3 => true
  | _ => false

def isA32CompatReg (id : SysRegId) : Bool :=
  isA32BankedSpsr id || isA32AbsentCompatReg id

def a32CompatUndefinedAccess (m : MachineState) (id : SysRegId) : Bool :=
  if isA32AbsentCompatReg id then true
  else if isA32BankedSpsr id then
    m.sys.currentEl == .el0 ||
      (m.sys.currentEl == .el1 && (effectiveHcrNvx m &&& (1 : UInt32)) == 0)
  else false

def a32BankedSpsrTrapTarget (m : MachineState) (id : SysRegId) : SysRegTrapTarget :=
  if isA32BankedSpsr id && m.sys.currentEl == .el1 &&
      (effectiveHcrNvx m &&& (1 : UInt32)) != 0 then .toEl2
  else .none

/-- FEAT_SYSREG128 supported 128-bit register views: RCW masks and the
    architected 128-bit TTBR/VTTBR views.  TTBR0_EL3 remains a 64-bit
    register (its D128 BADDR field occupies bits [55:5] of the low word) and
    therefore has no MRRS/MSRR 128-bit view. -/
def isSysReg128Supported : SysRegId → Bool
  | .rcwMaskEl1 | .rcwSmaskEl1
  | .ttbr0El1 | .ttbr1El1 | .ttbr0El2 | .ttbr1El2 | .vttbrEl2
  | .ttbr0El12 | .ttbr1El12 | .parEl1 => true
  | _ => false

/-- TTBR0_EL12/TTBR1_EL12 aliases (VHE EL1-bank views). -/
def isTtbrEl12Reg : SysRegId → Bool
  | .ttbr0El12 | .ttbr1El12 => true
  | _ => false

/-- All VHE EL12 EL1-bank alias registers modeled by the common access rules. -/
def isVheEl12Alias : SysRegId → Bool
  | .ttbr0El12 | .ttbr1El12 => true
  | .sctlrEl12 => true
  | .sctlr2El12 => true
  | .cpacrEl12 => true
  | .tcrEl12 => true
  | .mairEl12 => true
  | .smcrEl12 => true
  | .vbarEl12 => true
  | .elrEl12 => true
  | .spsrEl12 => true
  | .esrEl12 => true
  | .farEl12 => true
  | .contextidrEl12 => true
  | .afsr0El12 => true
  | .afsr1El12 => true
  | .amairEl12 => true
  | .zcrEl12 => true
  | .tfsrEl12 => true
  | .cntkctlEl12 => true
  | .scxtnumEl12 => true
  | .pfarEl12 => true
  | .brbcrEl12 => true
  | .pmscrEl12 => true
  | .mpam1El12 => true
  | .spmaccessrEl12 => true
  | _ => false

def ttbrEl12UndefinedAccess (m : MachineState) (id : SysRegId) : Bool :=
  if !isVheEl12Alias id then false
  else
    let el := m.sys.currentEl
    if el == .el0 then true
    else if el == .el1 then (effectiveHcrNvx m &&& (1 : UInt32)) == 0
    else if el == .el2 || el == .el3 then !effectiveHcrE2H m
    else true

def ttbrEl12TrapTarget (m : MachineState) (id : SysRegId) : SysRegTrapTarget :=
  if !isVheEl12Alias id then .none
  else if m.sys.currentEl == .el1 then
    if effectiveHcrNvx m == (5 : UInt32) then .none else .toEl2
  else .none

def isTtbr128Reg : SysRegId → Bool
  | .ttbr0El1 | .ttbr1El1 | .ttbr0El2 | .ttbr1El2 | .vttbrEl2 => true
  | _ => false

def sysReg128UndefinedAccess (m : MachineState) (id : SysRegId) : Bool :=
  if !isSysReg128Supported id then true
  else if isTtbrEl12Reg id then ttbrEl12UndefinedAccess m id
  else
    let el := m.sys.currentEl
    if el == .el0 then true
    else if isTtbr128Reg id && el == .el1 &&
        (id == .ttbr0El2 || id == .ttbr1El2 || id == .vttbrEl2) then
      (effectiveHcrNvx m &&& (1 : UInt32)) == 0
    else false

/-- FEAT_NV2 memory offsets used by MRRS/MSRR 128-bit views.  TTBR0/1_EL1
    redirect only for EffectiveHCR_EL2_NVx == '111'; VTTBR_EL2 redirects for
    '1x1' (NV=1, NV2=1). -/
def sysReg128Nv2Offset? (m : MachineState) (id : SysRegId) : Option UInt64 :=
  if m.sys.currentEl != .el1 then none
  else
    let nvx := effectiveHcrNvx m
    match id with
    | .ttbr0El1 => if nvx == (7 : UInt32) then some 0x200 else none
    | .ttbr1El1 => if nvx == (7 : UInt32) then some 0x210 else none
    | .ttbr0El12 => if nvx == (5 : UInt32) then some 0x200 else none
    | .ttbr1El12 => if nvx == (5 : UInt32) then some 0x210 else none
    | .vttbrEl2 =>
        if (nvx &&& (5 : UInt32)) == (5 : UInt32) then some 0x20 else none
    | _ => none

def sysReg128Nv2Address? (m : MachineState) (id : SysRegId) : Option UInt64 :=
  match sysReg128Nv2Offset? m id with
  | some off => some ((m.sys.vncrEl2 &&& ~~~(0xFFF : UInt64)) + off)
  | none => none

def readSysReg128High (m : MachineState) (id : SysRegId) : UInt64 :=
  let id' := vheSysRegRedirect m id
  match id' with
  | .rcwMaskEl1 => m.sys128.rcwMaskEl1Hi &&& rcwMaskHiWritableMask
  | .rcwSmaskEl1 => m.sys128.rcwSmaskEl1Hi &&& rcwSmaskHiWritableMask
  | .ttbr0El1 => m.sys128.ttbr0El1Hi &&& ttbr128HiWritableMask
  | .ttbr1El1 => m.sys128.ttbr1El1Hi &&& ttbr128HiWritableMask
  | .ttbr0El2 => m.sys128.ttbr0El2Hi &&& ttbr128HiWritableMask
  | .ttbr1El2 => m.sys128.ttbr1El2Hi &&& ttbr128HiWritableMask
  | .ttbr0El12 => m.sys128.ttbr0El1Hi &&& ttbr128HiWritableMask
  | .ttbr1El12 => m.sys128.ttbr1El1Hi &&& ttbr128HiWritableMask
  | .vttbrEl2 => m.sys128.vttbrEl2Hi &&& ttbr128HiWritableMask
  | .parEl1 => m.sys128.parEl1Hi
  | _ => 0

def writeSysReg128High (m : MachineState) (id : SysRegId)
    (hi : UInt64) : MachineState :=
  let id' := vheSysRegRedirect m id
  match id' with
  | .rcwMaskEl1 => { m with sys128 := { m.sys128 with
      rcwMaskEl1Hi := hi &&& rcwMaskHiWritableMask } }
  | .rcwSmaskEl1 => { m with sys128 := { m.sys128 with
      rcwSmaskEl1Hi := hi &&& rcwSmaskHiWritableMask } }
  | .ttbr0El1 => { m with sys128 := { m.sys128 with
      ttbr0El1Hi := hi &&& ttbr128HiWritableMask } }
  | .ttbr1El1 => { m with sys128 := { m.sys128 with
      ttbr1El1Hi := hi &&& ttbr128HiWritableMask } }
  | .ttbr0El2 => { m with sys128 := { m.sys128 with
      ttbr0El2Hi := hi &&& ttbr128HiWritableMask } }
  | .ttbr1El2 => { m with sys128 := { m.sys128 with
      ttbr1El2Hi := hi &&& ttbr128HiWritableMask } }
  | .ttbr0El12 => { m with sys128 := { m.sys128 with
      ttbr0El1Hi := hi &&& ttbr128HiWritableMask } }
  | .ttbr1El12 => { m with sys128 := { m.sys128 with
      ttbr1El1Hi := hi &&& ttbr128HiWritableMask } }
  | .vttbrEl2 => { m with sys128 := { m.sys128 with
      vttbrEl2Hi := hi &&& ttbr128HiWritableMask } }
  | .parEl1 => { m with sys128 := { m.sys128 with parEl1Hi := hi } }
  | _ => m

def sysReg128TrapTarget (m : MachineState) (id : SysRegId)
    (isWrite : Bool) : SysRegTrapTarget :=
  let el := m.sys.currentEl
  let isRcw := id == .rcwMaskEl1 || id == .rcwSmaskEl1
  let isTtbrEl1 := id == .ttbr0El1 || id == .ttbr1El1
  if !isSysReg128Supported id || el == .el3 then .none
  else if isRcw then
    if el == .el1 then
      let fgtTraps :=
        if id == .rcwMaskEl1 then
          fgtActive m && fgtSystemRegTrapBit m id isWrite
        else
          fgt2Active m && fgt2SystemRegTrapBit m id isWrite
      if fgtTraps then .toEl2
      else if (effectiveHcrxEl2 m &&& hcrxD128enBit) == 0 then .toEl2
      else if (m.sys.scrEl3 &&& scrRcwmaskenBit) == 0 then .toEl3
      else if (m.sys.scrEl3 &&& scrD128enBit) == 0 then .toEl3
      else .none
    else if el == .el2 then
      if (m.sys.scrEl3 &&& scrRcwmaskenBit) == 0 then .toEl3
      else if (m.sys.scrEl3 &&& scrD128enBit) == 0 then .toEl3
      else .none
    else .none
  else if isTtbrEl1 then
    if el == .el1 then
      let trvm := (m.sys.hcrEl2 &&& hcrTrvmBit) != 0
      let tvm := (m.sys.hcrEl2 &&& hcrTvmBit) != 0
      let fgtTraps := fgtActive m && fgtSystemRegTrapBit m id isWrite
      if (isWrite && tvm) || (!isWrite && trvm) then .toEl2
      else if fgtTraps then .toEl2
      else if (effectiveHcrxEl2 m &&& hcrxD128enBit) == 0 then .toEl2
      else if (m.sys.scrEl3 &&& scrD128enBit) == 0 then .toEl3
      else .none
    else if el == .el2 then
      if (m.sys.scrEl3 &&& scrD128enBit) == 0 then .toEl3 else .none
    else .none
  else if id == .ttbr0El2 || id == .ttbr1El2 then
    if el == .el1 then .toEl2
    else if el == .el2 then
      if (m.sys.scrEl3 &&& scrD128enBit) == 0 then .toEl3 else .none
    else .none
  else if id == .vttbrEl2 then
    if el == .el1 then
      if (effectiveHcrNvx m &&& (5 : UInt32)) == (5 : UInt32) then .none
      else .toEl2
    else if el == .el2 then
      if (m.sys.scrEl3 &&& scrD128enBit) == 0 then .toEl3 else .none
    else .none
  else if isTtbrEl12Reg id then
    if el == .el1 then
      if effectiveHcrNvx m == (5 : UInt32) then .none else .toEl2
    else if el == .el2 then
      if (m.sys.scrEl3 &&& scrD128enBit) == 0 then .toEl3 else .none
    else .none
  else if id == .parEl1 then
    if el == .el1 then
      let fgtTraps := fgtActive m && fgtSystemRegTrapBit m id isWrite
      if fgtTraps then .toEl2
      else if (effectiveHcrxEl2 m &&& hcrxD128enBit) == 0 then .toEl2
      else if (m.sys.scrEl3 &&& scrD128enBit) == 0 then .toEl3
      else .none
    else if el == .el2 then
      if (m.sys.scrEl3 &&& scrD128enBit) == 0 then .toEl3 else .none
    else .none
  else .none

def sysRegTrapTargetBase (m : MachineState) (id : SysRegId)
    (isWrite : Bool) : SysRegTrapTarget :=
  let el := m.sys.currentEl
  if id == .tpidr2El0 then tpidr2TrapTarget m
  else if id == .cpacrEl12 then
    if el == .el2 && effectiveHcrE2H m &&
        (m.sys.cptrEl3 &&& cptrTcpacBit) != 0 then .toEl3
    else ttbrEl12TrapTarget m id
  else if id == .sctlr2El12 then
    if el == .el2 && effectiveHcrE2H m && !isSctlr2El2Enabled m then .toEl3
    else ttbrEl12TrapTarget m id
  else if id == .tfsrEl12 then
    if el == .el2 && effectiveHcrE2H m && (m.sys.scrEl3 &&& scrAtaBit) == 0 then .toEl3
    else ttbrEl12TrapTarget m id
  else if id == .scxtnumEl12 then
    if el == .el2 && effectiveHcrE2H m && (m.sys.scrEl3 &&& scrEnscxtBit) == 0 then .toEl3
    else ttbrEl12TrapTarget m id
  else if id == .pfarEl12 then
    if el == .el2 && effectiveHcrE2H m && (m.sys.scrEl3 &&& scrPfarenBit) == 0 then .toEl3
    else ttbrEl12TrapTarget m id
  else if id == .brbcrEl12 then
    if el == .el2 && effectiveHcrE2H m && brbSbrbeTrapsToEl3 m then .toEl3
    else ttbrEl12TrapTarget m id
  else if id == .pmscrEl12 then
    if el == .el2 && effectiveHcrE2H m && speNspbTrapsToEl3 m then .toEl3
    else ttbrEl12TrapTarget m id
  else if id == .mpam1El12 then
    let trapLower := (m.sys.fgt2.mpam3El3 &&& mpam3TrapLowerBit) != 0
    if (el == .el1 || (el == .el2 && effectiveHcrE2H m)) && trapLower then .toEl3
    else ttbrEl12TrapTarget m id
  else if id == .spmaccessrEl12 then
    if el == .el2 && effectiveHcrE2H m && !spmMdcr3EnPm2 m then .toEl3
    else ttbrEl12TrapTarget m id
  else if id == .cntkctlEl12 then
    if el == .el1 && (effectiveHcrNvx m &&& (1 : UInt32)) != 0 then .toEl2 else .none
  else if isVheEl12Alias id then ttbrEl12TrapTarget m id
  else if isA32BankedSpsr id then a32BankedSpsrTrapTarget m id
  else if isAmuSysReg id then amuTrapTarget m id isWrite
  else if isAmuVoffSysReg id then amuVoffTrapTarget m id
  else if isMpamSysReg id then mpamTrapTarget m id
  else if isBrbSysReg id then brbTrapTarget m id isWrite
  else if isSpeSysReg id then speTrapTarget m id isWrite
  else if isPmuSnapshotSysReg id then pmuSnapshotTrapTarget m id isWrite
  else if isPmuTpmSysReg id || isPmuEnPm2SysReg id then
    pmuTrapTarget m id isWrite
  else if isScxtnumReg id then scxtnumTrapTarget m id
  else if id == .smpriEl1 && (el == .el1 || el == .el2) &&
      (m.sys.cptrEl3 &&& cptrEl3EsmBit) == 0 then .toEl3
  else if id == .smprimapEl2 && el == .el2 &&
      (m.sys.cptrEl3 &&& cptrEl3EsmBit) == 0 then .toEl3
  else if isGcsSysReg id then gcsSysRegTrapTarget m id isWrite
  else if isPieSysReg id then pieSysRegTrapTarget m id isWrite
  else if id == .fpmr then fpmrDirectTrapTarget m
  else if isTimerEl02Reg id then
    if el == .el3 || el == .el2 then .none
    else if el == .el1 && isTimerEl02CtlCval id &&
        effectiveHcrNvx m == (5 : UInt32) &&
        (m.sys.cnthctlEl2 &&& timerEl02TrapBit id) == 0 then .none
    else .toEl2
  else if isAieReg id then aieTrapTarget m id isWrite
  else if isMecSysReg id then mecTrapTarget m id isWrite
  else if isHacdbsSysReg id then hacdbsTrapTarget m id isWrite
  else if isHdbssSysReg id then hdbssTrapTarget m id isWrite
  else if isSpmuReg id then spmTrapTarget m id isWrite
  else if isRmeSysReg id then rmeTrapTarget m id isWrite
  else if isTrbeSysReg id then trbeTrapTarget m id
  else if isTrfcrReg id then trfcrTrapTarget m id
  else if isTrcitecrReg id then trcitecrTrapTarget m id
  else if isAuxFaultReg id then auxFaultTrapTarget m id isWrite
  else if id == .disrEl1 then .none
  else if isSrmaskEl2Reg id then srmaskEl2TrapTarget m id isWrite
  else if isCntpsReg id then cntpsTrapTarget m id
  else if isVstEl2Reg id then vstEl2TrapTarget m id
  else if isMpambwSysReg id then mpambwTrapTarget m id
  else
  match mdcrDebugTrapTarget? m id with
  | some target => target
  | none =>
  match sysRegClass id with
  | .el3 => if el == .el3 then .none else .toEl3
  | .el2 =>
      if mteScrAtaTrapsToEl3 m id then .toEl3
      else if id == .sctlr2El2 then
        if el != .el3 && !isSctlr2El2Enabled m then .toEl3
        else if el == .el0 || el == .el1 then .toEl2
        else .none
      else if isFgt2El2Reg id then
        if el == .el2 && (m.sys.scrEl3 &&& scrFgten2Bit) == 0 then .toEl3
        else if el == .el0 || el == .el1 then .toEl2
        else .none
      else if isFgtEl2Reg id then
        if el == .el2 && (m.sys.scrEl3 &&& scrFgtenBit) == 0 then .toEl3
        else if el == .el0 || el == .el1 then .toEl2
        else .none
      else if id == .cptrEl2 && el == .el2 &&
          (m.sys.cptrEl3 &&& cptrTcpacBit) != 0 then .toEl3
      else if el == .el0 || el == .el1 then .toEl2
      else .none
  | .el1 =>
      if mteAtaTrapsToEl2 m id then .toEl2
      else if mteScrAtaTrapsToEl3 m id then .toEl3
      else if id == .pfarEl1 && (el == .el1 || el == .el2) &&
          (m.sys.scrEl3 &&& scrPfarenBit) == 0 then .toEl3
      else if isSrmaskReg id && (el == .el1 || el == .el2) then
        if el == .el1 &&
            (effectiveHcrxEl2 m &&& hcrxSrmaskenBit) == 0 then .toEl2
        else if (m.sys.scrEl3 &&& scrSrmaskenBit) == 0 then .toEl3
        else .none
      else if id == .rcwSmaskEl1 || id == .rcwMaskEl1 then
        if el == .el0 then .none
        else if (el == .el1 || el == .el2) &&
            (m.sys.scrEl3 &&& scrRcwmaskenBit) == 0 then .toEl3
        else .none
      else if id == .accdataEl1 then
        if el == .el0 then .toEl1
        else if el != .el3 && (m.sys.scrEl3 &&& scrAdenBit) == 0 then .toEl3
        else .none
      else if id == .sctlr2El1 then
        if el == .el0 then .toEl1
        else if el == .el1 then
          let tvm := (m.sys.hcrEl2 &&& hcrTvmBit) != 0
          let trvm := (m.sys.hcrEl2 &&& hcrTrvmBit) != 0
          if (isWrite && tvm) || (!isWrite && trvm) then .toEl2
          else if !isHcrxEl2Enabled m ||
              (m.sys.hcrxEl2 &&& hcrxSctlr2enBit) == 0 then .toEl2
          else if !isSctlr2El2Enabled m then .toEl3
          else .none
        else if el == .el2 then
          if !isSctlr2El2Enabled m then .toEl3 else .none
        else .none
      else if id == .cpacrEl1 then
        if el == .el0 then .toEl1
        else if el == .el1 && (m.sys.cptrEl2 &&& cptrTcpacBit) != 0 then .toEl2
        else if (el == .el1 || el == .el2) &&
            (m.sys.cptrEl3 &&& cptrTcpacBit) != 0 then .toEl3
        else .none
      else if isPauthKeyReg id then
        if (el == .el0 || el == .el1) &&
            (m.sys.hcrEl2 &&& hcrApkBit) == 0 then .toEl2
        else if el != .el3 && (m.sys.scrEl3 &&& scrApkBit) == 0 then .toEl3
        else if el == .el0 then .toEl1
        else .none
      else if isLorReg id then
        if (el == .el0 || el == .el1) && (m.sys.hcrEl2 &&& hcrTlorBit) != 0 then .toEl2
        else if el != .el3 && (m.sys.scrEl3 &&& scrTlorBit) != 0 then .toEl3
        else if el == .el0 then .toEl1
        else .none
      else if isRasReg id then
        if (el == .el0 || el == .el1) && (m.sys.hcrEl2 &&& hcrTerrBit) != 0 then .toEl2
        else if el == .el1 &&
            (id == .erxPfGfEl1 || id == .erxPfGctlEl1 || id == .erxPfGcdnEl1) &&
            (m.sys.hcrEl2 &&& hcrFienBit) == 0 then .toEl2
        else if el != .el3 && (m.sys.scrEl3 &&& scrTerrBit) != 0 then .toEl3
        else if (el == .el1 || el == .el2) &&
            (id == .erxPfGfEl1 || id == .erxPfGctlEl1 || id == .erxPfGcdnEl1) &&
            (m.sys.scrEl3 &&& scrFienBit) == 0 then .toEl3
        else if (el == .el1 || el == .el2) && isWrite && isRasTwerrReg id &&
            (m.sys.scrEl3 &&& scrTwerrBit) != 0 then .toEl3
        else if el == .el0 then .toEl1
        else .none
      else if el == .el0 then .toEl1
      else if el == .el1 && isEl1VmControlReg id then
        let tvm := (m.sys.hcrEl2 &&& hcrTvmBit) != 0
        let trvm := (m.sys.hcrEl2 &&& hcrTrvmBit) != 0
        if (isWrite && tvm) || (!isWrite && trvm) then .toEl2 else .none
      else if el == .el1 && id == .actlrEl1 &&
          (m.sys.hcrEl2 &&& hcrTacrBit) != 0 then .toEl2
      else if el == .el1 &&
          (id == .midrEl1 || id == .idAa64Pfr0El1 || id == .idAa64Mmfr0El1 ||
           id == .idAa64Isar0El1 || id == .idAa64Mmfr3El1 ||
           id == .idAa64Pfr1El1 || id == .idAa64Dfr0El1 || id == .idAa64Dfr1El1 ||
           id == .idAa64Dfr2El1 ||
           id == .idAa64Isar1El1 || id == .idAa64Isar2El1 ||
           id == .idAa64Pfr2El1 || id == .idAa64Isar3El1 || id == .idAa64Mmfr4El1 ||
           id == .idAa64Mmfr1El1 || id == .idAa64Mmfr2El1 ||
           id == .idAa64Zfr0El1 || id == .idAa64Smfr0El1 ||
           id == .idAa64Afr0El1 || id == .idAa64Afr1El1 ||
           id == .idAfr0El1 || id == .idAa64Fpfr0El1 ||
           id == .mvfr0El1 || id == .mvfr1El1 || id == .mvfr2El1 ||
           id == .idPfr1El1 || id == .idPfr2El1 || id == .idDfr0El1 || id == .idDfr1El1 || id == .idMmfr0El1 || id == .idMmfr1El1 || id == .idMmfr2El1 || id == .idMmfr3El1 || id == .idMmfr4El1 || id == .idMmfr5El1 || id == .idIsar0El1 || id == .idIsar1El1 || id == .idIsar2El1 || id == .idIsar3El1 || id == .idIsar4El1 || id == .idIsar5El1 || id == .idIsar6El1) &&
          (m.sys.hcrEl2 &&& hcrTid3Bit) != 0 then .toEl2
      else if el == .el1 &&
          (id == .revidrEl1 || id == .aidrEl1 || id == .smidrEl1) &&
          (m.sys.hcrEl2 &&& hcrTid1Bit) != 0 then .toEl2
      else if el == .el1 &&
          (id == .ccsidrEl1 || id == .clidrEl1 || id == .ccsidr2El1 || id == .csselrEl1) &&
          (m.sys.hcrEl2 &&& (hcrTid2Bit ||| hcrTid4Bit)) != 0 then .toEl2
      else if el == .el1 && id == .gmidEl1 &&
          (m.sys.hcrEl2 &&& hcrTid5Bit) != 0 then .toEl2
      else if el == .el1 && id == .idPfr0El1 &&
          (m.sys.hcrEl2 &&& hcrTid0Bit) != 0 then .toEl2
      else if el == .el1 &&
          (id == .impDefCrn11El1 || id == .impDefCrn15El1) &&
          (m.sys.hcrEl2 &&& hcrTidcpBit) != 0 then .toEl2
      else if (el == .el1 || el == .el2) && !isWrite &&
          isScrTid3Reg id && (m.sys.scrEl3 &&& scrTid3Bit) != 0 then .toEl3
      else if (el == .el1 || el == .el2) && !isWrite && id == .gmidEl1 &&
          (m.sys.scrEl3 &&& scrTid5Bit) != 0 then .toEl3
      else .none
  | .el0 =>
      if id == .ctrEl0 then
        if el == .el0 then
          if (m.sys.sctlrEl1 &&& sctlrUctBit) == 0 then .toEl1
          else if (m.sys.hcrEl2 &&& hcrTid2Bit) != 0 then .toEl2
          else .none
        else if el == .el1 && (m.sys.hcrEl2 &&& hcrTid2Bit) != 0 then .toEl2
        else .none
      else .none
  | .el0Timer =>
      if el == .el0 && elIsInHost m .el0 then
        if hostEl0TimerAccessAllowed m id isWrite then .none else .toEl2
      else
        let hvm := (m.sys.hcrEl2 &&& hcrVmBit) != 0
        let physCounterBit : UInt64 :=
          if effectiveHcrE2H m then cnthctlEl1PctenE2hBit else cnthctlEl1PctenBit
        let physTimerBit : UInt64 :=
          if effectiveHcrE2H m then cnthctlEl1PtenE2hBit else cnthctlEl1PcenBit
        let el2Trap :=
          if hvm && (el == .el0 || el == .el1) then
            match id with
            | .cntpctEl0 | .cntpctssEl0 => (m.sys.cnthctlEl2 &&& physCounterBit) == 0
            | .cntpCvalEl0 | .cntpCtlEl0 | .cntpTvalEl0 =>
                (m.sys.cnthctlEl2 &&& physTimerBit) == 0
            | .cntvctEl0 | .cntvctssEl0 => (m.sys.cnthctlEl2 &&& cnthctlEl1TvctBit) != 0
            | .cntvCvalEl0 | .cntvCtlEl0 | .cntvTvalEl0 =>
                (m.sys.cnthctlEl2 &&& cnthctlEl1TvtBit) != 0
            | .cntfrqEl0 => false
            | _ => false
          else false
        if el2Trap then .toEl2
        else if el == .el0 && !(el0TimerAccessAllowed m.sys id isWrite) then .toEl1
        else .none

/-- System-register trap target including FEAT_FGT fine-grained traps. Fine-
    grained traps to EL2 override trap-to-EL3 but not an undef-to-EL1 trap. -/
def sysRegTrapTarget (m : MachineState) (id : SysRegId)
    (isWrite : Bool) : SysRegTrapTarget :=
  let base := sysRegTrapTargetBase m id isWrite
  if isFgtEl2Reg id || isFgt2El2Reg id || id == .fgwte3El3 ||
      isGcsSysReg id then base
  else if fgtActive m && fgtSystemRegTrapBit m id isWrite &&
      base != .toEl1 then .toEl2
  else if fgt2Active m && fgt2SystemRegTrapBit m id isWrite &&
      base != .toEl1 then .toEl2
  else base

/-- Take the synchronous exception caused by an EL0/EL1 `SVC #imm16`,
    including the HFGITR_EL2.SVC_EL0/SVC_EL1 fine-grained trap to EL2. -/
def svcException (m : MachineState) (imm : UInt32 := 0) : MachineState :=
  let fgtBit := if m.sys.currentEl == .el0 then 52 else 53
  if fgtActive m && hfgitrBit m fgtBit then
    takeExceptionToEl2 m .synchronous .lowerA64 (esrForSvc imm)
  else
    takeException m .synchronous (svcSource m.sys.pstate) (esrForSvc imm)

/-- Take the synchronous exception caused by `HVC #imm16`, entering EL2.
    SCR_EL3.HCE=0 makes HVC UNDEFINED at EL1 and EL0. -/
def hvcException (m : MachineState) (imm : UInt32 := 0) : MachineState :=
  if (m.sys.currentEl == .el0 || m.sys.currentEl == .el1) &&
      (m.sys.scrEl3 &&& scrHceBit) == 0 then
    takeException m .synchronous (svcSource m.sys.pstate) esrForUndefinedInstruction
  else
    let source :=
      if m.sys.currentEl == .el2 then svcSource m.sys.pstate else .lowerA64
    takeExceptionToEl2 m .synchronous source (esrForHvc imm)

/-- Take the synchronous exception caused by `SMC #imm16`, entering EL2 when
    HCR_EL2.TSC traps an EL1 SMC, otherwise entering EL3. SCR_EL3.SMD=1 makes
    SMC UNDEFINED at EL1 and EL0. -/
def smcException (m : MachineState) (imm : UInt32 := 0) : MachineState :=
  if (m.sys.currentEl == .el0 || m.sys.currentEl == .el1) &&
      (m.sys.scrEl3 &&& scrSmdBit) != 0 then
    takeException m .synchronous (svcSource m.sys.pstate) esrForUndefinedInstruction
  else if smcTrapsToEl2 m then
    takeExceptionToEl2 m .synchronous .lowerA64 (esrForSmc imm)
  else
    let source :=
      if m.sys.currentEl == .el3 then svcSource m.sys.pstate else .lowerA64
    takeExceptionToEl3 m .synchronous source (esrForSmc imm)

theorem vector_offsets :
    vectorOffset .synchronous .lowerA64 = 0x400 ∧
    vectorOffset .irq .currentSPx = 0x280 ∧
    vectorOffset .fiq .currentSP0 = 0x100 ∧
    vectorOffset .serror .lowerA32 = 0x780 := by
  decide

theorem exception_enters_el1 (m : MachineState)
    (h : exceptionTargetsEl3 m .synchronous = false)
    (h2 : exceptionTargetsEl2 m .synchronous = false) :
    (takeException m .synchronous .lowerA64 0x54000000).sys.currentEl = .el1 := by
  simp [takeException, takeExceptionToEl1, h, h2]

theorem exception_saves_pc (m : MachineState)
    (h : exceptionTargetsEl3 m .synchronous = false)
    (h2 : exceptionTargetsEl2 m .synchronous = false) :
    (takeException m .synchronous .lowerA64).sys.elrEl1 = m.cpu.pc := by
  simp [takeException, takeExceptionToEl1, h, h2]

theorem exception_masks_daif (m : MachineState) :
    let r := takeException m .synchronous .lowerA64
    r.sys.pstate.d && r.sys.pstate.a && r.sys.pstate.i && r.sys.pstate.f := by
  unfold takeException
  split <;> (try split) <;> (try unfold takeExceptionToEl1) <;> rfl

theorem eret_restores_pc (m : MachineState) :
    (eret (takeException m .irq .lowerA64)).cpu.pc = m.cpu.pc := by
  by_cases h : exceptionTargetsEl3 m .irq
  · simp [eret, eretWithTarget, eretPstate, currentElElr, takeException, h]
  · by_cases h2 : exceptionTargetsEl2 m .irq
    · simp [eret, eretWithTarget, eretPstate, currentElElr, takeException, h, h2]
    · simp [eret, eretWithTarget, eretPstate, currentElElr, takeException, takeExceptionToEl1, h, h2]

theorem eret_restores_el (m : MachineState) :
    (eret (takeException m .irq .lowerA64)).sys.currentEl = m.sys.pstate.el := by
  by_cases h : exceptionTargetsEl3 m .irq
  · simp [eret, eretWithTarget, eretPstate, currentElElr, takeException, h, PState.ofFlags]
  · by_cases h2 : exceptionTargetsEl2 m .irq
    · simp [eret, eretWithTarget, eretPstate, currentElElr, takeException, h, h2, PState.ofFlags]
    · simp [eret, eretWithTarget, eretPstate, currentElElr, takeException, takeExceptionToEl1, h, h2, PState.ofFlags] <;> split <;> rfl

end Arm64
