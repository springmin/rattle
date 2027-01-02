-- SPDX-License-Identifier: Apache-2.0
import Arm64.Exec.SystemStep
import Arm64.Exec.SysReg

namespace Arm64

/-- ESR_EL2 syndrome value for a trapped MRS/MSR system-register instruction
    (EC=0x18, IL=1), matching ESR_EL2 ISS Op0[21:20], Op2[19:17], Op1[16:14],
    CRn[13:10], Rt[9:5], CRm[4:1], Direction[0]. -/
def esrForSysRegTrap (id : SysRegId) (isWrite : Bool) (rt : Reg) : UInt32 :=
  let code := id.code
  let w := (if isWrite then (code &&& 0xFFDFFFFF) else code) |||
    (rt.val.toUInt32 &&& 31)
  esrForSysInstrTrapWord w

def bitsToEl (v : UInt64) : ExceptionLevel :=
  let b := v &&& 3
  if b == 0 then .el0 else if b == 1 then .el1 else if b == 2 then .el2 else .el3

private def readSysRegRaw (m : MachineState) (id : SysRegId) : UInt64 :=
  match id with
  | .ttbr0El1 => m.sys.ttbr0El1
  | .ttbr1El1 => m.sys.ttbr1El1
  | .ttbr0El12 => m.sys.ttbr0El1
  | .ttbr1El12 => m.sys.ttbr1El1
  | .sctlrEl12 => m.sys.sctlrEl1
  | .sctlr2El12 => m.sys.fgt2.sctlr2El1
  | .cpacrEl12 => m.sys.cpacrEl1
  | .tcrEl12 => m.sys.tcrEl1
  | .mairEl12 => m.sys.mairEl1
  | .smcrEl12 => m.sys.smcrEl1
  | .vbarEl12 => m.sys.vbarEl1
  | .elrEl12 => m.sys.elrEl1
  | .spsrEl12 => packPState m.sys.spsrEl1
  | .esrEl12 => m.sys.esrEl1.toUInt64
  | .farEl12 => m.sys.farEl1
  | .contextidrEl12 => m.sys.contextidrEl1
  | .afsr0El12 => m.sys.afsr0El1
  | .afsr1El12 => m.sys.afsr1El1
  | .amairEl12 => m.sys.amairEl1
  | .zcrEl12 => m.sys.zcrEl1
  | .tfsrEl12 => m.sys.mte.tfsrEl1
  | .cntkctlEl12 => m.sys.cntkctlEl1
  | .scxtnumEl12 => m.sys.fgt2.scxtnumEl1
  | .pfarEl12 => m.sys.fgt2.pfarEl1
  | .brbcrEl12 => m.sys.fgt2.brbcrEl1 &&& brbcrWritableMask
  | .pmscrEl12 => m.sys.fgt2.pmscrEl1 &&& pmscrWritableMask
  | .mpam1El12 =>
      (m.sys.fgt2.mpam1El1 &&& mpamLowFieldMask) |||
        (m.sys.fgt2.mpam3El3 &&& mpamMpamEnBit)
  | .spmaccessrEl12 =>
      m.sys.fgt2.spmu.spmaccessrEl1 &&& spmAccessrWritableMask
  | .sctlrEl1 => m.sys.sctlrEl1
  | .sctlr2El1 => m.sys.fgt2.sctlr2El1
  | .actlrEl1 => m.sys.actlrEl1
  | .tcrEl1 => m.sys.tcrEl1
  | .mairEl1 => m.sys.mairEl1
  | .cpacrEl1 => m.sys.cpacrEl1
  | .smcrEl1 => m.sys.smcrEl1
  | .smpriEl1 => m.sys.fgt2.smpriEl1 &&& 0xF
  | .vbarEl1 => m.sys.vbarEl1
  | .elrEl1 => m.sys.elrEl1
  | .spsrEl1 => packPState m.sys.spsrEl1
  | .esrEl1 => m.sys.esrEl1.toUInt64
  | .farEl1 => m.sys.farEl1
  | .contextidrEl1 => m.sys.contextidrEl1
  | .contextidrEl2 => m.sys.fgt2.contextidrEl2
  | .afsr0El1 => m.sys.afsr0El1
  | .afsr1El1 => m.sys.afsr1El1
  | .amairEl1 => m.sys.amairEl1
  | .afsr0El2 => m.sys.fgt2.afsr0El2
  | .afsr1El2 => m.sys.fgt2.afsr1El2
  | .amairEl2 => m.sys.fgt2.amairEl2
  | .afsr0El3 => m.sys.fgt2.afsr0El3
  | .afsr1El3 => m.sys.fgt2.afsr1El3
  | .amairEl3 => m.sys.fgt2.amairEl3
  | .actlrEl2 => m.sys.fgt2.actlrEl2
  | .actlrEl3 => m.sys.fgt2.actlrEl3
  | .hpfarEl2 => m.sys.fgt2.hpfarEl2
  | .pfarEl2 => m.sys.fgt2.pfarEl2
  | .mfarEl3 => m.sys.fgt2.mfarEl3
  | .disrEl1 => m.sys.fgt2.disrEl1
  | .vdisrEl2 => m.sys.fgt2.vdisrEl2
  | .vdisrEl3 => m.sys.fgt2.vdisrEl3
  | .vsesrEl2 => m.sys.fgt2.vsesrEl2
  | .vsesrEl3 => m.sys.fgt2.vsesrEl3
  | .hacrEl2 => m.sys.fgt2.hacrEl2
  | .sctlrMaskEl2 => m.sys.fgt2.sctlrMaskEl2
  | .actlrMaskEl2 => m.sys.fgt2.actlrMaskEl2
  | .cptrMaskEl2 => m.sys.fgt2.cptrMaskEl2
  | .sctlr2MaskEl2 => m.sys.fgt2.sctlr2MaskEl2
  | .tcrMaskEl2 => m.sys.fgt2.tcrMaskEl2
  | .tcr2MaskEl2 => m.sys.fgt2.tcr2MaskEl2
  | .ttbr1El2 => m.sys.fgt2.ttbr1El2
  | .vsttbrEl2 => m.sys.fgt2.vsttbrEl2
  | .vstcrEl2 => m.sys.fgt2.vstcrEl2
  | .mpambwIdrEl1 => mpambwIdrValue
  | .mpambw0El1 => m.sys.mte.mpambw0El1
  | .mpambw1El1 => m.sys.mte.mpambw1El1
  | .mpambwSmEl1 => m.sys.mte.mpambwSmEl1
  | .mpambw2El2 => m.sys.mte.mpambw2El2
  | .mpambw3El3 => m.sys.mte.mpambw3El3
  | .mpambwCapEl2 => m.sys.mte.mpambwCapEl2
  | .zcrEl1 => m.sys.zcrEl1
  | .zcrEl2 => m.zcrEl2
  | .zcrEl3 => m.zcrEl3
  | .accdataEl1 => m.sys.fgt2.accdataEl1 &&& 0xFFFFFFFF
  | .tcr2El1 => effectiveTcr2El1 m
  | .tcr2El2 => effectiveTcr2El2 m
  | .tcr2El12 => effectiveTcr2El1 m
  | .pirEl1 => m.sys.fgt2.s1pie.pirEl1
  | .pire0El1 => m.sys.fgt2.s1pie.pire0El1
  | .porEl0 => m.sys.fgt2.s1pie.porEl0 &&& porWritableMask
  | .porEl1 => m.sys.fgt2.s1pie.porEl1 &&& porWritableMask
  | .pirEl12 => m.sys.fgt2.s1pie.pirEl1
  | .pire0El12 => m.sys.fgt2.s1pie.pire0El1
  | .porEl12 => m.sys.fgt2.s1pie.porEl1 &&& porWritableMask
  | .pirEl2 => m.sys.fgt2.s1pie.pirEl2
  | .pire0El2 => m.sys.fgt2.s1pie.pire0El2
  | .porEl2 => m.sys.fgt2.s1pie.porEl2 &&& porWritableMask
  | .pirEl3 => m.sys.fgt2.s1pie.pirEl3
  | .porEl3 => m.sys.fgt2.s1pie.porEl3 &&& porWritableMask
  | .s2pirEl2 => m.sys.fgt2.s1pie.s2pirEl2
  | .s2porEl1 => m.sys.fgt2.s1pie.s2porEl1
  | .idAa64Mmfr3El1 => m.sys.fgt2.s1pie.idAa64Mmfr3El1
  | .gcscre0El1 => m.sys.fgt2.gcs.gcscre0El1 &&& gcscre0WritableMask
  | .gcscrEl1 =>
      (if m.sys.currentEl == .el2 && effectiveHcrE2H m then
        m.sys.fgt2.gcs.gcscrEl2 else m.sys.fgt2.gcs.gcscrEl1) &&& gcscrWritableMask
  | .gcscrEl2 => m.sys.fgt2.gcs.gcscrEl2 &&& gcscrWritableMask
  | .gcscrEl3 => m.sys.fgt2.gcs.gcscrEl3 &&& gcscrWritableMask
  | .gcscrEl12 => m.sys.fgt2.gcs.gcscrEl1 &&& gcscrWritableMask
  | .gcsprEl0 => m.sys.fgt2.gcs.gcsprEl0 &&& gcsprPtrMask
  | .gcsprEl1 =>
      (if m.sys.currentEl == .el2 && effectiveHcrE2H m then
        m.sys.fgt2.gcs.gcsprEl2 else m.sys.fgt2.gcs.gcsprEl1) &&& gcsprPtrMask
  | .gcsprEl2 => m.sys.fgt2.gcs.gcsprEl2 &&& gcsprPtrMask
  | .gcsprEl3 => m.sys.fgt2.gcs.gcsprEl3 &&& gcsprPtrMask
  | .gcsprEl12 => m.sys.fgt2.gcs.gcsprEl1 &&& gcsprPtrMask
  | .tfsrEl1 => m.sys.mte.tfsrEl1
  | .tfsre0El1 => m.sys.mte.tfsrEl0
  | .gcrEl1 => m.sys.mte.gcrEl1 &&& gcrEl1WritableMask
  | .rgsrEl1 => m.sys.mte.rgsrEl1 &&& rgsrEl1SeedMask
  | .apiaKeyLoEl1 => m.cpu.pauth.apiaLo
  | .apiaKeyHiEl1 => m.cpu.pauth.apiaHi
  | .apibKeyLoEl1 => m.cpu.pauth.apibLo
  | .apibKeyHiEl1 => m.cpu.pauth.apibHi
  | .apdaKeyLoEl1 => m.cpu.pauth.apdaLo
  | .apdaKeyHiEl1 => m.cpu.pauth.apdaHi
  | .apdbKeyLoEl1 => m.cpu.pauth.apdbLo
  | .apdbKeyHiEl1 => m.cpu.pauth.apdbHi
  | .apgaKeyLoEl1 => m.cpu.pauth.apgaLo
  | .apgaKeyHiEl1 => m.cpu.pauth.apgaHi
  | .cntpctEl0 | .cntpctssEl0 => physicalCounterValue m
  | .cntpCvalEl0 | .cntpCvalEl02 => m.timer.cntpCval
  | .cntpCtlEl0 | .cntpCtlEl02 => m.timer.cntpCtl
  | .cntpTvalEl0 | .cntpTvalEl02 =>
      (m.timer.cntpCval - physicalCounterValue m) &&& 0xFFFFFFFF
  | .cntvctEl0 | .cntvctssEl0 => m.vtimer.cntpct
  | .cntvCvalEl0 | .cntvCvalEl02 => m.vtimer.cntpCval
  | .cntvCtlEl0 | .cntvCtlEl02 => m.vtimer.cntpCtl
  | .cntvTvalEl0 | .cntvTvalEl02 =>
      (m.vtimer.cntpCval - m.vtimer.cntpct) &&& 0xFFFFFFFF
  | .cntfrqEl0 => m.timer.cntfrqEl0
  | .dczidEl0 => m.sys.dczidEl0
  | .rndr => rndrValue
  | .rndrrs => rndrrsValue
  | .parEl1 => m.sys.fgt2.parEl1
  | .gmidEl1 => m.sys.mte.gmidEl1
  | .midrEl1 => m.sys.fgt2.midrEl1
  | .mpidrEl1 => m.sys.fgt2.mpidrEl1
  | .idAa64Pfr0El1 => m.sys.idAa64Pfr0El1
  | .idAa64Mmfr0El1 => m.sys.idAa64Mmfr0El1
  | .idAa64Isar0El1 => m.sys.idAa64Isar0El1
  | .idAa64Pfr1El1 => m.idExt.idAa64Pfr1El1
  | .idAa64Dfr0El1 => m.idExt.idAa64Dfr0El1
  | .idAa64Dfr1El1 => m.idExt.idAa64Dfr1El1
  | .idAa64Dfr2El1 => m.idExt.idAa64Dfr2El1
  | .pmbmarEl1 => m.sys.fgt2.pmbmarEl1 &&& pmbmarWritableMask
  | .pmsdsfrEl1 => m.sys.fgt2.pmsdsfrEl1 &&& pmsdsfrWritableMask
  | .idAa64Isar1El1 => m.idExt.idAa64Isar1El1
  | .idAa64Isar2El1 => m.idExt.idAa64Isar2El1
  | .idAa64Pfr2El1 => m.idExt.idAa64Pfr2El1
  | .idAa64Isar3El1 => m.idExt.idAa64Isar3El1
  | .idAa64Mmfr4El1 => m.idExt.idAa64Mmfr4El1
  | .idAa64Mmfr1El1 => m.idExt.idAa64Mmfr1El1
  | .idAa64Mmfr2El1 => m.idExt.idAa64Mmfr2El1
  | .idAa64Zfr0El1 => m.idExt.idAa64Zfr0El1
  | .idAa64Smfr0El1 => m.idExt.idAa64Smfr0El1
  | .idAa64Afr0El1 => m.idExt.idAa64Afr0El1
  | .idAa64Afr1El1 => m.idExt.idAa64Afr1El1
  | .idAfr0El1 => m.idExt.idAfr0El1
  | .idAa64Fpfr0El1 => m.idExt.idAa64Fpfr0El1
  | .mvfr0El1 => m.idExt.mvfr0El1
  | .mvfr1El1 => m.idExt.mvfr1El1
  | .mvfr2El1 => m.idExt.mvfr2El1
  | .idPfr1El1 => m.idExt.aarch32.idPfr1El1
  | .idPfr2El1 => m.idExt.aarch32.idPfr2El1
  | .idDfr0El1 => m.idExt.aarch32.idDfr0El1
  | .idDfr1El1 => m.idExt.aarch32.idDfr1El1
  | .idMmfr0El1 => m.idExt.aarch32.idMmfr0El1
  | .idMmfr1El1 => m.idExt.aarch32.idMmfr1El1
  | .idMmfr2El1 => m.idExt.aarch32.idMmfr2El1
  | .idMmfr3El1 => m.idExt.aarch32.idMmfr3El1
  | .idMmfr4El1 => m.idExt.aarch32.idMmfr4El1
  | .idMmfr5El1 => m.idExt.aarch32.idMmfr5El1
  | .idIsar0El1 => m.idExt.aarch32.idIsar0El1
  | .idIsar1El1 => m.idExt.aarch32.idIsar1El1
  | .idIsar2El1 => m.idExt.aarch32.idIsar2El1
  | .idIsar3El1 => m.idExt.aarch32.idIsar3El1
  | .idIsar4El1 => m.idExt.aarch32.idIsar4El1
  | .idIsar5El1 => m.idExt.aarch32.idIsar5El1
  | .idIsar6El1 => m.idExt.aarch32.idIsar6El1
  | .revidrEl1 => m.sys.revidrEl1
  | .aidrEl1 => m.sys.aidrEl1
  | .smidrEl1 => m.sys.smidrEl1
  | .idPfr0El1 => m.sys.idPfr0El1
  | .impDefCrn11El1 => m.sys.impDefCrn11El1
  | .impDefCrn15El1 => m.sys.impDefCrn15El1
  | .lorSaEl1 => m.sys.lorSaEl1
  | .lorEaEl1 => m.sys.lorEaEl1
  | .lorNEl1 => m.sys.lorNEl1
  | .lorCEl1 => m.sys.lorCEl1
  | .lorIdEl1 => m.sys.lorIdEl1
  | .errIdrEl1 => m.sys.errIdrEl1
  | .errSelrEl1 => m.sys.errSelrEl1
  | .erxFrEl1 => m.sys.erxFrEl1
  | .erxCtlrEl1 => m.sys.erxCtlrEl1
  | .erxStatusEl1 => m.sys.erxStatusEl1
  | .erxAddrEl1 => m.sys.erxAddrEl1
  | .erxMisc0El1 => m.sys.erxMisc0El1
  | .erxMisc1El1 => m.sys.erxMisc1El1
  | .erxMisc2El1 => m.sys.erxMisc2El1
  | .erxMisc3El1 => m.sys.erxMisc3El1
  | .erxPfGfEl1 => m.sys.erxPfGfEl1
  | .erxPfGctlEl1 => m.sys.erxPfGctlEl1
  | .erxPfGcdnEl1 => m.sys.erxPfGcdnEl1
  | .ctrEl0 => m.sys.ctrEl0
  | .ccsidrEl1 => m.sys.ccsidrEl1
  | .clidrEl1 => m.sys.clidrEl1
  | .ccsidr2El1 => m.sys.ccsidr2El1
  | .csselrEl1 => m.sys.csselrEl1
  | .hcrEl2 => m.sys.hcrEl2
  | .cptrEl2 => m.sys.cptrEl2
  | .smcrEl2 => m.sys.smcrEl2
  | .smprimapEl2 => m.sys.fgt2.smprimapEl2
  | .vncrEl2 => m.sys.vncrEl2
  | .vttbrEl2 => m.sys.vttbrEl2
  | .vtcrEl2 => m.sys.vtcrEl2
  | .vbarEl2 => m.sys.vbarEl2
  | .elrEl2 => m.sys.elrEl2
  | .spsrEl2 => packPState m.sys.spsrEl2
  | .esrEl2 => m.sys.esrEl2.toUInt64
  | .farEl2 => m.sys.farEl2
  | .spEl2 => m.sys.spEl2
  | .tpidrEl2 => m.sys.tpidrEl2
  | .scxtnumEl2 => m.sys.fgt2.scxtnumEl2
  | .vmpidrEl2 => m.sys.vmpidrEl2
  | .cntpoffEl2 => m.sys.cntpoffEl2
  | .cntscaleEl2 => m.timer.cntscaleEl2 &&& cntscaleEl2Mask
  | .cntiscaleEl2 => m.timer.cntiscaleEl2 &&& cntiscaleEl2Mask
  | .cntvfrqEl2 => m.timer.cntvfrqEl2 &&& cntvfrqEl2Mask
  | .hcrxEl2 => m.sys.hcrxEl2
  | .hstrEl2 => m.sys.hstrEl2
  | .tfsrEl2 => m.sys.tfsrEl2
  | .mdcrEl2 => m.sys.mdcrEl2
  | .hfgrtrEl2 => m.sys.hfgrtrEl2 &&& hfgrtrEl2ValidMask
  | .hfgwtrEl2 => m.sys.hfgwtrEl2 &&& hfgwtrEl2ValidMask
  | .hdfgrtrEl2 => m.sys.hdfgrtrEl2 &&& hdfgrtrEl2ValidMask
  | .hdfgwtrEl2 => m.sys.hdfgwtrEl2 &&& hdfgwtrEl2ValidMask
  | .hfgitrEl2 => m.sys.hfgitrEl2 &&& hfgitrEl2ValidMask
  | .hdfgrtr2El2 => m.sys.hdfgrtr2El2 &&& hdfgrtr2El2ValidMask
  | .hdfgwtr2El2 => m.sys.hdfgwtr2El2 &&& hdfgwtr2El2ValidMask
  | .hfgrtr2El2 => m.sys.hfgrtr2El2 &&& hfgrtr2El2ValidMask
  | .hfgwtr2El2 => m.sys.hfgwtr2El2 &&& hfgwtr2El2ValidMask
  | .hfgitr2El2 => m.sys.hfgitr2El2 &&& hfgitr2El2ValidMask
  | .fgwte3El3 => m.sys.fgwte3El3 &&& fgwte3El3ValidMask
  | .pmcrEl0 => readPmuPmcr m
  | .pmcntensetEl0 | .pmcntenclrEl0 =>
      m.sys.pmcntensetEl0 &&& pmuControlReadMask m
  | .pmovsclrEl0 | .pmovssetEl0 =>
      m.sys.pmovssetEl0 &&& pmuControlReadMask m
  | .pmswincEl0 => m.sys.pmswincEl0
  | .pmselrEl0 => m.sys.pmselrEl0 &&& 0x1F
  | .pmceid0El0 | .pmceid1El0 => 0
  | .pmccntrEl0 =>
      if pmuUserCycleReadBlocked m then 0 else m.sys.pmccntrEl0
  | .pmccfiltrEl0 =>
      if pmuUserCycleReadBlocked m then 0 else m.sys.pmccfiltrEl0
  | .pmuserenrEl0 => m.sys.pmuserenrEl0 &&& pmuPmuserenrWritableMask
  | .pmzrEl0 => 0
  | .pmintensetEl1 | .pmintenclrEl1 =>
      m.sys.pmintensetEl1 &&& pmuControlReadMask m
  | .pmmirEl1 => 0
  | .amcrEl0 => m.sys.pmuEvents.amcrEl0 &&& amuAmcrWritableMask
  | .amcfgrEl0 => amuAmcfgrValue
  | .amcgcrEl0 => amuAmcgcrValue
  | .amcg1idrEl0 => amuAmcg1idrValue
  | .amuserenrEl0 => m.sys.pmuEvents.amUserEnrEl0 &&& amuAmuserenrEnBit
  | .amcntenclr0El0 | .amcntenset0El0 =>
      m.sys.pmuEvents.amCntEn0 &&& amuGroup0CounterMask
  | .amcntenclr1El0 | .amcntenset1El0 =>
      m.sys.pmuEvents.amCntEn1 &&& amuGroup1CounterMask
  | .amevcntr0 n =>
      let p := m.sys.pmuEvents
      let raw := p.amCounters0.getD n.toNat 0
      if (m.sys.currentEl == .el0 || m.sys.currentEl == .el1) &&
          amuVirtualOffsetActive m then
        raw - p.amVoff0.getD n.toNat 0
      else raw
  | .amevtyper0 n => amuGroup0EventType n.toNat
  | .amevcntr1 n =>
      let p := m.sys.pmuEvents
      let raw := p.amCounters1.getD n.toNat 0
      if m.sys.currentEl != .el3 && (p.amcrEl0 &&& amuAmcrCg1rzBit) != 0 then 0
      else if (m.sys.currentEl == .el0 || m.sys.currentEl == .el1) &&
          amuVirtualOffsetActive m then
        raw - p.amVoff1.getD n.toNat 0
      else raw
  | .amevtyper1 n => m.sys.pmuEvents.amEventTypes1.getD n.toNat 0
  | .amevcntvoff0 n => m.sys.pmuEvents.amVoff0.getD n.toNat 0
  | .amevcntvoff1 n => m.sys.pmuEvents.amVoff1.getD n.toNat 0
  | .hafgrtrEl2 => m.sys.fgt2.hafgrtrEl2 &&& amuHafgrtrValidMask
  | .mpamidrEl1 => mpamIdrValue
  | .mpam0El1 => m.sys.fgt2.mpam0El1 &&& mpamLowFieldMask
  | .mpam1El1 =>
      (m.sys.fgt2.mpam1El1 &&& mpamLowFieldMask) |||
        (m.sys.fgt2.mpam3El3 &&& mpamMpamEnBit)
  | .mpamSmEl1 => m.sys.fgt2.mpamSmEl1 &&& mpamSmWritableMask
  | .mpam2El2 =>
      (m.sys.fgt2.mpam2El2 &&& mpam2WritableLowMask) |||
        (m.sys.fgt2.mpam3El3 &&& mpamMpamEnBit)
  | .mpam3El3 => m.sys.fgt2.mpam3El3 &&& mpam3WritableMask
  | .mpamHcrEl2 => m.sys.fgt2.mpamHcrEl2 &&& mpamHcrWritableMask
  | .mpamVpm n =>
      if n <= 7 then mpamVpmValue m n.toNat
      else match TrcRegKind.ofSlot? n with
        | some (kind, idx) => trcRegRead m kind idx.toNat
        | none => 0
  | .mpamVpmvEl2 => m.sys.fgt2.mpamVpmvEl2 &&& mpamVpmvWritableMask
  | .brbcrEl1 =>
      (if m.sys.currentEl == .el2 && effectiveHcrE2H m then
        m.sys.fgt2.brbcrEl2 else m.sys.fgt2.brbcrEl1) &&& brbcrWritableMask
  | .brbcrEl2 => m.sys.fgt2.brbcrEl2 &&& brbcrWritableMask
  | .brbfcrEl1 => m.sys.fgt2.brbfcrEl1 &&& brbfcrWritableMask
  | .brbidr0El1 => brbIdr0Value
  | .brbtsEl1 => m.sys.fgt2.brbtsEl1
  | .brbInj kind =>
      match kind with
      | .inf => brbReadInfInject m.sys.fgt2.brbe
      | .src => brbReadSrcInject m.sys.fgt2.brbe
      | .tgt => brbReadTgtInject m.sys.fgt2.brbe
  | .brbRec kind n =>
      match kind with
      | .inf => brbReadRecordInf m.sys.fgt2.brbfcrEl1 m.sys.fgt2.brbe n
      | .src => brbReadRecordSrc m.sys.fgt2.brbfcrEl1 m.sys.fgt2.brbe n
      | .tgt => brbReadRecordTgt m.sys.fgt2.brbfcrEl1 m.sys.fgt2.brbe n
  | .pmscrEl1 =>
      (if m.sys.currentEl == .el2 && effectiveHcrE2H m then
        m.sys.fgt2.pmscrEl2 else m.sys.fgt2.pmscrEl1) &&& pmscrWritableMask
  | .pmscrEl2 => m.sys.fgt2.pmscrEl2 &&& pmscrWritableMask
  | .pmblimitrEl1 => m.sys.fgt2.pmblimitrEl1 &&& pmblimitrWritableMask
  | .pmbptrEl1 => m.sys.fgt2.pmbptrEl1
  | .pmbsrEl1 => m.sys.fgt2.pmbsrEl1 &&& pmbsrWritableMask
  | .pmbsrEl2 => m.sys.fgt2.pmbsrEl2 &&& pmbsrWritableMask
  | .pmbsrEl3 => m.sys.fgt2.pmbsrEl3 &&& pmbsrWritableMask
  | .pmbidrEl1 => pmbidrValue
  | .pmsidrEl1 => pmsidrValue
  | .pmsfcrEl1 => m.sys.fgt2.pmsfcrEl1 &&& pmsfcrWritableMask
  | .pmsevfrEl1 => m.sys.fgt2.pmsevfrEl1
  | .pmslatfrEl1 => m.sys.fgt2.pmslatfrEl1 &&& pmslatfrWritableMask
  | .pmsnevfrEl1 => m.sys.fgt2.pmsnevfrEl1
  | .pmsicrEl1 => m.sys.fgt2.pmsicrEl1 &&& pmsicrWritableMask
  | .pmsirrEl1 => m.sys.fgt2.pmsirrEl1 &&& pmsirrWritableMask
  | .pmevcntr n =>
      if pmuUserEventReadBlocked m n.toNat then 0
      else pmuEventCounterValue m n.toNat
  | .pmevtyper n =>
      if pmuUserEventReadBlocked m n.toNat then 0
      else m.sys.pmuEvents.eventType n.toNat
  | .pmccntsvrEl1 => m.sys.pmuEvents.savedCycle
  | .pmicntsvrEl1 => m.sys.pmuEvents.savedInstr
  | .pmevcntsvr n => m.sys.pmuEvents.savedCounter n.toNat
  | .pmsscrEl1 => m.sys.pmuEvents.pmsscrEl1 &&& (pmsscrNCBit ||| pmsscrSSBit)
  | .pmxevcntrEl0 =>
      let idx := (m.sys.pmselrEl0 &&& 0x1F).toNat
      if idx == pmuCycleCounterIdx then
        if pmuUserCycleReadBlocked m then 0 else m.sys.pmccntrEl0
      else if pmuUserEventReadBlocked m idx then 0
      else pmuEventCounterValue m idx
  | .pmxevtyperEl0 =>
      let idx := (m.sys.pmselrEl0 &&& 0x1F).toNat
      if idx == pmuCycleCounterIdx then
        if pmuUserCycleReadBlocked m then 0 else m.sys.pmccfiltrEl0
      else if pmuUserEventReadBlocked m idx then 0
      else m.sys.pmuEvents.eventType idx
  | .mdscrEl1 => m.sys.mdscrEl1
  | .mdccintEl1 => m.sys.debug.mdccintEl1 &&& mdccintWritableMask
  | .mdccsrEl0 => m.sys.debug.mdccsrValue
  | .dbgdtrEl0 => m.sys.debug.dbgdtrValue
  | .dlrEl0 => m.sys.mte.dlrEl0
  | .dspsrEl0 => m.sys.mte.dspsrEl0 &&& dspsrWritableMask
  | .dbgdtrrxEl0 => m.sys.debug.dbgdtrrxValue
  | .dbgdtrtxEl0 => 0
  | .osdtrrxEl1 => m.sys.debug.dtrrx &&& dccDataMask
  | .osdtrtxEl1 => m.sys.debug.dtrtx &&& dccDataMask
  | .oseccrEl1 =>
      if (m.sys.oslarEl1 &&& 1) != 0 then
        m.sys.debug.oseccrEl1 &&& dccDataMask
      else 0
  | .mdrarEl1 => m.sys.debug.mdrarEl1
  | .dbgauthstatusEl1 => dbgAuthStatusValue
  | .dbgclaimsetEl1 => (0xFF : UInt64)
  | .dbgclaimclrEl1 => m.sys.debug.dbgClaimEl1 &&& dbgClaimMask
  | .dbgvcr32El2 => m.sys.debug.dbgVcr32El2 &&& dbgVcr32Mask
  | .dbgbvr n => m.sys.debug.bvr.getD (dbgSlotIndex m n.toNat) 0
  | .dbgbcr n => m.sys.debug.bcr.getD (dbgSlotIndex m n.toNat) 0
  | .dbgwvr n => m.sys.debug.wvr.getD (dbgSlotIndex m n.toNat) 0
  | .dbgwcr n => m.sys.debug.wcr.getD (dbgSlotIndex m n.toNat) 0
  | .oslarEl1 => m.sys.oslarEl1
  | .oslsrEl1 =>
      oslsrOslmValue ||| (if (m.sys.oslarEl1 &&& 1) != 0 then oslsrOsLockBit else 0)
  | .osdlrEl1 => m.sys.osdlrEl1 &&& osdlrDlkBit
  | .dbgprcrEl1 => m.sys.dbgprcrEl1 &&& dbgprcrCorenpdrqBit
  | .pfarEl1 => m.sys.fgt2.pfarEl1
  | .erxgsrEl1 => m.sys.fgt2.erxgsrEl1
  | .rcwSmaskEl1 => m.sys.fgt2.rcwSmaskEl1 &&& rcwSmaskWritableMask
  | .rcwMaskEl1 => m.sys.mte.rcwMaskEl1 &&& rcwMaskWritableMask
  | .cpacrmaskEl1 => m.sys.fgt2.cpacrmaskEl1
  | .sctlrMaskEl1 => m.sys.fgt2.sctlrMaskEl1
  | .sctlr2MaskEl1 => m.sys.fgt2.sctlr2MaskEl1
  | .tcrMaskEl1 => m.sys.fgt2.tcrMaskEl1
  | .tcr2MaskEl1 => m.sys.fgt2.tcr2MaskEl1
  | .cpacrAliasEl1 => m.sys.fgt2.cpacrAliasEl1
  | .sctlrAliasEl1 => m.sys.fgt2.sctlrAliasEl1
  | .sctlr2AliasEl1 => m.sys.fgt2.sctlr2AliasEl1
  | .tcrAliasEl1 => m.sys.fgt2.tcrAliasEl1
  | .tcr2AliasEl1 => m.sys.fgt2.tcr2AliasEl1
  | .actlrMaskEl1 => m.sys.fgt2.actlrMaskEl1
  | .actlrAliasEl1 => m.sys.fgt2.actlrAliasEl1
  | .pmecrEl1 => m.sys.fgt2.pmecrEl1
  | .pmiarEl1 => m.sys.fgt2.pmiarEl1
  | .pmicntrEl0 =>
      if pmuUserInstrReadBlocked m then 0 else m.sys.fgt2.pmicntrEl0
  | .pmicfiltrEl0 =>
      if pmuUserInstrReadBlocked m then 0 else m.sys.fgt2.pmicfiltrEl0
  | .pmuacrEl1 => m.sys.fgt2.pmuacrEl1 &&& pmuAllCounterMask
  | .mdselrEl1 => m.sys.fgt2.mdselrEl1 &&& mdselrWritableMask
  | .mdstepopEl1 => m.sys.fgt2.mdstepopEl1 &&& mdstepopOpcodeMask
  | .trfcrEl1 =>
      (if m.sys.currentEl == .el2 && effectiveHcrE2H m then
        m.sys.fgt2.trfcrEl2 else m.sys.fgt2.trfcrEl1) &&& trfcrWritableMask
  | .trfcrEl2 => m.sys.fgt2.trfcrEl2 &&& trfcrWritableMask
  | .trfcrEl12 => m.sys.fgt2.trfcrEl1 &&& trfcrWritableMask
  | .trcitecrEl1 =>
      (if m.sys.currentEl == .el2 && effectiveHcrE2H m then
        m.trcitecrEl2 else m.trcitecrEl1) &&& trcitecrWritableMask
  | .trcitecrEl2 => m.trcitecrEl2 &&& trcitecrWritableMask
  | .trcitecrEl12 => m.trcitecrEl1 &&& trcitecrWritableMask
  | .trblimitrEl1 => m.sys.fgt2.trblimitrEl1 &&& trblimitrWritableMask
  | .trbbaserEl1 => m.sys.fgt2.trbbaserEl1 &&& trbbaserWritableMask
  | .trbptrEl1 => m.sys.fgt2.trbptrEl1
  | .trbtrgEl1 => m.sys.fgt2.trbtrgEl1 &&& trbtrgWritableMask
  | .trbmarEl1 => m.sys.fgt2.trbmarEl1 &&& trbmarWritableMask
  | .trbidrEl1 => trbidrValue m
  | .trbsrEl1 =>
      let base : UInt64 :=
        if m.sys.currentEl == .el2 && effectiveHcrE2H m &&
            trfcrEl2EeActive m then m.sys.fgt2.trbsrEl2
        else m.sys.fgt2.trbsrEl1
      base &&& trbsrWritableMask
  | .trbsrEl2 => m.sys.fgt2.trbsrEl2 &&& trbsrWritableMask
  | .trbsrEl3 => m.sys.fgt2.trbsrEl3 &&& trbsrWritableMask
  | .trbsrEl12 => m.sys.fgt2.trbsrEl1 &&& trbsrWritableMask
  | .trbmpamEl1 => m.sys.fgt2.trbmpamEl1 &&& trbmpamWritableMask
  | .mair2El1 =>
      if m.sys.currentEl == .el2 && effectiveHcrE2H m then
        m.sys.fgt2.mair2El2 else m.sys.fgt2.mair2El1
  | .mair2El2 => m.sys.fgt2.mair2El2
  | .mair2El3 => m.sys.fgt2.mair2El3
  | .mair2El12 => m.sys.fgt2.mair2El1
  | .amair2El1 =>
      if m.sys.currentEl == .el2 && effectiveHcrE2H m then
        m.sys.fgt2.amair2El2 else m.sys.fgt2.amair2El1
  | .amair2El2 => m.sys.fgt2.amair2El2
  | .amair2El3 => m.sys.fgt2.amair2El3
  | .amair2El12 => m.sys.fgt2.amair2El1
  | .mecidP0El2 => m.sys.fgt2.mecidP0El2 &&& mecidWritableMask
  | .mecidA0El2 => m.sys.fgt2.mecidA0El2 &&& mecidWritableMask
  | .mecidP1El2 => m.sys.fgt2.mecidP1El2 &&& mecidWritableMask
  | .mecidA1El2 => m.sys.fgt2.mecidA1El2 &&& mecidWritableMask
  | .vmecidPEl2 => m.sys.fgt2.vmecidPEl2 &&& mecidWritableMask
  | .vmecidAEl2 => m.sys.fgt2.vmecidAEl2 &&& mecidWritableMask
  | .mecidRlAEl3 => m.sys.fgt2.mecidRlAEl3 &&& mecidWritableMask
  | .mecidrEl2 => mecidrEl2Value
  | .hacdbsbrEl2 => m.sys.fgt2.hacdbsbrEl2
  | .hacdbsconsEl2 => m.sys.fgt2.hacdbsconsEl2 &&& hacdbsConsMask
  | .gpccrEl3 => gpccrValue m
  | .gptbrEl3 => gptbrValue m
  | .gpcbwEl3 => m.sys.fgt2.gpcbwEl3 &&& gpcbwFieldMask
  | .hdbssbrEl2 => hdbssbrWritableValue m.sys.fgt2.hdbssbrEl2
  | .hdbssprodEl2 => m.sys.fgt2.hdbssprodEl2 &&& hdbssProdMask
  | .spmaccessrEl1 =>
      (if m.sys.currentEl == .el2 && effectiveHcrE2H m then
        m.sys.fgt2.spmu.spmaccessrEl2 else m.sys.fgt2.spmu.spmaccessrEl1) &&&
        spmAccessrWritableMask
  | .spmaccessrEl2 => m.sys.fgt2.spmu.spmaccessrEl2 &&& spmAccessrWritableMask
  | .spmaccessrEl3 => m.sys.fgt2.spmu.spmaccessrEl3 &&& spmAccessrWritableMask
  | .spmselrEl0 => m.sys.fgt2.spmu.spmselrEl0 &&& spmSelrWritableMask
  | .spmcrEl0 =>
      if spmSelectedImplemented m then
        m.sys.fgt2.spmu.spmcrEl0 &&& spmcrWritableMask
      else 0
  | .spmcntensetEl0 | .spmcntenclrEl0 =>
      if spmSelectedImplemented m then
        m.sys.fgt2.spmu.spmcntensetEl0 &&& spmCounterMask
      else 0
  | .spmintensetEl1 | .spmintenclrEl1 =>
      if spmSelectedImplemented m then
        m.sys.fgt2.spmu.spmintensetEl1 &&& spmCounterMask
      else 0
  | .spmovssetEl0 | .spmovsclrEl0 =>
      if spmSelectedImplemented m then
        m.sys.fgt2.spmu.spmovssetEl0 &&& spmCounterMask
      else 0
  | .spmscrEl1 =>
      if spmSelectedImplemented m then
        (m.sys.fgt2.spmu.spmscrEl1 &&& spmscrWritableMask) ||| spmscrRaoBit
      else 0
  | .spmrootcrEl3 =>
      if spmSelectedImplemented m then
        (m.sys.fgt2.spmu.spmrootcrEl3 &&& spmrootcrWritableMask) |||
          spmrootcrRaoBit
      else 0
  | .spmcfgrEl1 => if spmSelectedImplemented m then spmcfgrValue else 0
  | .spmiidrEl1 => if spmSelectedImplemented m then spmiidrValue else 0
  | .spmdevarchEl1 => if spmSelectedImplemented m then spmdevarchValue else 0
  | .spmdevaffEl1 => if spmSelectedImplemented m then spmdevaffValue else 0
  | .spmzrEl0 => 0
  | .spmSpec .cgcr _ => 0
  | .spmSpec kind n =>
      let idx := spmCounterIndex m n
      if !spmCounterImplemented m idx then 0
      else match kind with
        | .evcntr => spmCounterValue m idx
        | .evtyper => spmEvTyperValue m idx
        | .evfiltr => spmEvFiltrValue m idx
        | .evfilt2r => spmEvFilt2RValue m idx
        | .cgcr => 0
  | .iccIar0El1 => 1023
  | .iccEoir0El1 => 0
  | .iccIar1El1 => 1023
  | .iccEoir1El1 => 0
  | .iccBpr0El1 => m.gic.iccBpr0El1
  | .iccIgrpen0El1 => m.gic.iccIgrpen0El1
  | .iccSgi0rEl1 | .iccSgi1rEl1 | .iccAsgi1rEl1 => 0
  | .iccAp0r0El1 => m.gic.iccAp.ap0r0 &&& 0xFFFFFFFF
  | .iccAp0r1El1 => m.gic.iccAp.ap0r1 &&& 0xFFFFFFFF
  | .iccAp0r2El1 => m.gic.iccAp.ap0r2 &&& 0xFFFFFFFF
  | .iccAp0r3El1 => m.gic.iccAp.ap0r3 &&& 0xFFFFFFFF
  | .iccAp1r0El1 => m.gic.iccAp.ap1r0 &&& 0xFFFFFFFF
  | .iccAp1r1El1 => m.gic.iccAp.ap1r1 &&& 0xFFFFFFFF
  | .iccAp1r2El1 => m.gic.iccAp.ap1r2 &&& 0xFFFFFFFF
  | .iccAp1r3El1 => m.gic.iccAp.ap1r3 &&& 0xFFFFFFFF
  | .iccPmrEl1 =>
      (m.gic.priorityMaskFor (m.sys.security == .secure)).toUInt64
  | .iccSreEl1 => m.gic.iccSreEl1
  | .mpuirEl1 => mpuirEl1Value
  | .mpuirEl2 => mpuirEl2Value
  | .trcSeqrstevr => m.trc.seqrstevr &&& trcSeqrstevrMask
  | .trcSeqstr => m.trc.seqstr &&& trcSeqstrMask
  | .trcPrgctlr => m.trc.prgctlr &&& trcPrgctlrMask
  | .trcStatr => trcStatrValue m.trc.prgctlr
  | .trcConfigr => m.trc.configr &&& trcConfigrMask
  | .trcEventctl0r => m.trc.eventctl0r &&& trcEventctl0rMask
  | .trcEventctl1r => m.trc.eventctl1r &&& trcEventctl1rMask
  | .trcStallctlr => m.trc.stallctlr &&& trcStallctlrMask
  | .trcTsctlr => m.trc.tsctlr &&& trcTsctlrMask
  | .trcSyncpr => m.trc.syncpr &&& trcSyncprMask
  | .trcCcctlr => m.trc.ccctlr &&& trcCcctlrMask
  | .trcBbctlr => m.trc.bbctlr &&& trcBbctlrMask
  | .trcTraceidr => m.trc.traceidr &&& trcTraceidrMask
  | .trcVictlr => m.trc.victlr &&& trcVictlrMask
  | .trcIdr0 => trcIdr0Value
  | .trcIdr1 => trcIdr1Value
  | .trcIdr2 => trcIdr2Value
  | .trcIdr3 => trcIdr3Value
  | .trcIdr4 => trcIdr4Value
  | .trcIdr5 => trcIdr5Value
  | .trcIdr6 => trcIdr6Value
  | .trcIdr7 => trcIdr7Value
  | .trcIdr8 => trcIdr8Value
  | .trcIdr9 => trcIdr9Value
  | .trcIdr10 => trcIdr10Value
  | .trcIdr11 => trcIdr11Value
  | .trcIdr12 => trcIdr12Value
  | .trcIdr13 => trcIdr13Value
  | .prenrEl1 => mpuPrenrValue m.mpu.prlarEl1
  | .prenrEl2 => mpuPrenrValue m.mpu.prlarEl2
  | .prselrEl1 => m.mpu.prselrEl1
  | .prselrEl2 => m.mpu.prselrEl2
  | .prbarEl1 => m.mpu.prbarEl1.getD m.mpu.prselrEl1.toNat 0
  | .prbarEl2 => m.mpu.prbarEl2.getD m.mpu.prselrEl2.toNat 0
  | .prlarEl1 => m.mpu.prlarEl1.getD m.mpu.prselrEl1.toNat 0
  | .prlarEl2 => m.mpu.prlarEl2.getD m.mpu.prselrEl2.toNat 0
  | .iccSreEl2 => m.gic.iccSreEl2 &&& iccSreWritableMask
  | .iccSreEl3 => m.gic.iccSreEl3 &&& iccSreWritableMask
  | .iccCtlrEl3 => m.gic.iccCtlrEl3 &&& iccCtlrEl3WritableMask
  | .iccIgrpen1El3 => m.gic.iccIgrpen1El3 &&& iccIgrpen1El3WritableMask
  | .iccIgrpen1El1 => m.gic.iccIgrpen1El1
  | .iccBpr1El1 => m.gic.iccBpr1El1
  | .iccCtlrEl1 => m.gic.iccCtlrEl1
  | .iccRprEl1 =>
      m.gic.runningPriority.toUInt64 |||
        (if m.gic.activeNmi then iccRprNmiBit else 0)
  | .iccHppir1El1 =>
      let virtualVlpiNmi :=
        (m.sys.hcrEl2 &&& hcrImoBit) != 0 && m.gic.pendingNmiVlpi?.isSome
      match m.gic.pendingNmi? with
      | some _ => intidNmi.toUInt64
      | none =>
          if virtualVlpiNmi then intidNmi.toUInt64
          else
            match m.gic.pendingGroup1Irq? with
            | some irq => UInt64.ofNat irq
            | none => intidSpurious.toUInt64
  | .iccHppir0El1 =>
      match m.gic.pendingNmi? with
      | some _ => UInt64.ofNat intidNmi
      | none =>
          match m.gic.pendingGroup0Irq? with
          | some irq => UInt64.ofNat irq
          | none => UInt64.ofNat intidSpurious
  | .iccNmiar1El1 => intidSpurious.toUInt64
  | .isrEl1 => isrEl1Value m
  | .iccDirEl1 => 0
  | .tpidrEl0 => m.sys.tpidrEl0
  | .scxtnumEl0 => m.sys.fgt2.scxtnumEl0
  | .tpidr2El0 => m.sys.fgt2.tpidr2El0
  | .tpidrEl1 => m.sys.tpidrEl1
  | .scxtnumEl1 => m.sys.fgt2.scxtnumEl1
  | .tpidrroEl0 => m.sys.tpidrroEl0
  | .cntkctlEl1 => m.sys.cntkctlEl1
  | .spEl0 => m.sys.spEl0
  | .spEl1 => m.sys.spEl1
  | .nzcv =>
      (if m.cpu.flags.n then (1 : UInt64) <<< 31 else 0) |||
      (if m.cpu.flags.z then (1 : UInt64) <<< 30 else 0) |||
      (if m.cpu.flags.c then (1 : UInt64) <<< 29 else 0) |||
      (if m.cpu.flags.v then (1 : UInt64) <<< 28 else 0)
  | .daif =>
      (if m.sys.pstate.d then (1 : UInt64) <<< 9 else 0) |||
      (if m.sys.pstate.a then (1 : UInt64) <<< 8 else 0) |||
      (if m.sys.pstate.i then (1 : UInt64) <<< 7 else 0) |||
      (if m.sys.pstate.f then (1 : UInt64) <<< 6 else 0)
  | .currentEl =>
      match m.sys.currentEl with
      | .el0 => 0 | .el1 => 4 | .el2 => 8 | .el3 => 12
  | .spsel => if m.sys.pstate.spSel then 1 else 0
  | .cntvoffEl2 => m.sys.cntvoffEl2
  | .cnthctlEl2 => m.sys.cnthctlEl2
  | .cnthpCvalEl2 => m.hptimer.cntpCval
  | .cnthpCtlEl2 =>
      let ctl := m.hptimer.cntpCtl
      if m.timer.cntpct >= m.hptimer.cntpCval then
        ctl ||| GenericTimer.istatusBit
      else ctl &&& ~~~GenericTimer.istatusBit
  | .cnthpTvalEl2 =>
      (m.hptimer.cntpCval - m.timer.cntpct) &&& 0xFFFFFFFF
  | .cnthvCvalEl2 => m.hvtimer.cntpCval
  | .cnthvCtlEl2 =>
      let ctl := m.hvtimer.cntpCtl
      if m.vtimer.cntpct >= m.hvtimer.cntpCval then
        ctl ||| GenericTimer.istatusBit
      else ctl &&& ~~~GenericTimer.istatusBit
  | .cnthvTvalEl2 =>
      (m.hvtimer.cntpCval - m.vtimer.cntpct) &&& 0xFFFFFFFF
  | .cnthpsCvalEl2 => m.hpsTimer.cntpCval
  | .cnthpsCtlEl2 =>
      let ctl := m.hpsTimer.cntpCtl
      if m.timer.cntpct >= m.hpsTimer.cntpCval then
        ctl ||| GenericTimer.istatusBit
      else ctl &&& ~~~GenericTimer.istatusBit
  | .cnthpsTvalEl2 =>
      (m.hpsTimer.cntpCval - m.timer.cntpct) &&& 0xFFFFFFFF
  | .cnthvsCvalEl2 => m.hvsTimer.cntpCval
  | .cnthvsCtlEl2 =>
      let ctl := m.hvsTimer.cntpCtl
      if m.vtimer.cntpct >= m.hvsTimer.cntpCval then
        ctl ||| GenericTimer.istatusBit
      else ctl &&& ~~~GenericTimer.istatusBit
  | .cnthvsTvalEl2 =>
      (m.hvsTimer.cntpCval - m.vtimer.cntpct) &&& 0xFFFFFFFF
  | .cntpsCvalEl1 => m.sptimer.cntpCval
  | .cntpsCtlEl1 =>
      let ctl := m.sptimer.cntpCtl
      if m.timer.cntpct >= m.sptimer.cntpCval then
        ctl ||| GenericTimer.istatusBit
      else ctl &&& ~~~GenericTimer.istatusBit
  | .cntpsTvalEl1 =>
      (m.sptimer.cntpCval - m.timer.cntpct) &&& 0xFFFFFFFF
  | .sctlrEl2 => m.sys.sctlrEl2
  | .sctlr2El2 => m.sys.fgt2.sctlr2El2
  | .ttbr0El2 => m.sys.ttbr0El2
  | .tcrEl2 => m.sys.tcrEl2
  | .mairEl2 => m.sys.mairEl2
  | .vpidrEl2 => m.sys.vpidrEl2
  | .ichHcrEl2 => m.sys.ichHcrEl2
  | .ichVmcrEl2 => m.sys.ichVmcrEl2
  | .ichVtrEl2 => ichVtrValue
  | .ichMisrEl2 => m.gic.maintenanceMisr
  | .ichEisrEl2 => m.gic.ichEisrValue
  | .ichElrsrEl2 => m.gic.ichElrsrValue
  | .ichAp0r0El2 => m.gic.ichAp.ap0r0 &&& 0xFFFFFFFF
  | .ichAp0r1El2 => m.gic.ichAp.ap0r1 &&& 0xFFFFFFFF
  | .ichAp0r2El2 => m.gic.ichAp.ap0r2 &&& 0xFFFFFFFF
  | .ichAp0r3El2 => m.gic.ichAp.ap0r3 &&& 0xFFFFFFFF
  | .ichAp1r0El2 => m.gic.ichAp.ap1r0 &&& 0xFFFFFFFF
  | .ichAp1r1El2 => m.gic.ichAp.ap1r1 &&& 0xFFFFFFFF
  | .ichAp1r2El2 => m.gic.ichAp.ap1r2 &&& 0xFFFFFFFF
  | .ichAp1r3El2 => m.gic.ichAp.ap1r3 &&& 0xFFFFFFFF
  | .ichLr0El2 => m.gic.getIchLr 0
  | .ichLr1El2 => m.gic.getIchLr 1
  | .ichLr2El2 => m.gic.getIchLr 2
  | .ichLr3El2 => m.gic.getIchLr 3
  | .ichLr4El2 => m.gic.getIchLr 4
  | .ichLr5El2 => m.gic.getIchLr 5
  | .ichLr6El2 => m.gic.getIchLr 6
  | .ichLr7El2 => m.gic.getIchLr 7
  | .ichLr8El2 => m.gic.getIchLr 8
  | .ichLr9El2 => m.gic.getIchLr 9
  | .ichLr10El2 => m.gic.getIchLr 10
  | .ichLr11El2 => m.gic.getIchLr 11
  | .ichLr12El2 => m.gic.getIchLr 12
  | .ichLr13El2 => m.gic.getIchLr 13
  | .ichLr14El2 => m.gic.getIchLr 14
  | .ichLr15El2 => m.gic.getIchLr 15
  | .svcr => m.cpu.sme.svcr
  | .fpmr => m.cpu.fpmr &&& fpmrWritableMask
  | .fpcr => m.cpu.fp.fpcr &&& fpcrWritableMaskFor (featAfpImplemented m)
  | .fpsr => (m.cpu.fp.fpsr &&& fpsrWritableMask).toUInt64
  | .tco => if m.sys.pstate.tco then spsrTcoBit else 0
  | .pan => if m.sys.pstate.pan then spsrPanBit else 0
  | .uao => if m.sys.pstate.uao then spsrUaoBit else 0
  | .dit => if m.sys.pstate.dit then spsrDitBit else 0
  | .ssbs => if m.sys.pstate.ssbs then spsrSsbsBit else 0
  | .allint => if m.sys.pstate.allint then spsrAllintBit else 0
  | .scrEl3 => m.sys.scrEl3
  | .mdcrEl3 => m.sys.mdcrEl3
  | .tpidrEl3 => m.sys.fgt2.tpidrEl3
  | .scxtnumEl3 => m.sys.fgt2.scxtnumEl3
  | .vbarEl3 => m.sys.vbarEl3
  | .rmrEl3 => (m.sys.mte.rmrEl3 &&& rmrEl3RrBit) ||| rmrEl3Aa64Bit
  | .rvbarEl3 => rvbarEl3ResetAddress
  | .spsrIrq => 0
  | .spsrAbt => 0
  | .spsrUnd => 0
  | .spsrFiq => 0
  | .dacr32El2 => 0
  | .fpexc32El2 => 0
  | .ifsr32El2 => 0
  | .sder32El2 => 0
  | .sder32El3 => 0
  | .rmrEl1 | .rmrEl2 | .rvbarEl1 | .rvbarEl2 => 0
  | .elrEl3 => m.sys.elrEl3
  | .spsrEl3 => packPState m.sys.spsrEl3
  | .esrEl3 => m.sys.esrEl3.toUInt64
  | .farEl3 => m.sys.farEl3
  | .sctlrEl3 => m.sys.sctlrEl3
  | .sctlr2El3 => m.sys.fgt2.sctlr2El3
  | .cptrEl3 => m.sys.cptrEl3
  | .smcrEl3 => m.sys.smcrEl3
  | .ttbr0El3 => m.sys.ttbr0El3
  | .tcrEl3 => effectiveTcrEl3 m
  | .mairEl3 => m.sys.mairEl3
  | .tfsrEl3 => m.sys.mte.tfsrEl3

def readSysReg (m : MachineState) (id : SysRegId) : UInt64 :=
  match id with
  | .disrEl1 =>
      if disrEl1MapsToVdisrEl2 m then readSysRegRaw m .vdisrEl2
      else if disrEl1MapsToVdisrEl3 m then readSysRegRaw m .vdisrEl3
      else if disrEl1ReadsZero m then 0
      else readSysRegRaw m .disrEl1
  | .ttbr0El12 => readSysRegRaw m .ttbr0El1
  | .ttbr1El12 => readSysRegRaw m .ttbr1El1
  | .sctlrEl1 | .sctlr2El1 | .tcr2El1 | .ttbr0El1 | .tcrEl1 | .mairEl1 | .smcrEl1 | .zcrEl1 | .vbarEl1 | .elrEl1
  | .pirEl1 | .pire0El1 | .porEl1
  | .spsrEl1 | .esrEl1 | .farEl1 | .spEl1 | .cntkctlEl1 | .scxtnumEl1
  | .afsr0El1 | .afsr1El1 | .amairEl1 | .ttbr1El1 | .mpambw1El1
  | .contextidrEl1 =>
      readSysRegRaw m (vheSysRegRedirect m id)
  | _ => readSysRegRaw m id

private def writeSpsrEl1State (m : MachineState) (v : UInt64) : MachineState :=
  let p := m.sys.spsrEl1
  let p' := { p with
    n := (v &&& ((1 : UInt64) <<< 31)) != 0,
    z := (v &&& ((1 : UInt64) <<< 30)) != 0,
    c := (v &&& ((1 : UInt64) <<< 29)) != 0,
    v := (v &&& ((1 : UInt64) <<< 28)) != 0,
    d := (v &&& ((1 : UInt64) <<< 9)) != 0,
    a := (v &&& ((1 : UInt64) <<< 8)) != 0,
    i := (v &&& ((1 : UInt64) <<< 7)) != 0,
    f := (v &&& ((1 : UInt64) <<< 6)) != 0,
    el := bitsToEl ((v >>> 2) &&& 3),
    spSel := (v &&& 1) != 0,
    tco := (v &&& spsrTcoBit) != 0,
    dit := (v &&& spsrDitBit) != 0,
    uao := (v &&& spsrUaoBit) != 0,
    pan := (v &&& spsrPanBit) != 0,
    ssbs := (v &&& spsrSsbsBit) != 0,
    allint := (v &&& spsrAllintBit) != 0,
    pm := (v &&& spsrPmBit) != 0,
    pacm := (v &&& spsrPacmBit) != 0,
    btype := ((v >>> 10) &&& (3 : UInt64)).toUInt32,
    exlock := (v &&& spsrExlockBit) != 0,
    virtualEl2 := ((v >>> 2) &&& 3) == 2 }
  { m with sys := { m.sys with spsrEl1 := p' } }

private def writeSysRegRaw (m : MachineState) (id : SysRegId) (v : UInt64) : MachineState :=
  match id with
  | .ttbr0El1 => writeTtbr0El1 m v
  | .ttbr1El1 => writeTtbr1El1 m v
  | .ttbr0El12 => writeTtbr0El1 m v
  | .ttbr1El12 => writeTtbr1El1 m v
  | .sctlrEl12 => writeSctlrEl1 m v
  | .sctlr2El12 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with sctlr2El1 := v &&& sctlr2WritableMask } } }
  | .cpacrEl12 => { m with sys := { m.sys with cpacrEl1 := v } }
  | .tcrEl12 => writeTcrEl1 m v
  | .mairEl12 => writeMairEl1 m v
  | .smcrEl12 => { m with sys := { m.sys with smcrEl1 := v } }
  | .vbarEl12 => writeVbarEl1 m v
  | .elrEl12 => writeElrEl1 m v
  | .spsrEl12 => writeSpsrEl1State m v
  | .esrEl12 => { m with sys := { m.sys with esrEl1 := v.toUInt32 } }
  | .farEl12 => writeFarEl1 m v
  | .contextidrEl12 => { m with sys := { m.sys with contextidrEl1 := v } }
  | .afsr0El12 => { m with sys := { m.sys with afsr0El1 := v } }
  | .afsr1El12 => { m with sys := { m.sys with afsr1El1 := v } }
  | .amairEl12 => { m with sys := { m.sys with amairEl1 := v } }
  | .zcrEl12 => { m with sys := { m.sys with zcrEl1 := v &&& smcrLenMask } }
  | .tfsrEl12 => { m with sys := { m.sys with
      mte := { m.sys.mte with tfsrEl1 := v &&& tfsrWritableMask } } }
  | .cntkctlEl12 => { m with sys := { m.sys with cntkctlEl1 := v } }
  | .scxtnumEl12 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with scxtnumEl1 := v } } }
  | .pfarEl12 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with pfarEl1 := v } } }
  | .brbcrEl12 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with brbcrEl1 := v &&& brbcrWritableMask } } }
  | .pmscrEl12 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with pmscrEl1 := v &&& pmscrWritableMask } } }
  | .mpam1El12 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with mpam1El1 := v &&& mpamLowFieldMask } } }
  | .spmaccessrEl12 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with spmu :=
        { m.sys.fgt2.spmu with
          spmaccessrEl1 := v &&& spmAccessrWritableMask } } } }
  | .sctlrEl1 => writeSctlrEl1 m v
  | .sctlr2El1 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with sctlr2El1 := v &&& sctlr2WritableMask } } }
  | .actlrEl1 => { m with sys := { m.sys with actlrEl1 := v } }
  | .tcrEl1 => writeTcrEl1 m v
  | .mairEl1 => writeMairEl1 m v
  | .cpacrEl1 => { m with sys := { m.sys with cpacrEl1 := v } }
  | .smcrEl1 => { m with sys := { m.sys with smcrEl1 := v } }
  | .smpriEl1 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with smpriEl1 := v &&& 0xF } } }
  | .vbarEl1 => writeVbarEl1 m v
  | .elrEl1 => writeElrEl1 m v
  | .spsrEl1 => writeSpsrEl1State m v
  | .esrEl1 => { m with sys := { m.sys with esrEl1 := v.toUInt32 } }
  | .farEl1 => writeFarEl1 m v
  | .contextidrEl1 => { m with sys := { m.sys with contextidrEl1 := v } }
  | .contextidrEl2 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with contextidrEl2 := v } } }
  | .afsr0El1 => { m with sys := { m.sys with afsr0El1 := v } }
  | .afsr1El1 => { m with sys := { m.sys with afsr1El1 := v } }
  | .amairEl1 => { m with sys := { m.sys with amairEl1 := v } }
  | .afsr0El2 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with afsr0El2 := v } } }
  | .afsr1El2 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with afsr1El2 := v } } }
  | .amairEl2 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with amairEl2 := v } } }
  | .afsr0El3 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with afsr0El3 := v } } }
  | .afsr1El3 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with afsr1El3 := v } } }
  | .amairEl3 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with amairEl3 := v } } }
  | .actlrEl2 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with actlrEl2 := v } } }
  | .actlrEl3 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with actlrEl3 := v } } }
  | .hpfarEl2 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with hpfarEl2 := v } } }
  | .pfarEl2 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with pfarEl2 := v } } }
  | .mfarEl3 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with mfarEl3 := v } } }
  | .disrEl1 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with disrEl1 := v } } }
  | .vdisrEl2 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with vdisrEl2 := v } } }
  | .vdisrEl3 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with vdisrEl3 := v } } }
  | .vsesrEl2 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with vsesrEl2 := v &&& vsesrSyndromeMask } } }
  | .vsesrEl3 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with vsesrEl3 := v &&& vsesrSyndromeMask } } }
  | .hacrEl2 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with hacrEl2 := v } } }
  | .sctlrMaskEl2 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with sctlrMaskEl2 := v } } }
  | .actlrMaskEl2 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with actlrMaskEl2 := v } } }
  | .cptrMaskEl2 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with cptrMaskEl2 := v } } }
  | .sctlr2MaskEl2 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with sctlr2MaskEl2 := v } } }
  | .tcrMaskEl2 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with tcrMaskEl2 := v } } }
  | .tcr2MaskEl2 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with tcr2MaskEl2 := v } } }
  | .ttbr1El2 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with ttbr1El2 := v } }, tlb := m.tlb.invalidateAll }
  | .vsttbrEl2 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with vsttbrEl2 := v } }, tlb := m.tlb.invalidateAll }
  | .vstcrEl2 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with vstcrEl2 := v } }, tlb := m.tlb.invalidateAll }
  | .mpambwIdrEl1 => m
  | .mpambw0El1 => { m with sys := { m.sys with mte :=
      { m.sys.mte with mpambw0El1 := v &&& mpambwCtrlWritableMask } } }
  | .mpambw1El1 => { m with sys := { m.sys with mte :=
      { m.sys.mte with mpambw1El1 := v &&& mpambwCtrlWritableMask } } }
  | .mpambwSmEl1 => { m with sys := { m.sys with mte :=
      { m.sys.mte with mpambwSmEl1 := v &&& mpambwCtrlWritableMask } } }
  | .mpambw2El2 => { m with sys := { m.sys with mte :=
      { m.sys.mte with mpambw2El2 := v &&& mpambw2WritableMask } } }
  | .mpambw3El3 => { m with sys := { m.sys with mte :=
      { m.sys.mte with mpambw3El3 := v &&& mpambw3WritableMask } } }
  | .mpambwCapEl2 => { m with sys := { m.sys with mte :=
      { m.sys.mte with mpambwCapEl2 := v &&& mpambwCapWritableMask } } }
  | .zcrEl1 => { m with sys := { m.sys with zcrEl1 := v &&& smcrLenMask } }
  | .zcrEl2 => { m with zcrEl2 := v &&& smcrLenMask }
  | .zcrEl3 => { m with zcrEl3 := v &&& smcrLenMask }
  | .accdataEl1 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with accdataEl1 := v &&& 0xFFFFFFFF } } }
  | .tcr2El1 | .tcr2El12 =>
      let sys' := { m.sys with
        fgt2 := { m.sys.fgt2 with s1pie := { m.sys.fgt2.s1pie with
          tcr2El1 := v &&& tcr2WritableMask } } }
      { m with sys := sys', tlb := m.tlb.invalidateAll }
  | .tcr2El2 =>
      let sys' := { m.sys with
        fgt2 := { m.sys.fgt2 with s1pie := { m.sys.fgt2.s1pie with
          tcr2El2 := v &&& tcr2El2WritableMask } } }
      { m with sys := sys', tlb := m.tlb.invalidateAll }
  | .pirEl1 | .pirEl12 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with s1pie := { m.sys.fgt2.s1pie with pirEl1 := v } } } }
  | .pire0El1 | .pire0El12 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with s1pie := { m.sys.fgt2.s1pie with pire0El1 := v } } } }
  | .porEl0 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with s1pie := { m.sys.fgt2.s1pie with porEl0 := v &&& porWritableMask } } } }
  | .porEl1 | .porEl12 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with s1pie := { m.sys.fgt2.s1pie with porEl1 := v &&& porWritableMask } } } }
  | .pirEl2 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with s1pie := { m.sys.fgt2.s1pie with pirEl2 := v } } } }
  | .pire0El2 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with s1pie := { m.sys.fgt2.s1pie with pire0El2 := v } } } }
  | .porEl2 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with s1pie := { m.sys.fgt2.s1pie with porEl2 := v &&& porWritableMask } } } }
  | .pirEl3 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with s1pie := { m.sys.fgt2.s1pie with pirEl3 := v } } } }
  | .porEl3 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with s1pie := { m.sys.fgt2.s1pie with porEl3 := v &&& porWritableMask } } } }
  | .s2pirEl2 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with s1pie := { m.sys.fgt2.s1pie with s2pirEl2 := v } } } }
  | .s2porEl1 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with s1pie := { m.sys.fgt2.s1pie with s2porEl1 := v } } } }
  | .gcscre0El1 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with gcs := { m.sys.fgt2.gcs with
        gcscre0El1 := v &&& gcscre0WritableMask } } } }
  | .gcscrEl1 =>
      if m.sys.currentEl == .el2 && effectiveHcrE2H m then
        { m with sys := { m.sys with
            fgt2 := { m.sys.fgt2 with gcs := { m.sys.fgt2.gcs with
              gcscrEl2 := v &&& gcscrWritableMask } } } }
      else
        { m with sys := { m.sys with
            fgt2 := { m.sys.fgt2 with gcs := { m.sys.fgt2.gcs with
              gcscrEl1 := v &&& gcscrWritableMask } } } }
  | .gcscrEl2 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with gcs := { m.sys.fgt2.gcs with
        gcscrEl2 := v &&& gcscrWritableMask } } } }
  | .gcscrEl3 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with gcs := { m.sys.fgt2.gcs with
        gcscrEl3 := v &&& gcscrWritableMask } } } }
  | .gcscrEl12 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with gcs := { m.sys.fgt2.gcs with
        gcscrEl1 := v &&& gcscrWritableMask } } } }
  | .gcsprEl0 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with gcs := { m.sys.fgt2.gcs with
        gcsprEl0 := v &&& gcsprPtrMask } } } }
  | .gcsprEl1 =>
      if m.sys.currentEl == .el2 && effectiveHcrE2H m then
        { m with sys := { m.sys with
            fgt2 := { m.sys.fgt2 with gcs := { m.sys.fgt2.gcs with
              gcsprEl2 := v &&& gcsprPtrMask } } } }
      else
        { m with sys := { m.sys with
            fgt2 := { m.sys.fgt2 with gcs := { m.sys.fgt2.gcs with
              gcsprEl1 := v &&& gcsprPtrMask } } } }
  | .gcsprEl2 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with gcs := { m.sys.fgt2.gcs with
        gcsprEl2 := v &&& gcsprPtrMask } } } }
  | .gcsprEl3 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with gcs := { m.sys.fgt2.gcs with
        gcsprEl3 := v &&& gcsprPtrMask } } } }
  | .gcsprEl12 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with gcs := { m.sys.fgt2.gcs with
        gcsprEl1 := v &&& gcsprPtrMask } } } }
  | .tfsrEl1 => { m with sys := { m.sys with
      mte := { m.sys.mte with tfsrEl1 := v &&& tfsrWritableMask } } }
  | .tfsre0El1 => { m with sys := { m.sys with
      mte := { m.sys.mte with tfsrEl0 := v &&& tfsrWritableMask } } }
  | .tco => { m with sys := { m.sys with
      pstate := { m.sys.pstate with tco := (v &&& spsrTcoBit) != 0 } } }
  | .pan =>
      let bit := (v &&& spsrPanBit) != 0
      { m with
          cpu := { m.cpu with pan := bit },
          sys := { m.sys with pstate := { m.sys.pstate with pan := bit } } }
  | .uao =>
      let bit := (v &&& spsrUaoBit) != 0
      { m with
          cpu := { m.cpu with uao := bit },
          sys := { m.sys with pstate := { m.sys.pstate with uao := bit } } }
  | .dit =>
      let bit := (v &&& spsrDitBit) != 0
      { m with
          cpu := { m.cpu with dit := bit },
          sys := { m.sys with pstate := { m.sys.pstate with dit := bit } } }
  | .ssbs =>
      let bit := (v &&& spsrSsbsBit) != 0
      { m with
          cpu := { m.cpu with ssbs := bit },
          sys := { m.sys with pstate := { m.sys.pstate with ssbs := bit } } }
  | .allint =>
      let bit := (v &&& spsrAllintBit) != 0
      { m with
          cpu := { m.cpu with allint := bit },
          sys := { m.sys with pstate := { m.sys.pstate with allint := bit } } }
  | .gcrEl1 => { m with sys := { m.sys with
      mte := { m.sys.mte with gcrEl1 := v &&& gcrEl1WritableMask } } }
  | .rgsrEl1 => { m with sys := { m.sys with
      mte := { m.sys.mte with rgsrEl1 := v &&& rgsrEl1SeedMask } } }
  | .apiaKeyLoEl1 => { m with cpu := { m.cpu with
      pauth := { m.cpu.pauth with apiaLo := v } } }
  | .apiaKeyHiEl1 => { m with cpu := { m.cpu with
      pauth := { m.cpu.pauth with apiaHi := v } } }
  | .apibKeyLoEl1 => { m with cpu := { m.cpu with
      pauth := { m.cpu.pauth with apibLo := v } } }
  | .apibKeyHiEl1 => { m with cpu := { m.cpu with
      pauth := { m.cpu.pauth with apibHi := v } } }
  | .apdaKeyLoEl1 => { m with cpu := { m.cpu with
      pauth := { m.cpu.pauth with apdaLo := v } } }
  | .apdaKeyHiEl1 => { m with cpu := { m.cpu with
      pauth := { m.cpu.pauth with apdaHi := v } } }
  | .apdbKeyLoEl1 => { m with cpu := { m.cpu with
      pauth := { m.cpu.pauth with apdbLo := v } } }
  | .apdbKeyHiEl1 => { m with cpu := { m.cpu with
      pauth := { m.cpu.pauth with apdbHi := v } } }
  | .apgaKeyLoEl1 => { m with cpu := { m.cpu with
      pauth := { m.cpu.pauth with apgaLo := v } } }
  | .apgaKeyHiEl1 => { m with cpu := { m.cpu with
      pauth := { m.cpu.pauth with apgaHi := v } } }
  | .cntpctEl0 | .cntpctssEl0 =>
      syncPhysicalTimerStatus
        { m with timer := { m.timer with cntpct := v } }
  | .cntpCvalEl0 | .cntpCvalEl02 =>
      let t := { m.timer with cntpCval := v }
      syncPhysicalTimerStatus { m with timer := t }
  | .cntpCtlEl0 | .cntpCtlEl02 =>
      let t := { m.timer with cntpCtl := v }
      syncPhysicalTimerStatus { m with timer := t }
  | .cntpTvalEl0 | .cntpTvalEl02 =>
      let t := { m.timer with
        cntpCval := physicalCounterValue m + signExtend32 (v &&& 0xFFFFFFFF) }
      syncPhysicalTimerStatus { m with timer := t }
  | .cntvctEl0 | .cntvctssEl0 => m
  | .cntvCvalEl0 | .cntvCvalEl02 =>
      let t := { m.vtimer with cntpCval := v }
      { m with vtimer := t.withIstatus }
  | .cntvCtlEl0 | .cntvCtlEl02 =>
      let t := { m.vtimer with cntpCtl := v }
      { m with vtimer := t.withIstatus }
  | .cntvTvalEl0 | .cntvTvalEl02 =>
      let t := { m.vtimer with
        cntpCval := m.vtimer.cntpct + signExtend32 (v &&& 0xFFFFFFFF) }
      { m with vtimer := t.withIstatus }
  | .cntfrqEl0 => { m with timer := { m.timer with cntfrqEl0 := v } }
  | .parEl1 => { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with parEl1 := v } } }
  | .dczidEl0 | .rndr | .rndrrs | .gmidEl1 | .midrEl1 | .mpidrEl1 | .idAa64Pfr0El1 | .idAa64Mmfr0El1 | .idAa64Isar0El1
  | .idAa64Mmfr3El1 | .idAa64Pfr1El1 | .idAa64Dfr0El1 | .idAa64Dfr1El1
  | .idAa64Dfr2El1
  | .idAa64Isar1El1 | .idAa64Isar2El1 | .idAa64Pfr2El1 | .idAa64Isar3El1
  | .idAa64Mmfr4El1 | .idAa64Mmfr1El1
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
  | .idIsar6El1
  | .revidrEl1 | .aidrEl1 | .smidrEl1 | .idPfr0El1
  | .ctrEl0 | .ccsidrEl1 | .clidrEl1 | .ccsidr2El1 => m
  | .ichVtrEl2 | .ichMisrEl2 | .ichEisrEl2 | .ichElrsrEl2 => m
  | .impDefCrn11El1 => { m with sys := { m.sys with impDefCrn11El1 := v } }
  | .impDefCrn15El1 => { m with sys := { m.sys with impDefCrn15El1 := v } }
  | .lorSaEl1 => { m with sys := { m.sys with lorSaEl1 := v } }
  | .lorEaEl1 => { m with sys := { m.sys with lorEaEl1 := v } }
  | .lorNEl1 => { m with sys := { m.sys with lorNEl1 := v } }
  | .lorCEl1 => { m with sys := { m.sys with lorCEl1 := v } }
  | .lorIdEl1 => m
  | .errIdrEl1 => m
  | .errSelrEl1 => { m with sys := { m.sys with errSelrEl1 := v } }
  | .erxFrEl1 => m
  | .erxCtlrEl1 => { m with sys := { m.sys with erxCtlrEl1 := v } }
  | .erxStatusEl1 => { m with sys := { m.sys with erxStatusEl1 := v } }
  | .erxAddrEl1 => { m with sys := { m.sys with erxAddrEl1 := v } }
  | .erxMisc0El1 => { m with sys := { m.sys with erxMisc0El1 := v } }
  | .erxMisc1El1 => { m with sys := { m.sys with erxMisc1El1 := v } }
  | .erxMisc2El1 => { m with sys := { m.sys with erxMisc2El1 := v } }
  | .erxMisc3El1 => { m with sys := { m.sys with erxMisc3El1 := v } }
  | .erxPfGfEl1 => m
  | .erxPfGctlEl1 => { m with sys := { m.sys with erxPfGctlEl1 := v } }
  | .erxPfGcdnEl1 => { m with sys := { m.sys with erxPfGcdnEl1 := v } }
  | .csselrEl1 => { m with sys := { m.sys with csselrEl1 := v } }
  | .hcrEl2 => { m with sys := { m.sys with hcrEl2 := v &&& hcrEl2ValidMask } }
  | .cptrEl2 => { m with sys := { m.sys with cptrEl2 := v } }
  | .smcrEl2 => { m with sys := { m.sys with smcrEl2 := v } }
  | .smprimapEl2 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with smprimapEl2 := v } } }
  | .vncrEl2 => { m with sys := { m.sys with vncrEl2 := v &&& ~~~(0xFFF : UInt64) } }
  | .vttbrEl2 => { m with sys := { m.sys with vttbrEl2 := v }, tlb := m.tlb.invalidateAll }
  | .vtcrEl2 => { m with sys := { m.sys with vtcrEl2 := v }, tlb := m.tlb.invalidateAll }
  | .vbarEl2 => { m with sys := { m.sys with vbarEl2 := v } }
  | .elrEl2 => { m with sys := { m.sys with elrEl2 := v } }
  | .spsrEl2 =>
      let p := m.sys.spsrEl2
      let p' := { p with
        n := (v &&& ((1 : UInt64) <<< 31)) != 0,
        z := (v &&& ((1 : UInt64) <<< 30)) != 0,
        c := (v &&& ((1 : UInt64) <<< 29)) != 0,
        v := (v &&& ((1 : UInt64) <<< 28)) != 0,
        d := (v &&& ((1 : UInt64) <<< 9)) != 0,
        a := (v &&& ((1 : UInt64) <<< 8)) != 0,
        i := (v &&& ((1 : UInt64) <<< 7)) != 0,
        f := (v &&& ((1 : UInt64) <<< 6)) != 0,
        el := bitsToEl ((v >>> 2) &&& 3),
        spSel := (v &&& 1) != 0,
        tco := (v &&& spsrTcoBit) != 0,
        dit := (v &&& spsrDitBit) != 0,
        uao := (v &&& spsrUaoBit) != 0,
        pan := (v &&& spsrPanBit) != 0,
        ssbs := (v &&& spsrSsbsBit) != 0,
        allint := (v &&& spsrAllintBit) != 0,
        pm := (v &&& spsrPmBit) != 0,
        pacm := (v &&& spsrPacmBit) != 0,
        btype := ((v >>> 10) &&& (3 : UInt64)).toUInt32,
        exlock := (v &&& spsrExlockBit) != 0,
        virtualEl2 := ((v >>> 2) &&& 3) == 2 }
      { m with sys := { m.sys with spsrEl2 := p' } }
  | .esrEl2 => { m with sys := { m.sys with esrEl2 := v.toUInt32 } }
  | .farEl2 => { m with sys := { m.sys with farEl2 := v } }
  | .spEl2 => { m with sys := { m.sys with spEl2 := v } }
  | .tpidrEl2 => { m with sys := { m.sys with tpidrEl2 := v } }
  | .scxtnumEl2 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with scxtnumEl2 := v } } }
  | .vmpidrEl2 => { m with sys := { m.sys with vmpidrEl2 := v } }
  | .cntpoffEl2 =>
      syncPhysicalTimerStatus { m with sys := { m.sys with cntpoffEl2 := v } }
  | .cntscaleEl2 => { m with timer :=
      { m.timer with cntscaleEl2 := v &&& cntscaleEl2Mask } }
  | .cntiscaleEl2 => { m with timer :=
      { m.timer with cntiscaleEl2 := v &&& cntiscaleEl2Mask } }
  | .cntvfrqEl2 => { m with timer :=
      { m.timer with cntvfrqEl2 := v &&& cntvfrqEl2Mask } }
  | .hcrxEl2 => { m with sys := { m.sys with hcrxEl2 := v &&& hcrxEl2ValidMask } }
  | .hstrEl2 => { m with sys := { m.sys with hstrEl2 := v &&& hstrEl2ValidMask } }
  | .tfsrEl2 => { m with sys := { m.sys with tfsrEl2 := v &&& tfsrWritableMask } }
  | .mdcrEl2 => { m with sys := { m.sys with mdcrEl2 := v } }
  | .hfgrtrEl2 => { m with sys := { m.sys with hfgrtrEl2 := v &&& hfgrtrEl2ValidMask } }
  | .hfgwtrEl2 => { m with sys := { m.sys with hfgwtrEl2 := v &&& hfgwtrEl2ValidMask } }
  | .hdfgrtrEl2 => { m with sys := { m.sys with hdfgrtrEl2 := v &&& hdfgrtrEl2ValidMask } }
  | .hdfgwtrEl2 => { m with sys := { m.sys with hdfgwtrEl2 := v &&& hdfgwtrEl2ValidMask } }
  | .hfgitrEl2 => { m with sys := { m.sys with hfgitrEl2 := v &&& hfgitrEl2ValidMask } }
  | .hdfgrtr2El2 => { m with sys := { m.sys with hdfgrtr2El2 := v &&& hdfgrtr2El2ValidMask } }
  | .hdfgwtr2El2 => { m with sys := { m.sys with hdfgwtr2El2 := v &&& hdfgwtr2El2ValidMask } }
  | .hfgrtr2El2 => { m with sys := { m.sys with hfgrtr2El2 := v &&& hfgrtr2El2ValidMask } }
  | .hfgwtr2El2 => { m with sys := { m.sys with hfgwtr2El2 := v &&& hfgwtr2El2ValidMask } }
  | .hfgitr2El2 => { m with sys := { m.sys with hfgitr2El2 := v &&& hfgitr2El2ValidMask } }
  | .fgwte3El3 =>
      { m with sys := { m.sys with
          fgwte3El3 := m.sys.fgwte3El3 ||| (v &&& fgwte3El3ValidMask) } }
  | .pmcrEl0 => writePmcrEl0 m v
  | .pmcntensetEl0 =>
      { m with sys := { m.sys with
          pmcntensetEl0 := m.sys.pmcntensetEl0 |||
            (v &&& pmuControlWriteMask m) } }
  | .pmcntenclrEl0 =>
      { m with sys := { m.sys with
          pmcntensetEl0 := m.sys.pmcntensetEl0 &&&
            ~~~(v &&& pmuControlWriteMask m) } }
  | .pmovssetEl0 =>
      { m with sys := { m.sys with
          pmovssetEl0 := m.sys.pmovssetEl0 |||
            (v &&& pmuControlWriteMask m) } }
  | .pmovsclrEl0 =>
      { m with sys := { m.sys with
          pmovssetEl0 := m.sys.pmovssetEl0 &&&
            ~~~(v &&& pmuControlWriteMask m) } }
  | .pmswincEl0 => writePmswincEl0 m v
  | .pmselrEl0 => { m with sys := { m.sys with pmselrEl0 := v &&& 0x1F } }
  | .pmccntrEl0 =>
      if pmuUserCycleWriteBlocked m then m
      else { m with sys := { m.sys with pmccntrEl0 := v } }
  | .pmccfiltrEl0 =>
      if pmuUserCycleWriteBlocked m then m
      else { m with sys := { m.sys with pmccfiltrEl0 := v } }
  | .pmuserenrEl0 =>
      { m with sys := { m.sys with
          pmuserenrEl0 := v &&& pmuPmuserenrWritableMask } }
  | .pmzrEl0 => writePmzrEl0 m v
  | .pmmirEl1 | .oslsrEl1 => m
  | .pmintensetEl1 =>
      { m with sys := { m.sys with
          pmintensetEl1 := m.sys.pmintensetEl1 |||
            (v &&& pmuControlWriteMask m) } }
  | .pmintenclrEl1 =>
      { m with sys := { m.sys with
          pmintensetEl1 := m.sys.pmintensetEl1 &&&
            ~~~(v &&& pmuControlWriteMask m) } }
  | .amcrEl0 =>
      { m with sys := { m.sys with pmuEvents :=
          { m.sys.pmuEvents with amcrEl0 := v &&& amuAmcrWritableMask } } }
  | .amcfgrEl0 | .amcgcrEl0 | .amcg1idrEl0 | .amevtyper0 _
  | .pmceid0El0 | .pmceid1El0 => m
  | .amuserenrEl0 =>
      { m with sys := { m.sys with pmuEvents :=
          { m.sys.pmuEvents with
              amUserEnrEl0 := v &&& amuAmuserenrEnBit } } }
  | .amcntenset0El0 => amuSetEnable0 m v
  | .amcntenclr0El0 => amuClearEnable0 m v
  | .amcntenset1El0 => amuSetEnable1 m v
  | .amcntenclr1El0 => amuClearEnable1 m v
  | .amevcntr0 n => amuSetCounter0 m n.toNat v
  | .amevcntr1 n => amuSetCounter1 m n.toNat v
  | .amevtyper1 n => amuSetEventType1 m n.toNat v
  | .amevcntvoff0 n => amuSetVoff0 m n.toNat v
  | .amevcntvoff1 n => amuSetVoff1 m n.toNat v
  | .hafgrtrEl2 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with hafgrtrEl2 := v &&& amuHafgrtrValidMask } } }
  | .mpamidrEl1 => m
  | .mpam0El1 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with mpam0El1 := v &&& mpamLowFieldMask } } }
  | .mpam1El1 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with mpam1El1 := v &&& mpamLowFieldMask } } }
  | .mpamSmEl1 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with mpamSmEl1 := v &&& mpamSmWritableMask } } }
  | .mpam2El2 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with mpam2El2 := v &&& mpam2WritableLowMask } } }
  | .mpam3El3 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with mpam3El3 := v &&& mpam3WritableMask } } }
  | .mpamHcrEl2 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with mpamHcrEl2 := v &&& mpamHcrWritableMask } } }
  | .mpamVpm n =>
      if n <= 7 then writeMpamVpmReg m n.toNat v
      else match TrcRegKind.ofSlot? n with
        | some (kind, idx) => trcRegWrite m kind idx.toNat v
        | none => m
  | .mpamVpmvEl2 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with mpamVpmvEl2 := v &&& mpamVpmvWritableMask } } }
  | .brbcrEl1 =>
      if m.sys.currentEl == .el2 && effectiveHcrE2H m then
        { m with sys := { m.sys with fgt2 :=
            { m.sys.fgt2 with
                brbcrEl2 := v &&& brbcrWritableMask } } }
      else
        { m with sys := { m.sys with fgt2 :=
            { m.sys.fgt2 with
                brbcrEl1 := v &&& brbcrWritableMask } } }
  | .brbcrEl2 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with brbcrEl2 := v &&& brbcrWritableMask } } }
  | .brbfcrEl1 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with brbfcrEl1 := v &&& brbfcrWritableMask } } }
  | .brbidr0El1 => m
  | .brbtsEl1 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with brbtsEl1 := v } } }
  | .brbInj kind =>
      let b := m.sys.fgt2.brbe
      let b' :=
        match kind with
        | .inf => brbWriteInfInject b v
        | .src => brbWriteSrcInject b v
        | .tgt => brbWriteTgtInject b v
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with brbe := b' } } }
  | .brbRec _ _ => m
  | .pmscrEl1 =>
      if m.sys.currentEl == .el2 && effectiveHcrE2H m then
        { m with sys := { m.sys with fgt2 :=
            { m.sys.fgt2 with pmscrEl2 := v &&& pmscrWritableMask } } }
      else
        { m with sys := { m.sys with fgt2 :=
            { m.sys.fgt2 with pmscrEl1 := v &&& pmscrWritableMask } } }
  | .pmscrEl2 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with pmscrEl2 := v &&& pmscrWritableMask } } }
  | .pmblimitrEl1 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with
              pmblimitrEl1 := v &&& pmblimitrWritableMask } } }
  | .pmbptrEl1 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with pmbptrEl1 := v } } }
  | .pmbsrEl1 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with pmbsrEl1 := v &&& pmbsrWritableMask } } }
  | .pmbsrEl2 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with pmbsrEl2 := v &&& pmbsrWritableMask } } }
  | .pmbsrEl3 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with pmbsrEl3 := v &&& pmbsrWritableMask } } }
  | .pmbidrEl1 | .pmsidrEl1 => m
  | .pmsfcrEl1 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with pmsfcrEl1 := v &&& pmsfcrWritableMask } } }
  | .pmsevfrEl1 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with pmsevfrEl1 := v } } }
  | .pmslatfrEl1 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with pmslatfrEl1 := v &&& pmslatfrWritableMask } } }
  | .pmsnevfrEl1 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with pmsnevfrEl1 := v } } }
  | .pmsicrEl1 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with pmsicrEl1 := v &&& pmsicrWritableMask } } }
  | .pmsirrEl1 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with pmsirrEl1 := v &&& pmsirrWritableMask } } }
  | .pmevcntr n =>
      if pmuUserEventWriteBlocked m n.toNat then m
      else pmuSetEventCounter m n.toNat v
  | .pmevtyper n =>
      if pmuUserEventWriteBlocked m n.toNat then m
      else pmuSetEventType m n.toNat v
  | .pmccntsvrEl1 | .pmevcntsvr _ | .pmicntsvrEl1 => m
  | .pmsscrEl1 => writePmsScrEl1 m v
  | .pmxevcntrEl0 =>
      let idx := (m.sys.pmselrEl0 &&& 0x1F).toNat
      if idx == pmuCycleCounterIdx then
        if pmuUserCycleWriteBlocked m then m
        else pmuSetCounterValue m idx v
      else if pmuUserEventWriteBlocked m idx then m
      else pmuSetCounterValue m idx v
  | .pmxevtyperEl0 =>
      let idx := (m.sys.pmselrEl0 &&& 0x1F).toNat
      if idx == pmuCycleCounterIdx then
        if pmuUserCycleWriteBlocked m then m
        else { m with sys := { m.sys with pmccfiltrEl0 := v } }
      else if pmuUserEventWriteBlocked m idx then m
      else pmuSetEventType m idx v
  | .mdscrEl1 => { m with sys := { m.sys with mdscrEl1 := v } }
  | .mdccintEl1 =>
      { m with sys := { m.sys with debug := { m.sys.debug with
          mdccintEl1 := v &&& mdccintWritableMask } } }
  | .mdccsrEl0 => m
  | .dlrEl0 => { m with sys := { m.sys with mte :=
      { m.sys.mte with dlrEl0 := v } } }
  | .dspsrEl0 => { m with sys := { m.sys with mte :=
      { m.sys.mte with dspsrEl0 := v &&& dspsrWritableMask } } }
  | .dbgdtrEl0 =>
      { m with sys := { m.sys with debug := { m.sys.debug with
          dtrrx := (v >>> 32) &&& dccDataMask
          dtrtx := v &&& dccDataMask
          txFull := true } } }
  | .dbgdtrrxEl0 => m
  | .dbgdtrtxEl0 =>
      { m with sys := { m.sys with debug := { m.sys.debug with
          dtrtx := v &&& dccDataMask
          txFull := true } } }
  | .osdtrrxEl1 =>
      { m with sys := { m.sys with debug := { m.sys.debug with
          dtrrx := v &&& dccDataMask } } }
  | .osdtrtxEl1 =>
      { m with sys := { m.sys with debug := { m.sys.debug with
          dtrtx := v &&& dccDataMask } } }
  | .oseccrEl1 =>
      if (m.sys.oslarEl1 &&& 1) != 0 then
        { m with sys := { m.sys with debug := { m.sys.debug with
            oseccrEl1 := v &&& dccDataMask } } }
      else m
  | .mdrarEl1 | .dbgauthstatusEl1 => m
  | .dbgclaimsetEl1 =>
      { m with sys := { m.sys with debug := { m.sys.debug with
          dbgClaimEl1 := (m.sys.debug.dbgClaimEl1 |||
            (v &&& dbgClaimMask)) &&& dbgClaimMask } } }
  | .dbgclaimclrEl1 =>
      { m with sys := { m.sys with debug := { m.sys.debug with
          dbgClaimEl1 := (m.sys.debug.dbgClaimEl1 &&&
            ~~~(v &&& dbgClaimMask)) &&& dbgClaimMask } } }
  | .dbgvcr32El2 =>
      { m with sys := { m.sys with debug := { m.sys.debug with
          dbgVcr32El2 := v &&& dbgVcr32Mask } } }
  | .dbgbvr n =>
      let idx := dbgSlotIndex m n.toNat
      if idx < dbgNumSlots then
        { m with sys := { m.sys with debug := m.sys.debug.setBvr idx v } }
      else m
  | .dbgbcr n =>
      let idx := dbgSlotIndex m n.toNat
      if idx < dbgNumSlots then
        { m with sys := { m.sys with debug := m.sys.debug.setBcr idx v } }
      else m
  | .dbgwvr n =>
      let idx := dbgSlotIndex m n.toNat
      if idx < dbgNumSlots then
        { m with sys := { m.sys with debug := m.sys.debug.setWvr idx (v &&& ~~~(3 : UInt64)) } }
      else m
  | .dbgwcr n =>
      let idx := dbgSlotIndex m n.toNat
      if idx < dbgNumSlots then
        { m with sys := { m.sys with debug := m.sys.debug.setWcr idx v } }
      else m
  | .oslarEl1 => { m with sys := { m.sys with oslarEl1 := v &&& 1 } }
  | .osdlrEl1 =>
      { m with sys := { m.sys with osdlrEl1 := v &&& osdlrDlkBit } }
  | .dbgprcrEl1 =>
      { m with sys := { m.sys with dbgprcrEl1 := v &&& dbgprcrCorenpdrqBit } }
  | .pfarEl1 => { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with pfarEl1 := v } } }
  | .rcwSmaskEl1 => { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with rcwSmaskEl1 := v &&& rcwSmaskWritableMask } } }
  | .rcwMaskEl1 => { m with sys := { m.sys with mte := { m.sys.mte with rcwMaskEl1 := v &&& rcwMaskWritableMask } } }
  | .cpacrmaskEl1 => { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with cpacrmaskEl1 := v } } }
  | .sctlrMaskEl1 => { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with sctlrMaskEl1 := v } } }
  | .sctlr2MaskEl1 => { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with sctlr2MaskEl1 := v } } }
  | .tcrMaskEl1 => { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with tcrMaskEl1 := v } } }
  | .tcr2MaskEl1 => { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with tcr2MaskEl1 := v } } }
  | .cpacrAliasEl1 => { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with cpacrAliasEl1 := v } } }
  | .sctlrAliasEl1 => { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with sctlrAliasEl1 := v } } }
  | .sctlr2AliasEl1 => { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with sctlr2AliasEl1 := v } } }
  | .tcrAliasEl1 => { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with tcrAliasEl1 := v } } }
  | .tcr2AliasEl1 => { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with tcr2AliasEl1 := v } } }
  | .actlrMaskEl1 => { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with actlrMaskEl1 := v } } }
  | .actlrAliasEl1 => { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with actlrAliasEl1 := v } } }
  | .pmecrEl1 => { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with pmecrEl1 := v } } }
  | .pmiarEl1 => { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with pmiarEl1 := v } } }
  | .pmicntrEl0 =>
      if pmuUserInstrWriteBlocked m then m
      else { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with pmicntrEl0 := v } } }
  | .pmicfiltrEl0 =>
      if pmuUserInstrWriteBlocked m then m
      else { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with pmicfiltrEl0 := v } } }
  | .pmuacrEl1 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with pmuacrEl1 := v &&& pmuAllCounterMask } } }
  | .mdselrEl1 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with mdselrEl1 := v &&& mdselrWritableMask } } }
  | .mdstepopEl1 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with mdstepopEl1 := v &&& mdstepopOpcodeMask } } }
  | .trfcrEl1 =>
      if m.sys.currentEl == .el2 && effectiveHcrE2H m then
        { m with sys := { m.sys with fgt2 :=
            { m.sys.fgt2 with trfcrEl2 := v &&& trfcrWritableMask } } }
      else
        { m with sys := { m.sys with fgt2 :=
            { m.sys.fgt2 with trfcrEl1 := v &&& trfcrWritableMask } } }
  | .trfcrEl2 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with trfcrEl2 := v &&& trfcrWritableMask } } }
  | .trfcrEl12 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with trfcrEl1 := v &&& trfcrWritableMask } } }
  | .trcitecrEl1 =>
      if m.sys.currentEl == .el2 && effectiveHcrE2H m then
        { m with trcitecrEl2 := v &&& trcitecrWritableMask }
      else
        { m with trcitecrEl1 := v &&& trcitecrWritableMask }
  | .trcitecrEl2 =>
      { m with trcitecrEl2 := v &&& trcitecrWritableMask }
  | .trcitecrEl12 =>
      { m with trcitecrEl1 := v &&& trcitecrWritableMask }
  | .pmbmarEl1 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with pmbmarEl1 := v &&& pmbmarWritableMask } } }
  | .pmsdsfrEl1 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with pmsdsfrEl1 := v &&& pmsdsfrWritableMask } } }
  | .trblimitrEl1 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with trblimitrEl1 := v &&& trblimitrWritableMask } } }
  | .trbbaserEl1 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with trbbaserEl1 := v &&& trbbaserWritableMask } } }
  | .trbptrEl1 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with trbptrEl1 := v } } }
  | .trbtrgEl1 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with trbtrgEl1 := v &&& trbtrgWritableMask } } }
  | .trbmarEl1 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with trbmarEl1 := v &&& trbmarWritableMask } } }
  | .trbidrEl1 => m
  | .trbsrEl1 =>
      if m.sys.currentEl == .el2 && effectiveHcrE2H m &&
          trfcrEl2EeActive m then
        { m with sys := { m.sys with fgt2 :=
            { m.sys.fgt2 with trbsrEl2 := v &&& trbsrWritableMask } } }
      else
        { m with sys := { m.sys with fgt2 :=
            { m.sys.fgt2 with trbsrEl1 := v &&& trbsrWritableMask } } }
  | .trbsrEl2 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with trbsrEl2 := v &&& trbsrWritableMask } } }
  | .trbsrEl3 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with trbsrEl3 := v &&& trbsrWritableMask } } }
  | .trbsrEl12 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with trbsrEl1 := v &&& trbsrWritableMask } } }
  | .trbmpamEl1 =>
      { m with sys := { m.sys with fgt2 :=
          { m.sys.fgt2 with trbmpamEl1 := v &&& trbmpamWritableMask } } }
  | .mair2El1 =>
      if m.sys.currentEl == .el2 && effectiveHcrE2H m then
        { m with sys := { m.sys with fgt2 :=
            { m.sys.fgt2 with mair2El2 := v } } }
      else
        { m with sys := { m.sys with fgt2 :=
            { m.sys.fgt2 with mair2El1 := v } } }
  | .mair2El2 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with mair2El2 := v } } }
  | .mair2El3 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with mair2El3 := v } } }
  | .mair2El12 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with mair2El1 := v } } }
  | .amair2El1 =>
      if m.sys.currentEl == .el2 && effectiveHcrE2H m then
        { m with sys := { m.sys with fgt2 :=
            { m.sys.fgt2 with amair2El2 := v } } }
      else
        { m with sys := { m.sys with fgt2 :=
            { m.sys.fgt2 with amair2El1 := v } } }
  | .amair2El2 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with amair2El2 := v } } }
  | .amair2El3 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with amair2El3 := v } } }
  | .amair2El12 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with amair2El1 := v } } }
  | .mecidP0El2 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with mecidP0El2 := v &&& mecidWritableMask } } }
  | .mecidA0El2 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with mecidA0El2 := v &&& mecidWritableMask } } }
  | .mecidP1El2 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with mecidP1El2 := v &&& mecidWritableMask } } }
  | .mecidA1El2 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with mecidA1El2 := v &&& mecidWritableMask } } }
  | .vmecidPEl2 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with vmecidPEl2 := v &&& mecidWritableMask } } }
  | .vmecidAEl2 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with vmecidAEl2 := v &&& mecidWritableMask } } }
  | .mecidRlAEl3 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with mecidRlAEl3 := v &&& mecidWritableMask } } }
  | .mecidrEl2 => m
  | .hacdbsbrEl2 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with hacdbsbrEl2 := hacdbsbrWritableValue v } } }
  | .hacdbsconsEl2 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with hacdbsconsEl2 := v &&& hacdbsConsMask } } }
  | .gpccrEl3 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with gpccrEl3 := v &&& gpccrWritableMask } } }
  | .gptbrEl3 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with
        gptbrEl3 := v &&& gptbrWritableMaskForGpccr (gpccrValue m) } } }
  | .gpcbwEl3 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with gpcbwEl3 := v &&& gpcbwFieldMask } } }
  | .hdbssbrEl2 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with hdbssbrEl2 := hdbssbrWritableValue v } } }
  | .hdbssprodEl2 => { m with sys := { m.sys with fgt2 :=
      { m.sys.fgt2 with hdbssprodEl2 := v &&& hdbssProdMask } } }
  | .spmaccessrEl1 =>
      if m.sys.currentEl == .el2 && effectiveHcrE2H m then
        { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with spmu :=
            { m.sys.fgt2.spmu with
              spmaccessrEl2 := v &&& spmAccessrWritableMask } } } }
      else
        { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with spmu :=
            { m.sys.fgt2.spmu with
              spmaccessrEl1 := v &&& spmAccessrWritableMask } } } }
  | .spmaccessrEl2 => { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with spmu :=
      { m.sys.fgt2.spmu with spmaccessrEl2 := v &&& spmAccessrWritableMask } } } }
  | .spmaccessrEl3 => { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with spmu :=
      { m.sys.fgt2.spmu with spmaccessrEl3 := v &&& spmAccessrWritableMask } } } }
  | .spmselrEl0 => { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with spmu :=
      { m.sys.fgt2.spmu with spmselrEl0 := v &&& spmSelrWritableMask } } } }
  | .spmcrEl0 =>
      if spmSelectedImplemented m then
        let sp := m.sys.fgt2.spmu
        let sp' := { sp with spmcrEl0 := v &&& spmcrWritableMask,
                             spmevcntr :=
                               if (v &&& 2) != 0 then List.replicate 16 0
                               else sp.spmevcntr }
        { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with spmu := sp' } } }
      else m
  | .spmcntensetEl0 =>
      if spmSelectedImplemented m then
        { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with spmu :=
            { m.sys.fgt2.spmu with
              spmcntensetEl0 :=
                (m.sys.fgt2.spmu.spmcntensetEl0 ||| v) &&& spmCounterMask } } } }
      else m
  | .spmcntenclrEl0 =>
      if spmSelectedImplemented m then
        { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with spmu :=
            { m.sys.fgt2.spmu with
              spmcntensetEl0 :=
                (m.sys.fgt2.spmu.spmcntensetEl0 &&& ~~~v) &&& spmCounterMask } } } }
      else m
  | .spmintensetEl1 =>
      if spmSelectedImplemented m then
        { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with spmu :=
            { m.sys.fgt2.spmu with
              spmintensetEl1 :=
                (m.sys.fgt2.spmu.spmintensetEl1 ||| v) &&& spmCounterMask } } } }
      else m
  | .spmintenclrEl1 =>
      if spmSelectedImplemented m then
        { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with spmu :=
            { m.sys.fgt2.spmu with
              spmintensetEl1 :=
                (m.sys.fgt2.spmu.spmintensetEl1 &&& ~~~v) &&& spmCounterMask } } } }
      else m
  | .spmovssetEl0 =>
      if spmSelectedImplemented m then
        { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with spmu :=
            { m.sys.fgt2.spmu with
              spmovssetEl0 :=
                (m.sys.fgt2.spmu.spmovssetEl0 ||| v) &&& spmCounterMask } } } }
      else m
  | .spmovsclrEl0 =>
      if spmSelectedImplemented m then
        { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with spmu :=
            { m.sys.fgt2.spmu with
              spmovssetEl0 :=
                (m.sys.fgt2.spmu.spmovssetEl0 &&& ~~~v) &&& spmCounterMask } } } }
      else m
  | .spmscrEl1 =>
      if spmSelectedImplemented m then
        { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with spmu :=
            { m.sys.fgt2.spmu with
              spmscrEl1 := v &&& spmscrWritableMask } } } }
      else m
  | .spmrootcrEl3 =>
      if spmSelectedImplemented m then
        { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with spmu :=
            { m.sys.fgt2.spmu with
              spmrootcrEl3 := v &&& spmrootcrWritableMask } } } }
      else m
  | .spmcfgrEl1 | .spmiidrEl1 | .spmdevarchEl1 | .spmdevaffEl1 => m
  | .spmSpec .cgcr _ => m
  | .spmzrEl0 =>
      if spmSelectedImplemented m then
        { m with sys := { m.sys with fgt2 := { m.sys.fgt2 with spmu :=
            { m.sys.fgt2.spmu with
              spmevcntr := spmZeroCounters m.sys.fgt2.spmu.spmevcntr
                (v &&& spmCounterMask) } } } }
      else m
  | .spmSpec kind n =>
      let idx := spmCounterIndex m n
      if !spmCounterImplemented m idx then m
      else if kind == .cgcr then m
      else match kind with
        | .evcntr => spmSetCounterValue m idx v
        | .evtyper => spmSetEvTyperValue m idx v
        | .evfiltr => spmSetEvFiltrValue m idx v
        | .evfilt2r => spmSetEvFilt2RValue m idx v
        | .cgcr => m
  | .erxgsrEl1 => m
  | .iccEoir0El1 =>
      let irq := v.toNat
      { m with gic := m.gic.eoi irq }
  | .iccEoir1El1 =>
      let irq := v.toNat
      { m with gic := m.gic.eoi irq }
  | .iccPmrEl1 =>
      { m with gic := m.gic.setPriorityMaskFor (m.sys.security == .secure) v.toUInt8 }
  | .iccSreEl1 => { m with gic := { m.gic with iccSreEl1 := v } }
  | .mpuirEl1 | .mpuirEl2 => m
  | .trcSeqrstevr => { m with trc := { m.trc with
      seqrstevr := v &&& trcSeqrstevrMask } }
  | .trcSeqstr => { m with trc := { m.trc with
      seqstr := v &&& trcSeqstrMask } }
  | .trcPrgctlr => { m with trc := { m.trc with prgctlr := v &&& trcPrgctlrMask } }
  | .trcConfigr => { m with trc := { m.trc with configr := v &&& trcConfigrMask } }
  | .trcEventctl0r => { m with trc := { m.trc with eventctl0r := v &&& trcEventctl0rMask } }
  | .trcEventctl1r => { m with trc := { m.trc with eventctl1r := v &&& trcEventctl1rMask } }
  | .trcStallctlr => { m with trc := { m.trc with stallctlr := v &&& trcStallctlrMask } }
  | .trcTsctlr => { m with trc := { m.trc with tsctlr := v &&& trcTsctlrMask } }
  | .trcSyncpr => { m with trc := { m.trc with syncpr := v &&& trcSyncprMask } }
  | .trcCcctlr => { m with trc := { m.trc with ccctlr := v &&& trcCcctlrMask } }
  | .trcBbctlr => { m with trc := { m.trc with bbctlr := v &&& trcBbctlrMask } }
  | .trcTraceidr => { m with trc := { m.trc with traceidr := v &&& trcTraceidrMask } }
  | .trcVictlr => { m with trc := { m.trc with victlr := v &&& trcVictlrMask } }
  | .trcIdr0 => m
  | .trcIdr1 => m
  | .trcIdr2 => m
  | .trcIdr3 => m
  | .trcIdr4 => m
  | .trcIdr5 => m
  | .trcIdr6 => m
  | .trcIdr7 => m
  | .trcIdr8 => m
  | .trcIdr9 => m
  | .trcIdr10 => m
  | .trcIdr11 => m
  | .trcIdr12 => m
  | .trcIdr13 => m
  | .trcStatr => m
  | .prenrEl1 => { m with mpu := { m.mpu with
      prlarEl1 := mpuSetPrenr m.mpu.prlarEl1 v } }
  | .prenrEl2 => { m with mpu := { m.mpu with
      prlarEl2 := mpuSetPrenr m.mpu.prlarEl2 v } }
  | .prselrEl1 =>
      if v.toNat < mpuNumRegions then
        { m with mpu := { m.mpu with prselrEl1 := v } }
      else m
  | .prselrEl2 =>
      if v.toNat < mpuNumRegions then
        { m with mpu := { m.mpu with prselrEl2 := v } }
      else m
  | .prbarEl1 =>
      if m.mpu.prselrEl1.toNat < mpuNumRegions then
        { m with mpu := { m.mpu with
            prbarEl1 := mpuSetListAt m.mpu.prbarEl1 m.mpu.prselrEl1.toNat v } }
      else m
  | .prbarEl2 =>
      if m.mpu.prselrEl2.toNat < mpuNumRegions then
        { m with mpu := { m.mpu with
            prbarEl2 := mpuSetListAt m.mpu.prbarEl2 m.mpu.prselrEl2.toNat v } }
      else m
  | .prlarEl1 =>
      if m.mpu.prselrEl1.toNat < mpuNumRegions then
        { m with mpu := { m.mpu with
            prlarEl1 := mpuSetListAt m.mpu.prlarEl1 m.mpu.prselrEl1.toNat v } }
      else m
  | .prlarEl2 =>
      if m.mpu.prselrEl2.toNat < mpuNumRegions then
        { m with mpu := { m.mpu with
            prlarEl2 := mpuSetListAt m.mpu.prlarEl2 m.mpu.prselrEl2.toNat v } }
      else m
  | .iccSreEl2 => { m with gic := { m.gic with
      iccSreEl2 := v &&& iccSreWritableMask } }
  | .iccSreEl3 => { m with gic := { m.gic with
      iccSreEl3 := v &&& iccSreWritableMask } }
  | .iccCtlrEl3 => { m with gic := { m.gic with
      iccCtlrEl3 := v &&& iccCtlrEl3WritableMask } }
  | .iccIgrpen1El3 => { m with gic := { m.gic with
      iccIgrpen1El3 := v &&& iccIgrpen1El3WritableMask } }
  | .iccIgrpen1El1 => { m with gic := { m.gic with iccIgrpen1El1 := v } }
  | .iccBpr1El1 => { m with gic := { m.gic with iccBpr1El1 := v } }
  | .iccIgrpen0El1 => { m with gic := { m.gic with iccIgrpen0El1 := v } }
  | .iccBpr0El1 => { m with gic := { m.gic with iccBpr0El1 := v } }
  | .iccSgi0rEl1 => { m with gic := m.gic.sendSgiRegister v true }
  | .iccSgi1rEl1 => { m with gic := m.gic.sendSgiRegister v false }
  | .iccAsgi1rEl1 => { m with gic := m.gic.sendSgiRegister v false }
  | .iccAp0r0El1 => { m with gic := { m.gic with iccAp := { m.gic.iccAp with ap0r0 := v &&& 0xFFFFFFFF } } }
  | .iccAp0r1El1 => { m with gic := { m.gic with iccAp := { m.gic.iccAp with ap0r1 := v &&& 0xFFFFFFFF } } }
  | .iccAp0r2El1 => { m with gic := { m.gic with iccAp := { m.gic.iccAp with ap0r2 := v &&& 0xFFFFFFFF } } }
  | .iccAp0r3El1 => { m with gic := { m.gic with iccAp := { m.gic.iccAp with ap0r3 := v &&& 0xFFFFFFFF } } }
  | .iccAp1r0El1 => { m with gic := { m.gic with iccAp := { m.gic.iccAp with ap1r0 := v &&& 0xFFFFFFFF } } }
  | .iccAp1r1El1 => { m with gic := { m.gic with iccAp := { m.gic.iccAp with ap1r1 := v &&& 0xFFFFFFFF } } }
  | .iccAp1r2El1 => { m with gic := { m.gic with iccAp := { m.gic.iccAp with ap1r2 := v &&& 0xFFFFFFFF } } }
  | .iccAp1r3El1 => { m with gic := { m.gic with iccAp := { m.gic.iccAp with ap1r3 := v &&& 0xFFFFFFFF } } }
  | .iccCtlrEl1 => { m with gic := { m.gic with iccCtlrEl1 := v } }
  | .iccRprEl1 => m
  | .iccHppir1El1 => m
  | .iccHppir0El1 => m
  | .iccDirEl1 => { m with gic := m.gic.deactivate v.toNat }
  | .iccIar1El1 => m
  | .iccIar0El1 => m
  | .iccNmiar1El1 => m
  | .isrEl1 => m
  | .tpidrEl0 => { m with sys := { m.sys with tpidrEl0 := v } }
  | .scxtnumEl0 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with scxtnumEl0 := v } } }
  | .tpidr2El0 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with tpidr2El0 := v } } }
  | .tpidrEl1 => { m with sys := { m.sys with tpidrEl1 := v } }
  | .scxtnumEl1 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with scxtnumEl1 := v } } }
  | .tpidrroEl0 => { m with sys := { m.sys with tpidrroEl0 := v } }
  | .cntkctlEl1 => { m with sys := { m.sys with cntkctlEl1 := v } }
  | .spEl0 => { m with sys := { m.sys with spEl0 := v } }
  | .spEl1 => { m with sys := { m.sys with spEl1 := v } }
  | .nzcv =>
      let f : Flags :=
        { n := (v &&& ((1 : UInt64) <<< 31)) != 0
          z := (v &&& ((1 : UInt64) <<< 30)) != 0
          c := (v &&& ((1 : UInt64) <<< 29)) != 0
          v := (v &&& ((1 : UInt64) <<< 28)) != 0 }
      let p := { m.sys.pstate with n := f.n, z := f.z, c := f.c, v := f.v }
      { m with cpu := { m.cpu with flags := f }, sys := { m.sys with pstate := p } }
  | .daif =>
      let p := m.sys.pstate
      let p' := { p with
        d := (v &&& ((1 : UInt64) <<< 9)) != 0,
        a := (v &&& ((1 : UInt64) <<< 8)) != 0,
        i := (v &&& ((1 : UInt64) <<< 7)) != 0,
        f := (v &&& ((1 : UInt64) <<< 6)) != 0 }
      { m with sys := { m.sys with pstate := p' } }
  | .currentEl => m
  | .spsel =>
      { m with sys := { m.sys with pstate := { m.sys.pstate with spSel := (v &&& 1) != 0 } } }
  | .cntvoffEl2 =>
      let oldOff := m.sys.cntvoffEl2
      let vt := { m.vtimer with cntpct := m.vtimer.cntpct + oldOff - v }
      { m with sys := { m.sys with cntvoffEl2 := v }, vtimer := vt.withIstatus }
  | .cnthctlEl2 =>
      syncPhysicalTimerStatus
        { m with sys := { m.sys with cnthctlEl2 := v &&& cnthctlEl2ValidMask } }
  | .cnthpCvalEl2 =>
      { m with hptimer := { m.hptimer with cntpCval := v } }
  | .cnthpCtlEl2 =>
      { m with hptimer := { m.hptimer with cntpCtl := v } }
  | .cnthpTvalEl2 =>
      { m with hptimer := { m.hptimer with
          cntpCval := m.timer.cntpct + signExtend32 (v &&& 0xFFFFFFFF) } }
  | .cnthvCvalEl2 =>
      { m with hvtimer := { m.hvtimer with cntpCval := v } }
  | .cnthvCtlEl2 =>
      { m with hvtimer := { m.hvtimer with cntpCtl := v } }
  | .cnthvTvalEl2 =>
      { m with hvtimer := { m.hvtimer with
          cntpCval := m.vtimer.cntpct + signExtend32 (v &&& 0xFFFFFFFF) } }
  | .cnthpsCvalEl2 =>
      { m with hpsTimer := { m.hpsTimer with cntpCval := v } }
  | .cnthpsCtlEl2 =>
      { m with hpsTimer := { m.hpsTimer with cntpCtl := v } }
  | .cnthpsTvalEl2 =>
      { m with hpsTimer := { m.hpsTimer with
          cntpCval := m.timer.cntpct + signExtend32 (v &&& 0xFFFFFFFF) } }
  | .cnthvsCvalEl2 =>
      { m with hvsTimer := { m.hvsTimer with cntpCval := v } }
  | .cnthvsCtlEl2 =>
      { m with hvsTimer := { m.hvsTimer with cntpCtl := v } }
  | .cnthvsTvalEl2 =>
      { m with hvsTimer := { m.hvsTimer with
          cntpCval := m.vtimer.cntpct + signExtend32 (v &&& 0xFFFFFFFF) } }
  | .cntpsCvalEl1 =>
      { m with sptimer := { m.sptimer with cntpCval := v } }
  | .cntpsCtlEl1 =>
      { m with sptimer := { m.sptimer with cntpCtl := v } }
  | .cntpsTvalEl1 =>
      { m with sptimer := { m.sptimer with
          cntpCval := m.timer.cntpct + signExtend32 (v &&& 0xFFFFFFFF) } }
  | .sctlrEl2 => { m with sys := { m.sys with sctlrEl2 := v } }
  | .sctlr2El2 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with sctlr2El2 := v &&& sctlr2El2WritableMask } } }
  | .ttbr0El2 => { m with sys := { m.sys with ttbr0El2 := v }, tlb := m.tlb.invalidateAll }
  | .tcrEl2 => { m with sys := { m.sys with tcrEl2 := v }, tlb := m.tlb.invalidateAll }
  | .mairEl2 => { m with sys := { m.sys with mairEl2 := v } }
  | .vpidrEl2 => { m with sys := { m.sys with vpidrEl2 := v } }
  | .ichHcrEl2 => { m with sys := { m.sys with ichHcrEl2 := v } }
  | .ichVmcrEl2 => { m with sys := { m.sys with ichVmcrEl2 := v } }
  | .ichAp0r0El2 => { m with gic := { m.gic with ichAp := { m.gic.ichAp with ap0r0 := v &&& 0xFFFFFFFF } } }
  | .ichAp0r1El2 => { m with gic := { m.gic with ichAp := { m.gic.ichAp with ap0r1 := v &&& 0xFFFFFFFF } } }
  | .ichAp0r2El2 => { m with gic := { m.gic with ichAp := { m.gic.ichAp with ap0r2 := v &&& 0xFFFFFFFF } } }
  | .ichAp0r3El2 => { m with gic := { m.gic with ichAp := { m.gic.ichAp with ap0r3 := v &&& 0xFFFFFFFF } } }
  | .ichAp1r0El2 => { m with gic := { m.gic with ichAp := { m.gic.ichAp with ap1r0 := v &&& 0xFFFFFFFF } } }
  | .ichAp1r1El2 => { m with gic := { m.gic with ichAp := { m.gic.ichAp with ap1r1 := v &&& 0xFFFFFFFF } } }
  | .ichAp1r2El2 => { m with gic := { m.gic with ichAp := { m.gic.ichAp with ap1r2 := v &&& 0xFFFFFFFF } } }
  | .ichAp1r3El2 => { m with gic := { m.gic with ichAp := { m.gic.ichAp with ap1r3 := v &&& 0xFFFFFFFF } } }
  | .ichLr0El2 => { m with gic := m.gic.setIchLr 0 v }
  | .ichLr1El2 => { m with gic := m.gic.setIchLr 1 v }
  | .ichLr2El2 => { m with gic := m.gic.setIchLr 2 v }
  | .ichLr3El2 => { m with gic := m.gic.setIchLr 3 v }
  | .ichLr4El2 => { m with gic := m.gic.setIchLr 4 v }
  | .ichLr5El2 => { m with gic := m.gic.setIchLr 5 v }
  | .ichLr6El2 => { m with gic := m.gic.setIchLr 6 v }
  | .ichLr7El2 => { m with gic := m.gic.setIchLr 7 v }
  | .ichLr8El2 => { m with gic := m.gic.setIchLr 8 v }
  | .ichLr9El2 => { m with gic := m.gic.setIchLr 9 v }
  | .ichLr10El2 => { m with gic := m.gic.setIchLr 10 v }
  | .ichLr11El2 => { m with gic := m.gic.setIchLr 11 v }
  | .ichLr12El2 => { m with gic := m.gic.setIchLr 12 v }
  | .ichLr13El2 => { m with gic := m.gic.setIchLr 13 v }
  | .ichLr14El2 => { m with gic := m.gic.setIchLr 14 v }
  | .ichLr15El2 => { m with gic := m.gic.setIchLr 15 v }
  | .svcr => { m with cpu := m.cpu.writeSvcr v }
  | .fpmr => { m with cpu := { m.cpu with fpmr := v &&& fpmrWritableMask } }
  | .fpcr => { m with cpu := { m.cpu with
      fp := { m.cpu.fp with
        fpcr := v &&& fpcrWritableMaskFor (featAfpImplemented m) } } }
  | .fpsr => { m with cpu := { m.cpu with
      fp := { m.cpu.fp with fpsr := v.toUInt32 &&& fpsrWritableMask } } }
  | .scrEl3 =>
      let sec :=
        if m.sys.currentEl == .el3 then .secure
        else if (v &&& scrNsBit) == 0 then .secure
        else if (v &&& scrNseBit) != 0 then .root
        else .nonSecure
      syncPhysicalTimerStatus
        { m with sys := { m.sys with scrEl3 := v, security := sec } }
  | .mdcrEl3 => { m with sys := { m.sys with mdcrEl3 := v } }
  | .tpidrEl3 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with tpidrEl3 := v } } }
  | .scxtnumEl3 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with scxtnumEl3 := v } } }
  | .vbarEl3 => { m with sys := { m.sys with vbarEl3 := v } }
  | .rmrEl3 => { m with sys := { m.sys with mte :=
      { m.sys.mte with rmrEl3 := v &&& rmrEl3RrBit } } }
  | .rvbarEl3 | .rmrEl1 | .rmrEl2 | .rvbarEl1 | .rvbarEl2 => m
  | .spsrIrq | .spsrAbt | .spsrUnd | .spsrFiq | .dacr32El2 | .fpexc32El2 | .ifsr32El2 | .sder32El2 | .sder32El3 => m
  | .elrEl3 => { m with sys := { m.sys with elrEl3 := v } }
  | .spsrEl3 =>
      let p := m.sys.spsrEl3
      let p' := { p with
        n := (v &&& ((1 : UInt64) <<< 31)) != 0,
        z := (v &&& ((1 : UInt64) <<< 30)) != 0,
        c := (v &&& ((1 : UInt64) <<< 29)) != 0,
        v := (v &&& ((1 : UInt64) <<< 28)) != 0,
        d := (v &&& ((1 : UInt64) <<< 9)) != 0,
        a := (v &&& ((1 : UInt64) <<< 8)) != 0,
        i := (v &&& ((1 : UInt64) <<< 7)) != 0,
        f := (v &&& ((1 : UInt64) <<< 6)) != 0,
        el := bitsToEl ((v >>> 2) &&& 3),
        spSel := (v &&& 1) != 0,
        tco := (v &&& spsrTcoBit) != 0,
        dit := (v &&& spsrDitBit) != 0,
        uao := (v &&& spsrUaoBit) != 0,
        pan := (v &&& spsrPanBit) != 0,
        ssbs := (v &&& spsrSsbsBit) != 0,
        allint := (v &&& spsrAllintBit) != 0,
        pm := (v &&& spsrPmBit) != 0,
        pacm := (v &&& spsrPacmBit) != 0,
        btype := ((v >>> 10) &&& (3 : UInt64)).toUInt32,
        exlock := (v &&& spsrExlockBit) != 0,
        virtualEl2 := ((v >>> 2) &&& 3) == 2 }
      { m with sys := { m.sys with spsrEl3 := p' } }
  | .esrEl3 => { m with sys := { m.sys with esrEl3 := v.toUInt32 } }
  | .farEl3 => { m with sys := { m.sys with farEl3 := v } }
  | .sctlrEl3 => { m with sys := { m.sys with sctlrEl3 := v } }
  | .sctlr2El3 => { m with sys := { m.sys with
      fgt2 := { m.sys.fgt2 with sctlr2El3 := v &&& sctlr2El3WritableMask } } }
  | .cptrEl3 => { m with sys := { m.sys with cptrEl3 := v } }
  | .smcrEl3 => { m with sys := { m.sys with smcrEl3 := v } }
  | .ttbr0El3 => { m with sys := { m.sys with ttbr0El3 := v }, tlb := m.tlb.invalidateAll }
  | .tcrEl3 => { m with sys := { m.sys with tcrEl3 := v }, tlb := m.tlb.invalidateAll }
  | .mairEl3 => { m with sys := { m.sys with mairEl3 := v } }
  | .tfsrEl3 => { m with sys := { m.sys with
      mte := { m.sys.mte with tfsrEl3 := v &&& tfsrWritableMask } } }

def writeSysReg (m : MachineState) (id : SysRegId) (v : UInt64) : MachineState :=
  match id with
  | .disrEl1 =>
      if disrEl1MapsToVdisrEl2 m then writeSysRegRaw m .vdisrEl2 v
      else if disrEl1MapsToVdisrEl3 m then writeSysRegRaw m .vdisrEl3 v
      else if disrEl1ReadsZero m then m
      else writeSysRegRaw m .disrEl1 v
  | .ttbr0El12 => writeSysRegRaw m .ttbr0El1 v
  | .ttbr1El12 => writeSysRegRaw m .ttbr1El1 v
  | .sctlrEl1 | .sctlr2El1 | .tcr2El1 | .ttbr0El1 | .tcrEl1 | .mairEl1 | .smcrEl1 | .zcrEl1 | .vbarEl1 | .elrEl1
  | .pirEl1 | .pire0El1 | .porEl1
  | .spsrEl1 | .esrEl1 | .farEl1 | .spEl1 | .cntkctlEl1 | .scxtnumEl1
  | .afsr0El1 | .afsr1El1 | .amairEl1 | .ttbr1El1 | .mpambw1El1
  | .contextidrEl1 =>
      writeSysRegRaw m (vheSysRegRedirect m id) v
  | _ => writeSysRegRaw m id v

def trapSysRegAccess (m : MachineState) (s : State) (id : SysRegId)
    (isWrite : Bool) (rt : Reg) : Option MachineState :=
  if (id == .pan || id == .uao || id == .allint) && m.sys.currentEl == .el0 then
    some (raiseUndefinedInstruction { m with cpu := s })
  else if id == .rndr || id == .rndrrs then
    if isWrite then
      some (raiseUndefinedInstruction { m with cpu := s })
    else if m.sys.currentEl != .el3 &&
        (m.sys.scrEl3 &&& scrTrndrBit) != 0 then
      some (takeExceptionToEl3 { m with cpu := s } .synchronous .lowerA64
        (esrForSysRegTrap id false rt) 0)
    else if !featRngImplemented m then
      some (raiseUndefinedInstruction { m with cpu := s })
    else none
  else if id == .pmuserenrEl0 && isWrite && m.sys.currentEl == .el0 then
    some (raiseUndefinedInstruction { m with cpu := s })
  else if id == .spEl0 && !m.sys.pstate.spSel then
    some (raiseUndefinedInstruction { m with cpu := s })
  else if ttbrEl12UndefinedAccess m id then
    some (raiseUndefinedInstruction { m with cpu := s })
  else if id == .daif && m.sys.currentEl == .el0 &&
      ((if elIsInHost m .el0 then m.sys.sctlrEl2 else m.sys.sctlrEl1) &&&
        sctlrUmaBit) == 0 then
    some (takeException { m with cpu := s } .synchronous .lowerA64
      (esrForSysRegTrap id isWrite rt) 0)
  else if (id == .isrEl1 || id == .iccNmiar1El1) && m.sys.currentEl == .el0 then
    some (raiseUndefinedInstruction { m with cpu := s })
  else if id == .iccNmiar1El1 && !isWrite &&
      (nmiSctlrForCurrentEl m &&& sctlrNmiBit) == 0 then
    some (raiseUndefinedInstruction { m with cpu := s })
  else if id == .allint && isWrite && m.sys.currentEl == .el1 &&
      hcrxTallintEnabled m then
    some (takeExceptionToEl2 { m with cpu := s } .synchronous .lowerA64
      (esrForSysRegTrap id true rt) 0)
  else if (isAmuSysReg id || isAmuVoffSysReg id) &&
      amuUndefinedAccess m id isWrite then
    some (raiseUndefinedInstruction { m with cpu := s })
  else if isMpamSysReg id && mpamUndefinedAccess m id isWrite then
    some (raiseUndefinedInstruction { m with cpu := s })
  else if isBrbSysReg id && brbUndefinedAccess m id isWrite then
    some (raiseUndefinedInstruction { m with cpu := s })
  else if isSpeSysReg id && speUndefinedAccess m id isWrite then
    some (raiseUndefinedInstruction { m with cpu := s })
  else if isPmuSnapshotSysReg id &&
      pmuSnapshotUndefinedAccess m id isWrite then
    some (raiseUndefinedInstruction { m with cpu := s })
  else if isGcsSysReg id && isGcsUndefinedAccess m id isWrite then
    some (raiseUndefinedInstruction { m with cpu := s })
  else if isWrite && gcsExlockBlocksWrite m id then
    some (takeGcsExlockException { m with cpu := s })
  else if id == .accdataEl1 && m.sys.currentEl == .el0 then
    some (takeException { m with cpu := s } .synchronous .lowerA64
      esrForUndefinedInstruction 0)
  else if isSpmuReg id && spmUndefinedAccess m id isWrite then
    some (raiseUndefinedInstruction { m with cpu := s })
  else if isHdbssSysReg id && hdbssUndefinedAccess m id then
    some (raiseUndefinedInstruction { m with cpu := s })
  else if isRmeSysReg id && rmeUndefinedAccess m id then
    some (raiseUndefinedInstruction { m with cpu := s })
  else if isHacdbsSysReg id && hacdbsUndefinedAccess m id then
    some (raiseUndefinedInstruction { m with cpu := s })
  else if isMecSysReg id && mecUndefinedAccess m id then
    some (raiseUndefinedInstruction { m with cpu := s })
  else if isAieReg id && aieUndefinedAccess m id then
    some (raiseUndefinedInstruction { m with cpu := s })
  else if isTrbeSysReg id && trbeUndefinedAccess m id then
    some (raiseUndefinedInstruction { m with cpu := s })
  else if isTrfcrReg id && trfcrUndefinedAccess m id then
    some (raiseUndefinedInstruction { m with cpu := s })
  else if isTrcitecrReg id && trcitecrUndefinedAccess m id then
    some (raiseUndefinedInstruction { m with cpu := s })
  else if isAuxFaultReg id && auxFaultUndefinedAccess m id then
    some (raiseUndefinedInstruction { m with cpu := s })
  else if (id == .rcwSmaskEl1 || id == .rcwMaskEl1) &&
      m.sys.currentEl == .el0 then
    some (raiseUndefinedInstruction { m with cpu := s })
  else if isResetMgmtReg id && resetMgmtUndefinedAccess m id isWrite then
    some (raiseUndefinedInstruction { m with cpu := s })
  else if isDebugSavedReg id && debugSavedUndefinedAccess m id then
    some (raiseUndefinedInstruction { m with cpu := s })
  else if isA32CompatReg id && a32CompatUndefinedAccess m id then
    some (raiseUndefinedInstruction { m with cpu := s })
  else if id == .disrEl1 && m.sys.currentEl == .el0 then
    some (raiseUndefinedInstruction { m with cpu := s })
  else if isSrmaskEl2Reg id && srmaskEl2UndefinedAccess m id isWrite then
    some (raiseUndefinedInstruction { m with cpu := s })
  else if isCntpsReg id && cntpsUndefinedAccess m id then
    some (raiseUndefinedInstruction { m with cpu := s })
  else if isVstEl2Reg id && vstEl2UndefinedAccess m id then
    some (raiseUndefinedInstruction { m with cpu := s })
  else if isMpambwSysReg id && mpambwUndefinedAccess m id then
    some (raiseUndefinedInstruction { m with cpu := s })
  else if id == .dbgvcr32El2 && m.sys.currentEl == .el0 then
    some (raiseUndefinedInstruction { m with cpu := s })
  else if id == .dbgvcr32El2 && m.sys.currentEl == .el1 then
    if (effectiveHcrNvx m &&& (1 : UInt32)) != 0 then
      some (takeExceptionToEl2 { m with cpu := s } .synchronous .lowerA64
        (esrForSysRegTrap id isWrite rt) 0)
    else some (raiseUndefinedInstruction { m with cpu := s })
  else if id == .zcrEl12 && m.sys.currentEl == .el2 &&
      effectiveHcrE2H m then
    if (m.sys.cptrEl3 &&& cptrEl3EzBit) == 0 then
      some (takeAccessTrap { m with cpu := s }
        { kind := .sveAccess, target := .el3 })
    else if (cpacrZenBits m.sys.cptrEl2 &&& 1) == 0 then
      some (takeAccessTrap { m with cpu := s }
        { kind := .sveAccess, target := .el2 })
    else none
  else if id == .zcrEl12 && m.sys.currentEl == .el3 &&
      effectiveHcrE2H m && (m.sys.cptrEl3 &&& cptrEl3EzBit) == 0 then
    some (takeAccessTrap { m with cpu := s }
      { kind := .sveAccess, target := .el3 })
  else if id == .smcrEl12 && m.sys.currentEl == .el2 &&
      effectiveHcrE2H m then
    if (cpacrSmenBits m.sys.cptrEl2 &&& 1) == 0 then
      some (takeAccessTrap { m with cpu := s }
        { kind := .sme .accessTrap, target := .el2 })
    else if (m.sys.cptrEl3 &&& cptrEl3EsmBit) == 0 then
      some (takeAccessTrap { m with cpu := s }
        { kind := .sme .accessTrap, target := .el3 })
    else none
  else if id == .smcrEl12 && m.sys.currentEl == .el3 &&
      effectiveHcrE2H m && (m.sys.cptrEl3 &&& cptrEl3EsmBit) == 0 then
    some (takeAccessTrap { m with cpu := s }
      { kind := .sme .accessTrap, target := .el3 })
  else match sysRegTrapTarget m id isWrite with
  | .none => none
  | .toEl1 =>
      some (takeException { m with cpu := s } .synchronous .lowerA64
        (esrForSysRegTrap id isWrite rt) 0)
  | .toEl2 =>
      some (takeExceptionToEl2 { m with cpu := s } .synchronous .lowerA64
        (esrForSysRegTrap id isWrite rt) 0)
  | .toEl3 =>
      some (takeExceptionToEl3 { m with cpu := s } .synchronous .lowerA64
        (esrForSysRegTrap id isWrite rt) 0)

/-- Extended system step that also executes MRS/MSR system-register instructions. -/
def stepSystemWithSysRegs (m : MachineState) (takeSvc : Bool := true) : SystemOutcome :=
  let m := { m with cpu := { m.cpu with
    featAfp := featAfpImplemented m
    featRpres := featRpresImplemented m } }
  match trappedInstructionState? m with
  | some trapped => .running (tickAndService trapped 1)
  | none =>
  match debugExceptionBeforeExecution? m with
  | some mDebug => .running (tickAndService mDebug 1)
  | none =>
  match btiPreExecution m with
  | .trapped mBti => .running (tickAndService mBti 1)
  | .normal mBti =>
  match mtePreExecution mBti with
  | .trapped mTag => .running (tickAndService mTag 1)
  | .normal mPre =>
  match mopsPreExecution mPre with
  | .trapped mMops => .running (tickAndService mMops 1)
  | .normal m =>
  match stepWithSystemVl
      (syncPstateToCpu (syncBtiToCpu (syncLs64ToCpu (syncCpaToCpu (syncPauthToCpu (syncMteToCpu m)))))) with
  | .running s => finishNormalStepGcs m (syncPstateFromCpu (syncBtiFromCpu (syncMteFromCpu { m with cpu := s })))
  | .halted c => .halted c
  | .fault r => .fault r
  | .eret s =>
      let m' := { m with cpu := { s with pc := s.pc - 4 } }
      .running (tickAndService (eretSystem m') 1)
  | .eretPac s keyB =>
      let m' := { m with cpu := { s with pc := s.pc - 4 } }
      .running (tickAndService (eretPacSystem m' keyB) 1)
  | .pacFail s syndrome =>
      let m' := { m with cpu := { s with pc := s.pc - 4 } }
      .running (tickAndService (pacFailException m' syndrome) 1)
  | .svc s imm =>
      let m' := { m with cpu := s }
      if takeSvc then
        .running (tickAndService (svcException m' imm) 1)
      else .svc m' imm
  | .hvc s imm =>
      let m' := { m with cpu := s }
      .running (tickAndService (hvcException m' imm) 1)
  | .smc s imm =>
      let m' := { m with cpu := s }
      .running (tickAndService (smcException m' imm) 1)
  | .sysRead s rd id =>
      match nv2RedirectAddress? m id with
      | some addr =>
          let v := m.cpu.mem.read64 addr
          finishNormalStep m { m with cpu := s.setReg rd v }
      | none =>
          match nv2RegRedirect? m id with
          | some regId =>
              finishNormalStep m
                { m with cpu := s.setReg rd (readSysReg m regId) }
          | none =>
              match trapSysRegAccess m s id false rd with
              | some trapped => .running (tickAndService trapped 1)
              | none =>
                  match (if id == .fpmr || id == .fpcr || id == .fpsr then
                      checkFpEnabledTarget m else none) with
                  | some trap =>
                      .running (tickAndService
                        (takeAccessTrap { m with cpu := s } trap) 1)
                  | none =>
                      if id == .iccIar0El1 then
                        let (irq?, gic') := m.gic.acknowledgeFiq
                        let v : UInt64 :=
                          match irq? with | some irq => UInt64.ofNat irq | none => intidSpurious.toUInt64
                        finishNormalStep m { m with gic := gic', cpu := s.setReg rd v }
                      else if id == .iccIar1El1 then
                        let virtualVlpiNmi :=
                          (m.sys.hcrEl2 &&& hcrImoBit) != 0 &&
                            m.gic.pendingNmiVlpi?.isSome
                        if m.gic.pendingNmi?.isSome || virtualVlpiNmi then
                          finishNormalStep m { m with cpu := s.setReg rd intidNmi.toUInt64 }
                        else
                          let (irq?, gic') := m.gic.acknowledge
                          let v : UInt64 :=
                            match irq? with | some irq => UInt64.ofNat irq | none => intidSpurious.toUInt64
                          finishNormalStep m { m with gic := gic', cpu := s.setReg rd v }
                      else if id == .iccNmiar1El1 then
                        let (irq?, gic') :=
                          if m.gic.pendingNmi?.isSome then m.gic.acknowledgeNmi
                          else if (m.sys.hcrEl2 &&& hcrImoBit) != 0 then
                            match m.gic.pendingNmiVlpi? with
                            | some (vpeId, intid) =>
                                m.gic.acknowledgeVlpi vpeId intid
                            | none => (none, m.gic)
                          else (none, m.gic)
                        let v : UInt64 :=
                          match irq? with | some irq => UInt64.ofNat irq | none => intidSpurious.toUInt64
                        finishNormalStep m { m with gic := gic', cpu := s.setReg rd v }
                      else if id == .dbgdtrEl0 || id == .dbgdtrrxEl0 then
                        let v := readSysReg m id
                        let m' := { m with
                          sys := { m.sys with debug :=
                            { m.sys.debug with rxFull := false } }
                          cpu := s.setReg rd v }
                        finishNormalStep m m'
                      else if id == .rndr || id == .rndrrs then
                        let v := if id == .rndr then rndrValue else rndrrsValue
                        let s' := { (s.setReg rd v) with
                          flags := { n := false, z := true, c := false, v := false } }
                        finishNormalStep m { m with cpu := s' }
                      else
                        finishNormalStep m { m with cpu := s.setReg rd (readSysReg m id) }
  | .sysWrite s id rn =>
      match nv2RedirectAddress? m id with
      | some addr =>
          let mem' := s.mem.write64 addr (s.getReg rn)
          finishNormalStep m { m with cpu := { s with mem := mem' } }
      | none =>
          match nv2RegRedirect? m id with
          | some regId =>
              finishNormalStep m
                (writeSysReg { m with cpu := s } regId (s.getReg rn))
          | none =>
              match trapSysRegAccess m s id true rn with
              | some trapped => .running (tickAndService trapped 1)
              | none =>
                  match (if id == .fpmr || id == .fpcr || id == .fpsr then
                      checkFpEnabledTarget m else none) with
                  | some trap =>
                      .running (tickAndService
                        (takeAccessTrap { m with cpu := s } trap) 1)
                  | none =>
                      finishNormalStep m (writeSysReg { m with cpu := s } id (s.getReg rn))
  | .sysRead128 s rd id =>
      if sysReg128UndefinedAccess m id then
        .running (tickAndService (raiseUndefinedInstruction { m with cpu := s }) 1)
      else
        match sysReg128TrapTarget m id false with
        | .toEl2 =>
            .running (tickAndService
              (takeExceptionToEl2 { m with cpu := s } .synchronous .lowerA64
                (esrForSysReg128Trap id false rd) 0) 1)
        | .toEl3 =>
            .running (tickAndService
              (takeExceptionToEl3 { m with cpu := s } .synchronous .lowerA64
                (esrForSysReg128Trap id false rd) 0) 1)
        | _ =>
            match sysReg128Nv2Address? m id with
            | some addr =>
                let lo := s.mem.read64 addr
                let hi := s.mem.read64 (addr + 8)
                let s' := (s.setReg rd lo).setReg (x (rd.val + 1)) hi
                finishNormalStep m { m with cpu := s' }
            | none =>
                let lo := readSysReg m id
                let hi := readSysReg128High m id
                let s' := (s.setReg rd lo).setReg (x (rd.val + 1)) hi
                finishNormalStep m { m with cpu := s' }
  | .sysWrite128 s id rn =>
      if sysReg128UndefinedAccess m id then
        .running (tickAndService (raiseUndefinedInstruction { m with cpu := s }) 1)
      else
        match sysReg128TrapTarget m id true with
        | .toEl2 =>
            .running (tickAndService
              (takeExceptionToEl2 { m with cpu := s } .synchronous .lowerA64
                (esrForSysReg128Trap id true rn) 0) 1)
        | .toEl3 =>
            .running (tickAndService
              (takeExceptionToEl3 { m with cpu := s } .synchronous .lowerA64
                (esrForSysReg128Trap id true rn) 0) 1)
        | _ =>
            let lo := s.getReg rn
            let hi := s.getReg (x (rn.val + 1))
            match sysReg128Nv2Address? m id with
            | some addr =>
                let mem' := (s.mem.write64 addr lo).write64 (addr + 8) hi
                finishNormalStep m { m with cpu := { s with mem := mem' } }
            | none =>
                let m1 := writeSysReg { m with cpu := s } id lo
                let m2 := writeSysReg128High m1 id hi
                finishNormalStep m m2
  | .tlbi s isVa isInner rt =>
      .running (tickAndService (executeTlbi m s isVa isInner rt) 1)
  | .tlbiOp s op2 isInner rt =>
      .running (tickAndService (executeTlbiOp m s op2 isInner rt) 1)
  | .tlbip s isVa isInner rt rt2 =>
      .running (tickAndService (executeTlbip m s isVa isInner rt rt2) 1)
  | .tlbipOp s op2 isInner rt rt2 =>
      .running (tickAndService (executeTlbipOp m s op2 isInner rt rt2) 1)
  | .dcZva s rt =>
      .running (tickAndService (executeDcZva m s rt) 1)
  | .dcSetWay s op rt =>
      .running (tickAndService (executeDcSetWay m s op rt) 1)
  | .atOp s op rt =>
      .running (tickAndService (executeAtOp m s op rt) 1)
  | .wait s kind timeout =>
      .running (tickAndService (executeWait m s kind timeout) 1)
  | .gcs s op =>
      .running (tickAndService (executeGcs m s op) 1)
  | .rcw s op is128 soft acquire release rs rt rt2 rn =>
      .running (tickAndService
        (executeRcw m s op is128 soft acquire release rs rt rt2 rn) 1)

end Arm64
