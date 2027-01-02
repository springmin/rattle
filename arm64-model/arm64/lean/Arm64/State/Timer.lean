-- SPDX-License-Identifier: Apache-2.0
namespace Arm64

/-- AArch64 generic timer state (EL1 physical timer + virtual counter). -/
structure GenericTimer where
  cntfrqEl0 : UInt64 := 100000000
  cntpct : UInt64 := 0
  cntpCval : UInt64 := 0
  cntpCtl : UInt64 := 0
  /-- FEAT_ECV EL2 counter scale/frequency controls. -/
  cntscaleEl2 : UInt64 := 0
  cntiscaleEl2 : UInt64 := 0
  cntvfrqEl2 : UInt64 := 0
deriving DecidableEq, Repr, Inhabited

def GenericTimer.enableBit : UInt64 := 1
def GenericTimer.imaskBit : UInt64 := 2
def GenericTimer.istatusBit : UInt64 := 4

def GenericTimer.enabled (t : GenericTimer) : Bool := (t.cntpCtl &&& GenericTimer.enableBit) != 0
def GenericTimer.masked (t : GenericTimer) : Bool := (t.cntpCtl &&& GenericTimer.imaskBit) != 0

def GenericTimer.istatus (t : GenericTimer) : Bool := t.cntpct >= t.cntpCval

def GenericTimer.pendingIrq (t : GenericTimer) : Bool :=
  t.enabled && t.istatus && !t.masked

def GenericTimer.withIstatus (t : GenericTimer) : GenericTimer :=
  let ctl :=
    if t.istatus then t.cntpCtl ||| GenericTimer.istatusBit
    else t.cntpCtl &&& ~~~GenericTimer.istatusBit
  { t with cntpCtl := ctl }

def GenericTimer.advance (t : GenericTimer) (delta : UInt64 := 1) : GenericTimer :=
  let t' := { t with cntpct := t.cntpct + delta }
  t'.withIstatus

def GenericTimer.setTimer (t : GenericTimer) (cval : UInt64) (enable imask : Bool) : GenericTimer :=
  let ctl :=
    (if enable then GenericTimer.enableBit else 0) |||
    (if imask then GenericTimer.imaskBit else 0)
  let t' := { t with cntpCval := cval, cntpCtl := ctl }
  t'.withIstatus

theorem timer_fires_at_cval :
    let t := (GenericTimer.setTimer {} 100 true false).advance 100
    t.pendingIrq = true := by decide

theorem timer_masked :
    let t := (GenericTimer.setTimer {} 100 true true).advance 100
    t.pendingIrq = false := by decide

theorem timer_before_cval :
    let t := (GenericTimer.setTimer {} 100 true false).advance 99
    t.pendingIrq = false := by decide

/-- CNTKCTL_EL1 EL0 timer/counter access enable bits. -/
def cntkctlEl0PctenBit : UInt64 := 1
def cntkctlEl0VctenBit : UInt64 := 2
def cntkctlEl0PtenBit : UInt64 := (1 : UInt64) <<< 8
def cntkctlEl0VtenBit : UInt64 := (1 : UInt64) <<< 9

/-- CNTHCTL_EL2 trap enable bits mirrored by the virtualization path. -/
def cnthctlEl1PctenBit : UInt64 := 1
def cnthctlEl1PcenBit : UInt64 := 2
def cnthctlEl1TvtBit : UInt64 := (1 : UInt64) <<< 13
def cnthctlEl1TvctBit : UInt64 := (1 : UInt64) <<< 14

/-- CNTHCTL_EL2 VHE/E2H field bits. -/
def cnthctlEl0PctenBit : UInt64 := 1
def cnthctlEl0VctenBit : UInt64 := 2
def cnthctlEl0PtenBit : UInt64 := (1 : UInt64) <<< 9
def cnthctlEl0VtenBit : UInt64 := (1 : UInt64) <<< 8
def cnthctlEl1PctenE2hBit : UInt64 := (1 : UInt64) <<< 10
def cnthctlEl1PtenE2hBit : UInt64 := (1 : UInt64) <<< 11

/-- CNTHCTL_EL2 FEAT_ECV and NV timer trap bits. -/
def cnthctlEcvBit : UInt64 := (1 : UInt64) <<< 12
def cnthctlEl1NvpctBit : UInt64 := (1 : UInt64) <<< 15
def cnthctlEl1NvvctBit : UInt64 := (1 : UInt64) <<< 16

/-- CNTHCTL_EL2 Root/Realm timer interrupt mask override bits. -/
def cnthctlCntvMaskBit : UInt64 := (1 : UInt64) <<< 18
def cnthctlCntpMaskBit : UInt64 := (1 : UInt64) <<< 19

/-- Implemented CNTHCTL_EL2 writable bits for this model. -/
def cnthctlEl2ValidMask : UInt64 := 0xFFFFF

def hcrVmBit : UInt64 := 1

end Arm64
