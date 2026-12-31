-- SPDX-License-Identifier: Apache-2.0
namespace Arm64

/-- A 4 KiB stage-1 TLB entry. -/
structure TlbEntry where
  vaPage : UInt64
  paPage : UInt64
  attrs : UInt64 := 0
  asid : UInt64 := 0
  /-- True for entries cached from stage-2 translation. -/
  stage2 : Bool := false
  /-- Stage-2 entry in S2PIE/D128 mode: attrs bit 7 is the dirty bit (1=dirty). -/
  stage2Pie : Bool := false
  /-- Direct stage-2 entry with active hardware dirty management: attrs bit 7
      is the AP[2]/dirty bit (0=dirty). -/
  stage2Dbm : Bool := false
deriving DecidableEq, Repr, Inhabited

structure TlbState where
  entries : List TlbEntry := []
deriving DecidableEq, Repr, Inhabited

def pageTag4k (va : UInt64) : UInt64 := va &&& ~~~(0xFFF : UInt64)

def TlbState.lookup (t : TlbState) (va : UInt64) : Option TlbEntry :=
  let tag := pageTag4k va
  t.entries.find? (fun e => e.vaPage == tag)

def TlbState.insert (t : TlbState) (vaPa : UInt64) (pa : UInt64) (attrs : UInt64) : TlbState :=
  let tag := pageTag4k vaPa
  let e : TlbEntry := { vaPage := tag, paPage := pageTag4k pa, attrs := attrs }
  { entries := e :: t.entries.filter (fun x => x.vaPage != tag) }

def TlbState.insertAsid (t : TlbState) (vaPa : UInt64) (pa : UInt64)
    (attrs asid : UInt64) : TlbState :=
  let tag := pageTag4k vaPa
  let e : TlbEntry :=
    { vaPage := tag, paPage := pageTag4k pa, attrs := attrs, asid := asid }
  { entries := e :: t.entries.filter (fun x => x.vaPage != tag) }

/-- Insert an entry cached by stage-2 translation. `pie` marks entries whose
    attrs bit 7 is the S2PIE/D128 dirty bit; `dbm` marks direct-mode entries
    whose attrs bit 7 is the FEAT_HD dirty/AP[2] bit. -/
def TlbState.insertStage2 (t : TlbState) (vaPa : UInt64) (pa : UInt64)
    (attrs : UInt64) (pie : Bool := false) (dbm : Bool := false) : TlbState :=
  let tag := pageTag4k vaPa
  let e : TlbEntry :=
    { vaPage := tag, paPage := pageTag4k pa, attrs := attrs, stage2 := true,
      stage2Pie := pie, stage2Dbm := dbm }
  { entries := e :: t.entries.filter (fun x => x.vaPage != tag) }

/-- FEAT_TLBIW VMALLWS2E1: remove cached stage-2 dirty state while preserving
    translations, permission attributes in non-dirty modes, and stage-1
    entries. In S2PIE/D128 mode bit 7 is cleared (1=dirty); in direct FEAT_HD
    mode bit 7 is set (0=dirty). -/
def TlbState.clearStage2Dirty (t : TlbState) : TlbState :=
  { entries := t.entries.map (fun e =>
      if e.stage2Pie then
        { e with attrs := e.attrs &&& ~~~((1 : UInt64) <<< 7) }
      else if e.stage2Dbm then
        { e with attrs := e.attrs ||| ((1 : UInt64) <<< 7) }
      else e) }

def TlbState.invalidateAll (_t : TlbState) : TlbState := { entries := [] }

def TlbState.invalidatePage (t : TlbState) (va : UInt64) : TlbState :=
  { entries := t.entries.filter (fun x => x.vaPage != pageTag4k va) }

def TlbState.invalidateAsid (t : TlbState) (asid : UInt64) : TlbState :=
  { entries := t.entries.filter (fun x => x.asid != asid) }

/-- FEAT_TLBIRANGE invalidate all 4K-page entries in [base, base+length). -/
def TlbState.invalidateRange (t : TlbState) (base length : UInt64) : TlbState :=
  { entries := t.entries.filter (fun x =>
      x.vaPage < base || x.vaPage >= base + length) }

theorem tlb_lookup_same_page :
    let t := ({} : TlbState).insert 0x1234 0x8000 0x403
    (t.lookup 0x1ABC).map (fun e => e.paPage) = some 0x8000 := by
  decide

theorem tlb_lookup_other_page :
    let t := ({} : TlbState).insert 0x1234 0x8000 0x403
    t.lookup 0x2000 = none := by
  decide

theorem tlb_invalidate_page :
    let t := (({} : TlbState).insert 0x1234 0x8000 0x403).invalidatePage 0x1000
    t.lookup 0x1234 = none := by
  decide

theorem tlb_replace_entry :
    let t := (({} : TlbState).insert 0x1234 0x8000 0x403).insert 0x1000 0x9000 0x403
    t.lookup 0x1000 = some { vaPage := 0x1000, paPage := 0x9000, attrs := 0x403 } ∧
    t.entries.length = 1 := by
  decide

end Arm64
