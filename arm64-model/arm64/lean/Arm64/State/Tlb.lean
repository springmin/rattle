-- SPDX-License-Identifier: Apache-2.0
namespace Arm64

/-- A 4 KiB stage-1 TLB entry. -/
structure TlbEntry where
  vaPage : UInt64
  paPage : UInt64
  attrs : UInt64 := 0
  asid : UInt64 := 0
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
