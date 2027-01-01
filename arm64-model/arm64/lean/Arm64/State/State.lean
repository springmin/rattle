-- SPDX-License-Identifier: Apache-2.0
import Arm64.Syntax.Instr
import Arm64.State.FpSimd
import Arm64.State.Sve
import Arm64.State.Pauth
import Arm64.State.Cpa

namespace Arm64

/-- 32 register slots; slot 31 is ignored on write (`XZR`) unless an instruction writes `SP`. -/
structure RegFile where
  r : Fin 32 → UInt64

def RegFile.zero : RegFile := ⟨fun _ => 0⟩

def RegFile.get (rf : RegFile) (r : Reg) : UInt64 := rf.r r

def RegFile.set (rf : RegFile) (r : Reg) (v : UInt64) : RegFile :=
  if r.val = 31 then rf else ⟨fun j => if j = r then v else rf.r j⟩

structure Flags where
  n : Bool := false
  z : Bool := false
  c : Bool := false
  v : Bool := false
deriving DecidableEq, Repr, Inhabited

namespace Flags

def ofAdd (a b : UInt64) : Flags :=
  let res := a + b
  { n := (res >>> 63) != 0
    z := res == 0
    c := res < a
    v := ((a ^^^ b) >>> 63) == 0 && ((a ^^^ res) >>> 63) != 0 }

def ofSub (a b : UInt64) : Flags :=
  let res := a - b
  { n := (res >>> 63) != 0
    z := res == 0
    c := a >= b
    v := ((a ^^^ b) >>> 63) != 0 && ((a ^^^ res) >>> 63) != 0 }

/-- CFINV: invert PSTATE.C and leave N, Z and V unchanged. -/
def cfinv (f : Flags) : Flags :=
  { f with c := !f.c }

/-- AXFLAG: convert condition flags from the AXFLAG input format. -/
def axflag (f : Flags) : Flags :=
  { n := !f.c && !f.z
    z := f.c && f.z
    c := f.c || f.z
    v := f.z && !f.c }

/-- XAFLAG: inverse conversion of AXFLAG; clears N and V. -/
def xaflag (f : Flags) : Flags :=
  { n := false
    z := f.z || f.v
    c := f.c && !f.v
    v := false }

end Flags

def Cond.holds (c : Cond) (f : Flags) : Bool :=
  match c with
  | .eq => f.z
  | .ne => !f.z
  | .cs => f.c
  | .cc => !f.c
  | .mi => f.n
  | .pl => !f.n
  | .vs => f.v
  | .vc => !f.v
  | .hi => f.c && !f.z
  | .ls => !f.c || f.z
  | .ge => f.n == f.v
  | .lt => f.n != f.v
  | .gt => !f.z && f.n == f.v
  | .le => f.z || f.n != f.v
  | .al => true

/-- Sparse byte-addressed little-endian memory. -/
abbrev Memory := UInt64 → UInt8

namespace Memory

def zero : Memory := fun _ => 0

def read8 (m : Memory) (a : UInt64) : UInt8 := m a

def write8 (m : Memory) (a : UInt64) (v : UInt8) : Memory :=
  fun x => if x = a then v else m x

def read32 (m : Memory) (a : UInt64) : UInt32 :=
  (m a).toUInt32
    ||| ((m (a + 1)).toUInt32 <<< 8)
    ||| ((m (a + 2)).toUInt32 <<< 16)
    ||| ((m (a + 3)).toUInt32 <<< 24)

def write32 (m : Memory) (a : UInt64) (v : UInt32) : Memory :=
  let b0 := UInt8.ofNat (v &&& 0xFF).toNat
  let b1 := UInt8.ofNat ((v >>> 8) &&& 0xFF).toNat
  let b2 := UInt8.ofNat ((v >>> 16) &&& 0xFF).toNat
  let b3 := UInt8.ofNat ((v >>> 24) &&& 0xFF).toNat
  (((m.write8 a b0).write8 (a + 1) b1).write8 (a + 2) b2).write8 (a + 3) b3

def read64 (m : Memory) (a : UInt64) : UInt64 :=
  (m a).toUInt64
    ||| ((m (a + 1)).toUInt64 <<< 8)
    ||| ((m (a + 2)).toUInt64 <<< 16)
    ||| ((m (a + 3)).toUInt64 <<< 24)
    ||| ((m (a + 4)).toUInt64 <<< 32)
    ||| ((m (a + 5)).toUInt64 <<< 40)
    ||| ((m (a + 6)).toUInt64 <<< 48)
    ||| ((m (a + 7)).toUInt64 <<< 56)

def write64 (m : Memory) (a : UInt64) (v : UInt64) : Memory :=
  let b (i : Nat) : UInt8 := UInt8.ofNat ((v >>> UInt64.ofNat (8 * i)) &&& 0xFF).toNat
  (((((((m.write8 a (b 0)).write8 (a + 1) (b 1)).write8 (a + 2) (b 2)).write8 (a + 3) (b 3)).write8
      (a + 4) (b 4)).write8 (a + 5) (b 5)).write8 (a + 6) (b 6)).write8 (a + 7) (b 7)

/-- Write `n` zero bytes starting at `a`. -/
def zeroBytes (m : Memory) (a : UInt64) : Nat → Memory
  | 0 => m
  | n + 1 => ((m.zeroBytes a n).write8 (a + UInt64.ofNat n) 0)

end Memory

/-- Readable address range used by fault-suppressing SVE loads. -/
structure AddrRange where
  start : UInt64
  size : UInt64
deriving DecidableEq, Repr, Inhabited

def AddrRange.contains (r : AddrRange) (addr : UInt64) (bytes : Nat) : Bool :=
  let a := addr.toNat
  let s := r.start.toNat
  let e := s + r.size.toNat
  a >= s && a + bytes <= e

/-- SMCR_ELx fields shared by system and pure user-mode State models. -/
def smcrLenMask : UInt64 := 0xF
def smcrEzt0Bit : UInt64 := (1 : UInt64) <<< 30
def smcrFa64Bit : UInt64 := (1 : UInt64) <<< 31

/-- Deterministic FEAT_MOPS non-temporal/cache timing model geometry. -/
def mopsCacheLineBytes : Nat := 64
def mopsCacheSets : Nat := 4

structure MopsCacheLine where
  valid : Bool := false
  tag : Nat := 0
deriving DecidableEq, Repr, Inhabited

/-- Modeled data-cache state and timing counters for FEAT_MOPS accesses.
    Temporal accesses allocate on miss; non-temporal accesses do not allocate
    and non-temporal stores invalidate an already-present line. -/
structure MopsCacheState where
  lines : List MopsCacheLine := List.replicate mopsCacheSets {}
  hits : Nat := 0
  misses : Nat := 0
  evictions : Nat := 0
  nonTemporalReads : Nat := 0
  nonTemporalWrites : Nat := 0
deriving DecidableEq, Repr, Inhabited

private def setMopsCacheLine : List MopsCacheLine → Nat → MopsCacheLine →
    List MopsCacheLine
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: setMopsCacheLine xs n v

def MopsCacheState.access (c : MopsCacheState) (addr : UInt64)
    (temporal isWrite : Bool) : MopsCacheState :=
  let lineNo := addr.toNat / mopsCacheLineBytes
  let idx := lineNo % mopsCacheSets
  let tag := lineNo / mopsCacheSets
  let cur := c.lines.getD idx {}
  let hit := cur.valid && cur.tag == tag
  if temporal then
    if hit then
      { c with hits := c.hits + 1 }
    else
      let evict := if cur.valid then 1 else 0
      { c with
          lines := setMopsCacheLine c.lines idx { valid := true, tag := tag }
          misses := c.misses + 1
          evictions := c.evictions + evict }
  else if isWrite then
    { c with
        lines := if hit then setMopsCacheLine c.lines idx {} else c.lines
        hits := if hit then c.hits + 1 else c.hits
        misses := if hit then c.misses else c.misses + 1
        nonTemporalWrites := c.nonTemporalWrites + 1 }
  else
    { c with
        hits := if hit then c.hits + 1 else c.hits
        misses := if hit then c.misses else c.misses + 1
        nonTemporalReads := c.nonTemporalReads + 1 }

/-- Apply one cache-line access for every cache line touched by a contiguous
    byte range, in forward or backward order. -/
def MopsCacheState.accessRange (c : MopsCacheState) (base : UInt64)
    (bytes : Nat) (forward temporal isWrite : Bool) : MopsCacheState :=
  if bytes == 0 then c
  else
    let firstLine := base.toNat / mopsCacheLineBytes
    let lastLine := (base.toNat + bytes - 1) / mopsCacheLineBytes
    let count := lastLine - firstLine + 1
    let rec go (fuel i : Nat) (acc : MopsCacheState) : MopsCacheState :=
      match fuel with
      | 0 => acc
      | f + 1 =>
          let lineNo := if forward then firstLine + i else lastLine - i
          let addr := UInt64.ofNat (lineNo * mopsCacheLineBytes)
          go f (i + 1) (acc.access addr temporal isWrite)
    go count 0 c

structure State where
  regs : RegFile := RegFile.zero
  sp : UInt64 := 0
  pc : UInt64 := 0
  flags : Flags := {}
  /-- FEAT_MOPS implementation choice: true = Option A, false = Option B. -/
  mopsOptionA : Bool := true
  /-- Deterministic FEAT_MOPS data-cache timing model. -/
  mopsCache : MopsCacheState := {}
  mem : Memory := Memory.zero
  fp : FpState := {}
  /-- FEAT_AFP implemented: FPCR.AH enables alternate FP behavior. -/
  featAfp : Bool := true
  /-- FEAT_RPRES implemented: FPCR.AH also selects 12-bit FP32 estimates. -/
  featRpres : Bool := true
  /-- Floating-point mode register FPMR (FP8 scaling/format controls). -/
  fpmr : UInt64 := 0
  exclusive : Option UInt64 := none
  halted : Bool := false
  exitCode : Int := 0
  sve : SveState := {}
  sme : SmeState := {}
  /-- User-mode SMCR_EL1 configuration: LEN[3:0], EZT0[30], FA64[31].
      Defaults to max VL with FA64 enabled for the pure model/runner. -/
  smcrEl1 : UInt64 := 0xC000000F
  /-- MTE allocation-tag memory indexed by 16-byte tag granule number. -/
  mtetags : UInt64 → UInt8 := fun _ => 0
  /-- Aggregate MTE tag-access enable (modeled separately from SCTLR bits for now). -/
  mteEnabled : Bool := false
  /-- PSTATE.TCO tag-check override (synced from SystemRegs.pstate.tco). -/
  tco : Bool := false
  /-- PSTATE.PAN (synced from SystemRegs.pstate.pan). -/
  pan : Bool := false
  /-- PSTATE.UAO (synced from SystemRegs.pstate.uao). -/
  uao : Bool := false
  /-- PSTATE.DIT (synced from SystemRegs.pstate.dit). -/
  dit : Bool := false
  /-- PSTATE.SSBS (synced from SystemRegs.pstate.ssbs). -/
  ssbs : Bool := false
  /-- PSTATE.ALLINT (synced from SystemRegs.pstate.allint). -/
  allint : Bool := false
  /-- PSTATE DAIF bits [9:6] (synced from SystemRegs.pstate). -/
  daif : UInt32 := 0
  /-- PSTATE.SPSel (synced from SystemRegs.pstate.spSel). -/
  spSel : Bool := false
  /-- PSTATE.BTYPE carried into the next instruction for FEAT_BTI. -/
  btype : UInt32 := 0
  /-- PSTATE.PACM: FEAT_PAuth_LR two-modifier PAC instruction control. -/
  pacm : Bool := false
  /-- Effective IsPACMEnabled() at the current exception level. -/
  pacmEnabled : Bool := false
  /-- Whether the current instruction was fetched from a guarded page (GP). -/
  inGuardedPage : Bool := false
  /-- Modeled GCR_EL1.Exclude[15:0]. -/
  gcrEl1Exclude : UInt64 := 0
  /-- Modeled RGSR_EL1.TAG deterministic selection state for IRG. -/
  rgsrEl1Tag : UInt64 := 0
  /-- Modeled GMID_EL1.BS (LDGM/STGM granule-block size). -/
  gmidEl1 : UInt64 := 4
  /-- PAuth keys and SCTLR_ELx.EnIA/EnIB/EnDA/EnDB enable state. -/
  pauth : PauthState := {}
  /-- Effective SCTLR2_ELx.CPTA/CPTM checked-pointer controls. -/
  cpaCpta : Bool := false
  cpaCptm : Bool := false
  /-- Modeled ACCDATA_EL1 low 32 bits for FEAT_LS64_ACCDATA ST64BV0. -/
  accdataEl1 : UInt64 := 0
  /-- If non-empty, only these ranges are readable; empty preserves unrestricted
      flat-memory behavior for the pure model. -/
  readRanges : List AddrRange := []
  /-- Optional translated instruction word for the current step. Set by guest
      instruction-fetch translation so decode/execution uses the fetched word
      without re-reading physical memory at the virtual PC. -/
  fetchedInstr : Option UInt32 := none
deriving Inhabited

/-- Instruction word for the current step: the fetched override when present,
    otherwise the little-endian word at the current PC. -/
def State.instructionWord (s : State) : UInt32 :=
  match s.fetchedInstr with
  | some w => w
  | none => s.mem.read32 s.pc

/-- Allocation-tag bits [59:56] of a tagged address. -/
def mteTagOfAddress (addr : UInt64) : UInt64 :=
  (addr >>> 56) &&& 0xF

/-- Replace allocation-tag bits [59:56] while preserving the rest of the address. -/
def mteAddressWithTag (addr tag : UInt64) : UInt64 :=
  (addr &&& ~~~((0xF : UInt64) <<< 56)) ||| ((tag &&& 0xF) <<< 56)

/-- Align an address down to a 16-byte MTE tag granule. -/
def mteGranuleAlign (addr : UInt64) : UInt64 :=
  addr &&& ~~~(0xF : UInt64)

/-- Read the allocation tag for the 16-byte granule containing `addr`. -/
def State.getMteTag (s : State) (addr : UInt64) : UInt64 :=
  (s.mtetags (addr >>> 4)).toUInt64 &&& 0xF

/-- Write the allocation tag for the 16-byte granule containing `addr`. -/
def State.setMteTag (s : State) (addr tag : UInt64) : State :=
  let idx := addr >>> 4
  { s with mtetags := fun i =>
      if i = idx then UInt8.ofNat (tag &&& 0xF).toNat else s.mtetags i }

/-- Write `tag` to `granules` consecutive 16-byte tag granules starting at `base`. -/
def State.setMteBlockTags (s : State) (base tag : UInt64) (granules : Nat) : State :=
  let rec go : Nat → UInt64 → State → State
    | 0, _, acc => acc
    | n + 1, addr, acc => go n (addr + 16) (acc.setMteTag addr tag)
  go granules base s

/-! FEAT_MOPS deterministic Option A implementation choices. -/

/-- Number of FEAT_MOPS implementation choices modeled (A and B). -/
def mopsImplementationCount : Nat := 2

/-- FEAT_MOPS option-bit masks (matching the AnTT constants). -/
def mopsCpyWriteUnprivBit : UInt32 := 1
def mopsCpyReadUnprivBit : UInt32 := 2
def mopsCpyWriteNtBit : UInt32 := 4
def mopsCpyReadNtBit : UInt32 := 8
def mopsSetUnprivBit : UInt32 := 1
def mopsSetNtBit : UInt32 := 2

/-- Deterministic Option A/option B stage block size for FEAT_MOPS. -/
def mopsBlockBytes : Nat := 64

/-- ArchMaxMOPSBlockSize, also used to saturate SETP/SETGP and CPYFP. -/
def mopsMaxBlockSize : UInt64 := 0x7FFFFFFFFFFFFFFF

/-- ArchMaxMOPSCPYSize used to saturate CPYP move sizes. -/
def mopsMaxCpySize : UInt64 := 0x007FFFFFFFFFFFFF

/-- ArchMaxMOPSSETGSize used to saturate SETGP tag-setting sizes. -/
def mopsMaxSetGSize : UInt64 := 0x7FFFFFFFFFFFFFF0

def mopsLow56 (a : UInt64) : UInt64 := a &&& 0x00FFFFFFFFFFFFFF

def mopsClampCpySize (isMove : Bool) (size : UInt64) : UInt64 :=
  if isMove then
    if size > mopsMaxCpySize then mopsMaxCpySize else size
  else
    if size > mopsMaxBlockSize then mopsMaxBlockSize else size

def mopsClampSetSize (isSetG : Bool) (size : UInt64) : UInt64 :=
  if isSetG then
    if size > mopsMaxSetGSize then mopsMaxSetGSize else size
  else
    if size > mopsMaxBlockSize then mopsMaxBlockSize else size

/-- IsMemCpyForward: backwards only for an overlapping range whose destination
    lies above the source; compare `[55:0]` starting addresses with the full
    extended source end address as the architecture requires. -/
def mopsCpyForwardDirection (to src size : UInt64) : Bool :=
  let s := mopsLow56 src
  let t := mopsLow56 to
  if s > t && s < t + size then true
  else if s < t && s + size > t then false
  else true

/-- SETG* granule alignment check for the original prologue address/size. -/
def mopsSetGAlignmentBad (dst size : UInt64) : Bool :=
  (size != 0 && (dst &&& 0xF) != 0) || (size &&& 0xF) != 0

/-- Effective streaming SVE vector length for pure/user-mode State execution. -/
def State.effectiveStreamingVl (s : State) : Nat :=
  min s.sve.vl (((s.smcrEl1 &&& smcrLenMask).toNat + 1) * 128)

/-- Full-A64/NEON availability in streaming mode from SMCR_EL1.FA64. -/
def State.isFullA64Enabled (s : State) : Bool :=
  (s.smcrEl1 &&& smcrFa64Bit) != 0

/-- User-mode runner SMCR_EL1 initialization from the configured SVE VL:
    LEN=VL/128-1 clamped to 4 bits, with FA64 and EZT0 enabled. -/
def userSmcrEl1ForVl (vl : Nat) : UInt64 :=
  smcrEzt0Bit ||| smcrFa64Bit |||
    UInt64.ofNat (if vl >= 128 then ((vl / 128 - 1) % 16) else 0)

def State.memReadable (s : State) (addr : UInt64) (bytes : Nat) : Bool :=
  s.readRanges.isEmpty || s.readRanges.any (fun r => r.contains addr bytes)

def State.getReg (s : State) (r : Reg) (useSp : Bool := false) : UInt64 :=
  if r.val = 31 then (if useSp then s.sp else 0) else s.regs.get r

def State.setReg (s : State) (r : Reg) (v : UInt64) (useSp : Bool := false) : State :=
  if r.val = 31 then
    (if useSp then { s with sp := v } else s)
  else
    { s with regs := s.regs.set r v }

def State.setFlags (s : State) (f : Flags) : State :=
  { s with flags := f }

/-- Architectural SVCR write / SetPSTATE_SM / SetPSTATE_ZA semantics:
    changing SM resets SVE Z/P/FFR and sets FPSR to 0x0800009F; changing ZA
    from inactive to active clears the ZA array and ZT0. -/
def State.writeSvcr (s : State) (value : UInt64) : State :=
  let newSm := (value &&& (1 : UInt64)) != 0
  let newZa := (value &&& (2 : UInt64)) != 0
  let smChanged := newSm != s.sme.sm
  let zaChanged := newZa != s.sme.zaActive
  let sve' := if smChanged then s.sve.reset else s.sve
  let fp' :=
    if smChanged then { s.fp with fpsr := (0x0800009F : UInt32) } else s.fp
  let sme' :=
    if zaChanged && newZa then
      { s.sme with za := fun _ => ZReg.zero, zt0 := ZReg.zero }
    else s.sme
  { s with
      sve := sve'
      fp := fp'
      sme := { sme' with sm := newSm, zaActive := newZa } }

end Arm64
