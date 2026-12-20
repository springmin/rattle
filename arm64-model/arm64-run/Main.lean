import Arm64User

open Arm64 Arm64User
open Arm64User.Linux Arm64User.Machine

private def writeFd (fd : UInt64) (bytes : ByteArray) : IO Unit := do
  if fd == 2 then
    let err ← IO.getStderr
    err.write bytes
    err.flush
  else
    let out ← IO.getStdout
    out.write bytes
    out.flush

private def readBytes (st : State) (addr : UInt64) (count : Nat) : ByteArray :=
  Id.run do
    let mut arr : Array UInt8 := Array.mkEmpty count
    for i in [:count] do
      arr := arr.push (st.mem.read8 (addr + UInt64.ofNat i))
    return ByteArray.mk arr

private def signalActionFor (handlers : List (Nat × SignalAction)) (signo : Nat) : SignalAction :=
  match handlers.find? (fun e => e.1 == signo) with
  | some e => e.2
  | none => {}

private def installSignalAction (handlers : List (Nat × SignalAction)) (signo : Nat)
    (action : SignalAction) : List (Nat × SignalAction) :=
  (signo, action) :: handlers.filter (fun e => e.1 != signo)

private def runnerSignalFrameBaseSize : Nat := 4688

private def signalFrameSiginfoSize : Nat := 128
private def signalFrameUcontextOffset : Nat := 128
private def signalFrameUcontextSize : Nat := 4560
private def signalFrameMcontextOffset : Nat := 176
private def signalFrameRegsOffset : Nat := 184
private def signalFrameSpOffset : Nat := 432
private def signalFramePcOffset : Nat := 440
private def signalFramePstateOffset : Nat := 448
private def signalFrameReservedOffset : Nat := 464
private def signalFrameReservedSize : Nat := 4096
private def signalFrameFpsimdMagic : UInt32 := 0x46508001
private def signalFrameFpsimdSize : Nat := 528
private def signalFrameSveMagic : UInt32 := 0x53564501
private def signalFrameExtraMagic : UInt32 := 0x45585401
private def signalFrameEsrMagic : UInt32 := 0x45535201
private def signalFrameFpsimdReservedOffset : Nat := 0
private def signalFrameEsrOffset : Nat := 528
private def signalFrameEsrSize : Nat := 16
private def signalFrameSveDirectOffset : Nat := 544
private def signalFrameExtraDataOffset : Nat := 1184

/-- SVE context size in bytes (header 16 + Z/P/FFR for vq quadwords). -/
private def sveContextSize (vlBits : Nat) : Nat :=
  let vb := vlBits / 8
  let vq := vb / 16
  let zBytes := 32 * vb
  let pBytes := 16 * (vq * 2)
  let ffrBytes := vq * 2
  16 + zBytes + pBytes + ffrBytes

private def runnerSignalFrameSize (vl : Nat) : Nat :=
  let sveSize := sveContextSize vl
  if signalFrameFpsimdSize + signalFrameEsrSize + sveSize + 8 <= signalFrameReservedSize then
    runnerSignalFrameBaseSize
  else
    let extraEnd := signalFrameExtraDataOffset + ((sveSize + 8 + 15) / 16 * 16)
    if extraEnd > runnerSignalFrameBaseSize then extraEnd else runnerSignalFrameBaseSize

private structure SigInfo where
  code : UInt32 := 0
  pid : UInt32 := 1
  uid : UInt32 := 0
  addr : UInt64 := 0
  hasAddr : Bool := false
  esr : UInt64 := 0
  payload : List UInt8 := []
deriving Inhabited

private def installSigInfo (lst : List (Nat × SigInfo)) (signo : Nat)
    (info : SigInfo) : List (Nat × SigInfo) :=
  (signo, info) :: lst.filter (fun e => e.1 != signo)

private def lookupSigInfo (lst : List (Nat × SigInfo)) (signo : Nat) : SigInfo :=
  match lst.find? (fun e => e.1 == signo) with
  | some e => e.2
  | none => {}

private def isRunnerRtSigno (signo : Nat) : Bool :=
  signo >= 32 && signo < 64

private def enqueueSigInfo (q : List (Nat × SigInfo)) (signo : Nat)
    (info : SigInfo) : List (Nat × SigInfo) :=
  q ++ [(signo, info)]

private def popQueuedSigInfo? (q : List (Nat × SigInfo)) (signo : Nat) :
    Option (SigInfo × List (Nat × SigInfo)) :=
  let rec go (acc : List (Nat × SigInfo)) : List (Nat × SigInfo) →
      Option (SigInfo × List (Nat × SigInfo))
    | [] => none
    | (s, i) :: rest =>
        if s == signo then some (i, acc.reverse ++ rest)
        else go ((s, i) :: acc) rest
  go [] q

private def queueHasSigno (q : List (Nat × SigInfo)) (signo : Nat) : Bool :=
  q.any (fun e => e.1 == signo)

private def readSigInfoPayload (mem : Memory) (addr : UInt64) : List UInt8 :=
  (List.range 128).map (fun i => mem.read8 (addr + UInt64.ofNat i))

private def pfReadBit : UInt32 := 4
private def pfWriteBit : UInt32 := 2
private def pfExecBit : UInt32 := 1

private structure MemRegion where
  start : UInt64
  size : UInt64
  flags : UInt32
deriving Inhabited

private def MemRegion.contains (r : MemRegion) (addr : UInt64) (bytes : Nat) : Bool :=
  let a := addr.toNat
  let s := r.start.toNat
  let e := s + r.size.toNat
  a >= s && a + bytes <= e

private def regionFlagsOfProt (prot : UInt64) : UInt32 :=
  (if (prot &&& 1) != 0 then pfReadBit else 0) |||
  (if (prot &&& 2) != 0 then pfWriteBit else 0) |||
  (if (prot &&& 4) != 0 then pfExecBit else 0)

private def checkMemAccess (regions : List MemRegion) (addr : UInt64) (bytes : Nat)
    (isWrite : Bool) : Bool × Bool :=
  match regions.find? (fun r => r.contains addr bytes) with
  | none => (false, true)
  | some r =>
      let need : UInt32 := if isWrite then pfWriteBit else pfReadBit
      ((r.flags &&& need) != 0, false)

private def faultCheck (regions : List MemRegion) (addr : UInt64) (bytes : Nat)
    (isWrite : Bool) : Option (UInt64 × Bool × Bool) :=
  let (ok, unmapped) := checkMemAccess regions addr bytes isWrite
  if ok then none else some (addr, isWrite, unmapped)

private def dataAbortEsr (isWrite unmapped : Bool) : UInt64 :=
  (0x24 : UInt64) <<< 26 ||| (1 : UInt64) <<< 25 |||
  (if isWrite then (0x40 : UInt64) else 0) |||
  (if unmapped then (0x04 : UInt64) else (0x0F : UInt64))

private def precheckMemFault? (regions : List MemRegion) (st : State) :
    Option (UInt64 × Bool × Bool) :=
  match decode? (st.mem.read32 st.pc) with
  | none => none
  | some i =>
      let imm12off (imm12 : UInt32) (shift : Nat) : UInt64 :=
        lsl64 ((imm12 &&& 0xFFF).toUInt64) shift
      let imm9off (imm9 : UInt32) : Int := sextBits imm9 9
      match i with
      | .ldr64 _ rn imm12 =>
          faultCheck regions (st.getReg rn true + imm12off imm12 3) 8 false
      | .str64 _ rn imm12 =>
          faultCheck regions (st.getReg rn true + imm12off imm12 3) 8 true
      | .ldr32 _ rn imm12 =>
          faultCheck regions (st.getReg rn true + imm12off imm12 2) 4 false
      | .str32 _ rn imm12 =>
          faultCheck regions (st.getReg rn true + imm12off imm12 2) 4 true
      | .ldrb _ rn imm12 =>
          faultCheck regions (st.getReg rn true + imm12off imm12 0) 1 false
      | .strb _ rn imm12 =>
          faultCheck regions (st.getReg rn true + imm12off imm12 0) 1 true
      | .ldrh _ rn imm12 =>
          faultCheck regions (st.getReg rn true + imm12off imm12 1) 2 false
      | .strh _ rn imm12 =>
          faultCheck regions (st.getReg rn true + imm12off imm12 1) 2 true
      | .ldrsb64 _ rn imm12 =>
          faultCheck regions (st.getReg rn true + imm12off imm12 0) 1 false
      | .ldrsh64 _ rn imm12 =>
          faultCheck regions (st.getReg rn true + imm12off imm12 1) 2 false
      | .ldrsw _ rn imm12 =>
          faultCheck regions (st.getReg rn true + imm12off imm12 2) 4 false
      | .ldrQ _ rn imm12 =>
          faultCheck regions (st.getReg rn true + imm12off imm12 4) 16 false
      | .strQ _ rn imm12 =>
          faultCheck regions (st.getReg rn true + imm12off imm12 4) 16 true
      | .ldrD _ rn imm12 =>
          faultCheck regions (st.getReg rn true + imm12off imm12 3) 8 false
      | .strD _ rn imm12 =>
          faultCheck regions (st.getReg rn true + imm12off imm12 3) 8 true
      | .ldrS _ rn imm12 =>
          faultCheck regions (st.getReg rn true + imm12off imm12 2) 4 false
      | .strS _ rn imm12 =>
          faultCheck regions (st.getReg rn true + imm12off imm12 2) 4 true
      | .ldr64Post _ rn _ =>
          faultCheck regions (st.getReg rn true) 8 false
      | .str64Post _ rn _ =>
          faultCheck regions (st.getReg rn true) 8 true
      | .ldr64Pre _ rn imm9 =>
          faultCheck regions (st.getReg rn true + UInt64.ofInt (imm9off imm9)) 8 false
      | .str64Pre _ rn imm9 =>
          faultCheck regions (st.getReg rn true + UInt64.ofInt (imm9off imm9)) 8 true
      | .ldr32Post _ rn _ =>
          faultCheck regions (st.getReg rn true) 4 false
      | .str32Post _ rn _ =>
          faultCheck regions (st.getReg rn true) 4 true
      | .ldr32Pre _ rn imm9 =>
          faultCheck regions (st.getReg rn true + UInt64.ofInt (imm9off imm9)) 4 false
      | .str32Pre _ rn imm9 =>
          faultCheck regions (st.getReg rn true + UInt64.ofInt (imm9off imm9)) 4 true
      | .ldrswPost _ rn _ =>
          faultCheck regions (st.getReg rn true) 4 false
      | .ldrswPre _ rn imm9 =>
          faultCheck regions (st.getReg rn true + UInt64.ofInt (imm9off imm9)) 4 false
      | .ldur64 _ rn imm9 =>
          faultCheck regions (st.getReg rn true + UInt64.ofInt (imm9off imm9)) 8 false
      | .stur64 _ rn imm9 =>
          faultCheck regions (st.getReg rn true + UInt64.ofInt (imm9off imm9)) 8 true
      | .ldur32 _ rn imm9 =>
          faultCheck regions (st.getReg rn true + UInt64.ofInt (imm9off imm9)) 4 false
      | .stur32 _ rn imm9 =>
          faultCheck regions (st.getReg rn true + UInt64.ofInt (imm9off imm9)) 4 true
      | .ldp64 _ _ rn imm7 =>
          faultCheck regions (st.getReg rn true + UInt64.ofInt (sextBits imm7 7 * 8)) 16 false
      | .stp64 _ _ rn imm7 =>
          faultCheck regions (st.getReg rn true + UInt64.ofInt (sextBits imm7 7 * 8)) 16 true
      | .ldp64Pre _ _ rn imm7 =>
          faultCheck regions (st.getReg rn true + UInt64.ofInt (sextBits imm7 7 * 8)) 16 false
      | .stp64Pre _ _ rn imm7 =>
          faultCheck regions (st.getReg rn true + UInt64.ofInt (sextBits imm7 7 * 8)) 16 true
      | .ldp64Post _ _ rn _ =>
          faultCheck regions (st.getReg rn true) 16 false
      | .stp64Post _ _ rn _ =>
          faultCheck regions (st.getReg rn true) 16 true
      | .ldpQ _ _ rn imm7 =>
          faultCheck regions (st.getReg rn true + UInt64.ofInt (sextBits imm7 7 * 16)) 32 false
      | .stpQ _ _ rn imm7 =>
          faultCheck regions (st.getReg rn true + UInt64.ofInt (sextBits imm7 7 * 16)) 32 true
      | .vFp (.misc (.ldp32 mode _ _ rn imm7)) =>
          let addr := if mode == .post then st.getReg rn true
            else st.getReg rn true + UInt64.ofInt (sextBits imm7 7 * 4)
          faultCheck regions addr 8 false
      | .vFp (.misc (.stp32 mode _ _ rn imm7)) =>
          let addr := if mode == .post then st.getReg rn true
            else st.getReg rn true + UInt64.ofInt (sextBits imm7 7 * 4)
          faultCheck regions addr 8 true
      | .vFp (.misc (.ldpsw mode _ _ rn imm7)) =>
          let addr := if mode == .post then st.getReg rn true
            else st.getReg rn true + UInt64.ofInt (sextBits imm7 7 * 8)
          faultCheck regions addr 8 false
      | .vFp (.misc (.qUnscaled isLoad _ rn imm9)) =>
          faultCheck regions (st.getReg rn true + UInt64.ofInt (imm9off imm9)) 16 (!isLoad)
      | .vFp (.misc (.ldurSigned bits _ rn imm9)) =>
          faultCheck regions (st.getReg rn true + UInt64.ofInt (imm9off imm9)) (bits.toNat / 8) false
      | .vFp (.misc (.sturSized bits _ rn imm9)) =>
          faultCheck regions (st.getReg rn true + UInt64.ofInt (imm9off imm9)) (bits.toNat / 8) true
      | .vFp (.misc (.fpLoad isDouble mode _ rn imm9)) =>
          let base := st.getReg rn true
          let addr := if mode == .post then base else base + UInt64.ofInt (imm9off imm9)
          faultCheck regions addr (if isDouble then 8 else 4) false
      | .vFp (.misc (.fpStore isDouble mode _ rn imm9)) =>
          let base := st.getReg rn true
          let addr := if mode == .post then base else base + UInt64.ofInt (imm9off imm9)
          faultCheck regions addr (if isDouble then 8 else 4) true
      | .vFp (.misc (.dcZva rt)) =>
          faultCheck regions (st.getReg rt &&& ~~~(0x3F : UInt64)) 64 true
      | _ => none

private def saveSignalFrame (mem : Memory) (base : UInt64) (st : State)
    (signals : SignalState) (signo : Nat) (altStack : SigAltStack)
    (info : SigInfo) : Memory :=
  Id.run do
    let vl := st.sve.vl
    let vb := vl / 8
    let sveSize := sveContextSize vl
    let uctx := base + UInt64.ofNat signalFrameUcontextOffset
    let sc := uctx + UInt64.ofNat signalFrameMcontextOffset
    let reserved := uctx + UInt64.ofNat signalFrameReservedOffset
    let mut m := mem
    -- siginfo: either copy a full 128-byte queued payload (rt_sigqueueinfo) or
    -- synthesize the common SI_USER/SI_TKILL/_sigfault fields.
    if !info.payload.isEmpty then
      let mut idx := 0
      for b in info.payload do
        if idx < signalFrameSiginfoSize then
          m := m.write8 (base + UInt64.ofNat idx) b
        idx := idx + 1
    m := m.write32 base (UInt32.ofNat signo)
    if info.payload.isEmpty then
      m := m.write32 (base + 4) 0
      m := m.write32 (base + 8) info.code
      if info.hasAddr then
        m := m.write64 (base + 16) info.addr
      else
        m := m.write32 (base + 16) info.pid
        m := m.write32 (base + 20) info.uid
    else
      m := m.write32 (base + 16) info.pid
      m := m.write32 (base + 20) info.uid
    -- ucontext header
    m := m.write64 uctx 0
    m := m.write64 (uctx + 8) 0
    m := m.write64 (uctx + 16) altStack.sp
    m := m.write32 (uctx + 24) altStack.flags.toUInt32
    m := m.write64 (uctx + 32) altStack.size
    m := m.write64 (uctx + 40) signals.blocked
    -- sigcontext
    m := m.write64 sc (if info.hasAddr then info.addr else 0) -- fault_address
    for i in [:31] do
      m := m.write64 (sc + 8 + UInt64.ofNat (8 * i)) (st.getReg (x i))
    m := m.write64 (sc + 256) st.sp
    m := m.write64 (sc + 264) st.pc
    let fw : UInt64 :=
      (if st.flags.n then (1 : UInt64) else 0) |||
      (if st.flags.z then (2 : UInt64) else 0) |||
      (if st.flags.c then (4 : UInt64) else 0) |||
      (if st.flags.v then (8 : UInt64) else 0)
    m := m.write64 (sc + 272) fw
    -- fpsimd_context in uc_mcontext.__reserved
    m := m.write32 reserved signalFrameFpsimdMagic
    m := m.write32 (reserved + 4) (UInt32.ofNat signalFrameFpsimdSize)
    m := m.write32 (reserved + 8) st.fp.fpsr
    m := m.write32 (reserved + 12) st.fp.fpcr.toUInt32
    for i in [:32] do
      let v := st.fp.getV (x i)
      m := m.write64 (reserved + 16 + UInt64.ofNat (16 * i)) v.lo
      m := m.write64 (reserved + 16 + UInt64.ofNat (16 * i) + 8) v.hi
    -- esr_context
    let esrRec := reserved + UInt64.ofNat signalFrameEsrOffset
    m := m.write32 esrRec signalFrameEsrMagic
    m := m.write32 (esrRec + 4) (UInt32.ofNat signalFrameEsrSize)
    m := m.write64 (esrRec + 8) info.esr
    -- sve_context either directly in reserved or via extra_context
    let direct := signalFrameFpsimdSize + signalFrameEsrSize + sveSize + 8 <= signalFrameReservedSize
    let sveBase : UInt64 :=
      if direct then reserved + UInt64.ofNat signalFrameSveDirectOffset
      else base + UInt64.ofNat signalFrameExtraDataOffset
    if !direct then
      let extra := reserved + UInt64.ofNat signalFrameSveDirectOffset
      let datap := base + UInt64.ofNat signalFrameExtraDataOffset
      m := m.write32 extra signalFrameExtraMagic
      m := m.write32 (extra + 4) 32
      m := m.write64 (extra + 8) datap
      m := m.write32 (extra + 16) (UInt32.ofNat (sveSize + 8))
      m := m.write64 (extra + 20) 0
      m := m.write64 (extra + 28) 0
      -- terminating null _aarch64_ctx immediately after extra_context
      m := m.write64 (extra + 32) 0
    m := m.write32 sveBase signalFrameSveMagic
    m := m.write32 (sveBase + 4) (UInt32.ofNat sveSize)
    m := m.write64 (sveBase + 8) (UInt64.ofNat vb &&& 0xFFFF) -- vl bytes + reserved zeros
    let zBase := sveBase + 16
    for i in [:32] do
      let z := st.sve.getZ (x i)
      let zo := zBase + UInt64.ofNat (vb * i)
      for col in [:vb] do
        m := m.write8 (zo + UInt64.ofNat col) (UInt8.ofNat (z.getLane 8 col).toNat)
    let predBase := zBase + UInt64.ofNat (32 * vb)
    let predBytes := vb / 8
    for i in [:16] do
      let p := st.sve.getP i
      let po := predBase + UInt64.ofNat (predBytes * i)
      for k in [:predBytes] do
        let wi := k / 8
        let bi := k % 8
        let w : UInt64 :=
          if wi == 0 then p.w0 else if wi == 1 then p.w1
          else if wi == 2 then p.w2 else if wi == 3 then p.w3 else 0
        let byte := (w >>> UInt64.ofNat (8 * bi)) &&& 0xFF
        m := m.write8 (po + UInt64.ofNat k) (UInt8.ofNat byte.toNat)
    let ffrBase := predBase + UInt64.ofNat (16 * predBytes)
    for k in [:predBytes] do
      let wi := k / 8
      let bi := k % 8
      let w : UInt64 :=
        if wi == 0 then st.sve.ffr.w0 else if wi == 1 then st.sve.ffr.w1
        else if wi == 2 then st.sve.ffr.w2 else if wi == 3 then st.sve.ffr.w3 else 0
      let byte := (w >>> UInt64.ofNat (8 * bi)) &&& 0xFF
      m := m.write8 (ffrBase + UInt64.ofNat k) (UInt8.ofNat byte.toNat)
    -- terminating null _aarch64_ctx after the used context records
    m := m.write64 (sveBase + UInt64.ofNat sveSize) 0
    return m

private def restoreSignalFrame (mem : Memory) (base : UInt64) (st : State) :
    State × UInt64 :=
  Id.run do
    let uctx := base + UInt64.ofNat signalFrameUcontextOffset
    let sc := uctx + UInt64.ofNat signalFrameMcontextOffset
    let reserved := uctx + UInt64.ofNat signalFrameReservedOffset
    let mut s := st
    for i in [:31] do
      s := s.setReg (x i) (mem.read64 (sc + 8 + UInt64.ofNat (8 * i)))
    let sp := mem.read64 (sc + 256)
    let pc := mem.read64 (sc + 264)
    let fw := mem.read64 (sc + 272)
    let f : Flags := {
      n := (fw &&& (1 : UInt64)) != 0
      z := (fw &&& (2 : UInt64)) != 0
      c := (fw &&& (4 : UInt64)) != 0
      v := (fw &&& (8 : UInt64)) != 0 }
    s := { s with sp := sp, pc := pc, flags := f }
    -- fpsimd_context
    let savedFpsr := mem.read32 (reserved + 8)
    let savedFpcr := (mem.read32 (reserved + 12)).toUInt64
    s := { s with fp := { s.fp with fpcr := savedFpcr, fpsr := savedFpsr } }
    for i in [:32] do
      let lo := mem.read64 (reserved + 16 + UInt64.ofNat (16 * i))
      let hi := mem.read64 (reserved + 16 + UInt64.ofNat (16 * i) + 8)
      s := { s with fp := s.fp.setV (x i) { lo := lo, hi := hi } }
    -- locate sve_context
    let curVl := st.sve.vl
    let curSveSize := sveContextSize curVl
    let direct := signalFrameFpsimdSize + signalFrameEsrSize + curSveSize + 8 <= signalFrameReservedSize
    let sveBase : UInt64 :=
      if direct then reserved + UInt64.ofNat signalFrameSveDirectOffset
      else
        let extra := reserved + UInt64.ofNat signalFrameSveDirectOffset
        mem.read64 (extra + 8)
    let savedVlBytes : Nat :=
      (mem.read8 (sveBase + 8)).toNat ||| ((mem.read8 (sveBase + 9)).toNat <<< 8)
    let vb := if savedVlBytes == 0 then curVl / 8 else savedVlBytes
    let savedVlBits := vb * 8
    s := { s with sve := { s.sve with vl := savedVlBits } }
    let zBase := sveBase + 16
    for i in [:32] do
      let zo := zBase + UInt64.ofNat (vb * i)
      let mut z : ZReg := ZReg.zero
      for col in [:vb] do
        z := z.setLane 8 col (mem.read8 (zo + UInt64.ofNat col)).toUInt64
      s := { s with sve := s.sve.setZ (x i) z }
    let predBase := zBase + UInt64.ofNat (32 * vb)
    let predBytes := vb / 8
    for i in [:16] do
      let po := predBase + UInt64.ofNat (predBytes * i)
      let mut w0 : UInt64 := 0
      let mut w1 : UInt64 := 0
      let mut w2 : UInt64 := 0
      let mut w3 : UInt64 := 0
      for k in [:predBytes] do
        let b := (mem.read8 (po + UInt64.ofNat k)).toUInt64
        let wi := k / 8
        let bi := k % 8
        let sh := UInt64.ofNat (8 * bi)
        if wi == 0 then w0 := w0 ||| (b <<< sh)
        else if wi == 1 then w1 := w1 ||| (b <<< sh)
        else if wi == 2 then w2 := w2 ||| (b <<< sh)
        else if wi == 3 then w3 := w3 ||| (b <<< sh)
      let p : PReg := { w0 := w0, w1 := w1, w2 := w2, w3 := w3 }
      s := { s with sve := s.sve.setP i p }
    let ffrBase := predBase + UInt64.ofNat (16 * predBytes)
    let mut fw0 : UInt64 := 0
    let mut fw1 : UInt64 := 0
    let mut fw2 : UInt64 := 0
    let mut fw3 : UInt64 := 0
    for k in [:predBytes] do
      let b := (mem.read8 (ffrBase + UInt64.ofNat k)).toUInt64
      let wi := k / 8
      let bi := k % 8
      let sh := UInt64.ofNat (8 * bi)
      if wi == 0 then fw0 := fw0 ||| (b <<< sh)
      else if wi == 1 then fw1 := fw1 ||| (b <<< sh)
      else if wi == 2 then fw2 := fw2 ||| (b <<< sh)
      else if wi == 3 then fw3 := fw3 ||| (b <<< sh)
    let ffrP : PReg := { w0 := fw0, w1 := fw1, w2 := fw2, w3 := fw3 }
    s := { s with sve := { s.sve with ffr := ffrP } }
    let blocked := mem.read64 (uctx + 40)
    return (s, blocked)

private def deliverOneSignal (st : State) (signals : SignalState)
    (handlers : List (Nat × SignalAction)) (sigMeta : List (Nat × SigInfo))
    (sigQueue : List (Nat × SigInfo))
    (restorerAddr : UInt64) (altStack : SigAltStack) :
    Option (Option UInt32 × State × SignalState × List (Nat × SignalAction) ×
      List (Nat × SigInfo)) :=
  let (sig?, sigsCleared) := signals.takeDeliverable
  match sig? with
  | none => none
  | some signo =>
      let baseInfo := lookupSigInfo sigMeta signo
      let (info, queue', keepPending) :=
        if isRunnerRtSigno signo then
          match popQueuedSigInfo? sigQueue signo with
          | some (i, q') => (i, q', queueHasSigno q' signo)
          | none => (baseInfo, sigQueue, false)
        else
          (baseInfo, sigQueue, false)
      let sigsBase : SignalState :=
        if keepPending then signals else sigsCleared
      let action := signalActionFor handlers signo
      if action.handler == sigDfl then
        if signo == 17 || signo == 18 || signo == 23 || signo == 28 then
          some (none, st, sigsBase, handlers, queue')
        else
          some (some (UInt32.ofNat (128 + signo)), st, sigsBase, handlers, queue')
      else if action.handler == sigIgn then
        some (none, st, sigsBase, handlers, queue')
      else
        let useAlt := (action.flags &&& saOnStack) != 0 &&
          altStack.size != 0 && altStack.flags != ssDisable
        let baseSp := if useAlt then altStack.sp + altStack.size else st.sp
        let frameAddr := (baseSp - UInt64.ofNat (runnerSignalFrameSize st.sve.vl)) &&& ~~~(0xF : UInt64)
        let mem := saveSignalFrame st.mem frameAddr st signals signo altStack info
        let st1 : State := { st with pc := action.handler, sp := frameAddr, mem := mem }
        let st2 := (((st1.setReg (x 0) (UInt64.ofNat signo)).setReg (x 1) frameAddr).setReg (x 2) (frameAddr + UInt64.ofNat signalFrameUcontextOffset)).setReg (x 30) restorerAddr
        let blockSelf :=
          if (action.flags &&& saNodefer) != 0 then (0 : UInt64) else sigBit signo
        let sigs'' := { sigsBase with blocked := sigsBase.blocked ||| blockSelf ||| action.mask }
        let handlers' :=
          if (action.flags &&& saResethand) != 0 then
            installSignalAction handlers signo {}
          else handlers
        some (none, st2, sigs'', handlers', queue')

private structure RunnerThread where
  cpu : State := {}
  tid : UInt64 := 1
  clearTid : Option UInt64 := none
  waitingFutex : Option (UInt64 × UInt64) := none
  restartPc : Option UInt64 := none
  altStack : SigAltStack := {}
  signals : SignalState := {}
  sigMeta : List (Nat × SigInfo) := []
  sigQueue : List (Nat × SigInfo) := []
  exited : Bool := false
deriving Inhabited

private def findThreadIndex? (threads : Array RunnerThread) (tid : UInt64) : Option Nat :=
  Id.run do
    let mut res : Option Nat := none
    for i in [:threads.size] do
      if res.isNone && threads[i]!.tid == tid && !threads[i]!.exited then
        res := some i
    return res

private def wakeFutexWaiters (threads : Array RunnerThread) (addr : UInt64)
    (bitset : UInt64) (limit : Nat) : Array RunnerThread × Nat :=
  Id.run do
    let mut ts := threads
    let mut woken := 0
    for j in [:ts.size] do
      if woken < limit then
        match ts[j]!.waitingFutex with
        | some (a, bs) =>
            if a == addr && ((bitset &&& bs) != 0) then
              let t := ts[j]!
              let cpu' := t.cpu.setReg (x 0) 0
              ts := ts.set! j { t with cpu := cpu', waitingFutex := none, restartPc := none }
              woken := woken + 1
        | none => pure ()
    return (ts, woken)

private def runImage (vl : Nat) (img : Arm64User.Elf.Image) : IO UInt32 := do
  let restorerAddr : UInt64 := 0x10000
  let restorerMem := img.mem.write32 restorerAddr (encode (.movz (x 8) 139 0))
  let restorerMem := restorerMem.write32 (restorerAddr + 4) (encode (.svc 0))
  let initial : State :=
    { regs := RegFile.zero, sp := img.sp, pc := img.entry, mem := restorerMem,
      sve := { vl := vl } }
  let mut sharedMem : Memory := restorerMem
  let mut regions : List MemRegion :=
    img.segments.map (fun seg =>
      let pageStart := seg.vaddr &&& ~~~(0xFFF : UInt64)
      let pageEnd := (seg.vaddr + seg.memsz + 0xFFF) &&& ~~~(0xFFF : UInt64)
      let size := if pageEnd >= pageStart then pageEnd - pageStart else 0
      { start := pageStart, size := size, flags := seg.flags }) ++
    [ { start := img.sp - (0x800000 : UInt64), size := 0x810000,
        flags := pfReadBit ||| pfWriteBit },
      { start := restorerAddr &&& ~~~(0xFFF : UInt64), size := 0x1000,
        flags := pfReadBit ||| pfExecBit } ]
  let mut threads : Array RunnerThread := #[{ cpu := initial, tid := 1 }]
  let mut current : Nat := 0
  let mut nextTid : UInt64 := 2
  let mut lastExitCode : UInt32 := 0
  let mut brk : UInt64 := 0x10000000
  let mut mmapNext : UInt64 := 0x20000000
  let mut handlers : List (Nat × SignalAction) := []
  let mut groupPending : UInt64 := 0
  let mut groupMeta : List (Nat × SigInfo) := []
  let mut groupQueue : List (Nat × SigInfo) := []
  let mut fuel := 20_000_000
  while fuel > 0 do
    fuel := fuel - 1
    let n := threads.size
    let mut picked : Option Nat := none
    let mut k := 0
    while k < n && picked.isNone do
      let j := (current + k) % n
      let t := threads[j]!
      let groupReady := (groupPending &&& ~~~t.signals.blocked) != 0
      if !t.exited && (t.waitingFutex.isNone || t.signals.nextDeliverable?.isSome || groupReady) then
        picked := some j
      k := k + 1
    let some idx := picked
      | if threads.all (fun t => t.exited) then return lastExitCode
        else
          IO.eprintln "arm64-run: all threads blocked (deadlock)"
          return 1
    current := idx
    let t0 := threads[idx]!
    let mut st : State := { t0.cpu with mem := sharedMem }
    let mut threadSignals := t0.signals
    let mut threadAlt := t0.altStack
    let mut threadWaiting := t0.waitingFutex
    let mut threadRestartPc := t0.restartPc
    let mut threadSigMeta := t0.sigMeta
    let mut threadSigQueue := t0.sigQueue

    -- Deliver a process-directed (thread-group) pending signal to this thread if unblocked.
    if (groupPending &&& ~~~threadSignals.blocked) != 0 then
      let temp : SignalState := { pending := groupPending, blocked := threadSignals.blocked }
      let (sigOpt, _) := temp.takeDeliverable
      match sigOpt with
      | some signo =>
          let baseInfo := lookupSigInfo groupMeta signo
          let (info, gq', keepPending) :=
            if isRunnerRtSigno signo then
              match popQueuedSigInfo? groupQueue signo with
              | some (i, q') => (i, q', queueHasSigno q' signo)
              | none => (baseInfo, groupQueue, false)
            else
              (baseInfo, groupQueue, false)
          groupQueue := gq'
          if !keepPending then
            groupPending := groupPending &&& ~~~(sigBit signo)
          threadSignals := threadSignals.raise signo
          if isRunnerRtSigno signo then
            threadSigQueue := enqueueSigInfo threadSigQueue signo info
          else
            threadSigMeta := installSigInfo threadSigMeta signo info
      | none => pure ()

    -- Signal interruption of a blocked futex syscall: restart or return EINTR.
    if threadWaiting.isSome then
      match threadSignals.nextDeliverable? with
      | some signo =>
          let action := signalActionFor handlers signo
          threadWaiting := none
          if action.handler != sigDfl && action.handler != sigIgn &&
              (action.flags &&& saRestart) != 0 then
            match threadRestartPc with
            | some pc => st := { st with pc := pc }
            | none => pure ()
          else if action.handler != sigDfl && action.handler != sigIgn then
            st := st.setReg (x 0) (errnoValue eintr)
          threadRestartPc := none
      | none => pure ()

    match deliverOneSignal st threadSignals handlers threadSigMeta threadSigQueue
        restorerAddr threadAlt with
    | some (some code, _, _, _, _) => return code
    | some (none, st', sigs', handlers', q') =>
        st := st'; threadSignals := sigs'; handlers := handlers'; threadSigQueue := q'
    | none => pure ()

    match precheckMemFault? regions st with
    | some (far, isWrite, unmapped) =>
        let info : SigInfo := {
          code := if unmapped then 1 else 2
          addr := far
          hasAddr := true
          esr := dataAbortEsr isWrite unmapped }
        let signo := Linux.sigSegv
        threadSignals := { threadSignals with
          pending := threadSignals.pending ||| sigBit signo
          blocked := threadSignals.blocked &&& ~~~(sigBit signo) }
        threadSigMeta := installSigInfo threadSigMeta signo info
        sharedMem := st.mem
        threads := threads.set! idx { threads[idx]! with
          cpu := st
          signals := threadSignals
          sigMeta := threadSigMeta
          sigQueue := threadSigQueue
          altStack := threadAlt
          waitingFutex := threadWaiting
          restartPc := threadRestartPc }
        current := (idx + 1) % threads.size
    | none =>
        match step st with
        | .running s' =>
            sharedMem := s'.mem
            threads := threads.set! idx { threads[idx]! with
              cpu := s'
              signals := threadSignals
              sigMeta := threadSigMeta
              sigQueue := threadSigQueue
              altStack := threadAlt
              waitingFutex := threadWaiting
              restartPc := threadRestartPc }
            current := (idx + 1) % threads.size
        | .halted c => return c.toNat.toUInt32
        | .fault _ =>
            let info : SigInfo := {
              code := 1
              addr := st.pc
              hasAddr := true
              esr := (0x02000000 : UInt64) }
            let signo := Linux.sigIll
            threadSignals := { threadSignals with
              pending := threadSignals.pending ||| sigBit signo
              blocked := threadSignals.blocked &&& ~~~(sigBit signo) }
            threadSigMeta := installSigInfo threadSigMeta signo info
            sharedMem := st.mem
            threads := threads.set! idx { threads[idx]! with
              cpu := st
              signals := threadSignals
              sigMeta := threadSigMeta
              sigQueue := threadSigQueue
              altStack := threadAlt
              waitingFutex := threadWaiting
              restartPc := threadRestartPc }
            current := (idx + 1) % threads.size
        | .eret _ =>
            IO.eprintln "arm64-run: ERET is not supported by the user-mode runner"
            return 1
        | .sysRead _ _ _ =>
            IO.eprintln "arm64-run: MRS is not supported by the user-mode runner"
            return 1
        | .sysWrite _ _ _ =>
            IO.eprintln "arm64-run: MSR is not supported by the user-mode runner"
            return 1
        | .hvc _ _ =>
            IO.eprintln "arm64-run: HVC is not supported by the user-mode runner"
            return 1
        | .smc _ _ =>
            IO.eprintln "arm64-run: SMC is not supported by the user-mode runner"
            return 1
        | .tlbi _ _ _ _ =>
            IO.eprintln "arm64-run: TLBI is not supported by the user-mode runner"
            return 1
        | .tlbiOp _ _ _ _ =>
            IO.eprintln "arm64-run: TLBI is not supported by the user-mode runner"
            return 1
        | .dcZva s' rt =>
            let s'' := dcZvaState s' rt
            sharedMem := s''.mem
            threads := threads.set! idx { threads[idx]! with
              cpu := s''
              signals := threadSignals
              sigMeta := threadSigMeta
              sigQueue := threadSigQueue
              altStack := threadAlt
              waitingFutex := threadWaiting
              restartPc := threadRestartPc }
            current := (idx + 1) % threads.size
        | .wait s' _ =>
            sharedMem := s'.mem
            threads := threads.set! idx { threads[idx]! with
              cpu := s'
              signals := threadSignals
              sigMeta := threadSigMeta
              sigQueue := threadSigQueue
              altStack := threadAlt
              waitingFutex := threadWaiting
              restartPc := threadRestartPc }
            current := (idx + 1) % threads.size
        | .svc s' _ =>
            let mut doExitThread := false
            let mut waitOn : Option (UInt64 × UInt64) := none
            let nr := s'.getReg (x 8)
            if nr == Linux.sysWrite then
              let fd := s'.getReg (x 0)
              let buf := s'.getReg (x 1)
              let count := min (s'.getReg (x 2)).toNat 16_777_216
              writeFd fd (readBytes s' buf count)
              st := s'.setReg (x 0) (UInt64.ofNat count)
            else if nr == Linux.sysBrk then
              let req := s'.getReg (x 0)
              if req == 0 then
                st := s'.setReg (x 0) brk
              else if req < 0x10000000 then
                st := s'.setReg (x 0) brk
              else
                let heapBase : UInt64 := 0x10000000
                brk := req
                regions := regions.filter (fun r => r.start != heapBase) ++
                  [{ start := heapBase, size := req - heapBase,
                     flags := pfReadBit ||| pfWriteBit }]
                st := s'.setReg (x 0) brk
            else if nr == Linux.sysMmap then
              let addr := s'.getReg (x 0)
              let len := s'.getReg (x 1)
              let prot := s'.getReg (x 2)
              let size := ((if len == 0 then 1 else len) + 0xFFF) &&& ~~~(0xFFF : UInt64)
              let base := if addr != 0 then addr else mmapNext
              mmapNext := (base + size + 0xFFF) &&& ~~~(0xFFF : UInt64)
              regions := regions ++ [{ start := base, size := size, flags := regionFlagsOfProt prot }]
              st := s'.setReg (x 0) base
            else if nr == Linux.sysMunmap || nr == Linux.sysMprotect || nr == Linux.sysClose then
              st := s'.setReg (x 0) 0
            else if nr == Linux.sysGetpid then
              st := s'.setReg (x 0) 1
            else if nr == Linux.sysGetppid then
              st := s'.setReg (x 0) 0
            else if nr == Linux.sysGetuid || nr == Linux.sysGeteuid then
              st := s'.setReg (x 0) 0
            else if nr == Linux.sysGettid then
              st := s'.setReg (x 0) threads[idx]!.tid
            else if nr == Linux.sysClone then
              let flags := s'.getReg (x 0)
              let childStack := s'.getReg (x 1)
              let parentTid := s'.getReg (x 2)
              let childTid := s'.getReg (x 3)
              let newTid := nextTid
              nextTid := nextTid + 1
              let mem := s'.mem
              let mem := if (flags &&& cloneParentSetTid) != 0 && parentTid != 0 then
                  mem.write32 parentTid newTid.toUInt32
                else mem
              let mem := if (flags &&& (cloneChildSetTid ||| cloneChildClearTid)) != 0 && childTid != 0 then
                  mem.write32 childTid newTid.toUInt32
                else mem
              let childSp := if childStack != 0 then childStack else s'.sp
              let childCpu : State := (({ s' with mem := mem, sp := childSp }).setReg (x 0) 0)
              let childClear :=
                if (flags &&& cloneChildClearTid) != 0 && childTid != 0 then some childTid else none
              let childSignals : SignalState := { pending := 0, blocked := threadSignals.blocked }
              let childThread : RunnerThread := {
                cpu := childCpu
                tid := newTid
                clearTid := childClear
                altStack := threadAlt
                signals := childSignals
                sigMeta := []
                sigQueue := [] }
              threads := threads.push childThread
              st := { (s'.setReg (x 0) newTid) with mem := mem }
            else if nr == Linux.sysFutex then
              let addr := s'.getReg (x 0)
              let op := futexCmd (s'.getReg (x 1))
              let val := s'.getReg (x 2)
              if op == futexWait || op == futexWaitBitset then
                let bitset := if op == futexWaitBitset then s'.getReg (x 5) else 0xFFFFFFFF
                let cur := s'.mem.read32 addr
                let cond :=
                  if op == futexWaitBitset then
                    let m := bitset.toUInt32
                    (cur &&& m) == (val.toUInt32 &&& m)
                  else cur == val.toUInt32
                if cond then
                  waitOn := some (addr, bitset)
                  threadRestartPc := some (s'.pc - 4)
                  st := s'
                else
                  st := s'.setReg (x 0) (errnoValue eagain)
              else if op == futexWake || op == futexWakeBitset then
                let bitset := if op == futexWakeBitset then s'.getReg (x 5) else 0xFFFFFFFF
                let limit := val.toNat
                let (threads1, woken) := wakeFutexWaiters threads addr bitset limit
                threads := threads1
                st := s'.setReg (x 0) (UInt64.ofNat woken)
              else
                st := s'.setReg (x 0) (errnoValue enosys)
            else if nr == 129 then
              let pid := s'.getReg (x 0)
              let signo := s'.getReg (x 1)
              if pid != 0 && pid != 1 then
                st := s'.setReg (x 0) (UInt64.ofNat (-3 : Int).toNat)
              else if signo == 0 then
                st := s'.setReg (x 0) 0
              else if signo >= 64 then
                st := s'.setReg (x 0) (UInt64.ofNat (-22 : Int).toNat)
              else
                let signoNat := signo.toNat
                let info : SigInfo := {}
                groupPending := groupPending ||| sigBit signoNat
                if isRunnerRtSigno signoNat then
                  groupQueue := enqueueSigInfo groupQueue signoNat info
                else
                  groupMeta := installSigInfo groupMeta signoNat info
                st := s'.setReg (x 0) 0
            else if nr == Linux.sysTkill then
              let tid := s'.getReg (x 0)
              let signo := s'.getReg (x 1)
              if signo >= 64 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if signo == 0 then
                st := s'.setReg (x 0) 0
              else
                let signoNat := signo.toNat
                let info : SigInfo := { code := (0 : UInt32) - 6 }
                match findThreadIndex? threads tid with
                | none => st := s'.setReg (x 0) (errnoValue esrch)
                | some j =>
                    if j == idx then
                      threadSignals := threadSignals.raise signoNat
                      if isRunnerRtSigno signoNat then
                        threadSigQueue := enqueueSigInfo threadSigQueue signoNat info
                      else
                        threadSigMeta := installSigInfo threadSigMeta signoNat info
                    else
                      let tj := threads[j]!
                      threads := threads.set! j { tj with
                        signals := tj.signals.raise signoNat
                        sigMeta := if isRunnerRtSigno signoNat then tj.sigMeta
                          else installSigInfo tj.sigMeta signoNat info
                        sigQueue := if isRunnerRtSigno signoNat then
                            enqueueSigInfo tj.sigQueue signoNat info else tj.sigQueue }
                    st := s'.setReg (x 0) 0
            else if nr == Linux.sysTgkill then
              let tgid := s'.getReg (x 0)
              let tid := s'.getReg (x 1)
              let signo := s'.getReg (x 2)
              if tgid != 0 && tgid != 1 then
                st := s'.setReg (x 0) (errnoValue esrch)
              else if signo >= 64 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if signo == 0 then
                st := s'.setReg (x 0) 0
              else
                let signoNat := signo.toNat
                let info : SigInfo := { code := (0 : UInt32) - 6 }
                match findThreadIndex? threads tid with
                | none => st := s'.setReg (x 0) (errnoValue esrch)
                | some j =>
                    if j == idx then
                      threadSignals := threadSignals.raise signoNat
                      if isRunnerRtSigno signoNat then
                        threadSigQueue := enqueueSigInfo threadSigQueue signoNat info
                      else
                        threadSigMeta := installSigInfo threadSigMeta signoNat info
                    else
                      let tj := threads[j]!
                      threads := threads.set! j { tj with
                        signals := tj.signals.raise signoNat
                        sigMeta := if isRunnerRtSigno signoNat then tj.sigMeta
                          else installSigInfo tj.sigMeta signoNat info
                        sigQueue := if isRunnerRtSigno signoNat then
                            enqueueSigInfo tj.sigQueue signoNat info else tj.sigQueue }
                    st := s'.setReg (x 0) 0
            else if nr == Linux.sysRtSigqueueinfo then
              let pid := s'.getReg (x 0)
              let signo := s'.getReg (x 1)
              let uinfo := s'.getReg (x 2)
              if pid != 0 && pid != 1 then
                st := s'.setReg (x 0) (errnoValue esrch)
              else if signo >= 64 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if signo == 0 then
                st := s'.setReg (x 0) 0
              else
                let signoNat := signo.toNat
                let payload := readSigInfoPayload s'.mem uinfo
                let info : SigInfo := { payload := payload }
                groupPending := groupPending ||| sigBit signoNat
                if isRunnerRtSigno signoNat then
                  groupQueue := enqueueSigInfo groupQueue signoNat info
                else
                  groupMeta := installSigInfo groupMeta signoNat info
                st := s'.setReg (x 0) 0
            else if nr == Linux.sysRtTgsigqueueinfo then
              let tgid := s'.getReg (x 0)
              let tid := s'.getReg (x 1)
              let signo := s'.getReg (x 2)
              let uinfo := s'.getReg (x 3)
              if tgid != 0 && tgid != 1 then
                st := s'.setReg (x 0) (errnoValue esrch)
              else if signo >= 64 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if signo == 0 then
                st := s'.setReg (x 0) 0
              else
                let signoNat := signo.toNat
                let payload := readSigInfoPayload s'.mem uinfo
                let info : SigInfo := { payload := payload }
                match findThreadIndex? threads tid with
                | none => st := s'.setReg (x 0) (errnoValue esrch)
                | some j =>
                    if j == idx then
                      threadSignals := threadSignals.raise signoNat
                      if isRunnerRtSigno signoNat then
                        threadSigQueue := enqueueSigInfo threadSigQueue signoNat info
                      else
                        threadSigMeta := installSigInfo threadSigMeta signoNat info
                    else
                      let tj := threads[j]!
                      threads := threads.set! j { tj with
                        signals := tj.signals.raise signoNat
                        sigMeta := if isRunnerRtSigno signoNat then tj.sigMeta
                          else installSigInfo tj.sigMeta signoNat info
                        sigQueue := if isRunnerRtSigno signoNat then
                            enqueueSigInfo tj.sigQueue signoNat info else tj.sigQueue }
                    st := s'.setReg (x 0) 0
            else if nr == Linux.sysSigaltstack then
              let ss := s'.getReg (x 0)
              let oldss := s'.getReg (x 1)
              let mem := if oldss != 0 then
                  let m := s'.mem.write64 oldss threadAlt.sp
                  let m := m.write32 (oldss + 8) threadAlt.flags.toUInt32
                  m.write64 (oldss + 16) threadAlt.size
                else s'.mem
              if ss == 0 then
                st := { (s'.setReg (x 0) 0) with mem := mem }
              else
                let ssp := mem.read64 ss
                let flags := (mem.read32 (ss + 8)).toUInt64
                let size := mem.read64 (ss + 16)
                threadAlt := if flags == ssDisable then {} else { sp := ssp, size := size, flags := flags }
                st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysRtSigaction then
              let signo := (s'.getReg (x 0)).toNat
              let act := s'.getReg (x 1)
              let oldact := s'.getReg (x 2)
              if signo == 0 || signo >= 64 then
                st := s'.setReg (x 0) (UInt64.ofNat (-22 : Int).toNat)
              else
                let oldAct := signalActionFor handlers signo
                let mem := s'.mem
                let mem := if oldact != 0 then
                    let mem := mem.write64 oldact oldAct.handler
                    let mem := mem.write64 (oldact + 8) oldAct.flags
                    let mem := mem.write64 (oldact + 16) oldAct.restorer
                    mem.write64 (oldact + 24) oldAct.mask
                  else mem
                if act != 0 then
                  let action : SignalAction := {
                    handler := s'.mem.read64 act
                    flags := s'.mem.read64 (act + 8)
                    restorer := s'.mem.read64 (act + 16)
                    mask := s'.mem.read64 (act + 24) }
                  handlers := installSignalAction handlers signo action
                st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysRtSigprocmask then
              let how := (s'.getReg (x 0)).toNat
              let setp := s'.getReg (x 1)
              let oldset := s'.getReg (x 2)
              let oldBlocked := threadSignals.blocked
              let mem := if oldset != 0 then s'.mem.write64 oldset oldBlocked else s'.mem
              let killStopMask : UInt64 := sigBit sigKill ||| sigBit sigStop
              if setp == 0 then
                st := { (s'.setReg (x 0) 0) with mem := mem }
              else if how > 2 then
                st := s'.setReg (x 0) (UInt64.ofNat (-22 : Int).toNat)
              else
                let mask := s'.mem.read64 setp
                let newBlocked :=
                  if how == 0 then threadSignals.blocked ||| (mask &&& ~~~killStopMask)
                  else if how == 1 then threadSignals.blocked &&& ~~~mask
                  else mask &&& ~~~killStopMask
                threadSignals := { threadSignals with blocked := newBlocked }
                st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysRtSigreturn then
              let (stRestored, blockedRestored) := restoreSignalFrame s'.mem s'.sp s'
              threadSignals := { threadSignals with blocked := blockedRestored }
              st := stRestored
            else if nr == Linux.sysClockGettime then
              let ts := s'.getReg (x 1)
              let mem1 := s'.mem.write64 ts (1700000000 : UInt64)
              let mem1 := mem1.write64 (ts + 8) (123 : UInt64)
              st := (s'.setReg (x 0) 0) |> fun x => { x with mem := mem1 }
            else if nr == Linux.sysRead then
              let fd := s'.getReg (x 0)
              let buf := s'.getReg (x 1)
              let count := min (s'.getReg (x 2)).toNat 16_777_216
              if fd > 2 then
                st := s'.setReg (x 0) (UInt64.ofNat (-22 : Int).toNat)
              else do
                let inp ← IO.getStdin
                let bytes ← inp.read (USize.ofNat count)
                let n := bytes.size
                let mut mem := s'.mem
                for i in [:n] do
                  mem := mem.write8 (buf + UInt64.ofNat i) (bytes.get! i)
                let st' := (s'.setReg (x 0) (UInt64.ofNat n)).setReg (x 1) buf
                st := { st' with mem := mem }
            else if nr == Linux.sysExit then
              doExitThread := true
              st := s'
            else if nr == Linux.sysExitGroup then
              return (s'.getReg (x 0)).toNat.toUInt32
            else
              IO.eprintln s!"arm64-run: unsupported syscall {nr} at pc=0x{s'.pc}"
              return 1
            let tcur := threads[idx]!
            if doExitThread then
              lastExitCode := (st.getReg (x 0)).toNat.toUInt32
              let exitMem :=
                match tcur.clearTid with
                | some addr => st.mem.write32 addr 0
                | none => st.mem
              let (threads1, _) :=
                match tcur.clearTid with
                | some addr => wakeFutexWaiters threads addr 0xFFFFFFFF 1
                | none => (threads, 0)
              sharedMem := exitMem
              threads := threads1.set! idx { tcur with
                cpu := { st with mem := exitMem }
                signals := threadSignals
                sigMeta := threadSigMeta
                sigQueue := threadSigQueue
                altStack := threadAlt
                exited := true }
            else
              match waitOn with
              | some (addr, bitset) =>
                  sharedMem := st.mem
                  threads := threads.set! idx { tcur with
                    cpu := st
                    signals := threadSignals
                    sigMeta := threadSigMeta
                    sigQueue := threadSigQueue
                    altStack := threadAlt
                    waitingFutex := some (addr, bitset)
                    restartPc := threadRestartPc }
              | none =>
                  sharedMem := st.mem
                  threads := threads.set! idx { tcur with
                    cpu := st
                    signals := threadSignals
                    sigMeta := threadSigMeta
                    sigQueue := threadSigQueue
                    altStack := threadAlt
                    waitingFutex := threadWaiting
                    restartPc := threadRestartPc }
            current := (idx + 1) % threads.size
  IO.eprintln "arm64-run: out of fuel"
  return 1

private def parseVl? (s : String) : Option Nat :=
  match s.toNat? with
  | some n =>
      if n >= 128 && n <= 2048 && n % 128 == 0 then some n else none
  | none => none

def main (args : List String) : IO UInt32 := do
  let (vl, path?) : Nat × Option String :=
    match args with
    | ["--vl", v, path] =>
        match parseVl? v with
        | some n => (n, some path)
        | none => (0, none)
    | [path] => (128, some path)
    | _ => (0, none)
  let some path := path?
    | IO.eprintln "usage: arm64-run [--vl <128..2048 multiple of 128>] <static-aarch64-elf>"
      return 1
  let data ← IO.FS.readBinFile path
  match Arm64User.Elf.load data with
  | .error e =>
      IO.eprintln s!"arm64-run: {e}"
      return 1
  | .ok img => runImage vl img
