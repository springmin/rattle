import Arm64User

set_option maxHeartbeats 4000000
open Arm64 Arm64User
open Arm64User.Linux Arm64User.Machine
set_option maxRecDepth 8192

/-- Modeled user-visible CTR_EL0 value: 64-byte I/D cache lines. -/
private def runnerCtrEl0 : UInt64 := 0x8444C004

/-- Modeled user-visible DCZID_EL0 value: 64-byte DC ZVA block size. -/
private def runnerDczidEl0 : UInt64 := 4

/-- Modeled GMID_EL1.BS value: 64-byte LDGM/STGM blocks. -/
private def runnerGmidEl1 : UInt64 := 4

private def packRunnerFlags (f : Flags) : UInt64 :=
  (if f.n then (1 : UInt64) <<< 31 else 0) |||
  (if f.z then (1 : UInt64) <<< 30 else 0) |||
  (if f.c then (1 : UInt64) <<< 29 else 0) |||
  (if f.v then (1 : UInt64) <<< 28 else 0)

private def unpackRunnerFlags (v : UInt64) : Flags :=
  { n := (v &&& ((1 : UInt64) <<< 31)) != 0
    z := (v &&& ((1 : UInt64) <<< 30)) != 0
    c := (v &&& ((1 : UInt64) <<< 29)) != 0
    v := (v &&& ((1 : UInt64) <<< 28)) != 0 }

/-- Read a user-mode system register: NZCV/CTR_EL0/DCZID_EL0 from runner
    state, and chip identification registers from the Chip profile. -/
private def runnerReadSysReg? (chip : Chip) (st : State) (tpidrEl0 : UInt64)
    (tpidr2El0 scxtnumEl0 : UInt64) (virtualNs : UInt64) (id : SysRegId) : Option UInt64 :=
  match id with
  | .nzcv => some (packRunnerFlags st.flags)
  | .fpcr => some (st.fp.fpcr &&& fpcrWritableMaskFor (chip.hasFeature .afp))
  | .fpsr => some ((st.fp.fpsr &&& fpsrWritableMask).toUInt64)
  | .fpmr => some (st.fpmr &&& fpmrWritableMask)
  | .svcr => some st.sme.svcr
  | .tco => some (if st.tco then spsrTcoBit else 0)
  | .dit => some (if st.dit then spsrDitBit else 0)
  | .ssbs => some (if st.ssbs then spsrSsbsBit else 0)
  | .ctrEl0 => some runnerCtrEl0
  | .dczidEl0 => some runnerDczidEl0
  | .rndr => if chip.hasFeature .rng then some rndrValue else none
  | .rndrrs => if chip.hasFeature .rng then some rndrrsValue else none
  | .cntpctEl0 | .cntpctssEl0 | .cntvctEl0 | .cntvctssEl0 => some virtualNs
  | .cntfrqEl0 => some 1000000000
  | .gmidEl1 => some runnerGmidEl1
  | .tpidrEl0 => some tpidrEl0
  | .tpidr2El0 => some tpidr2El0
  | .scxtnumEl0 => some scxtnumEl0
  | .tpidrroEl0 => some 0
  | .amcrEl0 => if chip.hasFeature .amu then some 0 else none
  | .amcfgrEl0 => if chip.hasFeature .amu then some amuAmcfgrValue else none
  | .amcgcrEl0 => if chip.hasFeature .amu then some amuAmcgcrValue else none
  | .amcg1idrEl0 =>
      if chip.hasFeature .amuV1p1 then some amuAmcg1idrValue else none
  | .amuserenrEl0 => if chip.hasFeature .amu then some 1 else none
  | .amcntenclr0El0 | .amcntenset0El0 =>
      if chip.hasFeature .amu then some 0 else none
  | .amcntenclr1El0 | .amcntenset1El0 =>
      if chip.hasFeature .amu then some 0 else none
  | .amevcntr0 _ | .amevcntr1 _ =>
      if chip.hasFeature .amu then some 0 else none
  | .amevtyper0 n =>
      if chip.hasFeature .amu then some (amuGroup0EventType n.toNat) else none
  | .amevtyper1 _ => if chip.hasFeature .amu then some 0 else none
  | _ => chip.readSysReg? id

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

private def readCStringMem (mem : Memory) (addr : UInt64) : Option String :=
  Id.run do
    let mut bytes : Array UInt8 := #[]
    for i in [:4096] do
      let b := mem.read8 (addr + UInt64.ofNat i)
      if b == 0 then
        return some (String.fromUTF8! (ByteArray.mk bytes))
      bytes := bytes.push b
    return none

private def writeBytesAtMem (mem : Memory) (addr : UInt64) (bytes : List UInt8) : Memory :=
  Id.run do
    let mut m := mem
    let mut i := 0
    for b in bytes do
      m := m.write8 (addr + UInt64.ofNat i) b
      i := i + 1
    return m

private def lsmWriteCtxR (m : Memory) (base id : UInt64) (ctx : List UInt8) : Memory :=
  let ctxLen := ctx.length
  let rawLen := Linux.lsmCtxHeaderSize + ctxLen
  let aligned := ((rawLen + 7) / 8) * 8
  let m := (m.write64 base id).write64 (base + 8) 0
  let m := m.write64 (base + 16) (UInt64.ofNat aligned)
  let m := m.write64 (base + 24) (UInt64.ofNat ctxLen)
  let m := writeBytesAtMem m (base + UInt64.ofNat Linux.lsmCtxHeaderSize) ctx
  (List.range (aligned - rawLen)).foldl
    (fun mm i => mm.write8
      (base + UInt64.ofNat (Linux.lsmCtxHeaderSize + ctxLen + i)) 0) m

private def mempolicyAllowedMaskR (maxnode : UInt64) : UInt64 :=
  if maxnode >= Linux.mempolicyMaxNode then 0xFFFFFFFFFFFFFFFF
  else UInt64.ofNat ((1 <<< maxnode.toNat) - 1)

private def mempolicyModeValidR (mode : UInt64) : Bool :=
  if (mode &&& ~~~(Linux.mpolModeFlagsMask ||| 7)) != 0 then false
  else (mode &&& 7) < Linux.mpolMax

private def mempolicyNodesForR (mem : Memory) (mode nodemask maxnode : UInt64) :
    Except UInt64 UInt64 :=
  let baseMode := mode &&& 7
  if baseMode == Linux.mpolDefault || baseMode == Linux.mpolLocal then
    if nodemask == 0 && maxnode == 0 then .ok 0 else .error Linux.einval
  else if maxnode == 0 || maxnode > Linux.mempolicyMaxNode then .error Linux.einval
  else if nodemask == 0 then .error Linux.efault
  else
    let mask := mem.read64 nodemask
    if mask == 0 || (mask &&& ~~~mempolicyAllowedMaskR maxnode) != 0 then
      .error Linux.einval
    else .ok mask

private def ioprioValidR (v : UInt64) : Bool :=
  if v > 0xFFFF then false
  else
    let cls := (v >>> Linux.ioprioClassShift) &&& Linux.ioprioClassMask
    if cls > Linux.ioprioClassIdle then false
    else if cls == Linux.ioprioClassNone then v == 0
    else if cls == Linux.ioprioClassIdle then (v &&& Linux.ioprioPrioMask) == 0
    else true

private def ioprioClassRankR (c : UInt64) : Nat :=
  if c == Linux.ioprioClassRt then 3
  else if c == Linux.ioprioClassBe then 2
  else if c == Linux.ioprioClassNone then 1
  else 0

private def ioprioBetterR (a b : UInt64) : Bool :=
  let ca := (a >>> Linux.ioprioClassShift) &&& Linux.ioprioClassMask
  let cb := (b >>> Linux.ioprioClassShift) &&& Linux.ioprioClassMask
  if ioprioClassRankR ca != ioprioClassRankR cb then
    ioprioClassRankR ca > ioprioClassRankR cb
  else if ca == Linux.ioprioClassRt || ca == Linux.ioprioClassBe then
    (a &&& Linux.ioprioLevelMask) < (b &&& Linux.ioprioLevelMask)
  else false

private def capWordsForVersionR : UInt64 → Option Nat
  | v => if v == Linux.capVersion1 then some 1
         else if v == Linux.capVersion2 || v == Linux.capVersion3 then some 2
         else none

private def capWriteSetR (mem : Memory) (base eff perm inh : UInt64) (words : Nat) : Memory :=
  let lo := 0xFFFFFFFF
  let m := (mem.write32 base (eff &&& lo).toUInt32)
  let m := (m.write32 (base + 4) (perm &&& lo).toUInt32)
  let m := (m.write32 (base + 8) (inh &&& lo).toUInt32)
  if words <= 1 then m
  else
    let m := (m.write32 (base + 12) ((eff >>> 32).toUInt32))
    let m := (m.write32 (base + 16) ((perm >>> 32).toUInt32))
    m.write32 (base + 20) ((inh >>> 32).toUInt32)

private def capReadSetR (mem : Memory) (base : UInt64) (words : Nat) : UInt64 × UInt64 × UInt64 :=
  let e0 := (mem.read32 base).toUInt64
  let p0 := (mem.read32 (base + 4)).toUInt64
  let i0 := (mem.read32 (base + 8)).toUInt64
  if words <= 1 then (e0 &&& 0xFFFFFFFF, p0 &&& 0xFFFFFFFF, i0 &&& 0xFFFFFFFF)
  else
    let e1 := (mem.read32 (base + 12)).toUInt64
    let p1 := (mem.read32 (base + 16)).toUInt64
    let i1 := (mem.read32 (base + 20)).toUInt64
    (e0 ||| (e1 <<< 32), p0 ||| (p1 <<< 32), i0 ||| (i1 <<< 32))

private def rebootCommandValidR (cmd : UInt64) : Bool :=
  cmd == Linux.rebootCmdRestart || cmd == Linux.rebootCmdHalt ||
  cmd == Linux.rebootCmdCadOn || cmd == Linux.rebootCmdCadOff ||
  cmd == Linux.rebootCmdPowerOff || cmd == Linux.rebootCmdRestart2 ||
  cmd == Linux.rebootCmdSwSuspend || cmd == Linux.rebootCmdKexec

private def rebootMagic2ValidR (v : UInt64) : Bool :=
  v == Linux.rebootMagic2 || v == Linux.rebootMagic2A ||
  v == Linux.rebootMagic2B || v == Linux.rebootMagic2C

private def pkeyFindFreeR (mask : UInt64) : Nat → Nat → Option UInt64
  | 0, _ => none
  | fuel + 1, id =>
      if id > 15 then none
      else if (mask &&& UInt64.ofNat (1 <<< id)) == 0 then some (UInt64.ofNat id)
      else pkeyFindFreeR mask fuel (id + 1)

private def mknodTypeValidR (fileType : UInt32) : Bool :=
  fileType == 0 || fileType == statSIFReg || fileType == statSIFChr ||
  fileType == statSIFBlk || fileType == statSIFIfo || fileType == statSIFSock

private def fileTimeFindR (arr : Array (String × UInt64)) (path : String) : UInt64 :=
  match arr.find? (fun e => e.1 == path) with
  | some e => e.2
  | none => 0

private def fileTimeSetR (arr : Array (String × UInt64)) (path : String)
    (v : UInt64) : Array (String × UInt64) :=
  (arr.filter (fun e => e.1 != path)).push (path, v)

private structure RunnerAioEventR where
  data : UInt64 := 0
  obj : UInt64 := 0
  res : UInt64 := 0
  res2 : UInt64 := 0
deriving Inhabited

private structure RunnerAioContextR where
  maxEvents : UInt64 := 0
  events : List RunnerAioEventR := []
deriving Inhabited

private def aioContextIndex? (arr : Array (UInt64 × RunnerAioContextR))
    (ctxId : UInt64) : Option Nat := Id.run do
  let mut res : Option Nat := none
  for i in [:arr.size] do
    if res.isNone && arr[i]!.1 == ctxId then
      res := some i
  return res

private def aioOpcodeValidR (op : UInt64) : Bool :=
  op == Linux.iocbCmdPread || op == Linux.iocbCmdPwrite ||
  op == Linux.iocbCmdFsync || op == Linux.iocbCmdFdsync ||
  op == Linux.iocbCmdPoll || op == Linux.iocbCmdNoop ||
  op == Linux.iocbCmdPreadv || op == Linux.iocbCmdPwritev

private def aioUsesBufferR (op : UInt64) : Bool :=
  op == Linux.iocbCmdPread || op == Linux.iocbCmdPwrite ||
  op == Linux.iocbCmdPreadv || op == Linux.iocbCmdPwritev

private def aioEventOfIocbR (mem : Memory) (ptr : UInt64) :
    Except UInt64 RunnerAioEventR :=
  let opcode := (mem.read32 (ptr + 16)).toUInt64 &&& 0xFFFF
  let flags := (mem.read32 (ptr + 56)).toUInt64
  if !aioOpcodeValidR opcode then .error Linux.einval
  else if (flags &&& ~~~Linux.iocbSupportedFlagsMask) != 0 then .error Linux.einval
  else
    let buf := mem.read64 (ptr + 24)
    let nbytes := mem.read64 (ptr + 32)
    if aioUsesBufferR opcode && nbytes != 0 && buf == 0 then .error Linux.efault
    else
      let res := if aioUsesBufferR opcode then nbytes else 0
      .ok { data := mem.read64 ptr, obj := ptr, res := res, res2 := 0 }

private def aioBuildEventsR (mem : Memory) (iocbpp : UInt64) (nr : Nat) :
    Nat → Nat → Except UInt64 (List RunnerAioEventR)
  | 0, i =>
      if i >= nr then .ok [] else .error Linux.einval
  | fuel + 1, i =>
      if i >= nr then .ok []
      else
        let ptr := mem.read64 (iocbpp + UInt64.ofNat (i * 8))
        if ptr == 0 then .error Linux.efault
        else
          match aioEventOfIocbR mem ptr with
          | .error e => .error e
          | .ok ev =>
              match aioBuildEventsR mem iocbpp nr fuel (i + 1) with
              | .error e => .error e
              | .ok rest => .ok (ev :: rest)

private def aioCancelFindR (events : List RunnerAioEventR) (obj : UInt64) :
    Option (RunnerAioEventR × List RunnerAioEventR) :=
  match events with
  | [] => none
  | e :: rest =>
      if e.obj == obj then some (e, rest)
      else
        match aioCancelFindR rest obj with
        | some (ev, rest') => some (ev, e :: rest')
        | none => none

private def aioWriteEventsR (mem : Memory) (base : UInt64) (idx : Nat) :
    List RunnerAioEventR → Memory
  | [] => mem
  | e :: rest =>
      let off := base + UInt64.ofNat (idx * 32)
      let m := mem.write64 off e.data
      let m := m.write64 (off + 8) e.obj
      let m := m.write64 (off + 16) e.res
      let m := m.write64 (off + 24) e.res2
      aioWriteEventsR m base (idx + 1) rest

private def adjModeSupportedR (modes : UInt64) : Bool :=
  if modes == Linux.adjOffsetSingleshot || modes == Linux.adjOffsetSsRead then true
  else if (modes &&& ~~~Linux.adjBasicModesMask) != 0 then false
  else true

private def readBytesAtMemR (mem : Memory) (addr : UInt64) (n : Nat) : List UInt8 :=
  (List.range n).map (fun i => mem.read8 (addr + UInt64.ofNat i))

private def bpfNextLoopR (l : List (UInt64 × UInt64)) (prev : UInt64) (seen : Bool) :
    Option UInt64 :=
  match l with
  | [] => none
  | (k, _) :: rest =>
      if seen then some k
      else if k == prev then bpfNextLoopR rest prev true
      else bpfNextLoopR rest prev false

private def bpfNextKeyR (entries : List (UInt64 × UInt64)) (prev : UInt64) : Option UInt64 :=
  if prev == 0 then (entries.head?).map (·.1)
  else bpfNextLoopR entries prev false

private def bpfEntryLookupR (entries : List (UInt64 × UInt64)) (key : UInt64) :
    Option UInt64 :=
  (entries.find? (fun e => e.1 == key)).map (·.2)

private def bpfEntrySetR (entries : List (UInt64 × UInt64)) (key value : UInt64) :
    List (UInt64 × UInt64) :=
  if entries.any (fun e => e.1 == key) then
    entries.map (fun e => if e.1 == key then (key, value) else e)
  else entries ++ [(key, value)]

private def listSetAtR (l : List UInt64) (i : Nat) (v : UInt64) : List UInt64 :=
  match l, i with
  | [], _ => []
  | _ :: xs, 0 => v :: xs
  | x :: xs, k + 1 => x :: listSetAtR xs k v

private def listGetR (l : List UInt64) (i : Nat) : Option UInt64 :=
  match l, i with
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => listGetR xs k

private def listTakeFirstR (pred : UInt64 × List UInt8 → Bool) :
    List (UInt64 × List UInt8) → Option ((UInt64 × List UInt8) × List (UInt64 × List UInt8))
  | [] => none
  | x :: xs =>
      if pred x then some (x, xs)
      else
        match listTakeFirstR pred xs with
        | none => none
        | some (y, ys) => some (y, x :: ys)

private def writeU32ValuesR : Memory → UInt64 → List UInt64 → Memory
  | mem, _, [] => mem
  | mem, base, v :: vs =>
      writeU32ValuesR (mem.write32 base v.toUInt32) (base + 4) vs

private def readUserBytesR (mem : Memory) (addr len : UInt64) : List UInt8 :=
  (List.range (min len Linux.keyMaxPayload).toNat).map
    (fun i => mem.read8 (addr + UInt64.ofNat i))

private def readStringVectorMem (mem : Memory) (vecAddr : UInt64) : List String :=
  if vecAddr == 0 then []
  else Id.run do
    let mut out : List String := []
    for i in [:128] do
      let ptr := mem.read64 (vecAddr + UInt64.ofNat (i * 8))
      if ptr == 0 then
        return out
      match readCStringMem mem ptr with
      | some s => out := out ++ [s]
      | none => return out
    return out

private def loadExecImage (cwd : String) (path : String) (argv : List String) :
    Nat → IO (Except UInt64 (Arm64User.Elf.Image × List String))
  | 0 => pure (.error eloop)
  | fuel + 1 => do
      let resolved := resolvePathWithCwd cwd path
      let data? ← try
          let data ← IO.FS.readBinFile resolved
          pure (some data)
        catch _ =>
          pure none
      match data? with
      | none => pure (.error enoent)
      | some data =>
          match parseShebangBytes data with
          | some (interp, optArg) =>
              let argv' := shebangArgv interp optArg path argv
              loadExecImage cwd interp argv' fuel
          | none =>
              match Arm64User.Elf.load data with
              | .ok img => pure (.ok (img, argv))
              | .error _ => pure (.error enoexec)

private def writeRestorerStub (mem : Memory) (restorerAddr : UInt64) : Memory :=
  let m := mem.write32 restorerAddr (encode (.movz (x 8) 139 0))
  m.write32 (restorerAddr + 4) (encode (.svc 0))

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
  filePath : Option String := none
  fileOffset : Nat := 0
  fileLen : Nat := 0
  shared : Bool := false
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

private def imageRegions (img : Arm64User.Elf.Image) (restorerAddr : UInt64) : List MemRegion :=
  img.segments.map (fun seg =>
    let pageStart := seg.vaddr &&& ~~~(0xFFF : UInt64)
    let pageEnd := (seg.vaddr + seg.memsz + 0xFFF) &&& ~~~(0xFFF : UInt64)
    let size := if pageEnd >= pageStart then pageEnd - pageStart else 0
    { start := pageStart, size := size, flags := seg.flags }) ++
  [ { start := img.sp - (0x800000 : UInt64), size := 0x810000,
      flags := pfReadBit ||| pfWriteBit },
    { start := restorerAddr &&& ~~~(0xFFF : UInt64), size := 0x1000,
      flags := pfReadBit ||| pfExecBit } ]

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

private def sveFirstActiveLane (pred : PReg) (elemBytes lanes : Nat) : Option Nat :=
  let rec go : Nat → Nat → Option Nat
    | 0, _ => none
    | fuel + 1, i =>
        if svePredLane pred elemBytes i then some i else go fuel (i + 1)
  go lanes 0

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
      | .ldp64 _ _ _ rn imm7 =>
          faultCheck regions (st.getReg rn true + UInt64.ofInt (sextBits imm7 7 * 8)) 16 false
      | .stp64 _ _ _ rn imm7 =>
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
      | .vFp (.misc (.sveFaultLoad nonFault _ srcBits bits pg _ rn isReg rm _)) =>
          if nonFault then none
          else
            let shift := if srcBits == 8 then 0 else if srcBits == 16 then 1
              else if srcBits == 32 then 2 else 3
            let base := st.getReg rn true +
              (if isReg then lsl64 (st.getReg rm) shift else 0)
            let pred := st.sve.getP pg.toNat
            let lanes := st.sve.vl / bits.toNat
            match sveFirstActiveLane pred (bits.toNat / 8) lanes with
            | none => none
            | some i =>
                let srcBytes := srcBits.toNat / 8
                faultCheck regions (base + UInt64.ofNat (i * srcBytes)) srcBytes false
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

private structure Wait4Request where
  filterPid : UInt64 := 0
  callerPgid : UInt64 := 0
  statusAddr : UInt64 := 0
  rusage : UInt64 := 0
deriving Inhabited

private structure WaitidRequest where
  idtype : UInt64 := 0
  selectId : UInt64 := 0
  infop : UInt64 := 0
  options : UInt64 := 0
  rusage : UInt64 := 0
deriving Inhabited

private structure PipeReadRequest where
  pipeId : UInt64 := 0
  entries : Array (UInt64 × Nat) := #[]
  total : Nat := 0
deriving Inhabited

private structure RunnerThread where
  cpu : State := {}
  tid : UInt64 := 1
  pid : UInt64 := 1
  clearTid : Option UInt64 := none
  robustListHead : UInt64 := 0
  robustListLen : UInt64 := 0
  rseqArea : UInt64 := 0
  rseqLen : UInt64 := 0
  rseqSig : UInt64 := 0
  tpidrEl0 : UInt64 := 0
  tpidr2El0 : UInt64 := 0
  scxtnumEl0 : UInt64 := 0
  pdeathsig : UInt64 := 0
  dumpable : UInt64 := prctlDefaultDumpable
  noNewPrivs : UInt64 := 0
  comm : List UInt8 := taskCommEncoding prctlDefaultComm
  waitingFutex : Option (UInt64 × UInt64) := none
  waitingWait4 : Option Wait4Request := none
  waitingWaitid : Option WaitidRequest := none
  waitingPipeRead : Option PipeReadRequest := none
  restartPc : Option UInt64 := none
  altStack : SigAltStack := {}
  signals : SignalState := {}
  sigMeta : List (Nat × SigInfo) := []
  sigQueue : List (Nat × SigInfo) := []
  exited : Bool := false
deriving Inhabited

private structure RunnerLandlockRuleset where
  handledFs : UInt64 := 0
  handledNet : UInt64 := 0
  rules : List (String × UInt64) := []
  restricted : Bool := false
deriving Inhabited

private structure RunnerIoUring where
  entries : Nat := 0
  cqEntries : Nat := 0
  flags : UInt64 := 0
  enabled : Bool := true
  submitCount : Nat := 0
  registeredFiles : Nat := 0
  registeredBuffers : Nat := 0
  eventfdFd : UInt64 := 0
deriving Inhabited

private structure RunnerFsContext where
  fsType : String := ""
  pickedPath : String := ""
  optionCount : Nat := 0
  created : Bool := false
  reconfigured : Bool := false
deriving Inhabited

private structure RunnerMountState where
  sourcePath : String := ""
  fsType : String := ""
  clone : Bool := false
  mountAttr : UInt64 := 0
  propagation : UInt64 := 0
  attached : Bool := false
  attachedPath : String := ""
  contextId : UInt64 := 0
deriving Inhabited

private structure RunnerProcess where
  pid : UInt64 := 1
  parentPid : UInt64 := 0
  pgid : UInt64 := 1
  sid : UInt64 := 1
  vmId : UInt64 := 0
  mem : Memory := fun _ => 0
  regions : List MemRegion := []
  brk : UInt64 := 0x10000000
  mmapNext : UInt64 := 0x20000000
  handlers : List (Nat × SignalAction) := []
  groupPending : UInt64 := 0
  groupMeta : List (Nat × SigInfo) := []
  groupQueue : List (Nat × SigInfo) := []
  cwd : String := ""
  rlimits : List (UInt64 × Rlimit) := defaultRlimits
  itimers : ItimerTable := defaultItimers
  posixTimers : List (UInt64 × PosixTimerState) := []
  nextPosixTimerId : UInt64 := 1
  umask : UInt64 := umaskDefault
  uid : UInt64 := 0
  euid : UInt64 := 0
  suid : UInt64 := 0
  fsuid : UInt64 := 0
  cpuAffinity : UInt64 := affinityActiveMask
  nice : Int := 0
  schedPolicy : UInt64 := schedOther
  schedPriority : UInt64 := 0
  gid : UInt64 := 0
  egid : UInt64 := 0
  sgid : UInt64 := 0
  fsgid : UInt64 := 0
  groups : List UInt64 := []
  membarrierRegs : UInt64 := 0
  fds : FdTable := defaultFdTable
  landlockDomains : UInt64 := 0
  lsmAttrSet : UInt64 := 0
  lsmCtxId : UInt64 := 0
  lsmCtxLen : UInt64 := 0
  memReleased : Bool := false
  mempolicyStart : UInt64 := 0
  mempolicyLen : UInt64 := 0
  mempolicyHomeNode : UInt64 := 0
  mempolicyMode : UInt64 := 0
  mempolicyNodes : UInt64 := 0
  mbindStart : UInt64 := 0
  mbindLen : UInt64 := 0
  mbindMode : UInt64 := 0
  mbindNodes : UInt64 := 0
  mbindFlags : UInt64 := 0
  ioPriority : UInt64 := Linux.ioprioDefault
  capEffective : UInt64 := Linux.capabilityFullMask
  capPermitted : UInt64 := Linux.capabilityFullMask
  capInheritable : UInt64 := 0
  personality : UInt64 := 0
  nsMask : UInt64 := 0
  pkeyMask : UInt64 := 0
  seccompMode : UInt64 := 0
  seccompFlags : UInt64 := 0
  migrateOldMask : UInt64 := 0
  migrateNewMask : UInt64 := 0
  migrateMaxNode : UInt64 := 0
  timexModes : UInt64 := 0
  timexOffset : UInt64 := 0
  timexStatus : UInt64 := 0
  keys : List KeyRecord := []
  nextKeyId : UInt64 := 1
  handles : List (UInt64 × String) := []
  nextHandleId : UInt64 := 1
  chrootPath : String := ""
  ptraceTracer : UInt64 := 0
  syslogData : List UInt8 := Linux.syslogDefaultMessage.toUTF8.toList
  consoleLevel : UInt64 := 7
  quotaEnabled : Bool := false
  quotaId : UInt64 := 0
  kexecLoaded : Bool := false
  kexecFileLoaded : Bool := false
  modules : List (String × UInt64) := []
  nextModuleId : UInt64 := 1
  msgQueues : List MsgQueue := []
  nextMsgId : UInt64 := 1
  semSets : List SemSet := []
  nextSemId : UInt64 := 1
  shmSegs : List ShmSeg := []
  nextShmId : UInt64 := 1
  shmAttaches : List (UInt64 × UInt64 × UInt64) := []
  mqQueues : List MqQueue := []
  nextMqId : UInt64 := 1
  fanotifyInstances : List (UInt64 × UInt64 × UInt64) := []
  nextFanotifyId : UInt64 := 1
  userfaultfds : List (UInt64 × UInt64) := []
  nextUffdId : UInt64 := 1
  bpfMaps : List BpfMapState := []
  bpfProgs : List BpfProgState := []
  nextBpfId : UInt64 := 1
  perfEvents : List PerfEventState := []
  nextPerfId : UInt64 := 1
  exitCode : Option UInt32 := none
deriving Inhabited

private def timevalToNsR (sec usec : UInt64) : Option UInt64 :=
  if usec >= microsPerSec then none
  else
    let sub := usec * 1000
    if sec > (0xFFFFFFFFFFFFFFFF - sub) / nanosPerSec then none
    else some (sec * nanosPerSec + sub)

private def writeItimervalR (mem : Memory) (addr intervalNs valueNs : UInt64) : Memory :=
  let m := mem.write64 addr (intervalNs / nanosPerSec)
  let m := m.write64 (addr + 8) ((intervalNs % nanosPerSec) / 1000)
  let m := m.write64 (addr + 16) (valueNs / nanosPerSec)
  m.write64 (addr + 24) ((valueNs % nanosPerSec) / 1000)

private def itimerStateR (p : RunnerProcess) (which : UInt64) : ItimerState :=
  match p.itimers.find? (fun e => e.1 == which) with
  | some e => e.2
  | none => {}

private def itimerRemainingR (st : ItimerState) (now : UInt64) : UInt64 :=
  match st.nextExpiry with
  | some d => if d > now then d - now else 0
  | none => 0

private def tickItimerStateR (st : ItimerState) (target : UInt64) : ItimerState × Bool :=
  match st.nextExpiry with
  | none => (st, false)
  | some d =>
      if target < d then (st, false)
      else if st.intervalNs == 0 then
        ({ st with nextExpiry := none }, true)
      else
        let count := (target - d) / st.intervalNs + 1
        let prod := count * st.intervalNs
        let next? : Option UInt64 :=
          if count != 0 && prod / count != st.intervalNs then none
          else
            let nd := d + prod
            if nd < d then none else some nd
        ({ st with nextExpiry := next? }, true)

private def tickItimersR (target : UInt64) (pending : UInt64) :
    List (UInt64 × ItimerState) → List (UInt64 × ItimerState) × UInt64
  | [] => ([], pending)
  | (which, st) :: rest =>
      let (st', fired) := tickItimerStateR st target
      let (rest', pending') := tickItimersR target pending rest
      let pending'' := if fired then pending' ||| sigBit (itimerSignal which) else pending'
      ((which, st') :: rest', pending'')

private def tickPosixTimerStateR (realBase target : UInt64) (st : PosixTimerState) :
    PosixTimerState × Bool :=
  let now := clockNowNsWith realBase st.clockId target
  match st.nextExpiry with
  | none => (st, false)
  | some d =>
      if now < d then (st, false)
      else if st.intervalNs == 0 then
        ({ st with nextExpiry := none }, true)
      else
        let count := (now - d) / st.intervalNs + 1
        let prod := count * st.intervalNs
        let next? : Option UInt64 :=
          if count != 0 && prod / count != st.intervalNs then none
          else
            let nd := d + prod
            if nd < d then none else some nd
        ({ st with nextExpiry := next?, overrun := st.overrun + (count - 1) }, true)

private def tickPosixTimersR (realBase target : UInt64) (pending : UInt64) :
    List (UInt64 × PosixTimerState) → List (UInt64 × PosixTimerState) × UInt64
  | [] => ([], pending)
  | (id, st) :: rest =>
      let (st', fired) := tickPosixTimerStateR realBase target st
      let (rest', pending') := tickPosixTimersR realBase target pending rest
      let pending'' :=
        if fired && st'.notify != sigevNone && st'.signo > 0 && st'.signo < 64 then
          pending' ||| sigBit st'.signo
        else pending'
      ((id, st') :: rest', pending'')

private def posixTimerRemainingR (st : PosixTimerState) (now : UInt64) : UInt64 :=
  match st.nextExpiry with
  | some d => if d > now then d - now else 0
  | none => 0

/-- Advance runner virtual time and fire due process interval timers into the
    process-directed pending signal set. -/
private def advanceRunnerVirtual (proc : RunnerProcess) (realBase now target : UInt64) :
    RunnerProcess × UInt64 :=
  let target := if target < now then now else target
  let (its, fired) := tickItimersR target 0 proc.itimers
  let (pts, ptFired) := tickPosixTimersR realBase target 0 proc.posixTimers
  ({ proc with itimers := its, posixTimers := pts, groupPending := proc.groupPending ||| fired ||| ptFired }, target)

private def consumeTimedWaitR (proc : RunnerProcess) (signals : SignalState)
    (mem : Memory) (setMask infoPtr : UInt64) :
    Option (RunnerProcess × SignalState × Memory × UInt64) :=
  let due := (signals.pending ||| proc.groupPending) &&& setMask
  if due == 0 then none
  else
    let probe : SignalState := { pending := due, blocked := 0 }
    match probe.nextDeliverable? with
    | none => none
    | some signo =>
        let mem' :=
          if infoPtr != 0 then
            let m := clearSiginfo mem infoPtr
            m.write32 infoPtr (UInt32.ofNat signo)
          else mem
        let sigs' := { signals with pending := signals.pending &&& ~~~sigBit signo }
        let proc' := { proc with groupPending := proc.groupPending &&& ~~~sigBit signo }
        some (proc', sigs', mem', signo.toUInt64)

private def earliestItimerDeadlineR (proc : RunnerProcess) (now : UInt64) : Option UInt64 :=
  let rec go (best : Option UInt64) : List (UInt64 × ItimerState) → Option UInt64
    | [] => best
    | (_, st) :: rest =>
        match st.nextExpiry with
        | some d =>
            if d > now then
              let best' := match best with
                | none => some d
                | some b => if d < b then some d else some b
              go best' rest
            else go best rest
        | none => go best rest
  go none proc.itimers

private def findProcessIndex? (ps : Array RunnerProcess) (pid : UInt64) : Option Nat :=
  Id.run do
    let mut res : Option Nat := none
    for i in [:ps.size] do
      if res.isNone && ps[i]!.pid == pid then
        res := some i
    return res

private def findProcess? (ps : Array RunnerProcess) (pid : UInt64) : Option RunnerProcess :=
  (findProcessIndex? ps pid).map (fun i => ps[i]!)

private def updateProcess (ps : Array RunnerProcess) (p : RunnerProcess) : Array RunnerProcess :=
  match findProcessIndex? ps p.pid with
  | some i => ps.set! i p
  | none => ps

/-- Persist VM state for a process and mirror shared CLONE_VM address-space
    fields (memory, regions, brk, mmapNext) to every process sharing `vmId`. -/
private def propagateVm (ps : Array RunnerProcess) (p : RunnerProcess) : Array RunnerProcess :=
  let ps' := updateProcess ps p
  if p.vmId == 0 then ps'
  else
    ps'.map (fun q =>
      if q.pid != p.pid && q.vmId == p.vmId then
        { q with mem := p.mem, regions := p.regions, brk := p.brk,
                 mmapNext := p.mmapNext }
      else q)

private def waitStatusWord (code : UInt32) : UInt32 :=
  (waitStatusOfExit code.toUInt64).toUInt32

private def zeroMemWords (m : Memory) (addr : UInt64) : Nat → Memory
  | 0 => m
  | n + 1 => zeroMemWords (m.write64 addr 0) (addr + 8) n

private def writeWaitResult (mem : Memory) (req : Wait4Request) (code : UInt32) : Memory :=
  let mem := if req.statusAddr != 0 then mem.write32 req.statusAddr (waitStatusWord code) else mem
  if req.rusage != 0 then zeroMemWords mem req.rusage 18 else mem

private def writeWaitidResult (mem : Memory) (req : WaitidRequest) (childPid : UInt64)
    (code : UInt32) : Memory :=
  let mem := writeChildExitSiginfo mem req.infop childPid code.toUInt64
  if req.rusage != 0 then zeroMemWords mem req.rusage 18 else mem

private def runnerWaitPidMatches (callerPgid filterPid childPid childPgid : UInt64) : Bool :=
  if filterPid == 0 then
    childPgid == callerPgid
  else if filterPid == 0xFFFFFFFFFFFFFFFF then
    true
  else if filterPid >= 0x8000000000000000 then
    childPgid == (0 - filterPid)
  else
    filterPid == childPid

private def findExitedChildIndex? (ps : Array RunnerProcess) (parentPid callerPgid filterPid : UInt64) :
    Option Nat :=
  Id.run do
    let mut res : Option Nat := none
    for i in [:ps.size] do
      let p := ps[i]!
      if res.isNone && p.parentPid == parentPid &&
          runnerWaitPidMatches callerPgid filterPid p.pid p.pgid &&
          p.exitCode.isSome then
        res := some i
    return res

private def hasMatchingChild (ps : Array RunnerProcess) (parentPid callerPgid filterPid : UInt64) : Bool :=
  ps.any (fun p => p.parentPid == parentPid &&
    runnerWaitPidMatches callerPgid filterPid p.pid p.pgid)

private def wakeWait4ForExit (ps0 : Array RunnerProcess) (ts0 : Array RunnerThread)
    (parentPid childPid : UInt64) : Array RunnerProcess × Array RunnerThread :=
  Id.run do
    let mut ps := ps0
    let mut ts := ts0
    let mut woken := false
    for j in [:ts.size] do
      let t := ts[j]!
      if !woken && t.pid == parentPid then
        match t.waitingWait4 with
        | some req =>
            match findProcessIndex? ps childPid with
            | some ci =>
                let child := ps[ci]!
                if runnerWaitPidMatches req.callerPgid req.filterPid childPid child.pgid then
                  match child.exitCode with
                  | some code =>
                      match findProcessIndex? ps parentPid with
                      | some pi =>
                          let parent := ps[pi]!
                          let mem' := writeWaitResult parent.mem req code
                          let parent' := { parent with mem := mem' }
                          let psRemoved := ps.filter (fun p => p.pid != childPid)
                          ps := propagateVm psRemoved parent'
                          let cpu' := t.cpu.setReg (x 0) childPid
                          ts := ts.set! j { t with waitingWait4 := none, cpu := cpu', restartPc := none }
                          woken := true
                      | none => pure ()
                  | none => pure ()
                else pure ()
            | none => pure ()
        | none => pure ()
    return (ps, ts)

private def findExitedWaitidChildIndex? (ps : Array RunnerProcess) (parentPid idtype selectId : UInt64) :
    Option Nat :=
  Id.run do
    let mut res : Option Nat := none
    for i in [:ps.size] do
      let p := ps[i]!
      if res.isNone && p.parentPid == parentPid &&
          waitidMatches idtype selectId p.pid p.pgid && p.exitCode.isSome then
        res := some i
    return res

private def hasMatchingWaitidChild (ps : Array RunnerProcess) (parentPid idtype selectId : UInt64) : Bool :=
  ps.any (fun p => p.parentPid == parentPid && waitidMatches idtype selectId p.pid p.pgid)

private def wakeWaitidForExit (ps0 : Array RunnerProcess) (ts0 : Array RunnerThread)
    (parentPid childPid : UInt64) : Array RunnerProcess × Array RunnerThread :=
  Id.run do
    let mut ps := ps0
    let mut ts := ts0
    let mut woken := false
    for j in [:ts.size] do
      let t := ts[j]!
      if !woken && t.pid == parentPid then
        match t.waitingWaitid with
        | some req =>
            match findProcessIndex? ps childPid with
            | some ci =>
                let child := ps[ci]!
                match child.exitCode with
                | some code =>
                    if waitidMatches req.idtype req.selectId child.pid child.pgid then
                      match findProcessIndex? ps parentPid with
                      | some pi =>
                          let parent := ps[pi]!
                          let mem' := writeWaitidResult parent.mem req childPid code
                          let parent' := { parent with mem := mem' }
                          let psBase :=
                            if (req.options &&& waitNowait) == 0 then
                              ps.filter (fun p => p.pid != childPid)
                            else ps
                          ps := propagateVm psBase parent'
                          let cpu' := t.cpu.setReg (x 0) 0
                          ts := ts.set! j { t with waitingWaitid := none, cpu := cpu', restartPc := none }
                          woken := true
                      | none => pure ()
                    else pure ()
                | none => pure ()
            | none => pure ()
        | none => pure ()
    return (ps, ts)

private def wakeWaitersForExit (ps0 : Array RunnerProcess) (ts0 : Array RunnerThread)
    (parentPid childPid : UInt64) : Array RunnerProcess × Array RunnerThread :=
  let (ps1, ts1) := wakeWait4ForExit ps0 ts0 parentPid childPid
  wakeWaitidForExit ps1 ts1 parentPid childPid

private def pipeLookup? (pipes : Array (UInt64 × Array UInt8)) (pipeId : UInt64) :
    Option (Array UInt8) :=
  Id.run do
    for e in pipes do
      if e.1 == pipeId then return some e.2
    return none

private def pipeSet (pipes : Array (UInt64 × Array UInt8)) (pipeId : UInt64)
    (buf : Array UInt8) : Array (UInt64 × Array UInt8) :=
  Id.run do
    let mut out := pipes
    for i in [:out.size] do
      if out[i]!.1 == pipeId then out := out.set! i (pipeId, buf)
    return out

private def pipeHasReader (ps : Array RunnerProcess) (pipeId : UInt64) : Bool :=
  ps.any (fun p => p.fds.any (fun fd =>
    match fd.2.kind with
    | .pipeRead id => id == pipeId
    | _ => false))

private def pipeHasWriter (ps : Array RunnerProcess) (pipeId : UInt64) : Bool :=
  ps.any (fun p => p.fds.any (fun fd =>
    match fd.2.kind with
    | .pipeWrite id => id == pipeId
    | _ => false))

private def readMemBytes (mem : Memory) (addr : UInt64) (count : Nat) : Array UInt8 :=
  Id.run do
    let mut arr : Array UInt8 := Array.mkEmpty count
    for i in [:count] do
      arr := arr.push (mem.read8 (addr + UInt64.ofNat i))
    return arr

private def zeroRangeR (mem : Memory) (addr : UInt64) (count : Nat) : Memory :=
  if count == 0 then mem
  else
    let endAddr := addr + UInt64.ofNat count
    fun a => if a >= addr && a < endAddr then 0 else mem a

private def copyRangeR (src dst : Memory) (srcAddr dstAddr : UInt64) (count : Nat) : Memory :=
  if count == 0 then dst
  else
    let endAddr := dstAddr + UInt64.ofNat count
    fun a => if a >= dstAddr && a < endAddr then
      src (srcAddr + (a - dstAddr)) else dst a

private def parseIovecEntriesRaw (mem : Memory) (iov : UInt64) (iovcnt : Nat) :
    Option (Array (UInt64 × Nat) × Nat) :=
  if iovcnt > iovMaxCount.toNat then none
  else Id.run do
    let mut entries : Array (UInt64 × Nat) := #[]
    let mut total := 0
    for i in [:iovcnt] do
      let base := mem.read64 (iov + UInt64.ofNat (i * iovSizeBytes))
      let len := (mem.read64 (iov + UInt64.ofNat (i * iovSizeBytes + 8))).toNat
      entries := entries.push (base, len)
      total := total + len
    return some (entries, total)

private def parseIovecEntries (mem : Memory) (iov : UInt64) (iovcnt : Nat) :
    Option (Array (UInt64 × Nat) × Nat) :=
  if iovcnt > iovMaxCount.toNat then none
  else Id.run do
    let mut entries : Array (UInt64 × Nat) := #[]
    let mut total := 0
    for i in [:iovcnt] do
      let base := mem.read64 (iov + UInt64.ofNat (i * iovSizeBytes))
      let len := (mem.read64 (iov + UInt64.ofNat (i * iovSizeBytes + 8))).toNat
      if total + len > 16_777_216 then return none
      entries := entries.push (base, len)
      total := total + len
    return some (entries, total)

private def gatherIovecBytes (mem : Memory) (entries : Array (UInt64 × Nat)) : Array UInt8 :=
  Id.run do
    let mut bytes : Array UInt8 := #[]
    for e in entries do
      for j in [:e.2] do
        bytes := bytes.push (mem.read8 (e.1 + UInt64.ofNat j))
    return bytes

private def byteArrayToU8Array (bytes : ByteArray) : Array UInt8 :=
  Id.run do
    let mut arr : Array UInt8 := Array.mkEmpty bytes.size
    for i in [:bytes.size] do
      arr := arr.push (bytes.get! i)
    return arr

private def fsFind? (fs : Array (String × Array UInt8)) (path : String) :
    Option (Array UInt8) :=
  Id.run do
    for e in fs do
      if e.1 == path then return some e.2
    return none

private def fsSet (fs : Array (String × Array UInt8)) (path : String)
    (content : Array UInt8) : Array (String × Array UInt8) :=
  let rest := fs.filter (fun e => e.1 != path)
  rest.push (path, content)

private def ensureFsFile (fs : Array (String × Array UInt8)) (path : String) :
    IO (Array (String × Array UInt8) × Option (Array UInt8)) := do
  match fsFind? fs path with
  | some content => pure (fs, some content)
  | none =>
      try
        let data ← IO.FS.readBinFile path
        let arr := byteArrayToU8Array data
        pure (fs.push (path, arr), some arr)
      catch _ =>
        pure (fs, none)

private def openFileLookup? (ofs : Array (UInt64 × FileDesc)) (fileId : UInt64) :
    Option FileDesc :=
  Id.run do
    for e in ofs do
      if e.1 == fileId then return some e.2
    return none

private def openFileSet (ofs : Array (UInt64 × FileDesc)) (fileId : UInt64)
    (desc : FileDesc) : Array (UInt64 × FileDesc) :=
  Id.run do
    let mut out := ofs
    for i in [:out.size] do
      if out[i]!.1 == fileId then out := out.set! i (fileId, desc)
    return out

private def landlockRulesetFind? (rs : Array (UInt64 × RunnerLandlockRuleset))
    (id : UInt64) : Option RunnerLandlockRuleset :=
  Id.run do
    for e in rs do
      if e.1 == id then return some e.2
    return none

private def landlockRulesetSet (rs : Array (UInt64 × RunnerLandlockRuleset))
    (id : UInt64) (state : RunnerLandlockRuleset) : Array (UInt64 × RunnerLandlockRuleset) :=
  Id.run do
    let mut out := rs
    for i in [:out.size] do
      if out[i]!.1 == id then out := out.set! i (id, state)
    return out


private def ioUringLookup? (rings : Array (UInt64 × RunnerIoUring))
    (id : UInt64) : Option RunnerIoUring :=
  Id.run do
    for e in rings do
      if e.1 == id then return some e.2
    return none

private def ioUringSet (rings : Array (UInt64 × RunnerIoUring))
    (id : UInt64) (state : RunnerIoUring) : Array (UInt64 × RunnerIoUring) :=
  Id.run do
    let mut out := rings
    for i in [:out.size] do
      if out[i]!.1 == id then out := out.set! i (id, state)
    return out

private def fsContextLookup? (cs : Array (UInt64 × RunnerFsContext))
    (id : UInt64) : Option RunnerFsContext :=
  Id.run do
    for e in cs do
      if e.1 == id then return some e.2
    return none

private def fsContextSet (cs : Array (UInt64 × RunnerFsContext))
    (id : UInt64) (state : RunnerFsContext) : Array (UInt64 × RunnerFsContext) :=
  Id.run do
    let mut out := cs
    for i in [:out.size] do
      if out[i]!.1 == id then out := out.set! i (id, state)
    return out

private def fsContextBumpOption (cs : Array (UInt64 × RunnerFsContext))
    (id : UInt64) (c : RunnerFsContext) : Array (UInt64 × RunnerFsContext) :=
  fsContextSet cs id { c with optionCount := c.optionCount + 1 }

private def mountLookup? (ms : Array (UInt64 × RunnerMountState))
    (id : UInt64) : Option RunnerMountState :=
  Id.run do
    for e in ms do
      if e.1 == id then return some e.2
    return none

private def mountSet (ms : Array (UInt64 × RunnerMountState))
    (id : UInt64) (state : RunnerMountState) : Array (UInt64 × RunnerMountState) :=
  Id.run do
    let mut out := ms
    for i in [:out.size] do
      if out[i]!.1 == id then out := out.set! i (id, state)
    return out

private def mountFindAttached? (ms : Array (UInt64 × RunnerMountState))
    (path : String) : Option (UInt64 × RunnerMountState) :=
  Id.run do
    for e in ms do
      if e.2.attached && e.2.attachedPath == path then return some e
    return none

private def mountAttrValidR (v : UInt64) : Bool :=
  if (v &&& ~~~Linux.mountAttrSupportedMask) != 0 then false
  else
    let atime := v &&& Linux.mountAttrAtimeMask
    atime == 0 || atime == Linux.mountAttrNoatime || atime == Linux.mountAttrStrictatime

private def mountPropagationValidR (v : UInt64) : Bool :=
  v == 0 || v == Linux.msUnbindable || v == Linux.msPrivate ||
    v == Linux.msSlave || v == Linux.msShared

private def dirfdBasePathR (proc : RunnerProcess)
    (openFiles : Array (UInt64 × FileDesc))
    (mounts : Array (UInt64 × RunnerMountState))
    (dirfd : UInt64) : Except UInt64 String :=
  if dirfd == Linux.atFdcwd then .ok proc.cwd
  else
    match proc.fds.lookup dirfd with
    | none => .error Linux.ebadf
    | some entry =>
        match entry.kind with
        | .file fileId =>
            match openFileLookup? openFiles fileId with
            | none => .error Linux.ebadf
            | some desc =>
                if desc.isDir then .ok desc.path else .error Linux.enotdir
        | .mount mountId =>
            match mountLookup? mounts mountId with
            | none => .error Linux.ebadf
            | some m =>
                if m.sourcePath != "" then .ok m.sourcePath
                else if m.attachedPath != "" then .ok m.attachedPath
                else .error Linux.enoent
        | _ => .error Linux.enotdir

private def resolvePathAtR (proc : RunnerProcess)
    (openFiles : Array (UInt64 × FileDesc))
    (mounts : Array (UInt64 × RunnerMountState))
    (symlinks : Array (String × String))
    (dirfd : UInt64) (raw : String) : Except UInt64 String :=
  if raw.startsWith "/" || dirfd == Linux.atFdcwd then
    .ok (normalizePath (resolveSymlinkPath symlinks.toList (resolvePathWithCwd proc.cwd raw)))
  else
    match dirfdBasePathR proc openFiles mounts dirfd with
    | .error e => .error e
    | .ok base => .ok (normalizePath (resolveSymlinkPath symlinks.toList (resolvePathWithCwd base raw)))

private def emptyPathFromFdR (proc : RunnerProcess)
    (openFiles : Array (UInt64 × FileDesc))
    (mounts : Array (UInt64 × RunnerMountState))
    (dirfd : UInt64) : Except UInt64 String :=
  if dirfd == Linux.atFdcwd then .error Linux.eacces
  else
    match proc.fds.lookup dirfd with
    | none => .error Linux.ebadf
    | some entry =>
        match entry.kind with
        | .file fileId =>
            match openFileLookup? openFiles fileId with
            | none => .error Linux.ebadf
            | some desc => .ok desc.path
        | .mount mountId =>
            match mountLookup? mounts mountId with
            | none => .error Linux.ebadf
            | some m =>
                if m.attachedPath != "" then .ok m.attachedPath
                else if m.sourcePath != "" then .ok m.sourcePath
                else .error Linux.enoent
        | _ => .error Linux.eacces

private abbrev XattrTable := List (String × List (String × List UInt8))

private def xattrAttrsOfR (xs : XattrTable) (path : String) : List (String × List UInt8) :=
  match xs.find? (fun e => e.1 == path) with
  | some e => e.2
  | none => []

private def xattrGetValueR? (xs : XattrTable) (path name : String) : Option (List UInt8) :=
  (xattrAttrsOfR xs path).find? (fun e => e.1 == name) |>.map (·.2)

private def xattrNameValidR (name : String) : Bool :=
  name != "" && name.toUTF8.toList.length <= Linux.xattrNameMaxLen

private def xattrReadValueR (mem : Memory) (valuePtr size : UInt64) : List UInt8 :=
  if size == 0 then [] else
    (List.range size.toNat).map (fun i => mem.read8 (valuePtr + UInt64.ofNat i))

private def xattrSetR (xs : XattrTable) (path name : String) (value : List UInt8)
    (flags : UInt64) : XattrTable × UInt64 :=
  let attrs := xattrAttrsOfR xs path
  let present := (attrs.find? (fun e => e.1 == name)).isSome
  if (flags &&& ~~~Linux.xattrSupportedFlagsMask) != 0 then (xs, errnoValue einval)
  else if flags == Linux.xattrCreate && present then (xs, errnoValue eexist)
  else if flags == Linux.xattrReplace && !present then (xs, errnoValue enodata)
  else
    let attrs' := (attrs.filter (fun e => e.1 != name)) ++ [(name, value)]
    let xs' := (xs.filter (fun e => e.1 != path)) ++ [(path, attrs')]
    (xs', 0)

private def xattrRemoveR (xs : XattrTable) (path name : String) : XattrTable × UInt64 :=
  let attrs := xattrAttrsOfR xs path
  if (attrs.find? (fun e => e.1 == name)).isNone then (xs, errnoValue enodata)
  else
    let attrs' := attrs.filter (fun e => e.1 != name)
    let xs' :=
      if attrs'.isEmpty then xs.filter (fun e => e.1 != path)
      else (xs.filter (fun e => e.1 != path)) ++ [(path, attrs')]
    (xs', 0)

private def xattrGetR (xs : XattrTable) (mem : Memory) (path name : String)
    (valuePtr size : UInt64) : Memory × UInt64 :=
  match xattrGetValueR? xs path name with
  | none => (mem, errnoValue enodata)
  | some bytes =>
      if size == 0 then (mem, UInt64.ofNat bytes.length)
      else if valuePtr == 0 then (mem, errnoValue efault)
      else if size.toNat < bytes.length then (mem, errnoValue erange)
      else (fdWriteBytesAt mem valuePtr bytes, UInt64.ofNat bytes.length)

private def xattrListR (xs : XattrTable) (mem : Memory) (path : String)
    (listPtr size : UInt64) : Memory × UInt64 :=
  let names := (xattrAttrsOfR xs path).map (·.1)
  let bytes := names.foldl (fun acc n => acc ++ n.toUTF8.toList ++ [0]) []
  if size == 0 then (mem, UInt64.ofNat bytes.length)
  else if listPtr == 0 then (mem, errnoValue efault)
  else if size.toNat < bytes.length then (mem, errnoValue erange)
  else (fdWriteBytesAt mem listPtr bytes, UInt64.ofNat bytes.length)

private def runnerFileName? (proc : RunnerProcess) (openFiles : Array (UInt64 × FileDesc))
    (fd : UInt64) : Option String :=
  match proc.fds.lookup fd with
  | none => none
  | some entry =>
      match entry.kind with
      | .file fileId => (openFileLookup? openFiles fileId).map (fun d => d.path)
      | _ => none

private def arrayWriteAt (content : Array UInt8) (off : Nat) (data : Array UInt8) :
    Array UInt8 :=
  Id.run do
    let mut c := content
    while c.size < off do
      c := c.push 0
    let mut out := c.extract 0 off
    out := out ++ data
    let tailStart := off + data.size
    if tailStart < c.size then
      out := out ++ c.extract tailStart c.size
    return out

private def writeRegionBack (mem : Memory) (fs : Array (String × Array UInt8))
    (r : MemRegion) (uStart uEnd : UInt64) : Array (String × Array UInt8) :=
  if !r.shared then fs else
    match r.filePath with
    | none => fs
    | some path =>
        let rStart := r.start
        let rEnd := rStart + r.size
        let oStart := if rStart > uStart then rStart else uStart
        let oEnd := if rEnd < uEnd then rEnd else uEnd
        if oStart >= oEnd then fs else
          let delta := (oStart - rStart).toNat
          let fileAvail := if delta >= r.fileLen then 0 else r.fileLen - delta
          let overlapAvail := (oEnd - oStart).toNat
          let avail := if overlapAvail > fileAvail then fileAvail else overlapAvail
          if avail == 0 then fs else
            match fsFind? fs path with
            | none => fs
            | some content =>
                let bytes := readMemBytes mem oStart avail
                fsSet fs path (arrayWriteAt content (r.fileOffset + delta) bytes)

private def flushSharedRegions (mem : Memory) (regions : List MemRegion)
    (fs : Array (String × Array UInt8)) (uStart uEnd : UInt64) :
    Array (String × Array UInt8) :=
  regions.foldl (fun fs (r : MemRegion) => writeRegionBack mem fs r uStart uEnd) fs

private def flushAllSharedRegions (mem : Memory) (regions : List MemRegion)
    (fs : Array (String × Array UInt8)) : Array (String × Array UInt8) :=
  regions.foldl (fun fs (r : MemRegion) =>
    writeRegionBack mem fs r r.start (r.start + r.size)) fs

private def flushSharedPathRegions (mem : Memory) (regions : List MemRegion)
    (fs : Array (String × Array UInt8)) (path : String) : Array (String × Array UInt8) :=
  regions.foldl (fun fs (r : MemRegion) =>
    if r.shared && r.filePath == some path then
      writeRegionBack mem fs r r.start (r.start + r.size)
    else fs) fs

private def unmapRegions (regions : List MemRegion) (uStart uEnd : UInt64) : List MemRegion :=
  regions.flatMap (fun (r : MemRegion) =>
    let rStart := r.start
    let rEnd := rStart + r.size
    if uEnd <= rStart || uStart >= rEnd then [r]
    else
      (if rStart < uStart then [{ r with size := uStart - rStart }] else []) ++
      (if uEnd < rEnd then
        [{ r with start := uEnd, size := rEnd - uEnd, fileOffset := r.fileOffset + (uEnd - rStart).toNat }]
       else []))

private def fallocateArray (content : Array UInt8) (mode offset len : UInt64) :
    Array UInt8 :=
  let start := offset.toNat
  let endPos := (offset + len).toNat
  let keepSize := (mode &&& Linux.fallocKeepSize) != 0
  let isPunch := (mode &&& Linux.fallocPunchHole) != 0
  let isZero := (mode &&& Linux.fallocZeroRange) != 0
  let zeroed :=
    if isPunch || isZero then
      let oEnd := min endPos content.size
      if start < oEnd then
        arrayWriteAt content start
          (List.replicate (oEnd - start) (0 : UInt8)).toArray
      else content
    else content
  if !keepSize && endPos > zeroed.size then
    zeroed ++ (List.replicate (endPos - zeroed.size) (0 : UInt8)).toArray
  else zeroed

private def truncateArray (content : Array UInt8) (newLen : Nat) : Array UInt8 :=
  if newLen < content.size then content.extract 0 newLen
  else content ++ (List.replicate (newLen - content.size) (0 : UInt8)).toArray

private def dirExistsR (dirs : Array String) (path : String) : Bool :=
  let p := stripTrailingSlash path
  p == "." || p == "/" || dirs.contains p

private def pathExistsForDir (fsFiles : Array (String × Array UInt8))
    (dirs : Array String) (symlinks : Array (String × String)) (path : String) : Bool :=
  (fsFind? fsFiles path).isSome || dirExistsR dirs path ||
    symlinks.any (fun e => e.1 == path)

private inductive FsKindR where
  | file | dir | symlink
deriving DecidableEq, Repr

private def pathKindR (fs : Array (String × Array UInt8)) (dirs : Array String)
    (symlinks : Array (String × String)) (path : String) : Option FsKindR :=
  if dirExistsR dirs path then some .dir
  else if symlinks.any (fun e => e.1 == path) then some .symlink
  else if (fsFind? fs path).isSome then some .file
  else none

private def dropPathPrefixR (path pfx : String) : String :=
  let bytes := path.toUTF8.toList.drop (pfx.toUTF8.toList.length)
  String.fromUTF8! (ByteArray.mk bytes.toArray)

private def renameRemapPathR (oldPath newPath path : String) : String :=
  if path == oldPath then newPath
  else if path.startsWith (oldPath ++ "/") then
    newPath ++ "/" ++ dropPathPrefixR path (oldPath ++ "/")
  else path

private def renameExchangeRemapPathR (a b path : String) : String :=
  if path == a then b
  else if path.startsWith (a ++ "/") then
    b ++ "/" ++ dropPathPrefixR path (a ++ "/")
  else if path == b then a
  else if path.startsWith (b ++ "/") then
    a ++ "/" ++ dropPathPrefixR path (b ++ "/")
  else path

private def dirPathNonEmptyR (fs : Array (String × Array UInt8)) (dirs : Array String)
    (symlinks : Array (String × String)) (path : String) : Bool :=
  let pfx := path ++ "/"
  fs.any (fun e => e.1.startsWith pfx) ||
    dirs.any (fun d => d != path && d.startsWith pfx) ||
    symlinks.any (fun e => e.1.startsWith pfx)

private def symlinkLookup? (symlinks : Array (String × String)) (path : String) :
    Option String :=
  Id.run do
    for e in symlinks do
      if e.1 == path then return some e.2
    return none

private def resolveSymlinkR (symlinks : Array (String × String)) (path : String) : String :=
  resolveSymlinkPath symlinks.toList path

private def resolvePathR (cwd : String) (symlinks : Array (String × String))
    (path : String) : String :=
  normalizePath (resolveSymlinkR symlinks (resolvePathWithCwd cwd path))

private def runnerExecveatRet? (proc : RunnerProcess)
    (openFiles : Array (UInt64 × FileDesc)) (symlinks : Array (String × String))
    (mem : Memory) (dirfd pathPtr argvPtr envpPtr flags : UInt64) :
    Except UInt64 (String × List String × List String) :=
  if (flags &&& ~~~execveatSupportedFlagsMask) != 0 then .error einval
  else if pathPtr == 0 then .error efault
  else
    match readCStringMem mem pathPtr with
    | none => .error efault
    | some raw =>
        let argv := readStringVectorMem mem argvPtr
        let envp := readStringVectorMem mem envpPtr
        if raw == "" then
          if (flags &&& atEmptyPath) == 0 then .error enoent
          else if dirfd == atFdcwd then .error eacces
          else
            match proc.fds.lookup dirfd with
            | none => .error ebadf
            | some entry =>
                match entry.kind with
                | .file fileId =>
                    match openFileLookup? openFiles fileId with
                    | none => .error ebadf
                    | some desc =>
                        if desc.isDir then .error eacces
                        else .ok (desc.path, argv, envp)
                | _ => .error eacces
        else
          let baseRes : Except UInt64 String :=
            if raw.startsWith "/" || dirfd == atFdcwd then .ok proc.cwd
            else
              match proc.fds.lookup dirfd with
              | none => .error ebadf
              | some entry =>
                  match entry.kind with
                  | .file fileId =>
                      match openFileLookup? openFiles fileId with
                      | none => .error ebadf
                      | some desc => if desc.isDir then .ok desc.path else .error enotdir
                  | _ => .error enotdir
          match baseRes with
          | .error e => .error e
          | .ok base =>
              if (flags &&& atSymlinkNofollow) != 0 &&
                  symlinks.any (fun e => e.1 == stripTrailingSlash (resolvePathWithCwd base raw)) then
                .error eloop
              else
                let resolved := resolvePathR base symlinks raw
                .ok (resolved, argv, envp)

private def fsModeFind? (modes : Array (String × UInt32)) (path : String) :
    Option UInt32 :=
  Id.run do
    for e in modes do
      if e.1 == path then return some e.2
    return none

private def fsModeSet (modes : Array (String × UInt32)) (path : String)
    (perms : UInt32) : Array (String × UInt32) :=
  (modes.filter (fun e => e.1 != path)).push (path, perms &&& statPermMask)

private def fsModeOf (modes : Array (String × UInt32)) (path : String)
    (isDir : Bool) : UInt32 :=
  match fsModeFind? modes path with
  | some p => p &&& statPermMask
  | none => if isDir then defaultDirPerm else defaultFilePerm

private def fsOwnerFind? (owners : Array (String × UInt64 × UInt64)) (path : String) :
    Option (UInt64 × UInt64) :=
  Id.run do
    for e in owners do
      if e.1 == path then return some (e.2.1, e.2.2)
    return none

private def fsOwnerSet (owners : Array (String × UInt64 × UInt64)) (path : String)
    (uid gid : UInt64) : Array (String × UInt64 × UInt64) :=
  (owners.filter (fun e => e.1 != path)).push (path, uid, gid)

private def fsOwnerOf (owners : Array (String × UInt64 × UInt64)) (path : String) :
    UInt64 × UInt64 :=
  match fsOwnerFind? owners path with
  | some o => o
  | none => (0, 0)

private def procPermAllowsModeR (proc : RunnerProcess)
    (owners : Array (String × UInt64 × UInt64)) (path : String) (perms want : UInt32) : Bool :=
  let (ou, og) := fsOwnerOf owners path
  dacPermAllows ou og perms proc.fsuid proc.fsgid proc.groups want

private def procPermAllowsAtR (proc : RunnerProcess) (modes : Array (String × UInt32))
    (owners : Array (String × UInt64 × UInt64)) (path : String) (isDir : Bool)
    (want : UInt32) : Bool :=
  procPermAllowsModeR proc owners path (fsModeOf modes path isDir) want

private def runnerDirfdBaseR (proc : RunnerProcess) (openFiles : Array (UInt64 × FileDesc))
    (dirfd : UInt64) : Except UInt64 String :=
  match proc.fds.lookup dirfd with
  | none => .error Linux.ebadf
  | some entry =>
      match entry.kind with
      | .file fileId =>
          match openFileLookup? openFiles fileId with
          | none => .error Linux.ebadf
          | some desc => if desc.isDir then .ok desc.path else .error Linux.enotdir
      | _ => .error Linux.enotdir

private def chownApplyR (proc : RunnerProcess)
    (owners : Array (String × UInt64 × UInt64)) (path : String)
    (uid gid : UInt64) : Array (String × UInt64 × UInt64) × UInt64 :=
  let (oldUid, oldGid) := fsOwnerOf owners path
  let newUid := if uid.toUInt32 == 0xFFFFFFFF then oldUid else uid.toUInt32.toUInt64
  let newGid := if gid.toUInt32 == 0xFFFFFFFF then oldGid else gid.toUInt32.toUInt64
  if proc.fsuid != 0 then
    if proc.fsuid != oldUid then (owners, errnoValue eperm)
    else if newUid != oldUid then (owners, errnoValue eperm)
    else if newGid != oldGid &&
        !(proc.fsgid == newGid || proc.groups.contains newGid) then
      (owners, errnoValue eperm)
    else (fsOwnerSet owners path newUid newGid, 0)
  else (fsOwnerSet owners path newUid newGid, 0)

private def eventFdLookup? (efds : Array (UInt64 × EventFdState)) (eventId : UInt64) :
    Option EventFdState :=
  Id.run do
    for e in efds do
      if e.1 == eventId then return some e.2
    return none

private def eventFdSet (efds : Array (UInt64 × EventFdState)) (eventId : UInt64)
    (state : EventFdState) : Array (UInt64 × EventFdState) :=
  Id.run do
    let mut out := efds
    for i in [:out.size] do
      if out[i]!.1 == eventId then out := out.set! i (eventId, state)
    return out

private def epollLookup? (eps : Array (UInt64 × EpollState)) (epollId : UInt64) :
    Option EpollState :=
  Id.run do
    for e in eps do
      if e.1 == epollId then return some e.2
    return none

private def epollSet (eps : Array (UInt64 × EpollState)) (epollId : UInt64)
    (state : EpollState) : Array (UInt64 × EpollState) :=
  Id.run do
    let mut out := eps
    for i in [:out.size] do
      if out[i]!.1 == epollId then out := out.set! i (epollId, state)
    return out

private def socketLookup? (socks : Array (UInt64 × SocketState)) (socketId : UInt64) :
    Option SocketState :=
  Id.run do
    for e in socks do
      if e.1 == socketId then return some e.2
    return none

private def socketSet (socks : Array (UInt64 × SocketState)) (socketId : UInt64)
    (state : SocketState) : Array (UInt64 × SocketState) :=
  Id.run do
    let mut out := socks
    for i in [:out.size] do
      if out[i]!.1 == socketId then out := out.set! i (socketId, state)
    return out

private def socketRefExistsR (ps : Array RunnerProcess) (socketId : UInt64) : Bool :=
  ps.any (fun p => p.fds.any (fun fd =>
    match fd.2.kind with
    | .socket id => id == socketId
    | _ => false))

private def parseSockaddrInR (mem : Memory) (addr : UInt64) (addrlen : UInt64) :
    Option UInt32 :=
  if addr == 0 || addrlen < 8 then none
  else
    let fam := (mem.read8 addr).toNat ||| ((mem.read8 (addr + 1)).toNat <<< 8)
    if fam != 2 then none
    else
      let hi := (mem.read8 (addr + 2)).toUInt32
      let lo := (mem.read8 (addr + 3)).toUInt32
      let port := (hi <<< 8) ||| lo
      let ip := mem.read32 (addr + 4)
      if ip != loopbackAddr && ip != 0 then none else some port

private def signalfdLookup? (sfds : Array (UInt64 × SignalFdState)) (signalFdId : UInt64) :
    Option SignalFdState :=
  Id.run do
    for e in sfds do
      if e.1 == signalFdId then return some e.2
    return none

private def signalfdSet (sfds : Array (UInt64 × SignalFdState)) (signalFdId : UInt64)
    (state : SignalFdState) : Array (UInt64 × SignalFdState) :=
  Id.run do
    let mut out := sfds
    for i in [:out.size] do
      if out[i]!.1 == signalFdId then out := out.set! i (signalFdId, state)
    return out

private def lowestSignalInR (x : UInt64) : Option Nat :=
  Id.run do
    for i in [1:64] do
      if (x &&& sigBit i) != 0 then return some i
    return none

private def writeSignalfdInfoR (mem : Memory) (addr signo pid : UInt64) : Memory :=
  let m := clearSiginfo mem addr
  let m := m.write32 (addr + UInt64.ofNat ssiSignoOffset) (UInt32.ofNat signo.toNat)
  let m := m.write32 (addr + UInt64.ofNat ssiErrnoOffset) 0
  let m := m.write32 (addr + UInt64.ofNat ssiCodeOffset) 0
  let m := m.write32 (addr + UInt64.ofNat ssiPidOffset) pid.toUInt32
  m.write32 (addr + UInt64.ofNat ssiUidOffset) 0

private def timerfdLookup? (tfds : Array (UInt64 × TimerFdState)) (timerId : UInt64) :
    Option TimerFdState :=
  Id.run do
    for e in tfds do
      if e.1 == timerId then return some e.2
    return none

private def timerfdSet (tfds : Array (UInt64 × TimerFdState)) (timerId : UInt64)
    (state : TimerFdState) : Array (UInt64 × TimerFdState) :=
  Id.run do
    let mut out := tfds
    for i in [:out.size] do
      if out[i]!.1 == timerId then out := out.set! i (timerId, state)
    return out

private def inotifyLookup? (ins : Array (UInt64 × InotifyState))
    (inotifyId : UInt64) : Option InotifyState :=
  Id.run do
    for e in ins do
      if e.1 == inotifyId then return some e.2
    return none

private def inotifySet (ins : Array (UInt64 × InotifyState))
    (inotifyId : UInt64) (state : InotifyState) : Array (UInt64 × InotifyState) :=
  Id.run do
    let mut out := ins
    for i in [:out.size] do
      if out[i]!.1 == inotifyId then out := out.set! i (inotifyId, state)
    return out

private def inotifyDeliverRawR (ins : Array (UInt64 × InotifyState))
    (watchPath : String) (mask cookie : UInt32) (name : String) :
    Array (UInt64 × InotifyState) :=
  ins.map (fun (e : UInt64 × InotifyState) =>
    match e.2.watches.find? (fun (w : InotifyWatch) =>
      w.path == watchPath && (w.mask &&& mask) != 0) with
    | none => e
    | some w =>
        let ev : InotifyEvent :=
          { wd := w.wd, mask := mask, cookie := cookie, name := name }
        (e.1, { e.2 with events := e.2.events ++ [ev] }))

private def inotifyNotifyPathOnlyR (ins : Array (UInt64 × InotifyState))
    (path : String) (mask : UInt32) : Array (UInt64 × InotifyState) :=
  inotifyDeliverRawR ins path mask 0 ""

private def inotifyNotifyObjectR (ins : Array (UInt64 × InotifyState))
    (path : String) (mask : UInt32) : Array (UInt64 × InotifyState) :=
  let ins1 := inotifyDeliverRawR ins path mask 0 ""
  if path == "" then ins1
  else
    let parent := pathParent path
    let name := pathBaseName path
    let ins2 := inotifyDeliverRawR ins1 parent mask 0 name
    if parent == "" then inotifyDeliverRawR ins2 "." mask 0 name else ins2

private def inotifyNotifyChildR (ins : Array (UInt64 × InotifyState))
    (childPath : String) (mask cookie : UInt32) : Array (UInt64 × InotifyState) :=
  if childPath == "" then ins
  else
    let parent := pathParent childPath
    let name := pathBaseName childPath
    let ins1 := inotifyDeliverRawR ins parent mask cookie name
    if parent == "" then inotifyDeliverRawR ins1 "." mask cookie name else ins1

private def inotifyNotifyDeleteR (ins : Array (UInt64 × InotifyState))
    (path : String) (isDir : Bool) : Array (UInt64 × InotifyState) :=
  let ins1 := inotifyNotifyPathOnlyR ins path inAttrib
  let ins2 := ins1.map (fun (e : UInt64 × InotifyState) =>
    let matched := e.2.watches.filter (fun (w : InotifyWatch) => w.path == path)
    if matched.isEmpty then e
    else
      let selfEvents := matched.map (fun (w : InotifyWatch) =>
        ({ wd := w.wd, mask := inDeleteSelf, cookie := 0, name := "" } : InotifyEvent))
      let ignoredEvents := matched.map (fun (w : InotifyWatch) =>
        ({ wd := w.wd, mask := inIgnored, cookie := 0, name := "" } : InotifyEvent))
      let remaining := e.2.watches.filter (fun (w : InotifyWatch) => w.path != path)
      let st' := { e.2 with watches := remaining, events := e.2.events ++ selfEvents ++ ignoredEvents }
      (e.1, st'))
  inotifyNotifyChildR ins2 path (inDelete ||| (if isDir then inIsdir else 0)) 0

private def inotifyRenameNotifyR (ins : Array (UInt64 × InotifyState))
    (oldPath newPath : String) (isDir : Bool) (cookie : UInt32) :
    Array (UInt64 × InotifyState) :=
  let isdirBit := if isDir then inIsdir else 0
  let ins1 := inotifyNotifyChildR ins oldPath (inMovedFrom ||| isdirBit) cookie
  inotifyNotifyChildR ins1 newPath (inMovedTo ||| isdirBit) cookie

private def inotifyRemapWatchesR (ins : Array (UInt64 × InotifyState))
    (f : String → String) : Array (UInt64 × InotifyState) :=
  ins.map (fun (e : UInt64 × InotifyState) =>
    (e.1, { e.2 with watches := e.2.watches.map (fun (w : InotifyWatch) => { w with path := f w.path }) }))

private def inotifyNameFieldR (name : String) : List UInt8 :=
  let raw := name.toUTF8.toList
  if raw.isEmpty then []
  else
    let withNull := raw ++ [(0 : UInt8)]
    let padded := ((withNull.length + inotifyNameAlign - 1) / inotifyNameAlign) * inotifyNameAlign
    withNull ++ List.replicate (padded - withNull.length) (0 : UInt8)

private def inotifyEventSizeR (ev : InotifyEvent) : Nat :=
  inotifyEventHeaderSize + (inotifyNameFieldR ev.name).length

private def writeInotifyEventR (mem : Memory) (addr : UInt64)
    (ev : InotifyEvent) : Memory :=
  let nf := inotifyNameFieldR ev.name
  let m := mem.write32 addr ev.wd
  let m := m.write32 (addr + 4) ev.mask
  let m := m.write32 (addr + 8) ev.cookie
  let m := m.write32 (addr + 12) (UInt32.ofNat nf.length)
  fdWriteBytesAt m (addr + UInt64.ofNat inotifyEventHeaderSize) nf

private def packInotifyEventsR (mem : Memory) (buf : UInt64) (avail : Nat) :
    List InotifyEvent → Memory × List InotifyEvent × Nat
  | [] => (mem, [], 0)
  | ev :: rest =>
      let sz := inotifyEventSizeR ev
      if sz > avail then (mem, ev :: rest, 0)
      else
        let mem1 := writeInotifyEventR mem buf ev
        let (mem2, rem, bytes) :=
          packInotifyEventsR mem1 (buf + UInt64.ofNat sz) (avail - sz) rest
        (mem2, rem, sz + bytes)

private def timespecNsR (sec nsec : UInt64) : Option UInt64 :=
  if nsec >= nanosPerSec then none
  else if sec > (0xFFFFFFFFFFFFFFFF - nsec) / nanosPerSec then none
  else some (sec * nanosPerSec + nsec)

private def utimeValueR (sec nsec now : UInt64) : Option (Option UInt64) :=
  if nsec == Linux.utimeOmit then some none
  else if nsec == Linux.utimeNow then some (some now)
  else
    match timespecNsR sec nsec with
    | some ns => some (some ns)
    | none => none

private def writeItimerspecR (mem : Memory) (addr intervalNs valueNs : UInt64) : Memory :=
  let m := mem.write64 addr (intervalNs / nanosPerSec)
  let m := m.write64 (addr + 8) (intervalNs % nanosPerSec)
  let m := m.write64 (addr + 16) (valueNs / nanosPerSec)
  m.write64 (addr + 24) (valueNs % nanosPerSec)

private def timerfdRemainingR (st : TimerFdState) (now : UInt64) : UInt64 :=
  match st.nextExpiry with
  | some d => if d > now then d - now else 0
  | none => 0

private def tickTimerfdR (st : TimerFdState) (now : UInt64) : TimerFdState :=
  match st.nextExpiry with
  | none => st
  | some d =>
      if now < d then st
      else if st.intervalNs == 0 then
        { st with expirations := st.expirations + 1, nextExpiry := none }
      else
        let elapsed := now - d
        let count := elapsed / st.intervalNs + 1
        let prod := count * st.intervalNs
        let next? : Option UInt64 :=
          if count != 0 && prod / count != st.intervalNs then none
          else
            let nd := d + prod
            if nd < d then none else some nd
        { st with expirations := st.expirations + count, nextExpiry := next? }

private def earliestTimerDeadlineForR (proc : RunnerProcess) (realBase : UInt64)
    (tfds : Array (UInt64 × TimerFdState)) (now : UInt64) : Option UInt64 :=
  Id.run do
    let mut best : Option UInt64 := none
    for fd in proc.fds do
      match fd.2.kind with
      | .timerfd tid =>
          match timerfdLookup? tfds tid with
          | some stT =>
              match stT.nextExpiry with
              | some d =>
                  let nowClock := clockNowNsWith realBase stT.clockId now
                  if d > nowClock then
                    let delta := d - nowClock
                    let target :=
                      if now > 0xFFFFFFFFFFFFFFFF - delta then 0xFFFFFFFFFFFFFFFF
                      else now + delta
                    match best with
                    | none => best := some target
                    | some b => if target < b then best := some target
              | none => pure ()
          | none => pure ()
      | _ => pure ()
    return best

private def runnerEpollReadyMask (ps : Array RunnerProcess)
    (efds : Array (UInt64 × EventFdState))
    (pipes : Array (UInt64 × Array UInt8))
    (socks : Array (UInt64 × SocketState))
    (sfds : Array (UInt64 × SignalFdState))
    (signalPending : UInt64)
    (tfds : Array (UInt64 × TimerFdState))
    (virtualNs : UInt64) (realBase : UInt64)
    (openFiles : Array (UInt64 × FileDesc)) (entry : FdEntry) : UInt32 :=
  match entry.kind with
  | .eventfd eventId =>
      match eventFdLookup? efds eventId with
      | none => 0
      | some st =>
          let inBit := if st.counter > 0 then epollIn else 0
          let outBit := if st.counter < 0xFFFFFFFFFFFFFFFE then epollOut else 0
          inBit ||| outBit
  | .pipeRead pipeId =>
      let ring := match pipeLookup? pipes pipeId with
        | some buf => if buf.size == 0 then 0 else epollIn
        | none => 0
      let hup := if pipeHasWriter ps pipeId then 0 else epollHup
      ring ||| hup
  | .pipeWrite pipeId =>
      if pipeHasReader ps pipeId then epollOut else epollErr
  | .stdin => epollIn
  | .stdout | .stderr => epollOut
  | .file fileId =>
      match openFileLookup? openFiles fileId with
      | none => 0
      | some d =>
          (if d.readable then epollIn else 0) ||| (if d.writable then epollOut else 0)
  | .inotify _ => 0
  | .pidfd targetPid =>
      match findProcess? ps targetPid with
      | some target => if target.exitCode.isSome then epollIn else 0
      | none => epollIn
  | .ruleset _ => 0
  | .ioUring _ => 0
  | .fsContext _ => 0
  | .mount _ => 0
  | .mqueue _ => 0
  | .fanotify _ => 0
  | .userfaultfd _ => 0
  | .bpf _ => 0
  | .perf _ => 0
  | .socket socketId =>
      match socketLookup? socks socketId with
      | none => 0
      | some st =>
          let inBit := if !st.recvQueue.isEmpty || st.readShutdown then epollIn else 0
          let outBit := if !st.writeShutdown && st.peerId.isSome then epollOut else 0
          inBit ||| outBit
  | .signalfd signalFdId =>
      match signalfdLookup? sfds signalFdId with
      | none => 0
      | some sf => if (sf.mask &&& signalPending) != 0 then epollIn else 0
  | .timerfd timerId =>
      match timerfdLookup? tfds timerId with
      | none => 0
      | some stT =>
          let ticked := tickTimerfdR stT (clockNowNsWith realBase stT.clockId virtualNs)
          if ticked.expirations > 0 then epollIn else 0
  | .epoll _ => 0

private def fdSetBitGetR (mem : Memory) (addr : UInt64) (fd : Nat) : Bool :=
  let byte := mem.read8 (addr + UInt64.ofNat (fd / 8))
  ((byte.toNat >>> (fd % 8)) &&& 1) != 0

private def fdSetBitSetR (mem : Memory) (addr : UInt64) (fd : Nat) : Memory :=
  let a := addr + UInt64.ofNat (fd / 8)
  let byte := mem.read8 a
  let bit := UInt8.ofNat (1 <<< (fd % 8))
  mem.write8 a (byte ||| bit)

private def runnerPpollCompute (ps : Array RunnerProcess)
    (efds : Array (UInt64 × EventFdState))
    (pipes : Array (UInt64 × Array UInt8))
    (socks : Array (UInt64 × SocketState))
    (sfds : Array (UInt64 × SignalFdState))
    (signalPending : UInt64)
    (tfds : Array (UInt64 × TimerFdState))
    (openFiles : Array (UInt64 × FileDesc))
    (proc : RunnerProcess) (mem : Memory) (fdsPtr : UInt64) (nfds : Nat)
    (virtualNs realBase : UInt64) : Memory × UInt64 :=
  Id.run do
    let mut m := mem
    let mut count : UInt64 := 0
    for i in [:nfds] do
      let base := fdsPtr + UInt64.ofNat (i * pollfdSize)
      let fdWord := mem.read32 base
      let evw := mem.read32 (base + UInt64.ofNat pollfdEventsOffset)
      let events := evw &&& 0xFFFF
      let revents : UInt32 :=
        if fdWord >= 0x80000000 then 0
        else
          match proc.fds.lookup fdWord.toUInt64 with
          | none => pollNval
          | some entry =>
              let ready := runnerEpollReadyMask ps efds pipes socks sfds signalPending
                tfds virtualNs realBase openFiles entry
              (events &&& (ready &&& (pollIn ||| pollOut))) |||
                (ready &&& (pollErr ||| pollHup))
      if revents != 0 then count := count + 1
      m := m.write32 (base + UInt64.ofNat pollfdEventsOffset)
        (events ||| (revents <<< 16))
    return (m, count)

private def runnerPselectCompute (ps : Array RunnerProcess)
    (efds : Array (UInt64 × EventFdState))
    (pipes : Array (UInt64 × Array UInt8))
    (socks : Array (UInt64 × SocketState))
    (sfds : Array (UInt64 × SignalFdState))
    (signalPending : UInt64)
    (tfds : Array (UInt64 × TimerFdState))
    (openFiles : Array (UInt64 × FileDesc))
    (proc : RunnerProcess) (mem : Memory)
    (readfds writefds exceptfds : UInt64) (nfds : Nat) (virtualNs realBase : UInt64) :
    Option (Memory × UInt64) :=
  Id.run do
    let mut m := mem
    if readfds != 0 then m := fdZeroBytesAt m readfds fdSetBytes
    if writefds != 0 then m := fdZeroBytesAt m writefds fdSetBytes
    if exceptfds != 0 then m := fdZeroBytesAt m exceptfds fdSetBytes
    let mut count : UInt64 := 0
    for i in [:nfds] do
      let r := readfds != 0 && fdSetBitGetR mem readfds i
      let w := writefds != 0 && fdSetBitGetR mem writefds i
      let e := exceptfds != 0 && fdSetBitGetR mem exceptfds i
      if r || w || e then
        let fd := UInt64.ofNat i
        match proc.fds.lookup fd with
        | none => return none
        | some entry =>
            let ready := runnerEpollReadyMask ps efds pipes socks sfds signalPending
              tfds virtualNs realBase openFiles entry
            let rdyRead := r && ((ready &&& (epollIn ||| epollErr ||| epollHup)) != 0)
            let rdyWrite := w && ((ready &&& (epollOut ||| epollErr ||| epollHup)) != 0)
            let rdyExcept := e && ((ready &&& epollErr) != 0)
            if rdyRead then
              m := fdSetBitSetR m readfds i
              count := count + 1
            if rdyWrite then
              m := fdSetBitSetR m writefds i
              count := count + 1
            if rdyExcept then
              m := fdSetBitSetR m exceptfds i
              count := count + 1
    return some (m, count)

private def writeEpollEventsR (mem : Memory) (ptr : UInt64) (idx : Nat) :
    Nat → List (EpollInterest × UInt32) → Memory × Nat
  | 0, _ => (mem, idx)
  | _, [] => (mem, idx)
  | fuel + 1, (i, mask) :: rest =>
      let base := ptr + UInt64.ofNat (idx * epollEventSize)
      let mem := mem.write32 base mask
      let mem := mem.write64 (base + UInt64.ofNat epollEventDataOffset) i.data
      writeEpollEventsR mem ptr (idx + 1) fuel rest

private def dirEntriesR (fsFiles : Array (String × Array UInt8))
    (dirs : Array String) (symlinks : Array (String × String)) (dirPath : String) :
    List (String × UInt8) :=
  let p := stripTrailingSlash dirPath
  let norm := if p == "." || p == "/" then "" else p
  let files := fsFiles.toList.filter (fun e => pathParent e.1 == norm)
    |>.map (fun e => (pathBaseName e.1, dtReg))
  let dlist := dirs.toList.filter (fun d => pathParent d == norm)
    |>.map (fun d => (pathBaseName d, dtDir))
  let llist := symlinks.toList.filter (fun e => pathParent e.1 == norm)
    |>.map (fun e => (pathBaseName e.1, dtLnk))
  [(".", dtDir), ("..", dtDir)] ++ files ++ dlist ++ llist

private def packDirEntriesR (mem : Memory) (base : UInt64) (count : Nat)
    (entries : List (String × UInt8)) (startIdx : Nat) (idx : Nat) (written : Nat) :
    Memory × Nat × Nat :=
  match entries with
  | [] => (mem, written, idx)
  | (name, dtype) :: rest =>
      let reclen := direntReclen name
      if written + reclen > count then (mem, written, idx)
      else
        let ino := if name == "." then 1 else if name == ".." then 2 else 100 + idx
        let mem := writeDirent64 mem (base + UInt64.ofNat written)
          (UInt64.ofNat ino) (UInt64.ofNat (startIdx + idx + 1)) reclen dtype name
        packDirEntriesR mem base count rest startIdx (idx + 1) (written + reclen)

private def scatterPipeBytes (mem : Memory) (entries : Array (UInt64 × Nat))
    (bytes : Array UInt8) : Memory × Nat :=
  Id.run do
    let mut m := mem
    let mut off := 0
    for e in entries do
      let mut k := 0
      while k < e.2 && off < bytes.size do
        m := m.write8 (e.1 + UInt64.ofNat k) (bytes[off]!)
        k := k + 1
        off := off + 1
    return (m, off)

private def performPipeRead (mem : Memory) (entries : Array (UInt64 × Nat))
    (pipes : Array (UInt64 × Array UInt8)) (pipeId : UInt64) (total : Nat) :
    Memory × Array (UInt64 × Array UInt8) × Nat :=
  Id.run do
    match pipeLookup? pipes pipeId with
    | none => return (mem, pipes, 0)
    | some buf =>
        let n := min total buf.size
        let chunk := buf.extract 0 n
        let rest := buf.extract n buf.size
        let (m, got) := scatterPipeBytes mem entries chunk
        return (m, pipeSet pipes pipeId rest, got)

private def runnerSendmsgOnce (ps : Array RunnerProcess) (proc : RunnerProcess)
    (mem : Memory) (socks : Array (UInt64 × SocketState)) (fd msgPtr : UInt64) :
    Array (UInt64 × SocketState) × UInt64 :=
  if msgPtr == 0 then
    (socks, errnoValue efault)
  else
    let iov := mem.read64 (msgPtr + UInt64.ofNat msghdrIovOffset)
    let iovlen := (mem.read64 (msgPtr + UInt64.ofNat msghdrIovlenOffset)).toNat
    match parseIovecEntries mem iov iovlen with
    | none => (socks, errnoValue einval)
    | some (entries, total) =>
        let data := (gatherIovecBytes mem entries).toList
        match proc.fds.lookup fd with
        | none => (socks, errnoValue ebadf)
        | some entry =>
            match entry.kind with
            | .socket socketId =>
                match socketLookup? socks socketId with
                | none => (socks, errnoValue ebadf)
                | some stSock =>
                    if stSock.writeShutdown then
                      (socks, errnoValue epipe)
                    else
                      match stSock.peerId with
                      | none => (socks, errnoValue enotconn)
                      | some peerId =>
                          if !socketRefExistsR ps peerId then
                            (socks, errnoValue epipe)
                          else
                            match socketLookup? socks peerId with
                            | none => (socks, errnoValue epipe)
                            | some peerSt =>
                                let socks' := socketSet socks peerId
                                  { peerSt with recvQueue := peerSt.recvQueue ++ data }
                                (socks', UInt64.ofNat total)
            | _ => (socks, errnoValue ebadf)

private def runnerRecvmsgOnce (ps : Array RunnerProcess) (proc : RunnerProcess) (mem : Memory)
    (socks : Array (UInt64 × SocketState)) (fd msgPtr : UInt64) :
    Array (UInt64 × SocketState) × Memory × UInt64 :=
  if msgPtr == 0 then
    (socks, mem, errnoValue efault)
  else
    let destName := mem.read64 (msgPtr + UInt64.ofNat msghdrNameOffset)
    let nameCap := mem.read32 (msgPtr + UInt64.ofNat msghdrNamelenOffset)
    let iov := mem.read64 (msgPtr + UInt64.ofNat msghdrIovOffset)
    let iovlen := (mem.read64 (msgPtr + UInt64.ofNat msghdrIovlenOffset)).toNat
    match parseIovecEntries mem iov iovlen with
    | none => (socks, mem, errnoValue einval)
    | some (entries, total) =>
        match proc.fds.lookup fd with
        | none => (socks, mem, errnoValue ebadf)
        | some entry =>
            match entry.kind with
            | .socket socketId =>
                match socketLookup? socks socketId with
                | none => (socks, mem, errnoValue ebadf)
                | some stSock =>
                    if stSock.readShutdown then
                      (socks, mem, 0)
                    else
                      match stSock.peerId with
                      | none => (socks, mem, errnoValue enotconn)
                      | some peerId =>
                          if !socketRefExistsR ps peerId then
                            (socks, mem, 0)
                          else if stSock.recvQueue.isEmpty then
                            (socks, mem, errnoValue eagain)
                          else if total == 0 then
                            (socks, mem, 0)
                          else
                            let n := min total stSock.recvQueue.length
                            let data := (stSock.recvQueue.take n).toArray
                            let rest := stSock.recvQueue.drop n
                            let (mem1, got) := scatterPipeBytes mem entries data
                            let peerPort := match socketLookup? socks peerId with
                              | some ps => ps.localPort
                              | none => 0
                            let mem2 :=
                              if destName != 0 && stSock.domain == afInet &&
                                  nameCap >= 16 then
                                writeSockaddrIn mem1 destName peerPort
                              else mem1
                            let mem3 :=
                              if destName != 0 then
                                (mem2.write32 (msgPtr + UInt64.ofNat msghdrNamelenOffset)
                                  (if stSock.domain == afInet then (16 : UInt32) else 0)).write32
                                  (msgPtr + UInt64.ofNat msghdrFlagsOffset) 0
                              else mem2.write32
                                (msgPtr + UInt64.ofNat msghdrFlagsOffset) 0
                            let mem4 := mem3.write64
                              (msgPtr + UInt64.ofNat msghdrControllenOffset) 0
                            let socks' := socketSet socks socketId
                              { stSock with recvQueue := rest }
                            (socks', mem4, UInt64.ofNat got)
            | _ => (socks, mem, errnoValue ebadf)

private def wakePipeReaders (ps0 : Array RunnerProcess) (ts0 : Array RunnerThread)
    (pipes0 : Array (UInt64 × Array UInt8)) :
    Array RunnerProcess × Array RunnerThread × Array (UInt64 × Array UInt8) :=
  Id.run do
    let mut ps := ps0
    let mut ts := ts0
    let mut pipes := pipes0
    for j in [:ts.size] do
      let t := ts[j]!
      match t.waitingPipeRead with
      | none => pure ()
      | some req =>
          match findProcessIndex? ps t.pid with
          | none =>
              ts := ts.set! j { t with waitingPipeRead := none, restartPc := none }
          | some pi =>
              let proc := ps[pi]!
              match pipeLookup? pipes req.pipeId with
              | none =>
                  let cpu' := t.cpu.setReg (x 0) (errnoValue ebadf)
                  ts := ts.set! j { t with waitingPipeRead := none, cpu := cpu', restartPc := none }
              | some buf =>
                  if buf.size == 0 && pipeHasWriter ps req.pipeId then
                    pure ()
                  else
                    let (mem', pipes', got) :=
                      performPipeRead proc.mem req.entries pipes req.pipeId req.total
                    let proc' := { proc with mem := mem' }
                    ps := propagateVm ps proc'
                    pipes := pipes'
                    let cpu' := t.cpu.setReg (x 0) (UInt64.ofNat got)
                    ts := ts.set! j { t with waitingPipeRead := none, cpu := cpu', restartPc := none }
    return (ps, ts, pipes)

private def runnerKillTargets (ps : Array RunnerProcess) (callerPid callerPgid targetPid : UInt64) :
    List UInt64 :=
  if targetPid == 0 then
    (ps.toList.filter (fun p => p.pgid == callerPgid)).map (fun p => p.pid)
  else if targetPid == 0xFFFFFFFFFFFFFFFF then
    (ps.toList.filter (fun p => p.pid != 1 && p.pid != callerPid)).map (fun p => p.pid)
  else if targetPid >= 0x8000000000000000 then
    let group := (0 : UInt64) - targetPid
    (ps.toList.filter (fun p => p.pgid == group)).map (fun p => p.pid)
  else
    match findProcess? ps targetPid with
    | some p => [p.pid]
    | none => []

private def findThreadIndex? (threads : Array RunnerThread) (tid : UInt64) : Option Nat :=
  Id.run do
    let mut res : Option Nat := none
    for i in [:threads.size] do
      if res.isNone && threads[i]!.tid == tid && !threads[i]!.exited then
        res := some i
    return res

private def futex2FlagsValidR (flags : UInt64) : Bool :=
  if (flags &&& ~~~Linux.futex2SupportedFlagsMask) != 0 then false
  else (flags &&& Linux.futex2SizeMask) == Linux.futex2SizeU32

private def futexRequeueThreads (threads : Array RunnerThread)
    (src dst : UInt64) (nrWake nrRequeue : Nat) :
    Array RunnerThread × Nat :=
  Id.run do
    let mut ts := threads
    let mut woken := 0
    let mut requeued := 0
    for j in [:ts.size] do
      match ts[j]!.waitingFutex with
      | some (a, bs) =>
          if a == src && woken < nrWake then
            let t := ts[j]!
            let cpu' := t.cpu.setReg (x 0) 0
            ts := ts.set! j { t with cpu := cpu', waitingFutex := none, restartPc := none }
            woken := woken + 1
          else if a == src && requeued < nrRequeue then
            let t := ts[j]!
            ts := ts.set! j { t with waitingFutex := some (dst, bs) }
            requeued := requeued + 1
      | none => pure ()
    return (ts, woken + requeued)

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

private def runImage (vl : Nat) (chip : Chip) (img : Arm64User.Elf.Image) : IO UInt32 := do
  let restorerAddr : UInt64 := 0x10000
  let restorerMem := writeRestorerStub img.mem restorerAddr
  let initialSmcr : UInt64 := userSmcrEl1ForVl vl
  let initial : State :=
    { regs := RegFile.zero, sp := img.sp, pc := img.entry, mem := restorerMem,
      sve := { vl := vl }, smcrEl1 := initialSmcr,
      featAfp := chip.hasFeature .afp, featRpres := chip.hasFeature .rpres }
  let initialRegions : List MemRegion := imageRegions img restorerAddr
  let initialProcess : RunnerProcess :=
    { pid := 1, parentPid := 0, pgid := 1, sid := 1, vmId := 1, mem := restorerMem,
      regions := initialRegions, brk := 0x10000000, mmapNext := 0x20000000 }
  let mut processes : Array RunnerProcess := #[initialProcess]
  let mut threads : Array RunnerThread := #[{ cpu := initial, tid := 1, pid := 1 }]
  let mut pipes : Array (UInt64 × Array UInt8) := #[]
  let mut nextPipeId : UInt64 := 1
  let mut fsFiles : Array (String × Array UInt8) := #[]
  let mut flocks : Array (String × UInt64 × Nat) := #[]
  let mut landlockRulesets : Array (UInt64 × RunnerLandlockRuleset) := #[]
  let mut nextRulesetId : UInt64 := 1
  let mut ioUrings : Array (UInt64 × RunnerIoUring) := #[]
  let mut nextIoUringId : UInt64 := 1
  let mut fsContexts : Array (UInt64 × RunnerFsContext) := #[]
  let mut nextFsContextId : UInt64 := 1
  let mut mounts : Array (UInt64 × RunnerMountState) := #[]
  let mut nextMountId : UInt64 := 1
  let mut swaps : Array (String × UInt64) := #[]
  let mut rebootCmd : UInt64 := 0
  let mut cadEnabled : Bool := true
  let mut fsAtimes : Array (String × UInt64) := #[]
  let mut fsMtimes : Array (String × UInt64) := #[]
  let mut acctPath : String := ""
  let mut aioContexts : Array (UInt64 × RunnerAioContextR) := #[]
  let mut nextAioId : UInt64 := 1
  let mut fsModes : Array (String × UInt32) := #[]
  let mut fsXattrs : XattrTable := []
  let mut fsOwners : Array (String × UInt64 × UInt64) := #[]
  let mut openFiles : Array (UInt64 × FileDesc) := #[]
  let mut nextFileId : UInt64 := 1
  let mut dirs : Array String := #[]
  let mut symlinks : Array (String × String) := #[]
  let mut eventfds : Array (UInt64 × EventFdState) := #[]
  let mut nextEventFdId : UInt64 := 1
  let mut epolls : Array (UInt64 × EpollState) := #[]
  let mut nextEpollId : UInt64 := 1
  let mut sockets : Array (UInt64 × SocketState) := #[]
  let mut nextSocketId : UInt64 := 1
  let mut nextEphemeralPort : UInt32 := 40000
  let mut signalfds : Array (UInt64 × SignalFdState) := #[]
  let mut nextSignalFdId : UInt64 := 1
  let mut timerfds : Array (UInt64 × TimerFdState) := #[]
  let mut nextTimerFdId : UInt64 := 1
  let mut inotifies : Array (UInt64 × InotifyState) := #[]
  let mut nextInotifyId : UInt64 := 1
  let mut nextWatchDesc : UInt32 := 1
  let mut nextInotifyCookie : UInt32 := 1
  let mut virtualNs : UInt64 := 0
  let mut realtimeBaseNs : UInt64 := Linux.clockRealtimeBaseNs
  let mut utsNodename : String := Linux.utsNodename
  let mut utsDomainname : String := Linux.utsDomainname
  let mut sigsuspends : Array (UInt64 × UInt64 × Bool) := #[]
  let mut current : Nat := 0
  let mut nextTid : UInt64 := 2
  let mut lastExitCode : UInt32 := 0
  let mut fuel := 20_000_000
  while fuel > 0 do
    fuel := fuel - 1
    let n := threads.size
    let mut picked : Option Nat := none
    let mut k := 0
    while k < n && picked.isNone do
      let j := (current + k) % n
      let t := threads[j]!
      let pending := match findProcess? processes t.pid with | some p => p.groupPending | none => 0
      let groupReady := (pending &&& ~~~t.signals.blocked) != 0
      let blocked := t.waitingFutex.isSome || t.waitingWait4.isSome ||
        t.waitingWaitid.isSome || t.waitingPipeRead.isSome ||
        sigsuspends.any (fun e => e.1 == t.tid && e.2.2)
      if !t.exited && (!blocked || t.signals.nextDeliverable?.isSome || groupReady) then
        picked := some j
      k := k + 1
    let some idx := picked
      | if threads.all (fun t => t.exited) then return lastExitCode
        else
          IO.eprintln "arm64-run: all threads blocked (deadlock)"
          return 1
    current := idx
    let t0 := threads[idx]!
    let some pidx := findProcessIndex? processes t0.pid
      | IO.eprintln s!"arm64-run: missing process {t0.pid}"
        return 1
    let mut proc := processes[pidx]!
    let mut st : State := { t0.cpu with mem := proc.mem }
    let mut threadSignals := t0.signals
    let mut threadClearTid := t0.clearTid
    let mut threadRobustHead := t0.robustListHead
    let mut threadRobustLen := t0.robustListLen
    let mut threadRseqArea := t0.rseqArea
    let mut threadRseqLen := t0.rseqLen
    let mut threadRseqSig := t0.rseqSig
    let mut threadTpidrEl0 := t0.tpidrEl0
    let mut threadTpidr2 := t0.tpidr2El0
    let mut threadScxtnum := t0.scxtnumEl0
    let mut threadAlt := t0.altStack
    let mut threadWaiting := t0.waitingFutex
    let mut threadWait4 := t0.waitingWait4
    let mut threadWaitid := t0.waitingWaitid
    let mut threadPipeRead := t0.waitingPipeRead
    let mut threadRestartPc := t0.restartPc
    let mut threadSigMeta := t0.sigMeta
    let mut threadSigQueue := t0.sigQueue
    let mut wakePipes := false

    -- Deliver a process-directed (thread-group) pending signal to this thread if unblocked.
    if (proc.groupPending &&& ~~~threadSignals.blocked) != 0 then
      let temp : SignalState := { pending := proc.groupPending, blocked := threadSignals.blocked }
      let (sigOpt, _) := temp.takeDeliverable
      match sigOpt with
      | some signo =>
          let baseInfo := lookupSigInfo proc.groupMeta signo
          let (info, gq', keepPending) :=
            if isRunnerRtSigno signo then
              match popQueuedSigInfo? proc.groupQueue signo with
              | some (i, q') => (i, q', queueHasSigno q' signo)
              | none => (baseInfo, proc.groupQueue, false)
            else
              (baseInfo, proc.groupQueue, false)
          proc := { proc with groupQueue := gq' }
          if !keepPending then
            proc := { proc with groupPending := proc.groupPending &&& ~~~(sigBit signo) }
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
          let action := signalActionFor proc.handlers signo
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

    -- Signal interruption of a blocked wait4 syscall: restart or return EINTR.
    if threadWait4.isSome then
      match threadSignals.nextDeliverable? with
      | some signo =>
          let action := signalActionFor proc.handlers signo
          if action.handler != sigDfl && action.handler != sigIgn then
            threadWait4 := none
            if (action.flags &&& saRestart) != 0 then
              match threadRestartPc with
              | some pc => st := { st with pc := pc }
              | none => pure ()
            else
              st := st.setReg (x 0) (errnoValue eintr)
            threadRestartPc := none
      | none => pure ()

    -- Signal interruption of a blocked waitid syscall: restart or return EINTR.
    if threadWaitid.isSome then
      match threadSignals.nextDeliverable? with
      | some signo =>
          let action := signalActionFor proc.handlers signo
          if action.handler != sigDfl && action.handler != sigIgn then
            threadWaitid := none
            if (action.flags &&& saRestart) != 0 then
              match threadRestartPc with
              | some pc => st := { st with pc := pc }
              | none => pure ()
            else
              st := st.setReg (x 0) (errnoValue eintr)
            threadRestartPc := none
      | none => pure ()

    -- Signal interruption of a blocked pipe read: restart or return EINTR.
    if threadPipeRead.isSome then
      match threadSignals.nextDeliverable? with
      | some signo =>
          let action := signalActionFor proc.handlers signo
          if action.handler != sigDfl && action.handler != sigIgn then
            threadPipeRead := none
            if (action.flags &&& saRestart) != 0 then
              match threadRestartPc with
              | some pc => st := { st with pc := pc }
              | none => pure ()
            else
              st := st.setReg (x 0) (errnoValue eintr)
            threadRestartPc := none
      | none => pure ()

    match deliverOneSignal st threadSignals proc.handlers threadSigMeta threadSigQueue
        restorerAddr threadAlt with
    | some (some code, _, _, _, _) => return code
    | some (none, st', sigs', handlers', q') =>
        st := st'; threadSignals := sigs'
        proc := { proc with handlers := handlers' }
        threadSigQueue := q'
        sigsuspends := sigsuspends.map (fun e =>
          if e.1 == t0.tid then (e.1, e.2.1, false) else e)
    | none => pure ()

    -- Keep the model's readable address ranges synchronized with the process
    -- memory map so LDFF1/LDNF1 can detect and suppress real memory faults.
    let readRanges := (proc.regions.filter
      (fun r => (r.flags &&& pfReadBit) != 0)).map
      (fun r => ({ start := r.start, size := r.size } : AddrRange))
    st := { st with readRanges := readRanges }

    match precheckMemFault? proc.regions st with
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
        proc := { proc with mem := st.mem }
        processes := propagateVm processes proc
        threads := threads.set! idx { threads[idx]! with
          cpu := st
          clearTid := threadClearTid
          robustListHead := threadRobustHead
          robustListLen := threadRobustLen
          rseqArea := threadRseqArea
          tpidrEl0 := threadTpidrEl0
          tpidr2El0 := threadTpidr2
          scxtnumEl0 := threadScxtnum
          rseqLen := threadRseqLen
          rseqSig := threadRseqSig
          signals := threadSignals
          sigMeta := threadSigMeta
          sigQueue := threadSigQueue
          altStack := threadAlt
          waitingFutex := threadWaiting
          waitingWait4 := threadWait4
          waitingWaitid := threadWaitid
          waitingPipeRead := threadPipeRead
          restartPc := threadRestartPc }
        current := (idx + 1) % threads.size
    | none =>
        match step st with
        | .running s' =>
            let w := st.instructionWord
            let masked := w &&& 0xFFFFF0FF
            let privPstateImm :=
              masked == 0xD50340DF || masked == 0xD50340FF ||
                masked == 0xD50040BF
            if privPstateImm then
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
              proc := { proc with mem := st.mem }
              processes := propagateVm processes proc
              threads := threads.set! idx { threads[idx]! with
                cpu := st
                clearTid := threadClearTid
                robustListHead := threadRobustHead
                robustListLen := threadRobustLen
                rseqArea := threadRseqArea
                tpidrEl0 := threadTpidrEl0
                tpidr2El0 := threadTpidr2
                scxtnumEl0 := threadScxtnum
                rseqLen := threadRseqLen
                rseqSig := threadRseqSig
                signals := threadSignals
                sigMeta := threadSigMeta
                sigQueue := threadSigQueue
                altStack := threadAlt
                waitingFutex := threadWaiting
                waitingWait4 := threadWait4
                waitingWaitid := threadWaitid
                waitingPipeRead := threadPipeRead
                restartPc := threadRestartPc }
              current := (idx + 1) % threads.size
            else
              proc := { proc with mem := s'.mem }
              processes := propagateVm processes proc
              threads := threads.set! idx { threads[idx]! with
                cpu := s'
                clearTid := threadClearTid
                robustListHead := threadRobustHead
                robustListLen := threadRobustLen
                rseqArea := threadRseqArea
                tpidrEl0 := threadTpidrEl0
                tpidr2El0 := threadTpidr2
                scxtnumEl0 := threadScxtnum
                rseqLen := threadRseqLen
                rseqSig := threadRseqSig
                signals := threadSignals
                sigMeta := threadSigMeta
                sigQueue := threadSigQueue
                altStack := threadAlt
                waitingFutex := threadWaiting
                waitingWait4 := threadWait4
                waitingWaitid := threadWaitid
                waitingPipeRead := threadPipeRead
                restartPc := threadRestartPc }
              current := (idx + 1) % threads.size
        | .halted c => return c.toNat.toUInt32
        | .fault _ | .atOp _ _ _ | .rcw _ _ _ _ _ _ _ _ _ _ =>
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
            proc := { proc with mem := st.mem }
            processes := propagateVm processes proc
            threads := threads.set! idx { threads[idx]! with
              cpu := st
              clearTid := threadClearTid
              robustListHead := threadRobustHead
              robustListLen := threadRobustLen
              rseqArea := threadRseqArea
              tpidrEl0 := threadTpidrEl0
              tpidr2El0 := threadTpidr2
              scxtnumEl0 := threadScxtnum
              rseqLen := threadRseqLen
              rseqSig := threadRseqSig
              signals := threadSignals
              sigMeta := threadSigMeta
              sigQueue := threadSigQueue
              altStack := threadAlt
              waitingFutex := threadWaiting
              waitingWait4 := threadWait4
              waitingWaitid := threadWaitid
              waitingPipeRead := threadPipeRead
              restartPc := threadRestartPc }
            current := (idx + 1) % threads.size
        | .eret _ =>
            IO.eprintln "arm64-run: ERET is not supported by the user-mode runner"
            return 1
        | .eretPac _ _ =>
            IO.eprintln "arm64-run: ERETAA/ERETAB is not supported by the user-mode runner"
            return 1
        | .pacFail _ _ =>
            IO.eprintln "arm64-run: PACFail exception encountered"
            return 1
        | .sysRead128 _ _ _ =>
            IO.eprintln "arm64-run: MRRS is not supported by the user-mode runner"
            return 1
        | .sysRead s' rd id =>
            if id == .spsel || id == .currentEl || id == .spEl0 || id == .daif ||
                id == .pan || id == .uao || id == .allint ||
                ((id == .rndr || id == .rndrrs) && !chip.hasFeature .rng) then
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
              proc := { proc with mem := st.mem }
              processes := propagateVm processes proc
              threads := threads.set! idx { threads[idx]! with
                cpu := st
                clearTid := threadClearTid
                robustListHead := threadRobustHead
                robustListLen := threadRobustLen
                rseqArea := threadRseqArea
                tpidrEl0 := threadTpidrEl0
                tpidr2El0 := threadTpidr2
                scxtnumEl0 := threadScxtnum
                rseqLen := threadRseqLen
                rseqSig := threadRseqSig
                signals := threadSignals
                sigMeta := threadSigMeta
                sigQueue := threadSigQueue
                altStack := threadAlt
                waitingFutex := threadWaiting
                waitingWait4 := threadWait4
                waitingWaitid := threadWaitid
                waitingPipeRead := threadPipeRead
                restartPc := threadRestartPc }
              current := (idx + 1) % threads.size
            else
              match runnerReadSysReg? chip s' threadTpidrEl0 threadTpidr2 threadScxtnum virtualNs id with
              | some v =>
                  let s'' := s'.setReg rd v
                  let s'' :=
                    if id == .rndr || id == .rndrrs then
                      { s'' with flags :=
                          { n := false, z := true, c := false, v := false } }
                    else s''
                  proc := { proc with mem := s''.mem }
                  processes := propagateVm processes proc
                  threads := threads.set! idx { threads[idx]! with
                    cpu := s''
                    clearTid := threadClearTid
                    robustListHead := threadRobustHead
                    robustListLen := threadRobustLen
                    rseqArea := threadRseqArea
                    tpidrEl0 := threadTpidrEl0
                    tpidr2El0 := threadTpidr2
                    scxtnumEl0 := threadScxtnum
                    rseqLen := threadRseqLen
                    rseqSig := threadRseqSig
                    signals := threadSignals
                    sigMeta := threadSigMeta
                    sigQueue := threadSigQueue
                    altStack := threadAlt
                    waitingFutex := threadWaiting
                    waitingWait4 := threadWait4
                    waitingWaitid := threadWaitid
                    waitingPipeRead := threadPipeRead
                    restartPc := threadRestartPc }
                  current := (idx + 1) % threads.size
              | none =>
                  IO.eprintln s!"arm64-run: unsupported MRS system register {repr id}"
                  return 1
        | .sysWrite128 _ _ _ =>
            IO.eprintln "arm64-run: MSRR is not supported by the user-mode runner"
            return 1
        | .sysWrite s' id rn =>
            match id with
            | .spsel | .currentEl | .spEl0 | .daif | .rndr | .rndrrs
            | .pan | .uao | .allint =>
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
                proc := { proc with mem := st.mem }
                processes := propagateVm processes proc
                threads := threads.set! idx { threads[idx]! with
                  cpu := st
                  clearTid := threadClearTid
                  robustListHead := threadRobustHead
                  robustListLen := threadRobustLen
                  rseqArea := threadRseqArea
                  tpidrEl0 := threadTpidrEl0
                  tpidr2El0 := threadTpidr2
                  scxtnumEl0 := threadScxtnum
                  rseqLen := threadRseqLen
                  rseqSig := threadRseqSig
                  signals := threadSignals
                  sigMeta := threadSigMeta
                  sigQueue := threadSigQueue
                  altStack := threadAlt
                  waitingFutex := threadWaiting
                  waitingWait4 := threadWait4
                  waitingWaitid := threadWaitid
                  waitingPipeRead := threadPipeRead
                  restartPc := threadRestartPc }
                current := (idx + 1) % threads.size
            | .nzcv =>
                let s'' := { s' with flags := unpackRunnerFlags (s'.getReg rn) }
                proc := { proc with mem := s''.mem }
                processes := propagateVm processes proc
                threads := threads.set! idx { threads[idx]! with
                  cpu := s''
                  clearTid := threadClearTid
                  robustListHead := threadRobustHead
                  robustListLen := threadRobustLen
                  rseqArea := threadRseqArea
                  tpidrEl0 := threadTpidrEl0
                  tpidr2El0 := threadTpidr2
                  scxtnumEl0 := threadScxtnum
                  rseqLen := threadRseqLen
                  rseqSig := threadRseqSig
                  signals := threadSignals
                  sigMeta := threadSigMeta
                  sigQueue := threadSigQueue
                  altStack := threadAlt
                  waitingFutex := threadWaiting
                  waitingWait4 := threadWait4
                  waitingWaitid := threadWaitid
                  waitingPipeRead := threadPipeRead
                  restartPc := threadRestartPc }
                current := (idx + 1) % threads.size
            | .fpcr =>
                let s'' := { s' with fp := { s'.fp with
                  fpcr := s'.getReg rn &&&
                    fpcrWritableMaskFor (chip.hasFeature .afp) } }
                proc := { proc with mem := s''.mem }
                processes := propagateVm processes proc
                threads := threads.set! idx { threads[idx]! with
                  cpu := s''
                  clearTid := threadClearTid
                  robustListHead := threadRobustHead
                  robustListLen := threadRobustLen
                  rseqArea := threadRseqArea
                  tpidrEl0 := threadTpidrEl0
                  tpidr2El0 := threadTpidr2
                  scxtnumEl0 := threadScxtnum
                  rseqLen := threadRseqLen
                  rseqSig := threadRseqSig
                  signals := threadSignals
                  sigMeta := threadSigMeta
                  sigQueue := threadSigQueue
                  altStack := threadAlt
                  waitingFutex := threadWaiting
                  waitingWait4 := threadWait4
                  waitingWaitid := threadWaitid
                  waitingPipeRead := threadPipeRead
                  restartPc := threadRestartPc }
                current := (idx + 1) % threads.size
            | .fpsr =>
                let s'' := { s' with fp := { s'.fp with
                  fpsr := (s'.getReg rn).toUInt32 &&& fpsrWritableMask } }
                proc := { proc with mem := s''.mem }
                processes := propagateVm processes proc
                threads := threads.set! idx { threads[idx]! with
                  cpu := s''
                  clearTid := threadClearTid
                  robustListHead := threadRobustHead
                  robustListLen := threadRobustLen
                  rseqArea := threadRseqArea
                  tpidrEl0 := threadTpidrEl0
                  tpidr2El0 := threadTpidr2
                  scxtnumEl0 := threadScxtnum
                  rseqLen := threadRseqLen
                  rseqSig := threadRseqSig
                  signals := threadSignals
                  sigMeta := threadSigMeta
                  sigQueue := threadSigQueue
                  altStack := threadAlt
                  waitingFutex := threadWaiting
                  waitingWait4 := threadWait4
                  waitingWaitid := threadWaitid
                  waitingPipeRead := threadPipeRead
                  restartPc := threadRestartPc }
                current := (idx + 1) % threads.size
            | .fpmr =>
                let s'' := { s' with fpmr := s'.getReg rn &&& fpmrWritableMask }
                proc := { proc with mem := s''.mem }
                processes := propagateVm processes proc
                threads := threads.set! idx { threads[idx]! with
                  cpu := s''
                  clearTid := threadClearTid
                  robustListHead := threadRobustHead
                  robustListLen := threadRobustLen
                  rseqArea := threadRseqArea
                  tpidrEl0 := threadTpidrEl0
                  tpidr2El0 := threadTpidr2
                  scxtnumEl0 := threadScxtnum
                  rseqLen := threadRseqLen
                  rseqSig := threadRseqSig
                  signals := threadSignals
                  sigMeta := threadSigMeta
                  sigQueue := threadSigQueue
                  altStack := threadAlt
                  waitingFutex := threadWaiting
                  waitingWait4 := threadWait4
                  waitingWaitid := threadWaitid
                  waitingPipeRead := threadPipeRead
                  restartPc := threadRestartPc }
                current := (idx + 1) % threads.size
            | .svcr =>
                let s'' := s'.writeSvcr (s'.getReg rn)
                proc := { proc with mem := s''.mem }
                processes := propagateVm processes proc
                threads := threads.set! idx { threads[idx]! with
                  cpu := s''
                  clearTid := threadClearTid
                  robustListHead := threadRobustHead
                  robustListLen := threadRobustLen
                  rseqArea := threadRseqArea
                  tpidrEl0 := threadTpidrEl0
                  tpidr2El0 := threadTpidr2
                  scxtnumEl0 := threadScxtnum
                  rseqLen := threadRseqLen
                  rseqSig := threadRseqSig
                  signals := threadSignals
                  sigMeta := threadSigMeta
                  sigQueue := threadSigQueue
                  altStack := threadAlt
                  waitingFutex := threadWaiting
                  waitingWait4 := threadWait4
                  waitingWaitid := threadWaitid
                  waitingPipeRead := threadPipeRead
                  restartPc := threadRestartPc }
                current := (idx + 1) % threads.size
            | .tco | .dit | .ssbs =>
                let v := s'.getReg rn
                let s'' :=
                  if id == .tco then
                    { s' with tco := (v &&& spsrTcoBit) != 0 }
                  else if id == .dit then
                    { s' with dit := (v &&& spsrDitBit) != 0 }
                  else
                    { s' with ssbs := (v &&& spsrSsbsBit) != 0 }
                proc := { proc with mem := s''.mem }
                processes := propagateVm processes proc
                threads := threads.set! idx { threads[idx]! with
                  cpu := s''
                  clearTid := threadClearTid
                  robustListHead := threadRobustHead
                  robustListLen := threadRobustLen
                  rseqArea := threadRseqArea
                  tpidrEl0 := threadTpidrEl0
                  tpidr2El0 := threadTpidr2
                  scxtnumEl0 := threadScxtnum
                  rseqLen := threadRseqLen
                  rseqSig := threadRseqSig
                  signals := threadSignals
                  sigMeta := threadSigMeta
                  sigQueue := threadSigQueue
                  altStack := threadAlt
                  waitingFutex := threadWaiting
                  waitingWait4 := threadWait4
                  waitingWaitid := threadWaitid
                  waitingPipeRead := threadPipeRead
                  restartPc := threadRestartPc }
                current := (idx + 1) % threads.size
            | .tpidrEl0 | .tpidr2El0 | .scxtnumEl0 =>
                if id == .scxtnumEl0 then
                  threadScxtnum := s'.getReg rn
                else if id == .tpidr2El0 then
                  threadTpidr2 := s'.getReg rn
                else
                  threadTpidrEl0 := s'.getReg rn
                proc := { proc with mem := s'.mem }
                processes := propagateVm processes proc
                threads := threads.set! idx { threads[idx]! with
                  cpu := s'
                  clearTid := threadClearTid
                  robustListHead := threadRobustHead
                  robustListLen := threadRobustLen
                  rseqArea := threadRseqArea
                  tpidrEl0 := threadTpidrEl0
                  tpidr2El0 := threadTpidr2
                  scxtnumEl0 := threadScxtnum
                  rseqLen := threadRseqLen
                  rseqSig := threadRseqSig
                  signals := threadSignals
                  sigMeta := threadSigMeta
                  sigQueue := threadSigQueue
                  altStack := threadAlt
                  waitingFutex := threadWaiting
                  waitingWait4 := threadWait4
                  waitingWaitid := threadWaitid
                  waitingPipeRead := threadPipeRead
                  restartPc := threadRestartPc }
                current := (idx + 1) % threads.size
            | _ =>
                IO.eprintln s!"arm64-run: unsupported MSR system register {repr id}"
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
        | .tlbip _ _ _ _ _ =>
            IO.eprintln "arm64-run: TLBIP is not supported by the user-mode runner"
            return 1
        | .tlbipOp _ _ _ _ _ =>
            IO.eprintln "arm64-run: TLBIP is not supported by the user-mode runner"
            return 1
        | .dcZva s' rt =>
            let s'' := dcZvaState s' rt
            proc := { proc with mem := s''.mem }
            processes := propagateVm processes proc
            threads := threads.set! idx { threads[idx]! with
              cpu := s''
              clearTid := threadClearTid
              robustListHead := threadRobustHead
              robustListLen := threadRobustLen
              rseqArea := threadRseqArea
              tpidrEl0 := threadTpidrEl0
              tpidr2El0 := threadTpidr2
              scxtnumEl0 := threadScxtnum
              rseqLen := threadRseqLen
              rseqSig := threadRseqSig
              signals := threadSignals
              sigMeta := threadSigMeta
              sigQueue := threadSigQueue
              altStack := threadAlt
              waitingFutex := threadWaiting
              waitingWait4 := threadWait4
              waitingWaitid := threadWaitid
              waitingPipeRead := threadPipeRead
              restartPc := threadRestartPc }
            current := (idx + 1) % threads.size
        | .dcSetWay s' op rt =>
            if dcIsSetWayOp op || dcCacheEl0Privileged op then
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
              proc := { proc with mem := st.mem }
              processes := propagateVm processes proc
              threads := threads.set! idx { threads[idx]! with
                cpu := st
                clearTid := threadClearTid
                robustListHead := threadRobustHead
                robustListLen := threadRobustLen
                rseqArea := threadRseqArea
                tpidrEl0 := threadTpidrEl0
                tpidr2El0 := threadTpidr2
                scxtnumEl0 := threadScxtnum
                rseqLen := threadRseqLen
                rseqSig := threadRseqSig
                signals := threadSignals
                sigMeta := threadSigMeta
                sigQueue := threadSigQueue
                altStack := threadAlt
                waitingFutex := threadWaiting
                waitingWait4 := threadWait4
                waitingWaitid := threadWaitid
                waitingPipeRead := threadPipeRead
                restartPc := threadRestartPc }
              current := (idx + 1) % threads.size
            else
              let s'' :=
                if op == 14 then dcGvaState s' rt
                else if op == 15 then dcGzvaState s' rt
                else s'
              proc := { proc with mem := s''.mem }
              processes := propagateVm processes proc
              threads := threads.set! idx { threads[idx]! with
                cpu := s''
                clearTid := threadClearTid
                robustListHead := threadRobustHead
                robustListLen := threadRobustLen
                rseqArea := threadRseqArea
                tpidrEl0 := threadTpidrEl0
                tpidr2El0 := threadTpidr2
                scxtnumEl0 := threadScxtnum
                rseqLen := threadRseqLen
                rseqSig := threadRseqSig
                signals := threadSignals
                sigMeta := threadSigMeta
                sigQueue := threadSigQueue
                altStack := threadAlt
                waitingFutex := threadWaiting
                waitingWait4 := threadWait4
                waitingWaitid := threadWaitid
                waitingPipeRead := threadPipeRead
                restartPc := threadRestartPc }
              current := (idx + 1) % threads.size
        | .wait s' _ _ =>
            proc := { proc with mem := s'.mem }
            processes := propagateVm processes proc
            threads := threads.set! idx { threads[idx]! with
              cpu := s'
              clearTid := threadClearTid
              robustListHead := threadRobustHead
              robustListLen := threadRobustLen
              rseqArea := threadRseqArea
              tpidrEl0 := threadTpidrEl0
              tpidr2El0 := threadTpidr2
              scxtnumEl0 := threadScxtnum
              rseqLen := threadRseqLen
              rseqSig := threadRseqSig
              signals := threadSignals
              sigMeta := threadSigMeta
              sigQueue := threadSigQueue
              altStack := threadAlt
              waitingFutex := threadWaiting
              waitingWait4 := threadWait4
              waitingWaitid := threadWaitid
              waitingPipeRead := threadPipeRead
              restartPc := threadRestartPc }
            current := (idx + 1) % threads.size
        | .gcs _ _ =>
            IO.eprintln "arm64-run: GCS requires the system-state executor"
            return 1
        | .svc s' _ =>
            let mut doExitThread := false
            let mut doExitGroup := false
            let mut exitGroupCode : UInt32 := 0
            let mut waitOn : Option (UInt64 × UInt64) := none
            let mut wait4On : Option Wait4Request := none
            let mut waitidOn : Option WaitidRequest := none
            let mut pipeReadOn : Option PipeReadRequest := none
            let nr := s'.getReg (x 8)
            if nr == Linux.sysGetcwd then
              let buf := s'.getReg (x 0)
              let size := s'.getReg (x 1)
              let path := if proc.cwd == "" || proc.cwd == "." then "/" else "/" ++ proc.cwd
              let bytes := path.toUTF8.toList ++ [0]
              if buf == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else if size == 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if size.toNat < bytes.length then
                st := s'.setReg (x 0) (errnoValue erange)
              else
                let mem := fdWriteBytesAt s'.mem buf bytes
                st := { (s'.setReg (x 0) (UInt64.ofNat bytes.length)) with mem := mem }
            else if nr == Linux.sysChdir then
              let pathPtr := s'.getReg (x 0)
              match readCStringMem s'.mem pathPtr with
              | none => st := s'.setReg (x 0) (errnoValue efault)
              | some raw =>
                  if raw == "" then
                    st := s'.setReg (x 0) (errnoValue enoent)
                  else
                    let resolved := resolvePathR proc.cwd symlinks raw
                    if dirExistsR dirs resolved then
                      if procPermAllowsAtR proc fsModes fsOwners resolved true permExec then
                        proc := { proc with cwd := resolved }
                        st := s'.setReg (x 0) 0
                      else
                        st := s'.setReg (x 0) (errnoValue eacces)
                    else if pathExistsForDir fsFiles dirs symlinks resolved then
                      st := s'.setReg (x 0) (errnoValue enotdir)
                    else
                      st := s'.setReg (x 0) (errnoValue enoent)
            else if nr == Linux.sysFaccessat then
              let dirfd := s'.getReg (x 0)
              let pathPtr := s'.getReg (x 1)
              let mode := s'.getReg (x 2)
              let _ := dirfd
              if (mode &&& ~~~faccessModeMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                match readCStringMem s'.mem pathPtr with
                | none => st := s'.setReg (x 0) (errnoValue efault)
                | some raw =>
                    let want := mode.toUInt32 &&& 7
                    let resolved := resolvePathR proc.cwd symlinks raw
                    if dirExistsR dirs resolved then
                      if procPermAllowsAtR proc fsModes fsOwners resolved true want then
                        st := s'.setReg (x 0) 0
                      else
                        st := s'.setReg (x 0) (errnoValue eacces)
                    else if (fsFind? fsFiles resolved).isSome then
                      if procPermAllowsAtR proc fsModes fsOwners resolved false want then
                        st := s'.setReg (x 0) 0
                      else
                        st := s'.setReg (x 0) (errnoValue eacces)
                    else
                      st := s'.setReg (x 0) (errnoValue enoent)
            else if nr == Linux.sysFchdir then
              let fd := s'.getReg (x 0)
              match proc.fds.lookup fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some entry =>
                  match entry.kind with
                  | .file fileId =>
                      match openFileLookup? openFiles fileId with
                      | none => st := s'.setReg (x 0) (errnoValue ebadf)
                      | some desc =>
                          if desc.isDir then
                            if procPermAllowsAtR proc fsModes fsOwners desc.path true permExec then
                              proc := { proc with cwd := desc.path }
                              st := s'.setReg (x 0) 0
                            else
                              st := s'.setReg (x 0) (errnoValue eacces)
                          else
                            st := s'.setReg (x 0) (errnoValue enotdir)
                  | _ => st := s'.setReg (x 0) (errnoValue ebadf)
            else if nr == Linux.sysFchmod then
              let fd := s'.getReg (x 0)
              let mode := s'.getReg (x 1)
              if (mode &&& ~~~(statPermMask.toUInt64)) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                match proc.fds.lookup fd with
                | none => st := s'.setReg (x 0) (errnoValue ebadf)
                | some entry =>
                    match entry.kind with
                    | .file fileId =>
                        match openFileLookup? openFiles fileId with
                        | none => st := s'.setReg (x 0) (errnoValue ebadf)
                        | some desc =>
                            if proc.fsuid != 0 then
                              st := s'.setReg (x 0) (errnoValue eperm)
                            else
                              fsModes := fsModeSet fsModes desc.path mode.toUInt32
                              inotifies := inotifyNotifyObjectR inotifies desc.path inAttrib
                              st := s'.setReg (x 0) 0
                    | _ => st := s'.setReg (x 0) (errnoValue ebadf)
            else if nr == Linux.sysFchmodat then
              let dirfd := s'.getReg (x 0)
              let pathPtr := s'.getReg (x 1)
              let mode := s'.getReg (x 2)
              let _ := dirfd
              if (mode &&& ~~~(statPermMask.toUInt64)) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                match readCStringMem s'.mem pathPtr with
                | none => st := s'.setReg (x 0) (errnoValue efault)
                | some raw =>
                    let resolved := resolvePathR proc.cwd symlinks raw
                    if !(dirExistsR dirs resolved ||
                        pathExistsForDir fsFiles dirs symlinks resolved) then
                      st := s'.setReg (x 0) (errnoValue enoent)
                    else if proc.fsuid != 0 then
                      st := s'.setReg (x 0) (errnoValue eperm)
                    else
                      fsModes := fsModeSet fsModes resolved mode.toUInt32
                      inotifies := inotifyNotifyObjectR inotifies resolved inAttrib
                      st := s'.setReg (x 0) 0
            else if nr == Linux.sysFchmodat2 then
              let dirfd := s'.getReg (x 0)
              let pathPtr := s'.getReg (x 1)
              let mode := s'.getReg (x 2)
              let flags := s'.getReg (x 3)
              if (flags &&& ~~~Linux.fchmodat2SupportedFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if pathPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                match readCStringMem s'.mem pathPtr with
                | none => st := s'.setReg (x 0) (errnoValue efault)
                | some raw =>
                    if raw == "" then
                      if (flags &&& Linux.atEmptyPath) == 0 then
                        st := s'.setReg (x 0) (errnoValue enoent)
                      else
                        match proc.fds.lookup dirfd with
                        | none => st := s'.setReg (x 0) (errnoValue ebadf)
                        | some entry =>
                            match entry.kind with
                            | .file fileId =>
                                match openFileLookup? openFiles fileId with
                                | none => st := s'.setReg (x 0) (errnoValue ebadf)
                                | some desc =>
                                    if !(dirExistsR dirs desc.path ||
                                        pathExistsForDir fsFiles dirs symlinks desc.path) then
                                      st := s'.setReg (x 0) (errnoValue enoent)
                                    else if proc.fsuid != 0 then
                                      st := s'.setReg (x 0) (errnoValue eperm)
                                    else
                                      fsModes := fsModeSet fsModes desc.path mode.toUInt32
                                      inotifies := inotifyNotifyObjectR inotifies desc.path inAttrib
                                      st := s'.setReg (x 0) 0
                            | _ => st := s'.setReg (x 0) (errnoValue ebadf)
                    else
                      let baseRes : Except UInt64 String :=
                        if raw.startsWith "/" || dirfd == Linux.atFdcwd then
                          .ok proc.cwd
                        else
                          match proc.fds.lookup dirfd with
                          | none => .error Linux.ebadf
                          | some entry =>
                              match entry.kind with
                              | .file fileId =>
                                  match openFileLookup? openFiles fileId with
                                  | none => .error Linux.ebadf
                                  | some desc =>
                                      if desc.isDir then .ok desc.path
                                      else .error Linux.enotdir
                              | _ => .error Linux.enotdir
                      match baseRes with
                      | .error e => st := s'.setReg (x 0) (errnoValue e)
                      | .ok base =>
                          if (flags &&& Linux.atSymlinkNofollow) != 0 then
                            let path := stripTrailingSlash (resolvePathWithCwd base raw)
                            if symlinks.any (fun e => e.1 == path) then
                              st := s'.setReg (x 0) (errnoValue eopnotsupp)
                            else if !(dirExistsR dirs path ||
                                pathExistsForDir fsFiles dirs symlinks path) then
                              st := s'.setReg (x 0) (errnoValue enoent)
                            else if proc.fsuid != 0 then
                              st := s'.setReg (x 0) (errnoValue eperm)
                            else
                              fsModes := fsModeSet fsModes path mode.toUInt32
                              inotifies := inotifyNotifyObjectR inotifies path inAttrib
                              st := s'.setReg (x 0) 0
                          else
                            let resolved := resolvePathR base symlinks raw
                            if !(dirExistsR dirs resolved ||
                                pathExistsForDir fsFiles dirs symlinks resolved) then
                              st := s'.setReg (x 0) (errnoValue enoent)
                            else if proc.fsuid != 0 then
                              st := s'.setReg (x 0) (errnoValue eperm)
                            else
                              fsModes := fsModeSet fsModes resolved mode.toUInt32
                              inotifies := inotifyNotifyObjectR inotifies resolved inAttrib
                              st := s'.setReg (x 0) 0
            else if nr == Linux.sysFchown then
              let fd := s'.getReg (x 0)
              let owner := s'.getReg (x 1)
              let group := s'.getReg (x 2)
              match proc.fds.lookup fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some entry =>
                  match entry.kind with
                  | .file fileId =>
                      match openFileLookup? openFiles fileId with
                      | none => st := s'.setReg (x 0) (errnoValue ebadf)
                      | some desc =>
                          if !(dirExistsR dirs desc.path ||
                              pathExistsForDir fsFiles dirs symlinks desc.path) then
                            st := s'.setReg (x 0) (errnoValue enoent)
                          else
                            let (owners', res) := chownApplyR proc fsOwners desc.path owner group
                            fsOwners := owners'
                            st := s'.setReg (x 0) res
                  | _ => st := s'.setReg (x 0) (errnoValue ebadf)
            else if nr == Linux.sysFchownat then
              let dirfd := s'.getReg (x 0)
              let pathPtr := s'.getReg (x 1)
              let owner := s'.getReg (x 2)
              let group := s'.getReg (x 3)
              let flags := s'.getReg (x 4)
              if (flags &&& ~~~(Linux.atSymlinkNofollow ||| Linux.atEmptyPath)) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if pathPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                match readCStringMem s'.mem pathPtr with
                | none => st := s'.setReg (x 0) (errnoValue efault)
                | some raw =>
                    if raw == "" then
                      if (flags &&& Linux.atEmptyPath) == 0 then
                        st := s'.setReg (x 0) (errnoValue enoent)
                      else
                        match proc.fds.lookup dirfd with
                        | none => st := s'.setReg (x 0) (errnoValue ebadf)
                        | some entry =>
                            match entry.kind with
                            | .file fileId =>
                                match openFileLookup? openFiles fileId with
                                | none => st := s'.setReg (x 0) (errnoValue ebadf)
                                | some desc =>
                                    if !(dirExistsR dirs desc.path ||
                                        pathExistsForDir fsFiles dirs symlinks desc.path) then
                                      st := s'.setReg (x 0) (errnoValue enoent)
                                    else
                                      let (owners', res) :=
                                        chownApplyR proc fsOwners desc.path owner group
                                      fsOwners := owners'
                                      st := s'.setReg (x 0) res
                            | _ => st := s'.setReg (x 0) (errnoValue ebadf)
                    else
                      let baseRes : Except UInt64 String :=
                        if raw.startsWith "/" || dirfd == Linux.atFdcwd then
                          .ok proc.cwd
                        else runnerDirfdBaseR proc openFiles dirfd
                      match baseRes with
                      | .error e => st := s'.setReg (x 0) (errnoValue e)
                      | .ok base =>
                          if (flags &&& Linux.atSymlinkNofollow) != 0 then
                            let path := stripTrailingSlash (resolvePathWithCwd base raw)
                            if symlinks.any (fun e => e.1 == path) then
                              let (owners', res) := chownApplyR proc fsOwners path owner group
                              fsOwners := owners'
                              st := s'.setReg (x 0) res
                            else if !(dirExistsR dirs path ||
                                pathExistsForDir fsFiles dirs symlinks path) then
                              st := s'.setReg (x 0) (errnoValue enoent)
                            else
                              let (owners', res) := chownApplyR proc fsOwners path owner group
                              fsOwners := owners'
                              st := s'.setReg (x 0) res
                          else
                            let resolved := resolvePathR base symlinks raw
                            if !(dirExistsR dirs resolved ||
                                pathExistsForDir fsFiles dirs symlinks resolved) then
                              st := s'.setReg (x 0) (errnoValue enoent)
                            else
                              let (owners', res) := chownApplyR proc fsOwners resolved owner group
                              fsOwners := owners'
                              st := s'.setReg (x 0) res
            else if nr == Linux.sysFstat then
              let fd := s'.getReg (x 0)
              let statbuf := s'.getReg (x 1)
              if statbuf == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                match proc.fds.lookup fd with
                | none => st := s'.setReg (x 0) (errnoValue ebadf)
                | some entry =>
                    match entry.kind with
                    | .file fileId =>
                        match openFileLookup? openFiles fileId with
                        | none => st := s'.setReg (x 0) (errnoValue ebadf)
                        | some desc =>
                            if desc.isDir then
                              let (ou, og) := fsOwnerOf fsOwners desc.path
                              let mem := writeDirStatStruct s'.mem statbuf
                                (fsModeOf fsModes desc.path true) ou.toUInt32 og.toUInt32
                              st := { (s'.setReg (x 0) 0) with mem := mem }
                            else
                              do
                                let (fs1, contentOpt) ← ensureFsFile fsFiles desc.path
                                match contentOpt with
                                | none => st := s'.setReg (x 0) (errnoValue enoent)
                                | some content =>
                                    fsFiles := fs1
                                    let (ou, og) := fsOwnerOf fsOwners desc.path
                                    let mem := writeFileStatStruct s'.mem statbuf content.size
                                      (fsModeOf fsModes desc.path false) ou.toUInt32 og.toUInt32
                                    st := { (s'.setReg (x 0) 0) with mem := mem }
                    | _ => st := s'.setReg (x 0) (errnoValue ebadf)
            else if nr == Linux.sysFaccessat2 then
              let dirfd := s'.getReg (x 0)
              let pathPtr := s'.getReg (x 1)
              let mode := s'.getReg (x 2)
              let flags := s'.getReg (x 3)
              if (mode &&& ~~~faccessModeMask) != 0 ||
                  (flags &&& ~~~faccessat2SupportedFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                match readCStringMem s'.mem pathPtr with
                | none => st := s'.setReg (x 0) (errnoValue efault)
                | some raw =>
                    let want := mode.toUInt32 &&& 7
                    if raw == "" then
                      if (flags &&& atEmptyPath) == 0 then
                        st := s'.setReg (x 0) (errnoValue enoent)
                      else
                        match proc.fds.lookup dirfd with
                        | none => st := s'.setReg (x 0) (errnoValue ebadf)
                        | some entry =>
                            match entry.kind with
                            | .file fileId =>
                                match openFileLookup? openFiles fileId with
                                | none => st := s'.setReg (x 0) (errnoValue ebadf)
                                | some desc =>
                                    if procPermAllowsAtR proc fsModes fsOwners desc.path desc.isDir want then
                                      st := s'.setReg (x 0) 0
                                    else
                                      st := s'.setReg (x 0) (errnoValue eacces)
                            | _ => st := s'.setReg (x 0) 0
                    else if (flags &&& atSymlinkNofollow) != 0 then
                      let path := stripTrailingSlash (resolvePathWithCwd proc.cwd raw)
                      if symlinks.any (fun e => e.1 == path) then
                        if procPermAllowsModeR proc fsOwners path 0x1FF want then
                          st := s'.setReg (x 0) 0
                        else
                          st := s'.setReg (x 0) (errnoValue eacces)
                      else if dirExistsR dirs path then
                        if procPermAllowsAtR proc fsModes fsOwners path true want then
                          st := s'.setReg (x 0) 0
                        else
                          st := s'.setReg (x 0) (errnoValue eacces)
                      else if (fsFind? fsFiles path).isSome then
                        if procPermAllowsAtR proc fsModes fsOwners path false want then
                          st := s'.setReg (x 0) 0
                        else
                          st := s'.setReg (x 0) (errnoValue eacces)
                      else
                        st := s'.setReg (x 0) (errnoValue enoent)
                    else
                      let resolved := resolvePathR proc.cwd symlinks raw
                      if dirExistsR dirs resolved then
                        if procPermAllowsAtR proc fsModes fsOwners resolved true want then
                          st := s'.setReg (x 0) 0
                        else
                          st := s'.setReg (x 0) (errnoValue eacces)
                      else if (fsFind? fsFiles resolved).isSome then
                        if procPermAllowsAtR proc fsModes fsOwners resolved false want then
                          st := s'.setReg (x 0) 0
                        else
                          st := s'.setReg (x 0) (errnoValue eacces)
                      else
                        st := s'.setReg (x 0) (errnoValue enoent)
            else if nr == Linux.sysPwritev then
              let fd := s'.getReg (x 0)
              let iov := s'.getReg (x 1)
              let iovcnt := (s'.getReg (x 2)).toNat
              let offset := s'.getReg (x 3)
              match parseIovecEntries s'.mem iov iovcnt with
              | none => st := s'.setReg (x 0) (errnoValue einval)
              | some (entries, _) =>
                  match proc.fds.lookup fd with
                  | none => st := s'.setReg (x 0) (errnoValue ebadf)
                  | some entry =>
                      match entry.kind with
                      | .file fileId =>
                          match openFileLookup? openFiles fileId with
                          | none => st := s'.setReg (x 0) (errnoValue ebadf)
                          | some desc =>
                              if !desc.writable then
                                st := s'.setReg (x 0) (errnoValue ebadf)
                              else if offset >= 0x8000000000000000 then
                                st := s'.setReg (x 0) (errnoValue einval)
                              else
                                match fsFind? fsFiles desc.path with
                                | none => st := s'.setReg (x 0) (errnoValue ebadf)
                                | some content =>
                                    let bytes := gatherIovecBytes s'.mem entries
                                    if bytes.size == 0 then
                                      st := s'.setReg (x 0) 0
                                    else
                                      let writeOffset :=
                                        if (desc.statusFlags &&& oAppend) != 0 then content.size
                                        else offset.toNat
                                      if (desc.seals &&& (fSealWrite ||| fSealFutureWrite)) != 0 then
                                        st := s'.setReg (x 0) (errnoValue eperm)
                                      else if writeOffset + bytes.size > content.size &&
                                          (desc.seals &&& fSealGrow) != 0 then
                                        st := s'.setReg (x 0) (errnoValue eperm)
                                      else
                                        fsFiles := fsSet fsFiles desc.path (arrayWriteAt content writeOffset bytes)
                                        st := s'.setReg (x 0) (UInt64.ofNat bytes.size)
                      | _ => st := s'.setReg (x 0) (errnoValue espipe)
            else if nr == Linux.sysPwritev2 then
              let fd := s'.getReg (x 0)
              let iov := s'.getReg (x 1)
              let iovcnt := (s'.getReg (x 2)).toNat
              let offset := s'.getReg (x 3)
              let f5 := s'.getReg (x 5)
              let flags := if f5 != 0 then f5 else s'.getReg (x 4)
              if (flags &&& ~~~rwfSupportedMask) != 0 then
                st := s'.setReg (x 0) (errnoValue eopnotsupp)
              else if offset != 0xFFFFFFFFFFFFFFFF && offset >= 0x8000000000000000 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                match parseIovecEntries s'.mem iov iovcnt with
                | none => st := s'.setReg (x 0) (errnoValue einval)
                | some (entries, _) =>
                    match proc.fds.lookup fd with
                    | none => st := s'.setReg (x 0) (errnoValue ebadf)
                    | some entry =>
                        match entry.kind with
                        | .file fileId =>
                            match openFileLookup? openFiles fileId with
                            | none => st := s'.setReg (x 0) (errnoValue ebadf)
                            | some desc =>
                                if !desc.writable then
                                  st := s'.setReg (x 0) (errnoValue ebadf)
                                else
                                  match fsFind? fsFiles desc.path with
                                  | none => st := s'.setReg (x 0) (errnoValue ebadf)
                                  | some content =>
                                      let bytes := gatherIovecBytes s'.mem entries
                                      if bytes.size == 0 then
                                        st := s'.setReg (x 0) 0
                                      else
                                        let useCurrent := offset == 0xFFFFFFFFFFFFFFFF
                                        let writeOffset :=
                                          if (flags &&& rwfAppend) != 0 then content.size
                                          else if (desc.statusFlags &&& oAppend) != 0 then content.size
                                          else if useCurrent then desc.offset
                                          else offset.toNat
                                        if (desc.seals &&& (fSealWrite ||| fSealFutureWrite)) != 0 then
                                          st := s'.setReg (x 0) (errnoValue eperm)
                                        else if writeOffset + bytes.size > content.size &&
                                            (desc.seals &&& fSealGrow) != 0 then
                                          st := s'.setReg (x 0) (errnoValue eperm)
                                        else
                                          fsFiles := fsSet fsFiles desc.path
                                            (arrayWriteAt content writeOffset bytes)
                                          inotifies := inotifyNotifyObjectR inotifies desc.path inModify
                                          if useCurrent then
                                            openFiles := openFileSet openFiles fileId
                                              { desc with offset := writeOffset + bytes.size }
                                          st := s'.setReg (x 0) (UInt64.ofNat bytes.size)
                        | _ => st := s'.setReg (x 0) (errnoValue espipe)
            else if nr == Linux.sysPwrite64 then
              let fd := s'.getReg (x 0)
              let buf := s'.getReg (x 1)
              let count := min (s'.getReg (x 2)).toNat 16_777_216
              let offset := s'.getReg (x 3)
              match proc.fds.lookup fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some entry =>
                  match entry.kind with
                  | .file fileId =>
                      match openFileLookup? openFiles fileId with
                      | none => st := s'.setReg (x 0) (errnoValue ebadf)
                      | some desc =>
                          if !desc.writable then
                            st := s'.setReg (x 0) (errnoValue ebadf)
                          else if offset >= 0x8000000000000000 then
                            st := s'.setReg (x 0) (errnoValue einval)
                          else
                            match fsFind? fsFiles desc.path with
                            | none => st := s'.setReg (x 0) (errnoValue ebadf)
                            | some content =>
                                if count == 0 then
                                  st := s'.setReg (x 0) 0
                                else
                                  let data := readMemBytes s'.mem buf count
                                  let writeOffset :=
                                    if (desc.statusFlags &&& oAppend) != 0 then content.size
                                    else offset.toNat
                                  if (desc.seals &&& (fSealWrite ||| fSealFutureWrite)) != 0 then
                                    st := s'.setReg (x 0) (errnoValue eperm)
                                  else if writeOffset + data.size > content.size &&
                                      (desc.seals &&& fSealGrow) != 0 then
                                    st := s'.setReg (x 0) (errnoValue eperm)
                                  else
                                    fsFiles := fsSet fsFiles desc.path (arrayWriteAt content writeOffset data)
                                    st := s'.setReg (x 0) (UInt64.ofNat count)
                  | _ => st := s'.setReg (x 0) (errnoValue espipe)
            else if nr == Linux.sysWrite then
              let fd := s'.getReg (x 0)
              let buf := s'.getReg (x 1)
              let count := min (s'.getReg (x 2)).toNat 16_777_216
              match proc.fds.lookup fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some entry =>
                  match entry.kind with
                  | .pidfd _ => st := s'.setReg (x 0) (errnoValue ebadf)
                  | .ruleset _ => st := s'.setReg (x 0) (errnoValue ebadf)
                  | .ioUring _ => st := s'.setReg (x 0) (errnoValue ebadf)
                  | .fsContext _ => st := s'.setReg (x 0) (errnoValue ebadf)
                  | .mount _ => st := s'.setReg (x 0) (errnoValue ebadf)
                  | .mqueue _ => st := s'.setReg (x 0) (errnoValue ebadf)
                  | .fanotify _ => st := s'.setReg (x 0) (errnoValue ebadf)
                  | .userfaultfd _ => st := s'.setReg (x 0) (errnoValue ebadf)
                  | .bpf _ => st := s'.setReg (x 0) (errnoValue ebadf)
                  | .perf _ => st := s'.setReg (x 0) (errnoValue ebadf)
                  | .stdout =>
                      writeFd 1 (ByteArray.mk (readMemBytes s'.mem buf count))
                      st := s'.setReg (x 0) (UInt64.ofNat count)
                  | .stderr =>
                      writeFd 2 (ByteArray.mk (readMemBytes s'.mem buf count))
                      st := s'.setReg (x 0) (UInt64.ofNat count)
                  | .file fileId =>
                      match openFileLookup? openFiles fileId with
                      | none => st := s'.setReg (x 0) (errnoValue ebadf)
                      | some desc =>
                          if !desc.writable then
                            st := s'.setReg (x 0) (errnoValue ebadf)
                          else
                            match fsFind? fsFiles desc.path with
                            | none => st := s'.setReg (x 0) (errnoValue ebadf)
                            | some content =>
                                let data := readMemBytes s'.mem buf count
                                let writeOffset :=
                                  if (desc.statusFlags &&& oAppend) != 0 then content.size
                                  else desc.offset
                                if data.size != 0 &&
                                    (desc.seals &&& (fSealWrite ||| fSealFutureWrite)) != 0 then
                                  st := s'.setReg (x 0) (errnoValue eperm)
                                else if data.size != 0 &&
                                    writeOffset + data.size > content.size &&
                                    (desc.seals &&& fSealGrow) != 0 then
                                  st := s'.setReg (x 0) (errnoValue eperm)
                                else
                                  fsFiles := fsSet fsFiles desc.path (arrayWriteAt content writeOffset data)
                                  inotifies := inotifyNotifyObjectR inotifies desc.path inModify
                                  openFiles := openFileSet openFiles fileId
                                    { desc with offset := writeOffset + data.size }
                                  st := s'.setReg (x 0) (UInt64.ofNat count)
                  | .eventfd eventId =>
                      match eventFdLookup? eventfds eventId with
                      | none => st := s'.setReg (x 0) (errnoValue ebadf)
                      | some ef =>
                          if count < 8 then
                            st := s'.setReg (x 0) (errnoValue einval)
                          else
                            let value := s'.mem.read64 buf
                            let newCounter := ef.counter + value
                            if value == 0xFFFFFFFFFFFFFFFF then
                              st := s'.setReg (x 0) (errnoValue einval)
                            else if newCounter < ef.counter || newCounter > 0xFFFFFFFFFFFFFFFE then
                              st := s'.setReg (x 0) (errnoValue eagain)
                            else
                              eventfds := eventFdSet eventfds eventId { ef with counter := newCounter }
                              st := s'.setReg (x 0) 8
                  | .epoll _ =>
                      st := s'.setReg (x 0) (errnoValue ebadf)
                  | .signalfd _ =>
                      st := s'.setReg (x 0) (errnoValue einval)
                  | .timerfd _ =>
                      st := s'.setReg (x 0) (errnoValue einval)
                  | .inotify _ =>
                      st := s'.setReg (x 0) (errnoValue ebadf)
                  | .socket socketId =>
                      match socketLookup? sockets socketId with
                      | none => st := s'.setReg (x 0) (errnoValue ebadf)
                      | some stSock =>
                          if stSock.writeShutdown then
                            st := s'.setReg (x 0) (errnoValue epipe)
                          else
                            match stSock.peerId with
                            | none => st := s'.setReg (x 0) (errnoValue enotconn)
                            | some peerId =>
                                if !socketRefExistsR processes peerId then
                                  st := s'.setReg (x 0) (errnoValue epipe)
                                else
                                  match socketLookup? sockets peerId with
                                  | none => st := s'.setReg (x 0) (errnoValue epipe)
                                  | some peerSt =>
                                      let data := (readMemBytes s'.mem buf count).toList
                                      sockets := socketSet sockets peerId
                                        { peerSt with recvQueue := peerSt.recvQueue ++ data }
                                      st := s'.setReg (x 0) (UInt64.ofNat count)
                  | .stdin | .pipeRead _ =>
                      st := s'.setReg (x 0) (errnoValue ebadf)
                  | .pipeWrite pipeId =>
                      if !pipeHasReader processes pipeId then
                        st := s'.setReg (x 0) (errnoValue epipe)
                      else
                        match pipeLookup? pipes pipeId with
                        | none => st := s'.setReg (x 0) (errnoValue ebadf)
                        | some bufPipe =>
                            let bytes := readMemBytes s'.mem buf count
                            pipes := pipeSet pipes pipeId (bufPipe ++ bytes)
                            wakePipes := true
                            st := s'.setReg (x 0) (UInt64.ofNat count)
            else if nr == Linux.sysWritev then
              let fd := s'.getReg (x 0)
              let iov := s'.getReg (x 1)
              let iovcnt := (s'.getReg (x 2)).toNat
              match parseIovecEntries s'.mem iov iovcnt with
              | none => st := s'.setReg (x 0) (errnoValue einval)
              | some (entries, _) =>
                  let bytes := gatherIovecBytes s'.mem entries
                  match proc.fds.lookup fd with
                  | none => st := s'.setReg (x 0) (errnoValue ebadf)
                  | some entry =>
                      match entry.kind with
                      | .pidfd _ => st := s'.setReg (x 0) (errnoValue ebadf)
                      | .ruleset _ => st := s'.setReg (x 0) (errnoValue ebadf)
                      | .ioUring _ => st := s'.setReg (x 0) (errnoValue ebadf)
                      | .fsContext _ => st := s'.setReg (x 0) (errnoValue ebadf)
                      | .mount _ => st := s'.setReg (x 0) (errnoValue ebadf)
                      | .mqueue _ => st := s'.setReg (x 0) (errnoValue ebadf)
                      | .fanotify _ => st := s'.setReg (x 0) (errnoValue ebadf)
                      | .userfaultfd _ => st := s'.setReg (x 0) (errnoValue ebadf)
                      | .bpf _ => st := s'.setReg (x 0) (errnoValue ebadf)
                      | .perf _ => st := s'.setReg (x 0) (errnoValue ebadf)
                      | .stdout =>
                          writeFd 1 (ByteArray.mk bytes)
                          st := s'.setReg (x 0) (UInt64.ofNat bytes.size)
                      | .stderr =>
                          writeFd 2 (ByteArray.mk bytes)
                          st := s'.setReg (x 0) (UInt64.ofNat bytes.size)
                      | .file fileId =>
                          match openFileLookup? openFiles fileId with
                          | none => st := s'.setReg (x 0) (errnoValue ebadf)
                          | some desc =>
                              if !desc.writable then
                                st := s'.setReg (x 0) (errnoValue ebadf)
                              else
                                match fsFind? fsFiles desc.path with
                                | none => st := s'.setReg (x 0) (errnoValue ebadf)
                                | some content =>
                                    let writeOffset :=
                                      if (desc.statusFlags &&& oAppend) != 0 then content.size
                                      else desc.offset
                                    fsFiles := fsSet fsFiles desc.path (arrayWriteAt content writeOffset bytes)
                                    openFiles := openFileSet openFiles fileId
                                      { desc with offset := writeOffset + bytes.size }
                                    st := s'.setReg (x 0) (UInt64.ofNat bytes.size)
                      | .stdin | .pipeRead _ =>
                          st := s'.setReg (x 0) (errnoValue ebadf)
                      | .eventfd _ | .epoll _ | .socket _ | .signalfd _ | .timerfd _ | .inotify _ =>
                          st := s'.setReg (x 0) (errnoValue ebadf)
                      | .pipeWrite pipeId =>
                          if !pipeHasReader processes pipeId then
                            st := s'.setReg (x 0) (errnoValue epipe)
                          else
                            match pipeLookup? pipes pipeId with
                            | none => st := s'.setReg (x 0) (errnoValue ebadf)
                            | some bufPipe =>
                                pipes := pipeSet pipes pipeId (bufPipe ++ bytes)
                                wakePipes := true
                                st := s'.setReg (x 0) (UInt64.ofNat bytes.size)
            else if nr == Linux.sysReadv then
              let fd := s'.getReg (x 0)
              let iov := s'.getReg (x 1)
              let iovcnt := (s'.getReg (x 2)).toNat
              match parseIovecEntries s'.mem iov iovcnt with
              | none => st := s'.setReg (x 0) (errnoValue einval)
              | some (entries, total) =>
                  match proc.fds.lookup fd with
                  | none => st := s'.setReg (x 0) (errnoValue ebadf)
                  | some entry =>
                      match entry.kind with
                      | .pidfd _ => st := s'.setReg (x 0) (errnoValue ebadf)
                      | .ruleset _ => st := s'.setReg (x 0) (errnoValue ebadf)
                      | .ioUring _ => st := s'.setReg (x 0) (errnoValue ebadf)
                      | .fsContext _ => st := s'.setReg (x 0) (errnoValue ebadf)
                      | .mount _ => st := s'.setReg (x 0) (errnoValue ebadf)
                      | .mqueue _ => st := s'.setReg (x 0) (errnoValue ebadf)
                      | .fanotify _ => st := s'.setReg (x 0) (errnoValue ebadf)
                      | .userfaultfd _ => st := s'.setReg (x 0) (errnoValue ebadf)
                      | .bpf _ => st := s'.setReg (x 0) (errnoValue ebadf)
                      | .perf _ => st := s'.setReg (x 0) (errnoValue ebadf)
                      | .stdin =>
                          do
                            let inp ← IO.getStdin
                            let bytes ← inp.read (USize.ofNat total)
                            let mut arr : Array UInt8 := Array.mkEmpty bytes.size
                            for i in [:bytes.size] do
                              arr := arr.push (bytes.get! i)
                            let (mem', got) := scatterPipeBytes s'.mem entries arr
                            st := { (s'.setReg (x 0) (UInt64.ofNat got)) with mem := mem' }
                      | .stdout | .stderr | .pipeWrite _ =>
                          st := s'.setReg (x 0) (errnoValue ebadf)
                      | .eventfd _ | .epoll _ | .socket _ | .signalfd _ | .timerfd _ | .inotify _ =>
                          st := s'.setReg (x 0) (errnoValue ebadf)
                      | .file fileId =>
                          match openFileLookup? openFiles fileId with
                          | none => st := s'.setReg (x 0) (errnoValue ebadf)
                          | some desc =>
                              if !desc.readable then
                                st := s'.setReg (x 0) (errnoValue ebadf)
                              else
                                do
                                  fsFiles := flushSharedPathRegions proc.mem proc.regions fsFiles desc.path
                                  match fsFind? fsFiles desc.path with
                                  | none => st := s'.setReg (x 0) (errnoValue ebadf)
                                  | some content =>
                                    if total == 0 || desc.offset >= content.size then
                                      st := s'.setReg (x 0) 0
                                    else
                                      let n := min total (content.size - desc.offset)
                                      let chunk := content.extract desc.offset (desc.offset + n)
                                      let (mem', got) := scatterPipeBytes s'.mem entries chunk
                                      openFiles := openFileSet openFiles fileId
                                        { desc with offset := desc.offset + got }
                                      st := { (s'.setReg (x 0) (UInt64.ofNat got)) with mem := mem' }
                      | .pipeRead pipeId =>
                          if total == 0 then
                            st := s'.setReg (x 0) 0
                          else
                            match pipeLookup? pipes pipeId with
                            | none => st := s'.setReg (x 0) (errnoValue ebadf)
                            | some bufPipe =>
                                if bufPipe.size == 0 then
                                  if pipeHasWriter processes pipeId then
                                    pipeReadOn := some { pipeId := pipeId, entries := entries, total := total }
                                    threadRestartPc := some (s'.pc - 4)
                                    st := s'
                                  else
                                    st := s'.setReg (x 0) 0
                                else
                                  let (mem', pipes', got) :=
                                    performPipeRead s'.mem entries pipes pipeId total
                                  pipes := pipes'
                                  st := { (s'.setReg (x 0) (UInt64.ofNat got)) with mem := mem' }
            else if nr == Linux.sysGetrandom then
              let buf := s'.getReg (x 0)
              let count := min (s'.getReg (x 1)).toNat 1_048_576
              let flags := s'.getReg (x 2)
              if !getrandomValidFlags flags then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let mut mem := s'.mem
                for i in [:count] do
                  mem := mem.write8 (buf + UInt64.ofNat i) (getrandomByte i)
                st := { (s'.setReg (x 0) (UInt64.ofNat count)) with mem := mem }
            else if nr == Linux.sysBrk then
              let req := s'.getReg (x 0)
              if req == 0 then
                st := s'.setReg (x 0) proc.brk
              else if req < 0x10000000 then
                st := s'.setReg (x 0) proc.brk
              else
                let heapBase : UInt64 := 0x10000000
                proc := { proc with
                  brk := req,
                  regions := proc.regions.filter (fun r => r.start != heapBase) ++
                    [{ start := heapBase, size := req - heapBase,
                       flags := pfReadBit ||| pfWriteBit }] }
                st := s'.setReg (x 0) proc.brk
            else if nr == Linux.sysMmap then
              let addr := s'.getReg (x 0)
              let len := s'.getReg (x 1)
              let prot := s'.getReg (x 2)
              let flags := s'.getReg (x 3)
              let fd := s'.getReg (x 4)
              let offset := s'.getReg (x 5)
              if (flags &&& mapAnonymous) != 0 then
                let size := ((if len == 0 then 1 else len) + 0xFFF) &&& ~~~(0xFFF : UInt64)
                let base := if addr != 0 then addr else proc.mmapNext
                proc := { proc with
                  mmapNext := (base + size + 0xFFF) &&& ~~~(0xFFF : UInt64),
                  regions := proc.regions ++
                    [{ start := base, size := size, flags := regionFlagsOfProt prot }] }
                st := s'.setReg (x 0) base
              else if (offset &&& 0xFFF) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                match proc.fds.lookup fd with
                | none => st := s'.setReg (x 0) (errnoValue ebadf)
                | some entry =>
                    match entry.kind with
                    | .file fileId =>
                        match openFileLookup? openFiles fileId with
                        | none => st := s'.setReg (x 0) (errnoValue ebadf)
                        | some desc =>
                            if (!desc.readable && (prot &&& protRead) != 0) ||
                                ((flags &&& mapShared) != 0 && (prot &&& protWrite) != 0 &&
                                  !desc.writable) then
                              st := s'.setReg (x 0) (errnoValue eacces)
                            else
                              do
                                fsFiles := flushSharedPathRegions proc.mem proc.regions fsFiles desc.path
                                match fsFind? fsFiles desc.path with
                                | none => st := s'.setReg (x 0) (errnoValue enoent)
                                | some content =>
                                    let requested := if len == 0 then 1 else len
                                    let size := (requested + 0xFFF) &&& ~~~(0xFFF : UInt64)
                                    let base := if addr != 0 then addr else proc.mmapNext
                                    let next := (base + size + 0xFFF) &&& ~~~(0xFFF : UInt64)
                                    let start := offset.toNat
                                    let lenNat := requested.toNat
                                    let mut mem := s'.mem
                                    for i in [:size.toNat] do
                                      let b :=
                                        if i < lenNat then
                                          let idx := start + i
                                          if idx < content.size then content[idx]! else 0
                                        else 0
                                      mem := mem.write8 (base + UInt64.ofNat i) b
                                    proc := { proc with
                                      mmapNext := next,
                                      regions := proc.regions ++
                                        [{ start := base, size := size, flags := regionFlagsOfProt prot,
                                           filePath := some desc.path, fileOffset := start,
                                           fileLen := lenNat,
                                           shared := (flags &&& mapShared) != 0 }] }
                                    st := { (s'.setReg (x 0) base) with mem := mem }
                    | _ => st := s'.setReg (x 0) (errnoValue ebadf)
            else if nr == Linux.sysMremap then
              let oldAddr := s'.getReg (x 0)
              let oldSize := s'.getReg (x 1)
              let newSize := s'.getReg (x 2)
              let flags := s'.getReg (x 3)
              let newAddr := s'.getReg (x 4)
              if (oldAddr &&& 0xFFF) != 0 || oldSize == 0 || newSize == 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if (flags &&& ~~~Linux.mremapSupportedFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if (flags &&& Linux.mremapFixed) != 0 &&
                  (flags &&& Linux.mremapMaymove) == 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if (flags &&& Linux.mremapFixed) != 0 &&
                  (newAddr == 0 || (newAddr &&& 0xFFF) != 0) then
                st := s'.setReg (x 0) (errnoValue einval)
              else if (flags &&& Linux.mremapDontunmap) != 0 &&
                  ((flags &&& Linux.mremapMaymove) == 0 || oldSize != newSize) then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let oldA := pageAlignUp oldSize
                let newA := pageAlignUp newSize
                if oldA > Linux.mremapMaxSize || newA > Linux.mremapMaxSize then
                  st := s'.setReg (x 0) (errnoValue enomem)
                else if (flags &&& Linux.mremapMaymove) == 0 then
                  if newA > oldA then
                    st := s'.setReg (x 0) (errnoValue enomem)
                  else
                    let mem :=
                      if newA < oldA then
                        zeroRangeR s'.mem (oldAddr + newA) (oldA - newA).toNat
                      else s'.mem
                    let regions :=
                      if newA < oldA then
                        unmapRegions proc.regions (oldAddr + newA) (oldAddr + oldA)
                      else proc.regions
                    proc := { proc with regions := regions }
                    st := { (s'.setReg (x 0) oldAddr) with mem := mem }
                else
                  let base0 :=
                    if (flags &&& Linux.mremapFixed) != 0 then newAddr else proc.mmapNext
                  let newBase :=
                    if (flags &&& Linux.mremapFixed) == 0 &&
                        oldAddr < base0 + newA && base0 < oldAddr + oldA then
                      pageAlignUp (oldAddr + oldA)
                    else base0
                  if (flags &&& Linux.mremapFixed) != 0 &&
                      oldAddr < newBase + newA && newBase < oldAddr + oldA then
                    st := s'.setReg (x 0) (errnoValue einval)
                  else
                    let copyN := (min oldA newA).toNat
                    let mem0 := zeroRangeR s'.mem newBase newA.toNat
                    let mem1 := copyRangeR s'.mem mem0 oldAddr newBase copyN
                    let mem := zeroRangeR mem1 oldAddr oldA.toNat
                    let next :=
                      if newBase >= proc.mmapNext then newBase + newA else proc.mmapNext
                    let oldFlags : UInt32 :=
                      match proc.regions.find? (fun (r : MemRegion) => r.contains oldAddr 1) with
                      | some r => r.flags
                      | none => pfReadBit ||| pfWriteBit
                    let newRegion : MemRegion :=
                      { start := newBase, size := newA, flags := oldFlags }
                    let keepOld := (flags &&& Linux.mremapDontunmap) != 0
                    let regions1 :=
                      if keepOld then proc.regions
                      else unmapRegions proc.regions oldAddr (oldAddr + oldA)
                    let regions2 :=
                      if (flags &&& Linux.mremapFixed) != 0 then
                        unmapRegions regions1 newBase (newBase + newA)
                      else regions1
                    proc := { proc with mmapNext := next, regions := regions2 ++ [newRegion] }
                    st := { (s'.setReg (x 0) newBase) with mem := mem }
            else if nr == Linux.sysMincore then
              let addr := s'.getReg (x 0)
              let len := s'.getReg (x 1)
              let vec := s'.getReg (x 2)
              if (addr &&& 0xFFF) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if len == 0 then
                st := s'.setReg (x 0) 0
              else if vec == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else if len > Linux.mincoreMaxLen then
                st := s'.setReg (x 0) (errnoValue enomem)
              else
                let pages := ((len + (Linux.mincorePageSize - 1)) / Linux.mincorePageSize).toNat
                let mem := Id.run do
                  let mut m := s'.mem
                  for i in [:pages] do
                    m := m.write8 (vec + UInt64.ofNat i) 1
                  return m
                st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysMunmap then
              let addr := s'.getReg (x 0)
              let len := s'.getReg (x 1)
              if (addr &&& 0xFFF) != 0 || len == 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let size := (len + 0xFFF) &&& ~~~(0xFFF : UInt64)
                let uEnd := addr + size
                fsFiles := flushSharedRegions proc.mem proc.regions fsFiles addr uEnd
                proc := { proc with regions := unmapRegions proc.regions addr uEnd }
                st := s'.setReg (x 0) 0
            else if nr == Linux.sysMprotect then
              st := s'.setReg (x 0) 0
            else if nr == Linux.sysMsync then
              let addr := s'.getReg (x 0)
              let len := s'.getReg (x 1)
              let flags := s'.getReg (x 2)
              if (addr &&& 0xFFF) != 0 ||
                  (flags &&& ~~~Linux.msyncSupportedFlagsMask) != 0 ||
                  ((flags &&& Linux.msAsync) != 0 &&
                    (flags &&& Linux.msSync) != 0) then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let size := (len + 0xFFF) &&& ~~~(0xFFF : UInt64)
                let uEnd := addr + size
                fsFiles := flushSharedRegions proc.mem proc.regions fsFiles addr uEnd
                st := s'.setReg (x 0) 0
            else if nr == Linux.sysProcessMadvise then
              let pidfd := s'.getReg (x 0)
              let iov := s'.getReg (x 1)
              let iovcnt := s'.getReg (x 2)
              let advice := s'.getReg (x 3)
              let flags := s'.getReg (x 4)
              if flags != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if !processMadviseAdviceValid advice then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                match proc.fds.lookup pidfd with
                | none => st := s'.setReg (x 0) (errnoValue ebadf)
                | some entry =>
                    match entry.kind with
                    | .pidfd targetPid =>
                        match findProcess? processes targetPid with
                        | none => st := s'.setReg (x 0) (errnoValue esrch)
                        | some targetProc =>
                            let targetMem :=
                              if targetPid == proc.pid then s'.mem else targetProc.mem
                            match parseIovecEntriesRaw s'.mem iov iovcnt.toNat with
                            | none => st := s'.setReg (x 0) (errnoValue einval)
                            | some (entries, total) =>
                                if total > Linux.madviseMaxLen.toNat then
                                  st := s'.setReg (x 0) (errnoValue enomem)
                                else
                                  let doZero := advice == madvDontneed
                                  let mem' :=
                                    if doZero then
                                      entries.foldl (fun (m : Memory) (e : UInt64 × Nat) =>
                                        zeroRangeR m e.1 e.2) targetMem
                                    else targetMem
                                  if targetPid == proc.pid then
                                    st := { (s'.setReg (x 0) (UInt64.ofNat total)) with mem := mem' }
                                  else
                                    processes := updateProcess processes { targetProc with mem := mem' }
                                    st := s'.setReg (x 0) (UInt64.ofNat total)
                    | _ => st := s'.setReg (x 0) (errnoValue ebadf)
            else if nr == Linux.sysMadvise then
              let addr := s'.getReg (x 0)
              let len := s'.getReg (x 1)
              let advice := s'.getReg (x 2)
              if (addr &&& 0xFFF) != 0 || !Linux.madviseAdviceValid advice then
                st := s'.setReg (x 0) (errnoValue einval)
              else if len > 16_777_216 then
                st := s'.setReg (x 0) (errnoValue enomem)
              else if advice == Linux.madvDontneed ||
                  advice == Linux.madvDontneedLocked then
                let size := (len + 0xFFF) &&& ~~~(0xFFF : UInt64)
                let mut mem := s'.mem
                for i in [:size.toNat] do
                  mem := mem.write8 (addr + UInt64.ofNat i) 0
                st := { (s'.setReg (x 0) 0) with mem := mem }
              else
                st := s'.setReg (x 0) 0
            else if nr == Linux.sysMlock || nr == Linux.sysMunlock then
              st := s'.setReg (x 0) 0
            else if nr == Linux.sysMlock2 then
              let flags := s'.getReg (x 2)
              if (flags &&& ~~~Linux.mlockOnfault) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                st := s'.setReg (x 0) 0
            else if nr == Linux.sysMlockall then
              let flags := s'.getReg (x 0)
              if (flags &&& ~~~Linux.mclSupportedFlagsMask) != 0 ||
                  (flags &&& (Linux.mclCurrent ||| Linux.mclFuture)) == 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                st := s'.setReg (x 0) 0
            else if nr == Linux.sysMunlockall then
              st := s'.setReg (x 0) 0
            else if nr == Linux.sysStatfs then
              let pathPtr := s'.getReg (x 0)
              let buf := s'.getReg (x 1)
              if pathPtr == 0 || buf == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                match readCStringMem s'.mem pathPtr with
                | none => st := s'.setReg (x 0) (errnoValue efault)
                | some raw =>
                    if raw == "" then
                      st := s'.setReg (x 0) (errnoValue enoent)
                    else
                      let resolved := resolvePathR proc.cwd symlinks raw
                      if dirExistsR dirs resolved || (fsFind? fsFiles resolved).isSome then
                        let mem := writeStatfsStruct s'.mem buf
                        st := { (s'.setReg (x 0) 0) with mem := mem }
                      else
                        st := s'.setReg (x 0) (errnoValue enoent)
            else if nr == Linux.sysFstatfs then
              let fd := s'.getReg (x 0)
              let buf := s'.getReg (x 1)
              match proc.fds.lookup fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some _ =>
                  if buf == 0 then
                    st := s'.setReg (x 0) (errnoValue efault)
                  else
                    let mem := writeStatfsStruct s'.mem buf
                    st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysClose then
              let fd := s'.getReg (x 0)
              match proc.fds.lookup fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some entry =>
                  match entry.kind with
                  | .file fileId =>
                      match openFileLookup? openFiles fileId with
                      | none => pure ()
                      | some desc =>
                          let mask := if desc.writable then inCloseWrite else inCloseNowrite
                          inotifies := inotifyNotifyObjectR inotifies desc.path mask
                  | _ => pure ()
                  proc := { proc with fds := proc.fds.remove fd }
                  match entry.kind with
                  | .pipeRead _ | .pipeWrite _ => wakePipes := true
                  | _ => pure ()
                  st := s'.setReg (x 0) 0
            else if nr == Linux.sysCloseRange then
              let first := (s'.getReg (x 0)) &&& 0xFFFFFFFF
              let last := (s'.getReg (x 1)) &&& 0xFFFFFFFF
              let flags := (s'.getReg (x 2)) &&& 0xFFFFFFFF
              if (flags &&& ~~~closeRangeSupportedFlagsMask) != 0 ||
                  first > last then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let inRange := fun fd => fd >= first && fd <= last
                if (flags &&& closeRangeCloexec) != 0 then
                  proc := { proc with fds := proc.fds.map (fun e =>
                    if inRange e.1 then (e.1, { e.2 with cloexec := true }) else e) }
                else
                  let closedPipe := proc.fds.any (fun e =>
                    inRange e.1 &&
                      match e.2.kind with
                      | .pipeRead _ | .pipeWrite _ => true
                      | _ => false)
                  proc := { proc with fds := proc.fds.filter (fun e => !(inRange e.1)) }
                  if closedPipe then wakePipes := true
                st := s'.setReg (x 0) 0
            else if nr == Linux.sysDup then
              let oldfd := s'.getReg (x 0)
              match proc.fds.lookup oldfd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some entry =>
                  let limit := (rlimitGet proc.rlimits rlimitNofile).cur.toNat
                  match proc.fds.lowestFree limit with
                  | none => st := s'.setReg (x 0) (errnoValue emfile)
                  | some newfd =>
                      proc := { proc with fds := proc.fds.setEntry newfd { entry with cloexec := false } }
                      st := s'.setReg (x 0) newfd
            else if nr == Linux.sysDup3 then
              let oldfd := s'.getReg (x 0)
              let newfd := s'.getReg (x 1)
              let flags := s'.getReg (x 2)
              if (flags &&& ~~~dup3SupportedFlagsMask) != 0 || oldfd == newfd then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                match proc.fds.lookup oldfd with
                | none => st := s'.setReg (x 0) (errnoValue ebadf)
                | some entry =>
                    let limit := (rlimitGet proc.rlimits rlimitNofile).cur.toNat
                    if newfd.toNat >= limit then
                      st := s'.setReg (x 0) (errnoValue ebadf)
                    else
                      let cloexec := (flags &&& oCloexec) != 0
                      proc := { proc with fds := proc.fds.setEntry newfd { entry with cloexec := cloexec } }
                      wakePipes := true
                      st := s'.setReg (x 0) newfd
            else if nr == Linux.sysPipe2 then
              let fdsPtr := s'.getReg (x 0)
              let flags := s'.getReg (x 1)
              if (flags &&& ~~~pipe2SupportedFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let limit := (rlimitGet proc.rlimits rlimitNofile).cur.toNat
                let cloexec := (flags &&& oCloexec) != 0
                match proc.fds.alloc limit (.pipeRead nextPipeId) cloexec with
                | none => st := s'.setReg (x 0) (errnoValue emfile)
                | some (rd, fds1) =>
                    match fds1.alloc limit (.pipeWrite nextPipeId) cloexec with
                    | none => st := s'.setReg (x 0) (errnoValue emfile)
                    | some (wr, fds2) =>
                        let mem := (s'.mem.write32 fdsPtr rd.toUInt32).write32 (fdsPtr + 4) wr.toUInt32
                        proc := { proc with fds := fds2 }
                        pipes := pipes.push (nextPipeId, #[])
                        nextPipeId := nextPipeId + 1
                        st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysInotifyInit1 then
              let flags := s'.getReg (x 0)
              if (flags &&& ~~~(inNonblock ||| inCloexec)) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let limit := (rlimitGet proc.rlimits rlimitNofile).cur.toNat
                let cloexec := (flags &&& inCloexec) != 0
                match proc.fds.alloc limit (.inotify nextInotifyId) cloexec with
                | none => st := s'.setReg (x 0) (errnoValue emfile)
                | some (fd, fds1) =>
                    let stI : InotifyState := { nonblock := (flags &&& inNonblock) != 0 }
                    proc := { proc with fds := fds1 }
                    inotifies := inotifies.push (nextInotifyId, stI)
                    nextInotifyId := nextInotifyId + 1
                    st := s'.setReg (x 0) fd
            else if nr == Linux.sysInotifyAddWatch then
              let fd := s'.getReg (x 0)
              let pathPtr := s'.getReg (x 1)
              let maskArg := s'.getReg (x 2)
              match proc.fds.lookup fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some entry =>
                  match entry.kind with
                  | .inotify inotifyId =>
                      let mask32 := maskArg.toUInt32
                      if (mask32 &&& ~~~inotifyMaskSupported) != 0 then
                        st := s'.setReg (x 0) (errnoValue einval)
                      else if pathPtr == 0 then
                        st := s'.setReg (x 0) (errnoValue efault)
                      else
                        match readCStringMem s'.mem pathPtr with
                        | none => st := s'.setReg (x 0) (errnoValue efault)
                        | some raw =>
                            if raw == "" then
                              st := s'.setReg (x 0) (errnoValue enoent)
                            else
                              let resolved :=
                                if (mask32 &&& inDontFollow) != 0 then
                                  stripTrailingSlash (resolvePathWithCwd proc.cwd raw)
                                else resolvePathR proc.cwd symlinks raw
                              if !(dirExistsR dirs resolved ||
                                  pathExistsForDir fsFiles dirs symlinks resolved) then
                                st := s'.setReg (x 0) (errnoValue enoent)
                              else if (mask32 &&& inOnlydir) != 0 &&
                                  !dirExistsR dirs resolved then
                                st := s'.setReg (x 0) (errnoValue enotdir)
                              else
                                match inotifyLookup? inotifies inotifyId with
                                | none => st := s'.setReg (x 0) (errnoValue ebadf)
                                | some stI =>
                                    match stI.watches.find? (fun (w : InotifyWatch) =>
                                        w.path == resolved) with
                                    | some old =>
                                        if (mask32 &&& inMaskCreate) != 0 then
                                          st := s'.setReg (x 0) (errnoValue eexist)
                                        else
                                          let newMask :=
                                            if (mask32 &&& inMaskAdd) != 0 then
                                              old.mask ||| mask32
                                            else mask32
                                          let watches' := stI.watches.map (fun (w : InotifyWatch) =>
                                            if w.wd == old.wd then { w with mask := newMask } else w)
                                          inotifies := inotifySet inotifies inotifyId
                                            { stI with watches := watches' }
                                          st := s'.setReg (x 0) old.wd.toUInt64
                                    | none =>
                                        let wd := nextWatchDesc
                                        let watch : InotifyWatch :=
                                          { wd := wd, path := resolved, mask := mask32 }
                                        inotifies := inotifySet inotifies inotifyId
                                          { stI with watches := stI.watches ++ [watch] }
                                        nextWatchDesc := wd + 1
                                        st := s'.setReg (x 0) wd.toUInt64
                  | _ => st := s'.setReg (x 0) (errnoValue einval)
            else if nr == Linux.sysInotifyRmWatch then
              let fd := s'.getReg (x 0)
              let wdArg := s'.getReg (x 1)
              match proc.fds.lookup fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some entry =>
                  match entry.kind with
                  | .inotify inotifyId =>
                      match inotifyLookup? inotifies inotifyId with
                      | none => st := s'.setReg (x 0) (errnoValue ebadf)
                      | some stI =>
                          let wd32 := wdArg.toUInt32
                          match stI.watches.find? (fun (w : InotifyWatch) => w.wd == wd32) with
                          | none => st := s'.setReg (x 0) (errnoValue einval)
                          | some _ =>
                              let watches' := stI.watches.filter (fun (w : InotifyWatch) => w.wd != wd32)
                              let ev : InotifyEvent :=
                                { wd := wd32, mask := inIgnored, cookie := 0, name := "" }
                              inotifies := inotifySet inotifies inotifyId
                                { stI with watches := watches', events := stI.events ++ [ev] }
                              st := s'.setReg (x 0) 0
                  | _ => st := s'.setReg (x 0) (errnoValue einval)
            else if nr == Linux.sysPidfdOpen then
              let targetPid := s'.getReg (x 0)
              let flags := s'.getReg (x 1)
              if flags != 0 || targetPid == 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                match findProcess? processes targetPid with
                | none => st := s'.setReg (x 0) (errnoValue esrch)
                | some _ =>
                    let limit := (rlimitGet proc.rlimits rlimitNofile).cur.toNat
                    match proc.fds.alloc limit (.pidfd targetPid) true with
                    | none => st := s'.setReg (x 0) (errnoValue emfile)
                    | some (fd, fds1) =>
                        proc := { proc with fds := fds1 }
                        st := s'.setReg (x 0) fd
            else if nr == Linux.sysPidfdGetfd then
              let pidfd := s'.getReg (x 0)
              let targetFd := s'.getReg (x 1)
              let flags := s'.getReg (x 2)
              if flags != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                match proc.fds.lookup pidfd with
                | none => st := s'.setReg (x 0) (errnoValue ebadf)
                | some entry =>
                    match entry.kind with
                    | .pidfd targetPid =>
                        match findProcess? processes targetPid with
                        | none => st := s'.setReg (x 0) (errnoValue esrch)
                        | some target =>
                            match target.fds.lookup targetFd with
                            | none => st := s'.setReg (x 0) (errnoValue ebadf)
                            | some targetEntry =>
                                let limit := (rlimitGet proc.rlimits rlimitNofile).cur.toNat
                                match proc.fds.alloc limit targetEntry.kind true with
                                | none => st := s'.setReg (x 0) (errnoValue emfile)
                                | some (newFd, fds1) =>
                                    proc := { proc with fds := fds1 }
                                    st := s'.setReg (x 0) newFd
                    | _ => st := s'.setReg (x 0) (errnoValue ebadf)
            else if nr == Linux.sysPidfdSendSignal then
              let pidfd := s'.getReg (x 0)
              let signo := s'.getReg (x 1)
              let uinfo := s'.getReg (x 2)
              let flags := s'.getReg (x 3)
              if signo >= 64 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if flags != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                match proc.fds.lookup pidfd with
                | none => st := s'.setReg (x 0) (errnoValue ebadf)
                | some entry =>
                    match entry.kind with
                    | .pidfd targetPid =>
                        match findProcess? processes targetPid with
                        | none => st := s'.setReg (x 0) (errnoValue esrch)
                        | some target =>
                            if signo == 0 then
                              st := s'.setReg (x 0) 0
                            else
                              let signoNat := signo.toNat
                              let payload := if uinfo == 0 then [] else readSigInfoPayload s'.mem uinfo
                              let info : SigInfo := { payload := payload }
                              let pending := target.groupPending ||| sigBit signoNat
                              let target' :=
                                if isRunnerRtSigno signoNat then
                                  { target with groupPending := pending,
                                                groupQueue := enqueueSigInfo target.groupQueue signoNat info }
                                else
                                  { target with groupPending := pending,
                                                groupMeta := installSigInfo target.groupMeta signoNat info }
                              if targetPid == t0.pid then proc := target'
                              else processes := updateProcess processes target'
                              st := s'.setReg (x 0) 0
                    | _ => st := s'.setReg (x 0) (errnoValue ebadf)
            else if nr == Linux.sysMemfdSecret then
              let flags := s'.getReg (x 0)
              if flags != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let limit := (rlimitGet proc.rlimits rlimitNofile).cur.toNat
                match proc.fds.alloc limit (.file nextFileId) false with
                | none => st := s'.setReg (x 0) (errnoValue emfile)
                | some (fd, fds') =>
                    let path : String := "secret:" ++ toString nextFileId
                    fsFiles := fsFiles.push (path, #[])
                    openFiles := openFiles.push (nextFileId,
                      { path := path, offset := 0, readable := true,
                        writable := true, isDir := false,
                        statusFlags := oRdwr })
                    nextFileId := nextFileId + 1
                    proc := { proc with fds := fds' }
                    st := s'.setReg (x 0) fd
            else if nr == Linux.sysMemfdCreate then
              let namePtr := s'.getReg (x 0)
              let flags := (s'.getReg (x 1)) &&& 0xFFFFFFFF
              if namePtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else if (flags &&& ~~~memfdSupportedFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                match readCStringMem s'.mem namePtr with
                | none => st := s'.setReg (x 0) (errnoValue efault)
                | some name =>
                    if name.toUTF8.toList.length > memfdNameMaxLen then
                      st := s'.setReg (x 0) (errnoValue einval)
                    else
                      let cloexec := (flags &&& mfdCloexec) != 0
                      let limit := (rlimitGet proc.rlimits rlimitNofile).cur.toNat
                      match proc.fds.alloc limit (.file nextFileId) cloexec with
                      | none => st := s'.setReg (x 0) (errnoValue emfile)
                      | some (fd, fds') =>
                          let path : String := "memfd:" ++ toString nextFileId ++ ":" ++ name
                          fsFiles := fsFiles.push (path, #[])
                          let allowSealing := (flags &&& mfdAllowSealing) != 0
                          openFiles := openFiles.push (nextFileId,
                            { path := path, offset := 0, readable := true,
                              writable := true, isDir := false,
                              statusFlags := oRdwr, memfd := true,
                              allowSealing := allowSealing,
                              seals := if allowSealing then 0 else fSealSeal })
                          nextFileId := nextFileId + 1
                          proc := { proc with fds := fds' }
                          st := s'.setReg (x 0) fd
            else if nr == Linux.sysOpenat2 then
              let dirfd := s'.getReg (x 0)
              let pathPtr := s'.getReg (x 1)
              let howPtr := s'.getReg (x 2)
              let howSize := s'.getReg (x 3)
              if howPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else if howSize < 24 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if howSize > 24 then
                st := s'.setReg (x 0) (errnoValue e2big)
              else
                let flags := s'.mem.read64 howPtr
                let mode := s'.mem.read64 (howPtr + 8)
                let resolve := s'.mem.read64 (howPtr + 16)
                if !openatFlagsValid flags then
                  st := s'.setReg (x 0) (errnoValue einval)
                else if mode != 0 && (flags &&& oCreat) == 0 then
                  st := s'.setReg (x 0) (errnoValue einval)
                else if (resolve &&& ~~~Linux.resolveSupportedFlagsMask) != 0 ||
                    ((resolve &&& Linux.resolveBeneath) != 0 &&
                      (resolve &&& Linux.resolveInRoot) != 0) then
                  st := s'.setReg (x 0) (errnoValue einval)
                else if pathPtr == 0 then
                  st := s'.setReg (x 0) (errnoValue efault)
                else
                  match readCStringMem s'.mem pathPtr with
                  | none => st := s'.setReg (x 0) (errnoValue efault)
                  | some raw =>
                      if (resolve &&& Linux.resolveBeneath) != 0 &&
                          raw.startsWith "/" then
                        st := s'.setReg (x 0) (errnoValue exdev)
                      else
                        let rawAbsInRoot :=
                          (resolve &&& Linux.resolveInRoot) != 0 &&
                            raw.startsWith "/"
                        let baseRes : Except UInt64 String :=
                          if !rawAbsInRoot &&
                              (raw.startsWith "/" || dirfd == Linux.atFdcwd) then
                            .ok proc.cwd
                          else if dirfd == Linux.atFdcwd then
                            .ok proc.cwd
                          else
                            match proc.fds.lookup dirfd with
                            | none => .error Linux.ebadf
                            | some entry =>
                                match entry.kind with
                                | .file fileId =>
                                    match openFileLookup? openFiles fileId with
                                    | none => .error Linux.ebadf
                                    | some desc =>
                                        if desc.isDir then .ok desc.path
                                        else .error Linux.enotdir
                                | _ => .error Linux.enotdir
                        match baseRes with
                        | .error e => st := s'.setReg (x 0) (errnoValue e)
                        | .ok base =>
                            let raw' :=
                              if (resolve &&& Linux.resolveInRoot) != 0 &&
                                  raw.startsWith "/" then
                                normalizePath raw
                              else raw
                            let noFollow := stripTrailingSlash
                              (resolvePathWithCwd base raw')
                            let resolved := resolvePathR base symlinks raw'
                            if (resolve &&& Linux.resolveBeneath) != 0 &&
                                !(base == "" || noFollow == base ||
                                  noFollow.startsWith (base ++ "/")) then
                              st := s'.setReg (x 0) (errnoValue exdev)
                            else if (resolve &&& Linux.resolveNoSymlinks) != 0 &&
                                resolved != noFollow then
                              st := s'.setReg (x 0) (errnoValue eloop)
                            else
                              do
                                let access := flags &&& oAccmode
                                let readable := access == oRdonly || access == oRdwr
                                let writable := access == oWronly || access == oRdwr
                                let required : UInt32 :=
                                  if access == oRdonly then permRead
                                  else if access == oWronly then permWrite
                                  else if access == oRdwr then permRead ||| permWrite
                                  else 0
                                let cloexec := (flags &&& oCloexec) != 0
                                let limit := (rlimitGet proc.rlimits rlimitNofile).cur.toNat
                                if dirExistsR dirs resolved then
                                  if access != oRdonly then
                                    st := s'.setReg (x 0) (errnoValue eisdir)
                                  else if !procPermAllowsAtR proc fsModes fsOwners resolved true permRead then
                                    st := s'.setReg (x 0) (errnoValue eacces)
                                  else
                                    match proc.fds.alloc limit (.file nextFileId) cloexec with
                                    | none => st := s'.setReg (x 0) (errnoValue emfile)
                                    | some (fd, fds1) =>
                                        openFiles := openFiles.push (nextFileId,
                                          { path := resolved, offset := 0, readable := true, writable := false, isDir := true, statusFlags := oRdonly ||| oDirectory })
                                        nextFileId := nextFileId + 1
                                        proc := { proc with fds := fds1 }
                                        st := s'.setReg (x 0) fd
                                else if (flags &&& oDirectory) != 0 then
                                  if pathExistsForDir fsFiles dirs symlinks resolved then
                                    st := s'.setReg (x 0) (errnoValue enotdir)
                                  else
                                    st := s'.setReg (x 0) (errnoValue enoent)
                                else
                                  do
                                    let (fs1, contentOpt) ← ensureFsFile fsFiles resolved
                                    match contentOpt with
                                    | none =>
                                        if (flags &&& oCreat) == 0 then
                                          st := s'.setReg (x 0) (errnoValue enoent)
                                        else
                                          let parent := pathParent resolved
                                          if !procPermAllowsAtR proc fsModes fsOwners parent true (permWrite ||| permExec) then
                                            st := s'.setReg (x 0) (errnoValue eacces)
                                          else
                                            let newPerm := (mode.toUInt32 &&& statPermMask) &&&
                                              ~~~((proc.umask.toUInt32) &&& statPermMask)
                                            match proc.fds.alloc limit (.file nextFileId) cloexec with
                                            | none => st := s'.setReg (x 0) (errnoValue emfile)
                                            | some (fd, fds1) =>
                                                fsFiles := fs1.push (resolved, #[])
                                                fsModes := fsModeSet fsModes resolved newPerm
                                                openFiles := openFiles.push (nextFileId,
                                                  { path := resolved, offset := 0, readable := readable, writable := writable, statusFlags := access ||| (flags &&& (oAppend ||| oNonblock)) })
                                                nextFileId := nextFileId + 1
                                                proc := { proc with fds := fds1 }
                                                st := s'.setReg (x 0) fd
                                    | some _ =>
                                        if !procPermAllowsAtR proc fsModes fsOwners resolved false required then
                                          st := s'.setReg (x 0) (errnoValue eacces)
                                        else if (flags &&& oTrunc) != 0 && !writable then
                                          st := s'.setReg (x 0) (errnoValue eacces)
                                        else
                                          match proc.fds.alloc limit (.file nextFileId) cloexec with
                                          | none => st := s'.setReg (x 0) (errnoValue emfile)
                                          | some (fd, fds1) =>
                                              fsFiles :=
                                                if (flags &&& oTrunc) != 0 then fsSet fs1 resolved #[]
                                                else fs1
                                              openFiles := openFiles.push (nextFileId,
                                                { path := resolved, offset := 0, readable := readable, writable := writable, statusFlags := access ||| (flags &&& (oAppend ||| oNonblock)) })
                                              nextFileId := nextFileId + 1
                                              proc := { proc with fds := fds1 }
                                              st := s'.setReg (x 0) fd
            else if nr == Linux.sysOpenat then
              let dirfd := s'.getReg (x 0)
              let pathPtr := s'.getReg (x 1)
              let flags := s'.getReg (x 2)
              let mode := s'.getReg (x 3)
              let _ := dirfd
              if !openatFlagsValid flags then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                match readCStringMem s'.mem pathPtr with
                | none => st := s'.setReg (x 0) (errnoValue efault)
                | some raw =>
                    do
                      let resolved := resolvePathR proc.cwd symlinks raw
                      let access := flags &&& oAccmode
                      let readable := access == oRdonly || access == oRdwr
                      let writable := access == oWronly || access == oRdwr
                      let required : UInt32 :=
                        if access == oRdonly then permRead
                        else if access == oWronly then permWrite
                        else if access == oRdwr then permRead ||| permWrite
                        else 0
                      let cloexec := (flags &&& oCloexec) != 0
                      let limit := (rlimitGet proc.rlimits rlimitNofile).cur.toNat
                      if dirExistsR dirs resolved then
                        if access != oRdonly then
                          st := s'.setReg (x 0) (errnoValue eisdir)
                        else if !procPermAllowsAtR proc fsModes fsOwners resolved true permRead then
                          st := s'.setReg (x 0) (errnoValue eacces)
                        else
                          match proc.fds.alloc limit (.file nextFileId) cloexec with
                          | none => st := s'.setReg (x 0) (errnoValue emfile)
                          | some (fd, fds1) =>
                              inotifies := inotifyNotifyObjectR inotifies resolved inOpen
                              openFiles := openFiles.push (nextFileId,
                                { path := resolved, offset := 0, readable := true, writable := false, isDir := true, statusFlags := oRdonly ||| oDirectory })
                              nextFileId := nextFileId + 1
                              proc := { proc with fds := fds1 }
                              st := s'.setReg (x 0) fd
                      else if (flags &&& oDirectory) != 0 then
                        if pathExistsForDir fsFiles dirs symlinks resolved then
                          st := s'.setReg (x 0) (errnoValue enotdir)
                        else
                          st := s'.setReg (x 0) (errnoValue enoent)
                      else
                        do
                          let (fs1, contentOpt) ← ensureFsFile fsFiles resolved
                          match contentOpt with
                          | none =>
                              if (flags &&& oCreat) == 0 then
                                st := s'.setReg (x 0) (errnoValue enoent)
                              else
                                let parent := pathParent resolved
                                if !procPermAllowsAtR proc fsModes fsOwners parent true (permWrite ||| permExec) then
                                  st := s'.setReg (x 0) (errnoValue eacces)
                                else
                                  let newPerm := (mode.toUInt32 &&& statPermMask) &&&
                                    ~~~((proc.umask.toUInt32) &&& statPermMask)
                                  match proc.fds.alloc limit (.file nextFileId) cloexec with
                                  | none => st := s'.setReg (x 0) (errnoValue emfile)
                                  | some (fd, fds1) =>
                                      fsFiles := fs1.push (resolved, #[])
                                      fsModes := fsModeSet fsModes resolved newPerm
                                      inotifies := inotifyNotifyChildR inotifies resolved inCreate 0
                                      inotifies := inotifyNotifyObjectR inotifies resolved inOpen
                                      openFiles := openFiles.push (nextFileId,
                                        { path := resolved, offset := 0, readable := readable, writable := writable, statusFlags := access ||| (flags &&& (oAppend ||| oNonblock)) })
                                      nextFileId := nextFileId + 1
                                      proc := { proc with fds := fds1 }
                                      st := s'.setReg (x 0) fd
                          | some _ =>
                              if !procPermAllowsAtR proc fsModes fsOwners resolved false required then
                                st := s'.setReg (x 0) (errnoValue eacces)
                              else if (flags &&& oTrunc) != 0 && !writable then
                                st := s'.setReg (x 0) (errnoValue eacces)
                              else
                                match proc.fds.alloc limit (.file nextFileId) cloexec with
                                | none => st := s'.setReg (x 0) (errnoValue emfile)
                                | some (fd, fds1) =>
                                    fsFiles :=
                                      if (flags &&& oTrunc) != 0 then fsSet fs1 resolved #[]
                                      else fs1
                                    inotifies := inotifyNotifyObjectR inotifies resolved inOpen
                                    openFiles := openFiles.push (nextFileId,
                                      { path := resolved, offset := 0, readable := readable, writable := writable, statusFlags := access ||| (flags &&& (oAppend ||| oNonblock)) })
                                    nextFileId := nextFileId + 1
                                    proc := { proc with fds := fds1 }
                                    st := s'.setReg (x 0) fd
            else if nr == Linux.sysMkdirat then
              let dirfd := s'.getReg (x 0)
              let pathPtr := s'.getReg (x 1)
              let mode := s'.getReg (x 2)
              let _ := dirfd
              match readCStringMem s'.mem pathPtr with
              | none => st := s'.setReg (x 0) (errnoValue efault)
              | some raw =>
                  let path := stripTrailingSlash (resolvePathWithCwd proc.cwd raw)
                  if path == "" then
                    st := s'.setReg (x 0) (errnoValue enoent)
                  else if pathExistsForDir fsFiles dirs symlinks path then
                    st := s'.setReg (x 0) (errnoValue eexist)
                  else
                    let parent := pathParent path
                    if !(parent == "" || dirExistsR dirs parent) then
                      st := s'.setReg (x 0) (errnoValue enoent)
                    else
                      if !procPermAllowsAtR proc fsModes fsOwners parent true (permWrite ||| permExec) then
                        st := s'.setReg (x 0) (errnoValue eacces)
                      else
                        let newPerm := (mode.toUInt32 &&& statPermMask) &&&
                          ~~~((proc.umask.toUInt32) &&& statPermMask)
                        dirs := dirs.push path
                        fsModes := fsModeSet fsModes path newPerm
                        inotifies := inotifyNotifyChildR inotifies path (inCreate ||| inIsdir) 0
                        st := s'.setReg (x 0) 0
            else if nr == Linux.sysRenameat || nr == Linux.sysRenameat2 then
              let olddirfd := s'.getReg (x 0)
              let oldPathPtr := s'.getReg (x 1)
              let newdirfd := s'.getReg (x 2)
              let newPathPtr := s'.getReg (x 3)
              let flags := if nr == Linux.sysRenameat2 then s'.getReg (x 4) else 0
              let _ := olddirfd
              let _ := newdirfd
              if (flags &&& ~~~renameSupportedFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if (flags &&& renameNoreplace) != 0 && (flags &&& renameExchange) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if oldPathPtr == 0 || newPathPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                match readCStringMem s'.mem oldPathPtr, readCStringMem s'.mem newPathPtr with
                | some oldRaw, some newRaw =>
                    let oldPath := stripTrailingSlash (resolvePathWithCwd proc.cwd oldRaw)
                    let newPath := stripTrailingSlash (resolvePathWithCwd proc.cwd newRaw)
                    if oldPath == "" || newPath == "" then
                      st := s'.setReg (x 0) (errnoValue enoent)
                    else if oldPath == "/" || newPath == "/" ||
                        oldPath == "." || newPath == "." then
                      st := s'.setReg (x 0) (errnoValue ebusy)
                    else
                      match pathKindR fsFiles dirs symlinks oldPath with
                      | none => st := s'.setReg (x 0) (errnoValue enoent)
                      | some oldKind =>
                          if oldPath == newPath then
                            if (flags &&& renameNoreplace) != 0 then
                              st := s'.setReg (x 0) (errnoValue eexist)
                            else
                              st := s'.setReg (x 0) 0
                          else if oldKind == .dir && newPath.startsWith (oldPath ++ "/") then
                            st := s'.setReg (x 0) (errnoValue einval)
                          else
                            let parent := pathParent newPath
                            if !(parent == "" || dirExistsR dirs parent) then
                              st := s'.setReg (x 0) (errnoValue enoent)
                            else
                              match pathKindR fsFiles dirs symlinks newPath with
                              | some newKind =>
                                  if (flags &&& renameNoreplace) != 0 then
                                    st := s'.setReg (x 0) (errnoValue eexist)
                                  else if (flags &&& renameExchange) != 0 then
                                    if newPath.startsWith (oldPath ++ "/") ||
                                        oldPath.startsWith (newPath ++ "/") then
                                      st := s'.setReg (x 0) (errnoValue einval)
                                    else
                                      let remap := renameExchangeRemapPathR oldPath newPath
                                      inotifies := inotifyRenameNotifyR inotifies oldPath newPath (oldKind == .dir) nextInotifyCookie
                                      nextInotifyCookie := nextInotifyCookie + 1
                                      inotifies := inotifyRemapWatchesR inotifies remap
                                      fsFiles := fsFiles.map (fun e => (remap e.1, e.2))
                                      dirs := dirs.map remap
                                      symlinks := symlinks.map (fun e => (remap e.1, e.2))
                                      fsModes := fsModes.map (fun e => (remap e.1, e.2))
                                      fsXattrs := fsXattrs.map (fun e => (remap e.1, e.2))
                                      fsOwners := fsOwners.map (fun e => (remap e.1, e.2.1, e.2.2))
                                      openFiles := openFiles.map (fun e =>
                                        (e.1, { e.2 with path := remap e.2.path }))
                                      st := s'.setReg (x 0) 0
                                  else if oldKind == .dir && newKind != .dir then
                                    st := s'.setReg (x 0) (errnoValue enotdir)
                                  else if oldKind != .dir && newKind == .dir then
                                    st := s'.setReg (x 0) (errnoValue eisdir)
                                  else if newKind == .dir &&
                                      dirPathNonEmptyR fsFiles dirs symlinks newPath then
                                    st := s'.setReg (x 0) (errnoValue enotempty)
                                  else
                                    fsFiles := fsFiles.filter (fun e => e.1 != newPath)
                                    dirs := dirs.filter (fun d => d != newPath)
                                    symlinks := symlinks.filter (fun e => e.1 != newPath)
                                    fsModes := fsModes.filter (fun e => e.1 != newPath)
                                    fsXattrs := fsXattrs.filter (fun e => e.1 != newPath)
                                    fsOwners := fsOwners.filter (fun e => e.1 != newPath)
                                    let remap := renameRemapPathR oldPath newPath
                                    inotifies := inotifyRenameNotifyR inotifies oldPath newPath (oldKind == .dir) nextInotifyCookie
                                    nextInotifyCookie := nextInotifyCookie + 1
                                    inotifies := inotifyRemapWatchesR inotifies remap
                                    fsFiles := fsFiles.map (fun e => (remap e.1, e.2))
                                    dirs := dirs.map remap
                                    symlinks := symlinks.map (fun e => (remap e.1, e.2))
                                    fsModes := fsModes.map (fun e => (remap e.1, e.2))
                                    fsXattrs := fsXattrs.map (fun e => (remap e.1, e.2))
                                    fsOwners := fsOwners.map (fun e => (remap e.1, e.2.1, e.2.2))
                                    openFiles := openFiles.map (fun e =>
                                      (e.1, { e.2 with path := remap e.2.path }))
                                    st := s'.setReg (x 0) 0
                              | none =>
                                  if (flags &&& renameExchange) != 0 then
                                    st := s'.setReg (x 0) (errnoValue enoent)
                                  else
                                    let remap := renameRemapPathR oldPath newPath
                                    inotifies := inotifyRenameNotifyR inotifies oldPath newPath (oldKind == .dir) nextInotifyCookie
                                    nextInotifyCookie := nextInotifyCookie + 1
                                    inotifies := inotifyRemapWatchesR inotifies remap
                                    fsFiles := fsFiles.map (fun e => (remap e.1, e.2))
                                    dirs := dirs.map remap
                                    symlinks := symlinks.map (fun e => (remap e.1, e.2))
                                    fsModes := fsModes.map (fun e => (remap e.1, e.2))
                                    fsXattrs := fsXattrs.map (fun e => (remap e.1, e.2))
                                    fsOwners := fsOwners.map (fun e => (remap e.1, e.2.1, e.2.2))
                                    openFiles := openFiles.map (fun e =>
                                      (e.1, { e.2 with path := remap e.2.path }))
                                    st := s'.setReg (x 0) 0
                | _, _ => st := s'.setReg (x 0) (errnoValue efault)
            else if nr == Linux.sysUnlinkat then
              let dirfd := s'.getReg (x 0)
              let pathPtr := s'.getReg (x 1)
              let flags := s'.getReg (x 2)
              let _ := dirfd
              if flags != 0 && flags != atRemoveDir then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                match readCStringMem s'.mem pathPtr with
                | none => st := s'.setReg (x 0) (errnoValue efault)
                | some raw =>
                    let path := stripTrailingSlash (resolvePathWithCwd proc.cwd raw)
                    if path == "" then
                      st := s'.setReg (x 0) (errnoValue enoent)
                    else if dirs.contains path then
                      if flags != atRemoveDir then
                        st := s'.setReg (x 0) (errnoValue eisdir)
                      else
                        let dirPrefix := path ++ "/"
                        let nonempty :=
                          fsFiles.any (fun e => e.1.startsWith dirPrefix) ||
                          dirs.any (fun d => d != path && d.startsWith dirPrefix) ||
                          symlinks.any (fun e => e.1.startsWith dirPrefix)
                        if nonempty then
                          st := s'.setReg (x 0) (errnoValue enotempty)
                        else
                          inotifies := inotifyNotifyDeleteR inotifies path true
                          dirs := dirs.filter (fun d => d != path)
                          fsModes := fsModes.filter (fun e => e.1 != path)
                          fsXattrs := fsXattrs.filter (fun e => e.1 != path)
                          fsOwners := fsOwners.filter (fun e => e.1 != path)
                          st := s'.setReg (x 0) 0
                    else if symlinks.any (fun e => e.1 == path) then
                      if flags == atRemoveDir then
                        st := s'.setReg (x 0) (errnoValue enotdir)
                      else
                        inotifies := inotifyNotifyDeleteR inotifies path false
                        symlinks := symlinks.filter (fun e => e.1 != path)
                        fsModes := fsModes.filter (fun e => e.1 != path)
                        fsXattrs := fsXattrs.filter (fun e => e.1 != path)
                        fsOwners := fsOwners.filter (fun e => e.1 != path)
                        st := s'.setReg (x 0) 0
                    else if (fsFind? fsFiles path).isSome then
                      if flags == atRemoveDir then
                        st := s'.setReg (x 0) (errnoValue enotdir)
                      else
                        inotifies := inotifyNotifyDeleteR inotifies path false
                        fsFiles := fsFiles.filter (fun e => e.1 != path)
                        fsModes := fsModes.filter (fun e => e.1 != path)
                        fsXattrs := fsXattrs.filter (fun e => e.1 != path)
                        fsOwners := fsOwners.filter (fun e => e.1 != path)
                        st := s'.setReg (x 0) 0
                    else
                      st := s'.setReg (x 0) (errnoValue enoent)
            else if nr == Linux.sysSymlinkat then
              let targetPtr := s'.getReg (x 0)
              let newdirfd := s'.getReg (x 1)
              let linkPtr := s'.getReg (x 2)
              let _ := newdirfd
              match readCStringMem s'.mem targetPtr, readCStringMem s'.mem linkPtr with
              | some target, some raw =>
                  let path := stripTrailingSlash (resolvePathWithCwd proc.cwd raw)
                  if target == "" || path == "" then
                    st := s'.setReg (x 0) (errnoValue enoent)
                  else if pathExistsForDir fsFiles dirs symlinks path then
                    st := s'.setReg (x 0) (errnoValue eexist)
                  else
                    let parent := pathParent path
                    if !(parent == "" || dirExistsR dirs parent) then
                      st := s'.setReg (x 0) (errnoValue enoent)
                    else
                      symlinks := symlinks.push (path, target)
                      st := s'.setReg (x 0) 0
              | _, _ => st := s'.setReg (x 0) (errnoValue efault)
            else if nr == Linux.sysReadlinkat then
              let dirfd := s'.getReg (x 0)
              let pathPtr := s'.getReg (x 1)
              let buf := s'.getReg (x 2)
              let bufsiz := s'.getReg (x 3)
              let _ := dirfd
              match readCStringMem s'.mem pathPtr with
              | none => st := s'.setReg (x 0) (errnoValue efault)
              | some raw =>
                  let path := stripTrailingSlash (resolvePathWithCwd proc.cwd raw)
                  match symlinkLookup? symlinks path with
                  | some target =>
                      if bufsiz > 0 && buf == 0 then
                        st := s'.setReg (x 0) (errnoValue efault)
                      else
                        let bytes := target.toUTF8.toList
                        let n := min bufsiz.toNat bytes.length
                        let mem := fdWriteBytesAt s'.mem buf (bytes.take n)
                        st := { (s'.setReg (x 0) (UInt64.ofNat n)) with mem := mem }
                  | none =>
                      if pathExistsForDir fsFiles dirs symlinks path then
                        st := s'.setReg (x 0) (errnoValue einval)
                      else
                        st := s'.setReg (x 0) (errnoValue enoent)
            else if nr == Linux.sysGetdents64 then
              let fd := s'.getReg (x 0)
              let dirp := s'.getReg (x 1)
              let count := s'.getReg (x 2)
              match proc.fds.lookup fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some entry =>
                  match entry.kind with
                  | .file fileId =>
                      match openFileLookup? openFiles fileId with
                      | none => st := s'.setReg (x 0) (errnoValue ebadf)
                      | some desc =>
                          if !desc.isDir then
                            st := s'.setReg (x 0) (errnoValue enotdir)
                          else
                            let countNat := min count.toNat 16_777_216
                            let all := dirEntriesR fsFiles dirs symlinks desc.path
                            let remaining := all.drop desc.offset
                            match remaining with
                            | [] => st := s'.setReg (x 0) 0
                            | (firstName, _) :: _ =>
                                if countNat < direntReclen firstName then
                                  st := s'.setReg (x 0) (errnoValue einval)
                                else
                                  let (mem, written, newIdx) :=
                                    packDirEntriesR s'.mem dirp countNat remaining desc.offset 0 0
                                  openFiles := openFileSet openFiles fileId
                                    { desc with offset := desc.offset + newIdx }
                                  st := { (s'.setReg (x 0) (UInt64.ofNat written)) with mem := mem }
                  | _ => st := s'.setReg (x 0) (errnoValue enotdir)
            else if nr == Linux.sysNewfstatat then
              let dirfd := s'.getReg (x 0)
              let pathPtr := s'.getReg (x 1)
              let statbuf := s'.getReg (x 2)
              let flags := s'.getReg (x 3)
              let _ := dirfd
              match readCStringMem s'.mem pathPtr with
              | none => st := s'.setReg (x 0) (errnoValue efault)
              | some raw =>
                  let path := stripTrailingSlash (resolvePathWithCwd proc.cwd raw)
                  let follow := (flags &&& atSymlinkNofollow) == 0
                  if statbuf == 0 then
                    st := s'.setReg (x 0) (errnoValue efault)
                  else if !follow && symlinks.any (fun e => e.1 == path) then
                    match symlinkLookup? symlinks path with
                    | none => st := s'.setReg (x 0) (errnoValue enoent)
                    | some target =>
                        let (ou, og) := fsOwnerOf fsOwners path
                        let mem := writeLnkStatStruct s'.mem statbuf
                          target.toUTF8.toList.length ou.toUInt32 og.toUInt32
                        st := { (s'.setReg (x 0) 0) with mem := mem }
                  else
                    let resolved := resolvePathR "" symlinks path
                    if dirExistsR dirs resolved then
                      let (ou, og) := fsOwnerOf fsOwners resolved
                      let mem := writeDirStatStruct s'.mem statbuf
                        (fsModeOf fsModes resolved true) ou.toUInt32 og.toUInt32
                      st := { (s'.setReg (x 0) 0) with mem := mem }
                    else
                      do
                        let (fs1, contentOpt) ← ensureFsFile fsFiles resolved
                        match contentOpt with
                        | none => st := s'.setReg (x 0) (errnoValue enoent)
                        | some content =>
                            fsFiles := fs1
                            let (ou, og) := fsOwnerOf fsOwners resolved
                            let mem := writeFileStatStruct s'.mem statbuf content.size
                              (fsModeOf fsModes resolved false) ou.toUInt32 og.toUInt32
                            st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysLseek then
              let fd := s'.getReg (x 0)
              let offsetArg := s'.getReg (x 1)
              let whence := s'.getReg (x 2)
              match proc.fds.lookup fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some entry =>
                  match entry.kind with
                  | .file fileId =>
                      match openFileLookup? openFiles fileId with
                      | none => st := s'.setReg (x 0) (errnoValue ebadf)
                      | some desc =>
                          if whence > seekEnd then
                            st := s'.setReg (x 0) (errnoValue einval)
                          else
                            let size := (fsFind? fsFiles desc.path).map (fun c => c.size) |>.getD 0
                            let baseInt : Int :=
                              if whence == seekSet then 0
                              else if whence == seekCur then Int.ofNat desc.offset
                              else Int.ofNat size
                            let newOff := baseInt + signedUInt64ToInt offsetArg
                            if newOff < 0 then
                              st := s'.setReg (x 0) (errnoValue einval)
                            else
                              let newNat := newOff.toNat
                              openFiles := openFileSet openFiles fileId
                                { desc with offset := newNat }
                              st := s'.setReg (x 0) (UInt64.ofNat newNat)
                  | _ => st := s'.setReg (x 0) (errnoValue espipe)
            else if nr == Linux.sysIoctl then
              let fd := s'.getReg (x 0)
              let request := s'.getReg (x 1)
              let arg := s'.getReg (x 2)
              match proc.fds.lookup fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some entry =>
                  if request == Linux.ioctlFioclex || request == Linux.ioctlFionclex then
                    let fds' := proc.fds.setEntry fd { entry with cloexec := request == Linux.ioctlFioclex }
                    proc := { proc with fds := fds' }
                    st := s'.setReg (x 0) 0
                  else if request == Linux.ioctlFionread then
                    if arg == 0 then
                      st := s'.setReg (x 0) (errnoValue efault)
                    else
                      match entry.kind with
                      | .file fileId =>
                          match openFileLookup? openFiles fileId with
                          | none => st := s'.setReg (x 0) (errnoValue ebadf)
                          | some desc =>
                              do
                                fsFiles := flushSharedPathRegions proc.mem proc.regions fsFiles desc.path
                                match fsFind? fsFiles desc.path with
                                | none => st := s'.setReg (x 0) (errnoValue ebadf)
                                | some content =>
                                    let avail := if desc.offset >= content.size then 0 else content.size - desc.offset
                                    let mem := s'.mem.write32 arg avail.toUInt32
                                    st := { (s'.setReg (x 0) 0) with mem := mem }
                      | .pipeRead pipeId =>
                          match pipeLookup? pipes pipeId with
                          | none => st := s'.setReg (x 0) (errnoValue ebadf)
                          | some bufPipe =>
                              let mem := s'.mem.write32 arg bufPipe.size.toUInt32
                              st := { (s'.setReg (x 0) 0) with mem := mem }
                      | .socket socketId =>
                          match socketLookup? sockets socketId with
                          | none => st := s'.setReg (x 0) (errnoValue ebadf)
                          | some stSock =>
                              let mem := s'.mem.write32 arg stSock.recvQueue.length.toUInt32
                              st := { (s'.setReg (x 0) 0) with mem := mem }
                      | .stdin | .stdout | .stderr =>
                          let mem := s'.mem.write32 arg 0
                          st := { (s'.setReg (x 0) 0) with mem := mem }
                      | _ => st := s'.setReg (x 0) (errnoValue enotty)
                  else if request == Linux.ioctlFionbio then
                    if arg == 0 then
                      st := s'.setReg (x 0) (errnoValue efault)
                    else
                      let enable := s'.mem.read32 arg != 0
                      match entry.kind with
                      | .file fileId =>
                          match openFileLookup? openFiles fileId with
                          | none => st := s'.setReg (x 0) (errnoValue ebadf)
                          | some desc =>
                              let newFlags :=
                                if enable then desc.statusFlags ||| oNonblock
                                else desc.statusFlags &&& ~~~oNonblock
                              let ofs' := openFileSet openFiles fileId { desc with statusFlags := newFlags }
                              openFiles := ofs'
                              st := s'.setReg (x 0) 0
                      | .eventfd eventId =>
                          match eventFdLookup? eventfds eventId with
                          | none => st := s'.setReg (x 0) (errnoValue ebadf)
                          | some ef =>
                              eventfds := eventFdSet eventfds eventId { ef with nonblock := enable }
                              st := s'.setReg (x 0) 0
                      | .socket socketId =>
                          match socketLookup? sockets socketId with
                          | none => st := s'.setReg (x 0) (errnoValue ebadf)
                          | some stSock =>
                              sockets := socketSet sockets socketId { stSock with nonblock := enable }
                              st := s'.setReg (x 0) 0
                      | .signalfd signalFdId =>
                          match signalfdLookup? signalfds signalFdId with
                          | none => st := s'.setReg (x 0) (errnoValue ebadf)
                          | some sf =>
                              signalfds := signalfdSet signalfds signalFdId { sf with nonblock := enable }
                              st := s'.setReg (x 0) 0
                      | .timerfd timerId =>
                          match timerfdLookup? timerfds timerId with
                          | none => st := s'.setReg (x 0) (errnoValue ebadf)
                          | some stT =>
                              timerfds := timerfdSet timerfds timerId { stT with nonblock := enable }
                              st := s'.setReg (x 0) 0
                      | _ => st := s'.setReg (x 0) 0
                  else
                    st := s'.setReg (x 0) (errnoValue enotty)
            else if nr == Linux.sysReadahead then
              let fd := s'.getReg (x 0)
              match proc.fds.lookup fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some entry =>
                  match entry.kind with
                  | .file fileId =>
                      match openFileLookup? openFiles fileId with
                      | none => st := s'.setReg (x 0) (errnoValue ebadf)
                      | some desc =>
                          if desc.readable then
                            st := s'.setReg (x 0) 0
                          else
                            st := s'.setReg (x 0) (errnoValue ebadf)
                  | _ => st := s'.setReg (x 0) (errnoValue einval)
            else if nr == Linux.sysFadvise64 then
              let fd := s'.getReg (x 0)
              let len := s'.getReg (x 2)
              let advice := s'.getReg (x 3)
              match proc.fds.lookup fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some entry =>
                  if advice > fadvNoreuse then
                    st := s'.setReg (x 0) (errnoValue einval)
                  else if len >= 0x8000000000000000 then
                    st := s'.setReg (x 0) (errnoValue einval)
                  else
                    match entry.kind with
                    | .file fileId =>
                        match openFileLookup? openFiles fileId with
                        | none => st := s'.setReg (x 0) (errnoValue ebadf)
                        | some _ => st := s'.setReg (x 0) 0
                    | _ => st := s'.setReg (x 0) (errnoValue espipe)
            else if nr == Linux.sysSyncFileRange then
              let fd := s'.getReg (x 0)
              let offset := s'.getReg (x 1)
              let nbytes := s'.getReg (x 2)
              let flags := s'.getReg (x 3)
              match proc.fds.lookup fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some entry =>
                  if (flags &&& ~~~syncFileRangeSupportedFlagsMask) != 0 then
                    st := s'.setReg (x 0) (errnoValue einval)
                  else if offset >= 0x8000000000000000 || nbytes >= 0x8000000000000000 then
                    st := s'.setReg (x 0) (errnoValue einval)
                  else
                    match entry.kind with
                    | .file fileId =>
                        match openFileLookup? openFiles fileId with
                        | none => st := s'.setReg (x 0) (errnoValue ebadf)
                        | some _ => st := s'.setReg (x 0) 0
                    | _ => st := s'.setReg (x 0) (errnoValue espipe)
            else if nr == Linux.sysSync then
              st := s'.setReg (x 0) 0
            else if nr == Linux.sysSyncfs then
              let fd := s'.getReg (x 0)
              match proc.fds.lookup fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some _ => st := s'.setReg (x 0) 0
            else if nr == Linux.sysFlock then
              let fd := s'.getReg (x 0)
              let op := s'.getReg (x 1)
              let mode := op &&& flockModeMask
              if (op &&& ~~~flockSupportedMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if !(mode == lockSh || mode == lockEx || mode == lockUn) then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                match proc.fds.lookup fd with
                | none => st := s'.setReg (x 0) (errnoValue ebadf)
                | some entry =>
                    match entry.kind with
                    | .file fileId =>
                        match openFileLookup? openFiles fileId with
                        | none => st := s'.setReg (x 0) (errnoValue ebadf)
                        | some desc =>
                            if mode == lockUn then
                              flocks := flocks.filter (fun (e : String × UInt64 × Nat) =>
                                !(e.1 == desc.path && e.2.1 == fileId))
                              st := s'.setReg (x 0) 0
                            else
                              let conflict := flocks.any (fun (e : String × UInt64 × Nat) =>
                                e.1 == desc.path && e.2.1 != fileId &&
                                  (mode == lockEx || e.2.2 == 2))
                              if conflict then
                                st := s'.setReg (x 0) (errnoValue eagain)
                              else
                                flocks :=
                                  (flocks.filter (fun (e : String × UInt64 × Nat) =>
                                    !(e.1 == desc.path && e.2.1 == fileId))).push
                                    (desc.path, (fileId, mode.toNat))
                                st := s'.setReg (x 0) 0
                    | _ => st := s'.setReg (x 0) (errnoValue ebadf)
            else if nr == Linux.sysProcessVmReadv || nr == Linux.sysProcessVmWritev then
              let targetPid := s'.getReg (x 0)
              let localIov := s'.getReg (x 1)
              let liovcnt := s'.getReg (x 2)
              let remoteIov := s'.getReg (x 3)
              let riovcnt := s'.getReg (x 4)
              let flags := s'.getReg (x 5)
              if flags != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                match findProcess? processes targetPid with
                | none => st := s'.setReg (x 0) (errnoValue esrch)
                | some targetProc =>
                    let targetMem :=
                      if targetPid == proc.pid then s'.mem else targetProc.mem
                    match parseIovecEntries s'.mem localIov liovcnt.toNat,
                        parseIovecEntries targetMem remoteIov riovcnt.toNat with
                    | some (localEntries, localTotal), some (remoteEntries, remoteTotal) =>
                        if nr == Linux.sysProcessVmReadv then
                          let remoteBytes := gatherIovecBytes targetMem remoteEntries
                          let data := remoteBytes.extract 0 (min localTotal remoteTotal)
                          let (mem', written) := scatterPipeBytes s'.mem localEntries data
                          st := { (s'.setReg (x 0) (UInt64.ofNat written)) with mem := mem' }
                        else
                          let localBytes := gatherIovecBytes s'.mem localEntries
                          let data := localBytes.extract 0 (min localTotal remoteTotal)
                          let (mem', written) := scatterPipeBytes targetMem remoteEntries data
                          if targetPid == proc.pid then
                            st := { (s'.setReg (x 0) (UInt64.ofNat written)) with mem := mem' }
                          else
                            processes := updateProcess processes { targetProc with mem := mem' }
                            st := s'.setReg (x 0) (UInt64.ofNat written)
                    | _, _ => st := s'.setReg (x 0) (errnoValue einval)
            else if nr == Linux.sysCopyFileRange then
              let fdIn := s'.getReg (x 0)
              let offIn := s'.getReg (x 1)
              let fdOut := s'.getReg (x 2)
              let offOut := s'.getReg (x 3)
              let len := s'.getReg (x 4)
              let flags := s'.getReg (x 5)
              let lenNat := min len.toNat 16_777_216
              if flags != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                match proc.fds.lookup fdIn, proc.fds.lookup fdOut with
                | none, _ => st := s'.setReg (x 0) (errnoValue ebadf)
                | _, none => st := s'.setReg (x 0) (errnoValue ebadf)
                | some inEntry, some outEntry =>
                    match inEntry.kind, outEntry.kind with
                    | .file inFileId, .file outFileId =>
                        match openFileLookup? openFiles inFileId, openFileLookup? openFiles outFileId with
                        | none, _ => st := s'.setReg (x 0) (errnoValue ebadf)
                        | _, none => st := s'.setReg (x 0) (errnoValue ebadf)
                        | some inDesc, some outDesc =>
                            if !inDesc.readable || !outDesc.writable then
                              st := s'.setReg (x 0) (errnoValue ebadf)
                            else
                              let explicitIn := offIn != 0
                              let explicitOut := offOut != 0
                              let inOffsetVal :=
                                if explicitIn then s'.mem.read64 offIn
                                else UInt64.ofNat inDesc.offset
                              let outOffsetVal :=
                                if explicitOut then s'.mem.read64 offOut
                                else UInt64.ofNat outDesc.offset
                              if (explicitIn && inOffsetVal >= 0x8000000000000000) ||
                                  (explicitOut && outOffsetVal >= 0x8000000000000000) then
                                st := s'.setReg (x 0) (errnoValue einval)
                              else
                                do
                                  fsFiles := flushSharedPathRegions proc.mem proc.regions fsFiles inDesc.path
                                  fsFiles := flushSharedPathRegions proc.mem proc.regions fsFiles outDesc.path
                                  match fsFind? fsFiles inDesc.path with
                                  | none => st := s'.setReg (x 0) (errnoValue ebadf)
                                  | some inContent =>
                                      match fsFind? fsFiles outDesc.path with
                                      | none => st := s'.setReg (x 0) (errnoValue ebadf)
                                      | some outContent =>
                                          let inOff := inOffsetVal.toNat
                                          let outOff := outOffsetVal.toNat
                                          let n := if inOff >= inContent.size then 0
                                            else min lenNat (inContent.size - inOff)
                                          let chunk := inContent.extract inOff (inOff + n)
                                          fsFiles := fsSet fsFiles outDesc.path
                                            (arrayWriteAt outContent outOff chunk)
                                          let newInOff := inOff + n
                                          let newOutOff := outOff + n
                                          let ofs1 :=
                                            if !explicitIn then
                                              openFileSet openFiles inFileId
                                                { inDesc with offset := newInOff }
                                            else openFiles
                                          let ofs2 :=
                                            if !explicitOut then
                                              openFileSet ofs1 outFileId
                                                { outDesc with offset := newOutOff }
                                            else ofs1
                                          openFiles := ofs2
                                          let mem1 :=
                                            if explicitIn then
                                              s'.mem.write64 offIn (UInt64.ofNat newInOff)
                                            else s'.mem
                                          let mem2 :=
                                            if explicitOut then
                                              mem1.write64 offOut (UInt64.ofNat newOutOff)
                                            else mem1
                                          st := { (s'.setReg (x 0) (UInt64.ofNat n)) with mem := mem2 }
                    | _, _ => st := s'.setReg (x 0) (errnoValue einval)
            else if nr == Linux.sysSendfile then
              let outFd := s'.getReg (x 0)
              let inFd := s'.getReg (x 1)
              let offsetPtr := s'.getReg (x 2)
              let count := min (s'.getReg (x 3)).toNat 16_777_216
              match proc.fds.lookup outFd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some outEntry =>
                  match proc.fds.lookup inFd with
                  | none => st := s'.setReg (x 0) (errnoValue ebadf)
                  | some inEntry =>
                      match inEntry.kind with
                      | .file inFileId =>
                          match openFileLookup? openFiles inFileId with
                          | none => st := s'.setReg (x 0) (errnoValue ebadf)
                          | some inDesc =>
                              if !inDesc.readable then
                                st := s'.setReg (x 0) (errnoValue ebadf)
                              else
                                let explicitOffset := offsetPtr != 0
                                let offsetVal :=
                                  if explicitOffset then s'.mem.read64 offsetPtr
                                  else UInt64.ofNat inDesc.offset
                                if explicitOffset && offsetVal >= 0x8000000000000000 then
                                  st := s'.setReg (x 0) (errnoValue einval)
                                else
                                  do
                                    fsFiles := flushSharedPathRegions proc.mem proc.regions fsFiles inDesc.path
                                    match fsFind? fsFiles inDesc.path with
                                    | none => st := s'.setReg (x 0) (errnoValue ebadf)
                                    | some content =>
                                      let inOff := offsetVal.toNat
                                      let n := if inOff >= content.size then 0
                                        else min count (content.size - inOff)
                                      let chunk := content.extract inOff (inOff + n)
                                      let newInOff := inOff + n
                                      match outEntry.kind with
                                      | .file outFileId =>
                                          match openFileLookup? openFiles outFileId with
                                          | none => st := s'.setReg (x 0) (errnoValue ebadf)
                                          | some outDesc =>
                                              if !outDesc.writable then
                                                st := s'.setReg (x 0) (errnoValue ebadf)
                                              else
                                                match fsFind? fsFiles outDesc.path with
                                                | none => st := s'.setReg (x 0) (errnoValue ebadf)
                                                | some outContent =>
                                                    let writeOffset :=
                                                      if (outDesc.statusFlags &&& oAppend) != 0 then outContent.size
                                                      else outDesc.offset
                                                    fsFiles := fsSet fsFiles outDesc.path
                                                      (arrayWriteAt outContent writeOffset chunk)
                                                    openFiles := openFileSet openFiles outFileId
                                                      { outDesc with offset := writeOffset + n }
                                                    if explicitOffset then
                                                      let mem := s'.mem.write64 offsetPtr (UInt64.ofNat newInOff)
                                                      st := { (s'.setReg (x 0) (UInt64.ofNat n)) with mem := mem }
                                                    else
                                                      openFiles := openFileSet openFiles inFileId
                                                        { inDesc with offset := newInOff }
                                                      st := s'.setReg (x 0) (UInt64.ofNat n)
                                      | .socket socketId =>
                                          match socketLookup? sockets socketId with
                                          | none => st := s'.setReg (x 0) (errnoValue ebadf)
                                          | some stSock =>
                                              if stSock.writeShutdown then
                                                st := s'.setReg (x 0) (errnoValue epipe)
                                              else
                                                match stSock.peerId with
                                                | none => st := s'.setReg (x 0) (errnoValue enotconn)
                                                | some peerId =>
                                                    if !socketRefExistsR processes peerId then
                                                      st := s'.setReg (x 0) (errnoValue epipe)
                                                    else
                                                      match socketLookup? sockets peerId with
                                                      | none => st := s'.setReg (x 0) (errnoValue epipe)
                                                      | some peerSt =>
                                                          sockets := socketSet sockets peerId
                                                            { peerSt with recvQueue := peerSt.recvQueue ++ chunk.toList }
                                                          if explicitOffset then
                                                            let mem := s'.mem.write64 offsetPtr (UInt64.ofNat newInOff)
                                                            st := { (s'.setReg (x 0) (UInt64.ofNat n)) with mem := mem }
                                                          else
                                                            openFiles := openFileSet openFiles inFileId
                                                              { inDesc with offset := newInOff }
                                                            st := s'.setReg (x 0) (UInt64.ofNat n)
                                      | _ => st := s'.setReg (x 0) (errnoValue einval)
                      | _ => st := s'.setReg (x 0) (errnoValue einval)
            else if nr == Linux.sysVmsplice then
              let fd := s'.getReg (x 0)
              let iov := s'.getReg (x 1)
              let iovcnt := (s'.getReg (x 2)).toNat
              let flags := s'.getReg (x 3)
              if (flags &&& ~~~Linux.spliceSupportedFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                match proc.fds.lookup fd with
                | none => st := s'.setReg (x 0) (errnoValue ebadf)
                | some entry =>
                    match entry.kind with
                    | .pipeWrite pipeId =>
                        match parseIovecEntries s'.mem iov iovcnt with
                        | none => st := s'.setReg (x 0) (errnoValue einval)
                        | some (entries, total) =>
                            if total == 0 then
                              st := s'.setReg (x 0) 0
                            else if !pipeHasReader processes pipeId then
                              st := s'.setReg (x 0) (errnoValue epipe)
                            else
                              match pipeLookup? pipes pipeId with
                              | none => st := s'.setReg (x 0) (errnoValue ebadf)
                              | some bufPipe =>
                                  let data := gatherIovecBytes s'.mem entries
                                  pipes := pipeSet pipes pipeId (bufPipe ++ data)
                                  st := s'.setReg (x 0) (UInt64.ofNat total)
                    | .pipeRead pipeId =>
                        match parseIovecEntries s'.mem iov iovcnt with
                        | none => st := s'.setReg (x 0) (errnoValue einval)
                        | some (entries, total) =>
                            if total == 0 then
                              st := s'.setReg (x 0) 0
                            else
                              match pipeLookup? pipes pipeId with
                              | none => st := s'.setReg (x 0) (errnoValue ebadf)
                              | some bufPipe =>
                                  if bufPipe.size == 0 then
                                    if pipeHasWriter processes pipeId then
                                      st := s'.setReg (x 0) (errnoValue eagain)
                                    else
                                      st := s'.setReg (x 0) 0
                                  else
                                    let n := min total bufPipe.size
                                    let chunk := bufPipe.extract 0 n
                                    let rest := bufPipe.extract n bufPipe.size
                                    let (mem', got) := scatterPipeBytes s'.mem entries chunk
                                    pipes := pipeSet pipes pipeId rest
                                    st := { (s'.setReg (x 0) (UInt64.ofNat got)) with mem := mem' }
                    | _ => st := s'.setReg (x 0) (errnoValue ebadf)
            else if nr == Linux.sysTee then
              let fdIn := s'.getReg (x 0)
              let fdOut := s'.getReg (x 1)
              let len := min (s'.getReg (x 2)).toNat 16_777_216
              let flags := s'.getReg (x 3)
              if (flags &&& ~~~Linux.spliceSupportedFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                match proc.fds.lookup fdIn, proc.fds.lookup fdOut with
                | none, _ | _, none => st := s'.setReg (x 0) (errnoValue ebadf)
                | some inEntry, some outEntry =>
                    let inIsPipe := match inEntry.kind with
                      | .pipeRead _ | .pipeWrite _ => true
                      | _ => false
                    let outIsPipe := match outEntry.kind with
                      | .pipeRead _ | .pipeWrite _ => true
                      | _ => false
                    if !inIsPipe || !outIsPipe then
                      st := s'.setReg (x 0) (errnoValue einval)
                    else
                      match inEntry.kind, outEntry.kind with
                      | .pipeRead inId, .pipeWrite outId =>
                          if len == 0 then
                            st := s'.setReg (x 0) 0
                          else if !pipeHasReader processes outId then
                            st := s'.setReg (x 0) (errnoValue epipe)
                          else
                            match pipeLookup? pipes inId, pipeLookup? pipes outId with
                            | none, _ | _, none => st := s'.setReg (x 0) (errnoValue ebadf)
                            | some inBuf, some outBuf =>
                                if inBuf.size == 0 then
                                  if pipeHasWriter processes inId then
                                    st := s'.setReg (x 0) (errnoValue eagain)
                                  else
                                    st := s'.setReg (x 0) 0
                                else
                                  let n := min len inBuf.size
                                  let chunk := inBuf.extract 0 n
                                  pipes := pipeSet pipes outId (outBuf ++ chunk)
                                  st := s'.setReg (x 0) (UInt64.ofNat n)
                      | _, _ => st := s'.setReg (x 0) (errnoValue ebadf)
            else if nr == Linux.sysSplice then
              let fdIn := s'.getReg (x 0)
              let offIn := s'.getReg (x 1)
              let fdOut := s'.getReg (x 2)
              let offOut := s'.getReg (x 3)
              let len := min (s'.getReg (x 4)).toNat 16_777_216
              let flags := s'.getReg (x 5)
              match proc.fds.lookup fdIn, proc.fds.lookup fdOut with
              | none, _ | _, none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some inEntry, some outEntry =>
                  let inIsPipe := match inEntry.kind with
                    | .pipeRead _ | .pipeWrite _ => true
                    | _ => false
                  let outIsPipe := match outEntry.kind with
                    | .pipeRead _ | .pipeWrite _ => true
                    | _ => false
                  let inputOk := match inEntry.kind with
                    | .pipeRead _ => true
                    | .file fileId => match openFileLookup? openFiles fileId with
                        | some desc => desc.readable
                        | none => false
                    | _ => false
                  let outputOk := match outEntry.kind with
                    | .pipeWrite _ => true
                    | .file fileId => match openFileLookup? openFiles fileId with
                        | some desc => desc.writable
                        | none => false
                    | .socket socketId => (socketLookup? sockets socketId).isSome
                    | _ => false
                  if len == 0 then
                    st := s'.setReg (x 0) 0
                  else if (flags &&& ~~~Linux.spliceSupportedFlagsMask) != 0 then
                    st := s'.setReg (x 0) (errnoValue einval)
                  else if !inIsPipe && !outIsPipe then
                    st := s'.setReg (x 0) (errnoValue einval)
                  else if !inputOk || !outputOk then
                    st := s'.setReg (x 0) (errnoValue ebadf)
                  else
                    let inExplicit := offIn != 0
                    let outExplicit := offOut != 0
                    let inOffsetVal := if inExplicit then s'.mem.read64 offIn else 0
                    let outOffsetVal := if outExplicit then s'.mem.read64 offOut else 0
                    if (inIsPipe && inExplicit) || (outIsPipe && outExplicit) then
                      st := s'.setReg (x 0) (errnoValue espipe)
                    else if (match outEntry.kind with | .socket _ => outExplicit | _ => false) then
                      st := s'.setReg (x 0) (errnoValue espipe)
                    else if inExplicit && !inIsPipe && inOffsetVal >= 0x8000000000000000 then
                      st := s'.setReg (x 0) (errnoValue einval)
                    else if outExplicit && !outIsPipe &&
                        (match outEntry.kind with | .file _ => true | _ => false) &&
                        outOffsetVal >= 0x8000000000000000 then
                      st := s'.setReg (x 0) (errnoValue einval)
                    else
                      match inEntry.kind, outEntry.kind with
                      | .pipeRead inId, .pipeWrite outId =>
                          if !pipeHasReader processes outId then
                            st := s'.setReg (x 0) (errnoValue epipe)
                          else
                            match pipeLookup? pipes inId, pipeLookup? pipes outId with
                            | none, _ | _, none => st := s'.setReg (x 0) (errnoValue ebadf)
                            | some inBuf, some outBuf =>
                                if inBuf.size == 0 then
                                  if pipeHasWriter processes inId then
                                    st := s'.setReg (x 0) (errnoValue eagain)
                                  else
                                    st := s'.setReg (x 0) 0
                                else
                                  let n := min len inBuf.size
                                  let chunk := inBuf.extract 0 n
                                  let rest := inBuf.extract n inBuf.size
                                  if inId == outId then
                                    st := s'.setReg (x 0) (UInt64.ofNat n)
                                  else
                                    pipes := pipeSet pipes inId rest
                                    pipes := pipeSet pipes outId (outBuf ++ chunk)
                                    st := s'.setReg (x 0) (UInt64.ofNat n)
                      | .file inFileId, .pipeWrite outId =>
                          if !pipeHasReader processes outId then
                            st := s'.setReg (x 0) (errnoValue epipe)
                          else
                            match openFileLookup? openFiles inFileId with
                            | none => st := s'.setReg (x 0) (errnoValue ebadf)
                            | some inDesc =>
                                if !inDesc.readable then
                                  st := s'.setReg (x 0) (errnoValue ebadf)
                                else
                                  match pipeLookup? pipes outId with
                                  | none => st := s'.setReg (x 0) (errnoValue ebadf)
                                  | some outBuf =>
                                      do
                                        fsFiles := flushSharedPathRegions proc.mem proc.regions fsFiles inDesc.path
                                        match fsFind? fsFiles inDesc.path with
                                        | none => st := s'.setReg (x 0) (errnoValue ebadf)
                                        | some content =>
                                            let inOff := if inExplicit then inOffsetVal.toNat else inDesc.offset
                                            let n := if inOff >= content.size then 0
                                              else min len (content.size - inOff)
                                            let chunk := content.extract inOff (inOff + n)
                                            let newInOff := inOff + n
                                            pipes := pipeSet pipes outId (outBuf ++ chunk)
                                            if inExplicit then
                                              let mem := s'.mem.write64 offIn (UInt64.ofNat newInOff)
                                              st := { (s'.setReg (x 0) (UInt64.ofNat n)) with mem := mem }
                                            else
                                              openFiles := openFileSet openFiles inFileId
                                                { inDesc with offset := newInOff }
                                              st := s'.setReg (x 0) (UInt64.ofNat n)
                      | .pipeRead inId, .file outFileId =>
                          match openFileLookup? openFiles outFileId with
                          | none => st := s'.setReg (x 0) (errnoValue ebadf)
                          | some outDesc =>
                              if !outDesc.writable then
                                st := s'.setReg (x 0) (errnoValue ebadf)
                              else
                                match pipeLookup? pipes inId with
                                | none => st := s'.setReg (x 0) (errnoValue ebadf)
                                | some inBuf =>
                                    if inBuf.size == 0 then
                                      if pipeHasWriter processes inId then
                                        st := s'.setReg (x 0) (errnoValue eagain)
                                      else
                                        st := s'.setReg (x 0) 0
                                    else
                                      do
                                        fsFiles := flushSharedPathRegions proc.mem proc.regions fsFiles outDesc.path
                                        match fsFind? fsFiles outDesc.path with
                                        | none => st := s'.setReg (x 0) (errnoValue ebadf)
                                        | some outContent =>
                                            let n := min len inBuf.size
                                            let chunk := inBuf.extract 0 n
                                            let rest := inBuf.extract n inBuf.size
                                            let outOff :=
                                              if outExplicit then outOffsetVal.toNat
                                              else if (outDesc.statusFlags &&& oAppend) != 0 then outContent.size
                                              else outDesc.offset
                                            if (outDesc.seals &&& (fSealWrite ||| fSealFutureWrite)) != 0 then
                                              st := s'.setReg (x 0) (errnoValue eperm)
                                            else if outOff + n > outContent.size &&
                                                (outDesc.seals &&& fSealGrow) != 0 then
                                              st := s'.setReg (x 0) (errnoValue eperm)
                                            else
                                              let newOutOff := outOff + n
                                              fsFiles := fsSet fsFiles outDesc.path
                                                (arrayWriteAt outContent outOff chunk)
                                              pipes := pipeSet pipes inId rest
                                              if outExplicit then
                                                let mem := s'.mem.write64 offOut (UInt64.ofNat newOutOff)
                                                st := { (s'.setReg (x 0) (UInt64.ofNat n)) with mem := mem }
                                              else
                                                openFiles := openFileSet openFiles outFileId
                                                  { outDesc with offset := newOutOff }
                                                st := s'.setReg (x 0) (UInt64.ofNat n)
                      | .pipeRead inId, .socket socketId =>
                          match socketLookup? sockets socketId with
                          | none => st := s'.setReg (x 0) (errnoValue ebadf)
                          | some stSock =>
                              if stSock.writeShutdown then
                                st := s'.setReg (x 0) (errnoValue epipe)
                              else
                                match stSock.peerId with
                                | none => st := s'.setReg (x 0) (errnoValue enotconn)
                                | some peerId =>
                                    if !socketRefExistsR processes peerId then
                                      st := s'.setReg (x 0) (errnoValue epipe)
                                    else
                                      match socketLookup? sockets peerId with
                                      | none => st := s'.setReg (x 0) (errnoValue epipe)
                                      | some peerSt =>
                                          match pipeLookup? pipes inId with
                                          | none => st := s'.setReg (x 0) (errnoValue ebadf)
                                          | some inBuf =>
                                              if inBuf.size == 0 then
                                                if pipeHasWriter processes inId then
                                                  st := s'.setReg (x 0) (errnoValue eagain)
                                                else
                                                  st := s'.setReg (x 0) 0
                                              else
                                                let n := min len inBuf.size
                                                let chunk := inBuf.extract 0 n
                                                let rest := inBuf.extract n inBuf.size
                                                pipes := pipeSet pipes inId rest
                                                sockets := socketSet sockets peerId
                                                  { peerSt with recvQueue := peerSt.recvQueue ++ chunk.toList }
                                                st := s'.setReg (x 0) (UInt64.ofNat n)
                      | _, _ => st := s'.setReg (x 0) (errnoValue einval)
            else if nr == Linux.sysSetxattr || nr == Linux.sysLsetxattr then
              let pathPtr := s'.getReg (x 0)
              let namePtr := s'.getReg (x 1)
              let valuePtr := s'.getReg (x 2)
              let size := s'.getReg (x 3)
              let flags := s'.getReg (x 4)
              let follow := nr == Linux.sysSetxattr
              if pathPtr == 0 || namePtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else if size > UInt64.ofNat Linux.xattrValueMaxLen then
                st := s'.setReg (x 0) (errnoValue e2big)
              else if valuePtr == 0 && size != 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                match readCStringMem s'.mem pathPtr, readCStringMem s'.mem namePtr with
                | none, _ | _, none => st := s'.setReg (x 0) (errnoValue efault)
                | some raw, some name =>
                    if !xattrNameValidR name then
                      st := s'.setReg (x 0) (errnoValue erange)
                    else
                      let path :=
                        if follow then resolvePathR proc.cwd symlinks raw
                        else stripTrailingSlash (resolvePathWithCwd proc.cwd raw)
                      if !pathExistsForDir fsFiles dirs symlinks path then
                        st := s'.setReg (x 0) (errnoValue enoent)
                      else
                        let value := xattrReadValueR s'.mem valuePtr size
                        let (xs', res) := xattrSetR fsXattrs path name value flags
                        fsXattrs := xs'
                        st := s'.setReg (x 0) res
            else if nr == Linux.sysGetxattr || nr == Linux.sysLgetxattr then
              let pathPtr := s'.getReg (x 0)
              let namePtr := s'.getReg (x 1)
              let valuePtr := s'.getReg (x 2)
              let size := s'.getReg (x 3)
              let follow := nr == Linux.sysGetxattr
              if pathPtr == 0 || namePtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                match readCStringMem s'.mem pathPtr, readCStringMem s'.mem namePtr with
                | none, _ | _, none => st := s'.setReg (x 0) (errnoValue efault)
                | some raw, some name =>
                    if !xattrNameValidR name then
                      st := s'.setReg (x 0) (errnoValue erange)
                    else
                      let path :=
                        if follow then resolvePathR proc.cwd symlinks raw
                        else stripTrailingSlash (resolvePathWithCwd proc.cwd raw)
                      if !pathExistsForDir fsFiles dirs symlinks path then
                        st := s'.setReg (x 0) (errnoValue enoent)
                      else
                        let (mem', res) := xattrGetR fsXattrs s'.mem path name valuePtr size
                        st := { (s'.setReg (x 0) res) with mem := mem' }
            else if nr == Linux.sysListxattr || nr == Linux.sysLlistxattr then
              let pathPtr := s'.getReg (x 0)
              let listPtr := s'.getReg (x 1)
              let size := s'.getReg (x 2)
              let follow := nr == Linux.sysListxattr
              if pathPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                match readCStringMem s'.mem pathPtr with
                | none => st := s'.setReg (x 0) (errnoValue efault)
                | some raw =>
                    let path :=
                      if follow then resolvePathR proc.cwd symlinks raw
                      else stripTrailingSlash (resolvePathWithCwd proc.cwd raw)
                    if !pathExistsForDir fsFiles dirs symlinks path then
                      st := s'.setReg (x 0) (errnoValue enoent)
                    else
                      let (mem', res) := xattrListR fsXattrs s'.mem path listPtr size
                      st := { (s'.setReg (x 0) res) with mem := mem' }
            else if nr == Linux.sysRemovexattr || nr == Linux.sysLremovexattr then
              let pathPtr := s'.getReg (x 0)
              let namePtr := s'.getReg (x 1)
              let follow := nr == Linux.sysRemovexattr
              if pathPtr == 0 || namePtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                match readCStringMem s'.mem pathPtr, readCStringMem s'.mem namePtr with
                | none, _ | _, none => st := s'.setReg (x 0) (errnoValue efault)
                | some raw, some name =>
                    if !xattrNameValidR name then
                      st := s'.setReg (x 0) (errnoValue erange)
                    else
                      let path :=
                        if follow then resolvePathR proc.cwd symlinks raw
                        else stripTrailingSlash (resolvePathWithCwd proc.cwd raw)
                      if !pathExistsForDir fsFiles dirs symlinks path then
                        st := s'.setReg (x 0) (errnoValue enoent)
                      else
                        let (xs', res) := xattrRemoveR fsXattrs path name
                        fsXattrs := xs'
                        st := s'.setReg (x 0) res
            else if nr == Linux.sysFsetxattr then
              let fd := s'.getReg (x 0)
              let namePtr := s'.getReg (x 1)
              let valuePtr := s'.getReg (x 2)
              let size := s'.getReg (x 3)
              let flags := s'.getReg (x 4)
              match runnerFileName? proc openFiles fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some path =>
                  if namePtr == 0 then st := s'.setReg (x 0) (errnoValue efault)
                  else if size > UInt64.ofNat Linux.xattrValueMaxLen then
                    st := s'.setReg (x 0) (errnoValue e2big)
                  else if valuePtr == 0 && size != 0 then
                    st := s'.setReg (x 0) (errnoValue efault)
                  else
                    match readCStringMem s'.mem namePtr with
                    | none => st := s'.setReg (x 0) (errnoValue efault)
                    | some name =>
                        if !xattrNameValidR name then
                          st := s'.setReg (x 0) (errnoValue erange)
                        else
                          let value := xattrReadValueR s'.mem valuePtr size
                          let (xs', res) := xattrSetR fsXattrs path name value flags
                          fsXattrs := xs'
                          st := s'.setReg (x 0) res
            else if nr == Linux.sysFgetxattr then
              let fd := s'.getReg (x 0)
              let namePtr := s'.getReg (x 1)
              let valuePtr := s'.getReg (x 2)
              let size := s'.getReg (x 3)
              match runnerFileName? proc openFiles fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some path =>
                  if namePtr == 0 then st := s'.setReg (x 0) (errnoValue efault)
                  else
                    match readCStringMem s'.mem namePtr with
                    | none => st := s'.setReg (x 0) (errnoValue efault)
                    | some name =>
                        if !xattrNameValidR name then
                          st := s'.setReg (x 0) (errnoValue erange)
                        else
                          let (mem', res) := xattrGetR fsXattrs s'.mem path name valuePtr size
                          st := { (s'.setReg (x 0) res) with mem := mem' }
            else if nr == Linux.sysFlistxattr then
              let fd := s'.getReg (x 0)
              let listPtr := s'.getReg (x 1)
              let size := s'.getReg (x 2)
              match runnerFileName? proc openFiles fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some path =>
                  let (mem', res) := xattrListR fsXattrs s'.mem path listPtr size
                  st := { (s'.setReg (x 0) res) with mem := mem' }
            else if nr == Linux.sysFremovexattr then
              let fd := s'.getReg (x 0)
              let namePtr := s'.getReg (x 1)
              match runnerFileName? proc openFiles fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some path =>
                  if namePtr == 0 then st := s'.setReg (x 0) (errnoValue efault)
                  else
                    match readCStringMem s'.mem namePtr with
                    | none => st := s'.setReg (x 0) (errnoValue efault)
                    | some name =>
                        if !xattrNameValidR name then
                          st := s'.setReg (x 0) (errnoValue erange)
                        else
                          let (xs', res) := xattrRemoveR fsXattrs path name
                          fsXattrs := xs'
                          st := s'.setReg (x 0) res
            else if nr == Linux.sysFcntl then
              let fd := s'.getReg (x 0)
              let cmd := s'.getReg (x 1)
              let arg := s'.getReg (x 2)
              match proc.fds.lookup fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some entry =>
                  let limit := (rlimitGet proc.rlimits rlimitNofile).cur.toNat
                  if cmd == fDupFd || cmd == fDupFdCloexec then
                    if arg.toNat >= limit then
                      st := s'.setReg (x 0) (errnoValue einval)
                    else
                      match proc.fds.lowestFreeFrom arg.toNat limit with
                      | none => st := s'.setReg (x 0) (errnoValue emfile)
                      | some newfd =>
                          let cloexec := cmd == fDupFdCloexec
                          proc := { proc with fds := proc.fds.setEntry newfd { entry with cloexec := cloexec } }
                          st := s'.setReg (x 0) newfd
                  else if cmd == fGetFd then
                    st := s'.setReg (x 0) (if entry.cloexec then fdCloexec else 0)
                  else if cmd == fSetFd then
                    let cloexec := (arg &&& fdCloexec) != 0
                    proc := { proc with fds := proc.fds.setEntry fd { entry with cloexec := cloexec } }
                    st := s'.setReg (x 0) 0
                  else if cmd == fGetFl then
                    let flags := match entry.kind with
                      | .file fileId => (openFileLookup? openFiles fileId).map (fun d => d.statusFlags) |>.getD 0
                      | .stdin | .pipeRead _ => oRdonly
                      | .stdout | .stderr | .pipeWrite _ => oWronly
                      | .eventfd eventId =>
                          let nb := match eventFdLookup? eventfds eventId with
                            | some st => if st.nonblock then oNonblock else 0
                            | none => 0
                          oRdwr ||| nb
                      | .epoll _ => oRdonly
                      | .socket socketId =>
                          let nb := match socketLookup? sockets socketId with
                            | some stS => if stS.nonblock then oNonblock else 0
                            | none => 0
                          oRdwr ||| nb
                      | .signalfd signalFdId =>
                          let nb := match signalfdLookup? signalfds signalFdId with
                            | some sf => if sf.nonblock then oNonblock else 0
                            | none => 0
                          oRdonly ||| nb
                      | .timerfd timerId =>
                          let nb := match timerfdLookup? timerfds timerId with
                            | some stT => if stT.nonblock then oNonblock else 0
                            | none => 0
                          oRdonly ||| nb
                      | .inotify inotifyId =>
                          let nb := match inotifyLookup? inotifies inotifyId with
                            | some stI => if stI.nonblock then oNonblock else 0
                            | none => 0
                          oRdonly ||| nb
                      | .ruleset _ => oRdonly
                      | .ioUring _ => oRdonly
                      | .fsContext _ => oRdonly
                      | .mount _ => oRdonly
                      | .mqueue _ => oRdonly
                      | .fanotify _ => oRdonly
                      | .userfaultfd _ => oRdonly
                      | .bpf _ => oRdonly
                      | .perf _ => oRdonly
                      | .pidfd _ => oRdonly
                    st := s'.setReg (x 0) flags
                  else if cmd == fSetFl then
                    match entry.kind with
                    | .file fileId =>
                        match openFileLookup? openFiles fileId with
                        | none => st := s'.setReg (x 0) (errnoValue ebadf)
                        | some desc =>
                            let newFlags := (desc.statusFlags &&& ~~~fcntlSetFlMask) ||| (arg &&& fcntlSetFlMask)
                            openFiles := openFileSet openFiles fileId { desc with statusFlags := newFlags }
                            st := s'.setReg (x 0) 0
                    | .eventfd eventId =>
                        match eventFdLookup? eventfds eventId with
                        | none => st := s'.setReg (x 0) (errnoValue ebadf)
                        | some ef =>
                            eventfds := eventFdSet eventfds eventId
                              { ef with nonblock := (arg &&& oNonblock) != 0 }
                            st := s'.setReg (x 0) 0
                    | .socket socketId =>
                        match socketLookup? sockets socketId with
                        | none => st := s'.setReg (x 0) (errnoValue ebadf)
                        | some stS =>
                            sockets := socketSet sockets socketId
                              { stS with nonblock := (arg &&& oNonblock) != 0 }
                            st := s'.setReg (x 0) 0
                    | .signalfd signalFdId =>
                        match signalfdLookup? signalfds signalFdId with
                        | none => st := s'.setReg (x 0) (errnoValue ebadf)
                        | some sf =>
                            signalfds := signalfdSet signalfds signalFdId
                              { sf with nonblock := (arg &&& oNonblock) != 0 }
                            st := s'.setReg (x 0) 0
                    | .timerfd timerId =>
                        match timerfdLookup? timerfds timerId with
                        | none => st := s'.setReg (x 0) (errnoValue ebadf)
                        | some stT =>
                            timerfds := timerfdSet timerfds timerId
                              { stT with nonblock := (arg &&& oNonblock) != 0 }
                            st := s'.setReg (x 0) 0
                    | _ => st := s'.setReg (x 0) (errnoValue einval)
                  else if cmd == fAddSeals then
                    match entry.kind with
                    | .file fileId =>
                        match openFileLookup? openFiles fileId with
                        | none => st := s'.setReg (x 0) (errnoValue ebadf)
                        | some desc =>
                            if !desc.memfd then
                              st := s'.setReg (x 0) (errnoValue einval)
                            else if (arg &&& ~~~fSealSupportedMask) != 0 then
                              st := s'.setReg (x 0) (errnoValue einval)
                            else if (desc.seals &&& fSealSeal) != 0 then
                              st := s'.setReg (x 0) (errnoValue eperm)
                            else
                              let seals' := desc.seals ||| arg
                              openFiles := openFileSet openFiles fileId { desc with seals := seals' }
                              st := s'.setReg (x 0) 0
                    | _ => st := s'.setReg (x 0) (errnoValue einval)
                  else if cmd == fGetSeals then
                    match entry.kind with
                    | .file fileId =>
                        match openFileLookup? openFiles fileId with
                        | none => st := s'.setReg (x 0) (errnoValue ebadf)
                        | some desc =>
                            if desc.memfd then
                              st := s'.setReg (x 0) desc.seals
                            else
                              st := s'.setReg (x 0) (errnoValue einval)
                    | _ => st := s'.setReg (x 0) (errnoValue einval)
                  else
                    st := s'.setReg (x 0) (errnoValue einval)
            else if nr == Linux.sysTruncate then
              let pathPtr := s'.getReg (x 0)
              let length := s'.getReg (x 1)
              match readCStringMem s'.mem pathPtr with
              | none => st := s'.setReg (x 0) (errnoValue efault)
              | some raw =>
                  do
                    let resolved := resolvePathR proc.cwd symlinks raw
                    if dirExistsR dirs resolved then
                      st := s'.setReg (x 0) (errnoValue eisdir)
                    else if isError length then
                      st := s'.setReg (x 0) (errnoValue einval)
                    else if length.toNat > 16_777_216 then
                      st := s'.setReg (x 0) (errnoValue enomem)
                    else
                      let (fs1, contentOpt) ← ensureFsFile fsFiles resolved
                      match contentOpt with
                      | none => st := s'.setReg (x 0) (errnoValue enoent)
                      | some content =>
                          if !procPermAllowsAtR proc fsModes fsOwners resolved false permWrite then
                            st := s'.setReg (x 0) (errnoValue eacces)
                          else
                            fsFiles := fsSet fs1 resolved (truncateArray content length.toNat)
                            st := s'.setReg (x 0) 0
            else if nr == Linux.sysFtruncate then
              let fd := s'.getReg (x 0)
              let length := s'.getReg (x 1)
              if isError length then
                st := s'.setReg (x 0) (errnoValue einval)
              else if length.toNat > 16_777_216 then
                st := s'.setReg (x 0) (errnoValue enomem)
              else
                match proc.fds.lookup fd with
                | none => st := s'.setReg (x 0) (errnoValue ebadf)
                | some entry =>
                    match entry.kind with
                    | .file fileId =>
                        match openFileLookup? openFiles fileId with
                        | none => st := s'.setReg (x 0) (errnoValue ebadf)
                        | some desc =>
                            if desc.isDir then
                              st := s'.setReg (x 0) (errnoValue einval)
                            else if !desc.writable then
                              st := s'.setReg (x 0) (errnoValue ebadf)
                            else
                              match fsFind? fsFiles desc.path with
                              | none => st := s'.setReg (x 0) (errnoValue ebadf)
                              | some content =>
                                  let newLen := length.toNat
                                  if newLen < content.size && (desc.seals &&& fSealShrink) != 0 then
                                    st := s'.setReg (x 0) (errnoValue eperm)
                                  else if newLen > content.size && (desc.seals &&& fSealGrow) != 0 then
                                    st := s'.setReg (x 0) (errnoValue eperm)
                                  else
                                    fsFiles := fsSet fsFiles desc.path (truncateArray content newLen)
                                    st := s'.setReg (x 0) 0
                    | _ => st := s'.setReg (x 0) (errnoValue einval)
            else if nr == Linux.sysFallocate then
              let fd := s'.getReg (x 0)
              let mode := s'.getReg (x 1)
              let offset := s'.getReg (x 2)
              let len := s'.getReg (x 3)
              if (mode &&& ~~~Linux.fallocSupportedModesMask) != 0 then
                st := s'.setReg (x 0) (errnoValue eopnotsupp)
              else if (mode &&& Linux.fallocPunchHole) != 0 &&
                  (mode &&& Linux.fallocKeepSize) == 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if (mode &&& Linux.fallocPunchHole) != 0 &&
                  (mode &&& Linux.fallocZeroRange) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if len == 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if offset > 0xFFFFFFFFFFFFFFFF - len then
                st := s'.setReg (x 0) (errnoValue einval)
              else if offset + len > 16_777_216 then
                st := s'.setReg (x 0) (errnoValue enomem)
              else
                match proc.fds.lookup fd with
                | none => st := s'.setReg (x 0) (errnoValue ebadf)
                | some entry =>
                    match entry.kind with
                    | .file fileId =>
                        match openFileLookup? openFiles fileId with
                        | none => st := s'.setReg (x 0) (errnoValue ebadf)
                        | some desc =>
                            if desc.isDir || !desc.writable then
                              st := s'.setReg (x 0) (errnoValue ebadf)
                            else
                              match fsFind? fsFiles desc.path with
                              | none => st := s'.setReg (x 0) (errnoValue ebadf)
                              | some content =>
                                  let endPos := (offset + len).toNat
                                  let writesContent :=
                                    (mode &&& (Linux.fallocPunchHole ||| Linux.fallocZeroRange)) != 0
                                  if desc.memfd && writesContent &&
                                      (desc.seals &&& (fSealWrite ||| fSealFutureWrite)) != 0 then
                                    st := s'.setReg (x 0) (errnoValue eperm)
                                  else if endPos > content.size &&
                                      (desc.seals &&& fSealGrow) != 0 then
                                    st := s'.setReg (x 0) (errnoValue eperm)
                                  else
                                    fsFiles := fsSet fsFiles desc.path
                                      (fallocateArray content mode offset len)
                                    st := s'.setReg (x 0) 0
                    | _ => st := s'.setReg (x 0) (errnoValue ebadf)
            else if nr == Linux.sysFsync || nr == Linux.sysFdatasync then
              let fd := s'.getReg (x 0)
              match proc.fds.lookup fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some entry =>
                  match entry.kind with
                  | .file fileId =>
                      match openFileLookup? openFiles fileId with
                      | some _ => st := s'.setReg (x 0) 0
                      | none => st := s'.setReg (x 0) (errnoValue ebadf)
                  | _ => st := s'.setReg (x 0) (errnoValue einval)
            else if nr == Linux.sysEventfd2 then
              let initval := s'.getReg (x 0)
              let flags := s'.getReg (x 1)
              if (flags &&& ~~~eventfdValidFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let limit := (rlimitGet proc.rlimits rlimitNofile).cur.toNat
                let cloexec := (flags &&& efdCloexec) != 0
                match proc.fds.alloc limit (.eventfd nextEventFdId) cloexec with
                | none => st := s'.setReg (x 0) (errnoValue emfile)
                | some (fd, fds1) =>
                    let state : EventFdState :=
                      { counter := initval &&& 0xFFFFFFFF,
                        semaphore := (flags &&& efdSemaphore) != 0,
                        nonblock := (flags &&& efdNonblock) != 0 }
                    proc := { proc with fds := fds1 }
                    eventfds := eventfds.push (nextEventFdId, state)
                    nextEventFdId := nextEventFdId + 1
                    st := s'.setReg (x 0) fd
            else if nr == Linux.sysEpollCreate1 then
              let flags := s'.getReg (x 0)
              if (flags &&& ~~~epollCloexec) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let limit := (rlimitGet proc.rlimits rlimitNofile).cur.toNat
                let cloexec := (flags &&& epollCloexec) != 0
                match proc.fds.alloc limit (.epoll nextEpollId) cloexec with
                | none => st := s'.setReg (x 0) (errnoValue emfile)
                | some (fd, fds1) =>
                    proc := { proc with fds := fds1 }
                    epolls := epolls.push (nextEpollId, {})
                    nextEpollId := nextEpollId + 1
                    st := s'.setReg (x 0) fd
            else if nr == Linux.sysEpollCtl then
              let epfd := s'.getReg (x 0)
              let op := s'.getReg (x 1)
              let fd := s'.getReg (x 2)
              let eventPtr := s'.getReg (x 3)
              match proc.fds.lookup epfd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some epEntry =>
                  match epEntry.kind with
                  | .epoll epollId =>
                      match epollLookup? epolls epollId with
                      | none => st := s'.setReg (x 0) (errnoValue ebadf)
                      | some epState =>
                          if op != epollCtlAdd && op != epollCtlDel && op != epollCtlMod then
                            st := s'.setReg (x 0) (errnoValue einval)
                          else if fd == epfd then
                            st := s'.setReg (x 0) (errnoValue einval)
                          else
                            match proc.fds.lookup fd with
                            | none => st := s'.setReg (x 0) (errnoValue ebadf)
                            | some _ =>
                                let existing? := epState.interests.find? (fun i => i.targetFd == fd)
                                if op == epollCtlAdd then
                                  match existing? with
                                  | some _ => st := s'.setReg (x 0) (errnoValue eexist)
                                  | none =>
                                      if eventPtr == 0 then
                                        st := s'.setReg (x 0) (errnoValue efault)
                                      else
                                        let ev := s'.mem.read32 eventPtr
                                        let data := s'.mem.read64 (eventPtr + 8)
                                        let interest : EpollInterest :=
                                          { targetFd := fd, events := ev, data := data }
                                        epolls := epollSet epolls epollId
                                          { epState with interests := epState.interests ++ [interest] }
                                        st := s'.setReg (x 0) 0
                                else if op == epollCtlDel then
                                  match existing? with
                                  | none => st := s'.setReg (x 0) (errnoValue enoent)
                                  | some _ =>
                                      epolls := epollSet epolls epollId
                                        { epState with interests :=
                                            epState.interests.filter (fun i => i.targetFd != fd) }
                                      st := s'.setReg (x 0) 0
                                else
                                  match existing? with
                                  | none => st := s'.setReg (x 0) (errnoValue enoent)
                                  | some _ =>
                                      if eventPtr == 0 then
                                        st := s'.setReg (x 0) (errnoValue efault)
                                      else
                                        let ev := s'.mem.read32 eventPtr
                                        let data := s'.mem.read64 (eventPtr + 8)
                                        epolls := epollSet epolls epollId
                                          { epState with interests := epState.interests.map (fun i =>
                                              if i.targetFd == fd then { i with events := ev, data := data } else i) }
                                        st := s'.setReg (x 0) 0
                  | _ => st := s'.setReg (x 0) (errnoValue einval)
            else if nr == Linux.sysEpollPwait then
              let epfd := s'.getReg (x 0)
              let eventsPtr := s'.getReg (x 1)
              let maxevents := s'.getReg (x 2)
              let sigmask := s'.getReg (x 4)
              let sigsetsize := s'.getReg (x 5)
              if maxevents == 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if eventsPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else if sigmask != 0 && sigsetsize != 8 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                match proc.fds.lookup epfd with
                | none => st := s'.setReg (x 0) (errnoValue ebadf)
                | some epEntry =>
                    match epEntry.kind with
                    | .epoll epollId =>
                        match epollLookup? epolls epollId with
                        | none => st := s'.setReg (x 0) (errnoValue ebadf)
                        | some epState =>
                            let computeReady (now : UInt64) :=
                              epState.interests.filterMap (fun (i : EpollInterest) =>
                                match proc.fds.lookup i.targetFd with
                                | none => none
                                | some targetEntry =>
                                    let readyMask := runnerEpollReadyMask processes eventfds pipes sockets signalfds (threadSignals.pending ||| proc.groupPending) timerfds now realtimeBaseNs openFiles targetEntry
                                    let reported := (i.events &&& readyMask) ||| (readyMask &&& (epollErr ||| epollHup))
                                    if reported == 0 then none else some (i, reported))
                            let mut ready := computeReady virtualNs
                            if ready.isEmpty then
                              let timeout := s'.getReg (x 3)
                              if timeout != 0 then
                                let targetOpt : Option UInt64 :=
                                  if isError timeout then
                                    earliestTimerDeadlineForR proc realtimeBaseNs timerfds virtualNs
                                  else
                                    let delta :=
                                      if timeout > 0xFFFFFFFFFFFFFFFF / 1_000_000 then 0xFFFFFFFFFFFFFFFF
                                      else timeout * 1_000_000
                                    let sum := virtualNs + delta
                                    some (if sum < virtualNs then 0xFFFFFFFFFFFFFFFF else sum)
                                match targetOpt with
                                | some target =>
                                    let (pAdv, vAdv) := advanceRunnerVirtual proc realtimeBaseNs virtualNs target
                                    proc := pAdv
                                    virtualNs := vAdv
                                    ready := computeReady virtualNs
                                | none => pure ()
                            let maxN := min maxevents.toNat 4096
                            let selected := ready.take maxN
                            let (mem, count) := writeEpollEventsR s'.mem eventsPtr 0 maxN selected
                            st := { (s'.setReg (x 0) (UInt64.ofNat count)) with mem := mem }
                    | _ => st := s'.setReg (x 0) (errnoValue einval)
            else if nr == Linux.sysEpollPwait2 then
              let epfd := s'.getReg (x 0)
              let eventsPtr := s'.getReg (x 1)
              let maxevents := s'.getReg (x 2)
              let timeoutPtr := s'.getReg (x 3)
              let sigmask := s'.getReg (x 4)
              let sigsetsize := s'.getReg (x 5)
              if maxevents == 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if eventsPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else if sigmask != 0 && sigsetsize != 8 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let timeoutRes : Option (Option UInt64) :=
                  if timeoutPtr == 0 then some none
                  else
                    match timespecNsR (s'.mem.read64 timeoutPtr)
                        (s'.mem.read64 (timeoutPtr + 8)) with
                    | some ns => some (some ns)
                    | none => none
                match timeoutRes with
                | none => st := s'.setReg (x 0) (errnoValue einval)
                | some timeoutOpt =>
                    match proc.fds.lookup epfd with
                    | none => st := s'.setReg (x 0) (errnoValue ebadf)
                    | some epEntry =>
                        match epEntry.kind with
                        | .epoll epollId =>
                            match epollLookup? epolls epollId with
                            | none => st := s'.setReg (x 0) (errnoValue ebadf)
                            | some epState =>
                                let computeReady (now : UInt64) :=
                                  epState.interests.filterMap (fun (i : EpollInterest) =>
                                    match proc.fds.lookup i.targetFd with
                                    | none => none
                                    | some targetEntry =>
                                        let readyMask := runnerEpollReadyMask processes eventfds pipes sockets signalfds (threadSignals.pending ||| proc.groupPending) timerfds now realtimeBaseNs openFiles targetEntry
                                        let reported := (i.events &&& readyMask) ||| (readyMask &&& (epollErr ||| epollHup))
                                        if reported == 0 then none else some (i, reported))
                                let mut ready := computeReady virtualNs
                                if ready.isEmpty then
                                  if timeoutOpt == some 0 then
                                    pure ()
                                  else
                                    let targetOpt : Option UInt64 :=
                                      match timeoutOpt with
                                      | none =>
                                          earliestTimerDeadlineForR proc realtimeBaseNs timerfds virtualNs
                                      | some ns =>
                                          let sum := virtualNs + ns
                                          some (if sum < virtualNs then 0xFFFFFFFFFFFFFFFF else sum)
                                    match targetOpt with
                                    | some target =>
                                        let (pAdv, vAdv) := advanceRunnerVirtual proc realtimeBaseNs virtualNs target
                                        proc := pAdv
                                        virtualNs := vAdv
                                        ready := computeReady virtualNs
                                    | none => pure ()
                                let maxN := min maxevents.toNat 4096
                                let selected := ready.take maxN
                                let (mem, count) := writeEpollEventsR s'.mem eventsPtr 0 maxN selected
                                st := { (s'.setReg (x 0) (UInt64.ofNat count)) with mem := mem }
                        | _ => st := s'.setReg (x 0) (errnoValue einval)
            else if nr == Linux.sysPpoll || nr == Linux.sysPpollTime64 then
              let fdsPtr := s'.getReg (x 0)
              let nfds := s'.getReg (x 1)
              let timeout := s'.getReg (x 2)
              let sigmask := s'.getReg (x 3)
              let sigsetsize := s'.getReg (x 4)
              if nfds > fdSetMaxFds.toUInt64 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if fdsPtr == 0 && nfds != 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else if sigmask != 0 && sigsetsize != 8 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let timeoutNsOpt : Option UInt64 :=
                  if timeout == 0 then none
                  else timespecNsR (s'.mem.read64 timeout) (s'.mem.read64 (timeout + 8))
                if timeout != 0 && timeoutNsOpt.isNone then
                  st := s'.setReg (x 0) (errnoValue einval)
                else
                  let (mem1, count1) := runnerPpollCompute processes eventfds pipes sockets
                    signalfds (threadSignals.pending ||| proc.groupPending) timerfds openFiles
                    proc s'.mem fdsPtr nfds.toNat virtualNs realtimeBaseNs
                  if count1 != 0 || timeoutNsOpt == some 0 then
                    st := { (s'.setReg (x 0) count1) with mem := mem1 }
                  else
                    let target :=
                      match timeoutNsOpt with
                      | some ns =>
                          if virtualNs > 0xFFFFFFFFFFFFFFFF - ns then 0xFFFFFFFFFFFFFFFF
                          else virtualNs + ns
                      | none =>
                          match earliestTimerDeadlineForR proc realtimeBaseNs timerfds virtualNs with
                          | some d => d
                          | none => virtualNs
                    let (pAdv, vAdv) := advanceRunnerVirtual proc realtimeBaseNs virtualNs target
                    proc := pAdv
                    virtualNs := vAdv
                    let (mem2, count2) := runnerPpollCompute processes eventfds pipes sockets
                      signalfds (threadSignals.pending ||| proc.groupPending) timerfds openFiles
                      proc s'.mem fdsPtr nfds.toNat virtualNs realtimeBaseNs
                    st := { (s'.setReg (x 0) count2) with mem := mem2 }
            else if nr == Linux.sysPselect6 || nr == Linux.sysPselect6Time64 then
              let nfds := s'.getReg (x 0)
              let readfds := s'.getReg (x 1)
              let writefds := s'.getReg (x 2)
              let exceptfds := s'.getReg (x 3)
              let timeout := s'.getReg (x 4)
              let sigmask := s'.getReg (x 5)
              if nfds > fdSetMaxFds.toUInt64 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if sigmask != 0 && s'.mem.read64 (sigmask + 8) != pselectSigsetSize then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let timeoutNsOpt : Option UInt64 :=
                  if timeout == 0 then none
                  else timespecNsR (s'.mem.read64 timeout) (s'.mem.read64 (timeout + 8))
                if timeout != 0 && timeoutNsOpt.isNone then
                  st := s'.setReg (x 0) (errnoValue einval)
                else
                  match runnerPselectCompute processes eventfds pipes sockets signalfds
                      (threadSignals.pending ||| proc.groupPending) timerfds openFiles
                      proc s'.mem readfds writefds exceptfds nfds.toNat virtualNs realtimeBaseNs with
                  | none => st := s'.setReg (x 0) (errnoValue ebadf)
                  | some (mem1, count1) =>
                      if count1 != 0 || timeoutNsOpt == some 0 then
                        st := { (s'.setReg (x 0) count1) with mem := mem1 }
                      else
                        let target :=
                          match timeoutNsOpt with
                          | some ns =>
                              if virtualNs > 0xFFFFFFFFFFFFFFFF - ns then 0xFFFFFFFFFFFFFFFF
                              else virtualNs + ns
                          | none =>
                              match earliestTimerDeadlineForR proc realtimeBaseNs timerfds virtualNs with
                              | some d => d
                              | none => virtualNs
                        let (pAdv, vAdv) := advanceRunnerVirtual proc realtimeBaseNs virtualNs target
                        proc := pAdv
                        virtualNs := vAdv
                        match runnerPselectCompute processes eventfds pipes sockets signalfds
                            (threadSignals.pending ||| proc.groupPending) timerfds openFiles
                            proc s'.mem readfds writefds exceptfds nfds.toNat virtualNs realtimeBaseNs with
                        | none => st := s'.setReg (x 0) (errnoValue ebadf)
                        | some (mem2, count2) =>
                            st := { (s'.setReg (x 0) count2) with mem := mem2 }
            else if nr == Linux.sysStatx then
              let dirfd := s'.getReg (x 0)
              let pathPtr := s'.getReg (x 1)
              let flags := s'.getReg (x 2)
              let mask := s'.getReg (x 3)
              let statxbuf := s'.getReg (x 4)
              let _ := dirfd
              match readCStringMem s'.mem pathPtr with
              | none => st := s'.setReg (x 0) (errnoValue efault)
              | some raw =>
                  let path := stripTrailingSlash (resolvePathWithCwd proc.cwd raw)
                  let follow := (flags &&& atSymlinkNofollow) == 0
                  if statxbuf == 0 then
                    st := s'.setReg (x 0) (errnoValue efault)
                  else if (mask &&& 0x80000000) != 0 then
                    st := s'.setReg (x 0) (errnoValue einval)
                  else if !follow && symlinks.any (fun e => e.1 == path) then
                    match symlinkLookup? symlinks path with
                    | none => st := s'.setReg (x 0) (errnoValue enoent)
                    | some target =>
                        let (ou, og) := fsOwnerOf fsOwners path
                        let mem := writeStatxStruct s'.mem statxbuf
                          target.toUTF8.toList.length statFileModeLnk.toUInt16 1
                          ou.toUInt32 og.toUInt32
                        st := { (s'.setReg (x 0) 0) with mem := mem }
                  else
                    let resolved := resolvePathR "" symlinks path
                    if dirExistsR dirs resolved then
                      let (ou, og) := fsOwnerOf fsOwners resolved
                      let mem := writeStatxStruct s'.mem statxbuf 4096
                        (statSIFDir ||| fsModeOf fsModes resolved true).toUInt16 2
                        ou.toUInt32 og.toUInt32
                      st := { (s'.setReg (x 0) 0) with mem := mem }
                    else
                      do
                        let (fs1, contentOpt) ← ensureFsFile fsFiles resolved
                        match contentOpt with
                        | none => st := s'.setReg (x 0) (errnoValue enoent)
                        | some content =>
                            fsFiles := fs1
                            let (ou, og) := fsOwnerOf fsOwners resolved
                            let mem := writeStatxStruct s'.mem statxbuf content.size
                              (statSIFReg ||| fsModeOf fsModes resolved false).toUInt16 1
                              ou.toUInt32 og.toUInt32
                            st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysSocket then
              let domain := s'.getReg (x 0)
              let typeArg := s'.getReg (x 1)
              let protocol := s'.getReg (x 2)
              let baseType := typeArg &&& sockTypeMask
              if domain != afUnix && domain != afInet then
                st := s'.setReg (x 0) (errnoValue eafnosupport)
              else if baseType != sockStream then
                st := s'.setReg (x 0) (errnoValue esocktnosupport)
              else if protocol != 0 then
                st := s'.setReg (x 0) (errnoValue eprotonosupport)
              else if (typeArg &&& ~~~(sockTypeMask ||| sockFlagsMask)) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let limit := (rlimitGet proc.rlimits rlimitNofile).cur.toNat
                let cloexec := (typeArg &&& sockCloexec) != 0
                match proc.fds.alloc limit (.socket nextSocketId) cloexec with
                | none => st := s'.setReg (x 0) (errnoValue emfile)
                | some (fd, fds1) =>
                    let stS : SocketState :=
                      { domain := domain, nonblock := (typeArg &&& sockNonblock) != 0 }
                    proc := { proc with fds := fds1 }
                    sockets := sockets.push (nextSocketId, stS)
                    nextSocketId := nextSocketId + 1
                    st := s'.setReg (x 0) fd
            else if nr == Linux.sysSocketpair then
              let domain := s'.getReg (x 0)
              let typeArg := s'.getReg (x 1)
              let protocol := s'.getReg (x 2)
              let svPtr := s'.getReg (x 3)
              let baseType := typeArg &&& sockTypeMask
              if domain != afUnix then
                st := s'.setReg (x 0) (errnoValue eafnosupport)
              else if baseType != sockStream then
                st := s'.setReg (x 0) (errnoValue esocktnosupport)
              else if protocol != 0 then
                st := s'.setReg (x 0) (errnoValue eprotonosupport)
              else if (typeArg &&& ~~~(sockTypeMask ||| sockFlagsMask)) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let limit := (rlimitGet proc.rlimits rlimitNofile).cur.toNat
                let cloexec := (typeArg &&& sockCloexec) != 0
                let nonblock := (typeArg &&& sockNonblock) != 0
                match proc.fds.alloc limit (.socket nextSocketId) cloexec with
                | none => st := s'.setReg (x 0) (errnoValue emfile)
                | some (fd0, fds1) =>
                    match fds1.alloc limit (.socket (nextSocketId + 1)) cloexec with
                    | none => st := s'.setReg (x 0) (errnoValue emfile)
                    | some (fd1, fds2) =>
                        let mem := (s'.mem.write32 svPtr fd0.toUInt32).write32 (svPtr + 4) fd1.toUInt32
                        let st0 : SocketState := { domain := domain, nonblock := nonblock, peerId := some (nextSocketId + 1) }
                        let st1 : SocketState := { domain := domain, nonblock := nonblock, peerId := some nextSocketId }
                        proc := { proc with fds := fds2 }
                        sockets := sockets.push (nextSocketId, st0) |>.push (nextSocketId + 1, st1)
                        nextSocketId := nextSocketId + 2
                        st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysBind then
              let fd := s'.getReg (x 0)
              let addr := s'.getReg (x 1)
              let addrlen := s'.getReg (x 2)
              match proc.fds.lookup fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some entry =>
                  match entry.kind with
                  | .socket socketId =>
                      match socketLookup? sockets socketId with
                      | none => st := s'.setReg (x 0) (errnoValue ebadf)
                      | some stS =>
                          if stS.domain != afInet then
                            st := s'.setReg (x 0) (errnoValue eafnosupport)
                          else if stS.bound then
                            st := s'.setReg (x 0) (errnoValue einval)
                          else if addr == 0 then
                            st := s'.setReg (x 0) (errnoValue efault)
                          else
                            match parseSockaddrInR s'.mem addr addrlen with
                            | none => st := s'.setReg (x 0) (errnoValue einval)
                            | some parsedPort =>
                                let port := if parsedPort == 0 then nextEphemeralPort else parsedPort
                                let inUse := sockets.any (fun e =>
                                  e.1 != socketId && e.2.bound && e.2.localPort == port)
                                if inUse then
                                  st := s'.setReg (x 0) (errnoValue eaddrinuse)
                                else
                                  let stS' := { stS with bound := true, localIp := loopbackAddr, localPort := port }
                                  sockets := socketSet sockets socketId stS'
                                  if parsedPort == 0 then
                                    nextEphemeralPort := nextEphemeralPort + 1
                                  st := s'.setReg (x 0) 0
                  | _ => st := s'.setReg (x 0) (errnoValue ebadf)
            else if nr == Linux.sysListen then
              let fd := s'.getReg (x 0)
              match proc.fds.lookup fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some entry =>
                  match entry.kind with
                  | .socket socketId =>
                      match socketLookup? sockets socketId with
                      | none => st := s'.setReg (x 0) (errnoValue ebadf)
                      | some stS =>
                          if !stS.bound then
                            st := s'.setReg (x 0) (errnoValue einval)
                          else
                            sockets := socketSet sockets socketId { stS with listening := true }
                            st := s'.setReg (x 0) 0
                  | _ => st := s'.setReg (x 0) (errnoValue ebadf)
            else if nr == Linux.sysConnect then
              let fd := s'.getReg (x 0)
              let addr := s'.getReg (x 1)
              let addrlen := s'.getReg (x 2)
              match proc.fds.lookup fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some entry =>
                  match entry.kind with
                  | .socket socketId =>
                      match socketLookup? sockets socketId with
                      | none => st := s'.setReg (x 0) (errnoValue ebadf)
                      | some stS =>
                          if stS.peerId.isSome then
                            st := s'.setReg (x 0) (errnoValue eisconn)
                          else if addr == 0 then
                            st := s'.setReg (x 0) (errnoValue efault)
                          else
                            match parseSockaddrInR s'.mem addr addrlen with
                            | none => st := s'.setReg (x 0) (errnoValue einval)
                            | some port =>
                                let listener? := Id.run do
                                  for e in sockets do
                                    if e.2.domain == afInet && e.2.listening && e.2.localPort == port then
                                      return some e
                                  return none
                                match listener? with
                                | none => st := s'.setReg (x 0) (errnoValue econnrefused)
                                | some listener =>
                                    let serverId := nextSocketId
                                    let clientState := { stS with bound := true, localIp := loopbackAddr, localPort := nextEphemeralPort, peerId := some serverId }
                                    let serverState : SocketState := { domain := afInet, localIp := listener.2.localIp, localPort := listener.2.localPort, bound := true, peerId := some socketId }
                                    sockets := (sockets.map (fun e =>
                                      if e.1 == socketId then (e.1, clientState)
                                      else if e.1 == listener.1 then (e.1, { listener.2 with backlog := listener.2.backlog ++ [serverId] })
                                      else e)).push (serverId, serverState)
                                    nextSocketId := nextSocketId + 1
                                    nextEphemeralPort := nextEphemeralPort + 1
                                    st := s'.setReg (x 0) 0
                  | _ => st := s'.setReg (x 0) (errnoValue ebadf)
            else if nr == Linux.sysAccept || nr == Linux.sysAccept4 then
              let fd := s'.getReg (x 0)
              let addrPtr := s'.getReg (x 1)
              let addrlenPtr := s'.getReg (x 2)
              let flags := if nr == Linux.sysAccept4 then s'.getReg (x 3) else 0
              match proc.fds.lookup fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some entry =>
                  match entry.kind with
                  | .socket socketId =>
                      match socketLookup? sockets socketId with
                      | none => st := s'.setReg (x 0) (errnoValue ebadf)
                      | some stS =>
                          if !stS.listening then
                            st := s'.setReg (x 0) (errnoValue einval)
                          else if (flags &&& ~~~(sockCloexec ||| sockNonblock)) != 0 then
                            st := s'.setReg (x 0) (errnoValue einval)
                          else
                            match stS.backlog with
                            | [] => st := s'.setReg (x 0) (errnoValue eagain)
                            | serverId :: rest =>
                                let limit := (rlimitGet proc.rlimits rlimitNofile).cur.toNat
                                let cloexec := (flags &&& sockCloexec) != 0
                                let nonblock := (flags &&& sockNonblock) != 0
                                match proc.fds.alloc limit (.socket serverId) cloexec with
                                | none => st := s'.setReg (x 0) (errnoValue emfile)
                                | some (newfd, fds1) =>
                                    sockets := socketSet sockets socketId { stS with backlog := rest }
                                    sockets := match socketLookup? sockets serverId with
                                      | some ss => socketSet sockets serverId { ss with nonblock := ss.nonblock || nonblock }
                                      | none => sockets
                                    let peerPort := match socketLookup? sockets serverId with
                                      | some ss => match ss.peerId with
                                          | some cid => (socketLookup? sockets cid).map (fun cs => cs.localPort) |>.getD 0
                                          | none => 0
                                      | none => 0
                                    let mem := if addrPtr != 0 then writeSockaddrIn s'.mem addrPtr peerPort else s'.mem
                                    let mem := if addrlenPtr != 0 then mem.write32 addrlenPtr 16 else mem
                                    proc := { proc with fds := fds1 }
                                    st := { (s'.setReg (x 0) newfd) with mem := mem }
                  | _ => st := s'.setReg (x 0) (errnoValue ebadf)
            else if nr == Linux.sysGetsockname || nr == Linux.sysGetpeername then
              let fd := s'.getReg (x 0)
              let addrPtr := s'.getReg (x 1)
              let addrlenPtr := s'.getReg (x 2)
              let peer := nr == Linux.sysGetpeername
              match proc.fds.lookup fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some entry =>
                  match entry.kind with
                  | .socket socketId =>
                      match socketLookup? sockets socketId with
                      | none => st := s'.setReg (x 0) (errnoValue ebadf)
                      | some stS =>
                          if addrPtr == 0 || addrlenPtr == 0 then
                            st := s'.setReg (x 0) (errnoValue efault)
                          else
                            let target? := if peer then
                                match stS.peerId with
                                | some pid2 => socketLookup? sockets pid2
                                | none => none
                              else some stS
                            match target? with
                            | none => st := s'.setReg (x 0) (errnoValue enotconn)
                            | some target =>
                                let mem := writeSockaddrIn s'.mem addrPtr target.localPort
                                let mem := mem.write32 addrlenPtr 16
                                st := { (s'.setReg (x 0) 0) with mem := mem }
                  | _ => st := s'.setReg (x 0) (errnoValue ebadf)
            else if nr == Linux.sysSetsockopt then
              let fd := s'.getReg (x 0)
              let level := s'.getReg (x 1)
              if level != solSocket then
                st := s'.setReg (x 0) (errnoValue eopnotsupp)
              else
                match proc.fds.lookup fd with
                | none => st := s'.setReg (x 0) (errnoValue ebadf)
                | some entry =>
                    match entry.kind with
                    | .socket _ => st := s'.setReg (x 0) 0
                    | _ => st := s'.setReg (x 0) (errnoValue ebadf)
            else if nr == Linux.sysGetsockopt then
              let fd := s'.getReg (x 0)
              let level := s'.getReg (x 1)
              let optname := s'.getReg (x 2)
              let optval := s'.getReg (x 3)
              let optlen := s'.getReg (x 4)
              if level != solSocket then
                st := s'.setReg (x 0) (errnoValue eopnotsupp)
              else
                match proc.fds.lookup fd with
                | none => st := s'.setReg (x 0) (errnoValue ebadf)
                | some entry =>
                    match entry.kind with
                    | .socket _ =>
                        if optval == 0 || optlen == 0 then
                          st := s'.setReg (x 0) (errnoValue efault)
                        else
                          let len := s'.mem.read32 optlen
                          if len < 4 then
                            st := s'.setReg (x 0) (errnoValue einval)
                          else
                            let val := if optname == soReuseAddr then 1 else 0
                            let mem := (s'.mem.write32 optval val).write32 optlen 4
                            st := { (s'.setReg (x 0) 0) with mem := mem }
                    | _ => st := s'.setReg (x 0) (errnoValue ebadf)
            else if nr == Linux.sysSendto then
              let fd := s'.getReg (x 0)
              let buf := s'.getReg (x 1)
              let count := min (s'.getReg (x 2)).toNat 16_777_216
              let _ := s'.getReg (x 3)
              let _ := s'.getReg (x 4)
              let _ := s'.getReg (x 5)
              match proc.fds.lookup fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some entry =>
                  match entry.kind with
                  | .socket socketId =>
                      match socketLookup? sockets socketId with
                      | none => st := s'.setReg (x 0) (errnoValue ebadf)
                      | some stSock =>
                          if stSock.writeShutdown then
                            st := s'.setReg (x 0) (errnoValue epipe)
                          else
                            match stSock.peerId with
                            | none => st := s'.setReg (x 0) (errnoValue enotconn)
                            | some peerId =>
                                if !socketRefExistsR processes peerId then
                                  st := s'.setReg (x 0) (errnoValue epipe)
                                else
                                  match socketLookup? sockets peerId with
                                  | none => st := s'.setReg (x 0) (errnoValue epipe)
                                  | some peerSt =>
                                      let data := (readMemBytes s'.mem buf count).toList
                                      sockets := socketSet sockets peerId
                                        { peerSt with recvQueue := peerSt.recvQueue ++ data }
                                      st := s'.setReg (x 0) (UInt64.ofNat count)
                  | _ => st := s'.setReg (x 0) (errnoValue ebadf)
            else if nr == Linux.sysRecvfrom then
              let fd := s'.getReg (x 0)
              let buf := s'.getReg (x 1)
              let count := min (s'.getReg (x 2)).toNat 16_777_216
              let _ := s'.getReg (x 3)
              let srcAddr := s'.getReg (x 4)
              let srcAddrlen := s'.getReg (x 5)
              match proc.fds.lookup fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some entry =>
                  match entry.kind with
                  | .socket socketId =>
                      match socketLookup? sockets socketId with
                      | none => st := s'.setReg (x 0) (errnoValue ebadf)
                      | some stSock =>
                          if srcAddr != 0 && srcAddrlen == 0 then
                            st := s'.setReg (x 0) (errnoValue efault)
                          else if stSock.readShutdown then
                            st := s'.setReg (x 0) 0
                          else
                            match stSock.peerId with
                            | none => st := s'.setReg (x 0) (errnoValue enotconn)
                            | some peerId =>
                                if !socketRefExistsR processes peerId then
                                  st := s'.setReg (x 0) 0
                                else if stSock.recvQueue.isEmpty then
                                  st := s'.setReg (x 0) (errnoValue eagain)
                                else if count == 0 then
                                  st := s'.setReg (x 0) 0
                                else
                                  let n := min count stSock.recvQueue.length
                                  let data := stSock.recvQueue.take n
                                  let rest := stSock.recvQueue.drop n
                                  let mem0 := fdWriteBytesAt s'.mem buf data
                                  let peerPort := match socketLookup? sockets peerId with
                                    | some ps => ps.localPort
                                    | none => 0
                                  let mem1 :=
                                    if srcAddr != 0 && stSock.domain == afInet then
                                      writeSockaddrIn mem0 srcAddr peerPort
                                    else mem0
                                  let mem2 :=
                                    if srcAddr != 0 && srcAddrlen != 0 then
                                      mem1.write32 srcAddrlen
                                        (if stSock.domain == afInet then 16 else 0)
                                    else mem1
                                  sockets := socketSet sockets socketId
                                    { stSock with recvQueue := rest }
                                  st := { (s'.setReg (x 0) (UInt64.ofNat n)) with mem := mem2 }
                  | _ => st := s'.setReg (x 0) (errnoValue ebadf)
            else if nr == Linux.sysSendmsg then
              let fd := s'.getReg (x 0)
              let msgPtr := s'.getReg (x 1)
              let _ := s'.getReg (x 2)
              if msgPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let iov := s'.mem.read64 (msgPtr + UInt64.ofNat msghdrIovOffset)
                let iovlen := (s'.mem.read64 (msgPtr + UInt64.ofNat msghdrIovlenOffset)).toNat
                match parseIovecEntries s'.mem iov iovlen with
                | none => st := s'.setReg (x 0) (errnoValue einval)
                | some (entries, total) =>
                    let data := (gatherIovecBytes s'.mem entries).toList
                    match proc.fds.lookup fd with
                    | none => st := s'.setReg (x 0) (errnoValue ebadf)
                    | some entry =>
                        match entry.kind with
                        | .socket socketId =>
                            match socketLookup? sockets socketId with
                            | none => st := s'.setReg (x 0) (errnoValue ebadf)
                            | some stSock =>
                                if stSock.writeShutdown then
                                  st := s'.setReg (x 0) (errnoValue epipe)
                                else
                                  match stSock.peerId with
                                  | none => st := s'.setReg (x 0) (errnoValue enotconn)
                                  | some peerId =>
                                      if !socketRefExistsR processes peerId then
                                        st := s'.setReg (x 0) (errnoValue epipe)
                                      else
                                        match socketLookup? sockets peerId with
                                        | none => st := s'.setReg (x 0) (errnoValue epipe)
                                        | some peerSt =>
                                            sockets := socketSet sockets peerId
                                              { peerSt with recvQueue := peerSt.recvQueue ++ data }
                                            st := s'.setReg (x 0) (UInt64.ofNat total)
                        | _ => st := s'.setReg (x 0) (errnoValue ebadf)
            else if nr == Linux.sysRecvmsg then
              let fd := s'.getReg (x 0)
              let msgPtr := s'.getReg (x 1)
              let _ := s'.getReg (x 2)
              if msgPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let destName := s'.mem.read64 (msgPtr + UInt64.ofNat msghdrNameOffset)
                let nameCap := s'.mem.read32 (msgPtr + UInt64.ofNat msghdrNamelenOffset)
                let iov := s'.mem.read64 (msgPtr + UInt64.ofNat msghdrIovOffset)
                let iovlen := (s'.mem.read64 (msgPtr + UInt64.ofNat msghdrIovlenOffset)).toNat
                match parseIovecEntries s'.mem iov iovlen with
                | none => st := s'.setReg (x 0) (errnoValue einval)
                | some (entries, total) =>
                    match proc.fds.lookup fd with
                    | none => st := s'.setReg (x 0) (errnoValue ebadf)
                    | some entry =>
                        match entry.kind with
                        | .socket socketId =>
                            match socketLookup? sockets socketId with
                            | none => st := s'.setReg (x 0) (errnoValue ebadf)
                            | some stSock =>
                                if stSock.readShutdown then
                                  st := s'.setReg (x 0) 0
                                else
                                  match stSock.peerId with
                                  | none => st := s'.setReg (x 0) (errnoValue enotconn)
                                  | some peerId =>
                                      if !socketRefExistsR processes peerId then
                                        st := s'.setReg (x 0) 0
                                      else if stSock.recvQueue.isEmpty then
                                        st := s'.setReg (x 0) (errnoValue eagain)
                                      else if total == 0 then
                                        st := s'.setReg (x 0) 0
                                      else
                                        let n := min total stSock.recvQueue.length
                                        let data := (stSock.recvQueue.take n).toArray
                                        let rest := stSock.recvQueue.drop n
                                        let (mem1, got) := scatterPipeBytes s'.mem entries data
                                        let peerPort := match socketLookup? sockets peerId with
                                          | some ps => ps.localPort
                                          | none => 0
                                        let mem2 :=
                                          if destName != 0 && stSock.domain == afInet &&
                                              nameCap >= 16 then
                                            writeSockaddrIn mem1 destName peerPort
                                          else mem1
                                        let mem3 :=
                                          if destName != 0 then
                                            (mem2.write32 (msgPtr + UInt64.ofNat msghdrNamelenOffset)
                                              (if stSock.domain == afInet then (16 : UInt32) else 0)).write32
                                              (msgPtr + UInt64.ofNat msghdrFlagsOffset) 0
                                          else mem2.write32
                                            (msgPtr + UInt64.ofNat msghdrFlagsOffset) 0
                                        let mem4 := mem3.write64
                                          (msgPtr + UInt64.ofNat msghdrControllenOffset) 0
                                        sockets := socketSet sockets socketId
                                          { stSock with recvQueue := rest }
                                        st := { (s'.setReg (x 0) (UInt64.ofNat got)) with mem := mem4 }
                        | _ => st := s'.setReg (x 0) (errnoValue ebadf)
            else if nr == Linux.sysSendmmsg then
              let fd := s'.getReg (x 0)
              let msgvec := s'.getReg (x 1)
              let vlen := min (s'.getReg (x 2)).toNat iovMaxCount.toNat
              let _ := s'.getReg (x 3)
              if vlen == 0 then
                st := s'.setReg (x 0) 0
              else
                let mut i := 0
                let mut count := 0
                let mut mem := s'.mem
                let mut curSocks := sockets
                let mut done := false
                let mut errRes : UInt64 := 0
                while i < vlen && !done do
                  let msgPtr := msgvec + UInt64.ofNat (i * Linux.mmsghdrSize)
                  let (socks', res) := runnerSendmsgOnce processes proc mem curSocks fd msgPtr
                  curSocks := socks'
                  if res >= 0x8000000000000000 then
                    if count == 0 then errRes := res
                    done := true
                  else
                    mem := mem.write32 (msgPtr + UInt64.ofNat Linux.mmsghdrMsgLenOffset)
                      res.toUInt32
                    count := count + 1
                    i := i + 1
                sockets := curSocks
                st := { (s'.setReg (x 0)
                  (if errRes != 0 then errRes else UInt64.ofNat count)) with mem := mem }
            else if nr == Linux.sysRecvmmsg || nr == Linux.sysRecvmmsgTime64 then
              let fd := s'.getReg (x 0)
              let msgvec := s'.getReg (x 1)
              let vlen := min (s'.getReg (x 2)).toNat iovMaxCount.toNat
              let _ := s'.getReg (x 3)
              let timeoutPtr := s'.getReg (x 4)
              if timeoutPtr != 0 && s'.mem.read64 (timeoutPtr + 8) >= nanosPerSec then
                st := s'.setReg (x 0) (errnoValue einval)
              else if vlen == 0 then
                st := s'.setReg (x 0) 0
              else
                let mut i := 0
                let mut count := 0
                let mut mem := s'.mem
                let mut curSocks := sockets
                let mut done := false
                let mut errRes : UInt64 := 0
                while i < vlen && !done do
                  let msgPtr := msgvec + UInt64.ofNat (i * Linux.mmsghdrSize)
                  let (socks', mem', res) := runnerRecvmsgOnce processes proc mem curSocks fd msgPtr
                  curSocks := socks'
                  if res >= 0x8000000000000000 then
                    if count == 0 then errRes := res
                    done := true
                  else
                    mem := mem'.write32 (msgPtr + UInt64.ofNat Linux.mmsghdrMsgLenOffset)
                      res.toUInt32
                    count := count + 1
                    i := i + 1
                sockets := curSocks
                st := { (s'.setReg (x 0)
                  (if errRes != 0 then errRes else UInt64.ofNat count)) with mem := mem }
            else if nr == Linux.sysShutdown then
              let fd := s'.getReg (x 0)
              let how := s'.getReg (x 1)
              match proc.fds.lookup fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some entry =>
                  match entry.kind with
                  | .socket socketId =>
                      match socketLookup? sockets socketId with
                      | none => st := s'.setReg (x 0) (errnoValue ebadf)
                      | some stS =>
                          if how > shutRdwr then
                            st := s'.setReg (x 0) (errnoValue einval)
                          else
                            let readOff := how == shutRd || how == shutRdwr
                            let writeOff := how == shutWr || how == shutRdwr
                            sockets := socketSet sockets socketId
                              { stS with readShutdown := stS.readShutdown || readOff, writeShutdown := stS.writeShutdown || writeOff }
                            st := s'.setReg (x 0) 0
                  | _ => st := s'.setReg (x 0) (errnoValue ebadf)
            else if nr == Linux.sysTimerfdCreate then
              let clockid := s'.getReg (x 0)
              let flags := s'.getReg (x 1)
              if clockid != clockRealtime && clockid != clockMonotonic && clockid != clockBoottime then
                st := s'.setReg (x 0) (errnoValue einval)
              else if (flags &&& ~~~tfdFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let limit := (rlimitGet proc.rlimits rlimitNofile).cur.toNat
                let cloexec := (flags &&& tfdCloexec) != 0
                match proc.fds.alloc limit (.timerfd nextTimerFdId) cloexec with
                | none => st := s'.setReg (x 0) (errnoValue emfile)
                | some (fd, fds1) =>
                    let stT : TimerFdState :=
                      { clockId := clockid, nonblock := (flags &&& tfdNonblock) != 0 }
                    proc := { proc with fds := fds1 }
                    timerfds := timerfds.push (nextTimerFdId, stT)
                    nextTimerFdId := nextTimerFdId + 1
                    st := s'.setReg (x 0) fd
            else if nr == Linux.sysTimerfdSettime || nr == Linux.sysTimerfdSettime64 then
              let fd := s'.getReg (x 0)
              let flags := s'.getReg (x 1)
              let newValue := s'.getReg (x 2)
              let oldValue := s'.getReg (x 3)
              match proc.fds.lookup fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some entry =>
                  match entry.kind with
                  | .timerfd timerId =>
                      match timerfdLookup? timerfds timerId with
                      | none => st := s'.setReg (x 0) (errnoValue ebadf)
                      | some stT =>
                          if (flags &&& ~~~timerAbstime) != 0 then
                            st := s'.setReg (x 0) (errnoValue einval)
                          else if newValue == 0 then
                            st := s'.setReg (x 0) (errnoValue efault)
                          else
                            let intSec := s'.mem.read64 newValue
                            let intNsec := s'.mem.read64 (newValue + 8)
                            let valSec := s'.mem.read64 (newValue + 16)
                            let valNsec := s'.mem.read64 (newValue + 24)
                            match timespecNsR intSec intNsec, timespecNsR valSec valNsec with
                            | some intervalNs, some valueNs =>
                                let nowClock := clockNowNsWith realtimeBaseNs stT.clockId virtualNs
                                let oldRem := timerfdRemainingR stT nowClock
                                let mem :=
                                  if oldValue != 0 then
                                    writeItimerspecR s'.mem oldValue stT.intervalNs oldRem
                                  else s'.mem
                                let stT' :=
                                  if valueNs == 0 then
                                    { stT with intervalNs := intervalNs, nextExpiry := none, expirations := 0 }
                                  else
                                    let deadline :=
                                      if (flags &&& timerAbstime) != 0 then valueNs
                                      else
                                        let d := nowClock + valueNs
                                        if d < nowClock then 0xFFFFFFFFFFFFFFFF else d
                                    { stT with intervalNs := intervalNs, nextExpiry := some deadline, expirations := 0 }
                                timerfds := timerfdSet timerfds timerId stT'
                                st := { (s'.setReg (x 0) 0) with mem := mem }
                            | _, _ => st := s'.setReg (x 0) (errnoValue einval)
                  | _ => st := s'.setReg (x 0) (errnoValue ebadf)
            else if nr == Linux.sysTimerfdGettime || nr == Linux.sysTimerfdGettime64 then
              let fd := s'.getReg (x 0)
              let currValue := s'.getReg (x 1)
              match proc.fds.lookup fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some entry =>
                  match entry.kind with
                  | .timerfd timerId =>
                      match timerfdLookup? timerfds timerId with
                      | none => st := s'.setReg (x 0) (errnoValue ebadf)
                      | some stT =>
                          if currValue == 0 then
                            st := s'.setReg (x 0) (errnoValue efault)
                          else
                            let mem := writeItimerspecR s'.mem currValue stT.intervalNs
                              (timerfdRemainingR stT (clockNowNsWith realtimeBaseNs stT.clockId virtualNs))
                            st := { (s'.setReg (x 0) 0) with mem := mem }
                  | _ => st := s'.setReg (x 0) (errnoValue ebadf)
            else if nr == Linux.sysTimerCreate then
              let clockid := s'.getReg (x 0)
              let sevp := s'.getReg (x 1)
              let timeridPtr := s'.getReg (x 2)
              if !clockIdSupported clockid then
                st := s'.setReg (x 0) (errnoValue einval)
              else if timeridPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let (notify, signo, value) :=
                  if sevp == 0 then
                    (Linux.sigevSignal, (UInt64.ofNat sigAlrm), (0 : UInt64))
                  else
                    let v := s'.mem.read64 (sevp + UInt64.ofNat Linux.sigeventValueOffset)
                    let sg := s'.mem.read32 (sevp + UInt64.ofNat Linux.sigeventSignoOffset)
                    let nt := s'.mem.read32 (sevp + UInt64.ofNat Linux.sigeventNotifyOffset)
                    (nt.toUInt64, sg.toUInt64, v)
                let notifyOk := notify == Linux.sigevSignal || notify == Linux.sigevNone ||
                  notify == Linux.sigevThreadId
                if !notifyOk then
                  st := s'.setReg (x 0) (errnoValue einval)
                else if notify != Linux.sigevNone && (signo == 0 || signo >= 64) then
                  st := s'.setReg (x 0) (errnoValue einval)
                else
                  let timerId := proc.nextPosixTimerId
                  let stT : PosixTimerState :=
                    { clockId := clockid, notify := notify, signo := signo.toNat, value := value }
                  let mem := s'.mem.write32 timeridPtr timerId.toUInt32
                  proc := { proc with
                    posixTimers := proc.posixTimers ++ [(timerId, stT)],
                    nextPosixTimerId := timerId + 1 }
                  st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysTimerSettime || nr == Linux.sysTimerSettime64 then
              let timerid := s'.getReg (x 0)
              let flags := s'.getReg (x 1)
              let newPtr := s'.getReg (x 2)
              let oldPtr := s'.getReg (x 3)
              match proc.posixTimers.find? (fun e => e.1 == timerid) with
              | none => st := s'.setReg (x 0) (errnoValue einval)
              | some (_, stT) =>
                  if (flags &&& ~~~timerAbstime) != 0 then
                    st := s'.setReg (x 0) (errnoValue einval)
                  else if newPtr == 0 then
                    st := s'.setReg (x 0) (errnoValue efault)
                  else
                    let intSec := s'.mem.read64 newPtr
                    let intNsec := s'.mem.read64 (newPtr + 8)
                    let valSec := s'.mem.read64 (newPtr + 16)
                    let valNsec := s'.mem.read64 (newPtr + 24)
                    match timespecNsR intSec intNsec, timespecNsR valSec valNsec with
                    | some intervalNs, some valueNs =>
                        let nowClock := clockNowNsWith realtimeBaseNs stT.clockId virtualNs
                        let oldRem := posixTimerRemainingR stT nowClock
                        let mem2 := if oldPtr != 0 then
                            writeItimerspecR s'.mem oldPtr stT.intervalNs oldRem
                          else s'.mem
                        let next? : Option UInt64 :=
                          if valueNs == 0 then none
                          else if (flags &&& timerAbstime) != 0 then some valueNs
                          else
                            let d := nowClock + valueNs
                            some (if d < nowClock then 0xFFFFFFFFFFFFFFFF else d)
                        let stT' :=
                          { stT with intervalNs := intervalNs, nextExpiry := next?, overrun := 0 }
                        proc := { proc with posixTimers := proc.posixTimers.map (fun e =>
                          if e.1 == timerid then (e.1, stT') else e) }
                        st := { (s'.setReg (x 0) 0) with mem := mem2 }
                    | _, _ => st := s'.setReg (x 0) (errnoValue einval)
            else if nr == Linux.sysTimerGettime || nr == Linux.sysTimerGettime64 then
              let timerid := s'.getReg (x 0)
              let currPtr := s'.getReg (x 1)
              match proc.posixTimers.find? (fun e => e.1 == timerid) with
              | none => st := s'.setReg (x 0) (errnoValue einval)
              | some (_, stT) =>
                  if currPtr == 0 then
                    st := s'.setReg (x 0) (errnoValue efault)
                  else
                    let nowClock := clockNowNsWith realtimeBaseNs stT.clockId virtualNs
                    let rem := posixTimerRemainingR stT nowClock
                    let mem := writeItimerspecR s'.mem currPtr stT.intervalNs rem
                    st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysTimerGetoverrun then
              let timerid := s'.getReg (x 0)
              match proc.posixTimers.find? (fun e => e.1 == timerid) with
              | none => st := s'.setReg (x 0) (errnoValue einval)
              | some (_, stT) => st := s'.setReg (x 0) stT.overrun
            else if nr == Linux.sysTimerDelete then
              let timerid := s'.getReg (x 0)
              if (proc.posixTimers.find? (fun e => e.1 == timerid)).isNone then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                proc := { proc with
                  posixTimers := proc.posixTimers.filter (fun e => e.1 != timerid) }
                st := s'.setReg (x 0) 0
            else if nr == Linux.sysSignalfd4 then
              let fdArg := s'.getReg (x 0)
              let maskPtr := s'.getReg (x 1)
              let sizemask := s'.getReg (x 2)
              let flags := s'.getReg (x 3)
              if sizemask != 8 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if (flags &&& ~~~signalfdFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if maskPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let mask := s'.mem.read64 maskPtr
                if (mask &&& (sigBit sigKill ||| sigBit sigStop)) != 0 then
                  st := s'.setReg (x 0) (errnoValue einval)
                else if fdArg != 0xFFFFFFFFFFFFFFFF then
                  match proc.fds.lookup fdArg with
                  | none => st := s'.setReg (x 0) (errnoValue ebadf)
                  | some entry =>
                      match entry.kind with
                      | .signalfd signalFdId =>
                          match signalfdLookup? signalfds signalFdId with
                          | none => st := s'.setReg (x 0) (errnoValue ebadf)
                          | some sf =>
                              signalfds := signalfdSet signalfds signalFdId { sf with mask := mask }
                              st := s'.setReg (x 0) fdArg
                      | _ => st := s'.setReg (x 0) (errnoValue einval)
                else
                  let limit := (rlimitGet proc.rlimits rlimitNofile).cur.toNat
                  let cloexec := (flags &&& sfdCloexec) != 0
                  match proc.fds.alloc limit (.signalfd nextSignalFdId) cloexec with
                  | none => st := s'.setReg (x 0) (errnoValue emfile)
                  | some (newfd, fds1) =>
                      let sf : SignalFdState :=
                        { mask := mask, nonblock := (flags &&& sfdNonblock) != 0 }
                      proc := { proc with fds := fds1 }
                      signalfds := signalfds.push (nextSignalFdId, sf)
                      nextSignalFdId := nextSignalFdId + 1
                      st := s'.setReg (x 0) newfd
            else if nr == Linux.sysUname then
              let buf := s'.getReg (x 0)
              if buf == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let mem := writeNewUtsnameWith s'.mem buf utsNodename utsDomainname
                st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysSethostname then
              let namePtr := s'.getReg (x 0)
              let len := s'.getReg (x 1)
              if proc.euid != 0 then
                st := s'.setReg (x 0) (errnoValue eperm)
              else if len > UInt64.ofNat Linux.utsHostnameMaxLen then
                st := s'.setReg (x 0) (errnoValue einval)
              else if len != 0 && namePtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let bytes := readMemBytes s'.mem namePtr len.toNat
                utsNodename := String.fromUTF8! (ByteArray.mk bytes)
                st := s'.setReg (x 0) 0
            else if nr == Linux.sysSetdomainname then
              let namePtr := s'.getReg (x 0)
              let len := s'.getReg (x 1)
              if proc.euid != 0 then
                st := s'.setReg (x 0) (errnoValue eperm)
              else if len > UInt64.ofNat Linux.utsHostnameMaxLen then
                st := s'.setReg (x 0) (errnoValue einval)
              else if len != 0 && namePtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let bytes := readMemBytes s'.mem namePtr len.toNat
                utsDomainname := String.fromUTF8! (ByteArray.mk bytes)
                st := s'.setReg (x 0) 0
            else if nr == Linux.sysSchedSetaffinity then
              let pidArg := s'.getReg (x 0)
              let len := s'.getReg (x 1)
              let maskPtr := s'.getReg (x 2)
              let targetPid := if pidArg == 0 then t0.pid else pidArg
              match findProcess? processes targetPid with
              | none => st := s'.setReg (x 0) (errnoValue esrch)
              | some target =>
                  if len < UInt64.ofNat affinityMaskBytes then
                    st := s'.setReg (x 0) (errnoValue einval)
                  else if maskPtr == 0 then
                    st := s'.setReg (x 0) (errnoValue efault)
                  else
                    let mask := s'.mem.read64 maskPtr
                    if (mask &&& affinityActiveMask) == 0 then
                      st := s'.setReg (x 0) (errnoValue einval)
                    else
                      if targetPid == t0.pid then
                        proc := { proc with cpuAffinity := mask }
                      else
                        processes := updateProcess processes { target with cpuAffinity := mask }
                      st := s'.setReg (x 0) 0
            else if nr == Linux.sysSchedGetaffinity then
              let pidArg := s'.getReg (x 0)
              let len := s'.getReg (x 1)
              let maskPtr := s'.getReg (x 2)
              let targetPid := if pidArg == 0 then t0.pid else pidArg
              match findProcess? processes targetPid with
              | none => st := s'.setReg (x 0) (errnoValue esrch)
              | some target =>
                  if len < UInt64.ofNat affinityMaskBytes || len % UInt64.ofNat 8 != 0 then
                    st := s'.setReg (x 0) (errnoValue einval)
                  else if maskPtr == 0 then
                    st := s'.setReg (x 0) (errnoValue efault)
                  else
                    let affinity :=
                      if targetPid == t0.pid then proc.cpuAffinity else target.cpuAffinity
                    let mem := s'.mem.write64 maskPtr (affinity &&& affinityActiveMask)
                    st := { (s'.setReg (x 0) (UInt64.ofNat affinityMaskBytes)) with mem := mem }
            else if nr == Linux.sysSchedYield then
              st := s'.setReg (x 0) 0
            else if nr == Linux.sysGetcpu then
              let cpuPtr := s'.getReg (x 0)
              let nodePtr := s'.getReg (x 1)
              let mem :=
                if cpuPtr != 0 then s'.mem.write32 cpuPtr affinityCpuId.toUInt32 else s'.mem
              let mem :=
                if nodePtr != 0 then mem.write32 nodePtr affinityNodeId.toUInt32 else mem
              st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysSchedGetscheduler then
              let pidArg := s'.getReg (x 0)
              let targetPid := if pidArg == 0 then t0.pid else pidArg
              match findProcessIndex? processes targetPid with
              | none => st := s'.setReg (x 0) (errnoValue esrch)
              | some ti =>
                  let target := if targetPid == t0.pid then proc else processes[ti]!
                  st := s'.setReg (x 0) target.schedPolicy
            else if nr == Linux.sysSchedGetparam then
              let pidArg := s'.getReg (x 0)
              let paramPtr := s'.getReg (x 1)
              let targetPid := if pidArg == 0 then t0.pid else pidArg
              match findProcessIndex? processes targetPid with
              | none => st := s'.setReg (x 0) (errnoValue esrch)
              | some ti =>
                  if paramPtr == 0 then
                    st := s'.setReg (x 0) (errnoValue einval)
                  else
                    let target := if targetPid == t0.pid then proc else processes[ti]!
                    let mem := s'.mem.write32 paramPtr target.schedPriority.toUInt32
                    st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysSchedSetparam then
              let pidArg := s'.getReg (x 0)
              let paramPtr := s'.getReg (x 1)
              let targetPid := if pidArg == 0 then t0.pid else pidArg
              match findProcessIndex? processes targetPid with
              | none => st := s'.setReg (x 0) (errnoValue esrch)
              | some ti =>
                  let target := if targetPid == t0.pid then proc else processes[ti]!
                  if paramPtr == 0 then
                    st := s'.setReg (x 0) (errnoValue einval)
                  else
                    let prio := (s'.mem.read32 paramPtr).toUInt64
                    if !schedPolicyPriorityValid target.schedPolicy prio then
                      st := s'.setReg (x 0) (errnoValue einval)
                    else if proc.euid != 0 &&
                        (schedPolicyRt target.schedPolicy ||
                          (targetPid != t0.pid && target.uid != proc.uid &&
                            target.euid != proc.euid)) then
                      st := s'.setReg (x 0) (errnoValue eperm)
                    else
                      if targetPid == t0.pid then
                        proc := { proc with schedPriority := prio }
                      else
                        processes := updateProcess processes { target with schedPriority := prio }
                      st := s'.setReg (x 0) 0
            else if nr == Linux.sysSchedSetscheduler then
              let pidArg := s'.getReg (x 0)
              let policy := s'.getReg (x 1)
              let paramPtr := s'.getReg (x 2)
              let targetPid := if pidArg == 0 then t0.pid else pidArg
              match findProcessIndex? processes targetPid with
              | none => st := s'.setReg (x 0) (errnoValue esrch)
              | some ti =>
                  let target := if targetPid == t0.pid then proc else processes[ti]!
                  if !schedPolicyValid policy then
                    st := s'.setReg (x 0) (errnoValue einval)
                  else if paramPtr == 0 then
                    st := s'.setReg (x 0) (errnoValue einval)
                  else
                    let prio := (s'.mem.read32 paramPtr).toUInt64
                    if !schedPolicyPriorityValid policy prio then
                      st := s'.setReg (x 0) (errnoValue einval)
                    else if proc.euid != 0 &&
                        (schedPolicyRt policy ||
                          (targetPid != t0.pid && target.uid != proc.uid &&
                            target.euid != proc.euid)) then
                      st := s'.setReg (x 0) (errnoValue eperm)
                    else
                      if targetPid == t0.pid then
                        proc := { proc with schedPolicy := policy, schedPriority := prio }
                      else
                        processes := updateProcess processes
                          { target with schedPolicy := policy, schedPriority := prio }
                      st := s'.setReg (x 0) 0
            else if nr == Linux.sysSchedSetattr then
              let pidArg := s'.getReg (x 0)
              let attrPtr := s'.getReg (x 1)
              let flagsArg := s'.getReg (x 2)
              let targetPid := if pidArg == 0 then t0.pid else pidArg
              match findProcessIndex? processes targetPid with
              | none => st := s'.setReg (x 0) (errnoValue esrch)
              | some ti =>
                  let target := if targetPid == t0.pid then proc else processes[ti]!
                  if attrPtr == 0 then
                    st := s'.setReg (x 0) (errnoValue einval)
                  else
                    let size := s'.mem.read32 attrPtr
                    if size < 48 then
                      st := s'.setReg (x 0) (errnoValue e2big)
                    else
                      let flags := s'.mem.read64 (attrPtr + UInt64.ofNat schedAttrFlagsOffset)
                      let policy := (s'.mem.read32
                        (attrPtr + UInt64.ofNat schedAttrPolicyOffset)).toUInt64
                      let nice := int32OfUInt64
                        ((s'.mem.read32 (attrPtr + UInt64.ofNat schedAttrNiceOffset)).toUInt64)
                      let prio := (s'.mem.read32
                        (attrPtr + UInt64.ofNat schedAttrPriorityOffset)).toUInt64
                      if flagsArg != 0 || flags != 0 || !schedPolicyValid policy ||
                          !schedPolicyPriorityValid policy prio then
                        st := s'.setReg (x 0) (errnoValue einval)
                      else if proc.euid != 0 &&
                          (schedPolicyRt policy ||
                            (targetPid != t0.pid && target.uid != proc.uid &&
                              target.euid != proc.euid)) then
                        st := s'.setReg (x 0) (errnoValue eperm)
                      else
                        let target' := { target with schedPolicy := policy, schedPriority := prio, nice := clampNiceValue nice }
                        if targetPid == t0.pid then proc := target'
                        else processes := updateProcess processes target'
                        st := s'.setReg (x 0) 0
            else if nr == Linux.sysSchedGetattr then
              let pidArg := s'.getReg (x 0)
              let attrPtr := s'.getReg (x 1)
              let sizeArg := s'.getReg (x 2)
              let targetPid := if pidArg == 0 then t0.pid else pidArg
              match findProcessIndex? processes targetPid with
              | none => st := s'.setReg (x 0) (errnoValue esrch)
              | some ti =>
                  let target := if targetPid == t0.pid then proc else processes[ti]!
                  if attrPtr == 0 || sizeArg < 48 then
                    st := s'.setReg (x 0) (errnoValue einval)
                  else
                    let attrSizeU : UInt64 := UInt64.ofNat schedAttrSize
                    let actualSize : UInt64 :=
                      if sizeArg > attrSizeU then attrSizeU else sizeArg
                    let mut mem := s'.mem
                    for i in [:6] do
                      mem := mem.write64 (attrPtr + UInt64.ofNat (i * 8)) 0
                    if sizeArg >= attrSizeU then
                      mem := mem.write64 (attrPtr + UInt64.ofNat 48) 0
                    mem := mem.write32 attrPtr actualSize.toUInt32
                    mem := mem.write32
                      (attrPtr + UInt64.ofNat schedAttrPolicyOffset)
                      target.schedPolicy.toUInt32
                    mem := mem.write32
                      (attrPtr + UInt64.ofNat schedAttrNiceOffset)
                      (int32Bits target.nice)
                    mem := mem.write32
                      (attrPtr + UInt64.ofNat schedAttrPriorityOffset)
                      target.schedPriority.toUInt32
                    st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysSchedGetPriorityMax then
              let policy := s'.getReg (x 0)
              match schedPolicyPriorityMax? policy with
              | some v => st := s'.setReg (x 0) v
              | none => st := s'.setReg (x 0) (errnoValue einval)
            else if nr == Linux.sysSchedGetPriorityMin then
              let policy := s'.getReg (x 0)
              match schedPolicyPriorityMin? policy with
              | some v => st := s'.setReg (x 0) v
              | none => st := s'.setReg (x 0) (errnoValue einval)
            else if nr == Linux.sysSchedRrGetInterval || nr == Linux.sysSchedRrGetIntervalTime64 then
              let pidArg := s'.getReg (x 0)
              let intervalPtr := s'.getReg (x 1)
              let targetPid := if pidArg == 0 then t0.pid else pidArg
              match findProcessIndex? processes targetPid with
              | none => st := s'.setReg (x 0) (errnoValue esrch)
              | some ti =>
                  if intervalPtr == 0 then
                    st := s'.setReg (x 0) (errnoValue efault)
                  else
                    let target := if targetPid == t0.pid then proc else processes[ti]!
                    let nsec : UInt64 :=
                      if target.schedPolicy == schedRr then schedRrIntervalNs else 0
                    let mem := (s'.mem.write64 intervalPtr 0).write64 (intervalPtr + 8) nsec
                    st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysGetpriority then
              let which := s'.getReg (x 0)
              let who := s'.getReg (x 1)
              if which == prioProcess then
                let targetPid := if who == 0 then t0.pid else who
                match findProcessIndex? processes targetPid with
                | none => st := s'.setReg (x 0) (errnoValue esrch)
                | some ti =>
                    let target := if targetPid == t0.pid then proc else processes[ti]!
                    st := s'.setReg (x 0) (niceRawValue target.nice)
              else if which == prioPgrp || which == prioUser then
                let key :=
                  if which == prioPgrp then (if who == 0 then proc.pgid else who)
                  else (if who == 0 then proc.uid else who)
                let mut found := false
                let mut minNice : Int := 0
                for i in [:processes.size] do
                  let q := processes[i]!
                  let keyq := if which == prioPgrp then q.pgid else q.uid
                  if keyq == key then
                    if !found || q.nice < minNice then
                      minNice := q.nice
                    found := true
                if !found then
                  st := s'.setReg (x 0) (errnoValue esrch)
                else
                  st := s'.setReg (x 0) (niceRawValue minNice)
              else
                st := s'.setReg (x 0) (errnoValue einval)
            else if nr == Linux.sysSetpriority then
              let which := s'.getReg (x 0)
              let who := s'.getReg (x 1)
              let prioArg := s'.getReg (x 2)
              if which != prioProcess && which != prioPgrp && which != prioUser then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let newNice := clampNiceValue (int32OfUInt64 prioArg)
                let mut found := false
                let mut allowed := true
                for i in [:processes.size] do
                  let q := processes[i]!
                  let isMatch :=
                    if which == prioProcess then
                      q.pid == (if who == 0 then t0.pid else who)
                    else if which == prioPgrp then
                      q.pgid == (if who == 0 then proc.pgid else who)
                    else q.uid == (if who == 0 then proc.uid else who)
                  if isMatch then
                    found := true
                    if proc.euid != 0 &&
                        (newNice < q.nice ||
                          (q.uid != proc.uid && q.euid != proc.euid)) then
                      allowed := false
                if !found then
                  st := s'.setReg (x 0) (errnoValue esrch)
                else if !allowed then
                  st := s'.setReg (x 0) (errnoValue eacces)
                else
                  for i in [:processes.size] do
                    let q := processes[i]!
                    let isMatch :=
                      if which == prioProcess then
                        q.pid == (if who == 0 then t0.pid else who)
                      else if which == prioPgrp then
                        q.pgid == (if who == 0 then proc.pgid else who)
                      else q.uid == (if who == 0 then proc.uid else who)
                    if isMatch then
                      if q.pid == t0.pid then
                        proc := { proc with nice := newNice }
                      else
                        processes := processes.set! i { q with nice := newNice }
                  st := s'.setReg (x 0) 0
            else if nr == Linux.sysPrctl then
              let option := s'.getReg (x 0)
              let arg2 := s'.getReg (x 1)
              let cur := threads[idx]!
              if option == prSetPdeathsig then
                if arg2 > prctlMaxSignal then
                  st := s'.setReg (x 0) (errnoValue einval)
                else
                  threads := threads.set! idx { cur with pdeathsig := arg2 }
                  st := s'.setReg (x 0) 0
              else if option == prGetPdeathsig then
                if arg2 == 0 then
                  st := s'.setReg (x 0) (errnoValue efault)
                else
                  let mem := s'.mem.write32 arg2 cur.pdeathsig.toUInt32
                  st := { (s'.setReg (x 0) 0) with mem := mem }
              else if option == prGetDumpable then
                st := s'.setReg (x 0) cur.dumpable
              else if option == prSetDumpable then
                if arg2 > 1 then
                  st := s'.setReg (x 0) (errnoValue einval)
                else
                  threads := threads.set! idx { cur with dumpable := arg2 }
                  st := s'.setReg (x 0) 0
              else if option == prSetName then
                if arg2 == 0 then
                  st := s'.setReg (x 0) (errnoValue efault)
                else
                  let comm := readTaskCommFromUser s'.mem arg2
                  threads := threads.set! idx { cur with comm := comm }
                  st := s'.setReg (x 0) 0
              else if option == prGetName then
                if arg2 == 0 then
                  st := s'.setReg (x 0) (errnoValue efault)
                else
                  let mem := fdWriteBytesAt s'.mem arg2 cur.comm
                  st := { (s'.setReg (x 0) 0) with mem := mem }
              else if option == prSetNoNewPrivs then
                if arg2 != 1 then
                  st := s'.setReg (x 0) (errnoValue einval)
                else
                  threads := threads.set! idx { cur with noNewPrivs := 1 }
                  st := s'.setReg (x 0) 0
              else if option == prGetNoNewPrivs then
                st := s'.setReg (x 0) cur.noNewPrivs
              else
                st := s'.setReg (x 0) (errnoValue einval)
            else if nr == Linux.sysGetpid then
              st := s'.setReg (x 0) t0.pid
            else if nr == Linux.sysGetppid then
              st := s'.setReg (x 0) proc.parentPid
            else if nr == 154 then
              let pidArg := s'.getReg (x 0)
              let pgidArg := s'.getReg (x 1)
              let targetPid := if pidArg == 0 then t0.pid else pidArg
              match findProcess? processes targetPid with
              | none => st := s'.setReg (x 0) (errnoValue esrch)
              | some target =>
                  if target.pid == target.sid then
                    st := s'.setReg (x 0) (errnoValue eperm)
                  else if target.pid != t0.pid && target.parentPid != t0.pid then
                    st := s'.setReg (x 0) (errnoValue eperm)
                  else if target.sid != proc.sid then
                    st := s'.setReg (x 0) (errnoValue eperm)
                  else
                    let newPgid := if pgidArg == 0 then target.pid else pgidArg
                    let groupExists := newPgid == target.pid || processes.any (fun p => p.sid == target.sid && p.pgid == newPgid)
                    if !groupExists then
                      st := s'.setReg (x 0) (errnoValue einval)
                    else
                      if targetPid == t0.pid then proc := { proc with pgid := newPgid }
                      else processes := updateProcess processes { target with pgid := newPgid }
                      st := s'.setReg (x 0) 0
            else if nr == 155 then
              let pidArg := s'.getReg (x 0)
              let targetPid := if pidArg == 0 then t0.pid else pidArg
              match findProcess? processes targetPid with
              | some target => st := s'.setReg (x 0) target.pgid
              | none => st := s'.setReg (x 0) (errnoValue esrch)
            else if nr == 156 then
              let pidArg := s'.getReg (x 0)
              let targetPid := if pidArg == 0 then t0.pid else pidArg
              match findProcess? processes targetPid with
              | some target => st := s'.setReg (x 0) target.sid
              | none => st := s'.setReg (x 0) (errnoValue esrch)
            else if nr == 157 then
              if proc.pgid == t0.pid then
                st := s'.setReg (x 0) (errnoValue eperm)
              else
                proc := { proc with pgid := t0.pid, sid := t0.pid }
                st := s'.setReg (x 0) t0.pid
            else if nr == Linux.sysGetuid || nr == Linux.sysGeteuid ||
                nr == Linux.sysGetgid || nr == Linux.sysGetegid then
              let v :=
                if nr == Linux.sysGetuid then proc.uid
                else if nr == Linux.sysGeteuid then proc.euid
                else if nr == Linux.sysGetgid then proc.gid
                else proc.egid
              st := s'.setReg (x 0) v
            else if nr == Linux.sysSetuid then
              let v := s'.getReg (x 0)
              if proc.euid == 0 then
                proc := { proc with uid := v, euid := v, suid := v, fsuid := v }
                st := s'.setReg (x 0) 0
              else if v == proc.uid || v == proc.euid || v == proc.suid then
                proc := { proc with euid := v, fsuid := v }
                st := s'.setReg (x 0) 0
              else
                st := s'.setReg (x 0) (errnoValue eperm)
            else if nr == Linux.sysSetgid then
              let v := s'.getReg (x 0)
              if proc.euid == 0 then
                proc := { proc with gid := v, egid := v, sgid := v, fsgid := v }
                st := s'.setReg (x 0) 0
              else if v == proc.gid || v == proc.egid || v == proc.sgid then
                proc := { proc with egid := v, fsgid := v }
                st := s'.setReg (x 0) 0
              else
                st := s'.setReg (x 0) (errnoValue eperm)
            else if nr == Linux.sysSetresuid then
              let r := s'.getReg (x 0)
              let e := s'.getReg (x 1)
              let su := s'.getReg (x 2)
              let ok (v : UInt64) : Bool :=
                proc.euid == 0 || v == invalidId || v == proc.uid ||
                  v == proc.euid || v == proc.suid
              if !ok r || !ok e || !ok su then
                st := s'.setReg (x 0) (errnoValue eperm)
              else
                let nu := if r == invalidId then proc.uid else r
                let ne := if e == invalidId then proc.euid else e
                let ns := if su == invalidId then proc.suid else su
                let nf := if e == invalidId then proc.fsuid else ne
                proc := { proc with uid := nu, euid := ne, suid := ns, fsuid := nf }
                st := s'.setReg (x 0) 0
            else if nr == Linux.sysSetresgid then
              let r := s'.getReg (x 0)
              let e := s'.getReg (x 1)
              let sg := s'.getReg (x 2)
              let ok (v : UInt64) : Bool :=
                proc.euid == 0 || v == invalidId || v == proc.gid ||
                  v == proc.egid || v == proc.sgid
              if !ok r || !ok e || !ok sg then
                st := s'.setReg (x 0) (errnoValue eperm)
              else
                let ng := if r == invalidId then proc.gid else r
                let ne := if e == invalidId then proc.egid else e
                let ns := if sg == invalidId then proc.sgid else sg
                let nf := if e == invalidId then proc.fsgid else ne
                proc := { proc with gid := ng, egid := ne, sgid := ns, fsgid := nf }
                st := s'.setReg (x 0) 0
            else if nr == Linux.sysSetreuid then
              let r := s'.getReg (x 0)
              let e := s'.getReg (x 1)
              let ok (v : UInt64) : Bool :=
                proc.euid == 0 || v == invalidId || v == proc.uid ||
                  v == proc.euid || v == proc.suid
              if !ok r || !ok e then
                st := s'.setReg (x 0) (errnoValue eperm)
              else
                let nu := if r == invalidId then proc.uid else r
                let ne := if e == invalidId then proc.euid else e
                let ns := if r != invalidId || e != invalidId then ne else proc.suid
                let nf := if e != invalidId then ne else proc.fsuid
                proc := { proc with uid := nu, euid := ne, suid := ns, fsuid := nf }
                st := s'.setReg (x 0) 0
            else if nr == Linux.sysSetregid then
              let r := s'.getReg (x 0)
              let e := s'.getReg (x 1)
              let ok (v : UInt64) : Bool :=
                proc.euid == 0 || v == invalidId || v == proc.gid ||
                  v == proc.egid || v == proc.sgid
              if !ok r || !ok e then
                st := s'.setReg (x 0) (errnoValue eperm)
              else
                let ng := if r == invalidId then proc.gid else r
                let ne := if e == invalidId then proc.egid else e
                let ns := if r != invalidId || e != invalidId then ne else proc.sgid
                let nf := if e != invalidId then ne else proc.fsgid
                proc := { proc with gid := ng, egid := ne, sgid := ns, fsgid := nf }
                st := s'.setReg (x 0) 0
            else if nr == Linux.sysGetresuid then
              let rp := s'.getReg (x 0)
              let ep := s'.getReg (x 1)
              let sp := s'.getReg (x 2)
              if rp == 0 || ep == 0 || sp == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let mem := s'.mem.write32 rp proc.uid.toUInt32
                let mem := mem.write32 ep proc.euid.toUInt32
                let mem := mem.write32 sp proc.suid.toUInt32
                st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysGetresgid then
              let rp := s'.getReg (x 0)
              let ep := s'.getReg (x 1)
              let sp := s'.getReg (x 2)
              if rp == 0 || ep == 0 || sp == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let mem := s'.mem.write32 rp proc.gid.toUInt32
                let mem := mem.write32 ep proc.egid.toUInt32
                let mem := mem.write32 sp proc.sgid.toUInt32
                st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysSetfsuid then
              let v := s'.getReg (x 0)
              let old := proc.fsuid
              let allowed := proc.euid == 0 || v == proc.uid || v == proc.euid ||
                v == proc.suid || v == proc.fsuid
              if allowed then proc := { proc with fsuid := v }
              st := s'.setReg (x 0) old
            else if nr == Linux.sysSetfsgid then
              let v := s'.getReg (x 0)
              let old := proc.fsgid
              let allowed := proc.euid == 0 || v == proc.gid || v == proc.egid ||
                v == proc.sgid || v == proc.fsgid
              if allowed then proc := { proc with fsgid := v }
              st := s'.setReg (x 0) old
            else if nr == Linux.sysGetgroups then
              let size := s'.getReg (x 0)
              let listPtr := s'.getReg (x 1)
              if size > maxGroups.toUInt64 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if size == 0 then
                st := s'.setReg (x 0) (UInt64.ofNat proc.groups.length)
              else if listPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else if size.toNat < proc.groups.length then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let mut mem := s'.mem
                for i in [:proc.groups.length] do
                  mem := mem.write32 (listPtr + UInt64.ofNat (i * 4))
                    (proc.groups.getD i 0).toUInt32
                st := { (s'.setReg (x 0) (UInt64.ofNat proc.groups.length)) with mem := mem }
            else if nr == Linux.sysSetgroups then
              let size := s'.getReg (x 0)
              let listPtr := s'.getReg (x 1)
              if proc.euid != 0 then
                st := s'.setReg (x 0) (errnoValue eperm)
              else if size.toNat > maxGroups then
                st := s'.setReg (x 0) (errnoValue einval)
              else if size != 0 && listPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let mut groups : List UInt64 := []
                for i in [:size.toNat] do
                  groups := groups ++
                    [(s'.mem.read32 (listPtr + UInt64.ofNat (i * 4))).toUInt64]
                proc := { proc with groups := groups }
                st := s'.setReg (x 0) 0
            else if nr == Linux.sysGettid then
              st := s'.setReg (x 0) threads[idx]!.tid
            else if nr == Linux.sysSetTidAddress then
              let addr := s'.getReg (x 0)
              threadClearTid := if addr == 0 then none else some addr
              st := s'.setReg (x 0) threads[idx]!.tid
            else if nr == Linux.sysSetRobustList then
              let head := s'.getReg (x 0)
              let len := s'.getReg (x 1)
              if len != robustListHeadSize then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                threadRobustHead := head
                threadRobustLen := len
                st := s'.setReg (x 0) 0
            else if nr == Linux.sysGetRobustList then
              let pidArg := s'.getReg (x 0)
              let headPtr := s'.getReg (x 1)
              let lenPtr := s'.getReg (x 2)
              let targetTid := if pidArg == 0 then threads[idx]!.tid else pidArg
              match findThreadIndex? threads targetTid with
              | none => st := s'.setReg (x 0) (errnoValue esrch)
              | some j =>
                  if headPtr == 0 || lenPtr == 0 then
                    st := s'.setReg (x 0) (errnoValue efault)
                  else
                    let target := threads[j]!
                    let mem := s'.mem.write64 headPtr target.robustListHead
                    let mem := mem.write64 lenPtr target.robustListLen
                    st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysRseq then
              let area := s'.getReg (x 0)
              let len := s'.getReg (x 1)
              let flags := s'.getReg (x 2)
              let sig := s'.getReg (x 3)
              if len != rseqAreaSize then
                st := s'.setReg (x 0) (errnoValue einval)
              else if flags == 0 then
                if area == 0 || (area &&& 31) != 0 then
                  st := s'.setReg (x 0) (errnoValue einval)
                else if threadRseqArea != 0 then
                  st := s'.setReg (x 0) (errnoValue ebusy)
                else
                  threadRseqArea := area
                  threadRseqLen := len
                  threadRseqSig := sig
                  st := s'.setReg (x 0) 0
              else if flags == rseqFlagUnregister then
                if threadRseqArea == 0 || area != threadRseqArea || len != threadRseqLen then
                  st := s'.setReg (x 0) (errnoValue einval)
                else
                  threadRseqArea := 0
                  threadRseqLen := 0
                  threadRseqSig := 0
                  st := s'.setReg (x 0) 0
              else
                st := s'.setReg (x 0) (errnoValue einval)
            else if nr == Linux.sysMembarrier then
              let cmd := s'.getReg (x 0)
              let flags := s'.getReg (x 1)
              let flagsOk := flags == 0 ||
                (cmd == Linux.membarrierCmdPrivateExpeditedRseq &&
                 flags == Linux.membarrierCmdFlagCpu)
              if !flagsOk then
                st := s'.setReg (x 0) (errnoValue einval)
              else if cmd == Linux.membarrierCmdQuery then
                st := s'.setReg (x 0) Linux.membarrierQueryMask
              else if cmd == Linux.membarrierCmdGlobal ||
                  cmd == Linux.membarrierCmdGlobalExpedited then
                st := s'.setReg (x 0) 0
              else if cmd == Linux.membarrierCmdRegisterGlobalExpedited ||
                  cmd == Linux.membarrierCmdRegisterPrivateExpedited ||
                  cmd == Linux.membarrierCmdRegisterPrivateExpeditedSyncCore ||
                  cmd == Linux.membarrierCmdRegisterPrivateExpeditedRseq then
                proc := { proc with membarrierRegs := proc.membarrierRegs ||| cmd }
                st := s'.setReg (x 0) 0
              else if cmd == Linux.membarrierCmdGetRegistrations then
                st := s'.setReg (x 0) proc.membarrierRegs
              else if cmd == Linux.membarrierCmdPrivateExpedited then
                if (proc.membarrierRegs &&& Linux.membarrierCmdRegisterPrivateExpedited) != 0 then
                  st := s'.setReg (x 0) 0
                else
                  st := s'.setReg (x 0) (errnoValue eperm)
              else if cmd == Linux.membarrierCmdPrivateExpeditedSyncCore then
                if (proc.membarrierRegs &&& Linux.membarrierCmdRegisterPrivateExpeditedSyncCore) != 0 then
                  st := s'.setReg (x 0) 0
                else
                  st := s'.setReg (x 0) (errnoValue eperm)
              else if cmd == Linux.membarrierCmdPrivateExpeditedRseq then
                if (proc.membarrierRegs &&& Linux.membarrierCmdRegisterPrivateExpeditedRseq) != 0 then
                  st := s'.setReg (x 0) 0
                else
                  st := s'.setReg (x 0) (errnoValue eperm)
              else
                st := s'.setReg (x 0) (errnoValue einval)
            else if nr == Linux.sysClone then
              let flags := s'.getReg (x 0)
              let childStack := s'.getReg (x 1)
              let parentTid := s'.getReg (x 2)
              let childTid := s'.getReg (x 3)
              let newId := nextTid
              nextTid := nextTid + 1
              let mem := s'.mem
              let mem := if (flags &&& cloneParentSetTid) != 0 && parentTid != 0 then
                  mem.write32 parentTid newId.toUInt32
                else mem
              let mem := if (flags &&& (cloneChildSetTid ||| cloneChildClearTid)) != 0 && childTid != 0 then
                  mem.write32 childTid newId.toUInt32
                else mem
              let childSp := if childStack != 0 then childStack else s'.sp
              let childClear :=
                if (flags &&& cloneChildClearTid) != 0 && childTid != 0 then some childTid else none
              let childSignals : SignalState := { pending := 0, blocked := threadSignals.blocked }
              let childTls := s'.getReg (x 4)
              let childTpidr :=
                if (flags &&& cloneSetTls) != 0 then childTls else threadTpidrEl0
              let isThread := (flags &&& cloneThread) != 0
              if isThread then
                let childCpu : State := (({ s' with mem := mem, sp := childSp }).setReg (x 0) 0)
                let childThread : RunnerThread := {
                  cpu := childCpu
                  tid := newId
                  pid := t0.pid
                  clearTid := childClear
                  altStack := threadAlt
                  signals := childSignals
                  sigMeta := []
                  sigQueue := []
                  tpidrEl0 := childTpidr
                  tpidr2El0 := threadTpidr2
                  scxtnumEl0 := threadScxtnum
                  comm := t0.comm }
                proc := { proc with mem := mem }
                processes := propagateVm processes proc
                threads := threads.push childThread
                st := { (s'.setReg (x 0) newId) with mem := mem }
              else
                let childCpu : State := (({ s' with mem := mem, sp := childSp }).setReg (x 0) 0)
                let childThread : RunnerThread := {
                  cpu := childCpu
                  tid := newId
                  pid := newId
                  clearTid := childClear
                  altStack := threadAlt
                  signals := childSignals
                  sigMeta := []
                  sigQueue := []
                  tpidrEl0 := childTpidr
                  tpidr2El0 := threadTpidr2
                  scxtnumEl0 := threadScxtnum
                  comm := t0.comm }
                let sharesVm := (flags &&& cloneVm) != 0
                let childVmId := if sharesVm then proc.vmId else newId
                let childProc : RunnerProcess := {
                  proc with
                    pid := newId
                    parentPid := t0.pid
                    vmId := childVmId
                    mem := mem
                    groupPending := 0
                    groupMeta := []
                    groupQueue := []
                    itimers := defaultItimers
                    posixTimers := []
                    nextPosixTimerId := 1
                    exitCode := none }
                proc := { proc with mem := mem }
                processes := propagateVm processes proc
                processes := processes.push childProc
                threads := threads.push childThread
                st := { (s'.setReg (x 0) newId) with mem := mem }
            else if nr == Linux.sysClone3 then
              let argsPtr := s'.getReg (x 0)
              let size := s'.getReg (x 1)
              if size < clone3ArgsSizeVer0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if size > clone3ArgsMaxSize then
                st := s'.setReg (x 0) (errnoValue e2big)
              else if argsPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let flags := s'.mem.read64 argsPtr
                let childTid := s'.mem.read64 (argsPtr + 16)
                let parentTid := s'.mem.read64 (argsPtr + 24)
                let exitSignal := s'.mem.read64 (argsPtr + 32)
                let stack := s'.mem.read64 (argsPtr + 40)
                let stackSize := s'.mem.read64 (argsPtr + 48)
                let childTls := s'.mem.read64 (argsPtr + 56)
                let setTidSize :=
                  if size >= clone3ArgsSizeVer1 then s'.mem.read64 (argsPtr + 72) else 0
                if (flags &&& 0xFF) != 0 then
                  st := s'.setReg (x 0) (errnoValue einval)
                else if (flags &&& ~~~clone3SupportedFlagsMask) != 0 then
                  st := s'.setReg (x 0) (errnoValue einval)
                else if exitSignal > 64 then
                  st := s'.setReg (x 0) (errnoValue einval)
                else if stackSize != 0 && (stack == 0 || stack + stackSize < stack) then
                  st := s'.setReg (x 0) (errnoValue einval)
                else if setTidSize > 0 then
                  st := s'.setReg (x 0) (errnoValue einval)
                else
                  let newId := nextTid
                  nextTid := nextTid + 1
                  let mem := s'.mem
                  let mem := if (flags &&& cloneParentSetTid) != 0 && parentTid != 0 then
                      mem.write32 parentTid newId.toUInt32
                    else mem
                  let mem := if (flags &&& (cloneChildSetTid ||| cloneChildClearTid)) != 0 && childTid != 0 then
                      mem.write32 childTid newId.toUInt32
                    else mem
                  let childSp :=
                    if stackSize != 0 then stack + stackSize
                    else if stack != 0 then stack else s'.sp
                  let childClear :=
                    if (flags &&& cloneChildClearTid) != 0 && childTid != 0 then some childTid else none
                  let childSignals : SignalState := { pending := 0, blocked := threadSignals.blocked }
                  let childTpidr :=
                    if (flags &&& cloneSetTls) != 0 then childTls else threadTpidrEl0
                  let isThread := (flags &&& cloneThread) != 0
                  if isThread then
                    let childCpu : State := (({ s' with mem := mem, sp := childSp }).setReg (x 0) 0)
                    let childThread : RunnerThread := {
                      cpu := childCpu
                      tid := newId
                      pid := t0.pid
                      clearTid := childClear
                      altStack := threadAlt
                      signals := childSignals
                      sigMeta := []
                      sigQueue := []
                      tpidrEl0 := childTpidr
                      tpidr2El0 := threadTpidr2
                      scxtnumEl0 := threadScxtnum
                      comm := t0.comm }
                    proc := { proc with mem := mem }
                    processes := propagateVm processes proc
                    threads := threads.push childThread
                    st := { (s'.setReg (x 0) newId) with mem := mem }
                  else
                    let childCpu : State := (({ s' with mem := mem, sp := childSp }).setReg (x 0) 0)
                    let childThread : RunnerThread := {
                      cpu := childCpu
                      tid := newId
                      pid := newId
                      clearTid := childClear
                      altStack := threadAlt
                      signals := childSignals
                      sigMeta := []
                      sigQueue := []
                      tpidrEl0 := childTpidr
                      tpidr2El0 := threadTpidr2
                      scxtnumEl0 := threadScxtnum
                      comm := t0.comm }
                    let sharesVm := (flags &&& cloneVm) != 0
                    let childVmId := if sharesVm then proc.vmId else newId
                    let childProc : RunnerProcess := {
                      proc with
                        pid := newId
                        parentPid := t0.pid
                        vmId := childVmId
                        mem := mem
                        groupPending := 0
                        groupMeta := []
                        groupQueue := []
                        itimers := defaultItimers
                        posixTimers := []
                        nextPosixTimerId := 1
                        exitCode := none }
                    proc := { proc with mem := mem }
                    processes := propagateVm processes proc
                    processes := processes.push childProc
                    threads := threads.push childThread
                    st := { (s'.setReg (x 0) newId) with mem := mem }
            else if nr == Linux.sysLandlockCreateRuleset then
              let attr := s'.getReg (x 0)
              let size := s'.getReg (x 1)
              let flags := s'.getReg (x 2)
              if flags == Linux.landlockCreateRulesetVersion then
                if attr == 0 && size == 0 then
                  st := s'.setReg (x 0) Linux.landlockAbiVersion
                else
                  st := s'.setReg (x 0) (errnoValue einval)
              else if flags == Linux.landlockCreateRulesetErrata then
                if attr == 0 && size == 0 then
                  st := s'.setReg (x 0) Linux.landlockErrataMask
                else
                  st := s'.setReg (x 0) (errnoValue einval)
              else if flags != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if attr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else if size < Linux.landlockRulesetAttrMinSize then
                st := s'.setReg (x 0) (errnoValue einval)
              else if size > Linux.landlockRulesetAttrMaxSize then
                st := s'.setReg (x 0) (errnoValue e2big)
              else
                let handledFs := s'.mem.read64 attr
                let handledNet := if size >= 16 then s'.mem.read64 (attr + 8) else 0
                if (handledFs &&& ~~~Linux.landlockAccessFsSupportedMask) != 0 ||
                    (handledNet &&& ~~~Linux.landlockAccessNetSupportedMask) != 0 then
                  st := s'.setReg (x 0) (errnoValue einval)
                else if handledFs == 0 && handledNet == 0 then
                  st := s'.setReg (x 0) (errnoValue enomsg)
                else
                  let limit := (rlimitGet proc.rlimits rlimitNofile).cur.toNat
                  match proc.fds.alloc limit (.ruleset nextRulesetId) false with
                  | none => st := s'.setReg (x 0) (errnoValue emfile)
                  | some (fd, fds') =>
                      landlockRulesets := landlockRulesets.push
                        (nextRulesetId, { handledFs := handledFs, handledNet := handledNet,
                                          rules := [], restricted := false })
                      nextRulesetId := nextRulesetId + 1
                      proc := { proc with fds := fds' }
                      st := s'.setReg (x 0) fd
            else if nr == Linux.sysLandlockAddRule then
              let rulesetFd := s'.getReg (x 0)
              let ruleType := s'.getReg (x 1)
              let ruleAttr := s'.getReg (x 2)
              let flags := s'.getReg (x 3)
              if flags != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if ruleType != Linux.landlockRulePathBeneath then
                st := s'.setReg (x 0) (errnoValue einval)
              else if ruleAttr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                match proc.fds.lookup rulesetFd with
                | none => st := s'.setReg (x 0) (errnoValue ebadf)
                | some entry =>
                    match entry.kind with
                    | .ruleset rsId =>
                        match landlockRulesetFind? landlockRulesets rsId with
                        | none => st := s'.setReg (x 0) (errnoValue ebadfd)
                        | some rs =>
                            let allowed := s'.mem.read64 ruleAttr
                            let parentFd := (s'.mem.read32 (ruleAttr + 8)).toUInt64
                            if allowed == 0 then
                              st := s'.setReg (x 0) (errnoValue enomsg)
                            else if (allowed &&& ~~~rs.handledFs) != 0 then
                              st := s'.setReg (x 0) (errnoValue einval)
                            else
                              match proc.fds.lookup parentFd with
                              | none => st := s'.setReg (x 0) (errnoValue ebadf)
                              | some pEntry =>
                                  match pEntry.kind with
                                  | .file fileId =>
                                      match openFileLookup? openFiles fileId with
                                      | none => st := s'.setReg (x 0) (errnoValue ebadf)
                                      | some desc =>
                                          landlockRulesets := landlockRulesetSet landlockRulesets
                                            rsId { rs with rules := rs.rules ++ [(desc.path, allowed)] }
                                          st := s'.setReg (x 0) 0
                                  | _ => st := s'.setReg (x 0) (errnoValue ebadfd)
                    | _ => st := s'.setReg (x 0) (errnoValue ebadfd)
            else if nr == Linux.sysLandlockRestrictSelf then
              let rulesetFd := s'.getReg (x 0)
              let flags := s'.getReg (x 1)
              if flags != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                match proc.fds.lookup rulesetFd with
                | none => st := s'.setReg (x 0) (errnoValue ebadf)
                | some entry =>
                    match entry.kind with
                    | .ruleset rsId =>
                        match landlockRulesetFind? landlockRulesets rsId with
                        | none => st := s'.setReg (x 0) (errnoValue ebadfd)
                        | some rs =>
                            if t0.noNewPrivs == 0 then
                              st := s'.setReg (x 0) (errnoValue eperm)
                            else
                              landlockRulesets := landlockRulesetSet landlockRulesets
                                rsId { rs with restricted := true }
                              proc := { proc with
                                landlockDomains := proc.landlockDomains + 1 }
                              st := s'.setReg (x 0) 0
                    | _ => st := s'.setReg (x 0) (errnoValue ebadfd)
            else if nr == Linux.sysIoUringSetup then
              let entries := s'.getReg (x 0)
              let params := s'.getReg (x 1)
              if entries == 0 || entries > Linux.ioUringMaxEntries then
                st := s'.setReg (x 0) (errnoValue einval)
              else if params == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let flags := (s'.mem.read32 (params + 8)).toUInt64
                if (flags &&& ~~~Linux.ioUringSetupSupportedFlagsMask) != 0 then
                  st := s'.setReg (x 0) (errnoValue einval)
                else
                  let reqCq := (s'.mem.read32 (params + 4)).toUInt64
                  let cqRaw :=
                    if (flags &&& Linux.ioUringSetupCqsize) != 0 then reqCq
                    else entries * 2
                  if cqRaw < entries || cqRaw > Linux.ioUringMaxEntries * 2 then
                    st := s'.setReg (x 0) (errnoValue einval)
                  else
                    let state : RunnerIoUring :=
                      { entries := entries.toNat, cqEntries := cqRaw.toNat,
                        flags := flags,
                        enabled := (flags &&& Linux.ioUringSetupDisabled) == 0 }
                    let limit := (rlimitGet proc.rlimits rlimitNofile).cur.toNat
                    match proc.fds.alloc limit (.ioUring nextIoUringId) false with
                    | none => st := s'.setReg (x 0) (errnoValue emfile)
                    | some (fd, fds') =>
                        let mem := s'.mem.write32 params entries.toUInt32
                        let mem := mem.write32 (params + 4) cqRaw.toUInt32
                        let mem := mem.write32 (params + 8) flags.toUInt32
                        let mem := mem.write32 (params + 20) Linux.ioUringFeatures.toUInt32
                        proc := { proc with fds := fds' }
                        ioUrings := ioUrings.push (nextIoUringId, state)
                        nextIoUringId := nextIoUringId + 1
                        st := { (s'.setReg (x 0) fd) with mem := mem }
            else if nr == Linux.sysIoUringEnter then
              let fd := s'.getReg (x 0)
              let toSubmit := s'.getReg (x 1)
              let minComplete := s'.getReg (x 2)
              let flags := s'.getReg (x 3)
              let sig := s'.getReg (x 4)
              let sigsz := s'.getReg (x 5)
              if (flags &&& ~~~Linux.ioUringEnterSupportedFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if sig != 0 && sigsz != 8 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                match proc.fds.lookup fd with
                | none => st := s'.setReg (x 0) (errnoValue ebadf)
                | some entry =>
                    match entry.kind with
                    | .ioUring ringId =>
                        match ioUringLookup? ioUrings ringId with
                        | none => st := s'.setReg (x 0) (errnoValue ebadf)
                        | some ring =>
                            if !ring.enabled then
                              st := s'.setReg (x 0) (errnoValue einval)
                            else if toSubmit > UInt64.ofNat ring.entries then
                              st := s'.setReg (x 0) (errnoValue einval)
                            else if minComplete > UInt64.ofNat ring.cqEntries then
                              st := s'.setReg (x 0) (errnoValue einval)
                            else
                              ioUrings := ioUringSet ioUrings ringId
                                { ring with submitCount := ring.submitCount + toSubmit.toNat }
                              st := s'.setReg (x 0) toSubmit
                    | _ => st := s'.setReg (x 0) (errnoValue ebadf)
            else if nr == Linux.sysIoUringRegister then
              let fd := s'.getReg (x 0)
              let opcode := s'.getReg (x 1)
              let arg := s'.getReg (x 2)
              let nrArgs := s'.getReg (x 3)
              match proc.fds.lookup fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some entry =>
                  match entry.kind with
                  | .ioUring ringId =>
                      match ioUringLookup? ioUrings ringId with
                      | none => st := s'.setReg (x 0) (errnoValue ebadf)
                      | some ring =>
                          if opcode == Linux.ioUringRegisterBuffers then
                            if nrArgs == 0 || nrArgs > Linux.ioUringMaxRegistered then
                              st := s'.setReg (x 0) (errnoValue einval)
                            else if arg == 0 then
                              st := s'.setReg (x 0) (errnoValue efault)
                            else
                              ioUrings := ioUringSet ioUrings ringId
                                { ring with registeredBuffers := nrArgs.toNat }
                              st := s'.setReg (x 0) 0
                          else if opcode == Linux.ioUringUnregisterBuffers then
                            if nrArgs != 0 then
                              st := s'.setReg (x 0) (errnoValue einval)
                            else
                              ioUrings := ioUringSet ioUrings ringId
                                { ring with registeredBuffers := 0 }
                              st := s'.setReg (x 0) 0
                          else if opcode == Linux.ioUringRegisterFiles then
                            if nrArgs == 0 || nrArgs > Linux.ioUringMaxRegistered then
                              st := s'.setReg (x 0) (errnoValue einval)
                            else if arg == 0 then
                              st := s'.setReg (x 0) (errnoValue efault)
                            else
                              ioUrings := ioUringSet ioUrings ringId
                                { ring with registeredFiles := nrArgs.toNat }
                              st := s'.setReg (x 0) 0
                          else if opcode == Linux.ioUringUnregisterFiles then
                            if nrArgs != 0 then
                              st := s'.setReg (x 0) (errnoValue einval)
                            else
                              ioUrings := ioUringSet ioUrings ringId
                                { ring with registeredFiles := 0 }
                              st := s'.setReg (x 0) 0
                          else if opcode == Linux.ioUringRegisterEventfd then
                            if nrArgs != 1 then
                              st := s'.setReg (x 0) (errnoValue einval)
                            else if arg == 0 then
                              st := s'.setReg (x 0) (errnoValue efault)
                            else
                              let efd := (s'.mem.read32 arg).toUInt64
                              match proc.fds.lookup efd with
                              | none => st := s'.setReg (x 0) (errnoValue ebadf)
                              | some efEntry =>
                                  match efEntry.kind with
                                  | .eventfd _ =>
                                      ioUrings := ioUringSet ioUrings ringId
                                        { ring with eventfdFd := efd }
                                      st := s'.setReg (x 0) 0
                                  | _ => st := s'.setReg (x 0) (errnoValue ebadf)
                          else if opcode == Linux.ioUringUnregisterEventfd then
                            if nrArgs != 0 then
                              st := s'.setReg (x 0) (errnoValue einval)
                            else
                              ioUrings := ioUringSet ioUrings ringId
                                { ring with eventfdFd := 0 }
                              st := s'.setReg (x 0) 0
                          else
                            st := s'.setReg (x 0) (errnoValue einval)
                  | _ => st := s'.setReg (x 0) (errnoValue ebadf)
            else if nr == Linux.sysOpenTree then
              let dirfd := s'.getReg (x 0)
              let pathPtr := s'.getReg (x 1)
              let flags := s'.getReg (x 2)
              if (flags &&& ~~~Linux.openTreeSupportedFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if pathPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                match readCStringMem s'.mem pathPtr with
                | none => st := s'.setReg (x 0) (errnoValue efault)
                | some raw =>
                    let srcRes : Except UInt64 String :=
                      if raw == "" then
                        if (flags &&& Linux.atEmptyPath) == 0 then .error Linux.enoent
                        else emptyPathFromFdR proc openFiles mounts dirfd
                      else
                        match resolvePathAtR proc openFiles mounts symlinks dirfd raw with
                        | .error e => .error e
                        | .ok resolved =>
                            if dirExistsR dirs resolved ||
                                pathExistsForDir fsFiles dirs symlinks resolved then
                              .ok resolved
                            else .error Linux.enoent
                    match srcRes with
                    | .error e => st := s'.setReg (x 0) (errnoValue e)
                    | .ok srcPath =>
                        let limit := (rlimitGet proc.rlimits rlimitNofile).cur.toNat
                        match proc.fds.alloc limit (.mount nextMountId)
                            ((flags &&& Linux.openTreeCloexec) != 0) with
                        | none => st := s'.setReg (x 0) (errnoValue emfile)
                        | some (fd, fds') =>
                            let m : RunnerMountState :=
                              { sourcePath := srcPath,
                                clone := (flags &&& Linux.openTreeClone) != 0 }
                            proc := { proc with fds := fds' }
                            mounts := mounts.push (nextMountId, m)
                            nextMountId := nextMountId + 1
                            st := s'.setReg (x 0) fd
            else if nr == Linux.sysFsopen then
              let fsNamePtr := s'.getReg (x 0)
              let flags := s'.getReg (x 1)
              if (flags &&& ~~~Linux.fsopenSupportedFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if fsNamePtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                match readCStringMem s'.mem fsNamePtr with
                | none => st := s'.setReg (x 0) (errnoValue efault)
                | some name =>
                    if name == "" then
                      st := s'.setReg (x 0) (errnoValue einval)
                    else
                      let limit := (rlimitGet proc.rlimits rlimitNofile).cur.toNat
                      match proc.fds.alloc limit (.fsContext nextFsContextId)
                          ((flags &&& Linux.fsopenCloexec) != 0) with
                      | none => st := s'.setReg (x 0) (errnoValue emfile)
                      | some (fd, fds') =>
                          let ctx : RunnerFsContext := { fsType := name }
                          proc := { proc with fds := fds' }
                          fsContexts := fsContexts.push (nextFsContextId, ctx)
                          nextFsContextId := nextFsContextId + 1
                          st := s'.setReg (x 0) fd
            else if nr == Linux.sysFsconfig then
              let fd := s'.getReg (x 0)
              let cmd := s'.getReg (x 1)
              let keyPtr := s'.getReg (x 2)
              let valuePtr := s'.getReg (x 3)
              let aux := s'.getReg (x 4)
              if cmd > Linux.fsconfigMaxCmd then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                match proc.fds.lookup fd with
                | none => st := s'.setReg (x 0) (errnoValue ebadf)
                | some entry =>
                    match entry.kind with
                    | .fsContext ctxId =>
                        match fsContextLookup? fsContexts ctxId with
                        | none => st := s'.setReg (x 0) (errnoValue ebadf)
                        | some ctx =>
                            let keyCheck : Except UInt64 Unit :=
                              if keyPtr == 0 then .error Linux.einval
                              else match readCStringMem s'.mem keyPtr with
                                | none => .error Linux.efault
                                | some k =>
                                    if k == "" then .error Linux.einval else .ok ()
                            if cmd == Linux.fsconfigSetFlag then
                              match keyCheck with
                              | .error e => st := s'.setReg (x 0) (errnoValue e)
                              | .ok _ =>
                                  if valuePtr != 0 || aux != 0 then
                                    st := s'.setReg (x 0) (errnoValue einval)
                                  else
                                    fsContexts := fsContextBumpOption fsContexts ctxId ctx
                                    st := s'.setReg (x 0) 0
                            else if cmd == Linux.fsconfigSetString ||
                                cmd == Linux.fsconfigSetPath ||
                                cmd == Linux.fsconfigSetPathEmpty then
                              match keyCheck with
                              | .error e => st := s'.setReg (x 0) (errnoValue e)
                              | .ok _ =>
                                  if valuePtr == 0 then
                                    st := s'.setReg (x 0) (errnoValue efault)
                                  else if aux != 0 && cmd != Linux.fsconfigSetPath &&
                                      cmd != Linux.fsconfigSetPathEmpty then
                                    st := s'.setReg (x 0) (errnoValue einval)
                                  else match readCStringMem s'.mem valuePtr with
                                    | none => st := s'.setReg (x 0) (errnoValue efault)
                                    | some _ =>
                                        fsContexts := fsContextBumpOption fsContexts ctxId ctx
                                        st := s'.setReg (x 0) 0
                            else if cmd == Linux.fsconfigSetBinary then
                              match keyCheck with
                              | .error e => st := s'.setReg (x 0) (errnoValue e)
                              | .ok _ =>
                                  if valuePtr == 0 then
                                    st := s'.setReg (x 0) (errnoValue efault)
                                  else if aux == 0 then
                                    st := s'.setReg (x 0) (errnoValue einval)
                                  else
                                    fsContexts := fsContextBumpOption fsContexts ctxId ctx
                                    st := s'.setReg (x 0) 0
                            else if cmd == Linux.fsconfigSetFd then
                              match keyCheck with
                              | .error e => st := s'.setReg (x 0) (errnoValue e)
                              | .ok _ =>
                                  if valuePtr != 0 then
                                    st := s'.setReg (x 0) (errnoValue einval)
                                  else if !proc.fds.has aux then
                                    st := s'.setReg (x 0) (errnoValue ebadf)
                                  else
                                    fsContexts := fsContextBumpOption fsContexts ctxId ctx
                                    st := s'.setReg (x 0) 0
                            else
                              if keyPtr != 0 || valuePtr != 0 || aux != 0 then
                                st := s'.setReg (x 0) (errnoValue einval)
                              else if cmd == Linux.fsconfigCmdCreate ||
                                  cmd == Linux.fsconfigCmdCreateExcl then
                                fsContexts := fsContextSet fsContexts ctxId
                                  { ctx with created := true }
                                st := s'.setReg (x 0) 0
                              else
                                fsContexts := fsContextSet fsContexts ctxId
                                  { ctx with reconfigured := true }
                                st := s'.setReg (x 0) 0
                    | _ => st := s'.setReg (x 0) (errnoValue ebadf)
            else if nr == Linux.sysFsmount then
              let fd := s'.getReg (x 0)
              let flags := s'.getReg (x 1)
              let msFlags := s'.getReg (x 2)
              if (flags &&& ~~~Linux.fsmountSupportedFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if !mountAttrValidR msFlags then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                match proc.fds.lookup fd with
                | none => st := s'.setReg (x 0) (errnoValue ebadf)
                | some entry =>
                    match entry.kind with
                    | .fsContext ctxId =>
                        match fsContextLookup? fsContexts ctxId with
                        | none => st := s'.setReg (x 0) (errnoValue ebadf)
                        | some ctx =>
                            if !ctx.created then
                              st := s'.setReg (x 0) (errnoValue einval)
                            else
                              let limit := (rlimitGet proc.rlimits rlimitNofile).cur.toNat
                              match proc.fds.alloc limit (.mount nextMountId)
                                  ((flags &&& Linux.fsmountCloexec) != 0) with
                              | none => st := s'.setReg (x 0) (errnoValue emfile)
                              | some (mfd, fds') =>
                                  let m : RunnerMountState :=
                                    { fsType := ctx.fsType, mountAttr := msFlags,
                                      contextId := ctxId }
                                  proc := { proc with fds := fds' }
                                  mounts := mounts.push (nextMountId, m)
                                  nextMountId := nextMountId + 1
                                  st := s'.setReg (x 0) mfd
                    | _ => st := s'.setReg (x 0) (errnoValue ebadf)
            else if nr == Linux.sysFspick then
              let dirfd := s'.getReg (x 0)
              let pathPtr := s'.getReg (x 1)
              let flags := s'.getReg (x 2)
              if (flags &&& ~~~Linux.fspickSupportedFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if pathPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                match readCStringMem s'.mem pathPtr with
                | none => st := s'.setReg (x 0) (errnoValue efault)
                | some raw =>
                    let pathRes : Except UInt64 String :=
                      if raw == "" then
                        if (flags &&& Linux.fspickEmptyPath) == 0 then .error Linux.enoent
                        else emptyPathFromFdR proc openFiles mounts dirfd
                      else
                        match resolvePathAtR proc openFiles mounts symlinks dirfd raw with
                        | .error e => .error e
                        | .ok resolved =>
                            if dirExistsR dirs resolved then .ok resolved
                            else if pathExistsForDir fsFiles dirs symlinks resolved then
                              .error Linux.enotdir
                            else .error Linux.enoent
                    match pathRes with
                    | .error e => st := s'.setReg (x 0) (errnoValue e)
                    | .ok pickedPath =>
                        let limit := (rlimitGet proc.rlimits rlimitNofile).cur.toNat
                        match proc.fds.alloc limit (.fsContext nextFsContextId)
                            ((flags &&& Linux.fspickCloexec) != 0) with
                        | none => st := s'.setReg (x 0) (errnoValue emfile)
                        | some (fd, fds') =>
                            let ctx : RunnerFsContext := { pickedPath := pickedPath }
                            proc := { proc with fds := fds' }
                            fsContexts := fsContexts.push (nextFsContextId, ctx)
                            nextFsContextId := nextFsContextId + 1
                            st := s'.setReg (x 0) fd
            else if nr == Linux.sysMoveMount then
              let fromDfd := s'.getReg (x 0)
              let fromPathPtr := s'.getReg (x 1)
              let toDfd := s'.getReg (x 2)
              let toPathPtr := s'.getReg (x 3)
              let flags := s'.getReg (x 4)
              if (flags &&& ~~~Linux.moveMountSupportedFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if fromPathPtr == 0 || toPathPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                match readCStringMem s'.mem fromPathPtr, readCStringMem s'.mem toPathPtr with
                | none, _ => st := s'.setReg (x 0) (errnoValue efault)
                | _, none => st := s'.setReg (x 0) (errnoValue efault)
                | some fromRaw, some toRaw =>
                    let srcRes : Except UInt64 (UInt64 × RunnerMountState) :=
                      if fromRaw == "" then
                        if (flags &&& Linux.moveMountFEmptyPath) == 0 then
                          .error Linux.enoent
                        else match proc.fds.lookup fromDfd with
                          | none => .error Linux.ebadf
                          | some entry =>
                              match entry.kind with
                              | .mount mid =>
                                  match mountLookup? mounts mid with
                                  | some m => .ok (mid, m)
                                  | none => .error Linux.ebadf
                              | _ => .error Linux.einval
                      else
                        match resolvePathAtR proc openFiles mounts symlinks fromDfd fromRaw with
                        | .error e => .error e
                        | .ok fromPath =>
                            match mountFindAttached? mounts fromPath with
                            | some e => .ok e
                            | none => .error Linux.einval
                    match srcRes with
                    | .error e => st := s'.setReg (x 0) (errnoValue e)
                    | .ok (srcId, srcMount) =>
                        let dstRes : Except UInt64 String :=
                          if toRaw == "" then
                            if (flags &&& Linux.moveMountTEmptyPath) == 0 then
                              .error Linux.enoent
                            else match proc.fds.lookup toDfd with
                              | none => .error Linux.ebadf
                              | some entry =>
                                  match entry.kind with
                                  | .file fileId =>
                                      match openFileLookup? openFiles fileId with
                                      | none => .error Linux.ebadf
                                      | some desc =>
                                          if desc.path != "" then .ok desc.path
                                          else .error Linux.enoent
                                  | .mount mid =>
                                      match mountLookup? mounts mid with
                                      | none => .error Linux.ebadf
                                      | some m =>
                                          if m.attachedPath != "" then .ok m.attachedPath
                                          else if m.sourcePath != "" then .ok m.sourcePath
                                          else .error Linux.enoent
                                  | _ => .error Linux.einval
                          else
                            match resolvePathAtR proc openFiles mounts symlinks toDfd toRaw with
                            | .error e => .error e
                            | .ok dst =>
                                if dirExistsR dirs dst then .ok dst
                                else if pathExistsForDir fsFiles dirs symlinks dst then
                                  .error Linux.enotdir
                                else .error Linux.enoent
                        match dstRes with
                        | .error e => st := s'.setReg (x 0) (errnoValue e)
                        | .ok dstPath =>
                            mounts := mountSet mounts srcId
                              { srcMount with attached := true, attachedPath := dstPath }
                            st := s'.setReg (x 0) 0
            else if nr == Linux.sysMountSetattr then
              let dirfd := s'.getReg (x 0)
              let pathPtr := s'.getReg (x 1)
              let flags := s'.getReg (x 2)
              let uattr := s'.getReg (x 3)
              let usize := s'.getReg (x 4)
              if (flags &&& ~~~Linux.mountSetattrSupportedFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if usize < Linux.mountSetattrSizeVer0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if uattr == 0 || pathPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let mem := s'.mem
                let attrSet := mem.read64 uattr
                let attrClr := mem.read64 (uattr + 8)
                let propagation := mem.read64 (uattr + 16)
                let usernsFd := mem.read64 (uattr + 24)
                if (attrSet &&& attrClr) != 0 then
                  st := s'.setReg (x 0) (errnoValue einval)
                else if !mountAttrValidR attrSet || !mountAttrValidR attrClr then
                  st := s'.setReg (x 0) (errnoValue einval)
                else if !mountPropagationValidR propagation || usernsFd != 0 then
                  st := s'.setReg (x 0) (errnoValue einval)
                else
                  match readCStringMem s'.mem pathPtr with
                  | none => st := s'.setReg (x 0) (errnoValue efault)
                  | some raw =>
                      let targetRes : Except UInt64 (UInt64 × RunnerMountState) :=
                        if raw == "" then
                          if (flags &&& Linux.atEmptyPath) == 0 then .error Linux.enoent
                          else if dirfd == Linux.atFdcwd then .error Linux.eacces
                          else match proc.fds.lookup dirfd with
                            | none => .error Linux.ebadf
                            | some entry =>
                                match entry.kind with
                                | .mount mid =>
                                    match mountLookup? mounts mid with
                                    | some m => .ok (mid, m)
                                    | none => .error Linux.ebadf
                                | _ => .error Linux.einval
                        else
                          match resolvePathAtR proc openFiles mounts symlinks dirfd raw with
                          | .error e => .error e
                          | .ok resolved =>
                              match mountFindAttached? mounts resolved with
                              | some e => .ok e
                              | none => .error Linux.einval
                      match targetRes with
                      | .error e => st := s'.setReg (x 0) (errnoValue e)
                      | .ok (mid, old) =>
                          let newAttr := (old.mountAttr &&& ~~~attrClr) ||| attrSet
                          let newProp := if propagation != 0 then propagation else old.propagation
                          mounts := mountSet mounts mid
                            { old with mountAttr := newAttr, propagation := newProp }
                          st := s'.setReg (x 0) 0
            else if nr == Linux.sysFutexWake then
              let addr := s'.getReg (x 0)
              let nrWake := s'.getReg (x 1)
              let flags := s'.getReg (x 2)
              if !futex2FlagsValidR flags then
                st := s'.setReg (x 0) (errnoValue einval)
              else if addr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let (threads1, woken) :=
                  wakeFutexWaiters threads addr 0xFFFFFFFF nrWake.toNat
                threads := threads1
                st := s'.setReg (x 0) (UInt64.ofNat woken)
            else if nr == Linux.sysFutexWait then
              let addr := s'.getReg (x 0)
              let val := s'.getReg (x 1)
              let mask := s'.getReg (x 2)
              let flags := s'.getReg (x 3)
              let timeout := s'.getReg (x 4)
              let clockid := s'.getReg (x 5)
              if !futex2FlagsValidR flags then
                st := s'.setReg (x 0) (errnoValue einval)
              else if mask == 0 || mask > 0xFFFFFFFF then
                st := s'.setReg (x 0) (errnoValue einval)
              else if clockid != Linux.clockRealtime &&
                  clockid != Linux.clockMonotonic then
                st := s'.setReg (x 0) (errnoValue einval)
              else if addr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let timeoutValid :=
                  if timeout == 0 then true
                  else s'.mem.read64 (timeout + 8) < 1000000000
                if !timeoutValid then
                  st := s'.setReg (x 0) (errnoValue einval)
                else
                  let cur := (s'.mem.read32 addr).toUInt64
                  if (cur &&& mask) != (val &&& mask) then
                    st := s'.setReg (x 0) (errnoValue eagain)
                  else
                    let zeroTimeout :=
                      timeout != 0 && s'.mem.read64 timeout == 0 &&
                        s'.mem.read64 (timeout + 8) == 0
                    if zeroTimeout then
                      st := s'.setReg (x 0) (errnoValue etimedout)
                    else
                      waitOn := some (addr, mask)
                      threadRestartPc := some (s'.pc - 4)
                      st := s'
            else if nr == Linux.sysFutexRequeue then
              let waiters := s'.getReg (x 0)
              let flags := s'.getReg (x 1)
              let nrWake := s'.getReg (x 2)
              let nrRequeue := s'.getReg (x 3)
              if flags != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if waiters == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let srcBase := waiters
                let dstBase := waiters + UInt64.ofNat Linux.futexWaitvSize
                let srcMeta := s'.mem.read64 (srcBase + 16)
                let dstMeta := s'.mem.read64 (dstBase + 16)
                let srcFlags := srcMeta &&& 0xFFFFFFFF
                let dstFlags := dstMeta &&& 0xFFFFFFFF
                let srcReserved := srcMeta >>> 32
                let dstReserved := dstMeta >>> 32
                if !futex2FlagsValidR srcFlags || !futex2FlagsValidR dstFlags ||
                    srcReserved != 0 || dstReserved != 0 then
                  st := s'.setReg (x 0) (errnoValue einval)
                else
                  let srcAddr := s'.mem.read64 (srcBase + 8)
                  let dstAddr := s'.mem.read64 (dstBase + 8)
                  if srcAddr == 0 || dstAddr == 0 then
                    st := s'.setReg (x 0) (errnoValue efault)
                  else
                    let (threads1, total) := futexRequeueThreads threads
                      srcAddr dstAddr nrWake.toNat nrRequeue.toNat
                    threads := threads1
                    st := s'.setReg (x 0) (UInt64.ofNat total)
            else if nr == Linux.sysStatmount then
              let req := s'.getReg (x 0)
              let buf := s'.getReg (x 1)
              let bufsize := s'.getReg (x 2)
              let flags := s'.getReg (x 3)
              if flags != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if req == 0 || buf == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let reqSize := (s'.mem.read32 req).toUInt64
                let spare := (s'.mem.read32 (req + 4)).toUInt64
                if reqSize < Linux.mntIdReqSizeVer0 then
                  st := s'.setReg (x 0) (errnoValue einval)
                else if spare != 0 then
                  st := s'.setReg (x 0) (errnoValue einval)
                else
                  let reqMntId := s'.mem.read64 (req + 8)
                  let reqMask := s'.mem.read64 (req + 16)
                  if (reqMask &&& ~~~Linux.statmountSupportedMask) != 0 then
                    st := s'.setReg (x 0) (errnoValue einval)
                  else
                    let mid := if reqMntId == Linux.lsmtRoot then 1 else reqMntId
                    match mountLookup? mounts mid with
                    | none => st := s'.setReg (x 0) (errnoValue enoent)
                    | some m =>
                        let rootStr := if m.sourcePath != "" then m.sourcePath else "/"
                        let pointStr := if m.attachedPath != "" then m.attachedPath else "/"
                        let fsBytes :=
                          if (reqMask &&& Linux.statmountFsType) != 0 then
                            m.fsType.toUTF8.toList ++ [0]
                          else []
                        let rootBytes :=
                          if (reqMask &&& Linux.statmountMntRoot) != 0 then
                            rootStr.toUTF8.toList ++ [0]
                          else []
                        let pointBytes :=
                          if (reqMask &&& Linux.statmountMntPoint) != 0 then
                            pointStr.toUTF8.toList ++ [0]
                          else []
                        let fsOff := 0
                        let rootOff := fsBytes.length
                        let pointOff := fsBytes.length + rootBytes.length
                        let blob := fsBytes ++ rootBytes ++ pointBytes
                        let total := UInt64.ofNat (Linux.statmountStructSize + blob.length)
                        if bufsize < total then
                          st := s'.setReg (x 0) (errnoValue eoverflow)
                        else
                          let mut mem := s'.mem
                          for i in [: (Linux.statmountStructSize / 8)] do
                            mem := mem.write64 (buf + UInt64.ofNat (i * 8)) 0
                          mem := mem.write32 buf total.toUInt32
                          mem := mem.write64 (buf + 8) reqMask
                          if (reqMask &&& Linux.statmountSbBasic) != 0 then
                            mem := mem.write32 (buf + 16) 0
                            mem := mem.write32 (buf + 20) 1
                            mem := mem.write64 (buf + 24) 0x01021994
                            let sbFlags : UInt32 :=
                              if (m.mountAttr &&& Linux.mountAttrRdonly) != 0 then 1 else 0
                            mem := mem.write32 (buf + 32) sbFlags
                          if (reqMask &&& Linux.statmountMntBasic) != 0 then
                            mem := mem.write64 (buf + 40) mid
                            mem := mem.write64 (buf + 48) 0
                            mem := mem.write32 (buf + 56) mid.toUInt32
                            mem := mem.write32 (buf + 60) 0
                            mem := mem.write64 (buf + 64) m.mountAttr
                            mem := mem.write64 (buf + 72) m.propagation
                            mem := mem.write64 (buf + 80) 0
                            mem := mem.write64 (buf + 88) 0
                          if (reqMask &&& Linux.statmountPropagateFrom) != 0 then
                            mem := mem.write64 (buf + 96) 0
                          if (reqMask &&& Linux.statmountMntRoot) != 0 then
                            mem := mem.write32 (buf + UInt64.ofNat Linux.statmountMntRootOffset)
                              (UInt64.ofNat rootOff).toUInt32
                          if (reqMask &&& Linux.statmountMntPoint) != 0 then
                            mem := mem.write32 (buf + UInt64.ofNat Linux.statmountMntPointOffset)
                              (UInt64.ofNat pointOff).toUInt32
                          if (reqMask &&& Linux.statmountFsType) != 0 then
                            mem := mem.write32 (buf + UInt64.ofNat Linux.statmountFsTypeOffset)
                              (UInt64.ofNat fsOff).toUInt32
                          mem := writeBytesAtMem mem
                            (buf + UInt64.ofNat Linux.statmountStrOffset) blob
                          st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysListmount then
              let req := s'.getReg (x 0)
              let idsPtr := s'.getReg (x 1)
              let nrMntIds := s'.getReg (x 2)
              let flags := s'.getReg (x 3)
              if (flags &&& ~~~Linux.listmountReverse) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if req == 0 || idsPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let reqSize := (s'.mem.read32 req).toUInt64
                let spare := (s'.mem.read32 (req + 4)).toUInt64
                if reqSize < Linux.mntIdReqSizeVer0 then
                  st := s'.setReg (x 0) (errnoValue einval)
                else if spare != 0 then
                  st := s'.setReg (x 0) (errnoValue einval)
                else
                  let reqMntId := s'.mem.read64 (req + 8)
                  let lastId := s'.mem.read64 (req + 16)
                  let validParent :=
                    reqMntId == Linux.lsmtRoot || reqMntId == 0 ||
                      (mountLookup? mounts reqMntId).isSome
                  if !validParent then
                    st := s'.setReg (x 0) (errnoValue enoent)
                  else
                    let allIds :=
                      if reqMntId == Linux.lsmtRoot || reqMntId == 0 then
                        mounts.toList.map (·.1)
                      else []
                    let reverse := (flags &&& Linux.listmountReverse) != 0
                    let ordered := if reverse then allIds.reverse else allIds
                    let filtered :=
                      if lastId == 0 then ordered
                      else if reverse then ordered.filter (fun id => id < lastId)
                      else ordered.filter (fun id => id > lastId)
                    let n := min filtered.length nrMntIds.toNat
                    let chosen := filtered.take n
                    let mut mem := s'.mem
                    for i in [:chosen.length] do
                      mem := mem.write64 (idsPtr + UInt64.ofNat (i * 8)) chosen[i]!
                    st := { (s'.setReg (x 0) (UInt64.ofNat chosen.length)) with mem := mem }
            else if nr == Linux.sysLsmListModules then
              let idsPtr := s'.getReg (x 0)
              let sizePtr := s'.getReg (x 1)
              let flags := s'.getReg (x 2)
              if flags != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if sizePtr == 0 || idsPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let reqSize := s'.mem.read64 sizePtr
                if reqSize < UInt64.ofNat Linux.lsmListModulesSize then
                  let mem := s'.mem.write64 sizePtr
                    (UInt64.ofNat Linux.lsmListModulesSize)
                  st := { (s'.setReg (x 0) (errnoValue erange)) with mem := mem }
                else
                  let mem := (s'.mem.write64 idsPtr Linux.lsmIdCapability)
                  let mem := mem.write64 (idsPtr + 8) Linux.lsmIdLandlock
                  let mem := mem.write64 sizePtr
                    (UInt64.ofNat Linux.lsmListModulesSize)
                  st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysLsmGetSelfAttr then
              let attr := s'.getReg (x 0)
              let ctxPtr := s'.getReg (x 1)
              let sizePtr := s'.getReg (x 2)
              let flags := s'.getReg (x 3)
              if (flags &&& ~~~Linux.lsmFlagSingle) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if attr < Linux.lsmAttrMin || attr > Linux.lsmAttrMax then
                st := s'.setReg (x 0) (errnoValue einval)
              else if sizePtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let single := (flags &&& Linux.lsmFlagSingle) != 0
                let total : Nat :=
                  if attr != Linux.lsmAttrCurrent then 0
                  else if single then Linux.lsmCtxEntrySize
                  else Linux.lsmCtxEntrySize * 2
                let reqSize := s'.mem.read64 sizePtr
                if reqSize < UInt64.ofNat total then
                  let mem := s'.mem.write64 sizePtr (UInt64.ofNat total)
                  st := { (s'.setReg (x 0) (errnoValue erange)) with mem := mem }
                else if ctxPtr == 0 then
                  st := s'.setReg (x 0) (errnoValue efault)
                else
                  let capCtx := "capability".toUTF8.toList ++ [0]
                  let llCtx := "landlock".toUTF8.toList ++ [0]
                  let mem' :=
                    if attr != Linux.lsmAttrCurrent then s'.mem
                    else
                      let m1 := lsmWriteCtxR s'.mem ctxPtr Linux.lsmIdCapability capCtx
                      if single then m1
                      else lsmWriteCtxR m1
                        (ctxPtr + UInt64.ofNat Linux.lsmCtxEntrySize)
                        Linux.lsmIdLandlock llCtx
                  let mem'' := mem'.write64 sizePtr (UInt64.ofNat total)
                  st := { (s'.setReg (x 0) 0) with mem := mem'' }
            else if nr == Linux.sysLsmSetSelfAttr then
              let attr := s'.getReg (x 0)
              let ctxPtr := s'.getReg (x 1)
              let size := s'.getReg (x 2)
              let flags := s'.getReg (x 3)
              if flags != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if attr < Linux.lsmAttrMin || attr > Linux.lsmAttrMax then
                st := s'.setReg (x 0) (errnoValue einval)
              else if ctxPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else if size < UInt64.ofNat Linux.lsmCtxHeaderSize then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let mem := s'.mem
                let id := mem.read64 ctxPtr
                let cflags := mem.read64 (ctxPtr + 8)
                let len := mem.read64 (ctxPtr + 16)
                let ctxLen := mem.read64 (ctxPtr + 24)
                if cflags != 0 then
                  st := s'.setReg (x 0) (errnoValue einval)
                else if id != Linux.lsmIdCapability && id != Linux.lsmIdLandlock then
                  st := s'.setReg (x 0) (errnoValue einval)
                else if len < UInt64.ofNat Linux.lsmCtxHeaderSize || len > size then
                  st := s'.setReg (x 0) (errnoValue einval)
                else if ctxLen > len - UInt64.ofNat Linux.lsmCtxHeaderSize then
                  st := s'.setReg (x 0) (errnoValue einval)
                else if ctxLen > 4096 then
                  st := s'.setReg (x 0) (errnoValue einval)
                else
                  proc := { proc with lsmAttrSet := attr, lsmCtxId := id,
                                        lsmCtxLen := ctxLen }
                  st := s'.setReg (x 0) 0
            else if nr == Linux.sysProcessMrelease then
              let pidfd := s'.getReg (x 0)
              let flags := s'.getReg (x 1)
              if flags != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                match proc.fds.lookup pidfd with
                | none => st := s'.setReg (x 0) (errnoValue ebadf)
                | some entry =>
                    match entry.kind with
                    | .pidfd targetPid =>
                        match findProcess? processes targetPid with
                        | none => st := s'.setReg (x 0) (errnoValue esrch)
                        | some target =>
                            if target.exitCode.isNone then
                              st := s'.setReg (x 0) (errnoValue einval)
                            else
                              processes := updateProcess processes
                                { target with memReleased := true }
                              st := s'.setReg (x 0) 0
                    | _ => st := s'.setReg (x 0) (errnoValue ebadf)
            else if nr == Linux.sysSetMempolicyHomeNode then
              let start := s'.getReg (x 0)
              let len := s'.getReg (x 1)
              let homeNode := s'.getReg (x 2)
              let flags := s'.getReg (x 3)
              if flags != 0 || (start &&& 0xFFF) != 0 || len == 0 ||
                  homeNode >= Linux.mempolicyMaxNode then
                st := s'.setReg (x 0) (errnoValue einval)
              else if start + len < start then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                proc := { proc with mempolicyStart := start,
                                      mempolicyLen := len,
                                      mempolicyHomeNode := homeNode }
                st := s'.setReg (x 0) 0
            else if nr == Linux.sysCachestat then
              let fd := s'.getReg (x 0)
              let rangePtr := s'.getReg (x 1)
              let statPtr := s'.getReg (x 2)
              let flags := s'.getReg (x 3)
              if flags != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if rangePtr == 0 || statPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                match proc.fds.lookup fd with
                | none => st := s'.setReg (x 0) (errnoValue ebadf)
                | some entry =>
                    match entry.kind with
                    | .file fileId =>
                        match openFileLookup? openFiles fileId with
                        | none => st := s'.setReg (x 0) (errnoValue ebadf)
                        | some desc =>
                            let off := s'.mem.read64 rangePtr
                            let len := s'.mem.read64 (rangePtr + 8)
                            if (off &&& 0xFFF) != 0 || len == 0 then
                              st := s'.setReg (x 0) (errnoValue einval)
                            else if off + len < off then
                              st := s'.setReg (x 0) (errnoValue einval)
                            else
                              match fsFind? fsFiles desc.path with
                              | none => st := s'.setReg (x 0) (errnoValue ebadf)
                              | some content =>
                                  let fileLen := UInt64.ofNat content.size
                                  let avail := if fileLen > off then fileLen - off else 0
                                  let rangePages := len / Linux.cachestatPageSize +
                                    (if len % Linux.cachestatPageSize == 0 then 0 else 1)
                                  let filePages := avail / Linux.cachestatPageSize +
                                    (if avail % Linux.cachestatPageSize == 0 then 0 else 1)
                                  let nrCache :=
                                    if rangePages < filePages then rangePages else filePages
                                  let mem := s'.mem.write64 statPtr nrCache
                                  let mem := mem.write64 (statPtr + 8) 0
                                  let mem := mem.write64 (statPtr + 16) 0
                                  let mem := mem.write64 (statPtr + 24) 0
                                  let mem := mem.write64 (statPtr + 32) 0
                                  st := { (s'.setReg (x 0) 0) with mem := mem }
                    | _ => st := s'.setReg (x 0) (errnoValue ebadf)
            else if nr == Linux.sysMapShadowStack then
              let addr := s'.getReg (x 0)
              let size := s'.getReg (x 1)
              let flags := s'.getReg (x 2)
              if (flags &&& ~~~Linux.shadowStackSupportedFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if size == 0 || (size &&& 0xFFF) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if addr != 0 && (addr &&& 0xFFF) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let base :=
                  if addr != 0 then addr
                  else (proc.mmapNext + 4095) &&& ~~~(4095 : UInt64)
                if base + size < base then
                  st := s'.setReg (x 0) (errnoValue enomem)
                else
                  let next := if base + size > proc.mmapNext then base + size else proc.mmapNext
                  proc := { proc with mmapNext := next }
                  st := s'.setReg (x 0) base
            else if nr == Linux.sysIoprioSet then
              let which := s'.getReg (x 0)
              let who := s'.getReg (x 1)
              let ioprio := s'.getReg (x 2)
              if which != Linux.ioprioWhoProcess &&
                  which != Linux.ioprioWhoPgrp && which != Linux.ioprioWhoUser then
                st := s'.setReg (x 0) (errnoValue einval)
              else if !ioprioValidR ioprio then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let matchPred (q : RunnerProcess) : Bool :=
                  if which == Linux.ioprioWhoProcess then
                    q.pid == (if who == 0 then t0.pid else who)
                  else if which == Linux.ioprioWhoPgrp then
                    q.pgid == (if who == 0 then proc.pgid else who)
                  else q.uid == (if who == 0 then proc.uid else who)
                let mut found := false
                for i in [:processes.size] do
                  if matchPred processes[i]! then found := true
                if !found then
                  st := s'.setReg (x 0) (errnoValue esrch)
                else
                  for i in [:processes.size] do
                    let q := processes[i]!
                    if matchPred q then
                      if q.pid == t0.pid then
                        proc := { proc with ioPriority := ioprio }
                      else
                        processes := processes.set! i { q with ioPriority := ioprio }
                  st := s'.setReg (x 0) 0
            else if nr == Linux.sysIoprioGet then
              let which := s'.getReg (x 0)
              let who := s'.getReg (x 1)
              if which != Linux.ioprioWhoProcess &&
                  which != Linux.ioprioWhoPgrp && which != Linux.ioprioWhoUser then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let matchPred (q : RunnerProcess) : Bool :=
                  if which == Linux.ioprioWhoProcess then
                    q.pid == (if who == 0 then t0.pid else who)
                  else if which == Linux.ioprioWhoPgrp then
                    q.pgid == (if who == 0 then proc.pgid else who)
                  else q.uid == (if who == 0 then proc.uid else who)
                let mut found := false
                let mut best : UInt64 := 0
                for i in [:processes.size] do
                  let q := processes[i]!
                  if matchPred q then
                    if !found || ioprioBetterR q.ioPriority best then
                      best := q.ioPriority
                    found := true
                if !found then
                  st := s'.setReg (x 0) (errnoValue esrch)
                else
                  st := s'.setReg (x 0) best
            else if nr == Linux.sysCapget then
              let hdrp := s'.getReg (x 0)
              let datap := s'.getReg (x 1)
              if hdrp == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let mem := s'.mem
                let version := (mem.read32 hdrp).toUInt64
                match capWordsForVersionR version with
                | none =>
                    let mem' := mem.write32 hdrp Linux.capVersion3.toUInt32
                    st := { (s'.setReg (x 0) (errnoValue einval)) with mem := mem' }
                | some words =>
                    if datap == 0 then
                      st := s'.setReg (x 0) (errnoValue efault)
                    else
                      let hdrPid := (mem.read32 (hdrp + 4)).toUInt64
                      if hdrPid > 0x7FFFFFFF then
                        st := s'.setReg (x 0) (errnoValue einval)
                      else
                        let targetPid := if hdrPid == 0 then t0.pid else hdrPid
                        match findProcess? processes targetPid with
                        | none => st := s'.setReg (x 0) (errnoValue esrch)
                        | some target0 =>
                            let target :=
                              if targetPid == t0.pid then proc else target0
                            let mem' := capWriteSetR mem datap target.capEffective
                              target.capPermitted target.capInheritable words
                            st := { (s'.setReg (x 0) 0) with mem := mem' }
            else if nr == Linux.sysCapset then
              let hdrp := s'.getReg (x 0)
              let datap := s'.getReg (x 1)
              if hdrp == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let mem := s'.mem
                let version := (mem.read32 hdrp).toUInt64
                match capWordsForVersionR version with
                | none =>
                    let mem' := mem.write32 hdrp Linux.capVersion3.toUInt32
                    st := { (s'.setReg (x 0) (errnoValue einval)) with mem := mem' }
                | some words =>
                    if datap == 0 then
                      st := s'.setReg (x 0) (errnoValue efault)
                    else
                      let hdrPid := (mem.read32 (hdrp + 4)).toUInt64
                      if hdrPid != 0 && hdrPid != t0.tid && hdrPid != t0.pid then
                        st := s'.setReg (x 0) (errnoValue eperm)
                      else
                        let (eff, perm, inh) := capReadSetR mem datap words
                        if (eff ||| perm ||| inh) &&& ~~~Linux.capabilityFullMask != 0 then
                          st := s'.setReg (x 0) (errnoValue einval)
                        else if (eff &&& ~~~perm) != 0 then
                          st := s'.setReg (x 0) (errnoValue eperm)
                        else if (perm &&& ~~~proc.capPermitted) != 0 then
                          st := s'.setReg (x 0) (errnoValue eperm)
                        else if (inh &&& ~~~(proc.capInheritable ||| proc.capPermitted)) != 0 then
                          st := s'.setReg (x 0) (errnoValue eperm)
                        else
                          proc := { proc with capEffective := eff,
                                               capPermitted := perm,
                                               capInheritable := inh }
                          st := s'.setReg (x 0) 0
            else if nr == Linux.sysPersonality then
              let persona := s'.getReg (x 0)
              if persona == Linux.personalityGet then
                st := s'.setReg (x 0) proc.personality
              else if (persona &&& ~~~Linux.personalitySupportedMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let old := proc.personality
                proc := { proc with personality := persona }
                st := s'.setReg (x 0) old
            else if nr == Linux.sysVhangup then
              if proc.euid != 0 then
                st := s'.setReg (x 0) (errnoValue eperm)
              else
                st := s'.setReg (x 0) 0
            else if nr == Linux.sysUnshare then
              let flags := s'.getReg (x 0)
              if (flags &&& ~~~Linux.unshareSupportedNsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                proc := { proc with nsMask := proc.nsMask ||| flags }
                st := s'.setReg (x 0) 0
            else if nr == Linux.sysReboot then
              let magic1 := s'.getReg (x 0)
              let magic2 := s'.getReg (x 1)
              let cmd := s'.getReg (x 2)
              if proc.euid != 0 then
                st := s'.setReg (x 0) (errnoValue eperm)
              else if magic1 != Linux.rebootMagic1 || !rebootMagic2ValidR magic2 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if !rebootCommandValidR cmd then
                st := s'.setReg (x 0) (errnoValue einval)
              else if cmd == Linux.rebootCmdCadOff then
                cadEnabled := false
                st := s'.setReg (x 0) 0
              else if cmd == Linux.rebootCmdCadOn then
                cadEnabled := true
                st := s'.setReg (x 0) 0
              else
                rebootCmd := cmd
                st := s'.setReg (x 0) 0
            else if nr == Linux.sysSeccomp then
              let op := s'.getReg (x 0)
              let flags := s'.getReg (x 1)
              let args := s'.getReg (x 2)
              if op == Linux.seccompSetModeStrict then
                if flags != 0 || args != 0 then
                  st := s'.setReg (x 0) (errnoValue einval)
                else if proc.seccompMode != 0 then
                  st := s'.setReg (x 0) (errnoValue einval)
                else
                  proc := { proc with seccompMode := 1, seccompFlags := 0 }
                  st := s'.setReg (x 0) 0
              else if op == Linux.seccompSetModeFilter then
                if (flags &&& ~~~Linux.seccompFilterFlagsMask) != 0 then
                  st := s'.setReg (x 0) (errnoValue einval)
                else if args == 0 then
                  st := s'.setReg (x 0) (errnoValue efault)
                else if t0.noNewPrivs == 0 then
                  st := s'.setReg (x 0) (errnoValue eperm)
                else if proc.seccompMode == 1 then
                  st := s'.setReg (x 0) (errnoValue einval)
                else
                  proc := { proc with seccompMode := 2, seccompFlags := flags }
                  st := s'.setReg (x 0) 0
              else
                st := s'.setReg (x 0) (errnoValue einval)
            else if nr == Linux.sysPkeyAlloc then
              let flags := s'.getReg (x 0)
              let rights := s'.getReg (x 1)
              if flags != 0 || (rights &&& ~~~Linux.pkeyAccessMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                match pkeyFindFreeR proc.pkeyMask 15 1 with
                | none => st := s'.setReg (x 0) (errnoValue enospc)
                | some id =>
                    proc := { proc with pkeyMask := proc.pkeyMask ||| ((1 : UInt64) <<< id) }
                    st := s'.setReg (x 0) id
            else if nr == Linux.sysPkeyFree then
              let pkey := s'.getReg (x 0)
              if pkey == 0 || pkey > Linux.pkeyMax then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let bit := (1 : UInt64) <<< pkey
                if (proc.pkeyMask &&& bit) == 0 then
                  st := s'.setReg (x 0) (errnoValue einval)
                else
                  proc := { proc with pkeyMask := proc.pkeyMask &&& ~~~bit }
                  st := s'.setReg (x 0) 0
            else if nr == Linux.sysPkeyMprotect then
              let addr := s'.getReg (x 0)
              let len := s'.getReg (x 1)
              let prot := s'.getReg (x 2)
              let pkey := s'.getReg (x 3)
              if addr == 0 || (addr &&& 0xFFF) != 0 || len == 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if (prot &&& ~~~(7 : UInt64)) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if pkey != Linux.pkeyDefault &&
                  (pkey > Linux.pkeyMax ||
                    (proc.pkeyMask &&& ((1 : UInt64) <<< pkey)) == 0) then
                st := s'.setReg (x 0) (errnoValue einval)
              else if addr + len < addr then
                st := s'.setReg (x 0) (errnoValue enomem)
              else
                st := s'.setReg (x 0) 0
            else if nr == Linux.sysSwapon then
              let pathPtr := s'.getReg (x 0)
              let flags := s'.getReg (x 1)
              if proc.euid != 0 then
                st := s'.setReg (x 0) (errnoValue eperm)
              else if (flags &&& ~~~Linux.swapSupportedFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if (flags &&& Linux.swapFlagPrefer) == 0 &&
                  (flags &&& Linux.swapFlagPrioMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if pathPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                match readCStringMem s'.mem pathPtr with
                | none => st := s'.setReg (x 0) (errnoValue efault)
                | some raw =>
                    let path := stripTrailingSlash (resolvePathWithCwd proc.cwd raw)
                    if path == "" then
                      st := s'.setReg (x 0) (errnoValue enoent)
                    else if dirs.any (fun d => d == path) then
                      st := s'.setReg (x 0) (errnoValue einval)
                    else if (fsFind? fsFiles path).isNone then
                      st := s'.setReg (x 0) (errnoValue enoent)
                    else if swaps.any (fun e => e.1 == path) then
                      st := s'.setReg (x 0) (errnoValue ebusy)
                    else
                      swaps := swaps.push (path, flags)
                      st := s'.setReg (x 0) 0
            else if nr == Linux.sysSwapoff then
              let pathPtr := s'.getReg (x 0)
              if proc.euid != 0 then
                st := s'.setReg (x 0) (errnoValue eperm)
              else if pathPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                match readCStringMem s'.mem pathPtr with
                | none => st := s'.setReg (x 0) (errnoValue efault)
                | some raw =>
                    let path := stripTrailingSlash (resolvePathWithCwd proc.cwd raw)
                    if path == "" then
                      st := s'.setReg (x 0) (errnoValue enoent)
                    else if swaps.any (fun e => e.1 == path) then
                      swaps := swaps.filter (fun e => e.1 != path)
                      st := s'.setReg (x 0) 0
                    else
                      st := s'.setReg (x 0) (errnoValue einval)
            else if nr == Linux.sysMknodat then
              let dirfd := s'.getReg (x 0)
              let pathPtr := s'.getReg (x 1)
              let mode := s'.getReg (x 2)
              let dev := s'.getReg (x 3)
              let _ := dirfd
              let _ := dev
              if pathPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                match readCStringMem s'.mem pathPtr with
                | none => st := s'.setReg (x 0) (errnoValue efault)
                | some raw =>
                    let path := stripTrailingSlash (resolvePathWithCwd proc.cwd raw)
                    if path == "" then
                      st := s'.setReg (x 0) (errnoValue enoent)
                    else if pathExistsForDir fsFiles dirs symlinks path then
                      st := s'.setReg (x 0) (errnoValue eexist)
                    else
                      let parent := pathParent path
                      if !(parent == "" || dirExistsR dirs parent) then
                        st := s'.setReg (x 0) (errnoValue enoent)
                      else
                        let fileType := mode.toUInt32 &&& statSIFMT
                        if !mknodTypeValidR fileType then
                          st := s'.setReg (x 0) (errnoValue einval)
                        else if !procPermAllowsAtR proc fsModes fsOwners parent true (permWrite ||| permExec) then
                          st := s'.setReg (x 0) (errnoValue eacces)
                        else
                          let perms := (mode.toUInt32 &&& statPermMask) &&&
                            ~~~((proc.umask.toUInt32) &&& statPermMask)
                          fsFiles := fsFiles.push (path, #[])
                          fsModes := fsModeSet fsModes path perms
                          inotifies := inotifyNotifyChildR inotifies path inCreate 0
                          st := s'.setReg (x 0) 0
            else if nr == Linux.sysLinkat then
              let olddirfd := s'.getReg (x 0)
              let oldPathPtr := s'.getReg (x 1)
              let newdirfd := s'.getReg (x 2)
              let newPathPtr := s'.getReg (x 3)
              let flags := s'.getReg (x 4)
              let _ := olddirfd
              let _ := newdirfd
              if (flags &&& ~~~Linux.linkatSupportedFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if oldPathPtr == 0 || newPathPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                match readCStringMem s'.mem oldPathPtr,
                      readCStringMem s'.mem newPathPtr with
                | none, _ => st := s'.setReg (x 0) (errnoValue efault)
                | _, none => st := s'.setReg (x 0) (errnoValue efault)
                | some oldRaw, some newRaw =>
                    let oldPath := stripTrailingSlash (resolvePathWithCwd proc.cwd oldRaw)
                    let newPath := stripTrailingSlash (resolvePathWithCwd proc.cwd newRaw)
                    if oldPath == "" || newPath == "" then
                      st := s'.setReg (x 0) (errnoValue enoent)
                    else if dirs.any (fun d => d == oldPath) ||
                        symlinks.any (fun e => e.1 == oldPath) then
                      st := s'.setReg (x 0) (errnoValue eperm)
                    else
                      match fsFind? fsFiles oldPath with
                      | none => st := s'.setReg (x 0) (errnoValue enoent)
                      | some content =>
                          if pathExistsForDir fsFiles dirs symlinks newPath then
                            st := s'.setReg (x 0) (errnoValue eexist)
                          else
                            let parent := pathParent newPath
                            if !(parent == "" || dirExistsR dirs parent) then
                              st := s'.setReg (x 0) (errnoValue enoent)
                            else if !procPermAllowsAtR proc fsModes fsOwners parent true (permWrite ||| permExec) then
                              st := s'.setReg (x 0) (errnoValue eacces)
                            else
                              let mode := fsModeOf fsModes oldPath false
                              let (ou, og) := fsOwnerOf fsOwners oldPath
                              let atVal := fileTimeFindR fsAtimes oldPath
                              let mtVal := fileTimeFindR fsMtimes oldPath
                              fsFiles := fsSet fsFiles newPath content
                              fsModes := fsModeSet fsModes newPath mode
                              fsOwners := fsOwnerSet fsOwners newPath ou og
                              fsAtimes := fileTimeSetR fsAtimes newPath atVal
                              fsMtimes := fileTimeSetR fsMtimes newPath mtVal
                              inotifies := inotifyNotifyChildR inotifies newPath inCreate 0
                              st := s'.setReg (x 0) 0
            else if nr == Linux.sysUtimensat || nr == Linux.sysUtimensatTime64 then
              let dirfd := s'.getReg (x 0)
              let pathPtr := s'.getReg (x 1)
              let timesPtr := s'.getReg (x 2)
              let flags := s'.getReg (x 3)
              let _ := dirfd
              if (flags &&& ~~~Linux.utimensatSupportedFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if pathPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                match readCStringMem s'.mem pathPtr with
                | none => st := s'.setReg (x 0) (errnoValue efault)
                | some raw =>
                    let path := stripTrailingSlash (resolvePathWithCwd proc.cwd raw)
                    if path == "" then
                      st := s'.setReg (x 0) (errnoValue enoent)
                    else
                      let pathPresent := (fsFind? fsFiles path).isSome ||
                        dirs.any (fun d => d == path) ||
                        symlinks.any (fun e => e.1 == path)
                      if !pathPresent then
                        st := s'.setReg (x 0) (errnoValue enoent)
                      else
                        let oldAt := fileTimeFindR fsAtimes path
                        let oldMt := fileTimeFindR fsMtimes path
                        let newTimes : Option (UInt64 × UInt64) :=
                          if timesPtr == 0 then some (virtualNs, virtualNs)
                          else
                            let mem := s'.mem
                            let aSec := mem.read64 timesPtr
                            let aNsec := mem.read64 (timesPtr + 8)
                            let mSec := mem.read64 (timesPtr + 16)
                            let mNsec := mem.read64 (timesPtr + 24)
                            match utimeValueR aSec aNsec virtualNs,
                                  utimeValueR mSec mNsec virtualNs with
                            | some av, some mv =>
                                let atVal := match av with | some v => v | none => oldAt
                                let mtVal := match mv with | some v => v | none => oldMt
                                some (atVal, mtVal)
                            | _, _ => none
                        match newTimes with
                        | none => st := s'.setReg (x 0) (errnoValue einval)
                        | some (atVal, mtVal) =>
                            fsAtimes := fileTimeSetR fsAtimes path atVal
                            fsMtimes := fileTimeSetR fsMtimes path mtVal
                            st := s'.setReg (x 0) 0
            else if nr == Linux.sysAcct then
              let pathPtr := s'.getReg (x 0)
              if proc.euid != 0 then
                st := s'.setReg (x 0) (errnoValue eperm)
              else if pathPtr == 0 then
                acctPath := ""
                st := s'.setReg (x 0) 0
              else
                match readCStringMem s'.mem pathPtr with
                | none => st := s'.setReg (x 0) (errnoValue efault)
                | some raw =>
                    let path := stripTrailingSlash (resolvePathWithCwd proc.cwd raw)
                    if path == "" then
                      st := s'.setReg (x 0) (errnoValue enoent)
                    else if dirs.any (fun d => d == path) then
                      st := s'.setReg (x 0) (errnoValue eacces)
                    else if (fsFind? fsFiles path).isNone then
                      st := s'.setReg (x 0) (errnoValue enoent)
                    else
                      acctPath := path
                      st := s'.setReg (x 0) 0
            else if nr == Linux.sysRemapFilePages then
              let addr := s'.getReg (x 0)
              let size := s'.getReg (x 1)
              let prot := s'.getReg (x 2)
              let pgoff := s'.getReg (x 3)
              let flags := s'.getReg (x 4)
              let _ := pgoff
              if flags != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if addr == 0 || (addr &&& 0xFFF) != 0 || size == 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if (prot &&& ~~~(7 : UInt64)) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let rounded := (size + 0xFFF) &&& ~~~(0xFFF : UInt64)
                if addr + rounded < addr then
                  st := s'.setReg (x 0) (errnoValue enomem)
                else
                  st := s'.setReg (x 0) 0
            else if nr == Linux.sysMigratePages then
              let targetPidArg := s'.getReg (x 0)
              let maxnode := s'.getReg (x 1)
              let oldPtr := s'.getReg (x 2)
              let newPtr := s'.getReg (x 3)
              if proc.euid != 0 then
                st := s'.setReg (x 0) (errnoValue eperm)
              else
                let tid := if targetPidArg == 0 then t0.pid else targetPidArg
                match findProcessIndex? processes tid with
                | none => st := s'.setReg (x 0) (errnoValue esrch)
                | some ti =>
                    if maxnode == 0 || maxnode > Linux.mempolicyMaxNode then
                      st := s'.setReg (x 0) (errnoValue einval)
                    else if oldPtr == 0 || newPtr == 0 then
                      st := s'.setReg (x 0) (errnoValue efault)
                    else
                      let oldMask := s'.mem.read64 oldPtr
                      let newMask := s'.mem.read64 newPtr
                      let allowed := mempolicyAllowedMaskR maxnode
                      if oldMask == 0 || newMask == 0 ||
                          (oldMask &&& ~~~allowed) != 0 ||
                          (newMask &&& ~~~allowed) != 0 then
                        st := s'.setReg (x 0) (errnoValue einval)
                      else
                        let target := if tid == t0.pid then proc else processes[ti]!
                        let updated := { target with
                          migrateOldMask := oldMask,
                          migrateNewMask := newMask,
                          migrateMaxNode := maxnode }
                        if tid == t0.pid then proc := updated
                        else processes := processes.set! ti updated
                        st := s'.setReg (x 0) 0
            else if nr == Linux.sysNfsservctl ||
                nr == Linux.sysArchSpecificSyscall then
              st := s'.setReg (x 0) (errnoValue enosys)
            else if nr == Linux.sysIoSetup then
              let nrEvents := s'.getReg (x 0)
              let ctxPtr := s'.getReg (x 1)
              if ctxPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else if nrEvents == 0 || nrEvents > Linux.aioMaxEvents then
                st := s'.setReg (x 0) (errnoValue einval)
              else if s'.mem.read64 ctxPtr != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let id := nextAioId
                let mem := s'.mem.write64 ctxPtr id
                aioContexts := aioContexts.push (id, { maxEvents := nrEvents })
                nextAioId := id + 1
                st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysIoDestroy then
              let ctxId := s'.getReg (x 0)
              match aioContextIndex? aioContexts ctxId with
              | none => st := s'.setReg (x 0) (errnoValue einval)
              | some _ =>
                  aioContexts := aioContexts.filter (fun e => e.1 != ctxId)
                  st := s'.setReg (x 0) 0
            else if nr == Linux.sysIoSubmit then
              let ctxId := s'.getReg (x 0)
              let nrCount := s'.getReg (x 1)
              let iocbpp := s'.getReg (x 2)
              match aioContextIndex? aioContexts ctxId with
              | none => st := s'.setReg (x 0) (errnoValue einval)
              | some idx =>
                  if nrCount == 0 then
                    st := s'.setReg (x 0) 0
                  else if iocbpp == 0 then
                    st := s'.setReg (x 0) (errnoValue efault)
                  else if nrCount > Linux.aioMaxEvents then
                    st := s'.setReg (x 0) (errnoValue einval)
                  else
                    match aioBuildEventsR s'.mem iocbpp nrCount.toNat nrCount.toNat 0 with
                    | .error e => st := s'.setReg (x 0) (errnoValue e)
                    | .ok evs =>
                        let ctx := aioContexts[idx]!.2
                        aioContexts := aioContexts.set! idx
                          (ctxId, { ctx with events := ctx.events ++ evs })
                        st := s'.setReg (x 0) nrCount
            else if nr == Linux.sysIoCancel then
              let ctxId := s'.getReg (x 0)
              let iocbPtr := s'.getReg (x 1)
              let resultPtr := s'.getReg (x 2)
              if iocbPtr == 0 || resultPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                match aioContextIndex? aioContexts ctxId with
                | none => st := s'.setReg (x 0) (errnoValue einval)
                | some idx =>
                    let ctx := aioContexts[idx]!.2
                    match aioCancelFindR ctx.events iocbPtr with
                    | none => st := s'.setReg (x 0) (errnoValue eagain)
                    | some (ev, rest) =>
                        let mem := s'.mem
                        let mem := mem.write64 resultPtr ev.data
                        let mem := mem.write64 (resultPtr + 8) ev.obj
                        let mem := mem.write64 (resultPtr + 16) ev.res
                        let mem := mem.write64 (resultPtr + 24) ev.res2
                        aioContexts := aioContexts.set! idx
                          (ctxId, { ctx with events := rest })
                        st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysIoGetevents || nr == Linux.sysIoPgetevents ||
                nr == Linux.sysIoPgeteventsTime64 then
              let ctxId := s'.getReg (x 0)
              let minNr := s'.getReg (x 1)
              let nrCount := s'.getReg (x 2)
              let eventsPtr := s'.getReg (x 3)
              let timeoutPtr := s'.getReg (x 4)
              match aioContextIndex? aioContexts ctxId with
              | none => st := s'.setReg (x 0) (errnoValue einval)
              | some idx =>
                  if minNr > nrCount then
                    st := s'.setReg (x 0) (errnoValue einval)
                  else if nrCount == 0 then
                    st := s'.setReg (x 0) 0
                  else if eventsPtr == 0 then
                    st := s'.setReg (x 0) (errnoValue efault)
                  else if timeoutPtr != 0 &&
                      (match timespecNsR (s'.mem.read64 timeoutPtr)
                          (s'.mem.read64 (timeoutPtr + 8)) with
                       | some _ => false
                       | none => true) then
                    st := s'.setReg (x 0) (errnoValue einval)
                  else
                    let ctx := aioContexts[idx]!.2
                    let count := min nrCount.toNat ctx.events.length
                    let taken := ctx.events.take count
                    let rest := ctx.events.drop count
                    let mem := aioWriteEventsR s'.mem eventsPtr 0 taken
                    aioContexts := aioContexts.set! idx
                      (ctxId, { ctx with events := rest })
                    st := { (s'.setReg (x 0) (UInt64.ofNat count)) with mem := mem }
            else if nr == Linux.sysLookupDcookie then
              let buffer := s'.getReg (x 1)
              let len := s'.getReg (x 2)
              if proc.euid != 0 then
                st := s'.setReg (x 0) (errnoValue eperm)
              else if buffer == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else if len == 0 then
                st := s'.setReg (x 0) (errnoValue erange)
              else
                st := s'.setReg (x 0) (errnoValue einval)
            else if nr == Linux.sysRestartSyscall then
              st := s'.setReg (x 0) (errnoValue eintr)
            else if nr == Linux.sysMount then
              let sourcePtr := s'.getReg (x 0)
              let targetPtr := s'.getReg (x 1)
              let fstypePtr := s'.getReg (x 2)
              let flags := s'.getReg (x 3)
              let dataPtr := s'.getReg (x 4)
              if (flags &&& ~~~Linux.mountLegacySupportedFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if sourcePtr == 0 || targetPtr == 0 || fstypePtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                match readCStringMem s'.mem sourcePtr,
                      readCStringMem s'.mem targetPtr,
                      readCStringMem s'.mem fstypePtr with
                | some source, some targetRaw, some fsType =>
                    let dataOk :=
                      if dataPtr == 0 then true
                      else (readCStringMem s'.mem dataPtr).isSome
                    if !dataOk then
                      st := s'.setReg (x 0) (errnoValue efault)
                    else
                      let target := stripTrailingSlash (resolvePathWithCwd proc.cwd targetRaw)
                      if target == "" then
                        st := s'.setReg (x 0) (errnoValue enoent)
                      else if !dirExistsR dirs target then
                        if pathExistsForDir fsFiles dirs symlinks target then
                          st := s'.setReg (x 0) (errnoValue enotdir)
                        else
                          st := s'.setReg (x 0) (errnoValue enoent)
                      else if fsType == "" then
                        st := s'.setReg (x 0) (errnoValue einval)
                      else if (flags &&& Linux.mountRemountFlag) != 0 then
                        match mountFindAttached? mounts target with
                        | none => st := s'.setReg (x 0) (errnoValue einval)
                        | some (mid, m) =>
                            mounts := mountSet mounts mid { m with mountAttr := flags }
                            st := s'.setReg (x 0) 0
                      else
                        let m : RunnerMountState := {
                          sourcePath := source, fsType := fsType,
                          mountAttr := flags, attached := true,
                          attachedPath := target }
                        mounts := mounts.push (nextMountId, m)
                        nextMountId := nextMountId + 1
                        st := s'.setReg (x 0) 0
                | _, _, _ => st := s'.setReg (x 0) (errnoValue efault)
            else if nr == Linux.sysUmount2 then
              let targetPtr := s'.getReg (x 0)
              let flags := s'.getReg (x 1)
              if (flags &&& ~~~Linux.umount2SupportedFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if targetPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                match readCStringMem s'.mem targetPtr with
                | none => st := s'.setReg (x 0) (errnoValue efault)
                | some raw =>
                    let target := stripTrailingSlash (resolvePathWithCwd proc.cwd raw)
                    if target == "" then
                      st := s'.setReg (x 0) (errnoValue enoent)
                    else
                      match mountFindAttached? mounts target with
                      | none => st := s'.setReg (x 0) (errnoValue einval)
                      | some (mid, _) =>
                          mounts := mounts.filter (fun e => e.1 != mid)
                          st := s'.setReg (x 0) 0
            else if nr == Linux.sysKcmp then
              let pid1 := s'.getReg (x 0)
              let pid2 := s'.getReg (x 1)
              let typ := s'.getReg (x 2)
              let idx1 := s'.getReg (x 3)
              let idx2 := s'.getReg (x 4)
              match findProcessIndex? processes pid1,
                    findProcessIndex? processes pid2 with
              | some i1, some i2 =>
                  let p1 := if pid1 == t0.pid then proc else processes[i1]!
                  let p2 := if pid2 == t0.pid then proc else processes[i2]!
                  if typ > Linux.kcmpEpollTfd then
                    st := s'.setReg (x 0) (errnoValue einval)
                  else if typ == Linux.kcmpEpollTfd then
                    st := s'.setReg (x 0) (errnoValue eopnotsupp)
                  else if proc.euid != 0 &&
                      (p1.uid != proc.uid || p2.uid != proc.uid) then
                    st := s'.setReg (x 0) (errnoValue eperm)
                  else if typ == Linux.kcmpFile then
                    match p1.fds.lookup idx1, p2.fds.lookup idx2 with
                    | some e1, some e2 =>
                        st := s'.setReg (x 0)
                          (if e1.kind == e2.kind then 0 else 3)
                    | _, _ => st := s'.setReg (x 0) (errnoValue ebadf)
                  else if typ == Linux.kcmpVm then
                    st := s'.setReg (x 0)
                      (if p1.pid == p2.pid ||
                          (p1.vmId != 0 && p1.vmId == p2.vmId) then 0 else 3)
                  else if typ == Linux.kcmpFiles then
                    st := s'.setReg (x 0)
                      (if p1.pid == p2.pid || p1.fds == p2.fds then 0 else 3)
                  else if typ == Linux.kcmpFs then
                    st := s'.setReg (x 0)
                      (if p1.pid == p2.pid ||
                          (p1.cwd == p2.cwd && p1.umask == p2.umask) then 0 else 3)
                  else
                    st := s'.setReg (x 0) (if p1.pid == p2.pid then 0 else 3)
              | _, _ => st := s'.setReg (x 0) (errnoValue esrch)
            else if nr == Linux.sysClockAdjtime || nr == Linux.sysClockAdjtime64 then
              let clockId := s'.getReg (x 0)
              let buf := s'.getReg (x 1)
              if !clockIdSupported clockId then
                st := s'.setReg (x 0) (errnoValue einval)
              else if buf == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let modes := (s'.mem.read32 buf).toUInt64
                if !adjModeSupportedR modes then
                  st := s'.setReg (x 0) (errnoValue einval)
                else if (modes &&& Linux.adjMicro) != 0 &&
                    (modes &&& Linux.adjNano) != 0 then
                  st := s'.setReg (x 0) (errnoValue einval)
                else if modes != 0 && modes != Linux.adjOffsetSsRead &&
                    proc.euid != 0 then
                  st := s'.setReg (x 0) (errnoValue eperm)
                else
                  let offset := s'.mem.read64 (buf + 8)
                  let status := (s'.mem.read32 (buf + 40)).toUInt64
                  let offset' :=
                    if modes == Linux.adjOffsetSingleshot ||
                        (modes &&& Linux.adjOffset) != 0 then offset
                    else proc.timexOffset
                  let status' :=
                    if (modes &&& Linux.adjStatus) != 0 then status
                    else proc.timexStatus
                  let now := clockNowNsWith realtimeBaseNs Linux.clockRealtime virtualNs
                  let mem := s'.mem.write64 (buf + 8) offset'
                  let mem := mem.write32 (buf + 40) status'.toUInt32
                  let mem := mem.write64 (buf + 72) (now / Linux.nanosPerSec)
                  let mem := mem.write64 (buf + 80) ((now % Linux.nanosPerSec) / 1000)
                  proc := { proc with timexModes := modes, timexOffset := offset',
                                       timexStatus := status' }
                  st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysAddKey then
              let typePtr := s'.getReg (x 0)
              let descPtr := s'.getReg (x 1)
              let payloadPtr := s'.getReg (x 2)
              let plen := s'.getReg (x 3)
              let keyring := s'.getReg (x 4)
              if typePtr == 0 || descPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                match readCStringMem s'.mem typePtr, readCStringMem s'.mem descPtr with
                | some keyType, some keyDesc =>
                    if keyType == "" || keyDesc == "" then
                      st := s'.setReg (x 0) (errnoValue einval)
                    else if plen > Linux.keyMaxPayload then
                      st := s'.setReg (x 0) (errnoValue einval)
                    else if plen != 0 && payloadPtr == 0 then
                      st := s'.setReg (x 0) (errnoValue efault)
                    else
                      let payload := readUserBytesR s'.mem payloadPtr plen
                      match proc.keys.find? (fun keyEntry =>
                          keyEntry.keyType == keyType && keyEntry.description == keyDesc &&
                            keyEntry.keyring == keyring) with
                      | some keyEntry =>
                          if keyEntry.revoked then
                            st := s'.setReg (x 0) (errnoValue ekeyrevoked)
                          else
                            proc := { proc with keys := proc.keys.map (fun e =>
                              if e.id == keyEntry.id then { keyEntry with payload := payload } else e) }
                            st := s'.setReg (x 0) keyEntry.id
                      | none =>
                          let id := proc.nextKeyId
                          let keyEntry : KeyRecord := {
                            id := id
                            keyType := keyType
                            description := keyDesc
                            payload := payload
                            keyring := keyring
                            revoked := false }
                          proc := { proc with keys := proc.keys ++ [keyEntry], nextKeyId := id + 1 }
                          st := s'.setReg (x 0) id
                | _, _ => st := s'.setReg (x 0) (errnoValue efault)
            else if nr == Linux.sysRequestKey then
              let typePtr := s'.getReg (x 0)
              let descPtr := s'.getReg (x 1)
              let calloutPtr := s'.getReg (x 2)
              if typePtr == 0 || descPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else if calloutPtr != 0 && (readCStringMem s'.mem calloutPtr).isNone then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                match readCStringMem s'.mem typePtr, readCStringMem s'.mem descPtr with
                | some keyType, some keyDesc =>
                    if keyType == "" || keyDesc == "" then
                      st := s'.setReg (x 0) (errnoValue einval)
                    else
                      match proc.keys.find? (fun keyEntry =>
                          keyEntry.keyType == keyType && keyEntry.description == keyDesc &&
                            !keyEntry.revoked) with
                      | some keyEntry => st := s'.setReg (x 0) keyEntry.id
                      | none => st := s'.setReg (x 0) (errnoValue enokey)
                | _, _ => st := s'.setReg (x 0) (errnoValue efault)
            else if nr == Linux.sysKeyctl then
              let op := s'.getReg (x 0)
              let arg2 := s'.getReg (x 1)
              let arg3 := s'.getReg (x 2)
              let arg4 := s'.getReg (x 3)
              if op == Linux.keyctlUpdate then
                match proc.keys.find? (fun keyEntry => keyEntry.id == arg2) with
                | none => st := s'.setReg (x 0) (errnoValue enokey)
                | some keyEntry =>
                    if keyEntry.revoked then
                      st := s'.setReg (x 0) (errnoValue ekeyrevoked)
                    else if arg4 > Linux.keyMaxPayload then
                      st := s'.setReg (x 0) (errnoValue einval)
                    else if arg4 != 0 && arg3 == 0 then
                      st := s'.setReg (x 0) (errnoValue efault)
                    else
                      let payload := readUserBytesR s'.mem arg3 arg4
                      proc := { proc with keys := proc.keys.map (fun e =>
                        if e.id == keyEntry.id then { keyEntry with payload := payload } else e) }
                      st := s'.setReg (x 0) 0
              else if op == Linux.keyctlRevoke then
                match proc.keys.find? (fun keyEntry => keyEntry.id == arg2) with
                | none => st := s'.setReg (x 0) (errnoValue enokey)
                | some keyEntry =>
                    proc := { proc with keys := proc.keys.map (fun e =>
                      if e.id == keyEntry.id then { keyEntry with revoked := true } else e) }
                    st := s'.setReg (x 0) 0
              else if op == Linux.keyctlRead then
                match proc.keys.find? (fun keyEntry => keyEntry.id == arg2) with
                | none => st := s'.setReg (x 0) (errnoValue enokey)
                | some keyEntry =>
                    if keyEntry.revoked then
                      st := s'.setReg (x 0) (errnoValue ekeyrevoked)
                    else
                      let plen := UInt64.ofNat keyEntry.payload.length
                      if arg3 == 0 then
                        st := s'.setReg (x 0) plen
                      else if arg4 < plen then
                        st := s'.setReg (x 0) (errnoValue erange)
                      else
                        let mem := writeBytesAtMem s'.mem arg3 keyEntry.payload
                        st := { (s'.setReg (x 0) plen) with mem := mem }
              else if op == Linux.keyctlLink then
                match proc.keys.find? (fun keyEntry => keyEntry.id == arg2) with
                | none => st := s'.setReg (x 0) (errnoValue enokey)
                | some keyEntry =>
                    proc := { proc with keys := proc.keys.map (fun e =>
                      if e.id == keyEntry.id then { keyEntry with keyring := arg3 } else e) }
                    st := s'.setReg (x 0) 0
              else if op == Linux.keyctlUnlink then
                match proc.keys.find? (fun keyEntry => keyEntry.id == arg2) with
                | none => st := s'.setReg (x 0) (errnoValue enokey)
                | some keyEntry =>
                    if keyEntry.keyring != arg3 then
                      st := s'.setReg (x 0) (errnoValue enokey)
                    else
                      proc := { proc with keys := proc.keys.map (fun e =>
                        if e.id == keyEntry.id then { keyEntry with keyring := 0 } else e) }
                      st := s'.setReg (x 0) 0
              else if op == Linux.keyctlClear then
                if !(proc.keys.any (fun keyEntry => keyEntry.keyring == arg2)) then
                  st := s'.setReg (x 0) (errnoValue enokey)
                else
                  proc := { proc with keys := proc.keys.filter (fun keyEntry => keyEntry.keyring != arg2) }
                  st := s'.setReg (x 0) 0
              else
                st := s'.setReg (x 0) (errnoValue eopnotsupp)
            else if nr == Linux.sysNameToHandleAt then
              let pathPtr := s'.getReg (x 1)
              let handlePtr := s'.getReg (x 2)
              let mountPtr := s'.getReg (x 3)
              let flags := s'.getReg (x 4)
              if (flags &&& ~~~Linux.nameToHandleSupportedFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if pathPtr == 0 || handlePtr == 0 || mountPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                match readCStringMem s'.mem pathPtr with
                | none => st := s'.setReg (x 0) (errnoValue efault)
                | some raw =>
                    let path := stripTrailingSlash (resolvePathWithCwd proc.cwd raw)
                    if path == "" then
                      st := s'.setReg (x 0) (errnoValue enoent)
                    else if !pathExistsForDir fsFiles dirs symlinks path then
                      st := s'.setReg (x 0) (errnoValue enoent)
                    else
                      let cap := (s'.mem.read32 handlePtr).toUInt64
                      if cap > Linux.maxHandleSz then
                        st := s'.setReg (x 0) (errnoValue einval)
                      else
                        let mem1 := s'.mem.write32 mountPtr 1
                        if cap < Linux.fileHandleRequiredSize then
                          let mem2 := mem1.write32 handlePtr
                            Linux.fileHandleRequiredSize.toUInt32
                          st := { (s'.setReg (x 0) (errnoValue eoverflow)) with mem := mem2 }
                        else
                          match proc.handles.find? (fun e => e.2 == path) with
                          | some (hid, _) =>
                              let mem2 := mem1.write32 handlePtr
                                Linux.fileHandleRequiredSize.toUInt32
                              let mem3 := mem2.write32 (handlePtr + 4)
                                Linux.fileHandleType.toUInt32
                              let mem4 := mem3.write64 (handlePtr + 8) hid
                              st := { (s'.setReg (x 0) 0) with mem := mem4 }
                          | none =>
                              let hid := proc.nextHandleId
                              proc := { proc with
                                handles := proc.handles ++ [(hid, path)],
                                nextHandleId := hid + 1 }
                              let mem2 := mem1.write32 handlePtr
                                Linux.fileHandleRequiredSize.toUInt32
                              let mem3 := mem2.write32 (handlePtr + 4)
                                Linux.fileHandleType.toUInt32
                              let mem4 := mem3.write64 (handlePtr + 8) hid
                              st := { (s'.setReg (x 0) 0) with mem := mem4 }
            else if nr == Linux.sysOpenByHandleAt then
              let mountFd := s'.getReg (x 0)
              let handlePtr := s'.getReg (x 1)
              let flags := s'.getReg (x 2)
              if handlePtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let bytes := (s'.mem.read32 handlePtr).toUInt64
                let htype := (s'.mem.read32 (handlePtr + 4)).toUInt64
                let hid := s'.mem.read64 (handlePtr + 8)
                if bytes < Linux.fileHandleRequiredSize ||
                    htype != Linux.fileHandleType then
                  st := s'.setReg (x 0) (errnoValue einval)
                else if !openatFlagsValid flags then
                  st := s'.setReg (x 0) (errnoValue einval)
                else if mountFd != Linux.atFdcwd &&
                    (proc.fds.lookup mountFd).isNone then
                  st := s'.setReg (x 0) (errnoValue ebadf)
                else
                  match proc.handles.find? (fun e => e.1 == hid) with
                  | none => st := s'.setReg (x 0) (errnoValue estale)
                  | some (_, path) =>
                      let resolved := resolvePathR proc.cwd symlinks path
                      let access := flags &&& oAccmode
                      let readable := access == oRdonly || access == oRdwr
                      let writable := access == oWronly || access == oRdwr
                      let cloexec := (flags &&& oCloexec) != 0
                      let limit := (rlimitGet proc.rlimits rlimitNofile).cur.toNat
                      if dirExistsR dirs resolved then
                        if access != oRdonly then
                          st := s'.setReg (x 0) (errnoValue eisdir)
                        else
                          match proc.fds.alloc limit (.file nextFileId) cloexec with
                          | none => st := s'.setReg (x 0) (errnoValue emfile)
                          | some (fd, fds1) =>
                              openFiles := openFiles.push (nextFileId,
                                { path := resolved, offset := 0, readable := true,
                                  writable := false, isDir := true,
                                  statusFlags := oRdonly ||| oDirectory })
                              nextFileId := nextFileId + 1
                              proc := { proc with fds := fds1 }
                              st := s'.setReg (x 0) fd
                      else if (fsFind? fsFiles resolved).isNone then
                        st := s'.setReg (x 0) (errnoValue enoent)
                      else
                        match proc.fds.alloc limit (.file nextFileId) cloexec with
                        | none => st := s'.setReg (x 0) (errnoValue emfile)
                        | some (fd, fds1) =>
                            openFiles := openFiles.push (nextFileId,
                              { path := resolved, offset := 0, readable := readable,
                                writable := writable,
                                statusFlags := access ||| (flags &&& (oAppend ||| oNonblock)) })
                            nextFileId := nextFileId + 1
                            proc := { proc with fds := fds1 }
                            st := s'.setReg (x 0) fd
            else if nr == Linux.sysAdjtimex then
              let buf := s'.getReg (x 0)
              if buf == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let modes := (s'.mem.read32 buf).toUInt64
                if !adjModeSupportedR modes then
                  st := s'.setReg (x 0) (errnoValue einval)
                else if (modes &&& Linux.adjMicro) != 0 &&
                    (modes &&& Linux.adjNano) != 0 then
                  st := s'.setReg (x 0) (errnoValue einval)
                else if modes != 0 && modes != Linux.adjOffsetSsRead &&
                    proc.euid != 0 then
                  st := s'.setReg (x 0) (errnoValue eperm)
                else
                  let offset := s'.mem.read64 (buf + 8)
                  let status := (s'.mem.read32 (buf + 40)).toUInt64
                  let offset' :=
                    if modes == Linux.adjOffsetSingleshot ||
                        (modes &&& Linux.adjOffset) != 0 then offset
                    else proc.timexOffset
                  let status' :=
                    if (modes &&& Linux.adjStatus) != 0 then status
                    else proc.timexStatus
                  let now := clockNowNsWith realtimeBaseNs Linux.clockRealtime virtualNs
                  let mem := s'.mem.write64 (buf + 8) offset'
                  let mem := mem.write32 (buf + 40) status'.toUInt32
                  let mem := mem.write64 (buf + 72) (now / Linux.nanosPerSec)
                  let mem := mem.write64 (buf + 80) ((now % Linux.nanosPerSec) / 1000)
                  proc := { proc with timexModes := modes, timexOffset := offset',
                                       timexStatus := status' }
                  st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysMqOpen then
              let namePtr := s'.getReg (x 0)
              let flags := s'.getReg (x 1)
              let attrPtr := s'.getReg (x 3)
              if namePtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                match readCStringMem s'.mem namePtr with
                | none => st := s'.setReg (x 0) (errnoValue efault)
                | some name =>
                    if name == "" then
                      st := s'.setReg (x 0) (errnoValue enoent)
                    else if (flags &&& ~~~Linux.mqOpenSupportedFlagsMask) != 0 then
                      st := s'.setReg (x 0) (errnoValue einval)
                    else
                      match proc.mqQueues.find? (fun q => q.name == name) with
                      | some q =>
                          if (flags &&& Linux.oCreat) != 0 &&
                              (flags &&& Linux.oExcl) != 0 then
                            st := s'.setReg (x 0) (errnoValue eexist)
                          else
                            let limit := (rlimitGet proc.rlimits rlimitNofile).cur.toNat
                            match proc.fds.alloc limit (.mqueue q.id) false with
                            | none => st := s'.setReg (x 0) (errnoValue emfile)
                            | some (fd, fds') =>
                                proc := { proc with fds := fds' }
                                st := s'.setReg (x 0) fd
                      | none =>
                          if (flags &&& Linux.oCreat) == 0 then
                            st := s'.setReg (x 0) (errnoValue enoent)
                          else
                            let maxmsg := if attrPtr == 0 then Linux.mqDefaultMaxmsg
                              else s'.mem.read64 (attrPtr + 8)
                            let msgsize := if attrPtr == 0 then Linux.mqDefaultMsgsize
                              else s'.mem.read64 (attrPtr + 16)
                            if maxmsg == 0 || msgsize == 0 ||
                                msgsize > Linux.mqMaxMsgsize then
                              st := s'.setReg (x 0) (errnoValue einval)
                            else
                              let id := proc.nextMqId
                              let q : MqQueue := {
                                id := id
                                name := name
                                flags := flags
                                maxmsg := maxmsg
                                msgsize := msgsize
                                messages := [] }
                              proc := { proc with
                                mqQueues := proc.mqQueues ++ [q]
                                nextMqId := id + 1 }
                              let limit := (rlimitGet proc.rlimits rlimitNofile).cur.toNat
                              match proc.fds.alloc limit (.mqueue id) false with
                              | none => st := s'.setReg (x 0) (errnoValue emfile)
                              | some (fd, fds') =>
                                  proc := { proc with fds := fds' }
                                  st := s'.setReg (x 0) fd
            else if nr == Linux.sysMqUnlink then
              let namePtr := s'.getReg (x 0)
              if namePtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                match readCStringMem s'.mem namePtr with
                | none => st := s'.setReg (x 0) (errnoValue efault)
                | some name =>
                    if name == "" then
                      st := s'.setReg (x 0) (errnoValue enoent)
                    else
                      match proc.mqQueues.find? (fun q => q.name == name) with
                      | none => st := s'.setReg (x 0) (errnoValue enoent)
                      | some q =>
                          let q' := { q with name := "" }
                          let mapMqQueues := proc.mqQueues.map
                            (fun e => if e.id == q.id then q' else e)
                          proc := { proc with mqQueues := mapMqQueues }
                          st := s'.setReg (x 0) 0
            else if nr == Linux.sysMqTimedsend ||
                nr == Linux.sysMqTimedsendTime64 then
              let fd := s'.getReg (x 0)
              let msgPtr := s'.getReg (x 1)
              let msgsz := s'.getReg (x 2)
              let prio := s'.getReg (x 3)
              let flags := s'.getReg (x 4)
              match proc.fds.lookup fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some entry =>
                  match entry.kind with
                  | .mqueue mqId =>
                      match proc.mqQueues.find? (fun q => q.id == mqId) with
                      | none => st := s'.setReg (x 0) (errnoValue einval)
                      | some q =>
                          if msgPtr == 0 then
                            st := s'.setReg (x 0) (errnoValue efault)
                          else if (flags &&& ~~~Linux.ipcNowait) != 0 then
                            st := s'.setReg (x 0) (errnoValue einval)
                          else if msgsz > q.msgsize then
                            st := s'.setReg (x 0) (errnoValue emsgsize)
                          else if prio >= Linux.mqMaxPriority then
                            st := s'.setReg (x 0) (errnoValue einval)
                          else if q.messages.length >= q.maxmsg.toNat then
                            st := s'.setReg (x 0) (errnoValue eagain)
                          else
                            let payload := readBytesAtMemR s'.mem msgPtr msgsz.toNat
                            let msg : MqMessage := {
                              prio := prio
                              payload := payload }
                            let q' := { q with messages := q.messages ++ [msg] }
                            let mapMqQueues := proc.mqQueues.map
                              (fun e => if e.id == mqId then q' else e)
                            proc := { proc with mqQueues := mapMqQueues }
                            st := s'.setReg (x 0) 0
                  | _ => st := s'.setReg (x 0) (errnoValue einval)
            else if nr == Linux.sysMqTimedreceive ||
                nr == Linux.sysMqTimedreceiveTime64 then
              let fd := s'.getReg (x 0)
              let msgPtr := s'.getReg (x 1)
              let msgsz := s'.getReg (x 2)
              let prioPtr := s'.getReg (x 3)
              let flags := s'.getReg (x 4)
              match proc.fds.lookup fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some entry =>
                  match entry.kind with
                  | .mqueue mqId =>
                      match proc.mqQueues.find? (fun q => q.id == mqId) with
                      | none => st := s'.setReg (x 0) (errnoValue einval)
                      | some q =>
                          if msgPtr == 0 then
                            st := s'.setReg (x 0) (errnoValue efault)
                          else if (flags &&& ~~~Linux.ipcNowait) != 0 then
                            st := s'.setReg (x 0) (errnoValue einval)
                          else
                            match q.messages.head? with
                            | none => st := s'.setReg (x 0) (errnoValue eagain)
                            | some msg =>
                                if msgsz < UInt64.ofNat msg.payload.length then
                                  st := s'.setReg (x 0) (errnoValue emsgsize)
                                else
                                  let mem := if prioPtr == 0 then s'.mem
                                    else s'.mem.write64 prioPtr msg.prio
                                  let mem := writeBytesAtMem mem msgPtr msg.payload
                                  let q' := { q with messages := q.messages.drop 1 }
                                  let mapMqQueues := proc.mqQueues.map
                                    (fun e => if e.id == mqId then q' else e)
                                  proc := { proc with mqQueues := mapMqQueues }
                                  st := { (s'.setReg (x 0)
                                      (UInt64.ofNat msg.payload.length)) with mem := mem }
                  | _ => st := s'.setReg (x 0) (errnoValue einval)
            else if nr == Linux.sysMqNotify then
              let fd := s'.getReg (x 0)
              let sevp := s'.getReg (x 1)
              match proc.fds.lookup fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some entry =>
                  match entry.kind with
                  | .mqueue mqId =>
                      match proc.mqQueues.find? (fun q => q.id == mqId) with
                      | none => st := s'.setReg (x 0) (errnoValue einval)
                      | some _ =>
                          if sevp == 0 then
                            st := s'.setReg (x 0) 0
                          else
                            let notify := (s'.mem.read32 sevp).toUInt64
                            if notify == 0 || notify == 1 then
                              st := s'.setReg (x 0) 0
                            else st := s'.setReg (x 0) (errnoValue einval)
                  | _ => st := s'.setReg (x 0) (errnoValue einval)
            else if nr == Linux.sysMqGetsetattr then
              let fd := s'.getReg (x 0)
              let newAttrPtr := s'.getReg (x 1)
              let oldAttrPtr := s'.getReg (x 2)
              match proc.fds.lookup fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some entry =>
                  match entry.kind with
                  | .mqueue mqId =>
                      match proc.mqQueues.find? (fun q => q.id == mqId) with
                      | none => st := s'.setReg (x 0) (errnoValue einval)
                      | some q =>
                          let newMax := if newAttrPtr == 0 then q.maxmsg
                            else s'.mem.read64 (newAttrPtr + 8)
                          let newSize := if newAttrPtr == 0 then q.msgsize
                            else s'.mem.read64 (newAttrPtr + 16)
                          if newMax == 0 || newSize == 0 ||
                              newSize > Linux.mqMaxMsgsize then
                            st := s'.setReg (x 0) (errnoValue einval)
                          else
                            let mem := if oldAttrPtr == 0 then s'.mem
                              else
                                let m := s'.mem.write64 oldAttrPtr 0
                                let m := m.write64 (oldAttrPtr + 8) q.maxmsg
                                let m := m.write64 (oldAttrPtr + 16) q.msgsize
                                m.write64 (oldAttrPtr + 24)
                                  (UInt64.ofNat q.messages.length)
                            let q' := { q with maxmsg := newMax, msgsize := newSize }
                            let mapMqQueues := proc.mqQueues.map
                              (fun e => if e.id == mqId then q' else e)
                            proc := { proc with mqQueues := mapMqQueues }
                            st := { (s'.setReg (x 0) 0) with mem := mem }
                  | _ => st := s'.setReg (x 0) (errnoValue einval)
            else if nr == Linux.sysFanotifyInit then
              let flags := s'.getReg (x 0)
              let eventFlags := s'.getReg (x 1)
              if (flags &&& ~~~Linux.fanInitSupportedFlagsMask) != 0 ||
                  (eventFlags &&& ~~~Linux.fanEventFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let id := proc.nextFanotifyId
                proc := { proc with
                  fanotifyInstances := proc.fanotifyInstances ++ [(id, flags, 0)]
                  nextFanotifyId := id + 1 }
                let limit := (rlimitGet proc.rlimits rlimitNofile).cur.toNat
                match proc.fds.alloc limit (.fanotify id) false with
                | none => st := s'.setReg (x 0) (errnoValue emfile)
                | some (fd, fds') =>
                    proc := { proc with fds := fds' }
                    st := s'.setReg (x 0) fd
            else if nr == Linux.sysFanotifyMark then
              let fd := s'.getReg (x 0)
              let flags := s'.getReg (x 1)
              let mask := s'.getReg (x 2)
              let dfd := s'.getReg (x 3)
              let pathPtr := s'.getReg (x 4)
              match proc.fds.lookup fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some entry =>
                  match entry.kind with
                  | .fanotify instId =>
                      if (flags &&& ~~~Linux.fanMarkSupportedFlagsMask) != 0 then
                        st := s'.setReg (x 0) (errnoValue einval)
                      else if pathPtr == 0 then
                        st := s'.setReg (x 0) (errnoValue efault)
                      else if dfd != Linux.atFdcwd &&
                          (proc.fds.lookup dfd).isNone then
                        st := s'.setReg (x 0) (errnoValue ebadf)
                      else
                        match readCStringMem s'.mem pathPtr with
                        | none => st := s'.setReg (x 0) (errnoValue efault)
                        | some raw =>
                            let path := resolvePathR proc.cwd symlinks raw
                            if path == "" then
                              st := s'.setReg (x 0) (errnoValue enoent)
                            else if !pathExistsForDir fsFiles dirs symlinks path then
                              st := s'.setReg (x 0) (errnoValue enoent)
                            else
                              match proc.fanotifyInstances.find? (fun e => e.1 == instId) with
                              | none => st := s'.setReg (x 0) (errnoValue einval)
                              | some (iid, iflags, oldMark) =>
                                  if (flags &&& Linux.fanMarkFlush) != 0 then
                                    let insts' := proc.fanotifyInstances.map (fun e =>
                                      if e.1 == iid then (iid, e.2.1, 0) else e)
                                    proc := { proc with fanotifyInstances := insts' }
                                    st := s'.setReg (x 0) 0
                                  else if (flags &&& Linux.fanMarkAdd) != 0 &&
                                      (flags &&& Linux.fanMarkRemove) != 0 then
                                    st := s'.setReg (x 0) (errnoValue einval)
                                  else if mask == 0 then
                                    st := s'.setReg (x 0) (errnoValue einval)
                                  else if (flags &&& Linux.fanMarkAdd) != 0 then
                                    let insts' := proc.fanotifyInstances.map (fun e =>
                                      if e.1 == iid then (iid, e.2.1, oldMark ||| mask) else e)
                                    proc := { proc with fanotifyInstances := insts' }
                                    st := s'.setReg (x 0) 0
                                  else if (flags &&& Linux.fanMarkRemove) != 0 then
                                    let insts' := proc.fanotifyInstances.map (fun e =>
                                      if e.1 == iid then (iid, e.2.1, oldMark &&& ~~~mask) else e)
                                    proc := { proc with fanotifyInstances := insts' }
                                    st := s'.setReg (x 0) 0
                                  else
                                    st := s'.setReg (x 0) (errnoValue einval)
                  | _ => st := s'.setReg (x 0) (errnoValue einval)
            else if nr == Linux.sysUserfaultfd then
              let flags := s'.getReg (x 0)
              if (flags &&& ~~~Linux.userfaultfdSupportedFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let id := proc.nextUffdId
                proc := { proc with
                  userfaultfds := proc.userfaultfds ++ [(id, flags)]
                  nextUffdId := id + 1 }
                let limit := (rlimitGet proc.rlimits rlimitNofile).cur.toNat
                match proc.fds.alloc limit (.userfaultfd id) false with
                | none => st := s'.setReg (x 0) (errnoValue emfile)
                | some (fd, fds') =>
                    proc := { proc with fds := fds' }
                    st := s'.setReg (x 0) fd
            else if nr == Linux.sysPerfEventOpen then
              let attrPtr := s'.getReg (x 0)
              let pidArg := s'.getReg (x 1)
              let cpu := s'.getReg (x 2)
              let groupFd := s'.getReg (x 3)
              let flags := s'.getReg (x 4)
              if attrPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else if (flags &&& ~~~Linux.perfSupportedFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let attrType := (s'.mem.read32 attrPtr).toUInt64
                let attrSize := (s'.mem.read32 (attrPtr + 4)).toUInt64
                let config := s'.mem.read64 (attrPtr + 8)
                if attrSize < Linux.perfAttrMinSize then
                  st := s'.setReg (x 0) (errnoValue einval)
                else if attrType > Linux.perfTypeMax then
                  st := s'.setReg (x 0) (errnoValue einval)
                else if cpu > Linux.perfMaxCpu then
                  st := s'.setReg (x 0) (errnoValue einval)
                else if groupFd != 0xFFFFFFFFFFFFFFFF &&
                    (proc.fds.lookup groupFd).isNone then
                  st := s'.setReg (x 0) (errnoValue ebadf)
                else
                  let id := proc.nextPerfId
                  let ev : PerfEventState := {
                    id := id
                    attrType := attrType
                    attrSize := attrSize
                    config := config
                    pid := pidArg
                    cpu := cpu
                    flags := flags }
                  proc := { proc with
                    perfEvents := proc.perfEvents ++ [ev]
                    nextPerfId := id + 1 }
                  let limit := (rlimitGet proc.rlimits rlimitNofile).cur.toNat
                  match proc.fds.alloc limit (.perf id) false with
                  | none => st := s'.setReg (x 0) (errnoValue emfile)
                  | some (fd, fds') =>
                      proc := { proc with fds := fds' }
                      st := s'.setReg (x 0) fd
            else if nr == Linux.sysBpf then
              let cmd := s'.getReg (x 0)
              let attrPtr := s'.getReg (x 1)
              let size := s'.getReg (x 2)
              if attrPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else if cmd == Linux.bpfMapCreate then
                if size < Linux.bpfMapAttrMinSize then
                  st := s'.setReg (x 0) (errnoValue einval)
                else
                  let mapType := (s'.mem.read32 attrPtr).toUInt64
                  let keySize := (s'.mem.read32 (attrPtr + 4)).toUInt64
                  let valueSize := (s'.mem.read32 (attrPtr + 8)).toUInt64
                  let maxEntries := (s'.mem.read32 (attrPtr + 12)).toUInt64
                  let mapFlags := (s'.mem.read32 (attrPtr + 16)).toUInt64
                  if mapType == 0 || mapType > Linux.bpfMapTypeMax then
                    st := s'.setReg (x 0) (errnoValue einval)
                  else if keySize == 0 || keySize > 8 then
                    st := s'.setReg (x 0) (errnoValue einval)
                  else if valueSize == 0 || valueSize > 8 then
                    st := s'.setReg (x 0) (errnoValue einval)
                  else if maxEntries == 0 || maxEntries > Linux.bpfMaxEntries then
                    st := s'.setReg (x 0) (errnoValue einval)
                  else if mapFlags != 0 then
                    st := s'.setReg (x 0) (errnoValue einval)
                  else
                    let id := proc.nextBpfId
                    let m : BpfMapState := {
                      id := id
                      mapType := mapType
                      keySize := keySize
                      valueSize := valueSize
                      maxEntries := maxEntries
                      frozen := false
                      entries := [] }
                    proc := { proc with
                      bpfMaps := proc.bpfMaps ++ [m]
                      nextBpfId := id + 1 }
                    let limit := (rlimitGet proc.rlimits rlimitNofile).cur.toNat
                    match proc.fds.alloc limit (.bpf id) false with
                    | none => st := s'.setReg (x 0) (errnoValue emfile)
                    | some (fd, fds') =>
                        proc := { proc with fds := fds' }
                        st := s'.setReg (x 0) fd
              else if cmd == Linux.bpfProgLoad then
                if size < Linux.bpfProgAttrMinSize then
                  st := s'.setReg (x 0) (errnoValue einval)
                else
                  let progType := (s'.mem.read32 attrPtr).toUInt64
                  let insnCnt := (s'.mem.read32 (attrPtr + 4)).toUInt64
                  let insnsPtr := s'.mem.read64 (attrPtr + 8)
                  if progType == 0 || progType > Linux.bpfProgTypeMax then
                    st := s'.setReg (x 0) (errnoValue einval)
                  else if insnCnt == 0 || insnCnt > Linux.bpfMaxInsns then
                    st := s'.setReg (x 0) (errnoValue einval)
                  else if insnsPtr == 0 then
                    st := s'.setReg (x 0) (errnoValue efault)
                  else
                    let id := proc.nextBpfId
                    let pr : BpfProgState := {
                      id := id
                      progType := progType
                      insnCount := insnCnt }
                    proc := { proc with
                      bpfProgs := proc.bpfProgs ++ [pr]
                      nextBpfId := id + 1 }
                    let limit := (rlimitGet proc.rlimits rlimitNofile).cur.toNat
                    match proc.fds.alloc limit (.bpf id) false with
                    | none => st := s'.setReg (x 0) (errnoValue emfile)
                    | some (fd, fds') =>
                        proc := { proc with fds := fds' }
                        st := s'.setReg (x 0) fd
              else if cmd == Linux.bpfMapLookupElem ||
                  cmd == Linux.bpfMapUpdateElem ||
                  cmd == Linux.bpfMapDeleteElem ||
                  cmd == Linux.bpfMapGetNextKey ||
                  cmd == Linux.bpfMapFreeze then
                if size < Linux.bpfMapAttrMinSize then
                  st := s'.setReg (x 0) (errnoValue einval)
                else
                  let mapFd := (s'.mem.read32 attrPtr).toUInt64
                  match proc.fds.lookup mapFd with
                  | none => st := s'.setReg (x 0) (errnoValue ebadf)
                  | some fdEntry =>
                      match fdEntry.kind with
                      | .bpf id =>
                          match proc.bpfMaps.find? (fun m => m.id == id) with
                          | none => st := s'.setReg (x 0) (errnoValue einval)
                          | some m =>
                              if cmd == Linux.bpfMapFreeze then
                                let m' := { m with frozen := true }
                                let mapBpfMaps := proc.bpfMaps.map
                                  (fun e => if e.id == id then m' else e)
                                proc := { proc with bpfMaps := mapBpfMaps }
                                st := s'.setReg (x 0) 0
                              else if cmd == Linux.bpfMapLookupElem then
                                let keyPtr := s'.mem.read64 (attrPtr + 8)
                                let valPtr := s'.mem.read64 (attrPtr + 16)
                                if keyPtr == 0 || valPtr == 0 then
                                  st := s'.setReg (x 0) (errnoValue efault)
                                else
                                  let key := s'.mem.read64 keyPtr
                                  match bpfEntryLookupR m.entries key with
                                  | none => st := s'.setReg (x 0) (errnoValue enoent)
                                  | some val =>
                                      let mem := s'.mem.write64 valPtr val
                                      st := { (s'.setReg (x 0) 0) with mem := mem }
                              else if cmd == Linux.bpfMapUpdateElem then
                                let keyPtr := s'.mem.read64 (attrPtr + 8)
                                let valPtr := s'.mem.read64 (attrPtr + 16)
                                let uflags := s'.mem.read64 (attrPtr + 24)
                                if keyPtr == 0 || valPtr == 0 then
                                  st := s'.setReg (x 0) (errnoValue efault)
                                else if uflags > Linux.bpfUpdateSupportedFlagsMask ||
                                    uflags == 3 then
                                  st := s'.setReg (x 0) (errnoValue einval)
                                else if m.frozen then
                                  st := s'.setReg (x 0) (errnoValue eperm)
                                else
                                  let key := s'.mem.read64 keyPtr
                                  let val := s'.mem.read64 valPtr
                                  let has := (bpfEntryLookupR m.entries key).isSome
                                  if uflags == Linux.bpfUpdateNoexist && has then
                                    st := s'.setReg (x 0) (errnoValue eexist)
                                  else if uflags == Linux.bpfUpdateExist && !has then
                                    st := s'.setReg (x 0) (errnoValue enoent)
                                  else if !has &&
                                      m.entries.length >= m.maxEntries.toNat then
                                    st := s'.setReg (x 0) (errnoValue enospc)
                                  else
                                    let entries' := bpfEntrySetR m.entries key val
                                    let m' := { m with entries := entries' }
                                    let mapBpfMaps := proc.bpfMaps.map
                                      (fun e => if e.id == id then m' else e)
                                    proc := { proc with bpfMaps := mapBpfMaps }
                                    st := s'.setReg (x 0) 0
                              else if cmd == Linux.bpfMapDeleteElem then
                                let keyPtr := s'.mem.read64 (attrPtr + 8)
                                if keyPtr == 0 then
                                  st := s'.setReg (x 0) (errnoValue efault)
                                else if m.frozen then
                                  st := s'.setReg (x 0) (errnoValue eperm)
                                else
                                  let key := s'.mem.read64 keyPtr
                                  if !(m.entries.any (fun e => e.1 == key)) then
                                    st := s'.setReg (x 0) (errnoValue enoent)
                                  else
                                    let entries' := m.entries.filter (fun e => e.1 != key)
                                    let m' := { m with entries := entries' }
                                    let mapBpfMaps := proc.bpfMaps.map
                                      (fun e => if e.id == id then m' else e)
                                    proc := { proc with bpfMaps := mapBpfMaps }
                                    st := s'.setReg (x 0) 0
                              else
                                let keyPtr := s'.mem.read64 (attrPtr + 8)
                                let nextPtr := s'.mem.read64 (attrPtr + 16)
                                if nextPtr == 0 then
                                  st := s'.setReg (x 0) (errnoValue efault)
                                else
                                  let prev := if keyPtr == 0 then 0
                                    else s'.mem.read64 keyPtr
                                  match bpfNextKeyR m.entries prev with
                                  | none => st := s'.setReg (x 0) (errnoValue enoent)
                                  | some nextKeyVal =>
                                      let mem := s'.mem.write64 nextPtr nextKeyVal
                                      st := { (s'.setReg (x 0) 0) with mem := mem }
                      | _ => st := s'.setReg (x 0) (errnoValue einval)
              else
                st := s'.setReg (x 0) (errnoValue einval)
            else if nr == Linux.sysMsgget then
              let key := s'.getReg (x 0)
              let flags := s'.getReg (x 1)
              if (flags &&& ~~~Linux.ipcGetFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let existing := if key == 0 then none else
                  proc.msgQueues.find? (fun q => q.key == key)
                match existing with
                | some q =>
                    if (flags &&& Linux.ipcCreat) != 0 &&
                        (flags &&& Linux.ipcExcl) != 0 then
                      st := s'.setReg (x 0) (errnoValue eexist)
                    else st := s'.setReg (x 0) q.id
                | none =>
                    if key != 0 && (flags &&& Linux.ipcCreat) == 0 then
                      st := s'.setReg (x 0) (errnoValue enoent)
                    else
                      let id := proc.nextMsgId
                      let q : MsgQueue := {
                        id := id
                        key := key
                        mode := flags &&& Linux.ipcModeMask
                        qbytes := Linux.msgQueueBytes
                        messages := [] }
                      proc := { proc with
                        msgQueues := proc.msgQueues ++ [q]
                        nextMsgId := id + 1 }
                      st := s'.setReg (x 0) id
            else if nr == Linux.sysMsgctl then
              let msqid := s'.getReg (x 0)
              let cmd := s'.getReg (x 1)
              let buf := s'.getReg (x 2)
              match proc.msgQueues.find? (fun q => q.id == msqid) with
              | none => st := s'.setReg (x 0) (errnoValue einval)
              | some q =>
                  if cmd == Linux.ipcRmid then
                    let queues' := proc.msgQueues.filter (fun e => e.id != msqid)
                    proc := { proc with msgQueues := queues' }
                    st := s'.setReg (x 0) 0
                  else if cmd == Linux.ipcStat then
                    if buf == 0 then
                      st := s'.setReg (x 0) (errnoValue efault)
                    else
                      let mem := s'.mem.write64 buf q.key
                      let mem := mem.write64 (buf + 8) q.mode
                      let mem := mem.write64 (buf + 16) q.qbytes
                      let mem := mem.write64 (buf + 24) (UInt64.ofNat q.messages.length)
                      st := { (s'.setReg (x 0) 0) with mem := mem }
                  else if cmd == Linux.ipcSet then
                    if buf == 0 then
                      st := s'.setReg (x 0) (errnoValue efault)
                    else
                      let mode := (s'.mem.read64 buf) &&& Linux.ipcModeMask
                      let q' := { q with mode := mode }
                      let queues' := proc.msgQueues.map
                        (fun e => if e.id == msqid then q' else e)
                      proc := { proc with msgQueues := queues' }
                      st := s'.setReg (x 0) 0
                  else
                    st := s'.setReg (x 0) (errnoValue einval)
            else if nr == Linux.sysMsgsnd then
              let msqid := s'.getReg (x 0)
              let msgp := s'.getReg (x 1)
              let msgsz := s'.getReg (x 2)
              let flags := s'.getReg (x 3)
              match proc.msgQueues.find? (fun q => q.id == msqid) with
              | none => st := s'.setReg (x 0) (errnoValue einval)
              | some q =>
                  if msgp == 0 then
                    st := s'.setReg (x 0) (errnoValue efault)
                  else if msgsz > Linux.msgMaxBytes then
                    st := s'.setReg (x 0) (errnoValue einval)
                  else if (flags &&& ~~~Linux.ipcNowait) != 0 then
                    st := s'.setReg (x 0) (errnoValue einval)
                  else
                    let mtype := s'.mem.read64 msgp
                    let queued := q.messages.foldl (fun acc m => acc + m.2.length) 0
                    if mtype == 0 then
                      st := s'.setReg (x 0) (errnoValue einval)
                    else if queued + msgsz.toNat > q.qbytes.toNat then
                      st := s'.setReg (x 0) (errnoValue eagain)
                    else
                      let payload := readBytesAtMemR s'.mem (msgp + 8) msgsz.toNat
                      let q' := { q with messages := q.messages ++ [(mtype, payload)] }
                      let queues' := proc.msgQueues.map
                        (fun e => if e.id == msqid then q' else e)
                      proc := { proc with msgQueues := queues' }
                      st := s'.setReg (x 0) 0
            else if nr == Linux.sysMsgrcv then
              let msqid := s'.getReg (x 0)
              let msgp := s'.getReg (x 1)
              let msgsz := s'.getReg (x 2)
              let msgtyp := s'.getReg (x 3)
              let flags := s'.getReg (x 4)
              match proc.msgQueues.find? (fun q => q.id == msqid) with
              | none => st := s'.setReg (x 0) (errnoValue einval)
              | some q =>
                  if msgp == 0 then
                    st := s'.setReg (x 0) (errnoValue efault)
                  else if (flags &&& ~~~(Linux.ipcNowait ||| Linux.msgNoerror |||
                      Linux.msgExcept)) != 0 then
                    st := s'.setReg (x 0) (errnoValue einval)
                  else
                    let pred := fun (m : UInt64 × List UInt8) =>
                      if msgtyp == 0 then true
                      else if msgtyp >= 0x8000000000000000 then
                        let mag := 0 - msgtyp
                        m.1 <= mag
                      else m.1 == msgtyp
                    match listTakeFirstR pred q.messages with
                    | none => st := s'.setReg (x 0) (errnoValue eagain)
                    | some ((mtype, payload), rest) =>
                        if msgsz.toNat < payload.length &&
                            (flags &&& Linux.msgNoerror) == 0 then
                          st := s'.setReg (x 0) (errnoValue e2big)
                        else
                          let takeLen := min msgsz.toNat payload.length
                          let chunk := payload.take takeLen
                          let mem := s'.mem.write64 msgp mtype
                          let mem := writeBytesAtMem mem (msgp + 8) chunk
                          let q' := { q with messages := rest }
                          let queues' := proc.msgQueues.map
                            (fun e => if e.id == msqid then q' else e)
                          proc := { proc with msgQueues := queues' }
                          st := { (s'.setReg (x 0) (UInt64.ofNat takeLen)) with mem := mem }
            else if nr == Linux.sysSemget then
              let key := s'.getReg (x 0)
              let nsems := s'.getReg (x 1)
              let flags := s'.getReg (x 2)
              if (flags &&& ~~~Linux.ipcGetFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let existing := if key == 0 then none else
                  proc.semSets.find? (fun ss => ss.key == key)
                match existing with
                | some ss =>
                    if (flags &&& Linux.ipcCreat) != 0 &&
                        (flags &&& Linux.ipcExcl) != 0 then
                      st := s'.setReg (x 0) (errnoValue eexist)
                    else if nsems > UInt64.ofNat ss.values.length then
                      st := s'.setReg (x 0) (errnoValue einval)
                    else st := s'.setReg (x 0) ss.id
                | none =>
                    if key != 0 && (flags &&& Linux.ipcCreat) == 0 then
                      st := s'.setReg (x 0) (errnoValue enoent)
                    else if nsems == 0 || nsems > Linux.semMaxCount then
                      st := s'.setReg (x 0) (errnoValue einval)
                    else
                      let id := proc.nextSemId
                      let vals := List.replicate nsems.toNat (0 : UInt64)
                      let ss : SemSet := {
                        id := id
                        key := key
                        mode := flags &&& Linux.ipcModeMask
                        values := vals }
                      proc := { proc with
                        semSets := proc.semSets ++ [ss]
                        nextSemId := id + 1 }
                      st := s'.setReg (x 0) id
            else if nr == Linux.sysSemctl then
              let semid := s'.getReg (x 0)
              let semnum := s'.getReg (x 1)
              let cmd := s'.getReg (x 2)
              let arg := s'.getReg (x 3)
              match proc.semSets.find? (fun ss => ss.id == semid) with
              | none => st := s'.setReg (x 0) (errnoValue einval)
              | some ss =>
                  if cmd == Linux.ipcRmid then
                    let sets' := proc.semSets.filter (fun e => e.id != semid)
                    proc := { proc with semSets := sets' }
                    st := s'.setReg (x 0) 0
                  else if cmd == Linux.ipcStat then
                    if arg == 0 then
                      st := s'.setReg (x 0) (errnoValue efault)
                    else
                      let mem := s'.mem.write64 arg ss.key
                      let mem := mem.write64 (arg + 8) ss.mode
                      let mem := mem.write64 (arg + 16) (UInt64.ofNat ss.values.length)
                      st := { (s'.setReg (x 0) 0) with mem := mem }
                  else if cmd == Linux.ipcSet then
                    if arg == 0 then
                      st := s'.setReg (x 0) (errnoValue efault)
                    else
                      let mode := (s'.mem.read64 arg) &&& Linux.ipcModeMask
                      let ss' := { ss with mode := mode }
                      let sets' := proc.semSets.map
                        (fun e => if e.id == semid then ss' else e)
                      proc := { proc with semSets := sets' }
                      st := s'.setReg (x 0) 0
                  else if cmd == Linux.semGetpid then
                    st := s'.setReg (x 0) proc.pid
                  else if cmd == Linux.semGetval then
                    match listGetR ss.values semnum.toNat with
                    | some v => st := s'.setReg (x 0) v
                    | none => st := s'.setReg (x 0) (errnoValue einval)
                  else if cmd == Linux.semSetval then
                    if semnum >= UInt64.ofNat ss.values.length then
                      st := s'.setReg (x 0) (errnoValue einval)
                    else if arg > Linux.semMaxValue then
                      st := s'.setReg (x 0) (errnoValue erange)
                    else
                      let vals' := listSetAtR ss.values semnum.toNat arg
                      let ss' := { ss with values := vals' }
                      let sets' := proc.semSets.map
                        (fun e => if e.id == semid then ss' else e)
                      proc := { proc with semSets := sets' }
                      st := s'.setReg (x 0) 0
                  else if cmd == Linux.semGetall then
                    if arg == 0 then
                      st := s'.setReg (x 0) (errnoValue efault)
                    else
                      let mem := writeU32ValuesR s'.mem arg ss.values
                      st := { (s'.setReg (x 0) 0) with mem := mem }
                  else if cmd == Linux.semSetall then
                    if arg == 0 then
                      st := s'.setReg (x 0) (errnoValue efault)
                    else
                      let vals := (List.range ss.values.length).map (fun i =>
                        (s'.mem.read32 (arg + UInt64.ofNat (i * 4))).toUInt64)
                      if vals.any (fun v => v > Linux.semMaxValue) then
                        st := s'.setReg (x 0) (errnoValue erange)
                      else
                        let ss' := { ss with values := vals }
                        let sets' := proc.semSets.map
                          (fun e => if e.id == semid then ss' else e)
                        proc := { proc with semSets := sets' }
                        st := s'.setReg (x 0) 0
                  else if cmd == Linux.semGetncnt || cmd == Linux.semGetzcnt then
                    if semnum >= UInt64.ofNat ss.values.length then
                      st := s'.setReg (x 0) (errnoValue einval)
                    else st := s'.setReg (x 0) 0
                  else
                    st := s'.setReg (x 0) (errnoValue einval)
            else if nr == Linux.sysSemtimedop || nr == Linux.sysSemop ||
                nr == Linux.sysSemtimedopTime64 then
              let semid := s'.getReg (x 0)
              let sops := s'.getReg (x 1)
              let nsops := s'.getReg (x 2)
              match proc.semSets.find? (fun ss => ss.id == semid) with
              | none => st := s'.setReg (x 0) (errnoValue einval)
              | some ss =>
                  if nsops == 0 then
                    st := s'.setReg (x 0) (errnoValue einval)
                  else if nsops > Linux.semMaxOps then
                    st := s'.setReg (x 0) (errnoValue e2big)
                  else if sops == 0 then
                    st := s'.setReg (x 0) (errnoValue efault)
                  else
                    let result : Except UInt64 (List UInt64) :=
                      (List.range nsops.toNat).foldl (fun acc i =>
                        match acc with
                        | .error e => .error e
                        | .ok vals =>
                            let base := sops + UInt64.ofNat (i * Linux.semBufSize.toNat)
                            let snum := (s'.mem.read32
                              (base + Linux.semBufNumOffset)).toUInt64
                            let raw := (s'.mem.read32
                              (base + Linux.semBufOpOffset)).toUInt64
                            match listGetR vals snum.toNat with
                            | none => .error einval
                            | some val =>
                                if raw == 0 then
                                  if val == 0 then .ok vals else .error eagain
                                else if raw >= 0x80000000 then
                                  let dec := 0x100000000 - raw
                                  if val < dec then .error eagain
                                  else .ok (listSetAtR vals snum.toNat (val - dec))
                                else
                                  if val + raw > Linux.semMaxValue then
                                    .error eagain
                                  else .ok (listSetAtR vals snum.toNat (val + raw)))
                        (.ok ss.values)
                    match result with
                    | .error e => st := s'.setReg (x 0) (errnoValue e)
                    | .ok vals' =>
                        let ss' := { ss with values := vals' }
                        let sets' := proc.semSets.map
                          (fun e => if e.id == semid then ss' else e)
                        proc := { proc with semSets := sets' }
                        st := s'.setReg (x 0) 0
            else if nr == Linux.sysShmget then
              let key := s'.getReg (x 0)
              let size := s'.getReg (x 1)
              let flags := s'.getReg (x 2)
              if (flags &&& ~~~Linux.ipcGetFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let existing := if key == 0 then none else
                  proc.shmSegs.find? (fun seg => seg.key == key)
                match existing with
                | some seg =>
                    if (flags &&& Linux.ipcCreat) != 0 &&
                        (flags &&& Linux.ipcExcl) != 0 then
                      st := s'.setReg (x 0) (errnoValue eexist)
                    else st := s'.setReg (x 0) seg.id
                | none =>
                    if key != 0 && (flags &&& Linux.ipcCreat) == 0 then
                      st := s'.setReg (x 0) (errnoValue enoent)
                    else if size == 0 || size > Linux.shmMaxSize then
                      st := s'.setReg (x 0) (errnoValue einval)
                    else
                      let id := proc.nextShmId
                      let seg : ShmSeg := {
                        id := id
                        key := key
                        size := size
                        mode := flags &&& Linux.ipcModeMask }
                      proc := { proc with
                        shmSegs := proc.shmSegs ++ [seg]
                        nextShmId := id + 1 }
                      st := s'.setReg (x 0) id
            else if nr == Linux.sysShmctl then
              let shmid := s'.getReg (x 0)
              let cmd := s'.getReg (x 1)
              let buf := s'.getReg (x 2)
              match proc.shmSegs.find? (fun seg => seg.id == shmid) with
              | none => st := s'.setReg (x 0) (errnoValue einval)
              | some seg =>
                  if cmd == Linux.ipcRmid then
                    proc := { proc with
                      shmSegs := proc.shmSegs.filter (fun e => e.id != shmid)
                      shmAttaches := proc.shmAttaches.filter (fun e => e.2.2 != shmid) }
                    st := s'.setReg (x 0) 0
                  else if cmd == Linux.ipcStat then
                    if buf == 0 then
                      st := s'.setReg (x 0) (errnoValue efault)
                    else
                      let mem := s'.mem.write64 buf seg.key
                      let mem := mem.write64 (buf + 8) seg.size
                      let mem := mem.write64 (buf + 16) seg.mode
                      st := { (s'.setReg (x 0) 0) with mem := mem }
                  else if cmd == Linux.ipcSet then
                    if buf == 0 then
                      st := s'.setReg (x 0) (errnoValue efault)
                    else
                      let mode := (s'.mem.read64 buf) &&& Linux.ipcModeMask
                      let seg' := { seg with mode := mode }
                      let segs' := proc.shmSegs.map
                        (fun e => if e.id == shmid then seg' else e)
                      proc := { proc with shmSegs := segs' }
                      st := s'.setReg (x 0) 0
                  else
                    st := s'.setReg (x 0) (errnoValue einval)
            else if nr == Linux.sysShmat then
              let shmid := s'.getReg (x 0)
              let flags := s'.getReg (x 2)
              match proc.shmSegs.find? (fun seg => seg.id == shmid) with
              | none => st := s'.setReg (x 0) (errnoValue einval)
              | some _ =>
                  if (flags &&& ~~~Linux.shmRdonly) != 0 then
                    st := s'.setReg (x 0) (errnoValue einval)
                  else
                    let addr := Linux.shmAttachBase + shmid * Linux.shmAttachStride
                    let attaches' := proc.shmAttaches ++ [(proc.pid, addr, shmid)]
                    proc := { proc with shmAttaches := attaches' }
                    st := s'.setReg (x 0) addr
            else if nr == Linux.sysShmdt then
              let shmaddr := s'.getReg (x 0)
              if !(proc.shmAttaches.any (fun e =>
                  e.1 == proc.pid && e.2.1 == shmaddr)) then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let attaches' := proc.shmAttaches.filter (fun e =>
                  !(e.1 == proc.pid && e.2.1 == shmaddr))
                proc := { proc with shmAttaches := attaches' }
                st := s'.setReg (x 0) 0
            else if nr == Linux.sysChroot then
              let pathPtr := s'.getReg (x 0)
              if proc.euid != 0 then
                st := s'.setReg (x 0) (errnoValue eperm)
              else if pathPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                match readCStringMem s'.mem pathPtr with
                | none => st := s'.setReg (x 0) (errnoValue efault)
                | some raw =>
                    if raw == "" then
                      st := s'.setReg (x 0) (errnoValue enoent)
                    else
                      let resolved := resolvePathR proc.cwd symlinks raw
                      if resolved == "" then
                        st := s'.setReg (x 0) (errnoValue enoent)
                      else if dirExistsR dirs resolved then
                        proc := { proc with chrootPath := resolved }
                        st := s'.setReg (x 0) 0
                      else if pathExistsForDir fsFiles dirs symlinks resolved then
                        st := s'.setReg (x 0) (errnoValue enotdir)
                      else
                        st := s'.setReg (x 0) (errnoValue enoent)
            else if nr == Linux.sysPivotRoot then
              let newRootPtr := s'.getReg (x 0)
              let putOldPtr := s'.getReg (x 1)
              if proc.euid != 0 then
                st := s'.setReg (x 0) (errnoValue eperm)
              else if newRootPtr == 0 || putOldPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                match readCStringMem s'.mem newRootPtr,
                      readCStringMem s'.mem putOldPtr with
                | some newRaw, some oldRaw =>
                    if newRaw == "" || oldRaw == "" then
                      st := s'.setReg (x 0) (errnoValue enoent)
                    else
                      let newPath := resolvePathR proc.cwd symlinks newRaw
                      let oldPath := resolvePathR proc.cwd symlinks oldRaw
                      if newPath == "" || oldPath == "" then
                        st := s'.setReg (x 0) (errnoValue enoent)
                      else if newPath == oldPath then
                        st := s'.setReg (x 0) (errnoValue einval)
                      else if !dirExistsR dirs newPath then
                        if pathExistsForDir fsFiles dirs symlinks newPath then
                          st := s'.setReg (x 0) (errnoValue enotdir)
                        else st := s'.setReg (x 0) (errnoValue enoent)
                      else if !dirExistsR dirs oldPath then
                        if pathExistsForDir fsFiles dirs symlinks oldPath then
                          st := s'.setReg (x 0) (errnoValue enotdir)
                        else st := s'.setReg (x 0) (errnoValue enoent)
                      else
                        proc := { proc with chrootPath := newPath }
                        st := s'.setReg (x 0) 0
                | _, _ => st := s'.setReg (x 0) (errnoValue efault)
            else if nr == Linux.sysSetns then
              let fd := s'.getReg (x 0)
              let flags := s'.getReg (x 1)
              if proc.euid != 0 then
                st := s'.setReg (x 0) (errnoValue eperm)
              else if flags != 0 &&
                  (flags &&& ~~~Linux.unshareSupportedNsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if flags != 0 && (flags &&& (flags - 1)) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                match proc.fds.lookup fd with
                | none => st := s'.setReg (x 0) (errnoValue ebadf)
                | some _ =>
                    proc := { proc with nsMask := proc.nsMask ||| flags }
                    st := s'.setReg (x 0) 0
            else if nr == Linux.sysPtrace then
              let req := s'.getReg (x 0)
              let targetPid := s'.getReg (x 1)
              let addr := s'.getReg (x 2)
              let data := s'.getReg (x 3)
              if !Linux.ptraceRequestValid req then
                st := s'.setReg (x 0) (errnoValue eio)
              else if req == Linux.ptraceTraceme then
                let tracer := if proc.parentPid == 0 then proc.pid else proc.parentPid
                proc := { proc with ptraceTracer := tracer }
                st := s'.setReg (x 0) 0
              else if targetPid == 0 then
                st := s'.setReg (x 0) (errnoValue esrch)
              else
                match findProcess? processes targetPid with
                | none => st := s'.setReg (x 0) (errnoValue esrch)
                | some target =>
                    if proc.euid != 0 && proc.euid != target.euid &&
                        target.ptraceTracer != proc.pid then
                      st := s'.setReg (x 0) (errnoValue eperm)
                    else if req == Linux.ptraceAttach ||
                        req == Linux.ptraceSeize then
                      if targetPid == proc.pid then
                        st := s'.setReg (x 0) (errnoValue eperm)
                      else
                        processes := propagateVm processes
                          { target with ptraceTracer := proc.pid }
                        st := s'.setReg (x 0) 0
                    else if req == Linux.ptraceDetach then
                      if target.ptraceTracer != proc.pid then
                        st := s'.setReg (x 0) (errnoValue esrch)
                      else if targetPid == proc.pid then
                        proc := { proc with ptraceTracer := 0 }
                        st := s'.setReg (x 0) 0
                      else
                        processes := propagateVm processes
                          { target with ptraceTracer := 0 }
                        st := s'.setReg (x 0) 0
                    else if req == Linux.ptraceCont || req == Linux.ptraceKill then
                      if target.ptraceTracer != proc.pid then
                        st := s'.setReg (x 0) (errnoValue esrch)
                      else if req == Linux.ptraceKill then
                        if targetPid == proc.pid then
                          proc := { proc with ptraceTracer := 0 }
                        else
                          processes := propagateVm processes
                            { target with ptraceTracer := 0 }
                        st := s'.setReg (x 0) 0
                      else
                        st := s'.setReg (x 0) 0
                    else if req == Linux.ptracePeekText ||
                        req == Linux.ptracePeekData then
                      if target.ptraceTracer != proc.pid then
                        st := s'.setReg (x 0) (errnoValue esrch)
                      else if (addr &&& 7) != 0 then
                        st := s'.setReg (x 0) (errnoValue eio)
                      else
                        let readMem := if targetPid == proc.pid then s'.mem else target.mem
                        st := s'.setReg (x 0) (readMem.read64 addr)
                    else
                      if target.ptraceTracer != proc.pid then
                        st := s'.setReg (x 0) (errnoValue esrch)
                      else if (addr &&& 7) != 0 then
                        st := s'.setReg (x 0) (errnoValue eio)
                      else if targetPid == proc.pid then
                        let mem := st.mem.write64 addr data
                        st := { (s'.setReg (x 0) 0) with mem := mem }
                      else
                        let mem := target.mem.write64 addr data
                        processes := propagateVm processes { target with mem := mem }
                        st := s'.setReg (x 0) 0
            else if nr == Linux.sysSyslog then
              let action := s'.getReg (x 0)
              let buf := s'.getReg (x 1)
              let len := s'.getReg (x 2)
              if proc.euid != 0 then
                st := s'.setReg (x 0) (errnoValue eperm)
              else if !Linux.syslogActionValid action then
                st := s'.setReg (x 0) (errnoValue einval)
              else if action == Linux.syslogActionClose ||
                  action == Linux.syslogActionOpen then
                st := s'.setReg (x 0) 0
              else if action == Linux.syslogActionConsoleOff then
                proc := { proc with consoleLevel := 0 }
                st := s'.setReg (x 0) 0
              else if action == Linux.syslogActionConsoleOn then
                proc := { proc with consoleLevel := 7 }
                st := s'.setReg (x 0) 0
              else if action == Linux.syslogActionConsoleLevel then
                if len < 1 || len > 8 then
                  st := s'.setReg (x 0) (errnoValue einval)
                else
                  proc := { proc with consoleLevel := len }
                  st := s'.setReg (x 0) 0
              else if action == Linux.syslogActionClear then
                proc := { proc with syslogData := [] }
                st := s'.setReg (x 0) 0
              else if action == Linux.syslogActionSizeUnread then
                st := s'.setReg (x 0) (UInt64.ofNat proc.syslogData.length)
              else if action == Linux.syslogActionSizeBuffer then
                st := s'.setReg (x 0) Linux.syslogBufferCapacity
              else if buf == 0 && len > 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let n := min len (UInt64.ofNat proc.syslogData.length)
                let chunk := proc.syslogData.take n.toNat
                let mem := writeBytesAtMem s'.mem buf chunk
                let data' :=
                  if action == Linux.syslogActionReadAll then proc.syslogData
                  else if action == Linux.syslogActionReadClear then []
                  else proc.syslogData.drop n.toNat
                proc := { proc with syslogData := data' }
                st := { (s'.setReg (x 0) n) with mem := mem }
            else if nr == Linux.sysQuotactl then
              let cmd := s'.getReg (x 0)
              let specialPtr := s'.getReg (x 1)
              let id := s'.getReg (x 2)
              let addr := s'.getReg (x 3)
              if proc.euid != 0 then
                st := s'.setReg (x 0) (errnoValue eperm)
              else if specialPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else if !Linux.quotaCmdValid cmd then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let base := cmd >>> Linux.quotaCmdShift
                if base == Linux.quotaSync then
                  st := s'.setReg (x 0) 0
                else if base == Linux.quotaOn then
                  proc := { proc with
                    quotaEnabled := true
                    quotaId := id }
                  st := s'.setReg (x 0) 0
                else if base == Linux.quotaOff then
                  proc := { proc with quotaEnabled := false }
                  st := s'.setReg (x 0) 0
                else if base == Linux.quotaGetInfo ||
                    base == Linux.quotaSetInfo then
                  if addr == 0 then
                    st := s'.setReg (x 0) (errnoValue efault)
                  else st := s'.setReg (x 0) 0
                else if base == Linux.quotaSetQuota then
                  if addr == 0 then
                    st := s'.setReg (x 0) (errnoValue efault)
                  else
                    proc := { proc with quotaId := s'.mem.read64 addr }
                    st := s'.setReg (x 0) 0
                else
                  if addr == 0 then
                    st := s'.setReg (x 0) (errnoValue efault)
                  else
                    let mem := (s'.mem.write64 addr proc.quotaId).write64
                      (addr + 8) (if proc.quotaEnabled then 1 else 0)
                    st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysKexecLoad then
              let entry := s'.getReg (x 0)
              let nrSegments := s'.getReg (x 1)
              let segments := s'.getReg (x 2)
              let flags := s'.getReg (x 3)
              if proc.euid != 0 then
                st := s'.setReg (x 0) (errnoValue eperm)
              else if (flags &&& ~~~(Linux.kexecLoadFlagsMask |||
                  Linux.kexecArchMask)) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let arch := flags &&& Linux.kexecArchMask
                if arch != 0 && arch != Linux.kexecArchAarch64 then
                  st := s'.setReg (x 0) (errnoValue einval)
                else if nrSegments == 0 || nrSegments > Linux.kexecMaxSegments then
                  st := s'.setReg (x 0) (errnoValue einval)
                else if segments == 0 then
                  st := s'.setReg (x 0) (errnoValue efault)
                else if entry == 0 then
                  st := s'.setReg (x 0) (errnoValue einval)
                else
                  proc := { proc with kexecLoaded := true }
                  st := s'.setReg (x 0) 0
            else if nr == Linux.sysKexecFileLoad then
              let kernelFd := s'.getReg (x 0)
              let initrdFd := s'.getReg (x 1)
              let cmdlineLen := s'.getReg (x 2)
              let cmdlinePtr := s'.getReg (x 3)
              let flags := s'.getReg (x 4)
              if proc.euid != 0 then
                st := s'.setReg (x 0) (errnoValue eperm)
              else if (flags &&& ~~~Linux.kexecFileSupportedFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if kernelFd >= 0x8000000000000000 then
                st := s'.setReg (x 0) (errnoValue ebadf)
              else
                match proc.fds.lookup kernelFd with
                | none => st := s'.setReg (x 0) (errnoValue ebadf)
                | some _ =>
                    let initrdOk := initrdFd == 0xFFFFFFFFFFFFFFFF ||
                      (proc.fds.lookup initrdFd).isSome
                    if !initrdOk then
                      st := s'.setReg (x 0) (errnoValue ebadf)
                    else if cmdlineLen != 0 && cmdlinePtr == 0 then
                      st := s'.setReg (x 0) (errnoValue efault)
                    else
                      proc := { proc with kexecFileLoaded := true }
                      st := s'.setReg (x 0) 0
            else if nr == Linux.sysInitModule then
              let imagePtr := s'.getReg (x 0)
              let len := s'.getReg (x 1)
              let paramPtr := s'.getReg (x 2)
              if proc.euid != 0 then
                st := s'.setReg (x 0) (errnoValue eperm)
              else if imagePtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else if len == 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if paramPtr != 0 && (readCStringMem s'.mem paramPtr).isNone then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let name := s!"module{proc.nextModuleId}"
                proc := { proc with
                  modules := proc.modules ++ [(name, 0)]
                  nextModuleId := proc.nextModuleId + 1 }
                st := s'.setReg (x 0) 0
            else if nr == Linux.sysFinitModule then
              let fd := s'.getReg (x 0)
              let paramPtr := s'.getReg (x 1)
              let flags := s'.getReg (x 2)
              if proc.euid != 0 then
                st := s'.setReg (x 0) (errnoValue eperm)
              else if (flags &&& ~~~Linux.moduleInitSupportedFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if paramPtr != 0 && (readCStringMem s'.mem paramPtr).isNone then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                match proc.fds.lookup fd with
                | none => st := s'.setReg (x 0) (errnoValue ebadf)
                | some entry =>
                    match entry.kind with
                    | .file fileId =>
                        match openFileLookup? openFiles fileId with
                        | none => st := s'.setReg (x 0) (errnoValue ebadf)
                        | some desc =>
                            if desc.path == "" then
                              st := s'.setReg (x 0) (errnoValue enoent)
                            else if proc.modules.any (fun e => e.1 == desc.path) then
                              st := s'.setReg (x 0) (errnoValue eexist)
                            else
                              let modules' := proc.modules ++ [(desc.path, flags)]
                              proc := { proc with modules := modules' }
                              st := s'.setReg (x 0) 0
                    | _ => st := s'.setReg (x 0) (errnoValue ebadf)
            else if nr == Linux.sysDeleteModule then
              let namePtr := s'.getReg (x 0)
              let flags := s'.getReg (x 1)
              if proc.euid != 0 then
                st := s'.setReg (x 0) (errnoValue eperm)
              else if (flags &&& ~~~Linux.deleteModuleSupportedFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if namePtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                match readCStringMem s'.mem namePtr with
                | none => st := s'.setReg (x 0) (errnoValue efault)
                | some name =>
                    if name == "" then
                      st := s'.setReg (x 0) (errnoValue einval)
                    else if !(proc.modules.any (fun e => e.1 == name)) then
                      st := s'.setReg (x 0) (errnoValue enoent)
                    else
                      let modules' := proc.modules.filter (fun e => e.1 != name)
                      proc := { proc with modules := modules' }
                      st := s'.setReg (x 0) 0
            else if nr == Linux.sysMovePages then
              let targetPid := s'.getReg (x 0)
              let count := s'.getReg (x 1)
              let pagesPtr := s'.getReg (x 2)
              let nodesPtr := s'.getReg (x 3)
              let statusPtr := s'.getReg (x 4)
              let flags := s'.getReg (x 5)
              if (flags &&& ~~~Linux.movePagesSupportedFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let tid := if targetPid == 0 then proc.pid else targetPid
                match findProcess? processes tid with
                | none => st := s'.setReg (x 0) (errnoValue esrch)
                | some target =>
                    if proc.euid != 0 && proc.euid != target.euid then
                      st := s'.setReg (x 0) (errnoValue eperm)
                    else if count > Linux.movePagesMaxCount then
                      st := s'.setReg (x 0) (errnoValue einval)
                    else if count == 0 then
                      st := s'.setReg (x 0) 0
                    else if pagesPtr == 0 || statusPtr == 0 then
                      st := s'.setReg (x 0) (errnoValue efault)
                    else
                      let result := (List.range count.toNat).foldl
                        (fun (acc : Option Memory) (i : Nat) =>
                          match acc with
                          | none => none
                          | some mem =>
                              if nodesPtr != 0 &&
                                  (s'.mem.read32
                                    (nodesPtr + UInt64.ofNat (i * 4))).toUInt64 >=
                                      Linux.movePagesMaxNode then
                                none
                              else
                                some (mem.write32
                                  (statusPtr + UInt64.ofNat (i * 4)) 0))
                        (some s'.mem)
                      match result with
                      | none => st := s'.setReg (x 0) (errnoValue einval)
                      | some mem' =>
                          st := { (s'.setReg (x 0) 0) with mem := mem' }
            else if nr == Linux.sysSetMempolicy then
              let mode := s'.getReg (x 0)
              let nodemask := s'.getReg (x 1)
              let maxnode := s'.getReg (x 2)
              if !mempolicyModeValidR mode then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                match mempolicyNodesForR s'.mem mode nodemask maxnode with
                | .error e => st := s'.setReg (x 0) (errnoValue e)
                | .ok mask =>
                    proc := { proc with mempolicyMode := mode,
                                          mempolicyNodes := mask }
                    st := s'.setReg (x 0) 0
            else if nr == Linux.sysGetMempolicy then
              let modePtr := s'.getReg (x 0)
              let nodemaskPtr := s'.getReg (x 1)
              let maxnode := s'.getReg (x 2)
              let flags := s'.getReg (x 4)
              if flags != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if modePtr == 0 && nodemaskPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else if nodemaskPtr != 0 &&
                  (maxnode == 0 || maxnode > Linux.mempolicyMaxNode) then
                st := s'.setReg (x 0) (errnoValue einval)
              else if nodemaskPtr == 0 && maxnode != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let mem := s'.mem
                let mem :=
                  if modePtr != 0 then mem.write32 modePtr proc.mempolicyMode.toUInt32
                  else mem
                let mem :=
                  if nodemaskPtr != 0 then
                    mem.write64 nodemaskPtr
                      (proc.mempolicyNodes &&& mempolicyAllowedMaskR maxnode)
                  else mem
                st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysMbind then
              let addr := s'.getReg (x 0)
              let len := s'.getReg (x 1)
              let mode := s'.getReg (x 2)
              let nodemask := s'.getReg (x 3)
              let maxnode := s'.getReg (x 4)
              let flags := s'.getReg (x 5)
              if (addr &&& 0xFFF) != 0 || len == 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if (flags &&& ~~~Linux.mpolMFSupportedFlagsMask) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if !mempolicyModeValidR mode then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                match mempolicyNodesForR s'.mem mode nodemask maxnode with
                | .error e => st := s'.setReg (x 0) (errnoValue e)
                | .ok mask =>
                    proc := { proc with mbindStart := addr, mbindLen := len,
                                          mbindMode := mode, mbindNodes := mask,
                                          mbindFlags := flags }
                    st := s'.setReg (x 0) 0
            else if nr == Linux.sysFutexWaitv then
              let waiters := s'.getReg (x 0)
              let count := s'.getReg (x 1)
              let flags := s'.getReg (x 2)
              let timeout := s'.getReg (x 3)
              let clockid := s'.getReg (x 4)
              if flags != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if clockid != 0 && clockid != 1 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if count == 0 || count > futexWaitvMax then
                st := s'.setReg (x 0) (errnoValue einval)
              else if waiters == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let timeoutValid :=
                  if timeout == 0 then true
                  else s'.mem.read64 (timeout + 8) < 1000000000
                if !timeoutValid then
                  st := s'.setReg (x 0) (errnoValue einval)
                else
                  let zeroTimeout :=
                    if timeout == 0 then false
                    else s'.mem.read64 timeout == 0 &&
                      s'.mem.read64 (timeout + 8) == 0
                  let mut errCode : UInt64 := 0
                  let mut matched := true
                  for i in [:count.toNat] do
                    let base := waiters + UInt64.ofNat (i * futexWaitvSize)
                    let expected := s'.mem.read64 base
                    let uaddr := s'.mem.read64 (base + 8)
                    let metaWord := s'.mem.read64 (base + 16)
                    let wflags := metaWord &&& 0xFFFFFFFF
                    let reserved := metaWord >>> 32
                    if (wflags &&& ~~~(futex2SizeMask ||| futex2Private)) != 0 ||
                        (wflags &&& futex2SizeMask) != futex2SizeU32 || reserved != 0 then
                      if errCode == 0 then errCode := einval
                    else if matched && s'.mem.read32 uaddr != expected.toUInt32 then
                      matched := false
                  if errCode != 0 then
                    st := s'.setReg (x 0) (errnoValue errCode)
                  else if !matched then
                    st := s'.setReg (x 0) (errnoValue eagain)
                  else if zeroTimeout then
                    st := s'.setReg (x 0) (errnoValue etimedout)
                  else
                    let firstAddr := s'.mem.read64 (waiters + 8)
                    waitOn := some (firstAddr, 0xFFFFFFFF)
                    threadRestartPc := some (s'.pc - 4)
                    st := s'
            else if nr == Linux.sysFutex || nr == Linux.sysFutexTime64 then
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
              if signo >= 64 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let targets := runnerKillTargets processes t0.pid proc.pgid pid
                if targets.isEmpty then
                  st := s'.setReg (x 0) (errnoValue esrch)
                else
                  if signo != 0 then
                    let signoNat := signo.toNat
                    let info : SigInfo := {}
                    for targetPid in targets do
                      match findProcess? processes targetPid with
                      | none => pure ()
                      | some target =>
                          let pending := target.groupPending ||| sigBit signoNat
                          let target' :=
                            if isRunnerRtSigno signoNat then
                              { target with groupPending := pending,
                                            groupQueue := enqueueSigInfo target.groupQueue signoNat info }
                            else
                              { target with groupPending := pending,
                                            groupMeta := installSigInfo target.groupMeta signoNat info }
                          if targetPid == t0.pid then proc := target'
                          else processes := updateProcess processes target'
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
                    let tj := threads[j]!
                    if tgid != 0 && tgid != tj.pid then
                      st := s'.setReg (x 0) (errnoValue esrch)
                    else
                      if j == idx then
                        threadSignals := threadSignals.raise signoNat
                        if isRunnerRtSigno signoNat then
                          threadSigQueue := enqueueSigInfo threadSigQueue signoNat info
                        else
                          threadSigMeta := installSigInfo threadSigMeta signoNat info
                      else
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
              if signo >= 64 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if signo == 0 then
                st := s'.setReg (x 0) 0
              else
                let signoNat := signo.toNat
                let payload := readSigInfoPayload s'.mem uinfo
                let info : SigInfo := { payload := payload }
                let targetPid := if pid == 0 then t0.pid else pid
                match findProcess? processes targetPid with
                | none => st := s'.setReg (x 0) (errnoValue esrch)
                | some target =>
                    let pending := target.groupPending ||| sigBit signoNat
                    let target' :=
                      if isRunnerRtSigno signoNat then
                        { target with groupPending := pending,
                                      groupQueue := enqueueSigInfo target.groupQueue signoNat info }
                      else
                        { target with groupPending := pending,
                                      groupMeta := installSigInfo target.groupMeta signoNat info }
                    if targetPid == t0.pid then proc := target'
                    else processes := updateProcess processes target'
                    st := s'.setReg (x 0) 0
            else if nr == Linux.sysRtTgsigqueueinfo then
              let tgid := s'.getReg (x 0)
              let tid := s'.getReg (x 1)
              let signo := s'.getReg (x 2)
              let uinfo := s'.getReg (x 3)
              if signo >= 64 then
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
                    let tj := threads[j]!
                    if tgid != 0 && tgid != tj.pid then
                      st := s'.setReg (x 0) (errnoValue esrch)
                    else
                      if j == idx then
                        threadSignals := threadSignals.raise signoNat
                        if isRunnerRtSigno signoNat then
                          threadSigQueue := enqueueSigInfo threadSigQueue signoNat info
                        else
                          threadSigMeta := installSigInfo threadSigMeta signoNat info
                      else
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
            else if nr == Linux.sysRtSigsuspend then
              let maskPtr := s'.getReg (x 0)
              let sigsetsize := s'.getReg (x 1)
              if sigsetsize != 8 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if maskPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let oldMask := threadSignals.blocked
                let newMask := (s'.mem.read64 maskPtr) &&&
                  ~~~(sigBit sigKill ||| sigBit sigStop)
                threadSignals := { threadSignals with blocked := newMask }
                sigsuspends := (sigsuspends.filter (fun e => e.1 != t0.tid)) ++
                  [(t0.tid, oldMask, true)]
                st := s'.setReg (x 0) (errnoValue eintr)
            else if nr == Linux.sysRtSigpending then
              let setPtr := s'.getReg (x 0)
              let sigsetsize := s'.getReg (x 1)
              if sigsetsize != 8 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if setPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let pending := (threadSignals.pending ||| proc.groupPending) &&& threadSignals.blocked
                let mem := s'.mem.write64 setPtr pending
                st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysRtSigtimedwait || nr == Linux.sysRtSigtimedwaitTime64 then
              let setPtr := s'.getReg (x 0)
              let infoPtr := s'.getReg (x 1)
              let timeoutPtr := s'.getReg (x 2)
              let sigsetsize := s'.getReg (x 3)
              if sigsetsize != 8 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if setPtr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let setMask := s'.mem.read64 setPtr
                let timeoutNsOpt : Option UInt64 :=
                  if timeoutPtr == 0 then none
                  else timespecNsR (s'.mem.read64 timeoutPtr) (s'.mem.read64 (timeoutPtr + 8))
                if timeoutPtr != 0 && timeoutNsOpt.isNone then
                  st := s'.setReg (x 0) (errnoValue einval)
                else
                  match consumeTimedWaitR proc threadSignals s'.mem setMask infoPtr with
                  | some (p1, sigs1, mem1, r) =>
                      proc := p1
                      threadSignals := sigs1
                      st := { (s'.setReg (x 0) r) with mem := mem1 }
                  | none =>
                      if timeoutPtr != 0 && timeoutNsOpt == some 0 then
                        st := s'.setReg (x 0) (errnoValue eagain)
                      else
                        let target :=
                          match timeoutNsOpt with
                          | some ns =>
                              if virtualNs > 0xFFFFFFFFFFFFFFFF - ns then 0xFFFFFFFFFFFFFFFF
                              else virtualNs + ns
                          | none =>
                              match earliestItimerDeadlineR proc virtualNs with
                              | some d => d
                              | none => virtualNs
                        let (pAdv, vAdv) := advanceRunnerVirtual proc realtimeBaseNs virtualNs target
                        proc := pAdv
                        virtualNs := vAdv
                        match consumeTimedWaitR proc threadSignals s'.mem setMask infoPtr with
                        | some (p1, sigs1, mem1, r) =>
                            proc := p1
                            threadSignals := sigs1
                            st := { (s'.setReg (x 0) r) with mem := mem1 }
                        | none => st := s'.setReg (x 0) (errnoValue eagain)
            else if nr == Linux.sysRtSigaction then
              let signo := (s'.getReg (x 0)).toNat
              let act := s'.getReg (x 1)
              let oldact := s'.getReg (x 2)
              if signo == 0 || signo >= 64 then
                st := s'.setReg (x 0) (UInt64.ofNat (-22 : Int).toNat)
              else
                let oldAct := signalActionFor proc.handlers signo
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
                  proc := { proc with handlers := installSignalAction proc.handlers signo action }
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
              let savedSusp := sigsuspends.find? (fun e => e.1 == t0.tid)
              let finalBlocked :=
                match savedSusp with
                | some e => e.2.1
                | none => blockedRestored
              match savedSusp with
              | some _ => sigsuspends := sigsuspends.filter (fun e => e.1 != t0.tid)
              | none => pure ()
              threadSignals := { threadSignals with blocked := finalBlocked }
              st := stRestored
            else if nr == Linux.sysSettimeofday then
              let tv := s'.getReg (x 0)
              let tz := s'.getReg (x 1)
              if proc.euid != 0 then
                st := s'.setReg (x 0) (errnoValue eperm)
              else if tv != 0 then
                match timevalToNsR (s'.mem.read64 tv) (s'.mem.read64 (tv + 8)) with
                | none => st := s'.setReg (x 0) (errnoValue einval)
                | some newNs =>
                    realtimeBaseNs := if newNs >= virtualNs then newNs - virtualNs else 0
                    let mem := if tz != 0 then s'.mem.write64 tz 0 else s'.mem
                    st := { (s'.setReg (x 0) 0) with mem := mem }
              else
                let mem := if tz != 0 then s'.mem.write64 tz 0 else s'.mem
                st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysClockSettime || nr == Linux.sysClockSettime64 then
              let clockid := s'.getReg (x 0)
              let ts := s'.getReg (x 1)
              if proc.euid != 0 then
                st := s'.setReg (x 0) (errnoValue eperm)
              else if clockid != clockRealtime then
                st := s'.setReg (x 0) (errnoValue einval)
              else if ts == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                match timespecNsR (s'.mem.read64 ts) (s'.mem.read64 (ts + 8)) with
                | none => st := s'.setReg (x 0) (errnoValue einval)
                | some newNs =>
                    realtimeBaseNs := if newNs >= virtualNs then newNs - virtualNs else 0
                    st := s'.setReg (x 0) 0
            else if nr == Linux.sysGettimeofday then
              let tv := s'.getReg (x 0)
              let tz := s'.getReg (x 1)
              let now := clockNowNsWith realtimeBaseNs clockRealtime virtualNs
              let sec := now / nanosPerSec
              let usec := (now % nanosPerSec) / 1000
              let mem :=
                if tv != 0 then
                  (s'.mem.write64 tv sec).write64 (tv + 8) usec
                else s'.mem
              let mem := if tz != 0 then mem.write64 tz 0 else mem
              st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysClockGettime || nr == Linux.sysClockGettime64 then
              let clockid := s'.getReg (x 0)
              let ts := s'.getReg (x 1)
              if !clockIdSupported clockid then
                st := s'.setReg (x 0) (errnoValue einval)
              else if ts == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let now := clockNowNsWith realtimeBaseNs clockid virtualNs
                let mem := s'.mem.write64 ts (now / nanosPerSec)
                let mem := mem.write64 (ts + 8) (now % nanosPerSec)
                st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysClockGetres || nr == Linux.sysClockGetresTime64 then
              let clockid := s'.getReg (x 0)
              let res := s'.getReg (x 1)
              if !clockIdSupported clockid then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                let mem :=
                  if res != 0 then
                    (s'.mem.write64 res 0).write64 (res + 8) clockResolutionNs
                  else s'.mem
                st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysClockNanosleep || nr == Linux.sysClockNanosleepTime64 then
              let clockid := s'.getReg (x 0)
              let flags := s'.getReg (x 1)
              let req := s'.getReg (x 2)
              let rem := s'.getReg (x 3)
              if !clockIdSupported clockid then
                st := s'.setReg (x 0) (errnoValue einval)
              else if (flags &&& ~~~timerAbstime) != 0 then
                st := s'.setReg (x 0) (errnoValue einval)
              else if req == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let sec := s'.mem.read64 req
                let nsec := s'.mem.read64 (req + 8)
                match timespecNsR sec nsec with
                | none => st := s'.setReg (x 0) (errnoValue einval)
                | some valueNs =>
                    let nowV := virtualNs
                    let nowClock := clockNowNsWith realtimeBaseNs clockid nowV
                    let delta :=
                      if (flags &&& timerAbstime) != 0 then
                        if valueNs > nowClock then valueNs - nowClock else 0
                      else valueNs
                    let target :=
                      if nowV > 0xFFFFFFFFFFFFFFFF - delta then 0xFFFFFFFFFFFFFFFF
                      else nowV + delta
                    let (pAdv, vAdv) := advanceRunnerVirtual proc realtimeBaseNs virtualNs target
                    proc := pAdv
                    virtualNs := vAdv
                    let mem :=
                      if rem != 0 then
                        (s'.mem.write64 rem 0).write64 (rem + 8) 0
                      else s'.mem
                    st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysUmask then
              let mask := s'.getReg (x 0)
              let old := proc.umask
              proc := { proc with umask := mask &&& umaskMask }
              st := s'.setReg (x 0) old
            else if nr == Linux.sysTimes then
              let buf := s'.getReg (x 0)
              let ticks := nsToTicks virtualNs
              let mem :=
                if buf != 0 then
                  let m := s'.mem.write64 buf ticks
                  let m := m.write64 (buf + 8) 0
                  let m := m.write64 (buf + 16) 0
                  m.write64 (buf + 24) 0
                else s'.mem
              st := { (s'.setReg (x 0) ticks) with mem := mem }
            else if nr == Linux.sysGetrusage then
              let who := s'.getReg (x 0)
              let usage := s'.getReg (x 1)
              if who != rusageSelf && who != rusageChildren && who != rusageThread then
                st := s'.setReg (x 0) (errnoValue einval)
              else if usage == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let mem0 := zeroMemWords s'.mem usage (rusageStructSize / 8)
                let active := who == rusageSelf || who == rusageThread
                let mem :=
                  if active then
                    let m := mem0.write64 usage (virtualNs / nanosPerSec)
                    m.write64 (usage + 8) ((virtualNs % nanosPerSec) / 1000)
                  else mem0
                st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysSysinfo then
              let info := s'.getReg (x 0)
              if info == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let mem0 := zeroMemWords s'.mem info (sysinfoStructSize / 8)
                let mem := mem0.write64 (info + UInt64.ofNat sysinfoUptimeOffset)
                  (virtualNs / nanosPerSec)
                let mem := mem.write64 (info + UInt64.ofNat sysinfoTotalramOffset)
                  sysinfoTotalRam
                let mem := mem.write64 (info + UInt64.ofNat sysinfoFreeramOffset)
                  sysinfoFreeRam
                let procs := UInt64.ofNat
                  (processes.filter (fun p => p.exitCode.isNone)).size
                let mem := mem.write64 (info + UInt64.ofNat sysinfoProcsOffset) procs
                let mem := mem.write32 (info + UInt64.ofNat sysinfoMemUnitOffset)
                  sysinfoMemUnit.toUInt32
                st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysNanosleep then
              let req := s'.getReg (x 0)
              let rem := s'.getReg (x 1)
              if req == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                match timespecNsR (s'.mem.read64 req) (s'.mem.read64 (req + 8)) with
                | none => st := s'.setReg (x 0) (errnoValue einval)
                | some valueNs =>
                    let target :=
                      if virtualNs > 0xFFFFFFFFFFFFFFFF - valueNs then 0xFFFFFFFFFFFFFFFF
                      else virtualNs + valueNs
                    let (pAdv, vAdv) := advanceRunnerVirtual proc realtimeBaseNs virtualNs target
                    proc := pAdv
                    virtualNs := vAdv
                    let mem :=
                      if rem != 0 then
                        (s'.mem.write64 rem 0).write64 (rem + 8) 0
                      else s'.mem
                    st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysGetitimer then
              let which := s'.getReg (x 0)
              let curr := s'.getReg (x 1)
              if !itimerWhichSupported which then
                st := s'.setReg (x 0) (errnoValue einval)
              else if curr == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let stI := itimerStateR proc which
                let rem := itimerRemainingR stI virtualNs
                let mem := writeItimervalR s'.mem curr stI.intervalNs rem
                st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysSetitimer then
              let which := s'.getReg (x 0)
              let newValue := s'.getReg (x 1)
              let oldValue := s'.getReg (x 2)
              if !itimerWhichSupported which then
                st := s'.setReg (x 0) (errnoValue einval)
              else if newValue == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let intSec := s'.mem.read64 newValue
                let intUsec := s'.mem.read64 (newValue + 8)
                let valSec := s'.mem.read64 (newValue + 16)
                let valUsec := s'.mem.read64 (newValue + 24)
                match timevalToNsR intSec intUsec, timevalToNsR valSec valUsec with
                | some intervalNs, some valueNs =>
                    let oldSt := itimerStateR proc which
                    let oldRem := itimerRemainingR oldSt virtualNs
                    let mem :=
                      if oldValue != 0 then
                        writeItimervalR s'.mem oldValue oldSt.intervalNs oldRem
                      else s'.mem
                    let nextExpiry : Option UInt64 :=
                      if valueNs == 0 then none
                      else
                        let d := virtualNs + valueNs
                        some (if d < virtualNs then 0xFFFFFFFFFFFFFFFF else d)
                    let newSt : ItimerState :=
                      { intervalNs := intervalNs, nextExpiry := nextExpiry }
                    proc := { proc with itimers := proc.itimers.map (fun e =>
                      if e.1 == which then (e.1, newSt) else e) }
                    st := { (s'.setReg (x 0) 0) with mem := mem }
                | _, _ => st := s'.setReg (x 0) (errnoValue einval)
            else if nr == Linux.sysPreadv then
              let fd := s'.getReg (x 0)
              let iov := s'.getReg (x 1)
              let iovcnt := (s'.getReg (x 2)).toNat
              let offset := s'.getReg (x 3)
              match parseIovecEntries s'.mem iov iovcnt with
              | none => st := s'.setReg (x 0) (errnoValue einval)
              | some (entries, total) =>
                  match proc.fds.lookup fd with
                  | none => st := s'.setReg (x 0) (errnoValue ebadf)
                  | some entry =>
                      match entry.kind with
                      | .file fileId =>
                          match openFileLookup? openFiles fileId with
                          | none => st := s'.setReg (x 0) (errnoValue ebadf)
                          | some desc =>
                              if !desc.readable then
                                st := s'.setReg (x 0) (errnoValue ebadf)
                              else if offset >= 0x8000000000000000 then
                                st := s'.setReg (x 0) (errnoValue einval)
                              else
                                do
                                  fsFiles := flushSharedPathRegions proc.mem proc.regions fsFiles desc.path
                                  match fsFind? fsFiles desc.path with
                                  | none => st := s'.setReg (x 0) (errnoValue ebadf)
                                  | some content =>
                                    let off := offset.toNat
                                    if total == 0 || off >= content.size then
                                      st := s'.setReg (x 0) 0
                                    else
                                      let n := min total (content.size - off)
                                      let chunk := content.extract off (off + n)
                                      let (mem', got) := scatterPipeBytes s'.mem entries chunk
                                      st := { (s'.setReg (x 0) (UInt64.ofNat got)) with mem := mem' }
                      | _ => st := s'.setReg (x 0) (errnoValue espipe)
            else if nr == Linux.sysPreadv2 then
              let fd := s'.getReg (x 0)
              let iov := s'.getReg (x 1)
              let iovcnt := (s'.getReg (x 2)).toNat
              let offset := s'.getReg (x 3)
              let f5 := s'.getReg (x 5)
              let flags := if f5 != 0 then f5 else s'.getReg (x 4)
              if (flags &&& ~~~rwfSupportedMask) != 0 then
                st := s'.setReg (x 0) (errnoValue eopnotsupp)
              else if offset != 0xFFFFFFFFFFFFFFFF && offset >= 0x8000000000000000 then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                match parseIovecEntries s'.mem iov iovcnt with
                | none => st := s'.setReg (x 0) (errnoValue einval)
                | some (entries, total) =>
                    match proc.fds.lookup fd with
                    | none => st := s'.setReg (x 0) (errnoValue ebadf)
                    | some entry =>
                        match entry.kind with
                        | .file fileId =>
                            match openFileLookup? openFiles fileId with
                            | none => st := s'.setReg (x 0) (errnoValue ebadf)
                            | some desc =>
                                if !desc.readable then
                                  st := s'.setReg (x 0) (errnoValue ebadf)
                                else
                                  do
                                    fsFiles := flushSharedPathRegions proc.mem proc.regions fsFiles desc.path
                                    match fsFind? fsFiles desc.path with
                                    | none => st := s'.setReg (x 0) (errnoValue ebadf)
                                    | some content =>
                                        let useCurrent := offset == 0xFFFFFFFFFFFFFFFF
                                        let off := if useCurrent then desc.offset else offset.toNat
                                        if total == 0 || off >= content.size then
                                          st := s'.setReg (x 0) 0
                                        else
                                          let n := min total (content.size - off)
                                          let chunk := content.extract off (off + n)
                                          let (mem', got) := scatterPipeBytes s'.mem entries chunk
                                          if useCurrent then
                                            openFiles := openFileSet openFiles fileId
                                              { desc with offset := desc.offset + got }
                                          st := { (s'.setReg (x 0) (UInt64.ofNat got)) with mem := mem' }
                        | _ => st := s'.setReg (x 0) (errnoValue espipe)
            else if nr == Linux.sysPread64 then
              let fd := s'.getReg (x 0)
              let buf := s'.getReg (x 1)
              let count := min (s'.getReg (x 2)).toNat 16_777_216
              let offset := s'.getReg (x 3)
              match proc.fds.lookup fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some entry =>
                  match entry.kind with
                  | .file fileId =>
                      match openFileLookup? openFiles fileId with
                      | none => st := s'.setReg (x 0) (errnoValue ebadf)
                      | some desc =>
                          if !desc.readable then
                            st := s'.setReg (x 0) (errnoValue ebadf)
                          else if offset >= 0x8000000000000000 then
                            st := s'.setReg (x 0) (errnoValue einval)
                          else
                            do
                              fsFiles := flushSharedPathRegions proc.mem proc.regions fsFiles desc.path
                              match fsFind? fsFiles desc.path with
                              | none => st := s'.setReg (x 0) (errnoValue ebadf)
                              | some content =>
                                let off := offset.toNat
                                if count == 0 || off >= content.size then
                                  st := s'.setReg (x 0) 0
                                else
                                  let n := min count (content.size - off)
                                  let chunk := content.extract off (off + n)
                                  let mut mem := s'.mem
                                  for i in [:chunk.size] do
                                    mem := mem.write8 (buf + UInt64.ofNat i) (chunk[i]!)
                                  st := { (s'.setReg (x 0) (UInt64.ofNat n)) with mem := mem }
                  | _ => st := s'.setReg (x 0) (errnoValue espipe)
            else if nr == Linux.sysRead then
              let fd := s'.getReg (x 0)
              let buf := s'.getReg (x 1)
              let count := min (s'.getReg (x 2)).toNat 16_777_216
              match proc.fds.lookup fd with
              | none => st := s'.setReg (x 0) (errnoValue ebadf)
              | some entry =>
                  match entry.kind with
                  | .pidfd _ => st := s'.setReg (x 0) (errnoValue ebadf)
                  | .ruleset _ => st := s'.setReg (x 0) (errnoValue ebadf)
                  | .ioUring _ => st := s'.setReg (x 0) (errnoValue ebadf)
                  | .fsContext _ => st := s'.setReg (x 0) (errnoValue ebadf)
                  | .mount _ => st := s'.setReg (x 0) (errnoValue ebadf)
                  | .mqueue _ => st := s'.setReg (x 0) (errnoValue ebadf)
                  | .fanotify _ => st := s'.setReg (x 0) (errnoValue ebadf)
                  | .userfaultfd _ => st := s'.setReg (x 0) (errnoValue ebadf)
                  | .bpf _ => st := s'.setReg (x 0) (errnoValue ebadf)
                  | .perf _ => st := s'.setReg (x 0) (errnoValue ebadf)
                  | .stdin =>
                      do
                        let inp ← IO.getStdin
                        let bytes ← inp.read (USize.ofNat count)
                        let n := bytes.size
                        let mut mem := s'.mem
                        for i in [:n] do
                          mem := mem.write8 (buf + UInt64.ofNat i) (bytes.get! i)
                        st := { (s'.setReg (x 0) (UInt64.ofNat n)) with mem := mem }
                  | .stdout | .stderr | .pipeWrite _ =>
                      st := s'.setReg (x 0) (errnoValue ebadf)
                  | .inotify inotifyId =>
                      match inotifyLookup? inotifies inotifyId with
                      | none => st := s'.setReg (x 0) (errnoValue ebadf)
                      | some stI =>
                          match stI.events with
                          | [] => st := s'.setReg (x 0) (errnoValue eagain)
                          | ev :: _ =>
                              if count < inotifyEventSizeR ev then
                                st := s'.setReg (x 0) (errnoValue einval)
                              else
                                let (mem', rem, bytes) :=
                                  packInotifyEventsR s'.mem buf count stI.events
                                inotifies := inotifySet inotifies inotifyId
                                  { stI with events := rem }
                                st := { (s'.setReg (x 0) (UInt64.ofNat bytes)) with mem := mem' }
                  | .eventfd eventId =>
                      match eventFdLookup? eventfds eventId with
                      | none => st := s'.setReg (x 0) (errnoValue ebadf)
                      | some ef =>
                          if count < 8 then
                            st := s'.setReg (x 0) (errnoValue einval)
                          else if ef.counter == 0 then
                            st := s'.setReg (x 0) (errnoValue eagain)
                          else
                            let value := if ef.semaphore then 1 else ef.counter
                            let counter' := if ef.semaphore then ef.counter - 1 else 0
                            let mem := s'.mem.write64 buf value
                            eventfds := eventFdSet eventfds eventId { ef with counter := counter' }
                            st := { (s'.setReg (x 0) 8) with mem := mem }
                  | .epoll _ =>
                      st := s'.setReg (x 0) (errnoValue ebadf)
                  | .signalfd signalFdId =>
                      match signalfdLookup? signalfds signalFdId with
                      | none => st := s'.setReg (x 0) (errnoValue ebadf)
                      | some sf =>
                          if count < signalfdInfoSize then
                            st := s'.setReg (x 0) (errnoValue einval)
                          else
                            let due := (threadSignals.pending ||| proc.groupPending) &&& sf.mask
                            if due == 0 then
                              st := s'.setReg (x 0) (errnoValue eagain)
                            else
                              match lowestSignalInR due with
                              | none => st := s'.setReg (x 0) (errnoValue eagain)
                              | some signo =>
                                  let mem := writeSignalfdInfoR s'.mem buf signo.toUInt64 t0.pid
                                  threadSignals := { threadSignals with pending := threadSignals.pending &&& ~~~sigBit signo }
                                  proc := { proc with groupPending := proc.groupPending &&& ~~~sigBit signo }
                                  st := { (s'.setReg (x 0) (UInt64.ofNat signalfdInfoSize)) with mem := mem }
                  | .timerfd timerId =>
                      match timerfdLookup? timerfds timerId with
                      | none => st := s'.setReg (x 0) (errnoValue ebadf)
                      | some stT =>
                          if count < 8 then
                            st := s'.setReg (x 0) (errnoValue einval)
                          else
                            let nowClock := clockNowNsWith realtimeBaseNs stT.clockId virtualNs
                            let ticked := tickTimerfdR stT nowClock
                            if ticked.expirations > 0 then
                              let value := ticked.expirations
                              let mem := s'.mem.write64 buf value
                              timerfds := timerfdSet timerfds timerId { ticked with expirations := 0 }
                              st := { (s'.setReg (x 0) 8) with mem := mem }
                            else
                              match ticked.nextExpiry with
                              | some deadline =>
                                  if !stT.nonblock && deadline > nowClock then
                                    let delta := deadline - nowClock
                                    let newVirtual :=
                                      if virtualNs > 0xFFFFFFFFFFFFFFFF - delta then 0xFFFFFFFFFFFFFFFF
                                      else virtualNs + delta
                                    let ticked2 := tickTimerfdR ticked deadline
                                    let value := if ticked2.expirations > 0 then ticked2.expirations else 1
                                    let mem := s'.mem.write64 buf value
                                    let (pAdv, vAdv) := advanceRunnerVirtual proc realtimeBaseNs virtualNs newVirtual
                                    proc := pAdv
                                    virtualNs := vAdv
                                    timerfds := timerfdSet timerfds timerId { ticked2 with expirations := 0 }
                                    st := { (s'.setReg (x 0) 8) with mem := mem }
                                  else
                                    timerfds := timerfdSet timerfds timerId ticked
                                    st := s'.setReg (x 0) (errnoValue eagain)
                              | none =>
                                  timerfds := timerfdSet timerfds timerId ticked
                                  st := s'.setReg (x 0) (errnoValue eagain)
                  | .socket socketId =>
                      match socketLookup? sockets socketId with
                      | none => st := s'.setReg (x 0) (errnoValue ebadf)
                      | some stSock =>
                          if stSock.readShutdown then
                            st := s'.setReg (x 0) 0
                          else
                            match stSock.peerId with
                            | none => st := s'.setReg (x 0) (errnoValue enotconn)
                            | some peerId =>
                                if !socketRefExistsR processes peerId then
                                  st := s'.setReg (x 0) 0
                                else if stSock.recvQueue.isEmpty then
                                  st := s'.setReg (x 0) (errnoValue eagain)
                                else
                                  let n := min count stSock.recvQueue.length
                                  let data := stSock.recvQueue.take n
                                  let rest := stSock.recvQueue.drop n
                                  let mem := fdWriteBytesAt s'.mem buf data
                                  sockets := socketSet sockets socketId
                                    { stSock with recvQueue := rest }
                                  st := { (s'.setReg (x 0) (UInt64.ofNat n)) with mem := mem }
                  | .file fileId =>
                      match openFileLookup? openFiles fileId with
                      | none => st := s'.setReg (x 0) (errnoValue ebadf)
                      | some desc =>
                          if !desc.readable then
                            st := s'.setReg (x 0) (errnoValue ebadf)
                          else
                            do
                              fsFiles := flushSharedPathRegions proc.mem proc.regions fsFiles desc.path
                              match fsFind? fsFiles desc.path with
                              | none => st := s'.setReg (x 0) (errnoValue ebadf)
                              | some content =>
                                if count == 0 || desc.offset >= content.size then
                                  st := s'.setReg (x 0) 0
                                else
                                  let n := min count (content.size - desc.offset)
                                  let chunk := content.extract desc.offset (desc.offset + n)
                                  let mut mem := s'.mem
                                  for i in [:chunk.size] do
                                    mem := mem.write8 (buf + UInt64.ofNat i) (chunk[i]!)
                                  openFiles := openFileSet openFiles fileId
                                    { desc with offset := desc.offset + n }
                                  st := { (s'.setReg (x 0) (UInt64.ofNat n)) with mem := mem }
                  | .pipeRead pipeId =>
                      if count == 0 then
                        st := s'.setReg (x 0) 0
                      else
                        match pipeLookup? pipes pipeId with
                        | none => st := s'.setReg (x 0) (errnoValue ebadf)
                        | some bufPipe =>
                            if bufPipe.size == 0 then
                              if pipeHasWriter processes pipeId then
                                let entries : Array (UInt64 × Nat) := #[(buf, count)]
                                pipeReadOn := some { pipeId := pipeId, entries := entries, total := count }
                                threadRestartPc := some (s'.pc - 4)
                                st := s'
                              else
                                st := s'.setReg (x 0) 0
                            else
                              let entries : Array (UInt64 × Nat) := #[(buf, count)]
                              let (mem', pipes', got) :=
                                performPipeRead s'.mem entries pipes pipeId count
                              pipes := pipes'
                              st := { (s'.setReg (x 0) (UInt64.ofNat got)) with mem := mem' }
            else if nr == Linux.sysWait4 then
              let filterPid := s'.getReg (x 0)
              let statusAddr := s'.getReg (x 1)
              let options := s'.getReg (x 2)
              let rusage := s'.getReg (x 3)
              match findExitedChildIndex? processes t0.pid proc.pgid filterPid with
              | some ci =>
                  let child := processes[ci]!
                  let code := match child.exitCode with | some c => c | none => 0
                  let req : Wait4Request :=
                    { filterPid := filterPid, callerPgid := proc.pgid,
                      statusAddr := statusAddr, rusage := rusage }
                  let mem := writeWaitResult s'.mem req code
                  processes := processes.filter (fun p => p.pid != child.pid)
                  st := { (s'.setReg (x 0) child.pid) with mem := mem }
                  threadRestartPc := none
              | none =>
                  if !hasMatchingChild processes t0.pid proc.pgid filterPid then
                    st := s'.setReg (x 0) (errnoValue echild)
                  else if (options &&& waitNohang) != 0 then
                    st := s'.setReg (x 0) 0
                  else
                    wait4On := some { filterPid := filterPid, callerPgid := proc.pgid, statusAddr := statusAddr, rusage := rusage }
                    threadRestartPc := some (s'.pc - 4)
                    st := s'
            else if nr == Linux.sysWaitid then
              let idtype := s'.getReg (x 0)
              let selectId := s'.getReg (x 1)
              let infop := s'.getReg (x 2)
              let options := s'.getReg (x 3)
              let rusage := s'.getReg (x 4)
              match waitidArgError? idtype selectId infop options with
              | some err =>
                  st := s'.setReg (x 0) (errnoValue err)
              | none =>
                  match findExitedWaitidChildIndex? processes t0.pid idtype selectId with
                  | some ci =>
                      let child := processes[ci]!
                      let code := match child.exitCode with | some c => c | none => 0
                      let req : WaitidRequest :=
                        { idtype := idtype, selectId := selectId, infop := infop,
                          options := options, rusage := rusage }
                      let mem := writeWaitidResult s'.mem req child.pid code
                      if (options &&& waitNowait) == 0 then
                        processes := processes.filter (fun p => p.pid != child.pid)
                      st := { (s'.setReg (x 0) 0) with mem := mem }
                      threadRestartPc := none
                  | none =>
                      if !hasMatchingWaitidChild processes t0.pid idtype selectId then
                        st := s'.setReg (x 0) (errnoValue echild)
                      else if (options &&& waitNohang) != 0 then
                        let mem := clearSiginfo s'.mem infop
                        st := { (s'.setReg (x 0) 0) with mem := mem }
                      else
                        waitidOn := some { idtype := idtype, selectId := selectId, infop := infop, options := options, rusage := rusage }
                        threadRestartPc := some (s'.pc - 4)
                        st := s'
            else if nr == Linux.sysGetrlimit then
              let resource := s'.getReg (x 0)
              let rlim := s'.getReg (x 1)
              if resource >= rlimitNlimits then
                st := s'.setReg (x 0) (errnoValue einval)
              else if rlim == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let lim := rlimitGet proc.rlimits resource
                let mem := rlimitWrite s'.mem rlim lim
                st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysSetrlimit then
              let resource := s'.getReg (x 0)
              let rlim := s'.getReg (x 1)
              if resource >= rlimitNlimits then
                st := s'.setReg (x 0) (errnoValue einval)
              else if rlim == 0 then
                st := s'.setReg (x 0) (errnoValue efault)
              else
                let cur := s'.mem.read64 rlim
                let max := s'.mem.read64 (rlim + 8)
                if cur > max then
                  st := s'.setReg (x 0) (errnoValue einval)
                else
                  let newRlimits := rlimitSet proc.rlimits resource { cur := cur, max := max }
                  proc := { proc with rlimits := newRlimits }
                  st := s'.setReg (x 0) 0
            else if nr == Linux.sysPrlimit64 then
              let targetPidArg := s'.getReg (x 0)
              let resource := s'.getReg (x 1)
              let newLimit := s'.getReg (x 2)
              let oldLimit := s'.getReg (x 3)
              let targetPid := if targetPidArg == 0 then t0.pid else targetPidArg
              if resource >= rlimitNlimits then
                st := s'.setReg (x 0) (errnoValue einval)
              else
                match findProcessIndex? processes targetPid with
                | none => st := s'.setReg (x 0) (errnoValue esrch)
                | some ti =>
                    let target := processes[ti]!
                    let old := rlimitGet target.rlimits resource
                    if newLimit != 0 then
                      let newCur := s'.mem.read64 newLimit
                      let newMax := s'.mem.read64 (newLimit + 8)
                      if newCur > newMax then
                        st := s'.setReg (x 0) (errnoValue einval)
                      else
                        let mem :=
                          if oldLimit != 0 then rlimitWrite s'.mem oldLimit old else s'.mem
                        let newLim : Rlimit := { cur := newCur, max := newMax }
                        if targetPid == t0.pid then
                          proc := { proc with
                            rlimits := rlimitSet proc.rlimits resource newLim }
                        else
                          processes := updateProcess processes
                            { target with rlimits := rlimitSet target.rlimits resource newLim }
                        st := { (s'.setReg (x 0) 0) with mem := mem }
                    else
                      let mem :=
                        if oldLimit != 0 then rlimitWrite s'.mem oldLimit old else s'.mem
                      st := { (s'.setReg (x 0) 0) with mem := mem }
            else if nr == Linux.sysExecve || nr == Linux.sysExecveat then
              let resolved : Except UInt64 (String × List String × List String) :=
                if nr == Linux.sysExecveat then
                  let dirfd := s'.getReg (x 0)
                  let pathPtr := s'.getReg (x 1)
                  let argvPtr := s'.getReg (x 2)
                  let envpPtr := s'.getReg (x 3)
                  let flags := s'.getReg (x 4)
                  runnerExecveatRet? proc openFiles symlinks s'.mem dirfd pathPtr argvPtr envpPtr flags
                else
                  let pathPtr := s'.getReg (x 0)
                  let argvPtr := s'.getReg (x 1)
                  let envpPtr := s'.getReg (x 2)
                  if pathPtr == 0 then .error efault
                  else
                    match readCStringMem s'.mem pathPtr with
                    | none => .error efault
                    | some path =>
                        .ok (path, readStringVectorMem s'.mem argvPtr,
                          readStringVectorMem s'.mem envpPtr)
              match resolved with
              | .error err => st := s'.setReg (x 0) (errnoValue err)
              | .ok (path, argv, envp) =>
                  let loaded ← loadExecImage proc.cwd path argv (shebangRecursionLimit + 1)
                  match loaded with
                  | .error err => st := s'.setReg (x 0) (errnoValue err)
                  | .ok (newImg, finalArgv) =>
                          let newMem := writeRestorerStub newImg.mem restorerAddr
                          let (stackMem, newSp) := setupUserStack newMem finalArgv envp newImg.sp
                          let newRegions := imageRegions newImg restorerAddr
                          let newCpu : State :=
                            { regs := RegFile.zero, sp := newSp, pc := newImg.entry,
                              mem := stackMem, sve := { vl := t0.cpu.sve.vl },
                              smcrEl1 := t0.cpu.smcrEl1 }
                          fsFiles := flushAllSharedRegions s'.mem proc.regions fsFiles
                          let newVmId := nextTid
                          nextTid := nextTid + 1
                          proc := { proc with
                            vmId := newVmId,
                            regions := newRegions,
                            brk := 0x10000000,
                            mmapNext := 0x20000000,
                            handlers := proc.handlers.filter (fun e => e.2.handler == sigIgn),
                            fds := proc.fds.filter (fun e => !e.2.cloexec),
                            membarrierRegs := 0,
                            exitCode := none }
                          wakePipes := true
                          threads := threads.map (fun t =>
                            if t.pid == t0.pid && t.tid != t0.tid && !t.exited then
                              { t with exited := true, waitingFutex := none, waitingWait4 := none, waitingWaitid := none, waitingPipeRead := none }
                            else t)
                          threadAlt := {}
                          threadRobustHead := 0
                          threadRobustLen := 0
                          threadRseqArea := 0
                          threadRseqLen := 0
                          threadRseqSig := 0
                          threadWait4 := none
                          threadWaitid := none
                          threadWaiting := none
                          threadRestartPc := none
                          st := newCpu
            else if nr == Linux.sysExit then
              doExitThread := true
              st := s'
            else if nr == Linux.sysExitGroup then
              doExitGroup := true
              exitGroupCode := (s'.getReg (x 0)).toNat.toUInt32
              st := s'
            else
              IO.eprintln s!"arm64-run: unsupported syscall {nr} at pc=0x{s'.pc}"
              return 1
            let tcur := threads[idx]!
            if doExitGroup then
              lastExitCode := exitGroupCode
              fsFiles := flushAllSharedRegions st.mem proc.regions fsFiles
              proc := { proc with mem := st.mem, exitCode := some exitGroupCode, fds := [] }
              wakePipes := true
              threads := threads.map (fun t =>
                if t.pid == tcur.pid then
                  { t with exited := true, waitingFutex := none, waitingWait4 := none, waitingWaitid := none, waitingPipeRead := none }
                else t)
              processes := propagateVm processes proc
              let (ps', ts') := wakeWaitersForExit processes threads proc.parentPid proc.pid
              processes := ps'
              threads := ts'
            else if doExitThread then
              let code := (st.getReg (x 0)).toNat.toUInt32
              lastExitCode := code
              let exitMem :=
                match tcur.clearTid with
                | some addr => st.mem.write32 addr 0
                | none => st.mem
              let (threads1, _) :=
                match tcur.clearTid with
                | some addr => wakeFutexWaiters threads addr 0xFFFFFFFF 1
                | none => (threads, 0)
              proc := { proc with mem := exitMem }
              threads := threads1.set! idx { tcur with
                cpu := { st with mem := exitMem }
                signals := threadSignals
                sigMeta := threadSigMeta
                sigQueue := threadSigQueue
                altStack := threadAlt
                waitingWait4 := none
                waitingWaitid := none
                waitingPipeRead := none
                exited := true }
              let anyLive := threads.any (fun t => t.pid == tcur.pid && !t.exited)
              if !anyLive then
                fsFiles := flushAllSharedRegions exitMem proc.regions fsFiles
                proc := { proc with exitCode := some code, fds := [] }
                wakePipes := true
                processes := propagateVm processes proc
                let (ps', ts') := wakeWaitersForExit processes threads proc.parentPid proc.pid
                processes := ps'
                threads := ts'
              else
                processes := propagateVm processes proc
            else
              proc := { proc with mem := st.mem }
              processes := propagateVm processes proc
              match waitOn with
              | some (addr, bitset) =>
                  threads := threads.set! idx { tcur with
                    cpu := st
                    clearTid := threadClearTid
                    robustListHead := threadRobustHead
                    robustListLen := threadRobustLen
                    rseqArea := threadRseqArea
                    tpidrEl0 := threadTpidrEl0
                    tpidr2El0 := threadTpidr2
                    scxtnumEl0 := threadScxtnum
                    rseqLen := threadRseqLen
                    rseqSig := threadRseqSig
                    signals := threadSignals
                    sigMeta := threadSigMeta
                    sigQueue := threadSigQueue
                    altStack := threadAlt
                    waitingFutex := some (addr, bitset)
                    waitingWait4 := threadWait4
                    waitingWaitid := threadWaitid
                    waitingPipeRead := threadPipeRead
                    restartPc := threadRestartPc }
              | none =>
                  match wait4On with
                  | some req =>
                      threads := threads.set! idx { tcur with
                        cpu := st
                        clearTid := threadClearTid
                        robustListHead := threadRobustHead
                        robustListLen := threadRobustLen
                        rseqArea := threadRseqArea
                        tpidrEl0 := threadTpidrEl0
                        tpidr2El0 := threadTpidr2
                        scxtnumEl0 := threadScxtnum
                        rseqLen := threadRseqLen
                        rseqSig := threadRseqSig
                        signals := threadSignals
                        sigMeta := threadSigMeta
                        sigQueue := threadSigQueue
                        altStack := threadAlt
                        waitingFutex := threadWaiting
                        waitingWait4 := some req
                        waitingWaitid := threadWaitid
                        waitingPipeRead := threadPipeRead
                        restartPc := threadRestartPc }
                  | none =>
                      match waitidOn with
                      | some req =>
                          threads := threads.set! idx { tcur with
                            cpu := st
                            clearTid := threadClearTid
                            robustListHead := threadRobustHead
                            robustListLen := threadRobustLen
                            rseqArea := threadRseqArea
                            tpidrEl0 := threadTpidrEl0
                            tpidr2El0 := threadTpidr2
                            scxtnumEl0 := threadScxtnum
                            rseqLen := threadRseqLen
                            rseqSig := threadRseqSig
                            signals := threadSignals
                            sigMeta := threadSigMeta
                            sigQueue := threadSigQueue
                            altStack := threadAlt
                            waitingFutex := threadWaiting
                            waitingWait4 := threadWait4
                            waitingWaitid := some req
                            waitingPipeRead := threadPipeRead
                            restartPc := threadRestartPc }
                      | none =>
                          match pipeReadOn with
                          | some req =>
                              threads := threads.set! idx { tcur with
                                cpu := st
                                clearTid := threadClearTid
                                robustListHead := threadRobustHead
                                robustListLen := threadRobustLen
                                rseqArea := threadRseqArea
                                tpidrEl0 := threadTpidrEl0
                                tpidr2El0 := threadTpidr2
                                scxtnumEl0 := threadScxtnum
                                rseqLen := threadRseqLen
                                rseqSig := threadRseqSig
                                signals := threadSignals
                                sigMeta := threadSigMeta
                                sigQueue := threadSigQueue
                                altStack := threadAlt
                                waitingFutex := threadWaiting
                                waitingWait4 := threadWait4
                                waitingWaitid := threadWaitid
                                waitingPipeRead := some req
                                restartPc := threadRestartPc }
                          | none =>
                              threads := threads.set! idx { tcur with
                                cpu := st
                                clearTid := threadClearTid
                                robustListHead := threadRobustHead
                                robustListLen := threadRobustLen
                                rseqArea := threadRseqArea
                                tpidrEl0 := threadTpidrEl0
                                tpidr2El0 := threadTpidr2
                                scxtnumEl0 := threadScxtnum
                                rseqLen := threadRseqLen
                                rseqSig := threadRseqSig
                                signals := threadSignals
                                sigMeta := threadSigMeta
                                sigQueue := threadSigQueue
                                altStack := threadAlt
                                waitingFutex := threadWaiting
                                waitingWait4 := threadWait4
                                waitingWaitid := threadWaitid
                                waitingPipeRead := threadPipeRead
                                restartPc := threadRestartPc }
            if wakePipes then
              let (psW, tsW, pipesW) := wakePipeReaders processes threads pipes
              processes := psW
              threads := tsW
              pipes := pipesW
            current := (idx + 1) % threads.size
  IO.eprintln "arm64-run: out of fuel"
  return 1

private def parseVl? (s : String) : Option Nat :=
  match s.toNat? with
  | some n =>
      if n >= 128 && n <= 2048 && n % 128 == 0 then some n else none
  | none => none

def main (args : List String) : IO UInt32 := do
  let parseOpts : List String → Option (Nat × Chip × String)
    | ["--vl", v, path] =>
        match parseVl? v with
        | some n => some (n, defaultChip, path)
        | none => none
    | ["--cpu", c, path] =>
        match Chip.ofName? c with
        | some chip => some (128, chip, path)
        | none => none
    | ["--vl", v, "--cpu", c, path] =>
        match parseVl? v, Chip.ofName? c with
        | some n, some chip => some (n, chip, path)
        | _, _ => none
    | ["--cpu", c, "--vl", v, path] =>
        match parseVl? v, Chip.ofName? c with
        | some n, some chip => some (n, chip, path)
        | _, _ => none
    | [path] => some (128, defaultChip, path)
    | _ => none
  let some (vl, chip, path) := parseOpts args
    | IO.eprintln "usage: arm64-run [--vl <128..2048 multiple of 128>] [--cpu <chip>] <static-aarch64-elf>"
      return 1
  let data ← IO.FS.readBinFile path
  match Arm64User.Elf.load data with
  | .error e =>
      IO.eprintln s!"arm64-run: {e}"
      return 1
  | .ok img => runImage vl chip img
