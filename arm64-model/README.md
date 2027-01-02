# arm64-model

A formal/executable model of ARMv8-A/AArch64 processors and Linux user processes, structured to
mirror [`../x86-model`](../x86-model). It is a long-term, phased port and currently contains the
first executable vertical slice plus the directory/package skeleton for later phases.

## Layout (mirrors x86-model)

| Folder | Contents | Status |
|---|---|---|
| `arm64/lean` | AArch64 machine model: syntax, state, decoder, encoder, semantics, system/MMU, proofs | Phase 1/3/4 initial slices |
| `arm64/antt` | AnTT specification/model of the same AArch64 machine | Checked with `antt check --no-cache Arm64` (9454 declarations) |
| `arm64-user/lean` | AArch64 Linux user-process / `UserMachine` model | ELF64 loader, syscall decoder, initial process/brk/mmap model |
| `arm64-user/antt` | AnTT user-machine specification (ABI constants + executable process-table/syscall state machine) | Checked with `antt check --no-cache Arm64User` (5735 declarations); `Arm64User/State.antt` models decoded syscalls, fd/file/memory, process-table, io_uring setup/enter/register ring-metadata/registration transitions, futex_wake/futex_wait/futex_requeue futex2 waiter-count/wake/requeue transitions, mount API open_tree/move_mount/fsopen/fsconfig/fsmount/fspick/mount_setattr context/mount transitions, statmount/listmount metadata/listing transitions, LSM get/set self attr and list modules context transitions, process_mrelease/cachestat/shadow-stack/mempolicy home-node transitions, mbind/get_mempolicy/set_mempolicy mode/nodemask transitions, ioprio_set/get priority and capability word-format/personality transitions, timerfd_gettime64/settime64 decode aliases, unshare namespace-mask, pkey allocation/mprotect, seccomp mode, reboot command/CAD and swap-active transitions, mknodat/linkat/utimensat file metadata, acct path, remap_file_pages validation and migrate_pages mask transitions, legacy AIO context/iocb/completion-event transitions, legacy mount/remount/umount attachment, clock_adjtime/adjtimex timex state and kcmp comparison transitions, key add/request/update/revoke/read/link/unlink/clear and file-handle alloc/open transitions, chroot/pivot_root root path, setns namespace mask, ptrace tracee/peek/poke, syslog unread/console-level, quotactl enabled/id, kexec image load, module init/finit/delete and move_pages status transitions, SysV IPC message queue/semaphore set/shared-memory segment create/control/send-receive/semop/attach-detach transitions, signed-load W/X and register-offset decode/encode masks, FP/SIMD pair-load/store mode/size decode/encode masks, LD1/ST1 lane size/index/address-mode masks, LDRA/LDRAB offset/writeback/key masks, MTE block tag bases/granule masks, DC GVA/GZVA bases, GMID_EL1 code, POSIX MQ open/unlink/send/receive/notify/getsetattr, fanotify init/mark mask, userfaultfd flags, BPF map/prog/entry operations and perf_event_open transitions, Landlock create_ruleset/add_rule/restrict_self core ruleset/domain transitions, futex_waitv waiter-vector validation/mismatch/timeout/enqueue-count transitions, getrlimit/setrlimit default/update transitions and validation, process_madvise pidfd-targeted advice/DONTNEED zeroing and validation, mremap in-place shrink/move/fixed/dontunmap/zero-extension and validation, mincore page-aligned residency-vector writes/validation, `memfd_secret` anonymous file creation/read-write/positioned-read transitions, flock shared/exclusive conversion/conflict/unlock ownership, socket/socketpair creation, AF_INET bind/listen/connect/accept backlog handshakes, sendto/recvfrom buffering and shutdown, `copy_file_range` implicit/explicit offset and destination overwrite/extension transitions, `process_vm_readv`/`process_vm_writev` cross-process memory transitions, pipe2/pipe read-write buffering with EOF/EAGAIN/EPIPE, kill/tkill/tgkill pending-signal transitions, timerfd create/settime/gettime/read with virtual-time deadlines and recurring expirations, inotify watch/event, `preadv2`/`pwritev2` RWF flags and offset semantics, `clone3`/`execveat` and pidfd open/send_signal/getfd transitions with proved decode, dispatcher, clone/exit and concrete read/write/pread/pwrite/lseek/close/brk/mmap/mempolicy/process_meta/time64/process_control/fs_misc/aio/misc2/keys_handles/admin/sysv_ipc/fd_suite/memory_extras/lsm/statmount/futex2/mount_api/io_uring/landlock/futex_waitv/getrlimit/process_madvise/mremap/mincore/memfd_secret/flock/socket/copy_file_range/process_vm/pipe/signal/timerfd/inotify/clone3/execveat/pidfd theorems |
| `arm64-run` | Executable runner for static Linux ELF64 files (multi-segment), syscalls, actual signal action/delivery/rt_sigreturn, optional SVE VL | Phase 1/6 slice |
| `arm64-demo` | Postfix expression -> AArch64 ELF64 compiler (`compile` executable) | Working demo + model-run proof examples |
| `arm64-examples` | Assembly and clang -O2/-O3 C examples (integer, array, FP/FMA, SIMD clamp/scale/select) and larger freestanding C validation (quicksort/CRC32/SHA-256/matmul) executed through `arm64-run` | Phase 1/3/7 validation |

## Build

```sh
cd /home/springmin/sources/rattle/arm64-model
export PATH="$HOME/.elan/bin:$PATH"
lake build
```

The root `lake build` builds the Lean packages (`arm64`, `arm64-user`, `arm64-run`, `arm64-demo`).
AnTT checking needs an `antt` binary and is not wired into `lake build` yet.
`arm64-run/lakefile.lean` selects `buildType := .debug` (clang `-O0`): the runner's `Main.lean`
lowers to one very large C translation unit, where clang `-O3` optimization takes many hours,
while `-O0` keeps full model builds to a few minutes.

## Phase 1 A64 vertical slice

Implemented in `arm64/lean`:

- `MOVZ`, `MOVK`, `MOVN`, `ADR`, `ADRP`
- `UBFM`/`SBFM` (immediate `LSL/LSR/ASR`, `UBFX/SBFX` bitfield forms), `AND/ORR/EOR/ANDS` logical
  immediates, `UDIV`/`SDIV`, `LSLV/LSRV/ASRV/RORV` (64- and 32-bit W forms including
  variable-shift masking, divide-by-zero, signed overflow/truncation and zero-extension,
  round-trip encode/decode and execution tested in `Arm64Example/Dp2W.lean`,
  plus end-to-end runner checks in `arm64-examples/bitops/bitops.S`),
  `CRC32`/`CRC32C` B/H/W/X instructions with reflected IEEE and Castagnoli
  polynomials, width handling, 32-bit zero-extension and multi-byte chaining,
  tested in `Arm64Example/Crc32.lean` and `arm64-examples/crc/crc32.S`,
  `CLZ`, `RBIT`, `REV16/REV32/REV`, `ERET`
- `ADD/SUB/CMP` immediate, shifted-register and extended-register forms plus `ADDS/SUBS`,
  `ADD/SUB` extended-register SP operands and UXT/SXT byte/half/word/dword extensions, `MOV` register alias
- `AND/ORR/EOR/ANDS` shifted-register forms, `MADD`/`MUL`
- `CSEL`, `CSINC`, `CSINV`, `CSNEG` (`CSET` aliases)
- `B`, `BL`, `BR`, `BLR`, `B.cond`, `CBZ`, `CBNZ`, `RET`, `NOP`, `SVC`
- `LDR`/`STR` 64/32/8/16-bit unsigned-offset forms, `LDR` literal, `LDUR`/`STUR`
- `LDP`/`STP` offset, pre-index and post-index forms with SP writeback
- 32 GPR slots (`X0`-`X30`, `XZR`/`SP` at index 31), NZCV flags, little-endian byte memory
- Encoding/decoding assertions, memory lemmas, and an executable runner for static AArch64
  Linux ELF64
- Initial system model (`Arm64/State/System.lean`): EL0-EL3, PSTATE/DAIF, EL1/EL3 system
  registers, SCR_EL3 routing of IRQ/FIQ/SError to EL3, banked ELR/SPSR/ESR/FAR/VBAR_EL3,
  Secure/NonSecure return-state tracking, VBAR vector offsets, exception entry, SVC exception,
  and EL3/EL1 ERET restore
- System-state executor (`Arm64/Exec/SystemStep.lean`): SVC enters the EL1 vector table and
  ERET restores PC/EL/flags, tested end-to-end in `Arm64Example/SystemExec.lean`
- Phase 5 CPU/chip profiles (`Arm64/Chip/Chip.lean`): Cortex-A53/A55/A57/A72/A76,
  Neoverse N1/V1/N2, Ampere Altra, Fujitsu A64FX and HiSilicon Kunpeng 920
  models with MIDR implementer/part signatures, feature lists (SVE/SVE2,
  crypto, atomics, dotprod, BF16, I8MM, PAuth, MTE, GCS, LSE128, MOPS, FPMR,
  AMU, MPAM, BRBE, SPE), computed ID_AA64PFR0/ISAR0/MMFR0 values, cache-line/SVE-VL limits,
  MIDR_EL1 system-register encode/decode/read, extended read-only ID
  registers ID_AA64PFR1/DFR0/ISAR1/ISAR2/MMFR1/MMFR2/ZFR0/SMFR0 with
  feature-derived profile values (including PFR0 AMU/MPAM, DFR0 BRBE/PMSVer,
  ISAR2 RPRES/MOPS/APA3/GPA3, ISAR3 CPA/FAMINMAX/TLBIW and MMFR1 AFP fields),
  `Chip.applyToSystem`/`applyToMachine` and `arm64-run --cpu` profile
  selection; tested by `Arm64Example/ChipProfile.lean`,
  `Arm64Example/IdExtRegs.lean` and `arm64-examples/chip/chip_id.S`
- MMU model (`Arm64/State/Mmu.lean`): 4 KiB/16 KiB/64 KiB granule stage-1 TTBR0 walks,
  table/block/page descriptors, AF/validity/permission faults, attribute decoding and checked
  translation tests (`Arm64Example/MmuGranules.lean` covers 16K/64K and AP/UXN permissions)
- FP/SIMD slice (`Arm64/State/FpSimd.lean` + decoder/encoder/executor): AdvSIMD
  URECPE/URSQRTE unsigned integer reciprocal/reciprocal-square-root estimates
  for 2S/4S with table lookup, saturation and Q=0 upper-half clearing (tested in
  Arm64Example/UnsignedEstimate.lean), scalar D, S and H
  FADD/FSUB/FMUL/FDIV/FABS/FNEG/FSQRT/FMAX/FMIN/FMAXNM/FMINNM/FMADD/FMSUB/FNMADD/FNMSUB/
  FNMUL (multiply-negate, tested in Arm64Example/Fnmul.lean)/
  FCMP/FMOV, FCMPE/FCMPE #0/FCCMP/FCCMPE scalar S/D compare and conditional
  compare with condition-selected NZCV and FPSR.IOC on signaling NaN, tested in
  `Arm64Example/FcmpException.lean` and `arm64-examples/arith/fp_compare.S`,
  SCVTF/FCVTZS/FCVTZU, FCVT D<->S, FRINTN/P/M/Z/A/X/I,
  FCVTNS/NU/PS/PU/MS/MU/AS/AU, FRINTN/P/M/Z/A/X/I (D and S), FMAX/FMIN/FMAXNM/FMINNM S,
  FMOV S<->W, vector 16B/8B/4S/2D ADD/SUB/MUL,
  AND/BIC/EOR/ORR, DUP, MOVI zero/immediate (8B/16B/4H/8H/2S/4S/2D), ADDP D,
  SADDW/SADDW2 2D/2S widening add, vector ADD/SUB/MUL (8B/16B/4H/8H/2S/4S/2D),
  SMAX/SMIN/UMAX/UMIN, CMEQ/CMGT/CMGE/CMHI/CMHS/CMTST, SHL/SSHR/USHR and
  SSRA/USRA/SRSRA/URSRA immediate shifts, ABS/NEG/NOT, MLA/MLS,
  vector FP FADD/FSUB/FMUL/FDIV/FMAX/FMIN/FMAXNM/FMINNM, FABS/FNEG/FSQRT,
  FMLA/FMLS, SCVTF/UCVTF, FCVTZS/FCVTZU, FRINTN/P/M/Z/A/X/I, FCMEQ/FCMGT/FCMGE/FACGT
  and FCVTNS/NU/PS/PU/MS/MU/AS/AU on 4S/2S/2D lanes,
  vector bitwise select BIT/BIF/BSL, DUP lane, vector/scalar FMOV immediate,
  FCSEL, W-destination scalar FCVT/FCVTZS/FCVTZU,
  across-lane reductions ADDV/SMAXV/SMINV/UMAXV/UMINV/FMAXV/FMINV/FMAXNMV/FMINNMV,
  vector pairwise ADDP/FADDP and byte EXT, UMOV/SMOV lane reads and
  INS lane writes (GPR and vector element forms), vector permutes
  UZP1/UZP2/ZIP1/ZIP2/TRN1/TRN2, FCVTL/FCVTN widening/narrowing conversions,
  SSHLL/USHLL widening shifts, scalar SIMD SCVTF/UCVTF/FCVTZS/FCVTZU and
  Q pair post/pre-index loads/stores,
  W-register CSEL/CSINC/CSINV/CSNEG, scalar D MOVI, scalar FP LDUR/STUR and
  LDR/STR S/D pre/post-index,
  LDR/STR Q/D/S and LDP/STP Q pairs
- Additional core A64: BIC/ORN/EON/BICS shifted-register logical forms, UMULH/SMULH,
  MADD/MSUB W/X forms, EXTR, signed loads LDRSB/LDRSH W/X and LDRSW unsigned-offset and
  register-offset forms with address UXTW/SXTW/LSL extend/scale options, W-destination
  32-bit sign-extension/zero-extension and corrected pre/post/unscaled byteMemIndexed W
  sign extension, tested in `Arm64Example/SignedLoads.lean` and
  `arm64-examples/memops/signed_loads.S`, SB/CFINV/AXFLAG/XAFLAG condition-flag
  operations tested in `Arm64Example/CondFlag.lean` and `arm64-examples/arith/flagm.S`,
  FEAT_CSSC scalar ABS/CNT/CTZ and SMAX/SMIN/UMAX/UMIN register and signed/unsigned
  immediate forms tested in `Arm64Example/Cssc.lean` and `arm64-examples/arith/cssc.S`,
  FP/SIMD scalar pair loads/stores
  LDP/STP S/D offset/pre/post-index with writeback and scalar upper-lane clearing,
  plus LDNP/STNP S/D/Q no-allocate pair accesses, tested in
  `Arm64Example/FpPairLoadStore.lean` and `arm64-examples/memops/fp_pair.S`,
  LD1/ST1 single-structure lane B/H/S/D no-offset, immediate post-index and
  register post-index forms with lane index extraction, upper-lane preservation
  and writeback rules, tested in `Arm64Example/Ld1Lane.lean` and
  `arm64-examples/memops/ld1_lane.S`, 32-bit W ADD/SUB/ADDS/SUBS/CMP
  immediate/register forms, AND/ORR/EOR/ANDS W, MOVZ/MOVK/MOVN/MOV W forms, 128-bit vector
  LDR/STR Q, LDP/STP Q, LDR/STR D/S, scalar 64/32-bit LDR/STR pre/post-index forms,
  64/32/8/16-bit register-offset LDR/STR forms, LDAR/STLR/LDXR/STXR/LDADD/CAS atomics,
  and MRS/MSR system-register access, 32-bit CBZ/CBNZ, UBFM/SBFM W bitfields,
BFM/BFI/BFC/BFXIL 32/64-bit bitfield move/insert/extract with destination-bit
preservation, encode/decode and Arm64Example/Bfm.lean, EXTR W,
  BIC/ORN/EON/BICS W, TBZ/TBNZ, ADC/ADCS/SBC/SBCS X/W, CCMP/CCMN X/W register/immediate
  forms, CLS/RBIT/REV16/REV32/REV W forms, LDURSB/LDURSH/LDURSW/STURB/STURH, LDP/STP W
  offset/pre/post-index, integer LDNP/STNP W/X no-allocate pair loads/stores with
  signed imm7 offsets and no base writeback, tested in `Arm64Example/LdnpStnp.lean`
  and `arm64-examples/memops/ldnp_stnp.S`, and flag-setting immediate ADDS/SUBS with XZR destination no longer
  clobber SP (CMP/CMN correctness), SMADDL/SMSUBL/UMADDL/UMSUBL and SMULL/UMULL long
  multiply-add/subtract, LDPSW offset/pre/post-index, 32-bit logical immediate AND/ORR/EOR/ANDS
  (including MOV W bitmask immediate), barriers DMB/DSB/ISB and SB speculation barrier,
  CFINV/AXFLAG/XAFLAG condition-flag transformations (FEAT_FlagM/FlagM2), CLREX exclusive-monitor clearing,
  address translation AT S1E1R/W, S1E1RP/WP, S1E0R/W, S1E2R/W, S1E3R/W and
  S12E1R/W, S12E0R/W with PAR_EL1 result/fault encoding (PA, MAIR ATTR, SH,
  LPAE/NS/F/FS/stage-2 S bits), stage-1/stage-2 and PAN permission checks, and
  PAR_EL1 MRS/MSR access, tested in `Arm64Example/AtPar.lean` and
  `arm64-examples/signals/at_el0.S`,
  scalar PRFM/PRFUM prefetch immediate/unscaled/register-offset/literal hints,
  PC-relative literal loads LDR S/D/Q and LDRSW Xt (positive/negative imm19,
  sign extension), and HINT-family YIELD/WFE/WFI/SEV/SEVL, vector saturating add/sub and absolute
  difference SQADD/UQADD/SQSUB/UQSUB/SABD/UABD across byte/half/word/dword lane sizes,
  vector pairwise long add/accumulate SADDLP/UADDLP/SADALP/UADALP (including 1D/2D),
  byte popcount CNT, within-block vector reversals REV64/REV32/REV16, and AdvSIMD
  structured loads/stores LD1/ST1 (1-4 registers), LD2/ST2, LD3/ST3 and LD4/ST4
  (deinterleaving/interleaving elements), replicate loads LD1R/LD2R/LD3R/LD4R, with
  no-offset, immediate post-index and register post-index addressing, full LSE atomic
  memory family SWP/LDADD/LDCLR/LDEOR/LDSET/LDSMAX/LDSMIN/LDUMAX/LDUMIN and CAS byte/half/
  word/dword with acquire/release encodings, and an initial SVE state (default VL=128, Z0-Z31, P0-P15)
  with PTRUE, scalar MOV/DUP, ADD/SUB 8/16/32/64-bit lanes, AND/ORR/EOR, contiguous
  LD1B/H/W/D / ST1B/H/W/D with zeroing predicates and signed mul-vl immediate offsets,
  PTEST, WHILELT/WHILELE/WHILELO/WHILELS, INDEX, variable VL (128..2048 via
  `arm64-run --vl`, 256-bit PReg storage), predicated `/M` ADD/SUB/AND/ORR/EOR and
  immediate ADD/SUB with optional <<8 shift, plus byte/half exclusive and
  acquire/release atomics LDXRB/STXRB/LDAXRB/STLXRB/LDXRH/STXRH/LDAXRH/STLXRH/LDARB/STLRB/LDARH/STLRH,
  extended MRS/MSR system registers SP_EL0/SP_EL1/NZCV/DAIF/CurrentEL/SPSel
  (EL1-only, trapping EL0 accesses), MPIDR_EL1 (read-only chip/emulated
  identification value), and FPCR/FPSR with writable-field masks (with
  FEAT_AFP bits [2:0] RES0/WI when AFP is absent) and CPACR/CPTR FP-access
  trap checks,
  CNTVOFF_EL2/CNTHCTL_EL2/CNTHP_CTL/TVAL/CVAL_EL2/CNTHV_CTL/TVAL/CVAL_EL2/
  CNTHPS_CTL/TVAL/CVAL_EL2/CNTHVS_CTL/TVAL/CVAL_EL2/
  SCTLR_EL2/TTBR0_EL2/TCR_EL2/MAIR_EL2/VPIDR_EL2,
  EL3 SCR_EL3/VBAR_EL3/ELR_EL3/SPSR_EL3/ESR_EL3/FAR_EL3/SCTLR_EL3/TTBR0_EL3/TCR_EL3/MAIR_EL3,
  HVC #imm16 (EC=0x16 entering EL2), SMC #imm16 (EC=0x17 entering EL3), EL3-only system-register
  access traps from lower ELs with ESR_EL3 EC=0x18 ISS, EL2-only/EL1-only system-register
  privilege traps with ESR_EL2/EL1 EC=0x18 ISS, CNTKCTL_EL1 EL0 timer/counter access
  control bits (EL0PCTEN/EL0VCTEN/EL0PTEN/EL0VTEN) and CNTHCTL_EL2 timer trap matrix, and vGIC
  virtualization registers ICH_HCR_EL2/ICH_VMCR_EL2 and the full 16-entry
  ICH_LR0-15_EL2 list register bank (mapped to 16 GicState listRegs, with
  generic LR4-15 MRS/MSR decode/read/write and ICH_LR_EL2.EOI bit 41),
  ICH_VTR_EL2 / ICH_MISR_EL2 / ICH_EISR_EL2 / ICH_ELRSR_EL2 and
  ICH_AP0R0-3_EL2 / ICH_AP1R0-3_EL2, SVE predicate logical
  AND/ORR/EOR/BIC and NAND/NOR/ORN with /Z zeroing, plus flag-setting
  ANDS/ORRS/EORS/BICS/NANDS/NORS/ORNS and NOTS/MOVS aliases with PredTest
  NZCV updates (tested in Arm64Example/SvePredLogic.lean),
  SVE UADDV/SADDV reductions, CNTVOFF_EL2 virtual-counter offset adjustment and
  CNTHCTL_EL2 physical timer access trapping to EL2, precise ESR_EL2 ISS encoding for
  trapped MRS/MSR system-register accesses, CNTHCTL_EL2 virtual timer/counter trap
  bits (EL1TVT bit13, EL1TVCT bit14), SVE unpredicated LSL/LSR/ASR immediate shifts
  (8/16/32/64-bit lanes), MUL, FP FADD/FSUB/FMUL, predicated compare CMPEQ/NE/GT/GE/HI/HS
  (with LT/LE/LO/LS alias decoding), predicated SDIV/UDIV with merge predication,
  SVE DUP lane, MLA/MLS, SMULH/UMULH, EXT byte extract, EOR3, predicated
  SMAX/SMIN/UMAX/UMIN, SVE/SVE2 ZIP1/ZIP2/UZP1/UZP2/TRN1/TRN2 permutes, REV,
  SVE2 BSL/BSL1N/BSL2N/NBSL/BCAX bitwise-select instructions, SVE2
  EORBT/EORTB cross-element exclusive-OR with destination half merging, SVE2
  widening absolute differences SABDLB/T and UABDLB/T, widening add/sub long
  SADDLB/T/UADDLB/T/SSUBLB/T/USUBLB/T, SADDLBT/SSUBLBT and add/subtract
  wide bottom/top SADDWB/T/SSUBWB/T/UADDWB/T/USUBWB/T, SVE2 histogram
  count HISTCNT with predicate-prefix counting for S/D elements and 16-byte
  segment histogram HISTSEG, SVE2 rounding-shift accumulate SRSRA/URSRA and
  shift-insert SLI/SRI for B/H/S/D elements, SVE2 predicate-driven vector
  COMPACT/SPLICE and CLASTA/CLASTB selection, SVE2p2 EXPAND copying
  lower-numbered source elements into active destination lanes with
  inactive zeroing, SVE INCP/DECP scalar
  predicate-count increments/decrements, SVE FEXPA floating-point
  exponential accelerator table lookup for S/D, SVE AES round/mix
  AESE/AESD/AESMC/AESIMC with 128-bit block transforms and 64-entry S-box
  tables, SVE2 SM4E/SM4EKEY four-round encryption/key-schedule transforms
  with SM4 S-box and L/L' linear layers, SVE2 SHA3 RAX1 64-bit
  rotate-left-by-1 and XOR, SVE2 i8mm SMMLA/UMMLA/USMMLA matrix
  multiply-accumulate with 4-byte dot products and 32-bit wrapping
  accumulators, SVE F32MM/F64MM FMMLA 2x2 FP32/FP64 matrix
  multiply-accumulate with VL-dependent 128/256-bit matrix groups and
  accumulator preservation below the FP64 matrix group size, SVE2 bitperm
  BEXT/BDEP/BGRP bit extraction, bit deposit and
  mask-based bit grouping for B/H/S/D elements, SVE2 complex add
  CADD/SQCADD with 90/270-degree rotation and signed saturating variants,
  SVE2 FP16/BF16 widening multiply-add FMLALB/FMLALT and
  BFMLALB/BFMLALT with exact half/bfloat16-to-FP32 conversion, plus
  indexed FMLALB/FMLALT/FMLSLB/FMLSLT and BFMLALB/BFMLALT/BFMLSLB/BFMLSLT
  with 3-bit split index selecting a halfword per 128-bit segment,
  SVE2 BF16 dot product BFDOT (vector and indexed element forms) and
  2x2 matrix multiply-accumulate BFMMLA
  with exact non-IEEE BFloat16 round-to-odd rounding, fixed input/output
  flush-to-zero, sequential BFDotAdd accumulation and default NaN behavior,
  SVE2 dot products FDOT FP16 2-way to FP32, FP8 2-way to FP16 and FP8
  4-way to FP32 in vector and indexed forms with segment indexing and FPMR
  formats/scaling, plus SVE2 BFCVT/BFCVTNT FP32-to-BF16 rounding narrow
  conversion with merge
  predicates and even/odd 16-bit destination placement,
  SVE2.1/SME2.1 non-widening BFloat16 arithmetic BFADD/BFSUB/BFMUL
  (unpredicated and predicated merging forms), predicated BFMAX/BFMIN/
  BFMAXNM/BFMINNM, predicated and indexed BFMLA/BFMLS with 3-bit split
  index selecting a halfword per 128-bit segment, and BFCLAMP via
  destructive Zd-bound min(max(Zn,Zd),Zm), encode/decode, SVE access
  checks and Arm64Example/SveBf16.lean, SVE2 complex integer
  multiply-add CMLA and signed saturating rounding doubling complex
  multiply-add high-half SQRDCMLAH with 0/90/180/270-degree rotations across
  B/H/S/D elements, SVE2p1/SME2 FP16/BF16 widening multiply-subtract
  FMLSLB/FMLSLT and BFMLSLB/BFMLSLT, SVE2 LD1RQB/H/W/D 128-bit
  load-and-replicate quadword with immediate/register offsets and predicate
  zeroing, SVE extending contiguous loads LD1B/H/W zero-extension and
  LD1SB/SH/SW sign-extension for 32/64-bit destinations with base,
  signed imm4*mul-VL and scaled scalar-register addressing, SVE narrowing
  contiguous stores ST1B/ST1H/ST1W for 32/64-bit source lanes with base,
  signed imm4*mul-VL and scaled scalar-register addressing, SVE floating-point
  complex add FCADD H/S/D with 90/270-degree rotations and predicate masking,
  SVE2 carry-long arithmetic ADCLB/ADCLT/SBCLB/SBCLT for 32/64-bit elements
  with bottom/top source selection, carry input from odd-lane bit 0 and carry
  output in the odd/high lane, SVE predicated FCPY and unpredicated FDUP
  floating-point immediate splat/merge for H/S/D elements, SVE FP16 scalar
  FMOV W/X<->H and predicated FP16 reductions FADDV/FADDA/FMAXV/FMINV/
  FMAXNMV/FMINNMV with scalar H accumulators and merge predicates, SVE structured
  contiguous loads/stores LD2B/H/W/D, LD3B/H/W/D, LD4B/H/W/D and
  ST2B/H/W/D, ST3B/H/W/D, ST4B/H/W/D with register groups modulo 32,
  base/register/immediate addressing, predicate zeroing/partial stores and
  element interleaving, SVE F64MM LD1ROB/H/W/D 256-bit load-and-replicate with base, signed imm4*32
  and scaled scalar-register addressing and tail zeroing for non-256-bit VL,
  HCR_EL2 IMO/FMO/AMO
  asynchronous exception routing to EL2 with SCR_EL3-over-EL2 precedence
  and EL2 exception entry/return, HCR_EL2.TVM/TRVM traps for EL1 virtual
  memory control registers SCTLR_EL1/TTBR0_EL1/TTBR1_EL1/TCR_EL1/MAIR_EL1/
  ESR_EL1/FAR_EL1/AFSR0_EL1/AFSR1_EL1/AMAIR_EL1/CONTEXTIDR_EL1 with ESR_EL2
  and EL2 exception entry, ACTLR_EL1 MRS/MSR state and
  HCR_EL2.TACR trapping EL1 ACTLR_EL1 reads/writes to EL2 with ESR_EL2,
  HCR_EL2.TSC trapping EL1 SMC to EL2
  with ESR_EL2 and HCR_EL2.TTLB EL1 TLB-maintenance trap predicate plus
  executable TLBI VMALLE1/VMALLE1IS/VAE1/VAE1IS decoding, EL1 TLB invalidation
  and TTLB EL2 trap with ESR_EL2, DC ZVA block zeroing with DCZID_EL0.BS
  configurable block size (default BS=4, 64 bytes), SCTLR_EL1.DZE controlling
  EL0 DC ZVA undefined-instruction exceptions, HCR_EL2.TDZ trapping EL0/EL1
  DC ZVA to EL2 with SYS ESR_EL2 syndrome, HCR_EL2.TID3 trapping EL1 reads of
  ID_AA64PFR0_EL1/ID_AA64MMFR0_EL1/ID_AA64ISAR0_EL1 to EL2, HCR_EL2.TID1
  trapping EL1 REVIDR_EL1/AIDR_EL1/SMIDR_EL1 reads to EL2, HCR_EL2.TID2
  trapping EL1 CCSIDR_EL1/CLIDR_EL1/CCSIDR2_EL1/CSSELR_EL1 and CTR_EL0 with
  SCTLR_EL1.UCT EL0-to-EL1 precedence, HCR_EL2.TID4 group-4 cache-ID traps,
  HCR_EL2.TID5 EL1 GMID_EL1 traps, HCR_EL2.FIEN ERXPFG EL1 traps to EL2
  below/with TERR precedence, HCR_EL2.AT EL1 AT S1E0/S1E1 translation
  instruction traps to EL2, HCR_EL2.TICAB EL1 IC IALLUIS traps to EL2,
  HCR_EL2.TOCU Point-of-Unification cache traps with host-EL0 exclusion,
  HCR_EL2.TTLBIS/TTLBOS Inner/Outer Shareable TLBI traps for EL1,
  SCR_EL3.TID3/TID5 EL1/EL2 ID-group-3 and GMID_EL1 read traps to EL3 with
  HCR-to-EL2 priority, SCR_EL3.FIEN EL1/EL2 ERXPFG fault-injection register
  traps to EL3 with HCR/SCR TERR priority, SCR_EL3.TWERR EL1/EL2 writes to
  error-record registers trapped to EL3 with HCR/SCR TERR priority,
  SCR_EL3.NSE/NS RME Secure/NonSecure/Realm lower-EL security selection
  with ERET restoration, SCR_EL3.PFAREn EL1/EL2 PFAR_EL1 traps to EL3 below
  FGT2 priority,
  SCR_EL3.SRMASKEn and HCRX_EL2.SRMASKEn mask-register EL1/EL2 traps with
  HCRX-to-EL2 priority over SCR-to-EL3 and FGT2 override, SCR_EL3.RCWMASKEn
  EL1/EL2 RCWMASK_EL1/RCWSMASK_EL1 traps to EL3 with HFGRTR_EL2/HFGWTR_EL2
  bit 56 for RCWMASK_EL1 and FGT2 HFGRTR2_EL2/HFGWTR2_EL2 bit 2 for
  RCWSMASK_EL1 overrides, SCR_EL3.TMEA
  masked synchronous-external-abort and physical-SError routing to EL3
  with HCR TEA/AMO/TGE EL2 precedence, SCR_EL3.EASE EL3 synchronous-external
  abort SError-vector selection and SCR_EL3.NMEA unmasked EL3 physical
  SError delivery, SCR_EL3.EnDSE/DSE FEAT_E3DSE delegated SError pending
  state, AArch64_DelegatedSErrorTarget routing/masking across EL0-EL2 with
  HCR_EL2.AMO, HCRX_EL2.TMEA, host TGE/E2H and PSTATE.A, exception delivery
  clearing DSE, ISR_EL1.A delegated view, ESB Hint #16 synchronization,
  tested in Arm64Example/E3Dse.lean,
  DC ISW/CSW/CISW set/way cache maintenance
  with EL0-EL1 and HCR_EL2.TSW EL1-EL2 trap precedence, DC IVAC/CVAC/CVAU/
  CIVAC/CIGVAC/CIGDVAC/CVAP/CVADP/CGVAC/CGDVAC/CGVAP/CGDVAP/CGVADP/CGDVADP/
  IGVAC/IGDVAC and ISW/CSW/CISW/IGSW/IGDSW/CGSW/CGDSW/CIGSW/CIGDSW set/way
  cache maintenance and IC IVAU/IALLU/IALLUIS cache maintenance
  with SCTLR_EL1.UCI EL0 gating and HCR_EL2.TPCP/TPU EL2 traps, HCR_EL2.TID0
  ID_PFR0_EL1 and TIDCP implementation-defined system-register traps,
  HCR_EL2/SCR_EL3 TLOR and TERR trap precedence for LORegion and RAS
  error-record registers with EL0/EL1/EL2/EL3 routing, and MMU-aware DC ZVA translation/
  permission data aborts,
  HCR_EL2.TWI/TWE trapping EL1 WFI/WFE
  to EL2 with ESR_EL2, SCR_EL3.TWI/TWE trapping WFI/WFE from EL2/EL1/EL0
  to EL3 with SCTLR_EL1.nTWI/nTWE EL0-to-EL1 precedence and HCR_EL2-to-EL3
  precedence, SCR_EL3.HCE disabling HVC at EL1/EL0 as undefined instructions
  and SCR_EL3.SMD disabling SMC at EL1/EL0 with precedence over HCR_EL2.TSC,
  HCR_EL2.TGE routing all EL0 synchronous/asynchronous
  exceptions to EL2 with SCR_EL3 routing precedence and ERET back to EL0,
  HCR_EL2.TEA synchronous external abort routing following Arm
  SyncExternalAbortTarget with SCR_EL3.EA/EL3, TEA/TGE-to-EL2 and EL2/EL1
  fallback precedence plus Data Abort ESR DFSC 0x10, HCR_EL2.E2H and
  ELIsInHost(VHE) state predicates with EL2 host-mode EL1-to-EL2 system
  register bank redirection (SCTLR/TTBR0/TCR/MAIR/VBAR/ELR/SPSR/ESR/FAR/
  SP_EL1/CNTKCTL), VHE TGE host EL0-to-EL2 ERET/exception transitions,
  CPACR_EL1/CPTR_EL2 registers with non-VHE TFP/TZ/TSM and VHE E2H
  FPEN/ZEN/SMEN format switching, combined FP/SVE/SME access checks,
  VHE host EL0 timer/counter control through CNTHCTL_EL2 EL0 enable bits
  and E2H relocation of EL1 physical counter/timer control bits,
  additional TLBI VAAE1/VALE1/VAALE1 and IS variants with TTLB traps,
  ASID-tagged TLB entries and TLBI ASIDE1/ASIDE1IS ASID invalidation,
  HCR_EL2.VSE virtual SError injection to guests with PSTATE.A masking,
  HCR_EL2 DC/SWIO/CD/ID/FWB/DCT memory controls: effective SCTLR_EL1.M
  gating with host-EL0 override, stage-1-disabled default cacheable/tagged
  attributes, stage-2 Normal-NC instruction/data forcing, FWB stage-2
  descriptor attribute combination, DC ISW-to-CISW effective operation
  overlay, and Arm64Example/HcrMemAttr.lean,
  HCR_EL2.PTW protected table-walk control: effective PTW with HCR_EL2.TGE
  suppression, stage-1 table-walk combined stage-2 memory attributes under
  FWB/CD/ID, Device-table-walk Permission-fault predicate, Normal-NC
  treatment when PTW=0, tested in Arm64Example/HcrPtw.lean,
  HCR_EL2.BSU/FB barrier and TLBI broadcast controls: DMB/DSB option
  shareability mapping, EL0/EL1 effective BSU upgrade with {E2H,TGE}
  suppression, recorded effective barrier kind/shareability, TLBI broadcast
  classification for basic/ASIDE/range/OS/TLBIW variants, EL1 Non-shareable
  ForcedISH FB upgrade with HCR_EL2.TGE suppression, tested in
  Arm64Example/HcrBarrierTlbi.lean,
  FEAT_TWED WFE* trap delay controls: HCR_EL2/SCTLR_EL1/EL2/SCR_EL3
  TWEDEn/TWEDEL fields (HCR valid mask including bits 59 and [63:60],
  SCTLR bits 45 and [49:46], SCR_EL3 bits 29 and [33:30]), 2^(TWEDEL+8)
  minimum delay selection per trap target with host-EL0 SCTLR_EL2 selection,
  recorded WFE/WFET wait-trap delay versus WFI/WFIT, tested in
  Arm64Example/HcrTwed.lean,
  SVE LD1RB/H/W/D
  replicate loads with zeroing predicates and scaled immediate offsets,
  mixed-width zero/sign-extending LD1RB/H/W/D and LD1RSB/RSH/RSW
  replicate loads into wider B/H/S/D elements with 16-entry SVE dtype
  decode and source-scaled immediate offsets, PTRUE full pattern semantics
  (POW2, VL1..VL8, VL16..VL256, MUL3, MUL4, ALL and reserved zero patterns)
  for B/H/S/D element widths, PFALSE
  predicate clear, MOVPRFX predicated zeroing/merging prefix copy, and SME2
  ZERO {ZT0} (clearing the 64-byte ZT0 lookup table), SVE predicated
  SVE integer compare-immediate CMPEQ/CMPNE/CMPGT/CMPGE/CMPLT/CMPLE
  signed imm5 and CMPHS/CMPHI/CMPLO/CMPLS unsigned imm7 forms across
  B/H/S/D elements with governing predicates, plus vector compare
  LT/LE/LO/LS alias encodings, SVE compare-with-wide-elements B/H/S vs
  64-bit D elements for signed/unsigned compare kinds, SVE floating-point
  compare-with-zero FCMEQ/FCMNE/FCMGE/FCMGT/FCMLT/FCMLE for H/S/D and
  vector FCMLE/FCMLT/FCMUO support, SVE INSR scalar insert with element
  shift and low-width masking, SVE FABD floating-point absolute difference
  for H/S/D with merge predicates, SVE2 XAR per-element XOR-and-rotate
  with 7-bit tszimm decoding for B/H/S/D, SVE FMULX floating-point multiply
  with signed 0*Inf to ±2.0 handling for H/S/D, SVE FDIVR reversed
  floating-point divide Zm/Zdn for H/S/D with merge predicates, and SVE predicated
  floating-point FDIV/FMAX/FMIN/FMAXNM/FMINNM preserving inactive lanes, SVE
  predicated and unpredicated FP16 binary FADD/FSUB/FMUL/FDIV/FMAX/FMIN/
  FMAXNM/FMINNM with merge predicates, NaN-propagating FMAX/FMIN and
  number-selecting FMAXNM/FMINNM, SVE
  MOV (immediate) with optional LSL #8 and integer SMAX/SMIN/UMAX/UMIN
  immediate forms, SVE2 saturating predicate-count scalar and vector
  increments/decrements SQINCP/UQINCP/SQDECP/UQDECP with 8/16/32/64-bit
  scalar saturation and 16/32/64-bit vector lane saturation, SVE2
  FCVTNT/FCVTLT top-half narrowing/widening FP conversions and FCVTX
  double-to-single round-to-odd conversion, SVE2 FEAT_F8F16MM/F8F32MM
  widening FP8-to-FP16/FP32 FMMLA matrix multiply-accumulate with FPMR
  format/scaling controls, plus SVE2 FMMLA widening FP16-to-FP32
  matrix multiply-accumulate with exact single-rounded FPDot pair products and
  architectural intermediate rounding (non-widening FMMLA preserves the
  architecturally specified rounded products/sum), SVE2 FCMLA complex multiply-add
  with #0/#90/#180/#270 immediate rotations for H/S/D and per-lane predicate
  merge, SVE FSCALE floating-point exponent adjustment with signed scale,
  subnormal tie-to-even rounding, overflow/underflow and NaN handling, SVE MAD/MSB
  multiply-add/subtract to multiplicand for B/H/S/D with predicate merge and
  modulo wraparound, SVE trigonometric FTSMUL/FTSSEL/FTMAD with hard-wired
  coefficient tables, sign-bit/quadrant selection and strict fused FTMAD
  multiply-add, SVE2 BFSCALE bfloat16
  exponent adjustment sharing the FSCALE encoding space with bfloat16
  subnormal/tie-to-even/NaN handling, SVE2 FRECPX reciprocal-exponent
  for H/S/D with NaN/infinity/zero/subnormal handling, SVE unpredicated
  FRECPE/FRSQRTE for H/S/D vectors with FPCR.AH/FEAT_AFP/FEAT_RPRES
  behavior and variable VL (tested in Arm64Example/SveFrecp.lean,
  sve/sve180.S and sve/sve181.S), SVE2 FLOGB base-2
  logarithm exponent extraction H/S/D (normal, subnormal, zero, infinity and
  default NaN; runner-verified because QEMU 8.2.2 returns raw integer exponent
  bits instead of floating-point results), SVE prefetch hints
  PRFB/PRFH/PRFW/PRFD with scalar-plus-VL-immediate and scalar-plus-scalar
  addressing, SVE first-fault LDFF1 and non-fault LDNF1 contiguous loads with
  real readable-range fault detection, post-first-fault suppression, whole-element
  FFR clearing from the suppressed lane onward and first-active LDFF1 SIGSEGV
  delivery, with
  scalar base, scalar+scalar shifted offset, signed imm4*VL addressing and
  B/H/W/D signed/zero widening, SVE unpredicated MOVPRFX whole-register prefix copy, and SVE2 DUPM 32/64-bit logical bitmask-immediate
  replication (including DecodeBitMasks validation), GICv3 ICC_HPPIR1_EL1
  highest-priority-pending, ICC_RPR_EL1 running-priority, and ICC_DIR_EL1
  deactivation registers with guest vGIC list-register support,
  ICC_CTLR_EL1.EOImode priority-drop/deactivate split and active-priority
  stack accounting (priorityDropped bitmask), SVE predicated integer unary
  ABS/NEG/NOT/CLS/CLZ/CNT/RBIT with merge predicates and all B/H/S/D widths,
  basic GICv3 LPI configuration/pending/priority/ack/EOI state, GICR
  PROPBASER/PENDBASER, ITS translation table/command registers, strict
  ARM 32-byte ITS command queue words for MAPD/MAPC/MAPTI/MOVI/INV/DISCARD/CLEAR
  with official opcodes and DW0..DW3 field packing, CWRITER/CREADR progression,
  memory-backed LPI config/pending tables (PROPBASER/PENDBASER base alignment
  and bit-per-LPI pending addressing), and a 32-byte memory-backed ITS command
  queue read/decoded from CBASER memory,
  SVE predicated floating-point unary FABS/FNEG/FSQRT for H/S/D elements
  (including FP16 sign-bit operations and IEEE half-precision square root), and
  predicated FP rounding (FRINTN/P/M/Z/A/X/I, including FP16 half-precision
  rounding with sign-preserving zero results) plus SVE pairwise FP16
  FADDP/FMAXP/FMINP/FMAXNMP/FMINNMP with alternating Zd/Zm pair selection
  and merge predicates, plus signed/unsigned
  int-to-FP/FP-to-int conversions for H/S/D elements, including FP16
  SCVTF/UCVTF and saturating truncating FCVTZS/FCVTZU (NaN to zero,
  signed/unsigned saturation bounds), and cross-size S<->D
  conversions/FCVTZS/FCVTZU/SCVTF/UCVTF with 64-bit slot striding and merge
  predicate semantics, and guest vGIC LPI/ITS integration: memory-backed guest
  ITS command submission/doorbell, LPI config/pending table load/writeback,
  guest LPI acknowledge/EOI/HPPIR1, IRQ exception delivery, and virtual-timer
  routing to a configured LPI, and SVE predicated variable shifts
  LSL/LSR/ASR with out-of-range shift semantics and merge predicates, and
  SVE2 SABD/UABD predicated absolute difference plus PMUL polynomial
  multiply over bytes, and SVE TBL one/two consecutive-register table
  lookup with out-of-range index zeroing, strict GICv3 ITS tables with ARM
  Device Table (DTE Valid/Size/ITTAddr), Collection Table (CTE Valid/RDBase with
  GITS_BASER type 4 validation for MAPTI/MOVI), 12-byte ITT entries
  (Valid/IntType/24-bit INTID/ICID/VPEID + doorbell word), GICv4 vPE Table
  (VTE Valid/VPT size/VPT address/RDBase, direct and indirect), multi-level
  indirect Device/Collection/vPE tables with level-1 valid bit63 and 51-bit
  L2 pointers, official MAPD/MAPC/MAPTI/MOVI/DISCARD/CLEAR command processing
  into guest vGIC and stage-2 guest-MMU translated ITS queue/table writes,
  official GICv4 vPE/vLPI command words VMAPP/VMAPTI/VMOVI/VMOVP/VINVALL/VSGI
  with vPE table validation, virtual ITE IntType/INTID/VPEID/doorbell
  read/write, virtual LPI pending/active/ack/EOI state integrated into guest
  vGIC interrupt delivery, vSGI pending/clear state, GICv4.1
  GICR_VPROPBASER/GICR_VPENDBASER virtual LPI configuration/pending table state
  and memory-backed load/writeback, vPE scheduling/descheduling with active
  VPENDBASER VPT synchronization, VMAPP/VMOVI VPT pending-bit migration, guest
  vGIC vLPI config/pending table integration, guest-MMU GICv4 VMAPP writes,
  remaining ITS commands INT/SYNC/INVALL/MOVALL/VMAPI with virtual ITE
  injection/clear, VPT dirty/pendinglast/IDAI status-bit updates and writeback
  dirty clearing, GICv4.1 VSGI priority/group configuration, pending ordering,
  guest vGIC virtual SGI acknowledge/EOI/delivery, ITS command-queue stall on
  malformed entries and consume-with-error accounting, and SVE2 signed/unsigned
  4-way byte dot-product accumulate SDOT/UDOT into 32-bit SVE lanes, SVE2
  MATCH/NMATCH byte equality predicates with governing-predicate zeroing,
  SVE2 narrowing right shifts SHRNB/SHRNT/RSHRNB/RSHRNT (B<-H and S<-D,
  bottom/top half destination placement and rounding), SVE2 saturating extract
  narrow SQXTNB/SQXTNT/UQXTNB/UQXTNT/SQXTUNB/SQXTUNT for B/H/S destinations,
  SVE2 narrowing add-high ADDHNB/ADDHNT/RADDHNB/RADDHNT and subtract-high
  SUBHNB/SUBHNT/RSUBHNB/RSUBHNT for B/H/S destinations, SVE2 saturating
  accumulate SUQADD/USQADD with merge-predicate semantics, SVE2 saturating
  absolute/negate SQABS/SQNEG for B/H/S/D with merge predicates, SVE2 halving
  add SHADD/UHADD/SRHADD/URHADD and halving subtract
  SHSUB/UHSUB/SHSUBR/UHSUBR, pairwise add/min/max
  ADDP/SMAXP/SMINP/UMAXP/UMINP for B/H/S/D, widen-and-accumulate
  long pairwise SADALP/UADALP with merge predicates, polynomial
  multiply long bottom/top PMULLB/PMULLT, absolute-difference accumulate
  SABA/UABA, long SABALB/SABALT/UABALB/UABALT, saturating doubling multiply
  high SQDMULH/SQRDMULH, accumulate SQRDMLAH/SQRDMLSH, long multiply
  accumulate/subtract SMLAL*/SMLSL*/UMLAL*/UMLSL* bottom/top, widening
  multiply SMULLB/SMULLT/UMULLB/UMULLT, signed saturating doubling
  multiply-add/subtract long SQDMLAL*/SQDMLSL*, signed saturating
  doubling multiply long SQDMULLB/SQDMULLT, non-temporal contiguous
  loads/stores LDNT1B/H/W/D and STNT1B/H/W/D with base/immediate/scalar
  addressing, table lookup extend TBX preserving out-of-range destination
  elements, predicated sign/zero extend SXTB/SXTH/SXTW/UXTB/UXTH/UXTW,
  predicate break BRKA/BRKB with Pg/Z and Pn scanning plus BRKAS/BRKBS
  (setting First/None/!Last flags), break propagation BRKPA/BRKPB and
  BRKPAS/BRKPBS, and next-partition BRKN/BRKNS with last-active gating
  (tested in Arm64Example/SvePredBreak.lean), predicate permutation
  ZIP1/ZIP2/UZP1/UZP2/TRN1/TRN2 and REV preserving element-width predicate
  bit groups, predicated immediate
  shifts LSL/LSR/ASR, saturating left shifts SQSHL/UQSHL/SQSHLU, variable
  saturating shifts SQSHL/UQSHL and rounding saturating shifts
  SQRSHL/UQRSHL with signed shift counts, saturating narrow right shifts
  SQSHRNB/T/SQRSHRNB/T/UQSHRNB/T/UQRSHRNB/T for B/H/S destinations,
  SQSHRUNB/T and SQRSHRUNB/T signed-to-unsigned saturating narrow right
  shifts, non-saturating SHRNB/T and RSHRNB/T with H<-S destination support, and SVE
  floating-point reductions
  FADDV/FMAXV/FMINV/FMAXNMV/FMINNMV for S/D elements, and integer reductions
  SMAXV/SMINV/UMAXV/UMINV for B/H/S/D elements, and bitwise reductions
  ANDV/ORV/EORV for B/H/S/D elements including empty-predicate identities,
  SVE2 signed/unsigned rounding variable shifts SRSHL/URSHL, and SVE
  LASTA/LASTB last-active element extraction with wrap-around edge behavior,
  and SVE first-fault register SETFFR/RDFFR/WRFFR with VL-width PReg FFR
  state and predicated zeroing, and SVE FADDA scalar-accumulating
  floating-point reduction for S/D elements, and SVE scalar-base gather
  loads/scatter stores LD1W/ST1W (UXTW/SXTW scaled/unscaled) and LD1D/ST1D
  (LSL #3 scaled/unscaled), and SVE predicated MOV/CPY immediate and
  scalar-register forms with merge-predicate semantics, and SVE2 rounding
  immediate shifts SRSHR/URSHR for B/H/S/D elements (round-half-toward-+inf,
  T-bit size encoding and 64-bit split sz/imm fields),
  predicated SEL, CNTP predicate count, RDVL/ADDVL vector-length scalar arithmetic,
  ADDPL predicate-length scalar add (with SP base/destination), PTRUES
  predicate initialization from pattern with PredTest NZCV flags (tested in
  Arm64Example/SvePredUtil.lean), and SVE CNOT predicated boolean inversion
  with merging/Z zeroing forms (tested in Arm64Example/SveCnot.lean), SVE
  predicate unpack PUNPKLO/PUNPKHI and flag-setting RDFFRS first-fault
  register read (tested in Arm64Example/SvePredMisc.lean), and SVE2p2 LASTP
  scalar last-active-true predicate element index with -1 for none (tested
  in Arm64Example/SveLastp.lean), and SVE predicated floating-point immediate
  FADD/FSUB/FMUL/FSUBR/FMAX/FMIN/FMAXNM/FMINNM with vector FSUBR (tested in
  Arm64Example/SveFpImm.lean), SVE ASRD arithmetic shift for divide and
  reversed variable shifts/divides ASRR/LSRR/LSLR/SDIVR/UDIVR (tested in
  Arm64Example/SveRevArith.lean), SVE2 complex integer CMLA (indexed) and
  CDOT (vectors/indexed) (tested in Arm64Example/SveComplexInt.lean), and
  saturating rounding doubling complex multiply-add high SQRDCMLAH (indexed)
  (tested in Arm64Example/SveSqrdcmlaIdx.lean), and reversed rounding and
  saturating shifts SRSHLR/URSHLR/SQSHLR/UQSHLR/SQRSHLR/UQRSHLR (tested in
  Arm64Example/SveRevSatShift.lean), and SVE REVB/REVH/REVW reverse bytes/
  halfwords/words within elements with merging and zeroing predication
  (tested in Arm64Example/SveRevWithin.lean), and SVE2 shift-left-long by
  immediate SSHLLB/SSHLLT/USHLLB/USHLLT (tested in
  Arm64Example/SveShiftLong.lean), and SVE2 FCVTXNT double-to-single
  round-to-odd narrowing into odd destination elements with merging/zeroing
  predication (tested in Arm64Example/SveFcvtxnt.lean), and SVE2
  SQDMLALBT/SQDMLSLBT saturating doubling multiply-add/subtract bottom-by-top
  (tested in Arm64Example/SveSqdmLongBT.lean), and SVE2 saturating scalar/
  vector increments/decrements SQINC/SQDEC/UQINC/UQDEC by predicate
  constraint count with immediate multiplier (tested in
  Arm64Example/SveSatIncDec.lean), and reversed subtract SUBR (vectors and
  immediate), SQSUBR and UQSUBR (tested in Arm64Example/SveRevSub.lean), and
  SVE2p2 FIRSTP scalar first-active-true predicate element index with -1 for
  none (tested in Arm64Example/SveFirstp.lean), and SVE2 indexed widening
  multiply-accumulate/subtract SMLALB/T/SMLSLB/T/UMLALB/T/UMLSLB/T and
  SQDMLALB/T/SQDMLSLB/T plus indexed SQRDMLAH/SH (tested in
  Arm64Example/SveIndexedMulLong.lean), and SVE2 SSUBLTB signed long
  subtract (top - bottom) (tested in Arm64Example/SveSubLTB.lean), and
  SVE2 PMLAL multi-vector polynomial multiply long accumulate over 128-bit
  carry-less products (tested in Arm64Example/SvePmlal.lean), and AdvSIMD
  integer compare-to-zero CMEQ/CMGE/CMGT/CMLE/CMLT for 8B/16B/4H/8H/2S/4S/2D
  (tested in Arm64Example/AdvSimdCmpZero.lean), and FEAT_LRCPC3 AdvSIMD
  LDAP1/STL1 single-element load/store to one 64-bit lane (tested in
  Arm64Example/AdvSimdLdapStl1.lean),
  SVE2 saturating SQADD/UQADD/SQSUB/UQSUB and widening unpack
  SUNPKLO/SUNPKHI/UUNPKLO/UUNPKHI, SVE scalar+scalar contiguous
  LD1B/H/W/D / ST1B/H/W/D register-offset addressing, SVE floating-point
  FMLA/FMLS/FMAD/FMSB/FNMLA/FNMLS/FNMAD/FNMSB merge-predicated FMA family
  for H/S/D with strict single-rounding fused addend+product via exact wide
  significand alignment and round-to-nearest-even, scalar S/D
  FMADD/FMSUB/FNMADD/FNMSUB, AdvSIMD FMLA/FMLS 4S/2D, SVE FCMLA and
  FP16/BF16 widening FMLAL/FMLSL on the same fused path (including FP16 FMA
  and negated-FMA forms with full/partial predicate coverage), SVE FP compare predicates
  FCMEQ/FCMNE/FCMGE/FCMGT/FACGE/FACGT (32/64-bit), SVE scalar count/inc/dec
  CNTB/H/W/D, INCB/H/W/D, DECB/H/W/D and non-saturating vector
  INCD/INCH/INCW and DECD/DECH/DECW with pattern and MUL immediate
  scaling and wrapping H/S/D lanes,
  FP/SIMD register-offset LDR/STR S/D/Q with UXTW/SXTW/LSL scaled options,
  32-bit shifted-register W-operand ROR correctness, LSL/LSR/ASR/ROR shifted
  ADD/SUB/ADDS/SUBS/CMP W/X forms,
  register-offset load/store with UXTW/SXTW/scaled addressing, LDUR/STUR Q,
  post/pre-index byte/half memory ops, vector DUP GPR/scalar shift-vector,
  XTN/XTN2 and SHLL/SHLL2, an initial SME state (SVCR SM/ZA bits and ZA array) with
  SMSTART/SMSTOP control, SVCR MRS/MSR access, ZERO {ZA}, and SME ZA tile MOVA
  (Z<->ZA horizontal/vertical slices with 8/16/32/64-bit tiles and merge predicates),
  LD1B/H/W/D and ST1B/H/W/D to/from ZA slices, SME2 MOVAZ and ZT0 LDR/STR,
  SME2 MOVT ZT0 from vector (VL-modulo indexed 128/256/512-bit segments with
  imm-zero clearing) and scalar MOVT between X registers and 512-bit ZT0,
  SVE2p1/SME2 PTRUE predicate-as-counter encoding and SME2 multi-vector SEL
  for two/four consecutive Z registers using exact CounterToPredicate count,
  invert, element-size block expansion and cross-element-size semantics,
  SVE2.1/SME2 predicate-as-counter CNTP/PEXT single and pair extraction,
  WHILELT/WHILELE/WHILEGT/WHILEGE/WHILELO/WHILELS/WHILEHI/WHILEHS 2/4-vector
  predicate-as-counter generation with EncodePredCount, PredCountTest NZCV
  flags, signed/unsigned 64-bit comparisons and wrap semantics,
  SME ADDHA/ADDVA vector-to-ZA-tile accumulation, SME2 SMOPA/UMOPA/SUMOPA/USMOPA
  8/16-bit to 32-bit outer-product accumulation into ZA tiles, SME FMOPA/FMOPS
  32-bit floating-point outer-product accumulate/subtract into ZA .S tiles (merge
  predicates per row/column, VL-dependent tile dimensions), SME BFMOPA/BFMOPS
  BF16-to-FP32 outer-product accumulate/subtract (two BF16 products per 32-bit tile
  element), SME2 multi-vector MOVA moving two/four consecutive Z registers to
  and from horizontal/vertical ZA slices with group-aligned index rounding and
  offset semantics, SME2 array-form MOVA moving two/four Z registers to and from
  ZA single-vector groups with VL/group-strided row selection, Wv+offset modulo
  vstride indexing and 8/16/32/64-bit element-interpretation equivalence,
  SME2p1 ZERO single/double/quad-vector groups across 1/2/4
  ZA vector groups with VL-strided row selection, and SME2 LUTI2/LUTI4 ZT0
  lookup-table expansion with 1/2/4 destination registers and 8/16/32-bit elements,
  SVE/SME/FP access-trap checks (CheckSMEEnabled, CheckSVEEnabled,
  CheckStreamingSVEEnabled, CheckStreamingSVEAndZAEnabled,
  CheckSMEAndZAEnabled, CheckSMEZT0Enabled) with CPACR_EL1/CPTR_EL2 VHE format
  handling, streaming/ZA state traps, SME access-trap ESR (EC=0x1D,
  ISS[2:0] trap types), SVE/FP access-trap ESRs, and architectural
  route-to-EL2/EL1/EL3 exception entry for trapped instruction execution in
  the system step,
  SMSTART/SMSTOP and SVCR writes implementing ResetSVEState (Z/P/FFR zeroing
  and FPSR=0x0800009F on SM transitions) and ResetSMEState (ZA and ZT0 clearing
  when enabling ZA), SMCR_EL1/EL2/EL3 (LEN/FA64/EZT0) and CPTR_EL3 (EZ/ESM/TFP)
  registers with VHE SMCR_EL1-to-SMCR_EL2 redirection, SMCR_ELx.EZT0 ZT0 access
  traps, CPTR_EL3.TCPAC traps for EL2 CPTR_EL2/CPTR_EL3 and CPACR_EL1 accesses
  (plus CPTR_EL2.TCPAC EL1 CPACR_EL1 traps with EL2-over-EL3 precedence), and
  CPTR_EL3 access-trap routing,
  SMCR_EL1/EL2/EL3.LEN streaming VL selection (EL1/EL2/EL3 min-constraint and
  host-EL0 rules capping the base VL), FA64 streaming-mode legality checks
  (SMCR_EL1/2/3.FA64, IsFullA64Enabled), CheckNonStreamingSVEEnabled traps for
  non-streaming SVE loads/gathers/FEXPA/COMPACT/FADDA/FFR operations, and
  FA64 gating of full-A64/NEON vector instructions while scalar A64 remains
  allowed in streaming mode,
  HCR_EL2.NV/NV1/NV2 effective NVx state, VNCR_EL2 base-address register
  (low 12-bit write masking), NV2 memory redirection at EL1 for modeled EL1/EL2
  and virtual timer system registers (HCR_EL2/VTCR_EL2/VTTBR_EL2/CNTVOFF_EL2/
  VNCR_EL2 and NV1-gated CNTV_CTL/CVAL_EL0, CNTP_CTL/CVAL_EL0, CPACR_EL1,
  SMCR_EL1 and related EL1 state) via VNCR_EL2+offset, with MRS/MSR
  end-to-end redirect tests and EL2/EL1 trap precedence,
  NV/NV2 nested virtualization completion slices: SPSR_EL1 virtual-EL2 M[3:2]
  reporting on EL1-to-EL1 exception entry, ERET trap to EL2 with EC=0x1A
  (0x6A000000) under effective HCR_EL2.NV, NV2 EL2-to-EL1 register
  redirection (ELR/ESR/FAR/SPSR_EL2 to _EL1), NV1 stage-1 permission mode
  (AP/PXN/UXN decode changes and AArch64_IsUnprivAccessPriv), and HCR_EL2
  valid writable-bit masking (0x2C3C9FFFE1F9),
  nested virtual timer interrupt routing: CNTHCTL_EL2 ECV/EL1NVPCT/EL1NVVCT/
  CNTVMASK/CNTPMASK bits and writable mask (0xFFFFF), Root/Realm CNTHCTL timer
  mask override for CNTP/CNTV expiry, physical PPI 30 routing to EL1/L2 via
  HCR_EL2.IMO/FMO/AMO, virtual timer expiry injected as virtual IRQ to EL1 when
  IMO=1 and TGE=0 or presented as physical PPI 27 otherwise, HCR_EL2.VI/VF/VSE
  forced virtual interrupts with DAIF masking, IMO/FMO/AMO and TGE gating,
  SError > FIQ > IRQ priority, physical-before-virtual preemption, and vGIC
  virtual IRQ/FIQ/SError EL1-target delivery gated by IMO/FMO/AMO and
  CNTHCTL_EL2.CNTVMASK,
  CNTP/CNTV EL02 alias handling and TVAL views: CNTP_TVAL_EL0/CNTV_TVAL_EL0,
  CNTP_TVAL/CTL/CVAL_EL02 and CNTV_TVAL/CTL/CVAL_EL02 decode/encode,
  signed 32-bit down-counter TVAL reads/writes, EL1NVPCT/EL1NVVCT traps taking
  precedence over NV2 redirection, NV2 NO_NV1 memory redirection of EL02
  CTL/CVAL aliases when NV2=1/NV1=0, and EL1 NVx=111 EL02 trap behavior,
  remaining NV/NV2 EL2/EL1 redirection table: VPIDR_EL2/VMPIDR_EL2/TPIDR_EL2/
  HCRX_EL2/HSTR_EL2/CNTPOFF_EL2/SP_EL1 always-on NV2 memory slots, NV1-gated
  CONTEXTIDR_EL1/AFSR0_EL1/AFSR1_EL1/AMAIR_EL1/ZCR_EL1/TFSR_EL1 slots, and
  TFSR_EL2 NV2 register redirection to TFSR_EL1 with encode/decode and
  end-to-end MRS/MSR tests,
  FEAT_FGT fine-grained traps: HFGRTR_EL2/HFGWTR_EL2/HDFGRTR_EL2/HDFGWTR_EL2/
  HFGITR_EL2 MRS/MSR encodings and writable field masks, SCR_EL3.FGTEn gating
  of EL2 FGT-register access (EL3 trap when disabled) and EL0/EL1 access
  traps to EL2, NV2 VNCR redirect offsets for all five FGT registers,
  HFGRTR/HFGWTR fine-grained read/write system-register traps for modeled
  EL1/EL0 registers with host-EL0 exclusion, inactive-when-FGTEn=0 behavior
  and FGT-to-EL2 priority over SCR_EL3 traps, plus HFGITR_EL2 traps for
  SVC_EL0/SVC_EL1, ERET (priority over NV), DC ZVA, TLBI VMALLE1/VAE1 and
  ASIDE1/VAAE1/VALE1/VAALE1 inline/IS variants, and DC/IC cache maintenance
  operations with end-to-end tests,
  FEAT_FGT2 and debug/PMU fine-grained traps: HDFGRTR2_EL2/HDFGWTR2_EL2/
  HFGRTR2_EL2/HFGWTR2_EL2/HFGITR2_EL2 and FGWTE3_EL3 (W1S) MRS/MSR
  encodings, field masks, SCR_EL3.FGTEn2 gating of EL2 FGT2-register access
  (EL3 trap when disabled) and EL0/EL1 access traps to EL2, plus modeled PMU
  and debug system registers PMCR_EL0/PMCNTENSET_EL0/PMCNTENCLR_EL0/
  PMINTENSET_EL1/PMINTENCLR_EL1/PMOVSSET_EL0/PMOVSCLR_EL0/PMSELR_EL0/
  PMSWINC_EL0/PMCCNTR_EL0/PMCCFILTR_EL0/PMUSERENR_EL0/PMCEID0_EL0/
  PMCEID1_EL0/PMMIR_EL1/MDSCR_EL1/OSLAR_EL1/OSLSR_EL1/OSDLR_EL1/
  DBGPRCR_EL1 with set/clear/storage semantics and HDFGRTR_EL2/HDFGWTR_EL2
  read/write fine-grained traps (including write-only PMCR/PMSWINC/OSLAR
  bits, FGTEn and host-EL0 gating, and debug W1S FGWTE3_EL3),
  FGT2 active-low bit traps wired to modeled HFGRTR2/HFGWTR2 target
  registers PFAR_EL1/ERXGSR_EL1/RCWSMASK_EL1/SCTLRMASK_EL1/ACTLRMASK_EL1/
  CPACRMASK_EL1/TCRMASK_EL1/TCR2MASK_EL1/CPACRALIAS/SCTLRALIAS/SCTLR2ALIAS/
  TCRALIAS/TCR2ALIAS/ACTLRALIAS_EL1 and HDFGRTR2/HDFGWTR2 PMU/debug targets
  PMECR_EL1/PMIAR_EL1/PMUACR_EL1/MDSELR_EL1/MDSTEPOP_EL1/PMICNTR_EL0/
  PMICFILTR_EL0 with n-bit 0=trap/1=no-trap semantics, FGTEn2/host-EL0
  gating, ERXGSR read-only semantics and FGT2 NV2 VNCR redirect offsets
  (HDFGRTR2 0x1A0, HDFGWTR2 0x1B0, HFGRTR2 0x2C0, HFGWTR2 0x2C8,
  HFGITR2 0x310) plus MDSCR_EL1 0x158 and end-to-end MRS redirect,
  HFGITR2_EL2 instruction traps: TSB CSYNC with active-high TSBCSYNC bit 0
  trapping as Other instruction (ESR_EL2 EC=0x0A, ISS=4, 0x2A000004) and
  DC CIVAPS (SYS encoding 0xD5087F20) with active-low nDCCIVAPS bit 1
  trapping as a system-register trap, both gated by FGTEn2/non-host EL0/EL1
  with encode/decode and execution tests,
  HCRX_EL2/HSTR_EL2/ZCR_EL1/EL2/EL3/CNTPOFF_EL2 behavioral slices: HCRX_EL2
  implemented-bit write mask (0x5C0DFFF) and SCR_EL3.HXEn gating of
  IsHCRXEL2Enabled/effective HCRX bits, HCRX_EL2.TMEA virtual SError routing
  alternative to HCR_EL2.AMO, HSTR_EL2 mask (0x3FFFF) and coarse AArch32 CP15
  CRn/CRm trap helper (excluding major 4/14), ZCR_EL1/EL2/EL3 MRS/MSR
  encode/decode, LEN write masks, EL2/EL3 privilege traps, VHE ZCR_EL1-to-
  ZCR_EL2 redirection and effective non-streaming SVE VL selection per
  exception level (including VHE host EL0), tested in Arm64Example/ZcrEl23.lean,
  EL2 hypervisor timer registers CNTHP_CTL/TVAL/CVAL_EL2 and
  CNTHV_CTL/TVAL/CVAL_EL2 with raw physical/virtual counter comparisons,
  signed TVAL writes, ISTATUS synchronization, EL2 privilege traps and
  PPI 26/28 pending raising on tick, tested in Arm64Example/CntHpCntHv.lean,
  secure EL2 timer registers CNTHPS_CTL/TVAL/CVAL_EL2 and
  CNTHVS_CTL/TVAL/CVAL_EL2 with physical/virtual counter comparisons, signed
  TVAL writes, ISTATUS synchronization, EL2 privilege traps and pending
  predicates, tested in Arm64Example/CntHpsCntHvs.lean,
  CNTPOFF_EL2 offset condition (CNTHCTL_EL2.ECV + SCR_EL3.ECVEn + !host-EL0),
  physical timer ISTATUS/pending with offset, counter/TVAL offset views and
  offset-aware TVAL writes with tick-time ISTATUS synchronization,
  SME RDSVL/ADDSVL/ADDSPL scalar streaming-SVL instructions (encode/decode,
  signed imm6*mul-SVL semantics with SP support, CheckSMEEnabled system
  access traps and non-streaming current-SVL selection) and SME2/SME2.1
  array-form multi-vector MOVAZ two/four-register ZA-to-Z transfers with
  VL-strided row selection and source ZA row zeroing,
  SME2 strided multi-vector LD1B/H/W/D and ST1B/H/W/D (scalar plus
  immediate and scalar plus register offsets, two/four strided Z registers,
  CounterToPredicate PNg expansion across nreg vectors, zeroing inactive
  load elements, active-only store writes, SP base and streaming-VL address
  scaling, encode/decode and CheckStreamingSVEEnabled access traps),
  SME2 multi-vector integer arithmetic ADD/SMAX/SMIN/UMAX/UMIN/SQDMULH/
  SRSHL/URSHL over two/four strided Z registers with single-vector or
  matching-vector-group second operands, per-element wrap/signed/unsigned
  min/max, saturating doubling multiply high and rounded variable shifts,
  encode/decode and CheckStreamingSVEEnabled access traps,
  SME2/SME2p2 multi-vector floating-point FMAX/FMIN/FMAXNM/FMINNM/FSCALE
  (in-place Zdn groups) and FMUL (distinct destination/first-source/second-source
  groups) with zzv/zzw, two/four registers and H/S/D element widths,
  NaN/no-NaN min/max, signed-integer scaling and FP multiply semantics,
  encode/decode and CheckStreamingSVEEnabled access traps,
  SME2/SME2.1 multi-vector floating-point absolute maximum/minimum
  FAMAX/FAMIN (FEAT_FAMINMAX) over two/four-register zzw groups with
  H/S/D element widths, absolute-value comparison, sign-cleared results,
  NaN/infinity/zero handling, encode/decode and
  CheckStreamingSVEEnabled access traps,
  SME2.1 multi-vector FP8 widening conversions F1CVT/F2CVT/BF1CVT/BF2CVT
  and two-way deinterleaved F1CVTL/F2CVTL/BF1CVTL/BF2CVTL (FEAT_FP8) over
  two-register destination groups from an 8-bit source vector, with
  FPMR.F8S1/F8S2 format selection, LSCALE/LSCALE2 downscaling (4-bit for
  FP16, 6-bit for BFloat16), RNE conversion with subnormal/NaN/Infinity/
  signed-zero handling, encode/decode, CheckFPMREnabled plus
  CheckStreamingSVEEnabled access traps and Arm64Example/SmeFp8Widen.lean,
  SME2 multi-vector FP16-to-FP32 widening conversions FCVT/FCVTL
  (contiguous split and two-way deinterleaved) and FP32-to-FP16/BFloat16
  narrowing conversions FCVTN/BFCVT/BFCVTN (interleaved or contiguous
  destination lanes, RNE rounding, subnormal/overflow/NaN/infinity/signed-zero
  handling, encode/decode and CheckStreamingSVEEnabled access traps with
  Arm64Example/SmeFpCvt.lean),
  SME2 multi-vector saturating extract-narrow conversions SQCVT/SQCVTU/UQCVT
  (two or four source registers, contiguous) and SQCVTN/SQCVTUN/UQCVTN
  (four-register four-way interleaved) with 8/16-bit destination elements,
  signed/unsigned source interpretation, signed/unsigned destination
  saturation, encode/decode, CheckStreamingSVEEnabled access traps and
  Arm64Example/SmeSatNarrow.lean,
  SME2 multi-vector saturating rounding shift-right narrow conversions
  SQRSHR/SQRSHRU/UQRSHR (two/four registers, contiguous) and
  SQRSHRN/SQRSHRUN/UQRSHRN (four registers, four-way interleaved) with
  immediate shift amount (1..16 for two-register, 1..32/64 for
  four-register 8/16-bit destinations), rounded arithmetic/floor division,
  signed/unsigned saturation, tsize=00 reserved decoding, encode/decode,
  CheckStreamingSVEEnabled access traps and Arm64Example/SmeSatShiftNarrow.lean,
  SME2 multi-vector vertical dot products SVDOT/UVDOT/SUVDOT/USVDOT
  (4-way 8-bit to 32-bit and 16-bit to 64-bit, 2-way 16-bit to 32-bit) and
  BFVDOT (2-way BF16 to FP32) over ZA vector rows with W8-W11 selection,
  offsets, indexed 128-bit segment source pairs, signed/unsigned/mixed
  element combinations, ZA 32/64-bit wrap accumulation, BF16 pair dot
  addition, encode/decode, CheckStreamingSVEAndZAEnabled access traps and
  Arm64Example/SmeVdot.lean,
  SME/SME2 integer outer-product subtract forms SMOPS/UMOPS/SUMOPS/USMOPS
  alongside SMOPA/UMOPA/SUMOPA/USMOPA (32-bit 8/16-bit and 64-bit 16-bit
  source ZA tiles), predicate-masked accumulation/subtraction with modular
  wrap, and SME2 bitwise XNOR-popcount outer products BMOPA/BMOPS over
  32-bit ZA tiles with predicates, encode/decode,
  CheckStreamingSVEAndZAEnabled access traps and Arm64Example/SmeMopaOps.lean,
  SME2 ZA mixed signed/unsigned accumulation SUDOT/USDOT 4-way byte dot
  products (zzv/zzw/indexed, 2/4 selected ZA rows) and SUMLALL/USMLALL
  signed-by-unsigned/unsigned-by-signed 8-bit multiply-add over 1/2/4
  quad-vector groups (zzv/indexed) with Wv/offset selection and 4-row
  alignment, encode/decode, CheckStreamingSVEAndZAEnabled access traps and
  Arm64Example/SmeMixedDotMlall.lean,
  SME2 non-temporal strided multi-vector LDNT1B/H/W/D and STNT1B/H/W/D
  (scalar plus immediate and scalar plus register offsets, two/four strided
  Z registers) sharing strided load/store semantics with predicates,
  streaming-VL addressing, encode/decode and CheckStreamingSVEEnabled access
  traps, plus Arm64Example/SmeStridedNt.lean,
  SVE2.1 multi-vector AESEMC/AESDIMC over 2/4 Z registers with indexed
  128-bit key segments from Zm, 512-bit key-group indexing and VL 128/256
  index clamping, AES ShiftRows/SubBytes/MixColumns (and inverse operations)
  with encode/decode, non-streaming SVE/FA64 access checks and
  Arm64Example/SveAes2.lean,
  SVE single-vector FP8 widening conversions F1CVT/F2CVT/BF1CVT/BF2CVT
  (even source bytes) and F1CVTLT/F2CVTLT/BF1CVTLT/BF2CVTLT (odd source
  bytes) to FP16/BFloat16, narrowing FCVTN/BFCVTN interleaved FP8 results
  from aligned FP16/BF16 source pairs, and FCVTNT/FCVTNB FP32 pair
  narrowing into preserved top/even bytes with FPMR F8S1/F8S2/F8D,
  LSCALE/LSCALE2/NSCALE/OSC controls, encode/decode, SVE/FPMR access
  checks and Arm64Example/SveFp8Cvt.lean,
  PMUv3 counter state machine: PMCR_EL0 writable mask and read-as-zero P/C
  reset pulses (event/cycle counter and overflow resets), N field reporting
  31 event counters, PMEVCNTR0-30/PMEVTYPER0-30 direct and
  PMXEVCNTR/PMXEVTYPER PMSELR-indexed accesses, PMCR.E and PMCNTENSET gating,
  CPU_CYCLES/INST_RETIRED event counting, PMCR.D 64-cycle cycle-counter
  divider with phase accumulator, PMSWINC selected-counter software
  increments matching SW_INCR event type, 32/64-bit LP/LC overflow flags in
  PMOVSSET/PMOVSCLR, PMINTENSET/PMINTENCLR and PMU PPI 23 interrupt pending
  delivery, FEAT_EBEP PMU Profiling exception routing through MDCR_EL3.PMEE,
  MDCR_EL2.PMEE and PMECR_EL1.PMEE/KPME with PSTATE.PM masking, EC=0x3D
  FSC=0 syndrome, EL0/EL1/EL2/EL3 and TGE routing, and PMEE=10 IRQ/exception
  suppression, FEAT_PMUv3_SS snapshot support: PMCCNTSVR_EL1,
  PMEVCNTSVR<n>_EL1 (n=0-30) and PMSSCR_EL1 encodings, PMSSCR NC/SS status,
  capture requests, PMECR_EL1.SSE / MDCR_EL3.PMSSE / MDCR_EL2.PMSSE
  enable/prohibit hierarchy with OS Lock failure status, cycle/event
  counter snapshot copying, BRBCR_EL1/EL2.FZPSS BRBE freeze with BRBTS
  timestamp, MDCR_EL3.EnPMSS EL3 traps, MDCR_EL2.HPMN saved-counter traps
  and HDFGRTR2/HDFGWTR2 nPMSSCR/nPMSSDATA fine-grained traps, FEAT_PMUv3_ICNTR
  instruction counter: PMICNTR_EL0 64-bit retired-instruction counting gated
  by PMCR_EL0.E/PMCNTENSET_EL0.F0 with PMICFILTR_EL0 EL/security filtering
  (P/U/NSK/NSU/NSH/M/SH/RLK/RLU/RLH), 64-bit overflow into PMOVSSET bit 32
  and PMINTEN bit 32/PMUIRQ delivery, 33-bit PMCNTENSET/CLR and PMOVS masks,
  PMICNTSVR_EL1 snapshot capture, PMCR_EL0.DP bit 5 cycle-counter disable
  when event counting is prohibited, MDCR_EL2.HPMD EL2 first-range event
  counter/instruction-counter prohibition respecting HPMN ranges,
  MDCR_EL2.HCCD and MDCR_EL3.SCCD direct EL2/Secure-EL3 cycle-counter
  prohibition, PMCR_EL0.FZO bit 9 overflow freeze of first-range event and
  instruction counters, MDCR_EL2.HPMFZO second-range overflow freeze,
  PMBLIMITR_EL1.PMFZ with PMCR_EL0.FZS / MDCR_EL2.HPMFZS SPE-stopped
  freezing, and DP-gated cycle-counter stop on first-range freeze,
  PMEVTYPER_EL0/PMCCFILTR_EL0 EL/security filtering
  (P/U/NSK/NSU/NSH/M/SH/RLK/RLU/RLH) for cycle/event counters and PMSWINC,
  MDCR_EL2.HPME second-range event enable, and MDCR_EL2.HLP 64-bit
  second-range overflow width with FEAT_EBEP PMU-exception effective HLP=1,
  BRBCR_EL1/EL2.FZP PMU-overflow BRBE freeze (first/second ranges and
  instruction counter, gated by BranchRecordAllowed), PMU CHAIN event (0x1E)
  chaining from overflowing even event counters to same-range odd counters
  with enable/filter/prohibition/freeze checks, MDCR_EL2.TPM/TPMCR,
  MDCR_EL3.TPM and MDCR_EL3.EnPM2 PMU system-register traps with read/write
  lists, FGT-to-EL2 priority, EL2/EL3 priority and EL0 PMUSERENR.EN gating,
  and MDCR_EL3.EnPM2 F0 read-as-zero/ignore-write masking of
  PMCNTEN/PMINTEN/PMOVS at EL2/EL1/EL0 with full EL3 access,
  MDCR_EL3.SPME/MPMX Secure-state and EL3 event/instruction/cycle counting
  controls with first-range selection when SPME=1 and DP-gated cycle stop,
  and MDCR_EL3.MCCD EL3 cycle-counter prohibition, PMEVTYPER TC/TH
  threshold filtering (not-equal/equal/GTE/less-than, V or count mode,
  FEAT_PMUv3_EDGE TE edge conditions with previous-cycle equal/less state,
  FEAT_PMUv3_TH2 odd/even TLC threshold linking, including non-matching-event
  count mode in tick and PMSWINC
  event passes), with Arm64Example/PmuState.lean and
  Arm64Example/PmuThresholdEdge.lean,
  FEAT_AMUv1/v1p1 activity monitors: AMCR/AMCFGR/AMCGCR/AMUSERENR/AMCG1IDR,
  AMCNTENSET/CLR0-1 and AMEVCNTR/AMEVTYPER group 0 (4 architected counters
  with fixed event numbers) and group 1 (16 auxiliary counters with writable
  event selectors), 64-bit tick counting, EL0 AMUSERENR.EN access control,
  highest-EL write restrictions, CPTR_EL2/CPTR_EL3.TAM traps, HAFGRTR_EL2
  fine-grained read traps, AMCR.CG1RZ group-1 zeroing, AMEVCNTVOFF0/1_EL2
  virtual offsets (n=0/2/3 and auxiliary 0-15), HCR_EL2/SCR_EL3.AMVOFFEN
  gating with E2H/TGE host exclusion, EL2 offset access trapping to EL3,
  and ID_AA64PFR0_EL1.AMU=2 reporting (tested in Arm64Example/Amu.lean,
  syscalls/amu.S and chip/chip_id.S),
  FEAT_MPAM v1.0: MPAMIDR_EL1 (PARTID_MAX=0xFFFF/PMG_MAX=0xFF/HAS_HCR=1/
  VPMR_MAX=7), MPAM0/1_EL1, MPAM2_EL2, MPAM3_EL3 with reset TRAPLOWER=1
  and MPAMEN read-only aliasing into MPAM1/MPAM2, MPAMHCR_EL2
  TRAP_MPAMIDR_EL1 and virtualization enable bits, MPAMSM_EL1,
  MPAMVPMV_EL2 32-bit valid mask and MPAMVPM0_EL2..MPAMVPM7_EL2
  (0xD53CA600..0xD53CA6E0) 32-entry virtual-to-physical PARTID mapping,
  EL0 undefined access checks, EL1-to-EL2 MPAM0/1/SM and MPAMIDR traps,
  lower-EL trap-to-EL3 precedence, NVx EL1 MPAMVPM trap-to-EL2/EL3 and NV2
  NVMem redirection at offsets 0x938/0x940..0x978, field writable masks,
  ID_AA64PFR0_EL1.MPAM=1 reporting, PE-side MPAM access-label generation
  (MPAMEN gating, per-EL MPAM0/1/2/3 and MPAMSM label selection,
  instruction versus data PARTID/PMG fields, MPAMHCR_EL2.GSTAPP_PLK EL0
  locking, PARTID space tracking, and virtual PARTID mapping through
  MPAMHCR_EL2.EL0/EL1_VPMEN, MPAMVPMV_EL2 and MPAMVPM0..7_EL2 including
  default/error mappings), plus per-step recording of last instruction and
  data MPAM labels (tested in Arm64Example/Mpam.lean,
  Arm64Example/MpamVpm.lean and chip/chip_id.S),
  FEAT_BRBE subset: BRBCR_EL1/EL2, BRBFCR_EL1, BRBIDR0_EL1 and BRBTS_EL1
  encodings, ID_AA64DFR0_EL1.BRBE reporting (N2 DFR0 value with BRBE=1),
  BRBIDR0 NUMREC=64/FORMAT=0/CC=20-bit fields, control writable masks
  (including BRBCR FZPSS), BRBCR_EL1-to-EL2 E2H host redirect, MDCR_EL3.SBRBE lower-EL trap rules
  (including Secure Nonsecure and SBRBE=0/1/2/3 semantics), EL0/EL1
  undefined access checks, and HDFGRTR/HDFGWTR nBRBCTL/nBRBIDR/nBRBDATA
  active-low fine-grained EL1 read/write traps to EL2 with FGT priority,
  BRBINF<n>/BRBSRC<n>/BRBTGT<n> (n=0-31) record bank reads with VALID/CC/
  TYPE/EL/MPRED RES0 field masking, BRBINFINJ/BRBSRCINJ/BRBTGTINJ injection
  registers, BRB IALL and BRB INJ instruction encodings/execution,
  64-entry record buffer shifting/invalidation, branch recording for
  direct/indirect/link/return/conditional branches with BRBCR enable,
  BRBFCR filtering/PAUSED gating and SBRBE prohibited-region rules,
  HFGITR_EL2 nBRBIALL/nBRBINJ active-low EL1 instruction traps, and
  HDFGRTR/HDFGWTR nBRBDATA traps for injection/record registers
  (tested in Arm64Example/Brbe.lean and chip/chip_id.S),
  FEAT_SPE v1.0 subset: PMSCR_EL1/EL2, PMBLIMITR_EL1, PMBPTR_EL1,
  PMBSR_EL1, PMBIDR_EL1, PMSIDR_EL1, PMSFCR_EL1, PMSEVFR_EL1,
  PMSLATFR_EL1, PMSICR_EL1 and PMSIRR_EL1 encodings, ID_AA64DFR0_EL1.PMSVer
  reporting (N2 DFR0 includes PMSVer=1 and BRBE=1), PMBIDR/PMSIDR values,
  control/buffer writable masks, PMSCR_EL1-to-EL2 E2H host redirect, EL0/
  EL1 undefined access checks, MDCR_EL3.NSPB lower-EL traps (Secure/
  NonSecure encodings), MDCR_EL2.TPMS and E2PB traps, and HDFGRTR/HDFGWTR
  fine-grained EL1 read/write traps for PMSCR/PMBSR/PMBPTR/PMBLIMITR/
  PMSIDR/PMBIDR with FGT trap priority, PMSFCR/PMSEVFR/PMSLATFR filter
  masks and sample filtering rules (event/type/latency), plus PMSICR interval
  counter decrement/reload gated by PMSCR E0/E1/E2SPE, profiling buffer
  sample-record writes at PMBPTR_EL1 with page-aligned PMBLIMITR.LIMIT,
  PMBLIMITR.E/FM fill/discard gating, 32-byte format-0 operation/PC Virtual
  Address (0xB0 with NS:EL:NSE:0000 plus PC[55:0])/contexts/events/timestamp
  or End packet records controlled by PMSCR.TS, PMBSR buffer-full
  management event S/BSC=1 reporting with collection stop, filter-gated
  tick sample collection, SPE sample collision detection when multiple
  sampling intervals expire in one tick with PMBSR_ELx.COLL reporting on
  the DefaultSPEEvent target, FEAT_SPE_EXC PMSCR_EL1/EL2.EE/KE and
  MDCR_EL3.PMSEE profiling exception routing, PSTATE.PM/SPSR bit 32 masking
  and SPSR/ERET save/restore, PMBSR_EL2/EL3 syndrome registers, EC=0x3D
  Profiling exception entry with FSC=1, and PMBIRQ PPI 20 interrupt
  assertion when profiling exceptions are disabled, FEAT_SPE_FnE
  PMSNEVFR_EL1 inverted event filtering with PMSFCR_EL1.FnE (mask extended
  to 0x0007000F) and combined FE/FnE filtering, MDCR_EL2.TPMS traps for
  PMSNEVFR, HDFGRTR/HDFGWTR nPMSNEVFR_EL1 active-low bit 62 traps, and
  MDCR_EL3.EnPMSN bit 36 EL1/EL2 traps to EL3, PMSCR_EL1.CX Context EL1
  packet insertion (CONTEXTIDR_EL1 payload, suppressed at EL2/TGE-hosting),
  CONTEXTIDR_EL2 with VHE CONTEXTIDR_EL1 alias and PMSCR_EL2.CX Context
  EL2 packet insertion (0x65 header), dual-context 48-byte records, and
  PMSCR_EL1.PCT timestamp selection among virtual, physical and guest
  physical counters (tested in Arm64Example/Spe.lean and chip/chip_id.S),
  Debug breakpoint/watchpoint state machine: DBGBVR/DBGBCR/DBGWVR/DBGWCR0-63
  slots (bank-selected aliases via MDSELR_EL1) with EL1/EL0 privilege, type
  and 8-byte BAS byte-select matching,
  BRK #imm16 software breakpoint decode/encode and debug exception entry,
  HLT #imm16 decode/encode and UNDEFINED exception routing when halting debug
  is disabled (tested in Arm64Example/Hlt.lean and signals/hlt_el0.S),
  permanently undefined UDF #imm16 and debug-state-only DCPS1/DCPS2/DCPS3
  #imm16 and DRPS decode/encode with UNDEFINED exception routing at
  EL0/EL1/EL2/EL3 in non-debug state, including HCR_EL2.TGE EL0 routing to
  EL2 (tested in Arm64Example/BaseUndef.lean),
  hardware instruction breakpoint and scalar/FP data watchpoint pre-execution
  traps with FAR/WnR ISS, MDSCR_EL1.SS software single-step with MDSCR SS
  clearing on debug exception entry, OS Lock OSLAR_EL1/OSLSR_EL1 status
  suppression, and Arm64Example/DebugBreakpoints.lean,
  OS Double Lock and debug control fields: OSLSR_EL1.OSLM implemented bits
  (0x8 unlocked, 0xA locked), OSDLR_EL1.DLK and DBGPRCR_EL1.CORENPDRQ
  single-bit writable masks, DoubleLockStatus predicate (DLK=1, CORENPDRQ=0,
  non-debug state), and suppression of self-hosted breakpoint and software-step
  debug exceptions while double-locked with re-enable on CORENPDRQ=1, tested in
  Arm64Example/OsDoubleLock.lean,
  MDCR_EL2/MDCR_EL3 debug controls: MDCR_EL2 reset HPMN=31, TDE/TDA/
  TDOSA/TDRA/TDCC trap bits and MDCR_EL3 TDA/TDOSA/SDD/TDCC bits, EL0/EL1
  debug-register access traps to EL2 (TDE/TDA/TDOSA with TGE and EL2/EL3
  priority) and to EL3, OS Lock register TDOSA routing separate from general
  debug registers, MDCR_EL2.TDE debug-exception routing to EL2 with lower-EL
  ESR, secure self-hosted-debug suppression under MDCR_EL3.SDD while retaining
  BRK exceptions, MMU-enabled path hardware breakpoint/watchpoint/BRK prechecks
  and mmuNextOk software-step hooks, with Arm64Example/MdcrDebug.lean,
  Debug Communications Channel: MDCCINT_EL1 RX/TX interrupt enables,
  MDCCSR_EL0 RXfull/TXfull status, DBGDTR_EL0 half-duplex 64-bit DTRRX/DTRTX
  transfer, DBGDTRRX_EL0/DBGDTRTX_EL0 shared-encoding read/write, RXfull
  clear on reads, TXfull set on writes and MDSCR_EL1.TDCC / MDCR_EL2.TDCC /
  MDCR_EL3.TDCC DCC access traps with EL0/EL1/EL2/EL3 priority and
  no-side-effect trap semantics, tested in Arm64Example/Dcc.lean,
  OSDTRRX_EL1/OSDTRTX_EL1 side-effect-free DTRRX/DTRTX transfers and
  OSECCR_EL1 with OS Lock read/write gating and HDFGRTR_EL2/HDFGWTR_EL2
  bit 10 traps, tested in Arm64Example/OsLockDtr.lean,
  debug ROM/authentication/CLAIM registers: MDRAR_EL1 reads with
  MDCR_EL2.TDRA/TDE and MDCR_EL3.TDA traps, read-only DBGAUTHSTATUS_EL1,
  DBGCLAIMSET_EL1 RAO/W1S and DBGCLAIMCLR_EL1 W1C 8-bit claim-tag state,
  HDFGRTR_EL2/HDFGWTR_EL2 bits 5/6, tested in
  Arm64Example/DebugRomClaim.lean,
  DBGVCR32_EL2 debug vector-catch save/restore register with 0xDE0000DE
  field mask, EL2/EL3 access, MDCR_EL3.TDA traps, EL1 HCR_EL2.NV trap to EL2
  and non-NV/EL0 UNDEFINED semantics, tested in Arm64Example/DbgVcr32.lean,
  FEAT_Debugv8p9 extended breakpoint/watchpoint banks and FEAT_STEP2
  MDSELR_EL1/MDSTEPOP_EL1: 64 breakpoint/watchpoint slots with MDSELR_EL1.BANK
  bits [5:4] write mask 0x30 and MDCR_EL3.EBWE / MDCR_EL2.EBWE / MDSCR_EL1.EMBWE
  effective bank gating, banked DBGBVR/DBGBCR/DBGWVR/DBGWCR slot aliases,
  MDSTEPOP_EL1 32-bit OPCODE storage mask 0xFFFFFFFF, MDCR_EL3/EL2 EBWE and
  EnSTEPOP access traps to EL3 with MDCR_EL2 TDA/TDE and FGT2
  HDFGRTR2/HDFGWTR2 priority, and extended slot >= 16 breakpoint/watchpoint
  enable gating, tested in Arm64Example/DebugStepSel.lean,
  FEAT_TRF trace filter control registers TRFCR_EL1/TRFCR_EL2 and the
  TRFCR_EL12 VHE alias: encodings, TRFCR writable field mask 0xF6B,
  EL2 host-EL1 to TRFCR_EL2 aliasing, MDCR_EL2.TTRF and MDCR_EL3.TTRF
  traps with EL2 priority, HDFGWTR_EL2.TRFCR_EL1 bit 49 write trap,
  EL0/EL1/EL2/EL3 undefined access rules, Effective HCR_EL2.NVx EL1
  TRFCR_EL2/EL12 traps-to-EL2 and NV2 memory redirection at offset 0x880,
  tested in Arm64Example/Trfcr.lean,
  FEAT_ITE instrumentation trace control registers TRCITECR_EL1/TRCITECR_EL2
  and the TRCITECR_EL12 VHE alias: encodings, 2-bit E1E/E0E/E2E/E0HE field
  mask 0x3, EL2 host mapping of TRCITECR_EL1 to TRCITECR_EL2 and EL3 host
  TRCITECR_EL12 access to TRCITECR_EL1, MDCR_EL3.EnITE bit 47 EL1/EL2 traps
  to EL3, FGT2 HDFGRTR2/HDFGWTR2 bit 20 read/write traps to EL2 with EL2
  priority, EL1 NVx traps for TRCITECR_EL2/EL12, NV2 memory redirection at
  offset 0x888 for TRCITECR_EL1 (NVx=111) and TRCITECR_EL12 (NVx=101),
  EL0/EL1/EL2/EL3 undefined rules, tested in Arm64Example/Trcitecr.lean,
  FEAT_ITE TRCIT Xt system-instruction alias SYS #3, C7, C2, #7 with
  0xD50B72E0+Rt encodings, decode/encode round trips, and architectural
  no-op execution preserving registers/flags/SP (tested in
  Arm64Example/Trcit.lean),
  FEAT_TRBE trace buffer register subset: TRBLIMITR_EL1/TRBBASER_EL1/
  TRBPTR_EL1/TRBTRG_EL1/TRBMAR_EL1/TRBIDR_EL1 and TRBSR_EL1/EL2/EL3
  encodings and field masks, TRBIDR P/AddrMode/Align/EA/F fields,
  MDCR_EL2.E2TB EL1 traps, MDCR_EL3.NSTB/NSTBE security traps and TRBEE==00
  TRBSR_EL2 traps, HDFGRTR/HDFGWTR bits 50-56 FGT traps, NVx EL1 TRBSR_EL2
  traps and undefined access rules, tested in Arm64Example/Trbe.lean,
  TRBE aliases and NV2: TRBSR_EL12 VHE alias with EL1 NVx traps and
  NVMem[0x860] redirection, TRBSR_EL1 EL2 host TRBSR_EL2 alias under
  EffectiveTRFCR_EL2.EE, TRBSR_EL1 NVx=111 redirection gated by both TRFCR
  EE fields and MDCR_EL3.TRBEE, TRBMPAM_EL1 27-bit fields with MDCR_EL3.EnTB2
  and FGT2 HDFGRTR2/HDFGWTR2 nTRBMPAM bit 22 traps, tested in
  Arm64Example/TrbeMore.lean,
  FEAT_AIE extended attribute indirection: MAIR2_EL1/EL2/EL3 and
  AMAIR2_EL1/EL2/EL3 encodings and full-width storage with EL12 VHE aliases
  and EL2 host-EL1 aliasing, SCR_EL3.AIEn bit 46, TCR2_EL1/TCR2_EL2.AIE
  bit 4 (writable mask 0xC83F, PnCH bit 0 cleared and AIE forced RES1
  when D128=1) and TCR_EL3.AIE bit 37, TVM/TRVM and FGT HFGRTR/HFGWTR bits 62/63
  read/write traps, FGWTE3_EL3 write traps at bits 10/4, EL0/EL1/EL2/EL3
  undefined and NVx trap rules, NV2 memory redirection at offsets
  0x280/0x288, and 4-bit AttrIndx stage-1 decode from descriptor bit 59
  (or D128 bits [5:2]) indexing MAIR2 bytes 8..15, tested in
  Arm64Example/Aie.lean,
  FEAT_MEC Memory Encryption Contexts: MECID_P0/A0/P1/A1_EL2,
  VMECID_P/A_EL2, MECID_RL_A_EL3 and read-only MECIDR_EL2 encodings with
  16-bit MECID field masking, Realm-only EL2 access gated by SCR_EL3.MECEn
  bit 49 trap to EL3 and EL0/EL1/non-Realm EL2 UNDEFINED rules,
  FGWTE3_EL3.MECID_RL_A_EL3 bit 12 write trap, SCTLR2_EL2/EL3.EMEC bit 1
  masks (0x1E02), TCR2_EL2 AMEC0/AMEC1 bits 12/13 with 0xF83F mask and
  Realm+EMEC gating, AArch64_S1AMECFault, stage-1/stage-2 MECID output,
  disabled-output and table-walk MECID selection including D128 descriptor
  AMEC bit 108 and TCR_EL2.A1, tested in Arm64Example/Mec.lean,
  FEAT_HACDBS hardware accelerator for cleaning dirty state:
  HACDBSBR_EL2/HACDBSCONS_EL2 encodings, BADDR[55:12]/EN bit 11/SZ[3:0]
  and ERR_REASON[63:62]/INDEX[18:0] masks, SZ-dependent BADDR alignment
  clearing for 4KB..2MB, SCR_EL3.HACDBSEn bit 61 EL2 trap to EL3,
  EL0/EL1 UNDEFINED and NVx EL1 traps, NVMem redirection at offsets
  0x2F0/0x308 for EffectiveHcrNvx '1x1', EL3 direct access, and effective
  enable/base helpers, tested in Arm64Example/Hacdbs.lean,
  FEAT_RME granule protection check register subset: GPCCR_EL3/GPTBR_EL3/
  GPCBW_EL3 encodings, writable masks with read-only L0GPTSZ=34-bit,
  SZ/PPS-dependent GPTBR BADDR alignment, PPS decoding/validity and
  AbovePPS, GPCBW BWSIZE/BWSTRIDE encoding validity, BADDR alignment,
  stride bound and GPCRegistersConsistent checks, PAWithinGPCBypassWindow
  window matching, SCR_EL3.GPF bit 48 reporting control, EL3-only access
  with EL0/EL1/EL2 UNDEFINED and FGWTE3_EL3 write traps at bits 7/8/22,
  ID_AA64PFR0_EL1.RME=0b0011 with Neoverse-N2 profile reporting, tested in
  Arm64Example/Rme.lean,
  FEAT_RME_GPC3 APAS alias of SYS #6, C7, C0, #0 with 0xD50E7000+Rt
  encodings, decode/encode round trips and impdef no-op execution in the
  architected-state model (tested in Arm64Example/Apas.lean),
  PMSAv8 MPU system registers: MPUIR_EL1/EL2 identification values,
  PRSELR_EL1/EL2 region selection, PRBAR_EL1/EL2 and PRLAR_EL1/EL2
  16-region base/limit storage, PRENR_EL1/EL2 enable-bit view aliasing
  PRLAR bit 0 per region, HCR_EL2.TVM/TRVM traps and EL0/EL2 access
  routing (tested in Arm64Example/MpuRegs.lean),
  ETMv4 trace core register subset: TRCPRGCTLR, TRCSTATR idle/PM-stable
  status, TRCCONFIGR, TRCEVENTCTL0R/1R, TRCSTALLCTLR, TRCTSCTLR,
  TRCSYNCPR, TRCCCCTLR, TRCBBCTLR, TRCTRACEIDR, TRCVICTLR and
  TRCIDR0-13 encodings, writable field masks, read-only ID constants,
  MSR/MRS execution and EL0 trap routing (tested in
  Arm64Example/EtmCore.lean),
  ETMv4 resource selector, sequencer, implementation-specific and counter
  registers: TRCRSCTLR2-31, TRCSSCCR0-7, TRCSSCSR0-7, TRCSSPCICR0-7,
  TRCSEQEVR0-2, TRCSEQRSTEVR/STR, TRCIMSPEC0-7, TRCCNTRLDVR0-3,
  TRCCNTCTLR0-3 and TRCCNTVR0-3 encodings, field masks, indexed storage,
  MSR/MRS execution and EL0 trap routing (tested in
  Arm64Example/EtmResource.lean),
  ETMv4 address/data comparator and context comparator registers:
  TRCACVR0-15, TRCACATR0-15, TRCDVCVR0-7, TRCDVCMR0-7, TRCCIDCVR0-7,
  TRCVMIDCVR0-7, TRCCIDCCTLR0-1 and TRCVMIDCCTLR0-1 encodings, field
  masks, indexed storage, MSR/MRS execution and EL0 trap routing (tested
  in Arm64Example/EtmComparator.lean),
  ETMv4 device/ID, claim tag, software lock, OS lock and power-down
  registers: TRCDEVID/DEVTYPE/DEVARCH/DEVAFF0-1, TRCPIDR0-7,
  TRCCIDR0-3, TRCAUTHSTATUS read-only constants; TRCITCTRL,
  TRCCLAIMSET/CLR claim-tag set/clear, TRCLAR key unlock and TRCLSR
  lock status, TRCOSLAR/OSLSR OS-lock control/status, and
  TRCPDCR/PDSR power control/status, with MSR/MRS execution and EL0
  trap routing (tested in Arm64Example/EtmDevice.lean),
  FEAT_HDBSS hardware dirty state tracking structure: HDBSSBR_EL2
  BADDR[55:12]/SZ[3:0] with SZ-dependent alignment and HDBSSPROD_EL2
  FSC[31:26]/INDEX[18:0] masks, External Abort/GPC Fault FSC constants,
  external-abort/GPC FSC and index helpers, SCR_EL3.HDBSSEn bit 60 EL2
  trap to EL3, EL0/EL1 UNDEFINED and NVx EL1 traps, NVMem redirection at
  offsets 0x2E0/0x300, EL3 direct access, VTCR_EL2.HDBSS bit 45 effective
  gating with {HA,HD}, ID_AA64MMFR1_EL1.HAFDBS=0b0100 with Neoverse-N2
  profile reporting, tested in Arm64Example/Hdbss.lean,
  FEAT_SPMU fixed register subset (System PMU 0, SYSPMUID=0):
  SPMCR_EL0 with 0xE11 writable fields, SPMSELR_EL0 SYSPMUSEL/BANK
  0x3F3 selection, SPMACCESSR_EL1/EL2/EL3 per-PMU access pairs and NV2
  SPMACCESSR_EL1 NVMem[0x8E8] redirection, SPMSCR_EL1 (Secure-only,
  RAO bit 31, mask 0xFFFFFFFF00000011) and SPMROOTCR_EL3 (default
  NAO=1, FGWTE3_EL3 bit 17 write trap), SPMCNTEN/SPMOVS/SPMINTEN
  SET/CLR counter-mask transitions, read-only SPMCFGR/SPMIIDR/
  SPMDEVARCH/SPMDEVAFF values, MDSCR_EL1.EnSPM, MDCR_EL2.EnSPM,
  MDCR_EL3.EnPM2 and FGT2 HDFGRTR2/HDFGWTR2 bits 10-18 traps,
  ID_AA64DFR1_EL1 SPMU=2 (IMP_SPMZR) reporting with Neoverse-N2 profile,
  16 64-bit event counters (SPMCFGR N=15, SIZE=0x3F) with 16-bit
  counter masks, SPMEVCNTR/TYPER/FILTR/FILT2R access for bank 0 and
  unimplemented bank 1-3 RAZ/WI behavior, SPMZR_EL0 masked zeroing,
  SPMCR.P reset of all counters, and SPMCGCR read-as-zero, tested in
  Arm64Example/Spmu.lean and Arm64Example/SpmuFullCounters.lean,
  FEAT_THE RCWMASK_EL1 and RCWSMASK_EL1 (codes 0xD538D0C0 and
  0xD538D060): low-word writable masks 0xFFEC00000003FFFE and
  0xFFFC00000003FFFE, EL0 UNDEFINED access, SCR_EL3.RCWMASKEn EL1/EL2
  traps to EL3, FGT HFGRTR_EL2/HFGWTR_EL2 bit 56 trapping RCWMASK_EL1 to
  EL2, FGT2 HFGRTR2_EL2/HFGWTR2_EL2 active-low bit 2 trapping
  RCWSMASK_EL1 to EL2, and trap-priority checks, tested in
  Arm64Example/RcwMasks.lean,
  FEAT_SYSREG128 128-bit MRRS/MSRR access for RCWMASK_EL1/RCWSMASK_EL1
  (MRRS/MSRR encodings, odd-Rt decode rejection, high-word masks
  0x9E7BF01FF8000000, EL0/EL1/EL2/EL3 access and trap behavior with
  EC=0x14 ESR syndrome, FGT/FGT2 128-bit traps, HCRX_EL2.D128En bit 17,
  SCR_EL3.D128En bit 47/EnIDCP128 bit 55, and SCTLR2_EL1/EL2.EnIDCP128
  bit 6 writable masks), tested in Arm64Example/SysReg128.lean,
  FEAT_D128 128-bit TTBR/VTTBR MRRS/MSRR views for TTBR0_EL1,
  TTBR1_EL1, TTBR0_EL2, TTBR1_EL2 and VTTBR_EL2 (high-word
  BADDR[55:48] storage with writable mask 0x00FF0000, 64-bit MRS/MSR
  preserving the high word, VHE EL2 TTBR redirect, TRVM/TVM/FGT/
  HCRX_EL2.D128En/SCR_EL3.D128En EL1 trap priority, EL2 SCR_EL3.D128En
  traps, NV2 128-bit NVMem redirection for TTBR0/1_EL1 and VTTBR_EL2,
  and TTBR0_EL3 remaining a 64-bit register with no MRRS/MSRR view),
  tested in Arm64Example/SysReg128Ttbr.lean,
  FEAT_SYSREG128/FEAT_D128 PAR_EL1 128-bit MRRS/MSRR view
  (0xD5787400/0xD5587402 encodings, FGT HFGRTR_EL2/HFGWTR_EL2 bit 27,
  HCRX_EL2.D128En and SCR_EL3.D128En EL1/EL2 traps, 64-bit access
  preserving the high word, and D128 AT result format with D128 bit 64
  and PA[55:12] in the high word for success/fault, clearing the high
  word for 64-bit-format AT results), tested in
  Arm64Example/ParEl1D128.lean,
  FEAT_VHE TTBR0_EL12/TTBR1_EL12 aliases (codes 0xD53D2000 and
  0xD53D2020): 64-bit MRS/MSR and 128-bit MRRS/MSRR forms, EL1 NV2
  '101' NVMem[0x200/0x210] redirection and 'xx1' EL2 traps (EC 0x18 /
  0x14), EL2-host/EL3-host access to the TTBR0/1_EL1 bank rather than
  the EL2 bank, SCR_EL3.D128En trapping 128-bit alias accesses from EL2
  host to EL3, and non-host undefined behavior, tested in
  Arm64Example/TtbrEl12.lean,
  FEAT_VHE core EL12 aliases SCTLR_EL12, SCTLR2_EL12, CPACR_EL12,
  TCR_EL12, MAIR_EL12, SMCR_EL12, VBAR_EL12, ELR_EL12, SPSR_EL12,
  ESR_EL12, FAR_EL12, CONTEXTIDR_EL12, AFSR0_EL12, AFSR1_EL12,
  AMAIR_EL12, ZCR_EL12, TFSR_EL12, CNTKCTL_EL12, SCXTNUM_EL12,
  PFAR_EL12, BRBCR_EL12, PMSCR_EL12, MPAM1_EL12 and SPMACCESSR_EL12:
  encodings/decoding, EL1 NV2 '101' NVMem redirection and 'xx1' EL2
  traps, CNTKCTL_EL12 no-NVMem trap behavior, non-NV undefined behavior,
  EL2/EL3 host access and writes to the EL1 bank, and
  SCR_EL3.{SCTLR2En,ATA,EnSCXT,PFAREn}, CPTR_EL2/CPTR_EL3 SVE/SME,
  MDCR_EL3 and MPAM3_EL3 trap paths, tested in
  Arm64Example/VheEl12.lean,
  FEAT_THE RCW/RCWS instruction family (64-bit RCW/RCWS SET/CLR/SWP/CAS
  and 128-bit P variants, acquire/release/soft forms, P even-register
  and Rt/Rt2==31 constraints): encoding/decoding, D128 feature gating,
  RCWCheck state/mask checks with RCWMASK_EL1/RCWSMASK_EL1 effective
  mask bit replication/zeroing, XOR-operation NZCV flags, CAS compare
  failure N=1/Z=0/C=1/V=0, conditional memory write and SP base
  register, and protection control via TCR2_EL1/EL2.PnCH bit 0 and
  TCR_EL3.PnCH bit 34, tested in Arm64Example/Rcw.lean,
  FEAT_THE 64-bit stage-1 PnCH protected-bit translation gating: descriptor
  bit[52] contributes the modeled stage-1 assured marker only when the
  active regime's TCR2_EL1/EL2 or TCR_EL3 PnCH is enabled, so disabling PnCH
  turns bit[52] back into the Contiguous bit and causes VTCR_EL2.AssuredOnly
  stage-2 GCS checks to reject the access, tested in
  Arm64Example/GcsMmu.lean,
  FEAT_FlagM RMIF (rotate-right/mask flag insertion) and SETF8/SETF16
  (8-bit and 16-bit NZV flag evaluation with C preserved) encodings,
  decoding and semantics, tested in Arm64Example/RmifSetf.lean,
  Reset management registers RMR_EL1/RMR_EL2/RMR_EL3 (codes
  0xD538C040/0xD53CC040/0xD53EC040) and RVBAR_EL1/RVBAR_EL2/RVBAR_EL3
  (codes 0xD538C020/0xD53CC020/0xD53EC020): highest-EL=EL3 presence
  rules making RMR_EL1/RMR_EL2/RVBAR_EL1/RVBAR_EL2 UNDEFINED at all ELs,
  EL3-only RMR_EL3 RR bit storage with RAO/WI AA64 bit, read-only
  RVBAR_EL3 implementation-defined reset address 0 with EL3 writes
  UNDEFINED, and EL0-EL2 undefined behavior, tested in
  Arm64Example/ResetRegs.lean,
  AArch32 Media and VFP feature ID registers MVFR0_EL1/MVFR1_EL1/
  MVFR2_EL1 (codes 0xD5380300/0xD5380320/0xD5380340): read-only chip
  profile values 0x10110222/0x13211111 (FP16) or 0x12111111 (no FP16)/
  0x00000043, HCR_EL2.TID3 and SCR_EL3.TID3 read traps, EL1/EL2/EL3
  access, EL0 trap-to-EL1 behavior, and store-ignore semantics, tested in
  Arm64Example/Mvfr.lean,
  AArch32 feature ID registers ID_PFR1_EL1/ID_PFR2_EL1/ID_DFR0_EL1/
  ID_DFR1_EL1/ID_MMFR0-5_EL1/ID_ISAR0-6_EL1: read-only chip profile values
  (standard Armv8-A baseline), HCR_EL2.TID3/SCR_EL3.TID3 read traps,
  EL0 TID3 trap-to-EL1 behavior, and store-ignore semantics, tested in
  Arm64Example/Aarch32IdRegs.lean,
  AArch32 compatibility registers SPSR_abt/SPSR_fiq/SPSR_irq/SPSR_und and
  absent DACR32_EL2/FPEXC32_EL2/IFSR32_EL2/SDER32_EL2/SDER32_EL3:
  encodings, EL2/EL3 RES0 SPSR accesses, EL1 NVx trap-to-EL2 versus
  UNDEFINED, EL0/EL1 undefined behavior, and UNDEFINED access to the
  AArch32-only registers in the AArch64-only EL1 profile, tested in
  Arm64Example/Aarch32Compat.lean,
  Debug state saved registers DLR_EL0 and DSPSR_EL0 (codes 0xD53B4520 and
  0xD53B4500): Halted()/cpu.halted gating with UNDEFINED in non-debug
  state across EL0-EL3, full-width DLR_EL0 storage, DSPSR_EL0 writable
  AArch64 PSTATE field mask 0x5FBF03FDF, and direct trapSysRegAccess
  checks while halted, tested in Arm64Example/DebugSaved.lean,
  FEAT_SPE_nVM profiling buffer memory attributes: PMBMAR_EL1 with
  SH[9:8]/Attr[7:0] mask 0x3FF, EL0 undefined access, MDCR_EL3.EnPMS4
  bit 55, NSPB/NSPBE and MDCR_EL2.E2PB traps, FGT2 HDFGRTR2/HDFGWTR2
  nPMBMAR_EL1 bit 24 traps, EL3 direct access, and ID_AA64DFR2_EL1
  SPE_nVM/SPE_EXC reporting with Neoverse-N2 profile, tested in
  Arm64Example/Pmbmar.lean,
  FEAT_SPE_FDS sampling data source filtering: PMSDSFR_EL1 with full
  64-bit writable mask, PMSFCR_EL1.FDS bit 4, PMSIDR_EL1.FDS bit 7,
  MDCR_EL3.EnPMS3 bit 42 and NSPB/NSPBE traps, MDCR_EL2.TPMS traps,
  FGT2 HDFGRTR2/HDFGWTR2 nPMSDSFR_EL1 bit 19 traps, EL0 undefined
  access, NV2 NVMem[0x858] redirection, and PMSFCR.FDS/PMSDSFR data
  source filter evaluation, tested in Arm64Example/SpeFds.lean,
  FEAT_PMUv3p9 PMZR_EL0 masked zeroing (`PMZR_EL0` encoding
  0xD53B9D80): PMUSERENR_EL0 extended field mask bits EN/SW/CR/ER/UEN/IR/TID
  (0x7F), PMUACR_EL1 P/C/F0 access mask, event/cycle/instruction counter
  zeroing, EL0 EN/UEN access gating (EL1 or TGE-to-EL2 traps), PMUACR and
  PMUSERENR read-only write suppression, MDCR_EL3.EnPM2 F0 masking, FGT2
  HDFGWTR2 nPMZR_EL0 bit 21 traps, MDCR_EL2.TPM/MDCR_EL3.TPM traps, and
  indirect PMICNTR write blocking through nPMICNTR_EL0/FGTEn2, tested in
  Arm64Example/Pmzr.lean,
  FEAT_PMUv3p9 PMUSERENR_EL0 UEN/TID and PMUACR_EL1 EL0 access
  controls: EN/UEN/ER/CR/SW per-register EL0 gates (including PMCR UEN
  trapping, PMSWINC SW enable, PMCCNTR CR read enable, PMEVCNTR/PMSELR ER
  read/select enable, PMICNTR/PMICFILTR UEN-only access), PMCEID0/1 TID
  read trapping, EL0 PMUSERENR write undefined, PMUACR P/C/F0 PMUACR
  read-as-zero and ER/CR/IR read-only write suppression for counters,
  event types, cycle filter, instruction counters and control masks,
  PMSWINC masked increments, EnPM2/FGT2 indirect instruction-counter
  masking, tested in Arm64Example/PmuUen.lean,
  auxiliary fault/attribute registers AFSR0_EL2/AFSR1_EL2/AMAIR_EL2 and
  AFSR0_EL3/AFSR1_EL3/AMAIR_EL3 with encodings 0xD53C5100/0xD53C5120/
  0xD53CA300/0xD53E5100/0xD53E5120/0xD53EA300, full-width storage,
  EL0/EL1 undefined and EffectiveHCR_EL2.NVx trap behavior, EL2/EL3
  access, FGWTE3_EL3 bits 1/2/3 write traps, VHE EL2-host redirection of
  AFSR0_EL1/AFSR1_EL1/AMAIR_EL1, and NV2 offsets, tested in
  Arm64Example/AuxFaultRegs.lean,
  ACTLR_EL2/ACTLR_EL3 auxiliary control registers and HPFAR_EL2 IPA
  fault address register with encodings 0xD53C1020/0xD53E1020/0xD53C6080,
  full-width storage, EL0/EL1 undefined and EffectiveHCR_EL2.NVx trap
  behavior, EL2/EL3 access, ACTLR_EL3 FGWTE3_EL3 bit 0 write trap and
  read/other-bit non-trap behavior, tested in
  Arm64Example/El2ControlRegs.lean,
  FEAT_PFAR physical fault address registers MFAR_EL3 and PFAR_EL2 with
  encodings 0xD53E60A0/0xD53C60A0, full-width storage, EL0/EL1 undefined
  and EffectiveHCR_EL2.NVx trap behavior, EL3-only MFAR_EL3 access, and
  SCR_EL3.PFAREn gating of EL2 PFAR_EL2 accesses to EL3, tested in
  Arm64Example/FaultAddressRegs.lean,
  FEAT_RAS/FEAT_E3DSE deferred SError status and syndrome registers:
  DISR_EL1, VDISR_EL2/VDISR_EL3 and VSESR_EL2/VSESR_EL3 encodings
  0xD538C120/0xD53CC120/0xD53EC120/0xD53C5260/0xD53E5260, VSESR
  0x1FFFFFF syndrome mask, NV2 VDISR_EL2/VSESR_EL2 offsets 0x500/0x508,
  DISR_EL1 redirection to VDISR_EL2 under HCR_EL2.AMO/HCRX_EL2.TMEA, to
  VDISR_EL3 under SCR_EL3.EnDSE, or zero under SCR_EL3.EA, and ESB
  deferral of masked physical SError into DISR_EL1, virtual SError into
  VDISR_EL2 (VSESR_EL2 syndrome, clearing HCR_EL2.VSE), and delegated
  SError into VDISR_EL3 (VSESR_EL3 syndrome, clearing SCR_EL3.DSE),
  tested in Arm64Example/DisrSerror.lean,
  virtual/delegated SError delivery syndrome wiring: VSESR_EL2/VSESR_EL3
  [24:0] reported in ESR_ELx on virtual/delegated SError delivery with
  HCR_EL2.VSE/SCR_EL3.DSE clearing, tested in
  Arm64Example/SerrorSyndrome.lean,
  auxiliary identification registers ID_AA64AFR0_EL1/ID_AA64AFR1_EL1/
  ID_AFR0_EL1 (codes 0xD5380580/0xD53805A0/0xD5380160, zero profile
  values, HCR_EL2.TID3/SCR_EL3.TID3 trapping) and HACR_EL2 hypervisor
  auxiliary control register (code 0xD53C11E0) with full-width EL2/EL3
  storage and EL0/EL1 undefined/NVx trap behavior, tested in
  Arm64Example/AuxiliaryIdHacr.lean,
  FEAT_SRMASK EL2 mask registers SCTLRMASK_EL2/ACTLRMASK_EL2/
  CPTRMASK_EL2/SCTLR2MASK_EL2/TCRMASK_EL2/TCR2MASK_EL2 (codes
  0xD53C1400/0xD53C1420/0xD53C1440/0xD53C1460/0xD53C2740/0xD53C2760),
  full-width storage, EL0/EL1 undefined and NVx trap behavior,
  SCR_EL3.SRMASKEn gating of EL2 access to EL3, EL2 self-lock write
  UNDEFINED once nonzero, and EL3 access, tested in
  Arm64Example/SrmaskEl2.lean,
  ID_AA64FPFR0_EL1 floating-point feature register (code 0xD53804E0)
  reporting FEAT_FP8 profile bits F8CVT/F8FMA/F8DP4/F8DP2/E4M3/E5M2
  (0xF0000003 on Neoverse-N2 with fp8 feature, 0 on Cortex-A53) with
  HCR_EL2.TID3/SCR_EL3.TID3 trapping, tested in
  Arm64Example/IdFpfr0.lean,
  FEAT_VHE TTBR1_EL2 translation table base register (code 0xD53C2020):
  full-width storage, EL0/EL1 undefined and EffectiveHCR_EL2.NVx trap
  behavior, EL2/EL3 access with TLB invalidation, and VHE EL2-host
  redirection of TTBR1_EL1 accesses to TTBR1_EL2, tested in
  Arm64Example/Ttbr1El2.lean,
  Secure EL1 physical timer CNTPS_CTL_EL1/CNTPS_CVAL_EL1/CNTPS_TVAL_EL1
  (codes 0xD53FE220/0xD53FE240/0xD53FE200), SCR_EL3.ST/EEL2 secure
  access gating, EL0/EL2/non-Secure undefined behavior, signed 32-bit
  TVAL writes, CTL/ISTATUS synchronization, secure physical timer
  pending condition and PPI 29 interrupt raising, tested in
  Arm64Example/SecureTimer.lean,
  FEAT_SEL2 secure EL2 stage-2 registers VSTTBR_EL2/VSTCR_EL2 (codes
  0xD53C2600/0xD53C2640) with full-width storage, NV2 offsets 0x30/0x48,
  Secure-state gating at EL1/EL2, EL0/non-Secure undefined behavior,
  EL1 EffectiveHCR_EL2.NVx trap to EL2, and SCR_EL3.EEL2 gating of EL3
  access, tested in Arm64Example/VstEl2.lean,
  FEAT_MPAM_PE_BW_CTRL PE-side bandwidth control registers MPAMBWIDR_EL1,
  MPAMBWCAP_EL2, MPAMBWSM_EL1, MPAMBW0_EL1/MPAMBW1_EL1/MPAMBW2_EL2/
  MPAMBW3_EL3 (codes 0xD538A4A0/0xD53CA5C0/0xD538A5E0/0xD538A5A0/
  0xD538A580/0xD53CA580/0xD53EA580), ID value 0x10, writable field
  masks, MPAM3_EL3.TRAPLOWER and MPAMBW3_EL3.nTRAPLOWER EL3 traps,
  MPAMBW2_EL2 nTRAP EL2 traps, NV2 offsets 0x908/0x910, VHE MPAMBW1_EL1
  alias to MPAMBW2_EL2, and access privilege checks, tested in
  Arm64Example/Mpambw.lean,
  SVE2.1/SME2.1 quadword vector segment reductions ADDQV/ANDQV/EORQV/
  ORQV/SMAXQV/SMINQV/UMAXQV/UMINQV/FADDQV/FMAXQV/FMINQV/FMAXNMQV/
  FMINNMQV over 128-bit segments at VL 128..2048, predicate per-element
  selection across segments, integer/bitwise identities, signed/unsigned
  min/max, FP balanced-tree FPReduce with inactive-segment identities
  (including default-NaN FMAXNM/FMINNM and single-element -0 FADD), 128-bit
  Vd writes, encode/decode with FP size=00 rejection, SVE/streaming access
  checks and Arm64Example/SveQv.lean,
  SVE2.1/SME2.1 quadword-segment permutes and table lookup: DUPQ
  element broadcast within each 128-bit segment from imm5 tsz trailing-zero
  size/index encoding, EXTQ byte-granular 128-bit window extraction from
  concatenated Zdn/Zm segments, ZIPQ1/ZIPQ2 and UZPQ1/UZPQ2 lane interleave/
  deinterleave per segment, TBLQ/TBXQ quadword-local indexed table lookup
  with zeroing or destination-preserving out-of-range indices, encode/decode,
  SVE/streaming access checks and Arm64Example/SveQvPerm.lean,
  SVE2.1/SME2.1 quadword memory operations: LD1Q/ST1Q scalar-plus-vector
  addressing with per-element 64-bit base addresses from Zn.D plus optional
  Xm offset and 128-bit load/store selection, LD2Q/LD3Q/LD4Q and
  ST2Q/ST3Q/ST4Q contiguous quadword structures with signed imm4 mul-VL
  or Xm LSL #4 offsets, Q-register wrap modulo32, predicate zeroing or
  partial stores, encode/decode, non-streaming/streaming access checks and
  Arm64Example/SveQMem.lean,
  SVE2 non-temporal vector-addressed memory ops: LDNT1B/H/W/D and
  LDNT1SB/SH/SW per-lane vector base addresses (Zn.S/D) plus scalar Xm
  offset with signed/unsigned extension into 32/64-bit elements, and
  STNT1B/H/W/D vector-base stores with esize 32/64 to msize 8/16/32/64
  truncation and selective predicate stores, encode/decode,
  non-streaming SVE access checks and Arm64Example/SveNtVec.lean,
  SVE2p1/SME2p1 predicate/vector bitmap moves PMOV in both directions for
  B/H/S/D with portion index blocks and destination preservation for
  nonzero vector portion, indexed predicate select PSEL with W12-W15
  register index plus imm modulo element count, and predicated REVD
  doubleword reversal with merging/zeroing forms, encode/decode,
  SVE/streaming access checks and Arm64Example/SvePredMove.lean,
  SVE predicate loop-control PFIRST first-active set-in-place,
  PNEXT next-active scan after last active element with zeroing,
  CTERMEQ/CTERMNE 32/64-bit termination compare with NZCV N/V update,
  WHILERW/WHILEWR read/write range predicate generation with abs/floor
  division and PredTest NZCV flags, encode/decode, SVE/streaming access
  checks and Arm64Example/SvePredLoop.lean,
  SVE2.1/SME2.1 floating/integer/BFloat16 clamp FCLAMP/SCLAMP/UCLAMP/
  BFCLAMP with destructive Zd binding min(max(Zn,Zd),Zm) semantics (FP
  max/min number, signed/unsigned saturation, BF16 maxnum/minnum) and SVE
  FAMAX/FAMIN predicated merging
  absolute maximum/minimum with NaN propagation and inactive lane
  preservation, encode/decode, SVE/streaming access checks and
  Arm64Example/SveClampFamax.lean,
  AdvSIMD crypto AESE/AESD round and AESMC/AESIMC mix columns on
  128-bit V registers with exact AES S-box/ShiftRows/MixColumns tables,
  SM4E four-round encryption and SM4EKEY key schedule with SM4 S-box and
  L/L' linear layers, encode/decode, FP access checks and FA64 streaming
  gating, and Arm64Example/AdvSimdCrypto.lean,
  AdvSIMD PMULL/PMULL2 polynomial multiply long for 8H (carryless
  8x8->16 bit lanes) and 1Q/2D (64x64->128 carryless) with lower/upper
  Q-half selection, encode/decode, FP access checks and FA64 streaming
  gating, and Arm64Example/AdvSimdPmull.lean,
  AdvSIMD SHA1/SHA256 crypto: SHA1C/P/M pure SHA1 round groups with
  choose/parity/majority functions and 5-word state rotation, SHA1H
  rotate-left-30, SHA1SU0/SHA1SU1 message-schedule update, SHA256H/H2
  four-round SHA-256 compression groups with Sigma/choose/majority and
  8-word state rotation, SHA256SU0/SHA256SU1 message-schedule updates,
  encode/decode, FP access checks and FA64 streaming gating, and
  Arm64Example/AdvSimdSha.lean,
  AdvSIMD SM3 crypto: SM3SS1 intermediate add/rotate, SM3TT1A/B and
  SM3TT2A/B indexed message-schedule round updates with choose/majority
  and P0/P1 linear transforms, SM3PARTW1/SM3PARTW2 message expansion,
  encode/decode, FP access checks and FA64 streaming gating, and
  Arm64Example/AdvSimdSm3.lean,
  AdvSIMD SHA512 crypto: SHA512H/SHA512H2 64-bit SHA-512 compression
  round groups with 64-bit sigma/majority and 128-bit state updates,
  SHA512SU0/SHA512SU1 message-schedule updates, encode/decode, FP access
  checks and FA64 streaming gating, and Arm64Example/AdvSimdSha512.lean,
  AdvSIMD SHA3 crypto: EOR3 three-way exclusive-OR, BCAX exclusive-OR
  with AND-NOT, RAX1 per-64-bit-lane rotate-left-by-1 and XOR, XAR
  exclusive-OR with per-lane rotate-right immediate, encode/decode, FP
  access checks and FA64 streaming gating, and Arm64Example/Sha3Vec.lean,
  AdvSIMD TBL/TBX table lookup: 8B/16B destinations, 1-4 consecutive
  16-byte table registers with modulo-32 wrapping, out-of-range zeroing
  (TBL) and destination preservation (TBX), upper-half zeroing for 8B,
  encode/decode, FP access checks and FA64 streaming gating, and
  Arm64Example/AdvSimdTbl.lean,
  AdvSIMD SDOT/UDOT dot product: 4S/2S vector forms and 4-byte indexed
  element forms (groups 0-3, `.4B[index]`), signed and unsigned byte
  products with 32-bit wrapping accumulation, upper-half zeroing for 2S,
  encode/decode, FP access checks and FA64 streaming gating, and
  Arm64Example/AdvSimdDot.lean,
  AdvSIMD SQDMULH/SQRDMULH/SQRDMLAH/SQRDMLSH: 4H/8H/2S/4S signed
  saturating doubling multiply-high with optional rounding and
  saturating accumulator add/subtract using the unsaturated rounded
  product, encode/decode, FP access checks and FA64 streaming gating,
  and Arm64Example/AdvSimdSqdmulh.lean,
  AdvSIMD SQDMULL/SQDMLAL/SQDMLSL: long signed saturating doubling
  multiply and multiply-accumulate/subtract for H->S and S->D plus
  2 upper-half source forms, product saturation before accumulation,
  encode/decode, FP access checks and FA64 streaming gating, and
  Arm64Example/AdvSimdSqdmull.lean,
  AdvSIMD FMLAL/FMLAL2/FMLSL/FMLSL2: FP16 widening fused
  multiply-add/subtract into 2S/4S with low or upper source element
  selection and single-rounded FP32 accumulation, encode/decode,
  FP access checks and FA64 streaming gating, and
  Arm64Example/AdvSimdFmlal.lean,
  AdvSIMD SMMLA/UMMLA/USMMLA: I8MM integer matrix multiply-accumulate
  for 2x8 by 8x2 int8 matrices into 2x2 int32 accumulators with signed,
  unsigned and mixed signed/unsigned byte products, encode/decode,
  FP access checks and FA64 streaming gating, and
  Arm64Example/AdvSimdMmla.lean,
  AdvSIMD FCADD complex add: 4H/8H/2S/4S/2D with #90/#270 rotations,
  per-pair real/imag add/sub and Q=0 upper-half zeroing, encode/decode,
  FP access checks and FA64 streaming gating, and
  Arm64Example/AdvSimdFcadd.lean,
  AdvSIMD FCVTXN/FCVTXN2 and scalar FCVTXN: FP64-to-FP32 round-to-odd
  narrowing with NaN canonicalization, subnormal/overflow and odd-bit
  rounding, scalar/2S upper-bit clearing and FCVTXN2 low-half preservation,
  encode/decode, FP access checks and FA64 streaming gating, and
  Arm64Example/AdvSimdFcvtxn.lean,
  FRINT32Z/FRINT32X/FRINT64Z/FRINT64X scalar and vector 2S/4S/2D rounding:
  round-to-nearest-even/toward-zero with signed 32/64-bit range enforcement
  and integer-indefinite minimum on NaN/Inf/overflow, scalar upper-bit
  clearing, encode/decode, FP access checks and FA64 streaming gating, and
  Arm64Example/AdvSimdFrintWide.lean,
  AdvSIMD FCMLA complex multiply-accumulate: 2S/4S and 4H/8H vector
  forms with #0/#90/#180/#270 rotations, fused FP16/FP32 lanes and
  2S/4H upper-half zeroing, encode/decode, FP access checks and FA64
  streaming gating, and Arm64Example/AdvSimdFcmla.lean,
  AdvSIMD BF16: BFDOT vector and indexed-element forms for 2S/4S,
  BFMMLA 2x2 BF16 matrix multiply-accumulate, scalar BFCVT and vector
  BFCVTN/BFCVTN2 narrowing with BF16 round-to-nearest-even and scalar
  upper-bit zeroing, encode/decode, FP access checks and FA64 streaming
  gating, and Arm64Example/AdvSimdBf16.lean,
  AdvSIMD FCMLA by element: 4S/4H/8H complex multiply-accumulate with
  indexed S/H complex-pair selection, #0/#90/#180/#270 rotations, 4H
  upper-half zeroing, encode/decode validation of size/Q/index
  combinations, FP access checks and FA64 streaming gating, and
  Arm64Example/AdvSimdFcmlaIdx.lean,
  AdvSIMD floating-point by-element FMLA/FMLS/FMUL: 2S/4S, 4H/8H and
  2D forms with indexed S/H/D source element selection, per-size
  index-bit placement and H source-register constraints, 4H/2S/2D
  upper-half zeroing, encode/decode validation, FP access checks and
  FA64 streaming gating, and Arm64Example/AdvSimdFpByElem.lean,
  AdvSIMD by-element FMULX and scalar by-element FMLA/FMLS/FMUL/FMULX:
  vector FMULX 2S/4S/4H/8H/2D forms and scalar H/S/D forms with
  indexed source element selection, special 0*Inf/NaN semantics,
  scalar destination upper-bit clearing, encode/decode validation,
  FP access checks and FA64 streaming gating, and
  Arm64Example/AdvSimdFpByElemScalar.lean,
  AdvSIMD FMULX/FRECPS/FRSQRTS: 4H/8H, 2S/4S and 2D floating-point
  extended multiply and reciprocal-step instructions with 0*Inf special
  results (±2.0/2.0/1.5), signed zero/infinity handling, NaN quieting
  and propagation, exact FP16/FP32/FP64 rounding, encode/decode,
  FP access checks and FA64 streaming gating, and
  Arm64Example/AdvSimdFpRecp.lean,
  Scalar FMULX/FRECPS/FRSQRTS: scalar H/S/D floating-point extended
  multiply and reciprocal-step instructions sharing the same 0*Inf,
  signed-zero, infinity, NaN and FP16/FP32/FP64 rounding semantics,
  with scalar destination upper-bit clearing, encode/decode, FP access
  checks and FA64 streaming gating, and
  Arm64Example/AdvSimdFpRecpScalar.lean,
  AdvSIMD reciprocal estimates: FRECPE and FRSQRTE for scalar and vector
  H/S/D forms (H scalar/4H/8H, S scalar/2S/4S, D scalar/2D) with exact ARM
  estimate tables (256-entry reciprocal and odd/even square-root tables
  shared across formats), subnormal normalization, overflow/infinity and
  subnormal result encoding, NaN quieting/payload preservation, signed
  zero/infinity and negative-square-root default-NaN handling, encode/decode,
  FP access checks and FA64 streaming gating, and
  Arm64Example/AdvSimdFpRecpEstimate.lean,
  FEAT_AFP + FEAT_RPRES FRECPE/FRSQRTE alternate behavior: FPCR.AH=1 selects
  12-bit FP32 reciprocal/square-root estimates, flushes denormal inputs and
  tiny reciprocal results to zero, preserves double-precision estimates with
  AFP flushing, gates by AFP/RPRES feature presence, and leaves FPCR.AH=0 on
  the standard 8-bit path, tested in Arm64Example/AdvSimdFpRpres.lean,
  vector/frecpe_rpres.S and vector/frecpe_afp_cpu.S,
  AdvSIMD FP pairwise and across-lane reductions: FADDP (H),
  FMAXP/FMINP/FMAXNMP/FMINNMP for H/S/D, and FMAXV/FMINV/FMAXNMV/
  FMINNMV for H/S across-lane reductions, with signaling/quiet NaN
  propagation and quieting, payload preservation, signed-zero max/min
  semantics, balanced pairwise reduction trees, encode/decode, FP access
  checks and FA64 streaming gating, and
  Arm64Example/AdvSimdFpPairReduce.lean,
  AdvSIMD FP16 vector arithmetic: 4H/8H FADD/FSUB/FMUL/FDIV/FMAX/FMIN/
  FMAXNM/FMINNM, FMLA/FMLS, and FABS/FNEG/FSQRT with FP16 NaN
  propagation/quieting, payload preservation, signed-zero max/min semantics,
  encode/decode, FP access checks and FA64 streaming gating, and
  Arm64Example/AdvSimdFp16Vector.lean,
  AdvSIMD FP16 vector compare/convert/round: 4H/8H FCMEQ/FCMGT/FCMGE/
  FACGE/FACGT (plus FACGE for S/D), SCVTF/UCVTF/FCVTZS/FCVTZU,
  FRINTN/P/M/Z/A/X/I and FCVTNS/NU/PS/PU/MS/MU/AS/AU with FP16
  rounding, saturation and NaN handling, encode/decode, FP access checks
  and FA64 streaming gating, and
  Arm64Example/AdvSimdFp16ConvertCompare.lean,
  AdvSIMD FP16<->FP32 widening/narrowing conversions: FCVTL/FCVTL2
  (4H/8H to 4S) and FCVTN/FCVTN2 (4S to 4H/8H) with NaN payload
  preservation, subnormal conversion, lower-half preservation for
  FCVTN2, encode/decode, FP access checks and FA64 streaming gating, and
  Arm64Example/AdvSimdFp16WidenNarrow.lean,
  AdvSIMD FP compare-with-zero: FCMEQ/FCMGT/FCMGE/FCMLE/FCMLT #0.0 for
  H/S/D lanes with NaN-false and signed-zero semantics, encode/decode,
  FP access checks and FA64 streaming gating, plus register FCMLE/FCMLT
  alias encoding, and Arm64Example/AdvSimdFpCmpZero.lean,
  AdvSIMD saturating narrow conversions: SQXTN/SQXTN2, UQXTN/UQXTN2 and
  SQXTUN/SQXTUN2 for 8B<-8H, 4H<-4S and 2S<-2D with signed/unsigned
  source interpretation, signed/unsigned saturation clamps and
  high-half destination preservation, encode/decode and
  Arm64Example/AdvSimdSatNarrow.lean,
  AdvSIMD saturating unary/accumulate instructions: SQABS/SQNEG signed
  saturating absolute value/negation and SUQADD/USQADD signed/unsigned
  saturating accumulate for B/H/S/D lanes, with encode/decode and
  Arm64Example/AdvSimdSatUnary.lean,
  AdvSIMD count-leading CLS/CLZ and halving narrow add/sub
  ADDHN/ADDHN2, SUBHN/SUBHN2, RADDHN/RADDHN2, RSUBHN/RSUBHN2 for
  8B<-8H, 4H<-4S and 2S<-2D with rounding, high-half preservation,
  encode/decode and Arm64Example/AdvSimdClzAddhn.lean,
  AdvSIMD widening multiply-accumulate/subtract: SMLAL/UMLAL/SMLSL/
  UMLSL with low/high source selection for 8B->8H, 4H->4S and 2S->2D,
  signed/unsigned widening products and modulo-destination arithmetic,
  plus Arm64Example/AdvSimdMulLong.lean,
  AdvSIMD widening add/subtract SADDW/UADDW/SSUBW/USUBW and high-half
  variants across 8B->8H, 4H->4S and 2S->2D with signed/unsigned source
  extension and modulo-widening destination arithmetic, encode/decode and
  Arm64Example/AdvSimdAddWide.lean,
  AdvSIMD widening add/subtract SADDL/UADDL/SSUBL/USUBL with low/high source
  selection across 8B->8H, 4H->4S and 2S->2D, signed/unsigned extension and
  modulo-widening destination arithmetic, encode/decode and
  Arm64Example/AdvSimdAddLong.lean,
  AdvSIMD widening absolute difference SABDL/UABDL and accumulate
  SABAL/UABAL with high-half variants across 8B->8H, 4H->4S and 2S->2D,
  signed/unsigned difference, modulo accumulation and encode/decode, plus
  Arm64Example/AdvSimdAbsDiffLong.lean,
  AdvSIMD rounding variable shifts SRSHL/URSHL across 8B/16B/4H/8H/2S/4S/2D
  with signed/unsigned round-half-away-from-zero right shifts, boundary shift
  counts and left-shift overflow semantics, encode/decode and
  Arm64Example/AdvSimdRoundingShift.lean,
  AdvSIMD integer indexed-element MUL/MLA/MLS for 4H/8H/2S/4S with full
  scalar-lane decoding, v0-v15/v16-v31 source register handling, upper-half
  zeroing for Q=0 and encode/decode, plus Arm64Example/AdvSimdIntByElem.lean,
  AdvSIMD indexed-element SQDMULH/SQRDMULH/SQRDMLAH/SQRDMLSH for 4H/8H/2S/4S
  with signed-doubling rounding, saturating signed results, accumulate/subtract
  forms, full scalar-lane decoding and encode/decode, plus
  Arm64Example/AdvSimdSqdmulhIdx.lean,
  AdvSIMD absolute-difference accumulate SABA/UABA and saturating
  variable vector shifts SQSHL/UQSHL/SQRSHL/UQRSHL across B/H/S/D with
  signed/unsigned saturation and rounding right-shift semantics,
  encode/decode and Arm64Example/AdvSimdAbaShift.lean,
  Scalar FP16 remaining instructions: SCVTF/UCVTF H,H,
  FCVTZS/FCVTZU H,H with truncation/saturation, FRECPX H,
  SQDMULH/SQRDMULH H/S, plus Arm64Example/AdvSimdScalarHMisc.lean,
  AdvSIMD immediate saturating/rounding shifts: SQSHL/UQSHL/SQSHLU
  immediate, SRSHR/URSHR (with corrected rounding-carry propagation in
  SRSRA/URSRA), narrowing shifts SQSHRN/UQSHRN/SQRSHRN/UQRSHRN/
  SQSHRUN/SQRSHRUN with low/high variants across B/H/S/D, plus
  shift-right-insert SRI and shift-left-insert SLI across 8B/16B/4H/8H/
  2S/4S/2D preserving the destination bits outside the inserted field and
  zeroing the upper half for Q=0, non-saturating narrowing right shifts
  SHRN/RSHRN and high-half SHRN2/RSHRN2 for B<-H, H<-S and S<-D with
  truncating and round-half-up semantics, and Arm64Example/AdvSimdShiftImm.lean,
  AdvSIMD pairwise min/max SMAXP/SMINP/UMAXP/UMINP and halving
  add/sub SHADD/UHADD/SRHADD/URHADD/SHSUB/UHSUB across 8B/16B/4H/8H/2S/4S
  with signed/unsigned arithmetic halving, rounding add and floor-divided
  unsigned subtract semantics, encode/decode and
  Arm64Example/AdvSimdPairHalf.lean,
  AdvSIMD across-lane widening add long SADDLV/UADDLV for 8B/16B, 4H/8H
  and 4S with signed/unsigned lane sums, H/S/D scalar result and
  upper-bit clearing, encode/decode and Arm64Example/AdvSimdAddLongReduce.lean,
  AdvSIMD modified immediates: MVNI LSL/MSL, vector ORR/BIC immediate across
  2S/4S/4H/8H with destination preservation for ORR/BIC and upper-half
  zeroing for Q=0, plus MOVI regression and exact 2D MOVI-vs-vzero2d decode
  disambiguation, encode/decode and Arm64Example/AdvSimdModImm.lean,
  AdvSIMD per-byte bit reversal RBIT for 8B/16B with upper-half clearing,
  encode/decode and Arm64Example/AdvSimdRbit.lean,
  Scalar FP16 arithmetic: scalar H FADD/FSUB/FMUL/FDIV, FMAX/FMIN/
  FMAXNM/FMINNM, FABS/FNEG/FSQRT and FMADD/FMSUB/FNMADD/FNMSUB with
  FP16 bit-level NaN quieting/propagation, signed-zero handling,
  exact FP16 FMA, scalar destination upper-bit clearing, encode/decode,
  FP access checks and FA64 streaming gating, and
  Arm64Example/AdvSimdFpScalarH.lean,
  Scalar FP16 compare/round/move/convert: FCMP/FCMPE and zero-compare
  forms with NZCV flags, FRINTN/P/M/Z/A/X/I, FMOV H,H and FCVT H<->S/D
  with NaN payload/quieting preservation on widening conversions,
  scalar destination upper-bit clearing, encode/decode, FP access checks
  and FA64 streaming gating, and Arm64Example/AdvSimdFpScalarH2.lean,
  Scalar FP16 GPR conversions: SCVTF/UCVTF H from W/X and FCVTZS/
  FCVTZU W/X from H with round-to-nearest-even integer->FP16,
  truncation toward zero, out-of-range/infinity saturation, NaN-to-zero,
  negative-unsigned-to-zero, W zero-extension and scalar upper-bit
  clearing, encode/decode, FP access checks and FA64 streaming gating,
  and Arm64Example/AdvSimdFpScalarHInt.lean,
  Scalar FP16 rounded GPR conversions: FCVTNS/NU (nearest-even),
  FCVTPS/PU (ceil), FCVTMS/MU (floor) and FCVTAS/AU (ties away) for
  W/X destinations with infinity saturation, NaN/negative-unsigned
  zeroing, W zero-extension, compact core-mask decode, FP access checks
  and FA64 streaming gating, and
  Arm64Example/AdvSimdFpScalarHRound.lean,
  FJCVTZS: JavaScript FP64-to-int32 conversion with truncation,
  modulo-2^32 wrapping for finite values, NaN/Infinity to zero,
  -0.0 handling, PSTATE.Z exactness flag within signed 32-bit range,
  encode/decode, FP access checks and FA64 streaming gating, and
  Arm64Example/AdvSimdFjcvtzs.lean,
  Scalar FP16 integer-in-H rounded conversions: FCVTNS/NU, FCVTPS/
  PU, FCVTMS/MU and FCVTAS/AU writing a saturated signed/unsigned
  16-bit integer into Hd with upper bits zeroed, compact mode decode,
  encode/decode, FP access checks and FA64 streaming gating, and
  Arm64Example/AdvSimdFpScalarHIntRound.lean,
  Scalar FP16 immediate move and conditional select: FMOV Hd, #imm8
  expansion matching all 256 ARM FP16 imm8 codes (including 0x40/0x80
  exponent encoding) and FCSEL Hd, Hn, Hm, cond with upper bits zeroed,
  encode/decode, FP access checks and FA64 streaming gating, and
  Arm64Example/AdvSimdFpScalarHFmove.lean,
  AdvSIMD/scalar FABD floating-point absolute difference: 2S/4S,
  4H/8H, 2D vector forms and H/S/D scalar forms with NaN quieting and
  propagation, sign clearing, invalid infinity cancellation to default
  NaN, signed-zero handling, scalar upper-bit clearing, encode/decode,
  FP access checks and FA64 streaming gating, and
  Arm64Example/AdvSimdFabd.lean,
  AdvSIMD USDOT unsigned-by-signed integer dot product: vector 2S/4S
  and indexed-element forms with unsigned Vn bytes, signed Vm bytes,
  32-bit wrapping accumulation and Q=0 upper-half zeroing, encode/decode,
  FP access checks and FA64 streaming gating, and
  Arm64Example/AdvSimdUsdot.lean,
  MTE tag memory and tag-manipulation instructions: State allocation-tag
  memory per 16-byte granule, ADDG/SUBG tag-offset address arithmetic with
  GCR_EL1.Exclude and MTE enable, IRG deterministic non-excluded tag
  insertion with RGSR state, GMI tag-bit mask insertion, STG/STZG/ST2G/
  STZ2G and LDG tag load/store with post/pre/offset addressing and data
  zeroing, STGP tagged doubleword pair store, SUBP/SUBPS/CMPP 56-bit
  signed pointer subtraction with SP sources, XZR destination discard and
  NZCV flag updates, encode/decode, tag helpers
  and Arm64Example/MteTags.lean and Arm64Example/MteSubp.lean,
  MTE control state and tag checks: GCR_EL1/RGSR_EL1 MRS/MSR
  encode/decode with writable masks and EL0 access traps, SCR_EL3.ATA,
  HCR_EL2.ATA and SCTLR_ELx.ATA/ATA0 enable gating (including E2H/TGE
  host-EL0), HCR_EL2.ATA=0 EL1 traps of GCR_EL1/RGSR_EL1/TFSR_EL1/
  TFSRE0_EL1 to EL2 with E2H/TGE exemption, SCR_EL3.ATA=0 EL1/EL2 traps of
  GCR_EL1/RGSR_EL1/TFSR_EL1/TFSRE0_EL1/TFSR_EL2 to EL3 with HCR-to-EL2
  priority, grouped MteRegs system storage,
  system-level control sync
  for ADDG/SUBG/IRG, TagCheck data aborts (DFSC 0x11 with WnR) on scalar/FP
  load/store and MMU paths, TranslationFault.tagCheck, and
  Arm64Example/MteControlCheck.lean,
  Pointer authentication (FEAT_PAuth): PACIA/PACIB/PACDA/PACDB,
  AUTIA/AUTIB/AUTDA/AUTDB, PACIZA/PACIZB/PACDZA/PACDZB,
  AUTIZA/AUTIZB/AUTDZA/AUTDZB, XPACI/XPACD and PACGA encode/decode;
  APIA/APIB/APDA/APDB/APGA key registers through MRS/MSR with
  HCR_EL2.APK/SCR_EL3.APK traps; State PAuth keys and deterministic
  keyed PAC signing/authentication with failure corruption and XPAC
  stripping; SCTLR_ELx.EnIA/EnIB/EnDA/EnDB enable gating and
  HCR_EL2.API/SCR_EL3.API PACTrap exceptions; Arm64Example/Pauth.lean,
  PAuth hint aliases PACIASP/PACIBSP/AUTIASP/AUTIBSP, *1716, *Z and
  XPACLRI; branch authentication BRAA/BRAB/BLRAA/BLRAB with zero-modifier
  aliases, RETAA/RETAB and ERETAA/ERETAB with SP-modifier authentication,
  FGT/ERET-trap precedence and PACTrap routing; Arm64Example/PauthBranch.lean,
  PAuth FPAC/FPACCOMBINE and PACFail exception mode (EC=0x1C with
  data/key syndrome and EL0/TGE routing), PAuth2 XOR verification, and
  TCR-derived TBI0/TBI1/TBID0/TBID1/MTX0/MTX1 interaction preserving TBI
  top-byte/tag nibble or MTX tag nibble across sign/auth/strip;
  Arm64Example/PauthModes.lean,
  FEAT_PAuth_LR return-address authentication: PACIA171615/PACIB171615/
  AUTIA171615/AUTIB171615 two-modifier instructions with
  modifier2[36:5]::modifier1[35:4] PAC combination, PACIASPPC/PACIBSPPC/
  PACNBIASPPC/PACNBIBSPPC with SP and PC modifiers plus PACIxSPPC implicit
  BTI compatibility, AUTIASPPC/AUTIBSPPC imm16, AUTIASPPCR/AUTIBSPPCR
  register forms, RETAASPPC/RETABSPPC imm16 and RETAASPPCR/RETABSPPCR with
  GCS PRET handling, PACM PSTATE.PACM with HCRX_EL2.PACMEn and
  SCTLR2_ELx.EnPACM/EnPACM0 IsPACMEnabled gating, PACM-modified
  PACIASP/PACIBSP/AUTIASP/AUTIBSP and *1716 two-modifier forms, SPSR bit35
  save/restore, exception-entry clearing and ERET restoration gating;
  tested in Arm64Example/PauthLr.lean,
  Checked pointer arithmetic (FEAT_CPA/FEAT_CPA2): scalar ADDPT/SUBPT and
  MADDPT/MSUBPT, SVE ADDPT/SUBPT (unpredicated and predicated) and SVE
  MADPT/MLAPT with signed 64-bit multiply overflow detection,
  SCTLR2_EL1/SCTLR2_EL2/SCTLR2_EL3 MRS/MSR with CPTA/CPTA0/CPTM/CPTM0
  writable masks and SCR_EL3.SCTLR2En/HCRX_EL2.SCTLR2En enable and EL2/EL3
  trap routing, PointerCheckAtEL top-byte and non-canonical bit-55/bit-54
  poisoning, non-streaming SVE/FA64 access checks, and
  Arm64Example/Cpa.lean,
  MTE asynchronous Tag Check Faults and PSTATE.TCO: SCTLR_ELx.TCF/TCF0
  tag-check modes (ignore/sync/async/asymmetric read-sync/write-async),
  TFSR_EL1/TFSRE0_EL1/TFSR_EL2/TFSR_EL3 MRS/MSR with writable TF0/TF1 mask,
  asynchronous fault accumulation selected by exception level and address
  bit 55, PSTATE.TCO suppression via TCO register (S3_3_C4_C2_7) and
  MSR TCO/#imm (0xD503409F/0xD503419F), SPSR bit-25 save/restore,
  exception-entry TCO setting and ERET restoration, and
  Arm64Example/MteAsyncTco.lean,
  FEAT_MOPS complete Option A and Option B memory copy and set semantics:
  CPYFP/CPYFM/CPYFE forward-only and CPYP/CPYM/CPYE move
  prologue/main/epilogue with deterministic 64-byte stages, exact
  ArchMax* size saturation and 56-bit overlap direction comparison,
  Xd/Xs/Xn updates including UpdateCpyRegisters/UpdateSetRegisters fault
  resumption values, NZCV option signalling (0000 on Option A prologue,
  C=1 wrong-option checks on main/epilogue), zero-size NOPs, SETP/SETM/SETE
  and SETGP/SETGM/SETGE least-significant-byte data with address-tag
  granule allocation-tag writes, SETG granule alignment Data Aborts
  (EC=0x25, DFSC=0x21, WnR=1), constrained-unpredictable register checks,
  CheckMemCpyParams/CheckMemSetParams malformed/size/option validation,
  EC=0x27 MismatchedMemCpy/MemSet ISS fields and EL0-TGE/EL1-MCE2/EL2/EL3
  routing, SCTLR/HCRX MSCEn enable traps, read/write unprivileged and
  non-temporal option bits (UAO-aware), hardware breakpoints/watchpoints,
  software single-step, BTI priority, MTE sync/async tag checks (SETG
  exempt), stage-1 MMU byte-level execution with TLB caching, WnR
  Data Aborts and partial-progress fault updates, and guest stage-1 +
  stage-2 byte-level MOPS execution with option privilege bits, stage-1
  EL1 and stage-2 EL2 Data Abort routing (WnR for stores), and fault
  register progress; Option B implementation choice selected by
  `State.mopsOptionA = false` keeps positive remaining counts, advances
  Xd/Xs each stage, encodes backwards CPY direction in PSTATE.N after the
  prologue (flags 0010 forward / 1010 backward), updates partial-progress
  Xd/Xs/Xn on faults, uses Option-B formatoption bits in EC=0x27 mismatch
  syndromes, and is covered through pure, MMU and guest stage-2 paths in
  Arm64Example/Mops.lean. Model implementation choices are 64-byte
  prologue/epilogue and full-block main for both options,
  MemStageZeroSizeCheck=true and MemZeroSizeCheck=false. The
  non-temporal read/write and set hints feed a deterministic model
  extension cache timer (`State.mopsCache`, 4 sets x 64-byte lines):
  temporal accesses allocate on miss, non-temporal reads do not allocate,
  non-temporal stores bypass and invalidate matching lines, with hit,
  miss, eviction and non-temporal read/write counters updated for pure,
  stage-1 MMU and guest stage-2 MOPS paths (tested in
  Arm64Example/Mops.lean),
  Extended atomics and ordered memory accesses: CASP/CASPA/CASPAL/CASPL
  32/64-bit compare-and-swap pairs, LDXP/LDAXP/STXP/STLXP 32/64-bit
  exclusive pairs with pair-register fields, FEAT_LSE128
  SWPP/LDCLRP/LDSETP 128-bit pair atomics with acquire/release encodings,
  LDAPR byte/halfword/word/double load-acquire PC, and FEAT_LRCPC3
  LDAPUR/LDAPURB/LDAPURH/LDAPURSB/LDAPURSH/LDAPURSW and
  STLUR/STLURB/STLURH unscaled signed-imm9 ordered loads/stores with
  sign/zero extension and W/X destination rules, plus FEAT_LRCPC3
  LDIAPP/STILP ordered 32/64-bit load/store pairs with post-index and
  pre-index writeback semantics, and FEAT_LSUI unprivileged atomic
  LDTADD/LDTCLR/LDTSET 32/64-bit read-modify-write operations with
  acquire/release variants, STTADD/STTCLR/STTSET Rt=31 aliases, LDATXR
  unprivileged load-acquire exclusive, LDTXR non-acquire unprivileged
  exclusive loads, STTXR/STLTXR unprivileged exclusive stores,
  CAST/CASAT/CASLT/CASALT 64-bit and CASPT/CASPAT/CASPALT/CASPLT 128-bit
  compare-and-swap, SWPT/SWPTA/SWPTAL/SWPTL unprivileged 32/64-bit atomic
  swap with WZR/XZR destination acquire suppression, LDTP/STTP
  unprivileged 64-bit pair loads/stores with
  signed-offset, pre-index and post-index writeback, and LDTNP/STTNP
  non-temporal no-allocate unprivileged pairs, all with UAO/PAN-sensitive
  unprivileged stage-1 MMU privilege; encode/decode and
  Arm64Example/AtomicExt.lean, Arm64Example/LdiappStilp.lean,
  Arm64Example/LsuiAtomic.lean, Arm64Example/LsuiAtomicExt.lean and
  Arm64Example/LsuiPair.lean,
  FEAT_LSFE atomic floating-point LDFADD/LDFMAX/LDFMAXNM/LDFMIN/LDFMINNM
  and STFADD/STFMAX/STFMAXNM/STFMIN/STFMINNM across H/S/D with
  acquire/release variants, load-return or store-only forms, plus BF16
  LDBFADD/LDBFMAX/LDBFMAXNM/LDBFMIN/LDBFMINNM and STBF* forms, FPCR-
  independent default-NaN H/S/D arithmetic and min/max/minnum semantics,
  encode/decode and Arm64Example/AtomicFp.lean,
  FEAT_LOR limited-ordering LDLAR/LDLARB/LDLARH/STLLR/STLLRB/STLLRH
  byte/halfword/word/doubleword loads/stores with limited-ordering
  encodings and sequential execution (tested in Arm64Example/LorAtomics.lean
  and atomics/lor.S),
  FEAT_RNG RNDR/RNDRRS user-readable system-register aliases with
  ID_AA64ISAR0_EL1.RNDR reporting, success PSTATE.NZCV=0b0100, deterministic
  non-zero model results, SCR_EL3.TRNDR trap-to-EL3 (EC=0x18), and UNDEFINED
  for writes or missing feature (tested in Arm64Example/Rng.lean and
  syscalls/rng.S),
  FEAT_CSV2/FEAT_CSV2p2/FEAT_PCDPHINT/FEAT_SPE system hints: ESB
  (Hint #16, 0xD503221F) encoding correction and DSE/ISR synchronization,
  PSB CSYNC (Hint #17, 0xD503223F), CSDB (Hint #20, 0xD503229F), CLRBHB
  (Hint #22, 0xD50322DF), STSHH KEEP/STRM (Hints #48/#49,
  0xD503261F/0xD503263F), and SSBB/PSSBB DSB #0/#4 aliases with
  encode/decode and execution tested in Arm64Example/SystemHints.lean,
  FEAT_HBC hinted conditional branches BC.<cond> using bit 4 in the B.cond
  encoding with B.cond-equivalent condition evaluation/target calculation and
  ID_AA64ISAR2_EL1.BC reporting in chip profiles (tested in
  Arm64Example/Hbc.lean and arith/hbc.S),
  FEAT_CMPBR compare-and-branch instructions: CB<cc> immediate and register
  32/64-bit comparisons, CBB<cc> byte and CBH<cc> halfword signed/unsigned
  register comparisons with EQ/NE, PC-relative +/-1024 branch offsets,
  flag preservation, invalid cc rejection, encode/decode and
  Arm64Example/CmpBr.lean,
  FEAT_SPECRES / FEAT_SPECRES2 prediction-restriction SYS aliases
  CFPRCTX/DVPRCTX/CPPRCTX/COSPRCTX as architectural no-ops with
  SCTLR_EL1/EL2.EnRCTX EL0 gating, HFGITR_EL2 bits 48-50/60 EL2 traps and
  HCR_EL2.NV EL1 trapping (tested in Arm64Example/SpecRes.lean and
  syscalls/specres.S),
  FEAT_RPRFM range-prefetch RPRFM #prfop, Xn, [Xm] encodings in the
  unallocated PRFM register-offset hint space, no-op execution and
  ID_AA64ISAR2_EL1.RPRFM reporting in chip profiles (tested in
  Arm64Example/Rprfm.lean and memops/rprfm.S),
  AdvSIMD FEAT_FAMINMAX FAMAX/FAMIN absolute max/min over H/S/D vectors
  with canonical NaN results and encode/decode round trips (tested in
  Arm64Example/AdvSimdFamaxFamin.lean and vector/famax_famin.S),
  FEAT_TLBIRANGE EL1 range invalidation TLBI RVAE1/RVAAE1/RVALE1/RVAALE1
  with IS/OS/non-shareable encodings, TG=4K/SCALE/NUM range decoding and
  page-range TLB filtering, HFGITR_EL2 range trap bits, HCR_EL2.TTLB and EL0
  trap precedence (tested in Arm64Example/TlbiRange.lean),
  FEAT_TLBIRANGE EL2 range invalidation RVAE2/RVALE2 (IS/OS/non-shareable)
  and RIPAS2E1/RIPAS2LE1 (IS/OS) with EL2/EL3-only privilege checks, TG=4K
  range decoding and shared TLB range filtering (tested in
  Arm64Example/TlbiRange.lean),
  FEAT_TLBIOS outer-shareable TLBI VMALLE1OS/VAE1OS/ASIDE1OS/VAAE1OS/
  VALE1OS/VAALE1OS encodings, TLB invalidation, HCR_EL2.TTLB and HFGITR_EL2
  bits 18-23 traps and EL0 trapping (tested in Arm64Example/TlbiOs.lean),
  FEAT_TLBIW stage-2 dirty-state TLBI VMALLWS2E1/IS/OS encodings and decode,
  EL2/EL3-only execution clearing cached stage-2 dirty state (S2PIE/D128 and
  direct FEAT_HD modes) without disturbing non-dirty permissions or stage-1
  entries, EL1/EL0 UNDEFINED precedence over TTLB trapping, guest-vTLB
  propagation, and ID_AA64ISAR3_EL1.TLBIW profile reporting (tested in
  Arm64Example/Tlbiw.lean and chip/chip_id.S),
  FEAT_SYSINSTR128 TLBIP SYSP pair-register aliases: VAE1/VMALLE1
  inner-shareable and non-shareable pairs, range/OS/extended TLBI pair
  forms, SYSP pair-register encoding validation (even Rt or XZR pair),
  two-address/two-ASID invalidation, range pairs, stage-2 dirty-state
  clearing, SYSP/Rt decoding and EL0/HCR_EL2.TTLB/TTLBIS/TTLBBOS/FGT trap
  routing (tested in Arm64Example/Tlbip.lean),
  FEAT_SCXTNUM SCXTNUM_EL0/1/2/3 software context registers with
  HCR_EL2.EnSCXT/SCR_EL3.EnSCXT access traps, HFGRTR/HFGWTR bits 30/31 FGT
  traps, VHE SCXTNUM_EL1-to-EL2 redirection and per-thread Runner
  SCXTNUM_EL0 state (tested in Arm64Example/Scxtnum.lean and
  syscalls/scxtnum.S),
  Extended read-only ID registers ID_AA64PFR2_EL1, ID_AA64ISAR3_EL1 and
  ID_AA64MMFR4_EL1 with chip-profile values, HCR_EL2.TID3 trapping and
  Runner/chip_id exposure (tested in Arm64Example/IdExtRegs.lean and
  chip/chip_id.S),
  FEAT_ECV self-synchronizing counter views CNTPCTSS_EL0/CNTVCTSS_EL0 with
  matching CNTPCT_EL0/CNTVCT_EL0 values, CNTKCTL_EL1 EL0 gating and
  HCR_EL2.VM/CNTHCTL_EL2 trap routing (tested in
  Arm64Example/EcvCounters.lean and syscalls/cntss.S),
  FEAT_ECV counter scale and virtual frequency registers CNTSCALE_EL2,
  CNTISCALE_EL2 and CNTVFRQ_EL2 with full-width timer-state storage independent
  of CNTPOFF_EL2, EL2-only access class, MSR/MRS execution and EL0/EL1
  trap routing (tested in Arm64Example/CntScale.lean),
  FEAT_SME TPIDR2_EL0 EL0 thread identifier with MRS/MSR encodings,
  per-thread Runner state, and HFGRTR/HFGWTR_EL2.nTPIDR2_EL0 bit 55
  fine-grained traps to EL2 under SCR_EL3.FGTEn (tested in
  Arm64Example/Tpidr2.lean and syscalls/tpidr2.S),
  TPIDR_EL3 EL3 thread identifier with EL3-only access and higher-EL trap
  routing (Arm64Example/TpidrEl3.lean), plus Runner user-mode FPMR/SVCR/
  TCO/DIT/SSBS MRS/MSR state and masking (syscalls/user_fpregs.S),
  TPIDR2_EL0 EnTP2 access controls: SCTLR_EL1/EL2.EnTP2 EL0 gating to
  EL1/EL2 and SCR_EL3.EnTP2 EL0-EL2 trapping to EL3 with EC=0x18 syndromes
  (Arm64Example/Tpidr2.lean),
  FEAT_SME SMPRI_EL1/SMPRIMAP_EL2 streaming-priority registers with
  low-nibble/writable masks, CPTR_EL3.ESM EL3 traps, HFGRTR/HFGWTR bit 54
  SMPRI_EL1 FGT traps and NV2 VNCR redirect offset 0x1F8 in
  Arm64Example/Smpri.lean,
  FEAT_MTE_STORE_ONLY store-only tag checking: SCTLR_EL1/EL2/EL3
  TCSO/TCSO0 bits (59/58), StoreOnlyTagCheckingEnabled regime selection
  including host-EL0 SCTLR_EL2.TCSO0, load tag-check suppression while
  stores continue synchronous/async tag fault handling (including EL0
  TGE routing to EL2), and Arm64Example/MteStoreOnly.lean,
  FEAT_LS64 / LS64_V / LS64_ACCDATA single-copy atomic 64-byte
  LD64B/ST64B/ST64BV/ST64BV0 instructions with 8 consecutive-register
  transfer, SP base and 64-byte alignment encoding constraints, ST64BV
  status result, ST64BV0 low-word ACCDATA_EL1 substitution, ACCDATA_EL1
  MRS/MSR encodings with low-32-bit width and SCR_EL3.ADEn/EL1-EL2
  access traps plus FGT bit 50, SCR_EL3.EnAS0 and
  SCTLR_EL1/EL2.EnALS/EnASR/EnAS0, HCRX_EL2.EnALS/EnASR/EnAS0 enable
  checks routing to EL1/EL2/EL3 and OtherInstrTrap (EC=0x0A, ISS
  2/0/1), and Arm64Example/Ls64.lean,
  FEAT_GCS guarded control stack: GCSCRE0_EL1/GCSCR_EL1-3 and
  GCSPR_EL0-3 encodings and access rules (SCR_EL3.GCSEn, HCRX_EL2.GCSEn,
  HFGRTR_EL2/HFGWTR_EL2 nGCS_EL0/nGCS_EL1 bits 52/53, FGWTE3_EL3 bits
  5/6, EL0 GCSCRE0_EL1.nTR, VHE host-EL2 redirection), GCSB DSYNC,
  GCSSTR/GCSSTTR, GCSPUSHM/PUSHX, GCSPOPM/POPX/POPCX and GCSSS1/GCSSS2
  stack switching with exception/procedure records and 8-byte atomic
  stack caps, CheckGCSSTREnabled/PUSHMEn/HFGITR nGCSSTR/nGCSPUSHM/nGCSEPP
  traps, GCSFail EC=0x2D data-check/STR/EXLOCK syndromes, PSTATE.EXLOCK
  save/restore across exception entry and ERET, and Arm64Example/Gcs.lean;
  FEAT_GCS implicit linkage and EL12/NV2 routing: BL/BLR and
  BLRAA/BLRAAZ/BLRAB/BLRABZ push PC+4 procedure records when GCSPCREnabled,
  RET/RETAA/RETAB perform LoadCheckGCSRecord (RVCHKEN return-value check,
  PRET/PRETAA/PRETAB GCS Data Check ESRS with Rn=30/instruction Rn,
  branching to the recorded address and pointer increment by 8), CHKFEAT X16
  decoding/execution clearing bit 0 when GCSEnabled (0xD503251F),
  GCSCR_EL12/GCSPR_EL12 encodings and EL1 NVx=101 VNCR redirection to
  offsets 0x8D0/0x8C0, EL1 NVx xx1 trap-to-EL2 and no-NV undefined rules,
  EL2/E2H host and EL3 E2H=1 access to GCSCR_EL1/GCSPR_EL1, GCSCR_EL1/
  GCSPR_EL1 NV2 redirect at NVx=111, and Arm64Example/GcsImplicit.lean,
  FEAT_GCS MMU translation and Data Abort semantics: explicit GCS record/stack
  accesses (GCSPUSHM/POPM/PUSHX/POPX/POPCX/GCSSS1/GCSSS2, GCSSTR/GCSSTTR) and
  implicit BL/BLR/RET/PAuth linkage go through stage-1 translation with TLB
  caching and AccessType_GCS; GCS accesses always require 8-byte alignment and
  raise an Alignment fault (DFSC 0x21, WnR for stores), with the model extension
  descriptor bit [55] providing the direct-mode model GCS permission (with
  FEAT_S1PIE PIR/PIRE0 encoding 0x9 providing the architectural indirect
  read+GCS permission);
  multi-word records pre-translate all words so faults leave pointer/memory
  unchanged; guest stage-1 -> stage-2 GCS translation traps stage-2 Data Aborts
  to EL2 (VTTBR_EL2/VTCR_EL2, guest TLB) and models FEAT_THE AssuredOnly
  (VTCR_EL2 bit 34, stage-2 leaf bit 58, stage-1 assured marker bit 52) and
  VTCR_EL2.GCSH bit 40 privileged GCS enforcement, with
  Arm64Example/GcsMmu.lean,
  FEAT_S1PIE / FEAT_S1POE permission indirection and overlays: PIR_EL1/PIRE0_EL1/
  POR_EL1/POR_EL0, PIR_EL2/PIRE0_EL2/POR_EL2, PIR_EL3/POR_EL3 and EL12
  aliases, TCR2_EL1/TCR2_EL2 (PIE/E0POE/POE) and TCR_EL3 (PIE/POE) controls,
  SCR_EL3.PIEn/TCR2En, HCRX_EL2.TCR2En, CPACR_EL1.E0POE, HCR_EL2.TVM/TRVM
  (including EL0 POR_EL0 and EL1 S2POR_EL1),
  HFGRTR/HFGWTR bits 57-60 (nPIR_EL1/nPIRE0_EL1/nPOR_EL1/nPOR_EL0), FGWTE3_EL3
  PIR_EL3 bit 14, NV2 redirect offsets for PIR/PIRE0/TCR2_EL1, ID_AA64MMFR3_EL1
  S1PIE/S1POE/S2PIE/S2POE feature fields and Arm64Example/S1Pie.lean; stage-1 MMU applies
  descriptor indirect-permission indices ([54:53]::[51]::[6]) to PIR/PIRE0
  (including the 0x9 read+GCS encoding), permission overlays from
  POR_EL0/1/2/3 via descriptor[62:60], WXN/PAN interactions, overlay and
  reserved-encoding denial, and rechecks TLB hits against current PIR/PIRE0/POR
  state,
  FEAT_S2PIE / FEAT_S2POE stage-2 permission indirection and overlays:
  S2PIR_EL2 and S2POR_EL1 encodings/storage, VTCR_EL2.S2PIE bit 36 and S2POE
  bit 37, SCR_EL3.PIEn gating, HFGRTR/HFGWTR nS2POR_EL1 bit 61, S2PIR_EL2 NV2
  redirect offset 0x2B0, and Arm64Example/S2Pie.lean; stage-2 translation
  applies descriptor indirect-permission index descriptor[54:53]::[51]::[6]
  with S2PIR_EL2 (MRO, write-only, read-only, unprivileged/privileged execute,
  RW/RWX encodings), overlay from S2POR_EL1 via descriptor[62:59] with
  VTCR_EL2.S2POE, PIEn zero forcing, guest TLB rechecks, and GCS stage-2
  permission integration,
  FEAT_BTI / PSTATE.BTYPE branch target identification: BTI/BTI c/BTI j/BTI jc
  hint encodings, PSTATE.BTYPE and SPSR_ELx.BTYPE bits [11:10] save/restore,
  BTypeNext propagation for BR/BRAA (x16/x17 and source guarded-page rules),
  BLR/BLRAA (call type 2), RET/ERET, BTI hint target compatibility including
  implicit PACIASP/PACIBSP SCTLR_ELx.BT0/BT and BRK/HLT priority, stage-1
  descriptor GP bit [50] guarded-page detection through the EL1 MMU with
  TLB attrs, BranchTarget exceptions (EC=0x0D, ISS=btype) with EL0/EL1/EL2/EL3
  and TGE routing, and Arm64Example/Bti.lean,
  FEAT_PAN / FEAT_PAN3 / FEAT_UAO / FEAT_SSBS / FEAT_DIT PSTATE control
  instructions and accessors: PAN/UAO/DIT/SSBS system registers,
  FEAT_WFxT `WFET/WFIT` timed wait instructions with Xt timeout register,
  ready-timeout no-trap completion, EC=0x01 WFx trap ESR (CV/COND/TI/RN/RV)
  and EL0/EL1/EL2/EL3 TWI/TWE routing; and `MSR PAN/UAO/DIT/SSBS, #imm`
  and `MSR DAIFSet/DAIFClr/SPSel, #imm` with
  DAIF/SPSel PSTATE sync, SCTLR_EL1.UMA EL0 gating and EC=0x18 DAIF traps,
  EL0 undefined traps for PAN/UAO/SPSel accesses; CurrentEL/SP_EL0 modeled
  as EL1-only registers, PSTATE.SP=0 SP_EL0 accesses undefined, and EL0
  MRS/MSR DAIF gated by SCTLR_EL1.UMA with EC=0x18 traps,
  SPSR_ELx bits DIT[24]/UAO[23]/PAN[22]/SSBS[12] pack/unpack, exception
  entry clearing UAO, loading SSBS from SCTLR_ELx.DSSBS, setting PAN for
  EL1 or VHE host EL2 when SCTLR_ELx.SPAN=0, preserving DIT, and ERET
  restore; effective PAN/EPAN stage-1 permission checks on privileged
  data accesses including TLB-hit re-checks and NV1 disable; UAO-aware
  LDTR/STTR family encodings and MMU/pure execution (LDTR/LDTRB/LDTRH/
  LDTRSB/LDTRSH/LDTRSW and STTR/STTRB/STTRH), AArch64.IsUnprivAccessPriv
  with FEAT_UAO, and Arm64Example/PstatePriv.lean. FEAT_DIF is not
  present in the referenced 2025-06 Arm architecture pseudocode and
  register documentation and remains unmodeled,
  FEAT_NMI / PSTATE.ALLINT: ALLINT system register (S3_0_C4_C3_0),
  `MSR ALLINT, #imm` and `MSR ALLINT, Xt`, EL0 undefined traps,
  HCRX_EL2.TALLINT traps of EL1 ALLINT writes/imm=1 to EL2 with EC=0x18
  syndrome, SPSR_ELx.ALLINT bit [13] pack/unpack, exception-entry
  ALLINT = NOT SCTLR_ELx.SPINTMASK, PSTATE.SP=1 and ERET restore,
  SCTLR_ELx.NMI[61]/SPINTMASK[62] interrupt masking of physical and
  virtual IRQ/FIQ including superpriority-compatible ALLINT and SP masks,
  corrected EC=0x18 system-register trap ISS layout, and
  Arm64Example/Nmi.lean;
  GICv3 NMI superpriority: GICD_INMIR/GICR_INMIR0 Non-maskable property
  registers (INTIDs 0..63), GICD_TYPER.NMI capability bit, NMI selection
  ahead of priority-mask/running-priority filtering with acknowledge via
  ICC_NMIAR1_EL1 and special INTID 1022 from ICC_IAR1_EL1/ICC_HPPIR1_EL1,
  ISR_EL1 (S3_0_C12_C1_0) IS/FS/A/I/F reporting with virtual views at EL1,
  ICC_NMIAR1_EL1/ISR_EL1 encodings and EL0 or SCTLR_ELx.NMI=0 undefined
  access rules, superpriority IRQ/FIQ bypassing PSTATE.I/F when
  SCTLR_ELx.NMI=1 while ALLINT/SPINTMASK still mask all priorities,
  HCRX_EL2.VINMI/VFNMI forced virtual NMI delivery, ICH_LR_EL2.NMI bit [59]
  with list-register NMI acknowledge and guest ISR/NMIAR handling,
  LPI/vLPI NMI configuration-table bit[1] read/write and round-trip,
  Non-maskable LPI/vLPI selection (excluding them from normal maskable
  LPI/vLPI selection), acknowledge/EOI/ICC_DIR and ICC_RPR run-priority NMI
  bit for active NMI LPIs/vLPIs, ICC_NMIAR1_EL1 actual INTID versus
  ICC_IAR1_EL1/ICC_HPPIR1_EL1 special INTID 1022, guest vLPI NMI HPPIR,
  acknowledge and virtual IRQ superpriority delivery, and
  Arm64Example/NmiGic.lean. The GIC NMI model covers INTIDs 0..63 with
  INTID-ordered NMI selection plus priority-ordered Non-maskable LPIs and
  vLPIs,
  GIC security-state Group/DS and physical FIQ sources: GICD_CTLR
  EnableGrp0/EnableGrp1/DS bits [0]/[1]/[6], Group0 interrupts signaled as
  physical FIQ and Group1 as IRQ, GICD_CTLR.DS=1 treating every interrupt
  as Group1, priority-masked Group0 FIQ selection/acknowledge/EOI,
  ISR_EL1 F-status reporting, Group0 FIQ delivery with PSTATE.F masking,
  EL3 routing and NMI > FIQ > IRQ physical delivery precedence, and
  Arm64Example/NmiGic.lean; Secure/Non-secure GIC register banks and
  priority views: GICD_CTLR.EnableGrp1S bit[2], GICD_IGRPMODR at 0xD00
  (Group1S vs Group1NS assignment), GICD/GICR secure and non-secure
  read/write views (NS view exposes only Group1NS enable/pending/group/
  priority/INMIR/IROUTER state and hides secure enables and IGRPMODR,
  while NS writes preserve secure fields and INTIDs), independent
  secure/priorityMaskSecure and Non-secure priorityMask banks with
  ICC_PMR_EL1 system-register bank selection by security state,
  Group0/Group1S/Group1NS pending selection and secure acknowledge paths,
  physical Group 0 CPU interface system registers ICC_IAR0_EL1/EOIR0_EL1/
  HPPIR0_EL1/BPR0_EL1/IGRPEN0_EL1, physical active-priority banks
  ICC_AP0R0-3_EL1 / ICC_AP1R0-3_EL1 with 32-bit read/write storage,
  IGRPEN0 gating of Group 0 pending interrupts, physical SGI generation
  registers ICC_SGI0R_EL1 / ICC_SGI1R_EL1 / ICC_ASGI1R_EL1 with target-list,
  IRM/cpuMask broadcast, affinity match, SGI-ID extraction and Group0/Group1
  classification updates, and
  Arm64Example/GicSysReg.lean / GicGroup0.lean / GicSgiRegs.lean,
  GICv3 EL2/EL3 CPU-interface system registers ICC_SRE_EL2,
  ICC_SRE_EL3, ICC_CTLR_EL3 and ICC_IGRPEN1_EL3 with encodings,
  writable masks, MSR/MRS execution and EL0/EL1/EL2 access traps to
  EL2/EL3 (tested in Arm64Example/GicEl23.lean). Per-interrupt secure and non-secure
  priority banks are stored independently (`priorities` and
  `prioritiesSecure`), secure/NS GICD/GICR priority register accesses update
  their respective bank (NS writes masked to Group1NS INTIDs), pending
  selection and PMR filtering use the matching security priority bank, and
  secure acknowledge/EOI tracks a separate running-priority bank
  (`runningPrioritySecure`, `gicNumPriorityBanks = 2`),
  FEAT_D128 / VMSAv9-128 128-bit translation table descriptors:
  ID_AA64MMFR3_EL1.D128[35:32]/D128_2[39:36] feature fields, TCR2_EL1/
  TCR2_EL2.D128 bit[5] and DisCH0/DisCH1 bits[14:15], TCR_EL3.D128 bit[38],
  DisCH0 bit[43] and DS bit[32], with effective D128-dependent PIE/AIE RES1,
  PnCH/DS RES0 and DisCH gating in TCR2_EL1/EL2 and TCR_EL3,
  VTCR_EL2.D128 bit[38], SCR_EL3.D128En bit[47] and
  TTBR0_ELx.SKL model bits, 16-byte low/high descriptor fetch,
  descriptor[110:109] SKL table-skip/level advance and table-size alignment,
  level -2/-1 lookup geometry and long-descriptor FSC encodings, 4/16/64 KiB
  D128 page and block output-address mapping including OA[55:48], output
  address-size faults, descriptor[111] contiguous-bit group sizing with
  per-granule csize, RES0 levels and start-table/descriptor[112] DisCH
  suppression, forced PIE/S2PIE with 4-bit PI[118:115] and
  PO[124:121] indices and POR/S2POR 4-bit overlay indices, descriptor[113]
  guarded-page mapping, stage-1 EL1/EL2-VHE/EL3 TCR/TTBR selection,
  system-register controls and TLB invalidation, D128 stage-2 translation and
  combined guest stage-1/stage-2 walks with guest TLB rechecks; tests in
  Arm64Example/D128.lean,
  FEAT_LPA2 DS and 52-bit output addresses: TCR_EL1/VHE-TCR_EL2.DS bit[59],
  non-VHE TCR_EL2/VTCR_EL2/TCR_EL3.DS bit[32], D128/64 KiB RES0 and
  granule/regime gating, 4 KiB/16 KiB 52-bit OA assembly from
  descriptor[9:8]::descriptor[49:48] and TTBR[5:2], DS shareability from
  SH0, T0SZ minimum 12 and level -1/64-byte root alignment, stage-1 and
  stage-2 walks including hardware AF/dirty updates, EL1/EL2/EL3 stage-1
  TCR/TTBR selection, TLB high-PA caching, and VTCR_EL2 stage-2 AT
  integration; tests in Arm64Example/Lpa2.lean,
  asynchronous physical SError pending latch and delivery: MachineState
  `serrorPending` with `ISR_EL1.A` physical reporting, `injectAsyncSerror` /
  `servicePendingSerror` helpers, PSTATE.A masking, SCR_EL3.EA over
  HCR_EL2.AMO/TGE routing to EL1/EL2/EL3 with correct lower-EL exception
  vectors and ELR/ESR/SPSR state, instruction-boundary delivery after a
  normal step, SError priority ahead of a pending physical IRQ, and
  Arm64Example/AsyncSerror.lean,
  FEAT_HAF/FEAT_HAFDBS/FEAT_HAFT stage-2 hardware descriptor updates:
  VTCR_EL2.HA bit 21, HD bit 22 and HAFT bit 44 constants;
  `translateStage2AccessWithHwUpdate` walks 4K/16K/64K stage-2 tables,
  sets descriptor AF[10] on leaves (and on table descriptors when HAFT=1),
  applies direct-mode DBM-bit51/HD dirty write transitions under the model's
  descriptor[7] writable convention, applies S2PIE dirty-bit[7] updates and
  dirty permission faults, returns updated descriptor memory, and is wired
  into guest stage-1/stage-2 translation with descriptor writeback and TLB
  bypass while HA is enabled; tests in Arm64Example/Stage2Hafdbs.lean cover
  direct and S2PIE updates, guest STR descriptor writeback and stage-2
  permission faults,
  guest instruction fetch translation and Instruction Abort routing:
  configurable `VirtMachineState.guestFetchTranslate` (default false for
  legacy guest mappings), `State.fetchedInstr` / `State.instructionWord`
  translated-instruction override cleared after each `vstep`, stage-1
  execute-permission translation and active stage-2 fetch translation with
  stage-2 descriptor AF writeback, Instruction Abort ESR bases
  0x80000000 (lower EL, EC=0x20) and 0x84000000 (same EL, EC=0x21) with shared
  IFSC encodings, stage-1 aborts routed to EL1 with ELR_EL1/FAR_EL1 set to the
  virtual PC, stage-2 fetch faults trapping to EL2 with an Instruction Abort
  ESR and ELR_EL2/FAR_EL2 set to the virtual PC, and tests in
  Arm64Example/GuestFetch.lean,
  VMSAv9-128/FEAT_D128 stage-2 HAFDBS hardware descriptor updates:
  `translateStage2AccessD128WithHwUpdate` with VTCR_EL2.HA/HD/HAFT, leaf AF
  bit[10] and table-descriptor AF updates when HAFT=1, high-word preservation,
  forced-S2PIE dirty bit[7] setting on writes with HD=1, dirty Permission
  faults with HD=0, 128-bit guest-stage-2 descriptor writeback and D128 guest
  instruction fetch integration, and tests in Arm64Example/D128Hafdbs.lean,
  stage-1 FEAT_HAF/FEAT_HAFDBS/FEAT_HAFT hardware descriptor updates for
  64-bit and VMSAv9-128 tables: TCR_EL1 HA[39]/HD[40], VHE-host/non-VHE
  TCR_EL2 layouts, TCR_EL3 HA[21]/HD[22]/HAFT[42], TCR2_EL1/EL2 HAFT[11] with
  expanded TCR2 writable mask 0xC82E, `translateAccessWithConfigHwUpdate` and
  `translateAccessD128WithHwUpdate`, leaf AF[10] and table AF updates when
  HAFT=1, direct-mode DBM[51]/HD AP[2] clearing, S1PIE/D128 nDirty bit[7]
  clearing and dirty Permission faults with HD=0, descriptor writeback through
  stage-1 MMU loads/stores/SVE fault loads/GCS/MOPS/guest fetch and data
  translation with TLB bypass while HA is active, and tests in
  Arm64Example/Stage1Hafdbs.lean,
  SME2/SME2.1 multi-vector BFloat16 BFMAX/BFMIN/BFMAXNM/BFMINNM/BFSCALE
  (in-place Zdn groups) and BFMUL (distinct destination/first-source/
  second-source groups) with zzv/zzw and two/four-register groups,
  FP32-intermediate BF16 min/max/multiply rounding and signed-integer
  BFSCALE semantics, encode/decode and CheckStreamingSVEEnabled traps,
  SME2 multi-vector clamp FCLAMP/UCLAMP/SCLAMP/BFCLAMP over 2/4-register
  destination groups with single 5-bit Zn/Zm source vectors, destination
  lane as third operand, FP no-NaN/signed/unsigned/BFloat16 min(max(Zn,Zd),Zm)
  semantics, encode/decode and CheckStreamingSVEEnabled access traps,
  SME2 multi-vector S-element conversions FCVTZS/FCVTZU/SCVTF/UCVTF and
  rounding FRINTA/FRINTM/FRINTN/FRINTP over 2/4-register groups, plus
  widening unpack SUNPK/UUNPK from B/H/S to H/S/D multi-vector groups
  (low/high source-half splitting, signed/unsigned extension, reserved
  size/four-register bit checks), encode/decode and CheckStreamingSVEEnabled
  access traps,
  SME2 multi-vector ZIP/UZP over two/four destination registers with
  B/H/S/D and 128-bit elements, small-element low/high-half interleave and
  even/odd unzip, 128-bit element word-pair copy, encode/decode and
  CheckStreamingSVEEnabled access traps,
  SME2 ZA single-vector integer ADD/SUB over 2/4 selected ZA rows
  (zzv multiple-and-single vector, zzw multiple vectors, zw in-place
  array-plus-vector), W8-W11 vector-select plus 3-bit offset modulo
  VL-strided row count, 32/64-bit element wrap semantics, encode/decode
  and CheckStreamingSVEAndZAEnabled access traps (including ZA inactive),
  SME2 ZA single-vector dot products SDOT/UDOT (4-way 8-bit or 16-bit
  signed/unsigned dot accumulation into 32/64-bit ZA lanes) and BFDOT
  (two-way BFloat16 dot accumulation into 32-bit ZA lanes) in zzv/zzw
  forms over 2/4 selected ZA rows, W8-W11/off3 row selection, encode/decode
  and CheckStreamingSVEAndZAEnabled access traps,
  SME2/SME2.1 ZA single-vector FMLA/FMLS (F16/F32/F64) and BFMLA/BFMLS
  (single-rounded BFloat16 FMA with BFNeg source negation) in zzv/zzw
  forms over 2/4 selected ZA rows, W8-W11/off3 row selection, encode/decode
  and CheckStreamingSVEAndZAEnabled access traps,
  SME2/SME2.1 ZA single-vector floating-point FADD/FSUB (F32/F64) and
  BFADD (BFloat16) in zw form over 2/4 selected ZA rows with matching
  source Z register groups, W8-W11/off3 row selection, encode/decode and
  CheckStreamingSVEAndZAEnabled access traps,
  SME2 ZA widening 16-to-32-bit integer multiply-add/subtract SMLAL/UMLAL/
  SMLSL/UMLSL over one/two/four ZA double-vector groups in zzv form and
  two/four in zzw form, even-row alignment and off3/off2 vector-select
  encoding, signed/unsigned 16-bit products with 32-bit wrapping into ZA
  rows, encode/decode and CheckStreamingSVEAndZAEnabled access traps,
  SME2/SME2.1 ZA single-vector indexed FMLA/FMLS (F16/F32/F64) and
  BFMLA/BFMLS over 2/4 selected ZA rows, per-128-bit-segment element index
  selection from one Zm source, 3-bit split i3h/i3l F16 index, 2-bit F32
  index, 1-bit F64 index, encode/decode and CheckStreamingSVEAndZAEnabled
  access traps,
  SME2 ZA widening FP16-to-FP32 FMLAL/FMLSL over one/two/four ZA
  double-vector groups in zzv form and two/four in zzw form, even-row
  alignment and off3/off2 vector-select encoding, single-rounded
  FPMulAddH_ZA accumulation with FPNeg source negation, plus SME2 ZA
  single-vector FP16 2-way dot-product FDOT in zzv/zzw forms over 2/4
  selected ZA rows (fused pair product then FP32 add), encode/decode and
  CheckStreamingSVEAndZAEnabled access traps, SME2 ZA single-vector
  BFSUB over 2/4 selected rows in zw form (BFSub_ZA), SME2 ZA indexed
  widening FP16-to-FP32 FMLAL/FMLSL over 1/2/4 ZA double-vector groups
  with per-128-bit-segment indexed halfword selection and split 3-bit
  index fields, and indexed FP16 2-way dot-product FDOT over 2/4
  single-vector rows selecting one 32-bit halfword pair per 128-bit
  segment, SME2 ZA widening BFloat16-to-single BFMLAL/BFMLSL over
  1/2/4 ZA double-vector groups (zzv/zzw) and 3-bit indexed forms with
  even-row alignment, W8-W11/off3/off2 selection, BFMulAddH_ZA single
  rounding and BFMLSL source negation, encode/decode and
  CheckStreamingSVEAndZAEnabled access traps, SME2 ZA quad-vector-group
  widening SMLALL/UMLALL/SMLSLL/UMLSLL over
  1/2/4 groups in zzv form and 2/4 in zzw form (4/8/16 ZA rows), 8/16-bit
  to 32/64-bit widening with signed/unsigned 4-way multiply-add/subtract,
  4-row alignment and off2/o1 vector-select encoding, encode/decode and
  CheckStreamingSVEAndZAEnabled access traps, SME2 ZA indexed
  quad-vector-group widening SMLALL/UMLALL/SMLSLL/UMLSLL over 1/2/4 groups
  with per-128-bit-segment indexed byte/halfword selection from Zm,
  4-bit split index for 32-bit elements and 3-bit split index for 64-bit
  elements, 4-row alignment and off2/o1 vector-select encoding,
  encode/decode and CheckStreamingSVEAndZAEnabled access traps, SME2 ZA
  FP8 dot-product FDOT in 2-way FP8-to-FP16 and 4-way FP8-to-FP32 forms
  (zzv/zzw over 2/4 selected ZA rows), State.fpmr controlling FPMR.F8S1/
  F8S2 E5M2/E4M3 format decode, LSCALE/LSCALE2 scaling, OSM saturation and
  single-rounded FP8DotAddFP accumulation with NaN/Inf/zero handling,
  encode/decode and CheckStreamingSVEAndZAEnabled access traps, SME2 ZA
  indexed FP8 dot-product FDOT (2-way FP16 and 4-way FP32) with per-128-bit
  segment indexed source pair/group selection, plus FP8 FMLALL (zzv/zzw
  over 1/2/4 or 2/4 quad-vector groups and indexed zzv 1/2/4 forms)
  accumulating FPMR-selected FP8 byte products into FP32 ZA rows with
  4-row alignment and off2/o1 vector-select encoding, encode/decode and
  CheckStreamingSVEAndZAEnabled access traps, plus AdvSIMD FEAT_FP8DOT2/
  FP8DOT4 FDOT 2-way FP8-to-FP16 and 4-way FP8-to-FP32 vector and by-element
  forms with 64/128-bit Q arrangements, split H/L/M index and FPMR controls,
  AdvSIMD FEAT_F8F16MM/F8F32MM widening FP8-to-FP16/FP32 FMMLA with
  64/128-bit matrix segments and FPMR scaling, and AdvSIMD FEAT_FP8FMA
  AdvSIMD FEAT_FP8 F1CVTL/F1CVTL2/F2CVTL/F2CVTL2 and BF1CVTL/BF1CVTL2/
  BF2CVTL/BF2CVTL2 widening FP8-to-FP16/BF16 conversions, plus FCVTN/FCVTN2
  FP16-to-FP8 and FP32-to-FP8 narrowing conversions with FPMR F8S1/F8S2/
  F8D format, LSCALE/LSCALE2 and OSC controls, Q upper-half selection and
  FCVTN2 upper-destination preservation,
  AdvSIMD FEAT_FP8FMA FMLALLBB/BT/TB/TT vector and by-element forms selecting per-32-bit-container
  FP8 bytes (BB/BT/TB/TT sel 0-3) and indexed Vm byte 0-15 with
  FPMR-selected formats/scaling, single-rounded FP8 multiply-add into four
  FP32 destination lanes, CheckFPMREnabled/FP access traps, encode/decode and
  Arm64Example/Fp8Fmlall.lean, SME tile-slice LD1B/H/W/D/Q
  and ST1B/H/W/D/Q (scalar plus scalar) with W12-W15 slice index, immediate
  offset (implicit zero for 128-bit Q), register-scaled base address including
  16-byte moffs scaling for Q, ZA flow-dependent slices, 128-bit Q
  elements stored as consecutive ZA row word pairs, predicates with
  zeroing/address advancement and access traps, plus
  array-vector LDR/STR ZA with W12-W15 vector select, offset*VL byte
  addressing, SP base support, streaming SVL sizing and CheckSMEAndZAEnabled
  access traps, SME2 MOP4 integer quarter-tile outer products
  SMOP4A/SMOP4S/UMOP4A/UMOP4S for 32-bit 8-bit-source non-widening,
  32-bit 16-bit-source widening and 64-bit 16-bit-source forms, nreg/mreg
  1/2 source register selection (Zn even 0-14, Zm even 16-30), ZAda tile
  selection, signed/unsigned and accumulate/subtract semantics, SME2 MOP4
  mixed-sign integer outer products SUMOP4A/S (signed x unsigned) and
  USMOP4A/S (unsigned x signed) for 32-bit 8-bit-source and 64-bit
  16-bit-source tiles, encode/decode and CheckStreamingSVEAndZAEnabled
  access traps, SME2 sparse TMOP
  STMOPA/UTMOPA/SUTMOPA/USTMOPA 8-bit 4-way and 16-bit 2-way variants with
  control-vector Z20-Z23/Z28-Z31 segment indexing and sparse 2-in-4 selection,
  SME2 floating-point/BFloat16 sparse TMOP FTMOPA non-widening .H/.S
  (1-in-2 control selection and FPMulAdd_ZA fused accumulate), BFTMOPA .H,
  and widening 2-way FTMOPA/BFTMOPA (FP16/BF16 to FP32 FPDotAdd_ZA/BFDotAdd)
  with indexed control segments, encode/decode and
  CheckStreamingSVEAndZAEnabled access traps, SME2 floating-point/BFloat16
  MOP4 quarter-tile outer products FMOP4A/FMOP4S (.H/.S/.D non-widening and
  FP16-to-FP32 widening 2-way) and BFMOP4A/BFMOP4S (.H non-widening and
  BF16-to-FP32 widening 2-way), four-quadrant outprod register selection with
  nreg/mreg 1/2, Zn even 0-14, Zm even 16-30 and ZAda tile selection,
  signed accumulate/subtract semantics, encode/decode and
  CheckStreamingSVEAndZAEnabled access traps, SME2 FP8 MOP4 quarter-tile
  outer products FMOP4A widening 2-way FP8-to-FP16 and widening 4-way
  FP8-to-FP32 with FPMR-selected FP8 formats/scaling, encode/decode,
  CheckFPMREnabled undefined-instruction traps for SCTLR_EL1/EL2, HCRX_EL2
  and SCR_EL3.EnFPM as well as CheckStreamingSVEAndZAEnabled traps, FPMR
  system-register MRS/MSR (S3_3_C4_C4_2) with EL0/EL1/EL2/EL3 EnFPM
  SystemRegisterTrap routing, CPACR/CPTR FP access traps, reset value 0,
  writable field mask 0x3FFF7FC1FF and MSR-to-FP8 instruction integration,
  SME2 FP8 sparse TMOP FTMOPA widening 2-way FP8-to-FP16 and widening 4-way
  FP8-to-FP32 with indexed sparse control selection (Zn even 0-30, Zm 0-31,
  Z20-Z23/Z28-Z31 index 0-3), FPMR formats/scaling and
  CheckFPMREnabled/CheckStreamingSVEAndZAEnabled access traps, SME2 FP8
  predicated outer products FMOPA widening 2-way FP8-to-FP16 and widening
  4-way FP8-to-FP32 with Pn/Pm governing predicates, byte-level active
  predicate masks, ZAda tile selection, FPMR formats/scaling, encode/decode
  and CheckFPMREnabled/CheckStreamingSVEAndZAEnabled access traps, SME2 FP8
  vertical dot products FVDOT (2-way FP8-to-FP16), FVDOTB/FVDOTT (2-way
  FP8-to-FP32) and FVDOT (FP16-to-FP32) over 2/4 ZA vector rows with W8-W11
  selection, offsets, indexed 128-bit segment source pairs, FPDotAdd_ZA and
  FPMR controls, SME2 FP8 widening
  FMLAL (FP8 to FP16) multiple-and-single-vector (1/2/4 double-vector groups),
  multiple-vector (2/4), and indexed (1/2/4) forms with W8-W11 selection,
  even two-vector offsets, 128-bit segment byte indexing and FPMR controls,
  SVE2 FEAT_FP8FMA FMLALB/FMLALT FP8-to-FP16 vector and indexed forms
  with bottom/top container byte selection, 128-bit segment source byte
  indexing and FPMR controls, plus SVE2 FEAT_FP8FMA FMLALLBB/BT/TB/TT
  vector and indexed forms selecting one
  FP8 byte per 32-bit container from both source vectors, or one byte per
  container from Zn and an indexed byte from each 128-bit segment of Zm, with
  FPMR-selected formats/scaling, single-rounded FP8 multiply-add into FP32
  destination lanes, FPMR+SVE access checks, encode/decode and
  Arm64Example/SveFp8Fmlall.lean,
  SVE multi-vector FP8 narrowing conversions FCVT/BFCVT (FP16/BF16->FP8) and
  FCVT/FCVTN (FP32->FP8) with FPMR.F8D/NSCALE/OSC scaling and saturation,
  per-instruction non-streaming SVE classification (sveMiscNonStreaming?
  with CheckNonStreamingSVEEnabled FA64 streaming traps): FEXPA/COMPACT/FFR,
  vector ZIP/UZP/TRN, AES/SM4/RAX1, HISTCNT/HISTSEG/MATCH, bit-permute,
  BFSCALE/trig/FMMLA/BFMMLA/MMLA/PMULL, LDFF1/LDNF1/gathers/LD1RO, and
  width/addressing-mode-dependent LD1/ST1/EXTEND/LDNT1/STNT1/narrowing
  stores and scalar-offset prefetches, while LD1B/H, LD1R*, LD1RQ, LDNT1,
  ST1B/H and scalar prefetch remain streaming-compatible,
  LDFF1/LDNF1 system-level MMU/device-property fault model: per-lane stage-1
  translation with TLB caching, first-active LDFF1 translation/permission
  Data Abort routing with ELR/FAR/ESR, subsequent-lane and LDNF1 fault
  suppression with FFR clearing, MemSingleNF Device-memory suppression except
  for the first active LDFF1 element, Normal/Device page crossing, and
  EL0/EL1 permission fault tests,
  user-mode / pure State SMCR_EL1 and FA64 semantics: State.smcrEl1 tracks
  LEN/EZT0/FA64, State.effectiveStreamingVl caps streaming SVE VL by
  (LEN+1)*128, exec/step apply effective streaming VL and restore base VL,
  full-A64/NEON instructions fault in streaming mode when FA64=0 while scalar
  A64 remains allowed, and runner initializes SMCR_EL1.LEN from --vl with
  FA64/EZT0 enabled while preserving it across execve
- System architecture slices: generic timer (`Arm64/State/Timer.lean`), GICv3-style
  raise/ack/EIO model (`Arm64/State/Gic.lean`), EL2 HCR/VTTBR guest entry, trap-to-EL2,
  virtual IRQ world switch and stage-2 translation (`Arm64/State/El2.lean`)
- Interrupt integration (`Arm64/Exec/SystemStep.lean`): timer tick raises PPI 30 in the GIC,
  unmasked IRQs enter EL1 IRQ vectors, masked IRQs remain pending, `injectIrq`/`deliverPendingIrq`
- EL2 virtual machine (`Arm64/Exec/VirtStep.lean`): virtual GIC + virtual timer PPI 27
  with CNTHCTL_EL2.CNTVMASK suppression and single-tick virtual timer advancement,
  HCR_EL2.IMO/FMO/AMO + VI/VF/VSE forced virtual IRQ/FIQ/SError delivery to unmasked
  guests targeting EL1 (not EL2), MMU-aware guest execution,
  guest IRQ delivery
  and guest-to-EL2 IRQ traps, stage-1+stage-2 guest VA translation with a guest TLB,
  stage-1 permission faults into EL1, stage-2 faults/write-permission faults into EL2,
  virtual GIC list registers (pending/active/EOI), guest virtual CPU-interface
  ICC_IAR1_EL1/ICC_EOIR1_EL1 handling through vstep (pending list-register acknowledge,
  active-list/spurious INTID 1023 handling, guest EOI deactivating list-register active
  state), virtual GIC maintenance interrupt generation/trap to EL2 on guest EOI with
  ICH_HCR_EL2.En/UIE/LRENPIE/NPIE (cleared on entry), priority-mask filtering and
  priority-ordered pending IRQ selection (default priority 0x80, tie-break by IRQ number),
  GICv3 Group1/Group0 per-IRQ assignment (`group1` bitmap), `ICC_IGRPEN1_EL1` group
  enable gating with `group0Enabled`, distributor/redistributor enable gating for
  SPI vs SGI/PPI ranges, per-SPI target CPU routing (`spiTargets`/`currentCpu`, with
  GICD_IROUTER-style `setSpiTarget` and GICD_CTLR/GICR enable setters), memory-mapped
  GICD/GICR register read/write access (`GICD_CTLR`, `IGROUPR`, `ISENABLER/ICENABLER`,
  `ISPENDR/ICPENDR`, `IPRIORITYR`, `IROUTER`, `GICR_WAKER`, `GICR_IGROUPR0`,
  `GICR_ISENABLER0/ICENABLER0`, `GICR_ISPENDR0/ICPENDR0`, `GICR_IPRIORITYR0`),
  running priority tracking (`runningPriority`, idle 0xFF / default active 0x80),
  strict-priority preemption gating (`preemptibleIrq?`, nested active priority restore
  on EOI), and SGI target-list/broadcast routing (`sendSgi`, `cpuMask`), and guest
  MRS/MSR access to EL2
  HCR/VTTBR/VTCR/VBAR/ELR/SPSR/ESR/FAR/SP and CNTV_CTL/CVAL/CNTVCT/CNTFRQ virtual timer
  registers, GIC ICC_IAR1/EOIR1/PMR/SRE/IGRPEN1/BPR1/CTLR and physical
  Group 0 CPU interface ICC_IAR0/EOIR0/HPPIR0/IGRPEN0/BPR0, ICC_AP0R0-3/ICC_AP1R0-3,
  SGI generation ICC_SGI0R/SGI1R/ASGI1R system registers and
  TPIDR_EL0/TPIDR_EL1/TPIDRRO_EL0/CNTKCTL_EL1,
  plus vGIC identification/status and
  active-priority registers ICH_VTR_EL2 (16 list registers, 5 priority/preemption
  bits, 24-bit INTID space), ICH_MISR_EL2 latched EOI/LRENP/NP status,
  ICH_EISR_EL2 per-LR EOI bits, ICH_ELRSR_EL2 per-LR empty bits, and
  ICH_AP0R0-3_EL2 / ICH_AP1R0-3_EL2 active-priority banks with EL2-only access
  (`Arm64Example/VGic.lean`, `VirtMmu.lean`, `VirtStage2.lean`, `VirtSysModel.lean`,
  `GicSysReg.lean`, `GicGroup0.lean`, `GicSgiRegs.lean`, `VgicListRegs.lean`,
  `VgicSysRegs.lean`)
- MMU exception linkage (`Arm64/Exec/MemoryAccess.lean`): MMU-enabled loads/stores translate
  through TTBR0, translation faults enter EL1 synchronous vector with FAR/ESR/ELR updates,
  plus 4 KiB TLB lookup/fill (`mmuLoad64Cached`/`mmuStore64Cached`, `Arm64/State/Tlb.lean`)
- Exception injection helpers (`Arm64/Exec/Inject.lean`): IRQ/FIQ/SError vector injection
  and direct EL2 exception injection with tests (`Arm64Example/Tlb.lean`, `Inject.lean`)
- MMU-integrated execution (`Arm64/Exec/MmuStep.lean`): scalar LDR/STR 8/16/32/64-bit,
  signed loads, post/pre-index and register-offset instructions execute through stage-1
  translation and TLB; vector LDR/STR Q/D/S and LDP/STP X also translate through the MMU;
  translation faults enter the synchronous vector with FAR/ESR/ELR updates, MAIR byte
  classification catches device vs normal memory attributes
  (`Arm64Example/MmuExec.lean`, `MmuScalar.lean`, `MmuVector.lean`, `MmuPermission.lean`, `MmuAttr.lean`)
- System-register write helpers with TLB invalidation (`Arm64/Exec/SysReg.lean`):
  TTBR0/1, SCTLR, TCR, VBAR, TLBI VMALLE1 / VAE1 and remap tests (`Arm64Example/SysReg.lean`)
- MRS/MSR instruction execution (`Arm64/Exec/SysRegStep.lean`): TTBR0/1, SCTLR, TCR, MAIR,
  VBAR, ELR, SPSR, ESR, FAR and timer CNTPCT/CNTP_CVAL/CNTP_CTL with TLB invalidation tests
  (`Arm64Example/SysRegStep.lean`)
- Linux user model (`Arm64User/Linux/Syscall.lean`, `Arm64User/Machine/Process.lean`):
  `execve` stack/argv/envp setup and `ProcessTable.execve`, signal frame 32-byte memory layout,
  round-robin `Scheduler` with `stepCurrent` quantum rotation/exit recording,
  futex-blocked process/thread removal from the ready queue and wake re-enqueue
  (`futexWaitCurrent`/`futexWakeCurrent`), `clone` thread/process creation with tid
  memory updates, futex WAIT/WAKE and bitset wait queues, `gettid`
  (`Arm64User/Machine/Scheduler.lean`, `Arm64Example/UserThreads.lean`,
  `Arm64Example/SchedulerFutex.lean`), and
  AArch64 asm-generic syscall numbers, syscall argument decoding, errno encoding, and initial
  process brk/mmap/syscall state, wait4 child reaping with wait-status encoding and
  WNOHANG/ECHILD handling, parent tracking for fork/clone child processes,
  thread-group exit semantics where exit marks main-thread exit and
  exit_group terminates all threads before the process becomes a zombie,
  blocking wait4 wait queues completed by child/thread-group exit, WNOHANG
  nonblocking polling, ECHILD, negative-pid process-group waits and pid-0
  same-group waits, broadcast kill(-pgid) to all processes in a group,
  and unblocked-signal EINTR interruption with SA_RESTART waiter preservation
  and masked-signal deferral; Linux ABI extras `getgid`/`getegid`, `set_tid_address`
  (returning tid and clearing the registered address on thread exit), deterministic
  `getrandom` with GRND flag validation, and `readv`/`writev` iovec validation
  (`IOV_MAX`, length overflow, scatter/gather IO in `arm64-run`); `waitid` with
  `P_ALL`/`P_PID`/`P_PGID` selection, `WEXITED`/`WNOHANG`/`WNOWAIT`, blocking child-exit
  wakeups, `EINTR`/`SA_RESTART`, `SIGCHLD`/`CLD_EXITED` 128-byte `siginfo_t` layout and
  rusage zeroing, tested in `Arm64Example/UserWaitid.lean`; `set_robust_list`/
  `get_robust_list` robust-list head/length registration and `rseq` register/unregister
  with length/alignment/flag validation and EBUSY handling, tested in
  `Arm64Example/UserRseq.lean`; `membarrier(283)` command query mask,
  global/expedited barriers, registration bitmask persistence and
  GET_REGISTRATIONS, private expedited EPERM checks, flags validation and
  execve registration reset, tested in `Arm64Example/UserMembarrier.lean`;
  `prlimit64` resource limits with deterministic
  RLIMIT_NOFILE/RLIMIT_STACK/unlimited defaults, get/set 16-byte `rlimit64`
  structs, `cur <= max` validation and cross-process target limits with caller
  buffers, tested in `Arm64Example/UserPrlimit.lean`; per-process file-descriptor
  tables with stdin/stdout/stderr, `pipe2`/`read`/`write`/`writev`/`readv`,
  `close`, `dup`/`dup3`, pipe EOF/EPIPE/EMFILE and shared pipe state across fork,
  tested in `Arm64Example/UserFdPipe.lean`; regular-file descriptors via
  `openat` (`O_RDONLY`/`O_WRONLY`/`O_RDWR`, `O_CREAT`, `O_TRUNC`, `O_CLOEXEC`),
  `read`/`write`, `lseek` (`SEEK_SET`/`SEEK_CUR`/`SEEK_END`, `ESPIPE`),
  `fstatat` Linux `struct stat` metadata, and file-backed `mmap` snapshot loading
  with access/offset validation, `MAP_SHARED` writeback/coherence on mapped
  memory modification/munmap and non-writeback `MAP_PRIVATE` mappings, tested
  in `Arm64Example/UserFileMap.lean`; `msync(227)` page-alignment and
  unsupported/conflicting flag validation, partial shared mapping writeback
  and private-mapping non-writeback, tested in `Arm64Example/UserMsync.lean`;
  `madvise(233)` page-alignment, advice-range and bounded-length validation,
  `MADV_DONTNEED`/`MADV_DONTNEED_LOCKED` page zeroing with adjacent-page and
  canary preservation, and non-destructive advice acceptance, tested in
  `Arm64Example/UserMadvise.lean`;
  `mlock(228)`/`munlock(229)`/`mlockall(230)`/`munlockall(231)`/
  `mlock2(284)` resident-memory semantics with `MLOCK_ONFAULT`, `MCL_CURRENT`/
  `MCL_FUTURE`/`MCL_ONFAULT` flag validation and `EINVAL`/`ESRCH` paths,
  tested in `Arm64Example/UserMlock.lean`;
  directory/path syscalls `mkdirat`,
  `unlinkat`, `symlinkat`, `readlinkat`, `getdents64` (linux_dirent64
  `d_type`/`d_reclen` encoding, directory offsets), directory/symlink
  `fstatat` metadata, `openat(O_DIRECTORY)` and symlink-follow semantics,
  tested in `Arm64Example/UserDir.lean`; `renameat`/`renameat2` file
  overwrite, directory subtree moves with open-file path updates, symlink
  moves, `RENAME_NOREPLACE`/`RENAME_EXCHANGE`, type/emptiness checks and flag
  validation, tested in `Arm64Example/UserRename.lean`; `umask` save/mask
  semantics, `times`/`getrusage` virtual-time accounting and `sysinfo` uptime/
  memory/process reporting, tested in `Arm64Example/UserResource.lean`;
  full 390-byte Linux `new_utsname` population by `uname` (six NUL-padded
  65-byte fields with deterministic Linux/aarch64 identity strings, NULL
  `EFAULT` and zero padding), plus dynamic `sethostname(161)`/
  `setdomainname(162)` root-only updates observed through `uname`, 64-byte
  length limits and null-pointer/non-root `EFAULT`/`EPERM` validation, tested
  in `Arm64Example/UserUname.lean` and `Arm64Example/UserUtsname.lean`;
  per-process CPU affinity state with `sched_setaffinity`/`sched_getaffinity`
  (raw 8-byte cpumask return, length/alignment validation, caller-memory mask
  transfers, fork inheritance), `sched_yield`, and `getcpu` reporting
  deterministic CPU/node 0 with NULL-pointer tolerance, tested in
  `Arm64Example/UserAffinity.lean`;
  `prctl(167)` options `PR_SET/GET_NAME` (16-byte NUL-padded task command
  with 15-byte truncation and NULL `EFAULT`), `PR_SET/GET_PDEATHSIG`
  (signal-range validation and int output), `PR_SET/GET_DUMPABLE` (0/1
  validation), and `PR_SET/GET_NO_NEW_PRIVS` (one-way enable and value
  validation), tested in `Arm64Example/UserPrctl.lean`;
  scheduler/priority syscalls `getpriority`/`setpriority` (raw `20 - nice`
  return, signed 32-bit nice clamping to `[-20,19]`, `PRIO_PROCESS`/`PRIO_PGRP`/
  `PRIO_USER` selection, root and unprivileged permission checks),
  `sched_getparam`/`sched_setparam`, `sched_getscheduler`/`sched_setscheduler`
  (`SCHED_OTHER`/`FIFO`/`RR`/`BATCH`/`IDLE` policy and priority validation),
  `sched_get_priority_max`/`min`, and `sched_rr_get_interval` (0 for non-RR,
  100 ms for RR timespec), tested in `Arm64Example/UserSchedPriority.lean`;
  `sched_setattr(274)`/`sched_getattr(275)` with 56-byte `sched_attr`,
  size/flag/policy/priority validation, nice clamping, getattr size trimming
  (48/56/64), root and unprivileged permission checks, tested in
  `Arm64Example/UserSchedAttr.lean`;
  `close_range(436)` with inclusive `u32`-truncated fd ranges, range closing,
  `CLOSE_RANGE_CLOEXEC` marking, `CLOSE_RANGE_UNSHARE` acceptance, upper-bit
  truncation and `EINVAL` validation, tested in `Arm64Example/UserCloseRange.lean`;
  `statfs(43)`/`fstatfs(44)` 120-byte AArch64 `struct statfs` population with
  deterministic filesystem values, zeroed fsid/spare fields, symlink-following
  path validation, NULL `EFAULT`, empty/missing `ENOENT`, invalid-fd `EBADF`
  and canary protection, tested in `Arm64Example/UserStatfs.lean`;
  `memfd_create(279)` anonymous in-memory file descriptors with
  `MFD_CLOEXEC`/`MFD_ALLOW_SEALING`, unique internal paths, 249-byte name
  validation, read/write/lseek/ftruncate/fstat integration,
  `F_ADD_SEALS`/`F_GET_SEALS` sealing with implicit `F_SEAL_SEAL` on
  non-sealable memfds, invalid-bit/non-memfd validation and grow/shrink/write
  enforcement across write/pwrite/pwritev/ftruncate, and `EFAULT`/`EINVAL`
  errors, tested in `Arm64Example/UserMemfd.lean` and
  `Arm64Example/UserMemfdSeals.lean`;
  `fchmodat2(452)` with `AT_SYMLINK_NOFOLLOW` returning `EOPNOTSUPP` on
  symlinks, `AT_EMPTY_PATH` on open descriptors, dirfd-relative path
  resolution, permission-mask mode truncation and ownership `EPERM`,
  tested in `Arm64Example/UserFchmodat2.lean`;
  `fchown(55)`/`fchownat(54)` per-path uid/gid ownership storage with
  stat/statx reporting, `-1` sentinel partial updates, symlink
  nofollow/follow, `AT_EMPTY_PATH`, dirfd-relative resolution, rename
  remapping and DAC owner/group/CAP_CHOWN checks, tested in
  `Arm64Example/UserChown.lean`;
  `fallocate(47)` mode-0 allocation/extension, `FALLOC_FL_KEEP_SIZE`,
  `FALLOC_FL_PUNCH_HOLE` and `FALLOC_FL_ZERO_RANGE` content transformations,
  writable-fd validation and unsupported-mode/range `EOPNOTSUPP`/`EINVAL`/
  `ENOMEM` errors, tested in `Arm64Example/UserFallocate.lean`;
  `openat2(437)` 24-byte `struct open_how` validation, `E2BIG`/`EFAULT`/
  `EINVAL`/`EXDEV`/`ELOOP`/`EBADF`/`ENOTDIR` errors, `RESOLVE_NO_SYMLINKS`,
  `RESOLVE_BENEATH`, `RESOLVE_IN_ROOT` and dirfd-relative opens/creation,
  tested in `Arm64Example/UserOpenat2.lean`;
  per-process real/effective/saved/filesystem UID/GID credentials,
  `setresuid`/`getresuid`/`setreuid`/`setresgid`/`getresgid`/`setregid`,
  `setuid`/`setgid`/`setfsuid`/`setfsgid`, privilege checks and supplementary
  `getgroups`/`setgroups`, tested in `Arm64Example/UserCred.lean`;
  process metadata core `ioprio_set(30)`/`ioprio_get(31)` class/level/which
  validation, process/pgrp/user matching and priority selection,
  `capget(90)`/`capset(91)` version1/2/3 word formats, bit-range/subset
  permission checks and capability-set updates, and `personality(92)`
  query/set/flag validation, tested in `Arm64Example/UserProcessMeta.lean`;
  time64 syscall aliases `clock_gettime64(403)`/`clock_settime64(404)`/
  `clock_getres_time64(406)`/`clock_nanosleep_time64(407)`/
  `timer_gettime64(408)`/`timer_settime64(409)`/
  `timerfd_gettime64(410)`/`timerfd_settime64(411)`/
  `pselect6_time64(413)`/`ppoll_time64(414)`/`recvmmsg_time64(417)`/
  `rt_sigtimedwait_time64(421)`/`futex_time64(422)`/
  `sched_rr_get_interval_time64(423)` decoding to the existing AArch64
  64-bit-time handlers, tested in `Arm64Example/UserTime64.lean`;
  process-control core `unshare(97)` namespace-mask validation/update,
  `pkey_alloc(289)`/`pkey_free(290)` allocation tracking and
  `pkey_mprotect(288)` range/prot/pkey validation, `seccomp(277)`
  strict/filter mode and no-new-privs checks, `reboot(142)` magic/command/CAD
  state validation, `swapon(224)`/`swapoff(225)` swap-file flags/state and
  privileges, and `vhangup(58)` privilege check, tested in
  `Arm64Example/UserProcessControl.lean`;
  filesystem/misc core `mknodat(33)` file-type/mode/entry creation,
  `linkat(37)` hard-link content/metadata copy and validation,
  `utimensat(88)`/`utimensat_time64(412)` atime/mtime/UTIME_NOW/UTIME_OMIT
  state updates, `acct(89)` path set/clear, `remap_file_pages(234)`
  range/prot/flag validation, `migrate_pages(238)` node-mask validation and
  per-process migration metadata, plus `nfsservctl(42)` and
  `arch_specific_syscall(244)` `ENOSYS` placeholders, tested in
  `Arm64Example/UserFsMisc.lean`;
  legacy AIO core `io_setup(0)` context allocation/pointer initialization,
  `io_destroy(1)`, `io_submit(2)` iocb opcode/flag/buffer validation and
  completion-event enqueue, `io_cancel(3)` event removal/result copy,
  `io_getevents(4)`/`io_pgetevents(292)`/`io_pgetevents_time64(416)`
  min/nr/timeout validation and user event writes, tested in
  `Arm64Example/UserAio.lean`;
  miscellaneous core `lookup_dcookie(18)` privilege/pointer/cookie errors,
  legacy `mount(40)`/`umount2(39)` mount attachment/remount/removal and flag
  validation, `restart_syscall(128)` `EINTR` non-restart behavior,
  `clock_adjtime(266)`/`clock_adjtime64(405)` timex mode/offset/status
  validation and state updates, and `kcmp(272)` file/vm comparison,
  permission and error paths, tested in `Arm64Example/UserMisc2.lean`;
  key management `add_key(217)` creation/payload update and validation,
  `request_key(218)` lookup/ENOKEY, `keyctl(219)` update/revoke/read with
  buffer sizing/link/unlink/clear/unknown-op handling, file handles
  `name_to_handle_at(264)` overflow probe/size/mount-id/handle allocation and
  `open_by_handle_at(265)` fd allocation/stale/bad-mount/EFAULT paths, plus
  `adjtimex(171)` query/set alias behavior, tested in
  `Arm64Example/UserKeysHandles.lean`;
  administrative core `chroot(51)`/`pivot_root(41)` root directory state and
  validation, `setns(268)` namespace-fd/flag checks, `ptrace(117)`
  TRACEME/PEEK/POKE/ATTACH/DETACH/CONT/KILL and tracee state, `syslog(116)`
  buffer-size/unread/read/read-clear/clear/console-level actions,
  `quotactl(60)` quota on/off/set/get and command validation,
  `kexec_load(104)`/`kexec_file_load(294)` image flags/segments/fd checks,
  `init_module(105)`/`finit_module(313)`/`delete_module(106)` module load and
  removal state, and `move_pages(239)` node/status writes and validation,
  tested in `Arm64Example/UserAdmin.lean`;
  SysV IPC core `msgget(186)`/`msgctl(187)`/`msgrcv(188)`/`msgsnd(189)`
  queue create/control/stat/send/type-select/truncate/capacity,
  `semget(190)`/`semctl(191)`/`semtimedop(192)`/`semop(193)` plus
  `semtimedop_time64(420)` set create/value/all operations/atomic semop,
  and `shmget(194)`/`shmctl(195)`/`shmat(196)`/`shmdt(197)` segment
  create/control/attach/detach state, tested in
  `Arm64Example/UserSysvIpc.lean`;
  FD/descriptor core `mq_open(180)`/`mq_unlink(181)`/`mq_timedsend(182)`/
  `mq_timedreceive(183)`/`mq_notify(184)`/`mq_getsetattr(185)` and
  `mq_timedsend_time64(418)`/`mq_timedreceive_time64(419)`, `fanotify_init(262)`/
  `fanotify_mark(263)`, `userfaultfd(282)`, `bpf(280)` map create/update/
  lookup/delete/getnext/freeze and prog load, and `perf_event_open(241)`
  validation/descriptor allocation, tested in
  `Arm64Example/UserStep3.lean`;
  Linux shebang parsing
  (256-byte line,
  optional argument trimming, interpreter token), argv rewriting, recursive
  path-based `execvePath` with `ELOOP`/`ENOENT`/`ENOEXEC` and argv/envp stack
  setup, tested in `Arm64Example/UserShebang.lean`; `clone3(435)` `clone_args`
  size/pointer/flag/exit-signal/stack validation, thread and process cloning
  with stack top/TLS/TID writes, plus `execveat(281)` flags/dirfd/relative/
  `AT_EMPTY_PATH`/`AT_SYMLINK_NOFOLLOW` path resolution and execution,
  tested in `Arm64Example/UserClone3Execveat.lean`; `pidfd_open(434)`/
  `pidfd_send_signal(424)`/`pidfd_getfd(438)` pidfd target validation,
  CLOEXEC allocation, pending signal recording, target fd duplication and
  EBADF/EINVAL/ESRCH errors, tested in `Arm64Example/UserPidfd.lean`;
  `copy_file_range(285)` file-to-file copy with implicit/explicit input and
  output offset updates, source-EOF truncation, destination overwrite and
  extension, zero-length behavior, and flags/access-mode/negative-offset/
  EBADF/EINVAL validation, tested in `Arm64Example/UserCopyFileRange.lean`;
  `process_vm_readv(270)`/`process_vm_writev(271)` local/remote iovec
  gather/scatter, min-length truncation, self and cross-process memory
  transfer, flags/target/iov-count errors, tested in
  `Arm64Example/UserProcessVm.lean`; `flock(32)` shared/exclusive open-file
  description locks, nonblocking conflict `EAGAIN`, dup conversion/unlock
  ownership, shared/shared coexistence and operation/fd validation, tested in
  `Arm64Example/UserFlock.lean`; `memfd_secret(447)` anonymous secret file
  descriptor creation, flags validation, read/write/rewind/ftruncate/pread,
  non-CLOEXEC flag and sealing `fcntl` rejection, tested in
  `Arm64Example/UserMemfdSecret.lean`; `mincore(232)` page-aligned address
  and zero-length validation, ceiling page count, resident vector byte
  writes/overwrite and `EINVAL`/`EFAULT`/`ENOMEM` errors, tested in
  `Arm64Example/UserMincore.lean`; `mremap(216)` in-place shrink/same-size
  behavior, moving grow with zero extension, `MREMAP_FIXED`,
  `MREMAP_DONTUNMAP` old-range zeroing and address/size/flag validation,
  tested in `Arm64Example/UserMremap.lean`; `process_madvise(440)` pidfd
  target validation, caller-memory iovec parsing, remote/self `MADV_DONTNEED`
  zeroing, non-destructive `MADV_COLD`/other supported advice,
  flags/advice/pidfd/iov-range errors including total-length `ENOMEM`, tested
  in `Arm64Example/UserProcessMadvise.lean`; `getrlimit(163)`/`setrlimit(164)`
  default and updated `rlimit64` read/write, resource validation, NULL-pointer
  `EFAULT` and `cur > max` `EINVAL`, tested in
  `Arm64Example/UserRlimit.lean`; `futex_waitv(449)` waiter-array
  validation, 32-bit value mismatch `EAGAIN`, zero-timeout `ETIMEDOUT`,
  private futex2 flags, waiter enqueue and `futex` wake, clockid/nr/flags/
  reserved/NULL/timeout errors, tested in `Arm64Example/UserFutexWaitv.lean`;
  futex2 `futex_wake(454)` waiter-address wake counts and flags validation,
  `futex_wait(455)` size/mask/clock/timeout/value-match validation and waiter
  enqueue, `futex_requeue(456)` two-waiter-descriptor validation with wake and
  destination migration, tested in `Arm64Example/UserFutex2.lean`;
  io_uring core `io_uring_setup(425)` entries/params/flag/CQ-size validation,
  ring fd creation and params writeback, `io_uring_enter(426)` submission
  accounting and flag/sig/limit/fd validation, `io_uring_register(427)`
  buffer/file/eventfd registration and unregistration, tested in
  `Arm64Example/UserIoUring.lean`;
  new mount API core `open_tree(428)` path/mount fd creation with clone/cloexec
  flags, `move_mount(429)` fd/path mount attachment with empty-path handling,
  `fsopen(430)`/`fsconfig(431)` filesystem context options, set-fd and
  create/reconfigure commands, `fsmount(432)` mount fd creation with mount
  attribute validation, `fspick(433)` existing-mount context picking and
  `mount_setattr(442)` attr_set/attr_clr/propagation validation and updates,
  tested in `Arm64Example/UserMountApi.lean`;
  `statmount(457)` mnt_id_req validation, fixed statmount fields, request-mask
  filtered fs_type/mnt_root/mnt_point strings and size/buffer limit checks,
  `listmount(458)` mount-id listing, reverse ordering, last-id pagination,
  count limit and error paths, tested in `Arm64Example/UserStatmount.lean`;
  LSM user API core `lsm_list_modules(461)` module-ID enumeration and size
  query, `lsm_get_self_attr(459)` capability/landlock context output, single
  flag and buffer-size query/limits, `lsm_set_self_attr(460)` lsm_ctx
  validation and per-process last-set attribute metadata, tested in
  `Arm64Example/UserLsm.lean`;
  memory-management extras `process_mrelease(448)` pidfd target-exit and
  release metadata, `set_mempolicy_home_node(450)` range/node validation and
  policy metadata update, `cachestat(451)` range validation and cached-page
  accounting/output fields, `map_shadow_stack(453)` aligned allocation/hint
  and flags/overflow validation, tested in
  `Arm64Example/UserMemoryExtras.lean`;
  memory-policy core `set_mempolicy(237)` mode/mode-flags/nodemask/maxnode
  validation and policy update, `get_mempolicy(236)` mode/nodemask output and
  maxnode truncation, `mbind(235)` range/flag/mode/nodemask validation and
  range-policy state update, tested in `Arm64Example/UserMempolicy.lean`;
  Landlock core `landlock_create_ruleset(444)` version/errata/attr validation
  and ruleset fd creation, `landlock_add_rule(445)` path_beneath
  access/subset/parent-fd rules, `landlock_restrict_self(446)`
  no_new_privs requirement and domain tracking, tested in
  `Arm64Example/UserLandlock.lean`;
  `fcntl` (`F_DUPFD`,
  `F_DUPFD_CLOEXEC`, `F_GETFD`/`F_SETFD`, `F_GETFL`/`F_SETFL` with `O_APPEND`
  and `O_NONBLOCK`), `truncate`/`ftruncate`, `fsync`/`fdatasync`,
  `pread64(67)`/`pwrite64(68)` and `preadv(69)`/`pwritev(70)` offset-preserving
  iovec gather/scatter file I/O with zero-filled extension, iovec bounds and
  access-mode/negative-offset checks and `ESPIPE` on non-files with
  append-write/truncate/read-only/error semantics, `ioctl(29)` FIONREAD
  available-byte queries for files/pipes/sockets, FIOCLEX/FIONCLEX close-on-exec
  updates, FIONBIO nonblocking toggling and EFAULT/EBADF/ENOTTY validation,
  tested in `Arm64Example/UserFileMeta.lean`, `Arm64Example/UserPreadWrite.lean`,
  `Arm64Example/UserPreadvWritev.lean` and `Arm64Example/UserIoctl.lean`;
  `preadv2(286)`/`pwritev2(287)` with `RWF_HIPRI`/`RWF_DSYNC`/`RWF_SYNC`/
  `RWF_NOWAIT`/`RWF_APPEND` validation, explicit vs `-1` current-offset
  positioning and offset advancement, positioned I/O offset invariance,
  multi-segment scatter operations and unknown-flag `EOPNOTSUPP`, tested in
  `Arm64Example/UserPreadv2.lean`;
  `readahead(213)`/`fadvise64(223)`/`sync_file_range(84)` advisory file I/O
  validation across regular-file access modes, advice/flags masks, signed
  offset/length checks and non-seekable descriptor errors, tested in
  `Arm64Example/UserFileAdvice.lean`; `sendfile(71)` file-to-file and
  file-to-socket copying with implicit/explicit offset updates and access-mode
  validation, plus `sync(81)`/`syncfs(267)`, tested in
  `Arm64Example/UserSendfile.lean`; `vmsplice(75)`/`splice(76)`/`tee(77)`
  pipe/file transfer semantics with user iovec scatter/gather, source/output
  offset-pointer updates, flags/access-mode/dir validation, `ESPIPE`/`EAGAIN`/
  `EPIPE`/EOF handling and file seal checks, tested in
  `Arm64Example/UserSplice.lean`; `inotify_init1(26)`/`inotify_add_watch(27)`/
  `inotify_rm_watch(28)` watch masks/validation, 16-byte header + aligned name
  event packing and read consumption, create/modify/close-write/attrib/move/
  delete directory events, direct file-watch modify/attrib/delete-self/ignored
  lifecycle, `IN_IGNORED`, nonblocking `EAGAIN` and too-small-buffer `EINVAL`,
  tested in `Arm64Example/UserInotify.lean`; extended attributes
  `setxattr`/`lsetxattr`/`fsetxattr`, `getxattr`/`lgetxattr`/`fgetxattr`,
  `listxattr`/`llistxattr`/`flistxattr` and
  `removexattr`/`lremovexattr`/`fremovexattr` with size-query semantics,
  `XATTR_CREATE`/`XATTR_REPLACE`, `ERANGE`/`ENODATA`/`EFAULT`/`EBADF`
  validation, rename persistence and unlink cleanup, tested in
  `Arm64Example/UserXattr.lean`;
  `eventfd2` counters/semaphore/nonblocking,
  `epoll_create1`/`epoll_ctl`/`epoll_pwait` interest registration and readiness,
  `epoll_pwait2(441)` timespec timeout validation (`EINVAL` on bad nsec),
  nanosecond virtual-time advancement, timerfd readiness and `EFAULT`/`EBADF`
  validation, tested in `Arm64Example/UserEpollPwait2.lean`, and `statx`
  256-byte metadata (regular/dir/symlink/no-follow), tested in
  `Arm64Example/UserEpoll.lean`; stream sockets `socket`/`socketpair`/`bind`/
  `listen`/`connect`/`accept`/`accept4`/`getsockname`/`getpeername`/`setsockopt`/
  `getsockopt`/`shutdown`, `sendto(206)`/`recvfrom(207)` with AF_UNIX
  socketpair transfers, zero-length/queued-data behavior, AF_INET loopback
  source-address reporting (`sockaddr_in`), `sendmsg(211)`/`recvmsg(212)`
  56-byte `struct msghdr` and iovec gather/scatter, zero-iovec send,
  source-name length output and `msghdr` flags/controllen updates,
  `sendmmsg(269)`/`recvmmsg(243)` 64-byte `mmsghdr` vectors with `msg_len`
  writes, multi-message gather/scatter, partial-prefix error returns,
  timeout/zero-vlen validation, `EFAULT`/`ENOTCONN`/`EBADF`/`EPIPE` paths,
  loopback `sockaddr_in` parsing, socket queues and peer EOF/EPIPE behavior,
  tested in `Arm64Example/UserSendRecv.lean`, `Arm64Example/UserSendMsg.lean`,
  `Arm64Example/UserSocket.lean` and `Arm64Example/UserMmsg.lean`;
  `signalfd4` open/update mask, 128-byte `signalfd_siginfo` reads consuming
  pending signals, SIGKILL/SIGSTOP mask rejection, fcntl flags and epoll
  readiness, tested in `Arm64Example/UserSignalfd.lean`; `timerfd_create`/
  `timerfd_settime`/`timerfd_gettime` with absolute/relative/periodic timers,
  deterministic virtual-time advancement on `epoll_pwait` timeouts and blocking
  reads, expiration counter reads, fcntl flags and epoll readiness, tested in
  `Arm64Example/UserTimerfd.lean`; coherent `clock_gettime`/`clock_getres`/
  `clock_nanosleep` virtual-time semantics with a realtime epoch base shared
  with timerfd's realtime/monotonic/boottime clock domains, relative/absolute
  sleeps and past-deadline handling, tested in `Arm64Example/UserClock.lean`;
  `gettimeofday(169)` deterministic realtime `timeval` microseconds, obsolete
  timezone zeroing and NULL tv/tz pointer handling, tested in
  `Arm64Example/UserGettimeofday.lean`; root-only `clock_settime(112)`/
  `settimeofday(170)` realtime base updates propagating to clock_gettime,
  gettimeofday, timers and virtual-time advances, timespec/timeval validation
  and non-root `EPERM`, tested in `Arm64Example/UserClockSet.lean`;
  `ppoll` and `pselect6` multiplexing with pipe/timerfd/eventfd/file/socket
  readiness, `POLLNVAL`/negative-fd handling, 1024-bit `fd_set` bitmaps,
  validation and timeout-driven virtual-time advancement, tested in
  `Arm64Example/UserPollSelect.lean`; `nanosleep` plus `getitimer`/`setitimer`
  for `ITIMER_REAL`/`ITIMER_VIRTUAL`/`ITIMER_PROF` (timeval/itimerval layout,
  relative/periodic expiry, old-value reporting, disarm and signal raising
  integrated with virtual time advances from nanosleep, epoll/ppoll/pselect,
  clock_nanosleep and timerfd reads), tested in `Arm64Example/UserItimer.lean`;
  POSIX timers `timer_create(107)`/`timer_settime(110)`/`timer_gettime(108)`/
  `timer_getoverrun(109)`/`timer_delete(111)` with 64-byte `sigevent`
  parsing, timer-id allocation, relative/absolute/periodic virtual-time expiry,
  `SIGEV_NONE`/signal pending delivery, overrun accounting and validation,
  tested in `Arm64Example/UserPosixTimers.lean`;
  `rt_sigpending` blocked-pending queries and `rt_sigtimedwait` immediate/
  filtered consumption, timeout-zero `EAGAIN`, bounded timed waits that advance
  virtual time to fire interval timers, and NULL-timeout waits advancing to the
  next interval-timer deadline, tested in `Arm64Example/UserSigtimedwait.lean`;
  `rt_sigqueueinfo(138)`/`rt_tgsigqueueinfo(240)` 128-byte siginfo payload
  queueing, real-time per-signal FIFO pending-bit retention, standard-signal
  coalescing, lowest-signal priority and sigtimedwait payload output, tested in
  `Arm64Example/UserSigqueue.lean`;
  `tkill(130)`/`tgkill(131)` thread-directed signal targeting, `SI_TKILL`
  metadata propagation through `rt_sigtimedwait` and `signalfd`, per-thread
  pending state, real-time queue retention and tid/tgid/signo validation,
  tested in `Arm64Example/UserThreadSignals.lean`;
  `rt_sigsuspend` temporary mask replacement (excluding SIGKILL/SIGSTOP),
  immediate pending-signal handler frame capture, saved old-mask restoration
  through `rt_sigreturn` and `EINTR` return semantics, tested in
  `Arm64Example/UserSigsuspend.lean`
- Larger real-program validation (`arm64-examples/c/realprog.c`): freestanding quicksort,
  CRC32, multi-block SHA-256 and 4x4 matrix multiply compiled at `-O2` and `-O3` and
  executed through `arm64-run` (`c-realprog-O2`, `c-realprog-O3`); plus SVE2
  auto-vectorized C kernels (`arm64-examples/c/realprog_sve.c`) compiled with
  `-march=armv8.5-a+sve2 -O2/-O3` exercising SVE scalar+scalar memory, integer/FP
  lanes, FMAD and FP compare/select (`c-realprog-sve-O2`, `c-realprog-sve-O3`)
- Additional ELF loader tests (`arm64-examples/elf/elf_tests.py`), syscall smoke test
  (`arm64-examples/syscalls/syscalls.S`), user-mode system-register read/write
  (`arm64-examples/syscalls/user_sysreg.S`), prctl task-name/signal/dumpable
  options (`prctl.S`), scheduler priority/policy syscalls (`sched_priority.S`,
  `sched_attr.S`),
  fd-range close (`close_range.S`), filesystem stats (`statfs.S`),
  file allocation (`fallocate.S`), mapping sync (`msync.S`),
  memory advice (`madvise.S`), memory locking (`mlock.S`),
  extended open (`openat2.S`),
  timespec epoll wait (`epoll_pwait2.S`), socket send/recv
  (`sendto_recvfrom.S`, `sendmsg_recvmsg.S`, `sendmmsg_recvmmsg.S`), `gettimeofday.S`,
  `clock_set.S`,
  anonymous memory files (`memfd.S`), memfd sealing (`memfd_seals.S`),
  Linux ABI extras, robust-list/rseq,
  prlimit64, fd/pipe and file/mmap tests (`arm64-examples/syscalls/linux_abi.S`,
  `robust_rseq.S`, `membarrier.S`, `prlimit64.S`, `fd_pipe.S`, `file_map.S`, `dir_path.S`,
  `shebang_main.S`/`shebang_interp.S`, `execveat.S`, `pidfd.S`, `copy_file_range.S`, `process_vm.S`, `process_madvise.S`, `rlimit.S`, `futex_waitv.S`, `futex2.S`, `landlock.S`, `io_uring.S`, `mount_api.S`, `statmount.S`, `lsm.S`, `memory_extras.S`, `mempolicy.S`, `process_meta.S`, `time64.S`, `process_control.S`, `fs_misc.S`, `aio.S`, `misc2.S`, `keys_handles.S`, `admin.S`, `sysv_ipc.S`, `fd_suite.S`, `flock.S`, `memfd_secret.S`, `mincore.S`, `mremap.S`, `file_meta.S`, `pread_pwrite.S`,
  `preadv_pwritev.S`, `preadv2.S`, `ioctl.S`, `file_advice.S`, `sendfile_sync.S`,
  `splice.S`, `inotify.S`, `posix_timer.S`, `xattr.S`, `utsname.S`, `cwd_faccessat.S`,
  `fchdir_fstat.S`, `file_perm.S`, `fchown.S`, `chip/chip_id.S`, `arith/flagm.S`, `arith/cssc.S`, `arith/wfxt.S`, `arith/fp_compare.S`, `arith/hbc.S`, `atomics/lor.S`, `syscalls/rng.S`, `syscalls/cntss.S`, `syscalls/tpidr2.S`, `syscalls/user_fpregs.S`, `syscalls/specres.S`, `syscalls/scxtnum.S`, `syscalls/amu.S`, `memops/prfm.S`, `memops/rprfm.S`, `vector/famax_famin.S`,
  `memops/signed_loads.S`, `memops/ldnp_stnp.S`, `memops/fp_pair.S`, `memops/ld1_lane.S`,
  `memops/ldra.S`, `memops/mte_block.S`, `memops/dc_gva.S`,
  `memops/dc_cigvac.S`, `memops/dc_cgvac.S`, `memops/gmid.S`,
  `signals/dc_priv_el0.S`, `signals/spsel_el0.S`, `signals/msr_imm_el0.S`,
  `signals/sysreg_el0_priv.S`, `signals/hlt_el0.S`, `syscalls/mpidr.S`,
  `syscalls/fpcr_fpsr.S`,
  `memops/literal_fp.S`, `vector/dot.S`,
  `vector/sqdmulh.S`, `vector/sqdmull.S`, `vector/fmlal.S`,
  `vector/mmla.S`, `vector/fcmla.S`, `vector/fcadd.S`, `vector/fcvtxn.S`, `vector/frint_wide.S`, `vector/bf16.S`,
  `vector/fcmla_idx.S`, `vector/fp_by_elem.S`,
  `vector/fp_by_elem_scalar.S`, `vector/fp_recp.S`,
  `vector/fp_recp_scalar.S`, `vector/frecpe.S`, `vector/frecpe_sd.S`,
  `vector/frecpe_rpres.S`, `vector/frecpe_afp_cpu.S`,
  `sve/sve180.S`, `sve/sve181.S`,
  `vector/fp_pair_reduce.S`, `vector/fp_scalar_h.S`,
  `vector/fp_vector_h.S`, `vector/fp_h_convert_cmp.S`,
  `vector/fp_h_widen_narrow.S`, `vector/fp_cmp_zero.S`,
  `vector/fp_sat_narrow.S`, `vector/simd_sat_unary.S`,
  `vector/simd_clz_addhn.S`, `vector/simd_mul_long.S`, `vector/simd_add_wide.S`,
  `vector/simd_add_long.S`, `vector/simd_absdiff_long.S`,
  `vector/simd_aba_shift.S`, `vector/fp_h_scalar_misc.S`,
  `vector/simd_shift_imm.S`, `vector/simd_shift_insert.S`, `vector/simd_narrow_shift.S`, `vector/simd_rounding_shift.S`, `vector/simd_int_by_elem.S`, `vector/simd_sqdmulh_idx.S`, `vector/simd_pair_half.S`,
  `vector/simd_addlv.S`, `vector/simd_mod_imm.S`, `vector/simd_rbit.S`,
  `vector/fp_scalar_h2.S`, `vector/fp_scalar_h_int.S`,
  `vector/fp_scalar_h_round.S`, `vector/fp_scalar_h_int_round.S`,
  `vector/fp_scalar_h_fmove.S`,
  `vector/fjcvtzs.S`, `vector/fabd.S`, `vector/usdot.S`),
  FP/SIMD assembly test
  (`arm64-examples/fp/fp.S`), CRC32/SHA3 instruction tests
  (`arm64-examples/crc/crc32.S`, `arm64-examples/sha3/sha3.S`) and TBL/TBX
  table lookup tests (`arm64-examples/vector/tbl.S`), plus the compiled freestanding C file/mmap and
  epoll/statx, socket, signalfd, timerfd, coherent clock, poll/select,
  interval-timer, sigtimedwait, sigsuspend, rename, resource-info, uname,
  CPU-affinity and credential programs (`c-file-shared`, `c-epoll-statx`,
  `c-socket-echo`, `c-http-server`, `c-signalfd-signal`, `c-timerfd-timer`,
  `c-clock-time`, `c-poll-select`, `c-itimer-signal`, `c-sigtimedwait-signal`,
  `c-sigsuspend-signal`, `c-rename-path`, `c-resource-info`, `c-uname-info`,
  `c-cpu-affinity`, `c-cred-process`)
- Linux signal masks/delivery, signal frames written on the user stack and restored,
  handler dispatch/return and `rt_sigreturn`, vDSO page code emission/execution and
  `clock_gettime` fallback syscall, process fork, round-robin scheduler with quantum ticks
  (`Arm64User/Linux/Signal.lean`, `Arm64User/Linux/Vdso.lean`,
  `Arm64User/Machine/Process.lean`, `Arm64User/Machine/Scheduler.lean`),
  checked with `Arm64Example/UserMachine.lean` and `Arm64Example/UserScheduler.lean`
- Actual `arm64-run` signal execution: `rt_sigaction` action table, `kill` pending signal,
  `rt_sigprocmask` block/unblock, handler invocation on the user or alternate signal stack,
  restorer stub and `rt_sigreturn` frame restore (all GPRs, flags and FP/SIMD V0-V31 plus
  signo/pc/sp/blocked mask), `sigaltstack` setup/query, `gettid`, tested end-to-end by
  `arm64-examples/signals/signal_action.S` and `signal_frame.S`
- Actual `arm64-run` thread scheduling: `clone` (CLONE_THREAD/VM/FS/FILES/SIGHAND,
  PARENT_SETTID, CHILD_SETTID/CHILD_CLEARTID), per-thread CPU/FP/SVE/altstack/signal state
  sharing memory, `futex` WAIT/WAKE/WAIT_BITSET/WAKE_BITSET, clear-child-tid wake on thread
  exit, round-robin instruction scheduling, and per-thread `TPIDR_EL0` TLS state with
  `CLONE_SETTLS`, tested end-to-end by `arm64-examples/threads/thread_futex.S` and
  `arm64-examples/threads/tls.S`
- Actual `arm64-run` real multiprocess execution: `clone` without CLONE_THREAD creates a
  forked process with separate process memory address space, regions/brk/mmap state and
  signal handlers; `wait4` supports blocking wait queues, child-exit wakeup, ECHILD,
  WNOHANG, status encoding and rusage zeroing; wait4 negative-pid process-group
  filters, pid-0 caller-group filters and blocking-wait EINTR/SA_RESTART handling;
  `waitid` P_ALL/P_PID/P_PGID selection, WEXITED/WNOHANG/WNOWAIT, siginfo child-exit
  reporting and blocking-wait EINTR/SA_RESTART handling;
  kill(0) caller-group and kill(-pgid) broadcast delivery; process identity and basic
  process-group/session syscalls `getpid`/`getppid`/`setpgid`/`getpgid`/`getsid`/`setsid`
  with inherited parent/group/session metadata; `clone(CLONE_VM)` non-thread processes
  sharing a functional VM-id address space with cross-process memory/brk/mmap
  propagation and `execve` unsharing (exercised by `clone_vm_shared.S`; QEMU
  8.2.2 user mode rejects `CLONE_VM` without `CLONE_THREAD` with `-EINVAL`);
  `clone3` `clone_args` size/flag/stack/TLS/TID validation and CLONE_THREAD
  child stack-top/TLS execution (with QEMU 8.2 ENOSYS self-skip),
  `execveat` flags/empty-path/symlink/dirfd-relative ELF replacement, and
  `execve` ELF image loading with
  fresh 16-byte-aligned argc/argv/envp stack, restored restorer stub, reset
  caught handlers/altstack/threads, and ENOENT/ENOEXEC failure paths preserving
  the current image, tested end-to-end against QEMU by
  `arm64-examples/threads/fork_wait4.S`, `fork_wait_group.S`, `fork_group_kill.S`,
  `wait4_restart.S`, `waitid.S`, `clone3.S`,
  `execve_main.S`/`execve_target.S` and `arm64-examples/syscalls/execveat.S`
- `arm64-run` `tgkill` thread-directed signals, SA_RESTART restart vs EINTR return for
  signal-interrupted futex waits, SA_NODEFER/SA_RESETHAND action flags, and Linux AArch64
  signal frame layout: 128-byte siginfo, 4560-byte ucontext with uc_mcontext at offset 176,
  sigcontext regs/sp/pc/pstate and 4096-byte __reserved containing `fpsimd_context`
  (magic 0x46508001), `esr_context` (magic 0x45535201, size 16), `sve_context`
  (magic 0x53564501) or `extra_context`, and a terminating null _aarch64_ctx record;
  process-directed thread-group pending signal set with per-thread mask routing/deferred
  delivery and per-signal siginfo metadata (`SI_USER`, `SI_TKILL`), plus queued real-time
  signals (`rt_sigqueueinfo` 138 / `rt_tgsigqueueinfo` 240) with per-signal FIFO queues
  and full 128-byte siginfo payload propagation (`SI_QUEUE`, pending bits retained until
  all queued instances are consumed), and synchronous user-fault delivery: undefined
  instruction faults raise SIGILL with `si_code=ILL_ILLOPC` and
  `esr_context.esr=0x02000000`; ELF PT_LOAD page-rounded permission regions plus
  stack/brk/mmap regions detect unmapped reads (`SEGV_MAPERR`, ESR data abort
  `0x92000004`) and read-only writes (`SEGV_ACCERR`, ESR `0x9200004F`), writing
  `siginfo.si_addr`, `sigcontext.fault_address` and `esr_context.esr`; verified by
  `arm64-examples/threads/tgkill_restart.S`, `signal_flags.S`, `signal_sve.S`,
  `kill_tkill.S`, `group_signal.S`, `rt_queue.S`, `signals/fault_signal.S`, `signals/at_el0.S` and extended
  `signal_frame.S`
- `arm64-run` process-directed `kill` selects an unblocked thread in the thread group and
  supports thread-directed `tkill(tid, sig)` delivery
- `arm64-run` user-mode system registers: `MRS NZCV` / `MSR NZCV` condition-flag
  read/write affecting conditional branch and `cset` semantics, plus `MRS CTR_EL0`
  and `MRS DCZID_EL0` (modeled 64-byte cache/ZVA geometry), tested by
  `arm64-examples/syscalls/user_sysreg.S`
- `arm64-run` per-thread TLS register state: `MRS`/`MSR TPIDR_EL0` read/write,
  read-only `TPIDRRO_EL0` returning zero, `CLONE_SETTLS` initializing the child
  TLS pointer and other clones inheriting the parent TLS pointer, tested by
  `arm64-examples/threads/tls.S`
- `arm64-run` per-thread robust-list and rseq registration state (`set_robust_list`,
  `get_robust_list`, `rseq`) with cross-thread lookup, non-inherited clone state and
  validation of lengths, alignment, unregister target and busy re-registration, tested by
  `arm64-examples/syscalls/robust_rseq.S`
- `arm64-run` `membarrier`: query mask, global/global-expedited barriers,
  per-process registration bitmask and `GET_REGISTRATIONS`, private expedited
  command EPERM gating, CPU-flag rseq command and invalid flags/command
  validation, tested by `arm64-examples/syscalls/membarrier.S`
- `arm64-run` `prctl` per-thread task name (16-byte NUL-padded buffer,
  15-byte truncation), parent-death signal, dumpable flag and no-new-privs
  state with syscall-option/value/EFAULT validation, tested by
  `arm64-examples/syscalls/prctl.S`
- `arm64-run` `memfd_create` anonymous in-memory files with `MFD_CLOEXEC` /
  `MFD_ALLOW_SEALING`, per-fd offset read/write, `lseek`, `ftruncate`, `fstat`
  size reporting, empty/249-byte/250-byte name and null-name/flags validation,
  `fcntl` `F_ADD_SEALS`/`F_GET_SEALS` with implicit `F_SEAL_SEAL`, invalid-bit
  and non-memfd validation, grow/shrink ftruncate/write checks and
  write/future-write seal enforcement, tested by
  `arm64-examples/syscalls/memfd.S` and `memfd_seals.S`
- `arm64-run` `statfs`/`fstatfs` deterministic 120-byte AArch64 `struct statfs`
  writes with fsid and trailing spare zeroing, directory/file/symlink path
  resolution, null-path/null-buffer EFAULT, missing/empty ENOENT and EBADF
  descriptor validation, tested by `arm64-examples/syscalls/statfs.S`
- `arm64-run` `close_range` inclusive fd-range close with `CLOSE_RANGE_CLOEXEC`
  marking, `CLOSE_RANGE_UNSHARE` acceptance, pipe-wake propagation, 32-bit
  argument truncation and flag/order validation, tested by
  `arm64-examples/syscalls/close_range.S`
- `arm64-run` priority and scheduler syscalls: `getpriority`/`setpriority`
  with `PRIO_PROCESS`/`PRIO_PGRP`/`PRIO_USER`, nice clamping and permission
  checks, `sched_getparam`/`sched_setparam`, `sched_getscheduler`/
  `sched_setscheduler` policy/priority validation, `sched_get_priority_max`/
  `min` and `sched_rr_get_interval`, tested by
  `arm64-examples/syscalls/sched_priority.S`
- `arm64-run` `sched_setattr`/`sched_getattr`: 56-byte `sched_attr` layout,
  nice clamping, policy/priority/flags validation, size<48 `E2BIG` on set,
  size trimming on get (48/56/64) and NULL/size errors, validated by
  `Arm64Example/UserSchedAttr.lean` and
  `arm64-examples/syscalls/sched_attr.S`
- `arm64-run` `prlimit64` resource-limit get/set for the caller or another process,
  per-process limits inherited by fork/clone, rlimit64 struct reads/writes in caller
  memory, validation of resource IDs and `cur <= max`, tested by
  `arm64-examples/syscalls/prlimit64.S`
- `arm64-run` per-process file-descriptor tables (`stdin`/`stdout`/`stderr`, pipe
  endpoints), `pipe2`, `close`, `dup`/`dup3`, pipe `read`/`write`/`readv`/`writev`,
  EOF and EPIPE handling, RLIMIT_NOFILE EMFILE, inherited/cloned fds, and blocking
  cross-process pipe reads woken by writes/close/process exit, tested by
  `arm64-examples/syscalls/fd_pipe.S`
- `arm64-run` regular-file descriptors: `openat` with host-file loading and an
  in-memory created/truncated file overlay, `read`/`write`/`readv`/`writev`,
  shared open-file offsets across dup/fork, `lseek`, `fstatat` 128-byte AArch64
  `struct stat`, and file-backed `mmap` loading at page-aligned file offsets with
  `MAP_PRIVATE`/`MAP_SHARED` permission checks, `MAP_SHARED` writeback and
  file-read coherence on `munmap`/process exit, and `MAP_PRIVATE` non-writeback,
  tested by `arm64-examples/syscalls/file_map.S`
- `arm64-run` `msync`: page-aligned shared mapping writeback, unaligned
  address `EINVAL`, `MS_ASYNC`/`MS_SYNC`/`MS_INVALIDATE` flag validation,
  zero-length and mapped/file-read coherence, validated by
  `Arm64Example/UserMsync.lean` and `arm64-examples/syscalls/msync.S`
- `arm64-run` `madvise`: page-aligned validation, supported advice range
  (`0..4, 8, 10..24`, rejecting reserved 5/6/7 and unsupported 9), bounded
  length `ENOMEM`, `MADV_DONTNEED`/`MADV_DONTNEED_LOCKED` zeroing the rounded
  page span while preserving adjacent pages, non-destructive `MADV_NORMAL`/
  `MADV_FREE` and zero-length behavior, validated by
  `Arm64Example/UserMadvise.lean` and `arm64-examples/syscalls/madvise.S`
- `arm64-run` memory locking syscalls: `mlock`/`munlock` aligned and
  zero-length success (unaligned accepted per Linux), `mlock2` only
  `MLOCK_ONFAULT(1)` allowed, `mlockall` requires a non-empty subset of
  `MCL_CURRENT|MCL_FUTURE` with optional `MCL_ONFAULT(4)`, and `munlockall`,
  validated by `Arm64Example/UserMlock.lean` and
  `arm64-examples/syscalls/mlock.S`
- `arm64-run` directory/path syscalls: `mkdirat`, `symlinkat`, `readlinkat`,
  `getdents64` with `linux_dirent64` entries and offsets, `unlinkat` file/symlink/
  directory removal and `EEXIST`/`EISDIR`/`ENOTDIR`/`ENOTEMPTY`/`EINVAL` errors,
  `O_DIRECTORY` directory opens, symlink-following `openat`/`fstatat` and
  `AT_SYMLINK_NOFOLLOW` link metadata, tested by
  `arm64-examples/syscalls/dir_path.S`
- `arm64-run` `execve` shebang interpreter support: first-line `#!interp [opt]`
  parsing, interpreter argv rewriting with script path insertion and preserved
  envp, recursive script interpreter lookup with `ELOOP` limit, and
  `ENOENT`/`ENOEXEC` failure paths preserving the current image, tested by
  `arm64-examples/syscalls/shebang_main.S` + `shebang_interp.S`
- `arm64-run` file metadata/descriptor controls: `fcntl` fd duplication with
  minimum-fd allocation and `FD_CLOEXEC`, `F_GETFL`/`F_SETFL` status flags and
  `O_APPEND` writes, `truncate`/`ftruncate` shrink/extend semantics,
  `fsync`/`fdatasync` validation, `pread64`/`pwrite64` positioned file I/O and
  `preadv`/`pwritev` gather/scatter positioned I/O preserving the shared offset
  with zero-filled extension and `ESPIPE` on non-files, `preadv2`/`pwritev2`
  `RWF_*` flag validation (`APPEND`/`DSYNC`/`SYNC`/`HIPRI`/`NOWAIT`),
  `-1` current-offset read/write advancement and positioned offset invariance,
  plus `ioctl`
  FIOCLEX/FIONCLEX/FIONREAD/FIONBIO common descriptor requests,
  `readahead`/`fadvise64`/`sync_file_range` advisory validation,
  `sendfile` file-to-file/socket copying, `copy_file_range(285)` file-to-file
  copying with implicit/explicit offsets, destination overwrite/extension and
  validation, `process_vm_readv(270)`/`process_vm_writev(271)` cross/self
  process iovec memory transfers and validation, `flock(32)` shared/exclusive
  open-file-description locks with conflict/conversion/unlock semantics,
  `memfd_secret(447)` anonymous secret fd creation/I/O/validation,
  `mincore(232)` page residency vector writes and address/vec validation,
  `mremap(216)` in-place shrink/moving grow/fixed/dontunmap/validation,
  `process_madvise(440)` pidfd/iovec target advice and DONTNEED zeroing,
  `getrlimit(163)`/`setrlimit(164)` resource limit queries/updates and
  validation, `futex_waitv(449)` vectorized futex waits/validation,
  futex_wake/futex_wait/futex_requeue futex2 core, io_uring
  setup/enter/register core, new mount API
  `open_tree`/`move_mount`/`fsopen`/`fsconfig`/`fsmount`/`fspick`/`mount_setattr`
  core, `statmount`/`listmount` mount metadata/listing core, LSM
  get/set self attr and list modules core, memory-management
  `process_mrelease`/`set_mempolicy_home_node`/`cachestat`/`map_shadow_stack`
  core, `mbind`/`get_mempolicy`/`set_mempolicy` core, process metadata
  ioprio/capability/personality core, time64 aliases for supported
  clock/timer/timerfd/pselect6/ppoll/recvmmsg/sigtimedwait/futex/sched
  handlers, process-control unshare/pkey/seccomp/reboot/swap/vhangup core,
  filesystem/misc mknodat/linkat/utimensat/acct/remap/migrate core,
  legacy AIO setup/submit/cancel/getevents core, legacy mount/umount2,
  clock_adjtime, lookup_dcookie, restart_syscall and kcmp core, key
  add_key/request_key/keyctl and name_to_handle_at/open_by_handle_at plus
  adjtimex core, chroot/pivot_root/setns/ptrace/syslog/quotactl/kexec/module/
  move_pages core, SysV IPC msg/sem/shm core, MQ/fanotify/userfaultfd/bpf/perf core, Landlock
  create_ruleset/add_rule/restrict_self
  core, `vmsplice`/`splice`/`tee`
  pipe-and-file zero-copy style transfers with iovec handling, explicit
  offset pointers, flag/mode validation and EOF/EAGAIN semantics,
  `sync`/`syncfs`, and extended
  attributes (`setxattr`/`getxattr`/`listxattr`/`removexattr` and l*/f*
  variants with flag/size-query semantics and rename/unlink path updates),
  tested by `arm64-examples/syscalls/file_meta.S`, `pread_pwrite.S`,
  `preadv_pwritev.S`, `preadv2.S`, `ioctl.S`, `file_advice.S`,
  `sendfile_sync.S`, `copy_file_range.S`, `process_vm.S`, `flock.S`,
  `memfd_secret.S`, `mincore.S`, `mremap.S`, `process_madvise.S`, `rlimit.S`,
  `futex_waitv.S`, `futex2.S`, `landlock.S`, `io_uring.S`, `mount_api.S`,
  `statmount.S`, `lsm.S`, `memory_extras.S`, `mempolicy.S`, `process_meta.S`,
  `time64.S`, `process_control.S`, `fs_misc.S`, `aio.S`, `misc2.S`,
  `keys_handles.S`, `admin.S`, `sysv_ipc.S`, `fd_suite.S`, `splice.S` and `xattr.S` (`preadv2.S`, `process_vm.S`, `memfd_secret.S`,
  `process_madvise.S`, `futex_waitv.S`, `futex2.S`, `landlock.S`, `io_uring.S`,
  `mount_api.S`, `statmount.S`, `lsm.S`, `memory_extras.S`, `mempolicy.S`,
  `process_meta.S`, `time64.S`, `process_control.S`, `fs_misc.S`, `aio.S`,
  `misc2.S`, `keys_handles.S` and `admin.S` self-skip on ENOSYS because QEMU
  8.2 user mode lacks syscalls 286/287, 270/271, 447, 440, 449, 454–456,
  444–446, 425–427, 428–433/442, 457–458, 459–461, 448/450–451/453, 235–237
  and 217–219, `process_meta.S` also self-skips when QEMU's initial capability
  set differs from the model's full-set fixture, and
  `process_control.S`/`fs_misc.S`/`misc2.S`/`keys_handles.S`/`admin.S`/
  `sysv_ipc.S`/`fd_suite.S` also self-skip when QEMU runs unprivileged;
  `copy_file_range.S` targets the model's copy semantics because QEMU 8.2
  reports 0 without copying; `mincore.S` tolerates QEMU's EFAULT on
  zero-length/NULL-vec and `mremap.S` tolerates QEMU's ENOMEM/EPERM edge
  codes for zero sizes/fixed NULL target)
- `arm64-run` `inotify_init1`/`inotify_add_watch`/`inotify_rm_watch` plus
  `read` event packing: watch masks and flag/onlydir/mask-create/mask-add
  validation, create/modify/close-write/attrib/move cookie/delete directory
  events, file-watch name-less modify/attrib and delete-self/ignored cleanup,
  `IN_IGNORED` on `rm_watch`, small-buffer `EINVAL` and nonblocking `EAGAIN`,
  validated by `Arm64Example/UserInotify.lean` and
  `arm64-examples/syscalls/inotify.S`
- `arm64-run` pidfd syscalls: `pidfd_open(434)` target/flags validation and
  CLOEXEC fd allocation, `pidfd_send_signal(424)` signal/flags/fd validation
  with process-group signal pending updates, `pidfd_getfd(438)` target fd
  duplication with CLOEXEC, plus close/EBADF/EINVAL/ESRCH paths, validated by
  `Arm64Example/UserPidfd.lean` and `arm64-examples/syscalls/pidfd.S`
- `arm64-run` event notification and statx: `eventfd2`, `epoll_create1`,
  `epoll_ctl` (ADD/DEL/MOD, dispatch to eventfd/pipe/file readiness), `epoll_pwait`
  event packing, and `statx` regular/directory/symlink metadata; validated by
  the compiled freestanding static AArch64 C event-loop program
  `arm64-examples/c/epoll_statx.c` (`c-epoll-statx`)
- `arm64-run` `epoll_pwait2`: 16-byte timespec timeout parsing with invalid
  nsec `EINVAL`, finite/zero/NULL timeout behavior, nanosecond virtual-time
  advancement to timerfd expiry, event delivery, `maxevents == 0`/NULL events/
  sigmask-size diagnostics and non-epoll-fd rejection, validated by
  `Arm64Example/UserEpollPwait2.lean` and
  `arm64-examples/syscalls/epoll_pwait2.S`
- `arm64-run` stream socket subsystem: AF_INET loopback and AF_UNIX socketpairs,
  bind/listen/connect/accept4 backlog queues, sockaddr_in helpers, socket
  read/write queues with peer close EOF/EPIPE, `sendto`/`recvfrom` transfers
  with AF_INET source `sockaddr_in` and AF_UNIX unnamed `addrlen=0`,
  `sendmsg`/`recvmsg` 56-byte `msghdr` + iovec gather/scatter with
  `msg_namelen`/`msg_flags`/`msg_controllen` output updates,
  `sendmmsg`/`recvmmsg` 64-byte `mmsghdr` vectors with `msg_len` updates,
  partial-prefix returns, message-vector capping, zero-vlen and timeout
  validation, shutdown, socket options and getsockname/getpeername; validated
  by `Arm64Example/UserSendRecv.lean`, `Arm64Example/UserSendMsg.lean`,
  `Arm64Example/UserMmsg.lean`, `arm64-examples/syscalls/sendto_recvfrom.S`,
  `arm64-examples/syscalls/sendmsg_recvmsg.S`,
  `arm64-examples/syscalls/sendmmsg_recvmmsg.S` and the compiled freestanding
  static AArch64 server/client program `arm64-examples/c/socket_echo.c`
  (`c-socket-echo`)
- `arm64-run` Phase 7 server-level validation: a freestanding static
  AArch64 HTTP/1.1 server with two epoll-driven clients, accept4
  SOCK_NONBLOCK connections, F_GETFL nonblocking verification, partial
  request accumulation, request-line path routing (`/alpha`, `/beta?x=1`),
  exact response generation and client-side response verification, tested
  by `arm64-examples/c/http_server.c` (`c-http-server`)
- `arm64-run` `signalfd4` support integrated with blocked signals, kill pending
  delivery, 128-byte `signalfd_siginfo` reads and epoll readiness; validated by
  the compiled freestanding static AArch64 program
  `arm64-examples/c/signalfd_signal.c` (`c-signalfd-signal`)
- `arm64-run` timerfd support: `timerfd_create` (CLOCK_REALTIME/MONOTONIC/BOOTTIME),
  `timerfd_settime` relative/absolute/interval timers with old-value reporting,
  `timerfd_gettime`, expiration counter reads, blocking/nonblocking reads,
  deterministic virtual-time advancement from `epoll_pwait` timeouts and drain
  readiness observed through epoll; validated by the compiled freestanding static
  AArch64 program `arm64-examples/c/timerfd_timer.c` (`c-timerfd-timer`)
- `arm64-run` coherent clock syscalls: `clock_gettime` for realtime/monotonic/
  boottime (realtime epoch base plus virtual elapsed time), `clock_getres`
  (1ns resolution, NULL allowed), and `clock_nanosleep` relative/absolute with
  realtime/monotonic clock domains, zeroed remaining-time buffer and virtual-time
  advancement integrated with timerfd; validated by the compiled freestanding
  static AArch64 program `arm64-examples/c/clock_time.c` (`c-clock-time`)
- `arm64-run` `gettimeofday`: deterministic realtime `timeval` with microsecond
  truncation, obsolete timezone two-int32 zeroing, NULL tv/tz acceptance and
  virtual-time advancement, validated by `Arm64Example/UserGettimeofday.lean`
  and `arm64-examples/syscalls/gettimeofday.S`
- `arm64-run` `clock_settime`/`settimeofday`: root-only realtime base updates
  propagating to `clock_gettime`/`gettimeofday`/timerfd/posix timers and
  virtual time, validation and non-root `EPERM`, tested by
  `Arm64Example/UserClockSet.lean` and `arm64-examples/syscalls/clock_set.S`
- `arm64-run` `ppoll`/`pselect6` multiplexing: pollfd revents and `POLLNVAL`
  handling, 128-byte `fd_set` read/write/except bitmaps, empty-fd timeout
  sleeps, timerfd readiness after timeout-driven virtual-time advancement,
  `EBADF` invalid-fd detection and sigmask/timeout validation; validated by the
  compiled freestanding static AArch64 program `arm64-examples/c/poll_select.c`
  (`c-poll-select`)
- `arm64-run` `nanosleep` and POSIX interval timers: `getitimer`/`setitimer`
  for `ITIMER_REAL`/`ITIMER_VIRTUAL`/`ITIMER_PROF`, old-value reporting,
  periodic expiry rescheduling, disarm, and raised `SIGALRM`/`SIGVTALRM`/
  `SIGPROF` pending signals integrated with every virtual-time advance
  (nanosleep, clock_nanosleep, epoll/ppoll/pselect timeouts and blocking timerfd
  reads); validated by the compiled freestanding static AArch64 program
  `arm64-examples/c/itimer_signal.c` (`c-itimer-signal`)
- `arm64-run` POSIX timers: `timer_create` with 64-byte `sigevent`
  (`SIGEV_NONE`/`SIGEV_SIGNAL`/`SIGEV_THREAD_ID`), 32-bit timer-id output,
  `timer_settime` relative/absolute/periodic scheduling and old-value output,
  `timer_gettime` remaining-time output, `timer_getoverrun`,
  `timer_delete`, virtual-time expiry into group pending signals and
  null/flags/clock/signal validation, validated by
  `Arm64Example/UserPosixTimers.lean` and
  `arm64-examples/syscalls/posix_timer.S`
- `arm64-run` `rt_sigpending`/`rt_sigtimedwait`: blocked-pending bitmask output,
  selected-signal consumption with 128-byte siginfo write, timeout-zero
  `EAGAIN`, set filtering leaving unrelated pending signals intact, bounded
  timeouts firing interval timers, and NULL infinite timeout advancing to the
  next interval-timer deadline; validated by the compiled freestanding static
  AArch64 program `arm64-examples/c/sigtimedwait_signal.c`
  (`c-sigtimedwait-signal`)
- `arm64-run` `rt_sigsuspend`: temporary signal-mask replacement, suspension
  until a deliverable pending signal, handler frame capture and delivery,
  `rt_sigreturn` restoring the saved old mask, and suspended-syscall `EINTR`
  return value; validated by the compiled freestanding static AArch64 program
  `arm64-examples/c/sigsuspend_signal.c` (`c-sigsuspend-signal`)
- `arm64-run` `renameat`/`renameat2`: file overwrite, directory subtree moves
  with open-file descriptor path persistence, symlink move/readlink, directory
  emptiness and file/dir type checks, descendant rejection,
  `RENAME_NOREPLACE`/`RENAME_EXCHANGE`, missing/NULL path errors and flag
  validation; validated by the compiled freestanding static AArch64 program
  `arm64-examples/c/rename_path.c` (`c-rename-path`)
- `arm64-run` resource/process reporting: `umask` inheritance and masking,
  `times` (`USER_HZ=100`, `struct tms` layout), `getrusage` (`RUSAGE_SELF`/
  `RUSAGE_THREAD`/`RUSAGE_CHILDREN`, 144-byte layout, virtual-time `utime`) and
  `sysinfo` (112-byte AArch64 layout, uptime, memory fields, `procs`,
  `mem_unit`); validated by the compiled freestanding static AArch64 program
  `arm64-examples/c/resource_info.c` (`c-resource-info`)
- `arm64-run` `uname`: full 390-byte Linux `new_utsname` write with 65-byte
  `sysname`/`nodename`/`release`/`version`/`machine`/`domainname` fields,
  deterministic `Linux`/`arm64-model`/`aarch64` identity, NULL-pointer
  `EFAULT`, zero NUL padding and no writes outside the struct, plus dynamic
  `sethostname`/`setdomainname` updates with root-only `EPERM` enforcement and
  length/null-pointer validation; validated by
  `arm64-examples/c/uname_info.c` (`c-uname-info`),
  `Arm64Example/UserUtsname.lean` and `arm64-examples/syscalls/utsname.S`
- `arm64-run` CPU affinity and locality: `sched_setaffinity`/`sched_getaffinity`
  with raw 8-byte cpumask return, active CPU bit, first-word-only output,
  length/alignment/`EFAULT`/`ESRCH`/empty-mask validation, plus `sched_yield`
  and `getcpu`
  deterministic CPU/node 0 writes with NULL-pointer skipping; validated by
  the compiled freestanding static AArch64 program `arm64-examples/c/cpu_affinity.c`
  (`c-cpu-affinity`)
- `arm64-run` process credentials and groups: `getuid`/`geteuid`/`getgid`/
  `getegid`, `setuid`/`setgid`/`setreuid`/`setregid`/`setresuid`/`setresgid`/
  `getresuid`/`getresgid`, `setfsuid`/`setfsgid`, and
  `getgroups`/`setgroups` with root/effective-ID privilege checks, saved-ID
  transitions and 32-bit uid/gid buffers; validated by the compiled
  freestanding static AArch64 program `arm64-examples/c/cred_process.c`
  (`c-cred-process`)
- `arm64-run` process working directory and access checks: `getcwd` with
  `ERANGE`/`EINVAL`/`EFAULT` validation and NUL-terminated absolute path,
  `chdir` with component normalization (`/`, `.`, `..`), symlink following and
  `ENOENT`/`ENOTDIR` errors, `faccessat` existence/mode validation, and
  cwd-relative path resolution across `openat`, `mkdirat`, `symlinkat`,
  `renameat`, `fstatat`, `statx` and `truncate`; validated by
  `Arm64Example/UserCwd.lean` and `arm64-examples/syscalls/cwd_faccessat.S`
- `arm64-run` fd-based directory/metadata syscalls: `fchdir` on open
  directory descriptors (regular-file `ENOTDIR`, bad fd `EBADF`), `fstat`
  for regular files and directories (128-byte AArch64 stat layout,
  size/mode offsets, NULL `EFAULT`), and `faccessat2` with
  `AT_SYMLINK_NOFOLLOW`, `AT_EACCESS` and `AT_EMPTY_PATH`, mode/flag
  validation, dangling-symlink behavior and empty-path fd checks; validated
  by `Arm64Example/UserFdDir.lean` and
  `arm64-examples/syscalls/fchdir_fstat.S`
- `arm64-run` file permission model: per-path mode bits with `umask`
  applied on `openat(O_CREAT)`/`mkdirat` creation, default root-owned
  0644/0755 files and root DAC bypass, non-root owner/group/other checks
  in `faccessat`/`faccessat2`/`openat`/`chdir`/`fchdir`/`truncate`, mode
  reporting in `stat`/`fstat`/`fstatat`/`statx`, and `fchmod`/`fchmodat`
  mode updates with `EPERM`/`EINVAL`/`EBADF`/`ENOENT` validation; validated
  by `Arm64Example/UserPerm.lean` and
  `arm64-examples/syscalls/file_perm.S`
- `arm64-run` `fchmodat2`: `AT_SYMLINK_NOFOLLOW` symlink `EOPNOTSUPP`,
  `AT_EMPTY_PATH` open-file/open-directory updates, dirfd-relative paths with
  `EBADF`/`ENOTDIR`, ignored high mode bits, flag validation and non-root
  `EPERM`, validated by `Arm64Example/UserFchmodat2.lean` and
  `arm64-examples/syscalls/fchmodat2.S`
- `arm64-run` `fchown`/`fchownat`: per-path ownership table with default
  root ownership, `stat`/`fstat`/`fstatat`/`statx` uid/gid reporting, `-1`
  partial updates, symlink nofollow/follow, `AT_EMPTY_PATH`, dirfd-relative
  paths, rename/unlink table maintenance and DAC ownership/group checks with
  non-root `EPERM`, validated by `Arm64Example/UserChown.lean` and
  `arm64-examples/syscalls/fchown.S`
- `arm64-run` `fallocate`: mode-0 zero-extending allocation, `KEEP_SIZE`
  non-extending allocation, `PUNCH_HOLE|KEEP_SIZE` and `ZERO_RANGE` byte
  zeroing/extension, size invariance for in-range allocation, writable-fd
  `EBADF`, unsupported-mode `EOPNOTSUPP`, zero-length `EINVAL` and bounded
  `ENOMEM`, validated by `Arm64Example/UserFallocate.lean` and
  `arm64-examples/syscalls/fallocate.S`
- `arm64-run` `openat2`: 24-byte `struct open_how` size validation
  (`EINVAL`/`E2BIG`), `EFAULT`/`EINVAL` field checks, `O_CREAT` mode
  application, symlink following/`RESOLVE_NO_SYMLINKS`, `RESOLVE_BENEATH`
  absolute/escape `EXDEV`, `RESOLVE_IN_ROOT` directory-relative absolute
  paths, dirfd-relative opens with `EBADF`/`ENOTDIR`, validated by
  `Arm64Example/UserOpenat2.lean` and `arm64-examples/syscalls/openat2.S`
- Realistic static AArch64 C program end-to-end test
  (`arm64-examples/c/file_shared.c` with `file_shared_start.S`): creates and
  writes a modeled file, maps it `MAP_SHARED`, verifies mapped contents and
  modification visibility through the file descriptor, unmaps and verifies
  writeback, then verifies a `MAP_PRIVATE` write is discarded

Run the assembly examples on the model:

```sh
./arm64-examples/run.sh
```

See [`ROADMAP.md`](ROADMAP.md) for the full parity plan with `x86-model`.
