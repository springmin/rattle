# arm64-model Roadmap

The reference implementation is `../x86-model`. The goal is a corresponding ARM64 model in two
tracks:

1. **Lean 4 track**: executable semantics plus machine-checked lemmas/proofs, mirroring
   `x86-model/x86/lean` and `x86-model/x86-user/lean`.
2. **Rattle/AnTT track**: AnTT specifications/contracts and proofs, mirroring
   `x86-model/x86/antt` and `x86-model/x86-user/antt`; Rattle is used for executable verified
   components and integration with the Rattle toolchain.

## Parity matrix

| x86-model component | arm64-model counterpart | Phase |
|---|---|---|
| `x86/lean/X86/Syntax/{Instr,Operand,Simd,...}` | `arm64/lean/Arm64/Syntax/*` | 1 (subset) |
| `x86/lean/X86/State/{Regs,Flags,Paging,Control,...}` | `arm64/lean/Arm64/State/*` | 1 (core) |
| `x86/lean/X86/Decode/*` | `arm64/lean/Arm64/Decode/*` | 1 (A64 subset) -> 3 (full A64) |
| `x86/lean/X86/Encode/*` | `arm64/lean/Arm64/Encode/*` | 1 (subset) -> 3 (full A64) |
| `x86/lean/X86/Insn/*` | `arm64/lean/Arm64/Insn/*` | 3 |
| `x86/lean/X86/Arith/*` | `arm64/lean/Arm64/Arith/*` (FP/SIMD, crypto, NEON/SVE) | 4 |
| `x86/lean/X86/Msr/*` | `arm64/lean/Arm64/SysReg/*` (ELR/SPSR/SCTLR/TTBR/MAIR/TPIDR/...) | 4 |
| `x86/lean/X86/Delivery/*` | `arm64/lean/Arm64/Exception/*` (sync/IRQ/FIQ/SError, EL transitions) | 4 |
| `x86/lean/X86/Machine/*` | `arm64/lean/Arm64/Machine/*` | 3 |
| `x86/lean/X86/Virt/*` (VMX/SVM) | `arm64/lean/Arm64/Virt/*` (EL2, VHE, stage-2 translation) | 5 |
| `x86/lean/X86/Chip/*` | `arm64/lean/Arm64/Chip/*` (implementations/quirks) | 5 |
| `x86/lean/X86/Proofs/*` | `arm64/lean/Arm64/Proofs/*` | continuous |
| `x86/antt/X86/*` | `arm64/antt/Arm64/*` | parallel |
| `x86-user/lean/X86User/*` | `arm64-user/lean/Arm64User/*` (AArch64 Linux ABI, syscalls, signals, ELF) | 6 |
| `x86-user/antt/X86User/*` | `arm64-user/antt/Arm64User/*` | 6 |
| `x86-run` | `arm64-run` | 1 (ELF64 loader + basic syscalls) -> 6 |
| `x86-demo` | `arm64-demo` | 6 |
| `x86-examples` | `arm64-examples` | 7 |

## Milestones

- **Phase 1 - executable A64 core**: state, decoder/encoder/semantics for a useful A64 subset,
  little-endian memory, ELF64 loader and runner for simple static AArch64 Linux programs.
- **Phase 2 - core proof infrastructure**: LTS/transition-system framework, instruction-step
  lemmas, encode/decode round trips, interpreter equivalence.
- **Phase 3 - full A64 user ISA**: complete integer/bitfield/branch/load-store, floating point,
  NEON/AdvSIMD (and optional SVE/SME), atomics/LSE, remaining system hints.
- **Phase 4 - AArch64 system architecture**: EL0-EL3, exception vectors, PSTATE/DAIF, virtual
  memory (4K/16K/64K granule, stage 1), GICv3/v4, architected timers, debug, sysregs.
- **Phase 5 - virtualization and chip models**: EL2 stage-2, VHE, virtual interrupts, CPU
  feature profiles and implementation quirks.
- **Phase 6 - Linux user machine and runner parity**: AArch64 Linux syscall ABI, ELF loading,
  signals, vDSO, threads/futex, mmap semantics, syscall trace/contracts, verified compiler demo.
- **Phase 7 - examples and end-to-end validation**: real AArch64 Linux binaries, compilers,
  servers and self-verification examples matching `x86-examples`.

## Current non-goals / notes

- AArch32/T32 execution state is not yet modelled.
- Rattle's backend currently emits x86-64 only; the Rattle/AnTT ARM64 track models AArch64
  semantics and proofs and does not imply an AArch64 codegen backend.
- A full x86-model-equivalent ARM64 model is a large multi-month effort; each phase should keep
  `lake build` green and add tests before widening the instruction set.
