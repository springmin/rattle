// SPDX-License-Identifier: Apache-2.0
// Synchronous user faults: SIGILL/SIGSEGV delivery with siginfo and esr_context.esr.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    sub sp, sp, #64
    // Install handlers for SIGILL (4) and SIGSEGV (11).
    ADDR x1, fault_handler
    str x1, [sp, #0]
    str xzr, [sp, #8]
    ADDR x1, restorer_stub
    str x1, [sp, #16]
    str xzr, [sp, #24]
    mov x0, #4
    mov x1, sp
    mov x2, #0
    mov x3, #8
    mov x8, #134
    svc #0
    cbnz x0, fail
    ADDR x1, fault_handler
    str x1, [sp, #0]
    mov x0, #11
    mov x1, sp
    mov x2, #0
    mov x3, #8
    mov x8, #134
    svc #0
    cbnz x0, fail

    // ---- SIGILL: unknown instruction 0x00000000 ----
    ADDR x9, exp_code
    mov w10, #1               // ILL_ILLOPC
    str w10, [x9, #0]
    ADDR x10, ill_insn
    str x10, [x9, #8]
    movz x10, #0x0200, lsl #16
    str x10, [x9, #16]        // ESR EC=0 unknown, IL=1
ill_insn:
    .word 0x00000000
    ADDR x9, ill_count
    ldr w10, [x9]
    cmp w10, #1
    b.ne fail

    // ---- SIGSEGV: unmapped read at 0x12345000 ----
    ADDR x9, exp_code
    mov w10, #1               // SEGV_MAPERR
    str w10, [x9, #0]
    ADDR x10, unmapped_addr
    ldr x11, [x10]
    str x11, [x9, #8]
    movz x10, #0x9200, lsl #16
    add x10, x10, #0x04        // data abort, translation fault L0
    str x10, [x9, #16]
    ADDR x10, unmapped_addr
    ldr x1, [x10]
    ldr x0, [x1]
    ADDR x9, segv_count
    ldr w10, [x9]
    cmp w10, #1
    b.ne fail

    // ---- SIGSEGV: write to read-only code segment ----
    ADDR x9, exp_code
    mov w10, #2               // SEGV_ACCERR
    str w10, [x9, #0]
    ADDR x10, readonly_word
    str x10, [x9, #8]
    movz x10, #0x9200, lsl #16
    add x10, x10, #0x4f        // data abort, write, permission fault L3
    str x10, [x9, #16]
    ADDR x1, readonly_word
    str xzr, [x1]
    ADDR x9, segv_count
    ldr w10, [x9]
    cmp w10, #2
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0

fault_handler:
    // x0=signo, x1=siginfo*, x2=ucontext*
    ldr w9, [x1]
    cmp w9, w0
    b.ne fail
    ADDR x10, exp_code
    ldr w11, [x1, #8]         // si_code
    ldr w12, [x10, #0]
    cmp w11, w12
    b.ne fail
    ldr x11, [x1, #16]        // si_addr
    ldr x12, [x10, #8]
    cmp x11, x12
    b.ne fail
    ldr x11, [x2, #176]       // sigcontext.fault_address
    ldr x12, [x10, #8]
    cmp x11, x12
    b.ne fail
    ldr x11, [x2, #1000]      // esr_context.esr
    ldr x12, [x10, #16]
    cmp x11, x12
    b.ne fail
    ldr x11, [x2, #440]       // ucontext saved PC
    add x11, x11, #4
    str x11, [x2, #440]
    cmp w0, #4
    b.ne handler_segv
    ADDR x9, ill_count
    ldr w10, [x9]
    add w10, w10, #1
    str w10, [x9]
    ret
handler_segv:
    ADDR x9, segv_count
    ldr w10, [x9]
    add w10, w10, #1
    str w10, [x9]
    ret

restorer_stub:
    mov x8, #139
    svc #0

fail:
    mov x0, #64
    mov x8, #94
    svc #0

readonly_word:
    .word 0x12345678

.section .data
.balign 8
exp_code: .word 0
          .word 0
exp_addr: .quad 0
exp_esr: .quad 0
ill_count: .word 0
segv_count: .word 0
.balign 8
unmapped_addr: .quad 0x12345000
