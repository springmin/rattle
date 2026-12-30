// SPDX-License-Identifier: Apache-2.0
// EL0 execution of privileged AT instructions raises SIGILL with EC=0/IL=1.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    sub sp, sp, #64
    ADDR x1, at_handler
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

    ADDR x9, exp_addr
    ADDR x10, insn1
    str x10, [x9, #0]
    movz x11, #0x0200, lsl #16
    str x11, [x9, #8]
insn1:
    at s1e1r, x0

    ADDR x9, exp_addr
    ADDR x10, insn2
    str x10, [x9, #0]
insn2:
    at s12e0w, x3

    ADDR x9, ill_count
    ldr w10, [x9]
    cmp w10, #2
    b.ne fail
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #1
    mov x8, #94
    svc #0

at_handler:
    // x0=signo, x1=siginfo*, x2=ucontext*
    cmp w0, #4
    b.ne fail
    ldr w9, [x1]
    cmp w9, w0
    b.ne fail
    ldr w10, [x1, #8]
    cmp w10, #1
    b.ne fail
    ldr x11, [x1, #16]
    ADDR x12, exp_addr
    ldr x13, [x12, #0]
    cmp x11, x13
    b.ne fail
    ldr x11, [x2, #1000]
    ldr x13, [x12, #8]
    cmp x11, x13
    b.ne fail
    ldr x11, [x2, #440]
    add x11, x11, #4
    str x11, [x2, #440]
    ADDR x9, ill_count
    ldr w10, [x9]
    add w10, w10, #1
    str w10, [x9]
    ret

restorer_stub:
    mov x8, #139
    svc #0

.data
.balign 16
exp_addr:
    .quad 0
    .quad 0
ill_count:
    .word 0
