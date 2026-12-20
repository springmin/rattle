// SPDX-License-Identifier: Apache-2.0
// Exercises SVE Z/P context save/restore across signal delivery (run with --vl 256).
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECKQ_OFF off, label
    ldr x4, [sp, #\off]
    ldr x5, [sp, #\off + 8]
    ADDR x10, \label
    ldr x2, [x10, #0]
    ldr x3, [x10, #8]
    cmp x4, x2
    b.ne fail
    cmp x5, x3
    b.ne fail
.endm
_start:
    sub sp, sp, #256
    ptrue p0.b
    ptrue p3.s, vl4

    // Load known 32-byte pattern into Z5.
    ADDR x1, pattern
    ld1b {z5.b}, p0/z, [x1]

    // Install SIGUSR1 handler.
    ADDR x1, handler
    str x1, [sp, #0]
    str xzr, [sp, #8]
    str xzr, [sp, #16]
    str xzr, [sp, #24]
    mov x0, #10
    mov x1, sp
    mov x2, #0
    mov x3, #8
    mov x8, #134
    svc #0
    cbnz x0, fail

    mov x0, #1
    mov x1, #10
    mov x8, #129
    svc #0
    cbnz x0, fail

    // Z5 must be restored to the original 32-byte pattern.
    st1b {z5.b}, p0, [sp]
    CHECKQ_OFF 0, pattern
    CHECKQ_OFF 16, pattern_hi

    // P3 must be restored to its pre-signal vl4 predicate (lanes 0,4,8,12).
    str xzr, [sp, #64]
    str xzr, [sp, #72]
    add x2, sp, #64
    st1b {z5.b}, p3, [x2]
    CHECKQ_OFF 64, pred_expected

    // Validate exact ucontext_ctxChain layout: fpsimd, esr_context, sve_context.
    ADDR x9, saved_uc
    ldr x3, [x9]
    ldr w4, [x3, #992]
    movz w5, #0x5201
    movk w5, #0x4553, lsl #16
    cmp w4, w5
    b.ne fail
    ldr w4, [x3, #996]
    cmp w4, #16
    b.ne fail
    ldr x4, [x3, #1000]
    cbnz x4, fail
    ldr w4, [x3, #1008]
    movz w5, #0x4501
    movk w5, #0x5356, lsl #16
    cmp w4, w5
    b.ne fail
    ldr w4, [x3, #1012]
    mov w5, #1108
    cmp w4, w5
    b.ne fail
    ldrh w4, [x3, #1016]
    cmp w4, #32
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0

handler:
    ADDR x9, saved_uc
    str x2, [x9]
    // Clobber Z5 with 0xAA bytes and make P3 all-true.
    ptrue p0.b
    ADDR x9, clobber
    ld1b {z5.b}, p0/z, [x9]
    ptrue p3.b
    ret

fail:
    mov x0, #56
    mov x8, #94
    svc #0

.section .data
.balign 8
saved_uc:
    .quad 0
.balign 32
pattern:
    .byte 0x10,0x11,0x12,0x13,0x14,0x15,0x16,0x17,0x18,0x19,0x1a,0x1b,0x1c,0x1d,0x1e,0x1f
pattern_hi:
    .byte 0x20,0x21,0x22,0x23,0x24,0x25,0x26,0x27,0x28,0x29,0x2a,0x2b,0x2c,0x2d,0x2e,0x2f
.balign 32
clobber:
    .byte 0xAA,0xAA,0xAA,0xAA,0xAA,0xAA,0xAA,0xAA,0xAA,0xAA,0xAA,0xAA,0xAA,0xAA,0xAA,0xAA
    .byte 0xAA,0xAA,0xAA,0xAA,0xAA,0xAA,0xAA,0xAA,0xAA,0xAA,0xAA,0xAA,0xAA,0xAA,0xAA,0xAA
.balign 16
pred_expected:
    .byte 0x10,0,0,0,0x14,0,0,0,0x18,0,0,0,0x1c,0,0,0
