// SPDX-License-Identifier: Apache-2.0
// Exercises PC-relative literal loads: LDR S/D/Q, label and LDRSW Xt, label.
.global _start
.text
_start:
    ldr s0, .Lone_f
    ldr d1, .Lone_d
    ldr q2, .Lvec_q
    ldrsw x3, .Lneg_w
    ldrsw x8, .Lpos_w

    fmov w4, s0
    movz w10, #0x3F80, lsl #16
    cmp w4, w10
    b.ne fail
    fmov x5, d1
    movz x11, #0x3FF0, lsl #48
    cmp x5, x11
    b.ne fail

    sub sp, sp, #32
    str q2, [sp]
    ldr x6, [sp]
    ldr x7, [sp, #8]
    add sp, sp, #32
    movz x12, #0x4444
    movk x12, #0x3333, lsl #16
    movk x12, #0x2222, lsl #32
    movk x12, #0x1111, lsl #48
    cmp x6, x12
    b.ne fail
    movz x13, #0x8888
    movk x13, #0x7777, lsl #16
    movk x13, #0x6666, lsl #32
    movk x13, #0x5555, lsl #48
    cmp x7, x13
    b.ne fail

    movz x14, #0x0001
    movk x14, #0x8000, lsl #16
    movk x14, #0xFFFF, lsl #32
    movk x14, #0xFFFF, lsl #48
    cmp x3, x14
    b.ne fail
    movz x15, #0xFFFF
    movk x15, #0x7FFF, lsl #16
    cmp x8, x15
    b.ne fail

    mov x0, #0
    mov x8, #93
    svc #0
fail:
    mov x0, #4
    mov x8, #93
    svc #0

.section .data
.balign 16
.Lone_f:
    .word 0x3F800000
.Lpos_w:
    .word 0x7FFFFFFF
.Lneg_w:
    .word 0x80000001
.balign 16
.Lone_d:
    .quad 0x3FF0000000000000
.balign 16
.Lvec_q:
    .quad 0x1111222233334444
    .quad 0x5555666677778888
