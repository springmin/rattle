// SPDX-License-Identifier: Apache-2.0
// Exercises LDP/STP Q and MOVI zero forms.
.global _start
.text
_start:
    sub sp, sp, #64
    // load q0/q1 from stack scratch via STP Q, then load back with LDP Q
    movz x0, #0x1111
    movk x0, #0x2222, lsl #16
    movk x0, #0x3333, lsl #32
    movk x0, #0x4444, lsl #48
    movz x1, #0x5555
    movk x1, #0x6666, lsl #16
    movk x1, #0x7777, lsl #32
    movk x1, #0x8888, lsl #48
    fmov d0, x0
    fmov d1, x1
    stp q0, q1, [sp, #0]
    movi v0.16b, #0
    movi v1.2d, #0
    ldp q2, q3, [sp, #0]
    fmov x2, d2
    cmp x2, x0
    b.ne fail
    fmov x3, d3
    cmp x3, x1
    b.ne fail
    // q0/q1 were zeroed
    fmov x4, d0
    cbnz x4, fail
    fmov x5, d1
    cbnz x5, fail
    add sp, sp, #64
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #14
    mov x8, #94
    svc #0
