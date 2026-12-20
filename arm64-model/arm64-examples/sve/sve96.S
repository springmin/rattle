// SPDX-License-Identifier: Apache-2.0
// Exercises SVE narrowing contiguous stores ST1B/ST1H/ST1W at VL=128.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    ptrue p0.b
    ADDR x1, out
    mov x2, #256
    mov w3, #0xee
fill_loop:
    strb w3, [x1], #1
    subs x2, x2, #1
    b.ne fill_loop
    ADDR x2, data
    ld1w {z0.s}, p0/z, [x2]
    ADDR x2, out
    add x2, x2, #0
    .word 0xe440e040
    ADDR x2, data
    ld1d {z0.d}, p0/z, [x2]
    ADDR x2, out
    add x2, x2, #32
    .word 0xe460e040
    ADDR x2, data
    ld1w {z0.s}, p0/z, [x2]
    ADDR x2, out
    add x2, x2, #64
    .word 0xe4c0e040
    ADDR x2, data
    ld1d {z0.d}, p0/z, [x2]
    ADDR x2, out
    add x2, x2, #96
    .word 0xe4e0e040
    ADDR x2, data
    ld1d {z0.d}, p0/z, [x2]
    ADDR x2, out
    add x2, x2, #128
    .word 0xe560e040
    ADDR x2, data
    ld1w {z0.s}, p0/z, [x2]
    ADDR x2, out
    add x2, x2, #160
    .word 0xe441e040
    ADDR x2, data
    ld1w {z0.s}, p0/z, [x2]
    ADDR x2, out
    add x2, x2, #192
    mov x3, #2
    .word 0xe4c34040
    mov x4, #0
    mov x5, #2
    whilelt p1.s, x4, x5
    ADDR x2, data
    ld1w {z0.s}, p0/z, [x2]
    ADDR x2, out
    add x2, x2, #224
    .word 0xe440e440
    ADDR x1, out
    ADDR x6, all_exp
    mov x2, #256
check_loop:
    ldrb w4, [x1], #1
    ldrb w5, [x6], #1
    cmp w4, w5
    b.ne fail
    subs x2, x2, #1
    b.ne check_loop
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #70
    mov x8, #94
    svc #0
.section .data
.balign 64
data: .byte 68,51,34,17,136,119,102,85,204,187,170,153,17,255,238,221,4,3,2,1,8,7,6,5,12,11,10,9,16,15,14,13
.balign 64
out: .space 256
.balign 16
all_exp:
    .byte 68,136,204,17,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,68,204,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,68,51,136,119,204,187,17,255,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,68,51,204,187,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,68,51,34,17,204,187,170,153,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,68,136,204,17,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,68,51,136,119,204,187,17,255,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,68,136,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238,238
