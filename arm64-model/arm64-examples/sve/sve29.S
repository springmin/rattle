// SPDX-License-Identifier: Apache-2.0
// Exercises SVE FADDA scalar-accumulating FP reduction.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECKW label
    ldr w4, [sp]
    ADDR x10, \label
    ldr w2, [x10]
    cmp w4, w2
    b.ne fail
.endm
.macro CHECKX label
    ldr x4, [sp]
    ADDR x10, \label
    ldr x2, [x10]
    cmp x4, x2
    b.ne fail
.endm
.macro INIT_S
    ADDR x1, scalar10_s
    mov x6, #0
    ldr s0, [x1, x6, lsl #2]
    ADDR x2, src_s
    ld1w {z1.s}, p0/z, [x2]
.endm
_start:
    sub sp, sp, #128
    ptrue p0.b
    ptrue p1.s, vl2
    pfalse p3.b
    ptrue p2.d

    INIT_S
    fadda s0, p1, s0, z1.s
    str s0, [sp]
    CHECKW fadda_s_part_exp

    INIT_S
    fadda s0, p0, s0, z1.s
    str s0, [sp]
    CHECKW fadda_s_full_exp

    INIT_S
    fadda s0, p3, s0, z1.s
    str s0, [sp]
    CHECKW fadda_s_empty_exp

    ADDR x1, scalar10_d
    mov x6, #0
    ldr d0, [x1, x6, lsl #3]
    ADDR x2, src_d
    ld1d {z1.d}, p2/z, [x2]
    fadda d0, p2, d0, z1.d
    str d0, [sp]
    CHECKX fadda_d_exp

    add sp, sp, #128
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #87
    mov x8, #94
    svc #0
.section .data
.balign 16
scalar10_s: .word 0x41200000 // 10.0
.balign 16
src_s: .word 0x3f800000,0x40000000,0x40400000,0x40800000 // 1,2,3,4
.balign 16
fadda_s_part_exp: .word 0x41500000 // 13.0
.balign 16
fadda_s_full_exp: .word 0x41a00000 // 20.0
.balign 16
fadda_s_empty_exp: .word 0x41200000 // 10.0
.balign 16
scalar10_d: .quad 0x4024000000000000 // 10.0
.balign 16
src_d: .quad 0x3ff8000000000000,0x4004000000000000 // 1.5,2.5
.balign 16
fadda_d_exp: .quad 0x402c000000000000 // 14.0
