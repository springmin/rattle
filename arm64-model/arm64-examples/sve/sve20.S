// SPDX-License-Identifier: Apache-2.0
// Exercises SVE predicated variable shifts LSL/LSR/ASR.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECKQ label
    ldr q7, [sp, #0]
    str q7, [sp, #64]
    ADDR x10, \label
    ldr x4, [sp, #64]
    ldr x5, [sp, #72]
    ldr x2, [x10, #0]
    ldr x3, [x10, #8]
    cmp x4, x2
    b.ne fail
    cmp x5, x3
    b.ne fail
.endm
.macro PREP_S
    ADDR x1, src32
    ADDR x2, amt32
    ld1w {z0.s}, p0/z, [x1]
    ld1w {z1.s}, p0/z, [x2]
.endm
_start:
    sub sp, sp, #128
    ptrue p0.b
    ptrue p1.s, vl2
    ptrue p2.d

    PREP_S
    lsl z0.s, p1/m, z0.s, z1.s
    st1w {z0.s}, p0, [sp]
    CHECKQ lsl_part_exp

    PREP_S
    lsr z0.s, p0/m, z0.s, z1.s
    st1w {z0.s}, p0, [sp]
    CHECKQ lsr_exp

    PREP_S
    asr z0.s, p0/m, z0.s, z1.s
    st1w {z0.s}, p0, [sp]
    CHECKQ asr_exp

    // 8-bit LSL full predicate.
    ADDR x1, src8
    ADDR x2, amt8
    ld1b {z0.b}, p0/z, [x1]
    ld1b {z1.b}, p0/z, [x2]
    lsl z0.b, p0/m, z0.b, z1.b
    st1b {z0.b}, p0, [sp]
    CHECKQ lsl_b_exp

    // 64-bit ASR full predicate.
    ADDR x1, src64
    ADDR x2, amt64
    ld1d {z0.d}, p2/z, [x1]
    ld1d {z1.d}, p2/z, [x2]
    asr z0.d, p2/m, z0.d, z1.d
    st1d {z0.d}, p2, [sp]
    CHECKQ asr_d_exp

    add sp, sp, #128
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #78
    mov x8, #94
    svc #0
.section .data
.balign 16
src32: .word 0x80000000,0xffff0000,0x12345678,0x00000001
.balign 16
amt32: .word 33,8,4,31
.balign 16
lsl_part_exp: .word 0,0xff000000,0x12345678,1
.balign 16
lsr_exp: .word 0,0x00ffff00,0x01234567,0
.balign 16
asr_exp: .word 0xffffffff,0xffffff00,0x01234567,0
.balign 16
src8: .byte 0x80,0x01,0x55,0xff,0x80,0x01,0x55,0xff
            .byte 0x80,0x01,0x55,0xff,0x80,0x01,0x55,0xff
.balign 16
amt8: .byte 1,7,1,0,1,7,1,0,1,7,1,0,1,7,1,0
.balign 16
lsl_b_exp: .byte 0x00,0x80,0xaa,0xff,0x00,0x80,0xaa,0xff
                 .byte 0x00,0x80,0xaa,0xff,0x00,0x80,0xaa,0xff
.balign 16
src64: .quad 0x8000000000000000,0x7fffffffffffffff
.balign 16
amt64: .quad 63,0
.balign 16
asr_d_exp: .quad 0xffffffffffffffff,0x7fffffffffffffff
