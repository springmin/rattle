// SPDX-License-Identifier: Apache-2.0
// Exercises SVE LD1RB/H/W/D replicate loads and PFALSE.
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
_start:
    sub sp, sp, #128
    ADDR x1, src

    ptrue p0.s
    ld1rw {z0.s}, p0/z, [x1]
    st1w {z0.s}, p0, [sp]
    CHECKQ ldrw_exp

    ptrue p1.h
    ld1rh {z0.h}, p1/z, [x1, #4]
    st1h {z0.h}, p1, [sp]
    CHECKQ ldrh_exp

    ptrue p2.b
    ld1rb {z0.b}, p2/z, [x1, #3]
    st1b {z0.b}, p2, [sp]
    CHECKQ ldrb_exp

    ptrue p3.d
    ld1rd {z0.d}, p3/z, [x1, #8]
    st1d {z0.d}, p3, [sp]
    CHECKQ ldrd_exp

    // Partial predicate: only first two S lanes active, inactive lanes zeroed.
    ptrue p4.s, vl2
    ld1rw {z0.s}, p4/z, [x1]
    st1w {z0.s}, p0, [sp]
    CHECKQ ldrw_part_exp

    // PFALSE clears a previously set predicate.
    ptrue p5.b
    pfalse p5.b
    cntp x0, p2, p5.b
    cbnz x0, fail

    add sp, sp, #128
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #68
    mov x8, #94
    svc #0
.section .data
.balign 16
src: .byte 0x00,0x01,0x02,0x03,0x04,0x05,0x06,0x07,0x08,0x09,0x0a,0x0b,0x0c,0x0d,0x0e,0x0f
.balign 16
ldrw_exp: .word 0x03020100,0x03020100,0x03020100,0x03020100
.balign 16
ldrh_exp: .hword 0x0504,0x0504,0x0504,0x0504,0x0504,0x0504,0x0504,0x0504
.balign 16
ldrb_exp: .byte 0x03,0x03,0x03,0x03,0x03,0x03,0x03,0x03
          .byte 0x03,0x03,0x03,0x03,0x03,0x03,0x03,0x03
.balign 16
ldrd_exp: .quad 0x0f0e0d0c0b0a0908,0x0f0e0d0c0b0a0908
.balign 16
ldrw_part_exp: .word 0x03020100,0x03020100,0,0
