// SPDX-License-Identifier: Apache-2.0
// Exercises SVE2 saturating extract narrow SQXTNB/SQXTNT/UQXTNB/UQXTNT/SQXTUNB/SQXTUNT.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECKQ off, label
    ldr q7, [sp, #\off]
    str q7, [sp, #224]
    ADDR x10, \label
    ldr x4, [sp, #224]
    ldr x5, [sp, #232]
    ldr x2, [x10, #0]
    ldr x3, [x10, #8]
    cmp x4, x2
    b.ne fail
    cmp x5, x3
    b.ne fail
.endm
_start:
    sub sp, sp, #288
    ptrue p0.b

    ADDR x1, src_h
    ld1h {z1.h}, p0/z, [x1]
    ADDR x3, fill_ee
    ld1b {z0.b}, p0/z, [x3]
    sqxtnb z0.b, z1.h
    add x4, sp, #0
    st1b {z0.b}, p0, [x4]
    CHECKQ 0, sqxtnb_b_exp

    ADDR x1, src_h
    ld1h {z1.h}, p0/z, [x1]
    ADDR x3, fill_ee
    ld1b {z0.b}, p0/z, [x3]
    sqxtnt z0.b, z1.h
    add x4, sp, #16
    st1b {z0.b}, p0, [x4]
    CHECKQ 16, sqxtnt_b_exp

    ADDR x1, src_h
    ld1h {z1.h}, p0/z, [x1]
    ADDR x3, fill_ee
    ld1b {z0.b}, p0/z, [x3]
    uqxtnb z0.b, z1.h
    add x4, sp, #32
    st1b {z0.b}, p0, [x4]
    CHECKQ 32, uqxtnb_b_exp

    ADDR x1, src_h
    ld1h {z1.h}, p0/z, [x1]
    ADDR x3, fill_ee
    ld1b {z0.b}, p0/z, [x3]
    uqxtnt z0.b, z1.h
    add x4, sp, #48
    st1b {z0.b}, p0, [x4]
    CHECKQ 48, uqxtnt_b_exp

    ADDR x1, src_h
    ld1h {z1.h}, p0/z, [x1]
    ADDR x3, fill_ee
    ld1b {z0.b}, p0/z, [x3]
    sqxtunb z0.b, z1.h
    add x4, sp, #64
    st1b {z0.b}, p0, [x4]
    CHECKQ 64, sqxtunb_b_exp

    ADDR x1, src_h
    ld1h {z1.h}, p0/z, [x1]
    ADDR x3, fill_ee
    ld1b {z0.b}, p0/z, [x3]
    sqxtunt z0.b, z1.h
    add x4, sp, #80
    st1b {z0.b}, p0, [x4]
    CHECKQ 80, sqxtunt_b_exp

    ADDR x1, src_s
    ld1w {z1.s}, p0/z, [x1]
    ADDR x3, fill_ee
    ld1b {z0.b}, p0/z, [x3]
    sqxtnb z0.h, z1.s
    add x4, sp, #96
    st1b {z0.b}, p0, [x4]
    CHECKQ 96, sqxtnb_h_exp

    ADDR x1, src_s
    ld1w {z1.s}, p0/z, [x1]
    ADDR x3, fill_ee
    ld1b {z0.b}, p0/z, [x3]
    sqxtnt z0.h, z1.s
    add x4, sp, #112
    st1b {z0.b}, p0, [x4]
    CHECKQ 112, sqxtnt_h_exp

    ADDR x1, src_d
    ld1d {z1.d}, p0/z, [x1]
    ADDR x3, fill_ee
    ld1b {z0.b}, p0/z, [x3]
    sqxtnb z0.s, z1.d
    add x4, sp, #128
    st1b {z0.b}, p0, [x4]
    CHECKQ 128, sqxtnb_s_exp

    ADDR x1, src_d
    ld1d {z1.d}, p0/z, [x1]
    ADDR x3, fill_11
    ld1b {z0.b}, p0/z, [x3]
    sqxtnt z0.s, z1.d
    add x4, sp, #144
    st1b {z0.b}, p0, [x4]
    CHECKQ 144, sqxtnt_s_exp

    add sp, sp, #288
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #94
    mov x8, #94
    svc #0
.section .data
.balign 16
fill_ee: .byte 0xee,0xee,0xee,0xee,0xee,0xee,0xee,0xee,0xee,0xee,0xee,0xee,0xee,0xee,0xee,0xee
.balign 16
fill_11: .byte 0x11,0x11,0x11,0x11,0x11,0x11,0x11,0x11,0x11,0x11,0x11,0x11,0x11,0x11,0x11,0x11
.balign 16
src_h: .hword 0,0xffff,127,128,0xff80,0xff7f,0x7fff,0x8000
.balign 16
src_s: .word 0,0x7fffffff,0x80000000,0xffffffff
.balign 16
src_d: .quad 0x7fffffffffffffff,0x8000000000000000
.balign 16
sqxtnb_b_exp: .byte 0x00,0x00,0xff,0x00,0x7f,0x00,0x7f,0x00,0x80,0x00,0x80,0x00,0x7f,0x00,0x80,0x00
.balign 16
sqxtnt_b_exp: .byte 0xee,0x00,0xee,0xff,0xee,0x7f,0xee,0x7f,0xee,0x80,0xee,0x80,0xee,0x7f,0xee,0x80
.balign 16
uqxtnb_b_exp: .byte 0x00,0x00,0xff,0x00,0x7f,0x00,0x80,0x00,0xff,0x00,0xff,0x00,0xff,0x00,0xff,0x00
.balign 16
uqxtnt_b_exp: .byte 0xee,0x00,0xee,0xff,0xee,0x7f,0xee,0x80,0xee,0xff,0xee,0xff,0xee,0xff,0xee,0xff
.balign 16
sqxtunb_b_exp: .byte 0x00,0x00,0x00,0x00,0x7f,0x00,0x80,0x00,0x00,0x00,0x00,0x00,0xff,0x00,0x00,0x00
.balign 16
sqxtunt_b_exp: .byte 0xee,0x00,0xee,0x00,0xee,0x7f,0xee,0x80,0xee,0x00,0xee,0x00,0xee,0xff,0xee,0x00
.balign 16
sqxtnb_h_exp: .byte 0x00,0x00,0x00,0x00,0xff,0x7f,0x00,0x00,0x00,0x80,0x00,0x00,0xff,0xff,0x00,0x00
.balign 16
sqxtnt_h_exp: .byte 0xee,0xee,0x00,0x00,0xee,0xee,0xff,0x7f,0xee,0xee,0x00,0x80,0xee,0xee,0xff,0xff
.balign 16
sqxtnb_s_exp: .byte 0xff,0xff,0xff,0x7f,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x80,0x00,0x00,0x00,0x00
.balign 16
sqxtnt_s_exp: .byte 0x11,0x11,0x11,0x11,0xff,0xff,0xff,0x7f,0x11,0x11,0x11,0x11,0x00,0x00,0x00,0x80
