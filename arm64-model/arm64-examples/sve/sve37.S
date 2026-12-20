// SPDX-License-Identifier: Apache-2.0
// Exercises SVE2 add high narrow ADDHNB/ADDHNT/RADDHNB/RADDHNT.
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

    ADDR x1, src_a_h
    ld1h {z1.h}, p0/z, [x1]
    ADDR x2, src_b_h
    ld1h {z2.h}, p0/z, [x2]
    ADDR x3, fill_ee
    ld1b {z0.b}, p0/z, [x3]
    addhnb z0.b, z1.h, z2.h
    add x4, sp, #0
    st1b {z0.b}, p0, [x4]
    CHECKQ 0, addhnb_b_exp

    ADDR x1, src_a_h
    ld1h {z1.h}, p0/z, [x1]
    ADDR x2, src_b_h
    ld1h {z2.h}, p0/z, [x2]
    ADDR x3, fill_ee
    ld1b {z0.b}, p0/z, [x3]
    addhnt z0.b, z1.h, z2.h
    add x4, sp, #16
    st1b {z0.b}, p0, [x4]
    CHECKQ 16, addhnt_b_exp

    ADDR x1, src_a_h
    ld1h {z1.h}, p0/z, [x1]
    ADDR x2, src_b_h
    ld1h {z2.h}, p0/z, [x2]
    ADDR x3, fill_ee
    ld1b {z0.b}, p0/z, [x3]
    raddhnb z0.b, z1.h, z2.h
    add x4, sp, #32
    st1b {z0.b}, p0, [x4]
    CHECKQ 32, raddhnb_b_exp

    ADDR x1, src_a_h
    ld1h {z1.h}, p0/z, [x1]
    ADDR x2, src_b_h
    ld1h {z2.h}, p0/z, [x2]
    ADDR x3, fill_ee
    ld1b {z0.b}, p0/z, [x3]
    raddhnt z0.b, z1.h, z2.h
    add x4, sp, #48
    st1b {z0.b}, p0, [x4]
    CHECKQ 48, raddhnt_b_exp

    ADDR x1, src_a_s
    ld1w {z1.s}, p0/z, [x1]
    ADDR x2, src_b_s
    ld1w {z2.s}, p0/z, [x2]
    ADDR x3, fill_ee
    ld1b {z0.b}, p0/z, [x3]
    addhnb z0.h, z1.s, z2.s
    add x4, sp, #64
    st1b {z0.b}, p0, [x4]
    CHECKQ 64, addhnb_h_exp

    ADDR x1, src_a_s
    ld1w {z1.s}, p0/z, [x1]
    ADDR x2, src_b_s
    ld1w {z2.s}, p0/z, [x2]
    ADDR x3, fill_ee
    ld1b {z0.b}, p0/z, [x3]
    addhnt z0.h, z1.s, z2.s
    add x4, sp, #80
    st1b {z0.b}, p0, [x4]
    CHECKQ 80, addhnt_h_exp

    ADDR x1, src_a_s
    ld1w {z1.s}, p0/z, [x1]
    ADDR x2, src_b_s
    ld1w {z2.s}, p0/z, [x2]
    ADDR x3, fill_ee
    ld1b {z0.b}, p0/z, [x3]
    raddhnb z0.h, z1.s, z2.s
    add x4, sp, #96
    st1b {z0.b}, p0, [x4]
    CHECKQ 96, raddhnb_h_exp

    ADDR x1, src_a_s
    ld1w {z1.s}, p0/z, [x1]
    ADDR x2, src_b_s
    ld1w {z2.s}, p0/z, [x2]
    ADDR x3, fill_ee
    ld1b {z0.b}, p0/z, [x3]
    raddhnt z0.h, z1.s, z2.s
    add x4, sp, #112
    st1b {z0.b}, p0, [x4]
    CHECKQ 112, raddhnt_h_exp

    ADDR x1, src_a_d
    ld1d {z1.d}, p0/z, [x1]
    ADDR x2, src_b_d
    ld1d {z2.d}, p0/z, [x2]
    ADDR x3, fill_ee
    ld1b {z0.b}, p0/z, [x3]
    addhnb z0.s, z1.d, z2.d
    add x4, sp, #128
    st1b {z0.b}, p0, [x4]
    CHECKQ 128, addhnb_s_exp

    ADDR x1, src_a_d
    ld1d {z1.d}, p0/z, [x1]
    ADDR x2, src_b_d
    ld1d {z2.d}, p0/z, [x2]
    ADDR x3, fill_11
    ld1b {z0.b}, p0/z, [x3]
    addhnt z0.s, z1.d, z2.d
    add x4, sp, #144
    st1b {z0.b}, p0, [x4]
    CHECKQ 144, addhnt_s_exp

    ADDR x1, src_a_d
    ld1d {z1.d}, p0/z, [x1]
    ADDR x2, src_b_d
    ld1d {z2.d}, p0/z, [x2]
    ADDR x3, fill_ee
    ld1b {z0.b}, p0/z, [x3]
    raddhnb z0.s, z1.d, z2.d
    add x4, sp, #160
    st1b {z0.b}, p0, [x4]
    CHECKQ 160, raddhnb_s_exp

    ADDR x1, src_a_d
    ld1d {z1.d}, p0/z, [x1]
    ADDR x2, src_b_d
    ld1d {z2.d}, p0/z, [x2]
    ADDR x3, fill_11
    ld1b {z0.b}, p0/z, [x3]
    raddhnt z0.s, z1.d, z2.d
    add x4, sp, #176
    st1b {z0.b}, p0, [x4]
    CHECKQ 176, raddhnt_s_exp

    add sp, sp, #288
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #95
    mov x8, #94
    svc #0
.section .data
.balign 16
fill_ee: .byte 0xee,0xee,0xee,0xee,0xee,0xee,0xee,0xee,0xee,0xee,0xee,0xee,0xee,0xee,0xee,0xee
.balign 16
fill_11: .byte 0x11,0x11,0x11,0x11,0x11,0x11,0x11,0x11,0x11,0x11,0x11,0x11,0x11,0x11,0x11,0x11
.balign 16
src_a_h: .hword 0,1,0x7fff,0x8000,0xffff,0x0100,0x0080,0x0180
.balign 16
src_b_h: .hword 0,0xffff,0x7fff,0x8000,0x0001,0xff00,0xff80,0x007f
.balign 16
src_a_s: .word 0,0x0000ffff,0x7fffffff,0x80008000
.balign 16
src_b_s: .word 0,1,0x7fffffff,0x00008000
.balign 16
src_a_d: .quad 0,0x00000000ffffffff
.balign 16
src_b_d: .quad 0,0x0000000100000000
.balign 16
addhnb_b_exp: .byte 0x00,0x00,0x00,0x00,0xff,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x01,0x00
.balign 16
addhnt_b_exp: .byte 0xee,0x00,0xee,0x00,0xee,0xff,0xee,0x00,0xee,0x00,0xee,0x00,0xee,0x00,0xee,0x01
.balign 16
raddhnb_b_exp: .byte 0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x02,0x00
.balign 16
raddhnt_b_exp: .byte 0xee,0x00,0xee,0x00,0xee,0x00,0xee,0x00,0xee,0x00,0xee,0x00,0xee,0x00,0xee,0x02
.balign 16
addhnb_h_exp: .byte 0x00,0x00,0x00,0x00,0x01,0x00,0x00,0x00,0xff,0xff,0x00,0x00,0x01,0x80,0x00,0x00
.balign 16
addhnt_h_exp: .byte 0xee,0xee,0x00,0x00,0xee,0xee,0x01,0x00,0xee,0xee,0xff,0xff,0xee,0xee,0x01,0x80
.balign 16
raddhnb_h_exp: .byte 0x00,0x00,0x00,0x00,0x01,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x01,0x80,0x00,0x00
.balign 16
raddhnt_h_exp: .byte 0xee,0xee,0x00,0x00,0xee,0xee,0x01,0x00,0xee,0xee,0x00,0x00,0xee,0xee,0x01,0x80
.balign 16
addhnb_s_exp: .byte 0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x01,0x00,0x00,0x00,0x00,0x00,0x00,0x00
.balign 16
addhnt_s_exp: .byte 0x11,0x11,0x11,0x11,0x00,0x00,0x00,0x00,0x11,0x11,0x11,0x11,0x01,0x00,0x00,0x00
.balign 16
raddhnb_s_exp: .byte 0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x02,0x00,0x00,0x00,0x00,0x00,0x00,0x00
.balign 16
raddhnt_s_exp: .byte 0x11,0x11,0x11,0x11,0x00,0x00,0x00,0x00,0x11,0x11,0x11,0x11,0x02,0x00,0x00,0x00
