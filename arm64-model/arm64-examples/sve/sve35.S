// SPDX-License-Identifier: Apache-2.0
// Exercises SVE2 narrowing right shifts SHRNB/SHRNT/RSHRNB/RSHRNT.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECKQ off, label
    ldr q7, [sp, #\off]
    str q7, [sp, #192]
    ADDR x10, \label
    ldr x4, [sp, #192]
    ldr x5, [sp, #200]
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

    ADDR x1, src_h
    ld1h {z1.h}, p0/z, [x1]
    ADDR x3, fill_ee
    ld1b {z0.b}, p0/z, [x3]
    shrnt z0.b, z1.h, #3
    add x4, sp, #0
    st1b {z0.b}, p0, [x4]
    CHECKQ 0, shrnt_b_exp

    ADDR x1, src_h
    ld1h {z1.h}, p0/z, [x1]
    ADDR x3, fill_ee
    ld1b {z0.b}, p0/z, [x3]
    shrnb z0.b, z1.h, #3
    add x4, sp, #16
    st1b {z0.b}, p0, [x4]
    CHECKQ 16, shrnb_b_exp

    ADDR x1, src_h
    ld1h {z1.h}, p0/z, [x1]
    ADDR x3, fill_ee
    ld1b {z0.b}, p0/z, [x3]
    rshrnt z0.b, z1.h, #3
    add x4, sp, #32
    st1b {z0.b}, p0, [x4]
    CHECKQ 32, rshrnt_b_exp

    ADDR x1, src_h
    ld1h {z1.h}, p0/z, [x1]
    ADDR x3, fill_ee
    ld1b {z0.b}, p0/z, [x3]
    rshrnb z0.b, z1.h, #3
    add x4, sp, #48
    st1b {z0.b}, p0, [x4]
    CHECKQ 48, rshrnb_b_exp

    ADDR x1, src_d
    ld1d {z1.d}, p0/z, [x1]
    ADDR x3, fill_11
    ld1b {z0.b}, p0/z, [x3]
    shrnt z0.s, z1.d, #7
    add x4, sp, #64
    st1b {z0.b}, p0, [x4]
    CHECKQ 64, shrnt_s_exp

    ADDR x1, src_d
    ld1d {z1.d}, p0/z, [x1]
    ADDR x3, fill_11
    ld1b {z0.b}, p0/z, [x3]
    shrnb z0.s, z1.d, #7
    add x4, sp, #80
    st1b {z0.b}, p0, [x4]
    CHECKQ 80, shrnb_s_exp

    ADDR x1, src_d
    ld1d {z1.d}, p0/z, [x1]
    ADDR x3, fill_11
    ld1b {z0.b}, p0/z, [x3]
    rshrnt z0.s, z1.d, #7
    add x4, sp, #96
    st1b {z0.b}, p0, [x4]
    CHECKQ 96, rshrnt_s_exp

    ADDR x1, src_d
    ld1d {z1.d}, p0/z, [x1]
    ADDR x3, fill_11
    ld1b {z0.b}, p0/z, [x3]
    rshrnb z0.s, z1.d, #7
    add x4, sp, #112
    st1b {z0.b}, p0, [x4]
    CHECKQ 112, rshrnb_s_exp

    add sp, sp, #256
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #93
    mov x8, #94
    svc #0
.section .data
.balign 16
fill_ee: .byte 0xee,0xee,0xee,0xee,0xee,0xee,0xee,0xee,0xee,0xee,0xee,0xee,0xee,0xee,0xee,0xee
.balign 16
fill_11: .byte 0x11,0x11,0x11,0x11,0x11,0x11,0x11,0x11,0x11,0x11,0x11,0x11,0x11,0x11,0x11,0x11
.balign 16
src_h: .hword 0,7,8,15,0x8000,0xffff,0x1234,0xabcd
.balign 16
src_d: .quad 0,0x80000000000000ff
.balign 16
shrnb_b_exp: .byte 0x00,0x00,0x00,0x00,0x01,0x00,0x01,0x00,0x00,0x00,0xff,0x00,0x46,0x00,0x79,0x00
.balign 16
shrnt_b_exp: .byte 0xee,0x00,0xee,0x00,0xee,0x01,0xee,0x01,0xee,0x00,0xee,0xff,0xee,0x46,0xee,0x79
.balign 16
rshrnb_b_exp: .byte 0x00,0x00,0x01,0x00,0x01,0x00,0x02,0x00,0x00,0x00,0x00,0x00,0x47,0x00,0x7a,0x00
.balign 16
rshrnt_b_exp: .byte 0xee,0x00,0xee,0x01,0xee,0x01,0xee,0x02,0xee,0x00,0xee,0x00,0xee,0x47,0xee,0x7a
.balign 16
shrnb_s_exp: .byte 0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x01,0x00,0x00,0x00,0x00,0x00,0x00,0x00
.balign 16
shrnt_s_exp: .byte 0x11,0x11,0x11,0x11,0x00,0x00,0x00,0x00,0x11,0x11,0x11,0x11,0x01,0x00,0x00,0x00
.balign 16
rshrnb_s_exp: .byte 0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x02,0x00,0x00,0x00,0x00,0x00,0x00,0x00
.balign 16
rshrnt_s_exp: .byte 0x11,0x11,0x11,0x11,0x00,0x00,0x00,0x00,0x11,0x11,0x11,0x11,0x02,0x00,0x00,0x00
