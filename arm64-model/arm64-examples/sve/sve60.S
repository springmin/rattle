// SPDX-License-Identifier: Apache-2.0
// Exercises SVE2 non-saturating narrowing right shifts SHRNB/T and RSHRNB/T for H<-S.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECKQ off, label
    ldr q7, [sp, #\off]
    str q7, [sp, #96]
    ADDR x10, \label
    ldr x4, [sp, #96]
    ldr x5, [sp, #104]
    ldr x2, [x10, #0]
    ldr x3, [x10, #8]
    cmp x4, x2
    b.ne fail
    cmp x5, x3
    b.ne fail
.endm
_start:
    sub sp, sp, #128
    ptrue p0.b

    ADDR x1, dest
    ld1b {z0.b}, p0/z, [x1]
    ADDR x2, src
    ld1w {z1.s}, p0/z, [x2]
    shrnb z0.h, z1.s, #5
    add x4, sp, #0
    st1b {z0.b}, p0, [x4]
    CHECKQ 0, shrnb_h_exp
    ADDR x1, dest
    ld1b {z0.b}, p0/z, [x1]
    ADDR x2, src
    ld1w {z1.s}, p0/z, [x2]
    shrnt z0.h, z1.s, #5
    add x4, sp, #16
    st1b {z0.b}, p0, [x4]
    CHECKQ 16, shrnt_h_exp
    ADDR x1, dest
    ld1b {z0.b}, p0/z, [x1]
    ADDR x2, src
    ld1w {z1.s}, p0/z, [x2]
    rshrnb z0.h, z1.s, #5
    add x4, sp, #32
    st1b {z0.b}, p0, [x4]
    CHECKQ 32, rshrnb_h_exp
    ADDR x1, dest
    ld1b {z0.b}, p0/z, [x1]
    ADDR x2, src
    ld1w {z1.s}, p0/z, [x2]
    rshrnt z0.h, z1.s, #5
    add x4, sp, #48
    st1b {z0.b}, p0, [x4]
    CHECKQ 48, rshrnt_h_exp
    ADDR x1, dest
    ld1b {z0.b}, p0/z, [x1]
    ADDR x2, src
    ld1w {z1.s}, p0/z, [x2]
    shrnt z0.h, z1.s, #16
    add x4, sp, #64
    st1b {z0.b}, p0, [x4]
    CHECKQ 64, shrnt_h16_exp
    add sp, sp, #128
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #118
    mov x8, #94
    svc #0
.section .data
.balign 16
dest: .byte 0xa0,0xa1,0xa2,0xa3,0xa4,0xa5,0xa6,0xa7,0xa8,0xa9,0xaa,0xab,0xac,0xad,0xae,0xaf
.balign 16
src: .byte 0xff,0x7f,0x00,0x80,0x78,0x56,0x34,0x12,0x01,0x00,0xff,0xff,0xfe,0xff,0x01,0x00
.balign 16
shrnb_h_exp: .byte 0xff,0x03,0x00,0x00,0xb3,0xa2,0x00,0x00,0x00,0xf8,0x00,0x00,0xff,0x0f,0x00,0x00
.balign 16
shrnt_h_exp: .byte 0xa0,0xa1,0xff,0x03,0xa4,0xa5,0xb3,0xa2,0xa8,0xa9,0x00,0xf8,0xac,0xad,0xff,0x0f
.balign 16
rshrnb_h_exp: .byte 0x00,0x04,0x00,0x00,0xb4,0xa2,0x00,0x00,0x00,0xf8,0x00,0x00,0x00,0x10,0x00,0x00
.balign 16
rshrnt_h_exp: .byte 0xa0,0xa1,0x00,0x04,0xa4,0xa5,0xb4,0xa2,0xa8,0xa9,0x00,0xf8,0xac,0xad,0x00,0x10
.balign 16
shrnt_h16_exp: .byte 0xa0,0xa1,0x00,0x80,0xa4,0xa5,0x34,0x12,0xa8,0xa9,0xff,0xff,0xac,0xad,0x01,0x00
