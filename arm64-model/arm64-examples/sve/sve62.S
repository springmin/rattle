// SPDX-License-Identifier: Apache-2.0
// Exercises SVE predicate permutation ZIP1/2, UZP1/2, TRN1/2 and REV.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECKQ off, label
    ldr q7, [sp, #\off]
    str q7, [sp, #544]
    ADDR x10, \label
    ldr x4, [sp, #544]
    ldr x5, [sp, #552]
    ldr x2, [x10, #0]
    ldr x3, [x10, #8]
    cmp x4, x2
    b.ne fail
    cmp x5, x3
    b.ne fail
.endm
_start:
    sub sp, sp, #560
    ptrue p0.b
    ADDR x1, ones
    ld1b {z1.b}, p0/z, [x1]
    ADDR x1, zeros
    ld1b {z2.b}, p0/z, [x1]

    // p1 = 0x79FF: runs [0,9) and [11,15).
    pfalse p1.b
    mov x4, #9
    whilelo p15.b, xzr, x4
    eor p1.b, p0/z, p1.b, p15.b
    mov x4, #15
    whilelo p15.b, xzr, x4
    eor p1.b, p0/z, p1.b, p15.b
    mov x4, #11
    whilelo p15.b, xzr, x4
    eor p1.b, p0/z, p1.b, p15.b

    // p2 = 0x1FC0: run [6,13).
    pfalse p2.b
    mov x4, #13
    whilelo p15.b, xzr, x4
    eor p2.b, p0/z, p2.b, p15.b
    mov x4, #6
    whilelo p15.b, xzr, x4
    eor p2.b, p0/z, p2.b, p15.b

    zip1 p3.b, p1.b, p2.b
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #0
    st1b {z0.b}, p0, [x4]
    CHECKQ 0, zip1_b_exp
    zip1 p3.h, p1.h, p2.h
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #16
    st1b {z0.b}, p0, [x4]
    CHECKQ 16, zip1_h_exp
    zip1 p3.s, p1.s, p2.s
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #32
    st1b {z0.b}, p0, [x4]
    CHECKQ 32, zip1_s_exp
    zip1 p3.d, p1.d, p2.d
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #48
    st1b {z0.b}, p0, [x4]
    CHECKQ 48, zip1_d_exp
    zip2 p3.b, p1.b, p2.b
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #64
    st1b {z0.b}, p0, [x4]
    CHECKQ 64, zip2_b_exp
    zip2 p3.h, p1.h, p2.h
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #80
    st1b {z0.b}, p0, [x4]
    CHECKQ 80, zip2_h_exp
    zip2 p3.s, p1.s, p2.s
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #96
    st1b {z0.b}, p0, [x4]
    CHECKQ 96, zip2_s_exp
    zip2 p3.d, p1.d, p2.d
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #112
    st1b {z0.b}, p0, [x4]
    CHECKQ 112, zip2_d_exp
    uzp1 p3.b, p1.b, p2.b
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #128
    st1b {z0.b}, p0, [x4]
    CHECKQ 128, uzp1_b_exp
    uzp1 p3.h, p1.h, p2.h
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #144
    st1b {z0.b}, p0, [x4]
    CHECKQ 144, uzp1_h_exp
    uzp1 p3.s, p1.s, p2.s
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #160
    st1b {z0.b}, p0, [x4]
    CHECKQ 160, uzp1_s_exp
    uzp1 p3.d, p1.d, p2.d
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #176
    st1b {z0.b}, p0, [x4]
    CHECKQ 176, uzp1_d_exp
    uzp2 p3.b, p1.b, p2.b
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #192
    st1b {z0.b}, p0, [x4]
    CHECKQ 192, uzp2_b_exp
    uzp2 p3.h, p1.h, p2.h
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #208
    st1b {z0.b}, p0, [x4]
    CHECKQ 208, uzp2_h_exp
    uzp2 p3.s, p1.s, p2.s
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #224
    st1b {z0.b}, p0, [x4]
    CHECKQ 224, uzp2_s_exp
    uzp2 p3.d, p1.d, p2.d
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #240
    st1b {z0.b}, p0, [x4]
    CHECKQ 240, uzp2_d_exp
    trn1 p3.b, p1.b, p2.b
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #256
    st1b {z0.b}, p0, [x4]
    CHECKQ 256, trn1_b_exp
    trn1 p3.h, p1.h, p2.h
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #272
    st1b {z0.b}, p0, [x4]
    CHECKQ 272, trn1_h_exp
    trn1 p3.s, p1.s, p2.s
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #288
    st1b {z0.b}, p0, [x4]
    CHECKQ 288, trn1_s_exp
    trn1 p3.d, p1.d, p2.d
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #304
    st1b {z0.b}, p0, [x4]
    CHECKQ 304, trn1_d_exp
    trn2 p3.b, p1.b, p2.b
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #320
    st1b {z0.b}, p0, [x4]
    CHECKQ 320, trn2_b_exp
    trn2 p3.h, p1.h, p2.h
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #336
    st1b {z0.b}, p0, [x4]
    CHECKQ 336, trn2_h_exp
    trn2 p3.s, p1.s, p2.s
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #352
    st1b {z0.b}, p0, [x4]
    CHECKQ 352, trn2_s_exp
    trn2 p3.d, p1.d, p2.d
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #368
    st1b {z0.b}, p0, [x4]
    CHECKQ 368, trn2_d_exp
    rev p3.b, p1.b
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #384
    st1b {z0.b}, p0, [x4]
    CHECKQ 384, rev_b_exp
    rev p3.h, p1.h
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #400
    st1b {z0.b}, p0, [x4]
    CHECKQ 400, rev_h_exp
    rev p3.s, p1.s
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #416
    st1b {z0.b}, p0, [x4]
    CHECKQ 416, rev_s_exp
    rev p3.d, p1.d
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #432
    st1b {z0.b}, p0, [x4]
    CHECKQ 432, rev_d_exp
    add sp, sp, #560
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #114
    mov x8, #94
    svc #0
.section .data
.balign 16
ones: .byte 1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1
.balign 16
zeros: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
zip1_b_exp: .byte 1,0,1,0,1,0,1,0,1,0,1,0,1,1,1,1
.balign 16
zip1_h_exp: .byte 1,1,0,0,1,1,0,0,1,1,0,0,1,1,1,1
.balign 16
zip1_s_exp: .byte 1,1,1,1,0,0,0,0,1,1,1,1,0,0,1,1
.balign 16
zip1_d_exp: .byte 1,1,1,1,1,1,1,1,0,0,0,0,0,0,1,1
.balign 16
zip2_b_exp: .byte 1,1,0,1,0,1,1,1,1,1,1,0,1,0,0,0
.balign 16
zip2_h_exp: .byte 1,0,1,1,0,1,1,1,1,1,1,0,1,0,0,0
.balign 16
zip2_s_exp: .byte 1,0,0,1,1,1,1,1,1,1,1,0,1,0,0,0
.balign 16
zip2_d_exp: .byte 1,0,0,1,1,1,1,0,1,1,1,1,1,0,0,0
.balign 16
uzp1_b_exp: .byte 1,1,1,1,1,0,1,1,0,0,0,1,1,1,1,0
.balign 16
uzp1_h_exp: .byte 1,1,1,1,1,0,1,1,0,0,0,0,1,1,1,0
.balign 16
uzp1_s_exp: .byte 1,1,1,1,1,0,0,1,0,0,0,0,1,1,1,1
.balign 16
uzp1_d_exp: .byte 1,1,1,1,1,1,1,1,0,0,0,0,0,0,1,1
.balign 16
uzp2_b_exp: .byte 1,1,1,1,0,1,1,0,0,0,0,1,1,1,0,0
.balign 16
uzp2_h_exp: .byte 1,1,1,1,0,1,1,0,0,0,1,1,1,1,0,0
.balign 16
uzp2_s_exp: .byte 1,1,1,1,1,1,1,0,0,0,1,1,1,0,0,0
.balign 16
uzp2_d_exp: .byte 1,0,0,1,1,1,1,0,1,1,1,1,1,0,0,0
.balign 16
trn1_b_exp: .byte 1,0,1,0,1,0,1,1,1,1,0,1,1,1,1,0
.balign 16
trn1_h_exp: .byte 1,1,0,0,1,1,0,0,1,0,1,1,1,1,1,0
.balign 16
trn1_s_exp: .byte 1,1,1,1,0,0,0,0,1,0,0,1,1,1,1,1
.balign 16
trn1_d_exp: .byte 1,1,1,1,1,1,1,1,0,0,0,0,0,0,1,1
.balign 16
trn2_b_exp: .byte 1,0,1,0,1,0,1,1,0,1,1,1,1,0,0,0
.balign 16
trn2_h_exp: .byte 1,1,0,0,1,1,1,1,0,1,1,1,1,0,0,0
.balign 16
trn2_s_exp: .byte 1,1,1,1,0,0,1,1,1,1,1,0,1,0,0,0
.balign 16
trn2_d_exp: .byte 1,0,0,1,1,1,1,0,1,1,1,1,1,0,0,0
.balign 16
rev_b_exp: .byte 0,1,1,1,1,0,0,1,1,1,1,1,1,1,1,1
.balign 16
rev_h_exp: .byte 1,0,1,1,0,1,1,0,1,1,1,1,1,1,1,1
.balign 16
rev_s_exp: .byte 1,1,1,0,1,0,0,1,1,1,1,1,1,1,1,1
.balign 16
rev_d_exp: .byte 1,0,0,1,1,1,1,0,1,1,1,1,1,1,1,1
