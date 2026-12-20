// SPDX-License-Identifier: Apache-2.0
// SVE/SVE2 permute, select, predicate count, VL scalar arithmetic, saturating arithmetic
// and widening unpack.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECKQ label
    ldr q7, [sp, #0]
    str q7, [sp, #128]
    ADDR x10, \label
    ldr x4, [sp, #128]
    ldr x5, [sp, #136]
    ldr x2, [x10, #0]
    ldr x3, [x10, #8]
    cmp x4, x2
    b.ne fail
    cmp x5, x3
    b.ne fail
.endm
_start:
    sub sp, sp, #256

    // Byte-lane permutes and reverse.
    ptrue p0.b
    ADDR x1, in1
    ADDR x2, in2
    ld1b {z1.b}, p0/z, [x1]
    ld1b {z2.b}, p0/z, [x2]

    zip1 z0.b, z1.b, z2.b
    st1b {z0.b}, p0, [sp]
    CHECKQ zip1_b
    zip2 z0.b, z1.b, z2.b
    st1b {z0.b}, p0, [sp]
    CHECKQ zip2_b
    uzp1 z0.b, z1.b, z2.b
    st1b {z0.b}, p0, [sp]
    CHECKQ uzp1_b
    uzp2 z0.b, z1.b, z2.b
    st1b {z0.b}, p0, [sp]
    CHECKQ uzp2_b
    trn1 z0.b, z1.b, z2.b
    st1b {z0.b}, p0, [sp]
    CHECKQ trn1_b
    trn2 z0.b, z1.b, z2.b
    st1b {z0.b}, p0, [sp]
    CHECKQ trn2_b
    rev z0.b, z1.b
    st1b {z0.b}, p0, [sp]
    CHECKQ rev_b

    // 16-bit UZP1 and REV.
    ptrue p1.h
    ADDR x1, hin1
    ADDR x2, hin2
    ld1h {z1.h}, p1/z, [x1]
    ld1h {z2.h}, p1/z, [x2]
    uzp1 z0.h, z1.h, z2.h
    st1h {z0.h}, p1, [sp]
    CHECKQ uzp1_h
    rev z0.h, z1.h
    st1h {z0.h}, p1, [sp]
    CHECKQ rev_h

    // 32-bit ZIP1 and REV.
    ptrue p2.s
    ADDR x1, win1
    ADDR x2, win2
    ld1w {z1.s}, p2/z, [x1]
    ld1w {z2.s}, p2/z, [x2]
    zip1 z0.s, z1.s, z2.s
    st1w {z0.s}, p2, [sp]
    CHECKQ zip1_s
    rev z0.s, z1.s
    st1w {z0.s}, p2, [sp]
    CHECKQ rev_s

    // Predicated SEL: active lanes take Zn, inactive take Zm.
    ptrue p0.b
    ADDR x1, in1
    ADDR x2, in2
    ld1b {z1.b}, p0/z, [x1]
    ld1b {z2.b}, p0/z, [x2]
    mov x5, #3
    whilelo p1.b, xzr, x5
    sel z0.b, p1, z1.b, z2.b
    st1b {z0.b}, p0, [sp]
    CHECKQ sel_b

    // SEL with 32-bit predicate pattern vl2.
    ptrue p3.s
    ADDR x1, win1
    ADDR x2, win2
    ld1w {z1.s}, p3/z, [x1]
    ld1w {z2.s}, p3/z, [x2]
    ptrue p2.s, vl2
    sel z0.s, p2, z1.s, z2.s
    st1w {z0.s}, p3, [sp]
    CHECKQ sel_s

    // CNTP counts active elements under a governing predicate.
    ptrue p0.b
    ptrue p1.s, vl2
    mov x5, #5
    whilelo p2.b, xzr, x5
    cntp x0, p0, p2.b
    cmp x0, #5
    b.ne fail
    cntp x1, p0, p1.s
    cmp x1, #2
    b.ne fail
    cntp x2, p2, p1.s
    cmp x2, #2
    b.ne fail
    cntp x3, p1, p2.b
    cmp x3, #2
    b.ne fail

    // RDVL and ADDVL at VL=128 bits (16 bytes).
    rdvl x0, #1
    cmp x0, #16
    b.ne fail
    rdvl x1, #2
    cmp x1, #32
    b.ne fail
    rdvl x2, #-1
    cmn x2, #16
    b.ne fail
    rdvl x3, #31
    cmp x3, #496
    b.ne fail
    rdvl x4, #-32
    mov x5, #512
    cmn x4, x5
    b.ne fail
    mov x10, #100
    addvl x6, x10, #2
    cmp x6, #132
    b.ne fail
    addvl x7, x10, #-3
    cmp x7, #52
    b.ne fail

    // SVE2 saturating arithmetic.
    ptrue p0.b
    ADDR x1, sq_a
    ADDR x2, sq_b
    ld1b {z1.b}, p0/z, [x1]
    ld1b {z2.b}, p0/z, [x2]
    sqadd z0.b, z1.b, z2.b
    st1b {z0.b}, p0, [sp]
    CHECKQ sqadd_b

    ptrue p1.h
    ADDR x1, uq_a
    ADDR x2, uq_b
    ld1h {z1.h}, p1/z, [x1]
    ld1h {z2.h}, p1/z, [x2]
    uqadd z0.h, z1.h, z2.h
    st1h {z0.h}, p1, [sp]
    CHECKQ uqadd_h

    ptrue p2.s
    ADDR x1, sqs_a
    ADDR x2, sqs_b
    ld1w {z1.s}, p2/z, [x1]
    ld1w {z2.s}, p2/z, [x2]
    sqsub z0.s, z1.s, z2.s
    st1w {z0.s}, p2, [sp]
    CHECKQ sqsub_s

    ptrue p3.d
    ADDR x1, uqd_a
    ADDR x2, uqd_b
    ld1d {z1.d}, p3/z, [x1]
    ld1d {z2.d}, p3/z, [x2]
    uqsub z0.d, z1.d, z2.d
    st1d {z0.d}, p3, [sp]
    CHECKQ uqsub_d

    // SVE2 widening unpack (signed/unsigned, low/high) and 16->32 widening.
    ptrue p0.b
    ADDR x1, unpk_src
    ld1b {z1.b}, p0/z, [x1]
    ptrue p1.h
    sunpklo z0.h, z1.b
    st1h {z0.h}, p1, [sp]
    CHECKQ sunpklo_h
    sunpkhi z0.h, z1.b
    st1h {z0.h}, p1, [sp]
    CHECKQ sunpkhi_h
    uunpklo z0.h, z1.b
    st1h {z0.h}, p1, [sp]
    CHECKQ uunpklo_h
    uunpkhi z0.h, z1.b
    st1h {z0.h}, p1, [sp]
    CHECKQ uunpkhi_h

    ptrue p2.s
    ADDR x1, unpk_hsrc
    ld1h {z1.h}, p1/z, [x1]
    sunpklo z0.s, z1.h
    st1w {z0.s}, p2, [sp]
    CHECKQ sunpklo_s

    add sp, sp, #256
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #61
    mov x8, #94
    svc #0
.section .data
.balign 16
in1: .byte 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
in2: .byte 16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
zip1_b: .byte 0,16,1,17,2,18,3,19,4,20,5,21,6,22,7,23
zip2_b: .byte 8,24,9,25,10,26,11,27,12,28,13,29,14,30,15,31
uzp1_b: .byte 0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30
uzp2_b: .byte 1,3,5,7,9,11,13,15,17,19,21,23,25,27,29,31
trn1_b: .byte 0,16,2,18,4,20,6,22,8,24,10,26,12,28,14,30
trn2_b: .byte 1,17,3,19,5,21,7,23,9,25,11,27,13,29,15,31
rev_b: .byte 15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0
sel_b: .byte 0,1,2,19,20,21,22,23,24,25,26,27,28,29,30,31
.balign 16
hin1: .hword 1,2,3,4,5,6,7,8
hin2: .hword 9,10,11,12,13,14,15,16
uzp1_h: .hword 1,3,5,7,9,11,13,15
rev_h: .hword 8,7,6,5,4,3,2,1
.balign 16
win1: .word 1,2,3,4
win2: .word 5,6,7,8
zip1_s: .word 1,5,2,6
rev_s: .word 4,3,2,1
sel_s: .word 1,2,7,8
.balign 16
sq_a: .byte 0x7f,0x80,0xff,0x01,0x50,0x00,0xfe,0x7f,0x10,0x20,0xef,0x80,0x7f,0x01,0x90,0x7e
sq_b: .byte 0x01,0xff,0x02,0x7f,0x50,0x00,0x02,0x7f,0x70,0xe0,0x20,0x80,0x80,0x80,0x80,0x02
sqadd_b: .byte 0x7f,0x80,0x01,0x7f,0x7f,0x00,0x00,0x7f,0x7f,0x00,0x0f,0x80,0xff,0x81,0x80,0x7f
.balign 16
uq_a: .hword 0xffff,0x8000,0x0001,0x1234,0x7fff,0x0000,0xff00,0x4000
uq_b: .hword 0x0001,0x8000,0xffff,0x0001,0x8000,0x1234,0x0100,0xc000
uqadd_h: .hword 0xffff,0xffff,0xffff,0x1235,0xffff,0x1234,0xffff,0xffff
.balign 16
sqs_a: .word 0x80000000,0x7fffffff,5,0xffffffff
sqs_b: .word 1,0xffffffff,10,1
sqsub_s: .word 0x80000000,0x7fffffff,0xfffffffb,0xfffffffe
.balign 16
uqd_a: .quad 0x7fffffffffffffff,0x8000000000000000
uqd_b: .quad 1,0x8000000000000000
uqsub_d: .quad 0x7ffffffffffffffe,0
.balign 16
unpk_src: .byte 0x80,0x7f,0xff,0x00,0x01,0xfe,0x02,0xfd,0x81,0x7e,0x7f,0x80,0x12,0x34,0x56,0x78
sunpklo_h: .hword 0xff80,0x007f,0xffff,0x0000,0x0001,0xfffe,0x0002,0xfffd,0,0,0,0,0,0,0,0
sunpkhi_h: .hword 0xff81,0x007e,0x007f,0xff80,0x0012,0x0034,0x0056,0x0078,0,0,0,0,0,0,0,0
uunpklo_h: .hword 0x0080,0x007f,0x00ff,0x0000,0x0001,0x00fe,0x0002,0x00fd,0,0,0,0,0,0,0,0
uunpkhi_h: .hword 0x0081,0x007e,0x007f,0x0080,0x0012,0x0034,0x0056,0x0078,0,0,0,0,0,0,0,0
.balign 16
unpk_hsrc: .hword 0x8000,0x7fff,0xffff,0x1234,0,0,0,0
sunpklo_s: .word 0xffff8000,0x00007fff,0xffffffff,0x00001234,0,0,0,0
