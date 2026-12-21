// SPDX-License-Identifier: Apache-2.0
// Exercises SME2 SMOPA/UMOPA/SUMOPA/USMOPA outer-product accumulate into ZA tiles.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECKQ_MEM off, label
    ldr q7, [sp, #\off]
    str q7, [sp, #80]
    ADDR x10, \label
    ldr x4, [sp, #80]
    ldr x5, [sp, #88]
    ldr x2, [x10, #0]
    ldr x3, [x10, #8]
    cmp x4, x2
    b.ne fail
    cmp x5, x3
    b.ne fail
.endm
.macro CHECK_ROW idx, label
    mova z0.s, p1/m, za0h.s[w12, #\idx]
    st1w {z0.s}, p1, [sp]
    CHECKQ_MEM 0, \label
.endm
_start:
    sub sp, sp, #128
    mov w12, #0
    smstart
    ptrue p0.b
    ptrue p1.s

    // SMOPA .B: A=1..16, B=all ones -> row sums 10,26,42,58 in every column.
    ADDR x1, a16
    ld1b {z2.b}, p0/z, [x1]
    ADDR x2, bones
    ld1b {z3.b}, p0/z, [x2]
    zero {za}
    smopa za0.s, p0/m, p0/m, z2.b, z3.b
    CHECK_ROW 0, mopa_row0
    CHECK_ROW 1, mopa_row1
    CHECK_ROW 2, mopa_row2
    CHECK_ROW 3, mopa_row3

    // Signed vs unsigned with high-bit bytes: -1..-16 times +1.
    ADDR x1, aneg
    ld1b {z2.b}, p0/z, [x1]
    zero {za}
    smopa za0.s, p0/m, p0/m, z2.b, z3.b
    CHECK_ROW 0, smopa_nr0
    CHECK_ROW 1, smopa_nr1
    CHECK_ROW 2, smopa_nr2
    CHECK_ROW 3, smopa_nr3
    zero {za}
    umopa za0.s, p0/m, p0/m, z2.b, z3.b
    CHECK_ROW 0, umopa_nr0
    CHECK_ROW 1, umopa_nr1
    CHECK_ROW 2, umopa_nr2
    CHECK_ROW 3, umopa_nr3

    // Mixed signed/unsigned: A=1, B=0xff (255 unsigned or -1 signed).
    ADDR x1, bones
    ld1b {z4.b}, p0/z, [x1]
    ADDR x2, bneg
    ld1b {z5.b}, p0/z, [x2]
    zero {za}
    sumopa za0.s, p0/m, p0/m, z4.b, z5.b
    CHECK_ROW 0, sumopa_row0
    CHECK_ROW 3, sumopa_row3
    zero {za}
    usmopa za0.s, p0/m, p0/m, z4.b, z5.b
    CHECK_ROW 0, usmopa_row0
    CHECK_ROW 3, usmopa_row3

    // SMOPA .H: two halfword products per 32-bit element.
    ptrue p2.h
    ADDR x1, ah
    ld1h {z6.h}, p2/z, [x1]
    ADDR x2, bones_h
    ld1h {z7.h}, p2/z, [x2]
    zero {za}
    .word 0xA08748C8          // smopa za0.s, p2/m, p2/m, z6.h, z7.h
    CHECK_ROW 0, mopah_row0
    CHECK_ROW 1, mopah_row1
    CHECK_ROW 2, mopah_row2
    CHECK_ROW 3, mopah_row3

    smstop
    add sp, sp, #128
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #54
    mov x8, #94
    svc #0
.section .data
.balign 16
a16: .byte 1,2,3,4, 5,6,7,8, 9,10,11,12, 13,14,15,16
.balign 16
aneg: .byte 0xff,0xfe,0xfd,0xfc, 0xfb,0xfa,0xf9,0xf8, 0xf7,0xf6,0xf5,0xf4, 0xf3,0xf2,0xf1,0xf0
.balign 16
bones: .byte 1,1,1,1, 1,1,1,1, 1,1,1,1, 1,1,1,1
.balign 16
bneg: .byte 0xff,0xff,0xff,0xff, 0xff,0xff,0xff,0xff, 0xff,0xff,0xff,0xff, 0xff,0xff,0xff,0xff
.balign 16
ah: .hword 1,2,3,4,5,6,7,8
.balign 16
bones_h: .hword 1,1,1,1,1,1,1,1
.balign 16
mopa_row0: .word 10,10,10,10
.balign 16
mopa_row1: .word 26,26,26,26
.balign 16
mopa_row2: .word 42,42,42,42
.balign 16
mopa_row3: .word 58,58,58,58
.balign 16
smopa_nr0: .word 0xfffffff6,0xfffffff6,0xfffffff6,0xfffffff6
.balign 16
smopa_nr1: .word 0xffffffe6,0xffffffe6,0xffffffe6,0xffffffe6
.balign 16
smopa_nr2: .word 0xffffffd6,0xffffffd6,0xffffffd6,0xffffffd6
.balign 16
smopa_nr3: .word 0xffffffc6,0xffffffc6,0xffffffc6,0xffffffc6
.balign 16
umopa_nr0: .word 1014,1014,1014,1014
.balign 16
umopa_nr1: .word 998,998,998,998
.balign 16
umopa_nr2: .word 982,982,982,982
.balign 16
umopa_nr3: .word 966,966,966,966
.balign 16
sumopa_row0: .word 1020,1020,1020,1020
.balign 16
sumopa_row3: .word 1020,1020,1020,1020
.balign 16
usmopa_row0: .word 0xfffffffc,0xfffffffc,0xfffffffc,0xfffffffc
.balign 16
usmopa_row3: .word 0xfffffffc,0xfffffffc,0xfffffffc,0xfffffffc
.balign 16
mopah_row0: .word 3,3,3,3
.balign 16
mopah_row1: .word 7,7,7,7
.balign 16
mopah_row2: .word 11,11,11,11
.balign 16
mopah_row3: .word 15,15,15,15
