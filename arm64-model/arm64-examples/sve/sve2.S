// SPDX-License-Identifier: Apache-2.0
// Exercises SVE immediate mul-vl offsets, PTEST, WHILELT/LE/LO/LS and INDEX.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECKQ reg, label
    str \reg, [sp, #64]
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
    ptrue p0.s
    ADDR x1, off_data

    // SVE LD1W/ST1W mul-vl immediate offset (positive and negative).
    ld1w {z0.s}, p0/z, [x1, #1, mul vl]
    st1w {z0.s}, p0, [sp]
    ldr q0, [sp, #0]
    CHECKQ q0, off_second
    add x2, x1, #16
    ld1w {z1.s}, p0/z, [x2, #-1, mul vl]
    st1w {z1.s}, p0, [sp]
    ldr q0, [sp, #0]
    CHECKQ q0, off_first
    add x5, sp, #16
    st1w {z1.s}, p0, [x5, #1, mul vl]
    ldr q0, [sp, #32]
    CHECKQ q0, off_first

    // WHILELT/WHILELE/WHILELO/WHILELS with positive ranges.
    mov x1, #0
    mov x2, #2
    whilelt p1.s, x1, x2
    ADDR x11, off_data
    ld1w {z2.s}, p1/z, [x11]
    st1w {z2.s}, p0, [sp]
    ldr q0, [sp, #0]
    CHECKQ q0, while_two
    mov x2, #2
    whilele p1.s, x1, x2
    ld1w {z2.s}, p1/z, [x11]
    st1w {z2.s}, p0, [sp]
    ldr q0, [sp, #0]
    CHECKQ q0, while_three
    mov x2, #4
    whilelo p1.s, x1, x2
    ld1w {z2.s}, p1/z, [x11]
    st1w {z2.s}, p0, [sp]
    ldr q0, [sp, #0]
    CHECKQ q0, while_four
    mov x2, #2
    whilels p1.s, x1, x2
    ld1w {z2.s}, p1/z, [x11]
    st1w {z2.s}, p0, [sp]
    ldr q0, [sp, #0]
    CHECKQ q0, while_three

    // Signed vs unsigned WHILE: -2 < 1 active 3 lanes, unsigned huge < 1 none.
    mov x1, #-2
    mov x2, #1
    whilelt p1.s, x1, x2
    ld1w {z2.s}, p1/z, [x11]
    st1w {z2.s}, p0, [sp]
    ldr q0, [sp, #0]
    CHECKQ q0, while_three
    mov x1, #10
    mov x2, #5
    whilelo p1.s, x1, x2
    ld1w {z2.s}, p1/z, [x11]
    st1w {z2.s}, p0, [sp]
    ldr q0, [sp, #0]
    CHECKQ q0, while_zero

    // WHILELT with 64-bit lanes.
    ptrue p4.d
    ADDR x3, d_data
    mov x1, #0
    mov x2, #1
    whilelt p1.d, x1, x2
    ld1d {z3.d}, p1/z, [x3]
    st1d {z3.d}, p4, [sp]
    ldr q0, [sp, #0]
    CHECKQ q0, while_d1

    // PTEST flag combinations.
    ptrue p0.b
    ptrue p1.s, vl2
    ptest p0, p1.b
    cset x4, eq
    cset x5, ne
    cset x6, cs
    cset x7, cc
    cbnz x4, fail
    cmp x5, #1
    b.ne fail
    cbnz x6, fail
    cmp x7, #1
    b.ne fail
    ptest p1, p1.b
    cset x4, eq
    cset x5, ne
    cset x6, cs
    cset x7, cc
    cbnz x4, fail
    cmp x5, #1
    b.ne fail
    cmp x6, #1
    b.ne fail
    cbnz x7, fail
    ptest p1, p2.b
    cset x4, eq
    cset x5, ne
    cset x6, cs
    cset x7, cc
    cmp x4, #1
    b.ne fail
    cbnz x5, fail
    cbnz x6, fail
    cmp x7, #1
    b.ne fail

    // SVE INDEX register form.
    ptrue p0.s
    mov w1, #10
    mov w2, #2
    index z4.s, w1, w2
    st1w {z4.s}, p0, [sp]
    ldr q0, [sp, #0]
    CHECKQ q0, idx_s
    mov x1, #0x1000
    mov x2, #0x10
    index z5.d, x1, x2
    ptrue p4.d
    st1d {z5.d}, p4, [sp]
    ldr q0, [sp, #0]
    CHECKQ q0, idx_d
    mov w1, #0xFA
    mov w2, #0x10
    index z6.b, w1, w2
    ptrue p5.b
    st1b {z6.b}, p5, [sp]
    ldr q0, [sp, #0]
    CHECKQ q0, idx_b

    add sp, sp, #128
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #42
    mov x8, #94
    svc #0
.section .data
.balign 16
off_data:
    .byte 0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0x04, 0x00, 0x00, 0x00, 0x64, 0x00, 0x00, 0x00, 0xc8, 0x00, 0x00, 0x00, 0x2c, 0x01, 0x00, 0x00, 0x90, 0x01, 0x00, 0x00
.balign 16
off_first:
    .byte 0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0x04, 0x00, 0x00, 0x00
.balign 16
off_second:
    .byte 0x64, 0x00, 0x00, 0x00, 0xc8, 0x00, 0x00, 0x00, 0x2c, 0x01, 0x00, 0x00, 0x90, 0x01, 0x00, 0x00
.balign 16
while_two:
    .byte 0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00
.balign 16
while_three:
    .byte 0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00
.balign 16
while_four:
    .byte 0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0x04, 0x00, 0x00, 0x00
.balign 16
while_zero:
    .byte 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00
.balign 16
while_d1:
    .byte 0x22, 0x22, 0x22, 0x22, 0x11, 0x11, 0x11, 0x11, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00
.balign 16
idx_s:
    .byte 0x0a, 0x00, 0x00, 0x00, 0x0c, 0x00, 0x00, 0x00, 0x0e, 0x00, 0x00, 0x00, 0x10, 0x00, 0x00, 0x00
.balign 16
idx_d:
    .byte 0x00, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x10, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00
.balign 16
idx_b:
    .byte 0xfa, 0x0a, 0x1a, 0x2a, 0x3a, 0x4a, 0x5a, 0x6a, 0x7a, 0x8a, 0x9a, 0xaa, 0xba, 0xca, 0xda, 0xea
.balign 16
d_data:
    .byte 0x22, 0x22, 0x22, 0x22, 0x11, 0x11, 0x11, 0x11, 0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01
