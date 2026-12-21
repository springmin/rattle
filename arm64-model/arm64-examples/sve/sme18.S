// SPDX-License-Identifier: Apache-2.0
// SME2 MOVA array form: two/four-register array-to-vector and vector-to-array
// moves at VL=128, including Wv modulo vstride selection and offsets.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECK128 off, label
    add x11, sp, #\off
    ldr q7, [x11, #0]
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
    smstart
    ptrue p0.s

    ADDR x0, vec_a
    ld1w {z2.s}, p0/z, [x0]
    ADDR x0, vec_b
    ld1w {z3.s}, p0/z, [x0]
    ADDR x0, vec_c
    ld1w {z4.s}, p0/z, [x0]
    ADDR x0, vec_d
    ld1w {z5.s}, p0/z, [x0]
    ADDR x0, vec_e
    ld1w {z8.s}, p0/z, [x0]
    ADDR x0, vec_f
    ld1w {z9.s}, p0/z, [x0]
    ADDR x0, vec_g
    ld1w {z10.s}, p0/z, [x0]
    ADDR x0, vec_h
    ld1w {z11.s}, p0/z, [x0]

    // Two-register vector->array: W8=0, offset 0, vstride=8 -> rows 0,8.
    mov w8, #0
    .word 0xC0040840          // mova za0.d[w8, #0, vgx2], {z2.d-z3.d}
    // Two-register array->vector: W9=7, offset 1 -> rows 0,8 into z4,z5.
    mov w9, #7
    .word 0xC0062824          // mova {z4.d-z5.d}, za0.d[w9, #1, vgx2]
    mov x9, sp
    st1w {z4.s}, p0, [x9]
    add x9, sp, #16
    st1w {z5.s}, p0, [x9]
    CHECK128 0, vec_a
    CHECK128 16, vec_b

    // Four-register vector->array: W10=2, offset 3 -> vstride=4, rows 1,5,9,13.
    mov w10, #2
    .word 0xC0044D03          // mova za0.d[w10, #3, vgx4], {z8.d-z11.d}
    // Four-register array->vector: W11=0, offset 1 -> rows 1,5,9,13 into z12..z15.
    mov w11, #0
    .word 0xC0066C2C          // mova {z12.d-z15.d}, za0.d[w11, #1, vgx4]
    mov x9, sp
    st1w {z12.s}, p0, [x9]
    add x9, sp, #16
    st1w {z13.s}, p0, [x9]
    add x9, sp, #32
    st1w {z14.s}, p0, [x9]
    add x9, sp, #48
    st1w {z15.s}, p0, [x9]
    CHECK128 0, vec_e
    CHECK128 16, vec_f
    CHECK128 32, vec_g
    CHECK128 48, vec_h

    smstop
    add sp, sp, #256
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #76
    mov x8, #94
    svc #0
.section .data
.balign 16
vec_a:
    .word 0x11, 0x22, 0x33, 0x44
.balign 16
vec_b:
    .word 0x55, 0x66, 0x77, 0x88
.balign 16
vec_c:
    .word 0x101, 0x102, 0x103, 0x104
.balign 16
vec_d:
    .word 0x201, 0x202, 0x203, 0x204
.balign 16
vec_e:
    .word 0x501, 0x502, 0x503, 0x504
.balign 16
vec_f:
    .word 0x601, 0x602, 0x603, 0x604
.balign 16
vec_g:
    .word 0x701, 0x702, 0x703, 0x704
.balign 16
vec_h:
    .word 0x801, 0x802, 0x803, 0x804
