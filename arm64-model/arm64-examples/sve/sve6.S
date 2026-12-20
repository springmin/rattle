// SPDX-License-Identifier: Apache-2.0
// Exercises SVE unpredicated shifts, MUL, FP FADD/FSUB/FMUL, compare predicates,
// and predicated integer divide.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECKQ_MEM off, label
    ldr q7, [sp, #\off]
    str q7, [sp, #160]
    ADDR x10, \label
    ldr x4, [sp, #160]
    ldr x5, [sp, #168]
    ldr x2, [x10, #0]
    ldr x3, [x10, #8]
    cmp x4, x2
    b.ne fail
    cmp x5, x3
    b.ne fail
.endm
_start:
    sub sp, sp, #256
    ptrue p0.s

    // 32-bit logical/arithmetic shifts.
    ADDR x1, shift_in
    ld1w {z0.s}, p0/z, [x1]
    lsl z1.s, z0.s, #2
    lsr z2.s, z0.s, #2
    asr z3.s, z0.s, #2
    st1w {z1.s}, p0, [sp]
    CHECKQ_MEM 0, shift_lsl
    st1w {z2.s}, p0, [sp]
    CHECKQ_MEM 0, shift_lsr
    st1w {z3.s}, p0, [sp]
    CHECKQ_MEM 0, shift_asr

    // 16-bit and 8-bit shifts (including LSR by full lane width).
    ADDR x1, shift16
    ptrue p1.h
    ld1h {z0.h}, p1/z, [x1]
    asr z1.h, z0.h, #4
    st1h {z1.h}, p1, [sp]
    CHECKQ_MEM 0, asr16
    lsr z2.h, z0.h, #16
    st1h {z2.h}, p1, [sp]
    CHECKQ_MEM 0, zero16
    ADDR x1, shift8
    ptrue p2.b
    ld1b {z0.b}, p2/z, [x1]
    lsl z1.b, z0.b, #1
    st1b {z1.b}, p2, [sp]
    CHECKQ_MEM 0, lsl8

    // 32-bit and 16-bit MUL.
    ptrue p0.s
    ADDR x1, mul_a
    ADDR x2, mul_b
    ld1w {z1.s}, p0/z, [x1]
    ld1w {z2.s}, p0/z, [x2]
    mul z3.s, z1.s, z2.s
    st1w {z3.s}, p0, [sp]
    CHECKQ_MEM 0, mul_s
    ADDR x1, mul16_a
    ADDR x2, mul16_b
    ptrue p1.h
    ld1h {z4.h}, p1/z, [x1]
    ld1h {z5.h}, p1/z, [x2]
    mul z6.h, z4.h, z5.h
    st1h {z6.h}, p1, [sp]
    CHECKQ_MEM 0, mul_h

    // Predicated compare: seed memory then ld1w /z with result predicate.
    ptrue p0.s
    ADDR x1, cmp_a
    ADDR x2, cmp_b
    ld1w {z1.s}, p0/z, [x1]
    ld1w {z2.s}, p0/z, [x2]
    ADDR x3, pattern
    cmpeq p3.s, p0/z, z1.s, z2.s
    ADDR x3, pattern
    ld1w {z3.s}, p3/z, [x3]
    st1w {z3.s}, p0, [sp]
    CHECKQ_MEM 0, cmp_eq
    cmpne p3.s, p0/z, z1.s, z2.s
    ADDR x3, pattern
    ld1w {z3.s}, p3/z, [x3]
    st1w {z3.s}, p0, [sp]
    CHECKQ_MEM 0, cmp_ne
    cmplt p3.s, p0/z, z1.s, z2.s
    ADDR x3, pattern
    ld1w {z3.s}, p3/z, [x3]
    st1w {z3.s}, p0, [sp]
    CHECKQ_MEM 0, cmp_lt

    // Signed vs unsigned compares on high-bit values.
    ADDR x1, cmp_sa
    ADDR x2, cmp_sb
    ld1w {z1.s}, p0/z, [x1]
    ld1w {z2.s}, p0/z, [x2]
    cmplt p3.s, p0/z, z1.s, z2.s
    ADDR x3, pattern
    ld1w {z3.s}, p3/z, [x3]
    st1w {z3.s}, p0, [sp]
    CHECKQ_MEM 0, cmp_slt
    cmplo p3.s, p0/z, z1.s, z2.s
    ADDR x3, pattern
    ld1w {z3.s}, p3/z, [x3]
    st1w {z3.s}, p0, [sp]
    CHECKQ_MEM 0, cmp_ulo

    // Predicated SDIV (including divide by zero and INT_MIN / -1) and UDIV.
    ADDR x1, div_a
    ADDR x2, div_b
    ld1w {z4.s}, p0/z, [x1]
    ld1w {z5.s}, p0/z, [x2]
    sdiv z4.s, p0/m, z4.s, z5.s
    st1w {z4.s}, p0, [sp]
    CHECKQ_MEM 0, sdiv_s
    ld1w {z4.s}, p0/z, [x1]
    ptrue p1.s, vl2
    sdiv z4.s, p1/m, z4.s, z5.s
    st1w {z4.s}, p0, [sp]
    CHECKQ_MEM 0, sdiv_merge
    ADDR x1, div_ua
    ADDR x2, div_ub
    ld1w {z4.s}, p0/z, [x1]
    ld1w {z5.s}, p0/z, [x2]
    udiv z4.s, p0/m, z4.s, z5.s
    st1w {z4.s}, p0, [sp]
    CHECKQ_MEM 0, udiv_s

    // Unpredicated SVE FP FADD/FSUB/FMUL (single precision).
    ADDR x1, fa
    ADDR x2, fb
    ld1w {z1.s}, p0/z, [x1]
    ld1w {z2.s}, p0/z, [x2]
    fadd z3.s, z1.s, z2.s
    st1w {z3.s}, p0, [sp]
    CHECKQ_MEM 0, fadd_s
    fsub z3.s, z1.s, z2.s
    st1w {z3.s}, p0, [sp]
    CHECKQ_MEM 0, fsub_s
    fmul z3.s, z1.s, z2.s
    st1w {z3.s}, p0, [sp]
    CHECKQ_MEM 0, fmul_s

    // Double-precision SVE FADD.
    ptrue p1.d
    ADDR x1, da
    ADDR x2, db
    ld1d {z4.d}, p1/z, [x1]
    ld1d {z5.d}, p1/z, [x2]
    fadd z6.d, z4.d, z5.d
    st1d {z6.d}, p1, [sp]
    CHECKQ_MEM 0, fadd_d

    add sp, sp, #256
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #47
    mov x8, #94
    svc #0
.section .data
.balign 16
shift_in:
    .word 0xfffffff0, 0x00000010, 0x12345678, 0xffffffff
.balign 16
shift_lsl:
    .word 0xffffffc0, 0x00000040, 0x48d159e0, 0xfffffffc
.balign 16
shift_lsr:
    .word 0x3ffffffc, 0x00000004, 0x048d159e, 0x3fffffff
.balign 16
shift_asr:
    .word 0xfffffffc, 0x00000004, 0x048d159e, 0xffffffff
.balign 16
shift16:
    .hword 0x8000, 0x7fff, 0xfff0, 0x0001, 0x8001, 0x1234, 0xabcd, 0x0000
.balign 16
asr16:
    .hword 0xf800, 0x07ff, 0xffff, 0x0000, 0xf800, 0x0123, 0xfabc, 0x0000
.balign 16
zero16:
    .hword 0, 0, 0, 0, 0, 0, 0, 0
.balign 16
shift8:
    .byte 0x01, 0x80, 0x7f, 0xff, 0x40, 0x81, 0x12, 0xfe, 0x00, 0x55, 0xaa, 0x33, 0xcc, 0x0f, 0xf0, 0x11
.balign 16
lsl8:
    .byte 0x02, 0x00, 0xfe, 0xfe, 0x80, 0x02, 0x24, 0xfc, 0x00, 0xaa, 0x54, 0x66, 0x98, 0x1e, 0xe0, 0x22
.balign 16
mul_a:
    .word 2, 0xfffffffd, 0x00010000, 7
.balign 16
mul_b:
    .word 4, 5, 0x00010000, 0xfffffffd
.balign 16
mul_s:
    .word 8, 0xfffffff1, 0, 0xffffffeb
.balign 16
mul16_a:
    .hword 3, 0xffff, 0x0100, 100, 7, 9, 11, 13
.balign 16
mul16_b:
    .hword 5, 3, 0x0100, 200, 8, 9, 10, 12
.balign 16
mul_h:
    .hword 15, 0xfffd, 0, 0x4e20, 56, 81, 110, 156
.balign 16
cmp_a:
    .word 1, 2, 3, 4
.balign 16
cmp_b:
    .word 2, 2, 4, 4
.balign 16
pattern:
    .word 11, 22, 33, 44
.balign 16
cmp_eq:
    .word 0x0,0x16,0x0,0x2c
.balign 16
cmp_ne:
    .word 0xb,0x0,0x21,0x0
.balign 16
cmp_lt:
    .word 0xb,0x0,0x21,0x0
.balign 16
cmp_sa:
    .word 0xffffffff, 0x80000000, 0, 1
.balign 16
cmp_sb:
    .word 0, 0x7fffffff, 0xffffffff, 1
.balign 16
cmp_slt:
    .word 0xb,0x16,0x0,0x0
.balign 16
cmp_ulo:
    .word 0x0,0x0,0x21,0x0
.balign 16
div_a:
    .word 0xfffffff9, 8, 9, 100
.balign 16
div_b:
    .word 2, 0xfffffffe, 0, 10
.balign 16
sdiv_s:
    .word 0xfffffffd, 0xfffffffc, 0, 10
.balign 16
sdiv_merge:
    .word 0xfffffffd, 0xfffffffc, 9, 100
.balign 16
div_ua:
    .word 100, 7, 0x80000000, 0xffffffff
.balign 16
div_ub:
    .word 10, 2, 0xffffffff, 2
.balign 16
udiv_s:
    .word 10, 3, 0, 0x7fffffff
.balign 16
fa:
    .word 0x3fc00000, 0xc0200000, 0x3f000000, 0x40800000
.balign 16
fb:
    .word 0x40100000, 0x40800000, 0xbfc00000, 0x3f000000
.balign 16
fadd_s:
    .word 0x40700000, 0x3fc00000, 0xbf800000, 0x40900000
.balign 16
fsub_s:
    .word 0xbf400000, 0xc0d00000, 0x40000000, 0x40600000
.balign 16
fmul_s:
    .word 0x40580000, 0xc1200000, 0xbf400000, 0x40000000
.balign 16
da:
    .quad 0x3ff4000000000000, 0xbff8000000000000
.balign 16
db:
    .quad 0x4004000000000000, 0x3fe0000000000000
.balign 16
fadd_d:
    .quad 0x400e000000000000, 0xbff0000000000000
