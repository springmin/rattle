// SPDX-License-Identifier: Apache-2.0
// Exercises SVE2/SVE dup lane, MLA/MLS, SMULH/UMULH, EXT, EOR3 and predicated min/max.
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

    // DUP lane (word and byte lanes).
    ptrue p0.s
    ADDR x1, dup_in
    ld1w {z1.s}, p0/z, [x1]
    dup z2.s, z1.s[2]
    st1w {z2.s}, p0, [sp]
    CHECKQ_MEM 0, dup_s
    ptrue p1.b
    ADDR x1, dup8_in
    ld1b {z3.b}, p1/z, [x1]
    dup z4.b, z3.b[5]
    st1b {z4.b}, p1, [sp]
    CHECKQ_MEM 0, dup_b

    // MLA/MLS full and partial merge predication.
    ptrue p0.s
    ADDR x1, mla_a
    ADDR x2, mla_b
    ADDR x3, mla_c
    ld1w {z1.s}, p0/z, [x1]
    ld1w {z2.s}, p0/z, [x2]
    ld1w {z3.s}, p0/z, [x3]
    mla z1.s, p0/m, z2.s, z3.s
    st1w {z1.s}, p0, [sp]
    CHECKQ_MEM 0, mla_full
    ADDR x1, mla_a
    ld1w {z1.s}, p0/z, [x1]
    ptrue p1.s, vl2
    mla z1.s, p1/m, z2.s, z3.s
    st1w {z1.s}, p0, [sp]
    CHECKQ_MEM 0, mla_part
    ADDR x1, mla_a
    ld1w {z1.s}, p0/z, [x1]
    mls z1.s, p0/m, z2.s, z3.s
    st1w {z1.s}, p0, [sp]
    CHECKQ_MEM 0, mls_full

    // SMULH/UMULH 32-bit.
    ptrue p0.s
    ADDR x1, mh_a
    ADDR x2, mh_b
    ld1w {z1.s}, p0/z, [x1]
    ld1w {z2.s}, p0/z, [x2]
    smulh z3.s, z1.s, z2.s
    st1w {z3.s}, p0, [sp]
    CHECKQ_MEM 0, smulh_s
    umulh z4.s, z1.s, z2.s
    st1w {z4.s}, p0, [sp]
    CHECKQ_MEM 0, umulh_s

    // SMULH/UMULH 64-bit.
    ptrue p2.d
    ADDR x1, smh64_a
    ADDR x2, smh64_b
    ld1d {z5.d}, p2/z, [x1]
    ld1d {z6.d}, p2/z, [x2]
    smulh z7.d, z5.d, z6.d
    st1d {z7.d}, p2, [sp]
    CHECKQ_MEM 0, smulh_d
    ADDR x1, umh64_a
    ADDR x2, umh64_b
    ld1d {z5.d}, p2/z, [x1]
    ld1d {z6.d}, p2/z, [x2]
    umulh z7.d, z5.d, z6.d
    st1d {z7.d}, p2, [sp]
    CHECKQ_MEM 0, umulh_d

    // SVE EXT byte extract across two vectors.
    ptrue p1.b
    ADDR x1, ext0
    ADDR x2, ext1
    ld1b {z5.b}, p1/z, [x1]
    ld1b {z6.b}, p1/z, [x2]
    ext z5.b, z5.b, z6.b, #3
    st1b {z5.b}, p1, [sp]
    CHECKQ_MEM 0, ext_b

    // Predicated signed/unsigned min/max.
    ptrue p0.s
    ADDR x1, mm_a
    ADDR x2, mm_b
    ld1w {z1.s}, p0/z, [x1]
    ld1w {z2.s}, p0/z, [x2]
    smax z1.s, p0/m, z1.s, z2.s
    st1w {z1.s}, p0, [sp]
    CHECKQ_MEM 0, smax_s
    ADDR x1, mm_a
    ld1w {z1.s}, p0/z, [x1]
    smin z1.s, p0/m, z1.s, z2.s
    st1w {z1.s}, p0, [sp]
    CHECKQ_MEM 0, smin_s
    ADDR x1, um_a
    ADDR x2, um_b
    ld1w {z1.s}, p0/z, [x1]
    ld1w {z2.s}, p0/z, [x2]
    umax z1.s, p0/m, z1.s, z2.s
    st1w {z1.s}, p0, [sp]
    CHECKQ_MEM 0, umax_s
    ADDR x1, um_a
    ld1w {z1.s}, p0/z, [x1]
    umin z1.s, p0/m, z1.s, z2.s
    st1w {z1.s}, p0, [sp]
    CHECKQ_MEM 0, umin_s

    // SVE2 EOR3 three-way XOR.
    ADDR x1, e1
    ADDR x2, e2
    ADDR x3, e3
    ld1w {z1.s}, p0/z, [x1]
    ld1w {z2.s}, p0/z, [x2]
    ld1w {z3.s}, p0/z, [x3]
    eor3 z1.d, z1.d, z2.d, z3.d
    st1w {z1.s}, p0, [sp]
    CHECKQ_MEM 0, eor3_s

    add sp, sp, #256
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #48
    mov x8, #94
    svc #0
.section .data
.balign 16
dup_in:
    .word 10, 20, 30, 40
.balign 16
dup_s:
    .word 30, 30, 30, 30
.balign 16
dup8_in:
    .byte 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15
.balign 16
dup_b:
    .byte 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5
.balign 16
mla_a:
    .word 1, 2, 3, 4
.balign 16
mla_b:
    .word 5, 6, 7, 8
.balign 16
mla_c:
    .word 2, 2, 2, 2
.balign 16
mla_full:
    .word 11, 14, 17, 20
.balign 16
mla_part:
    .word 11, 14, 3, 4
.balign 16
mls_full:
    .word 0xfffffff7, 0xfffffff6, 0xfffffff5, 0xfffffff4
.balign 16
mh_a:
    .word 2, 0xffffffff, 0x80000000, 0x7fffffff
.balign 16
mh_b:
    .word 3, 2, 2, 0x40000000
.balign 16
smulh_s:
    .word 0, 0xffffffff, 0xffffffff, 0x1fffffff
.balign 16
umulh_s:
    .word 0, 1, 1, 0x1fffffff
.balign 16
smh64_a:
    .quad 2, 0xfffffffffffffffe
.balign 16
smh64_b:
    .quad 3, 3
.balign 16
smulh_d:
    .quad 0, 0xffffffffffffffff
.balign 16
umh64_a:
    .quad 0xffffffffffffffff, 2
.balign 16
umh64_b:
    .quad 2, 3
.balign 16
umulh_d:
    .quad 1, 0
.balign 16
ext0:
    .byte 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15
.balign 16
ext1:
    .byte 0x80, 0x81, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87, 0x88, 0x89, 0x8a, 0x8b, 0x8c, 0x8d, 0x8e, 0x8f
.balign 16
ext_b:
    .byte 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0x80, 0x81, 0x82
.balign 16
mm_a:
    .word 10, 0xfffffffb, 3, 0xffffffec
.balign 16
mm_b:
    .word 4, 0xfffffff9, 9, 0xffffffff
.balign 16
smax_s:
    .word 10, 0xfffffffb, 9, 0xffffffff
.balign 16
smin_s:
    .word 4, 0xfffffff9, 3, 0xffffffec
.balign 16
um_a:
    .word 0xffffffff, 5, 0x80000000, 1
.balign 16
um_b:
    .word 2, 0xfffffffe, 0x7fffffff, 0
.balign 16
umax_s:
    .word 0xffffffff, 0xfffffffe, 0x80000000, 1
.balign 16
umin_s:
    .word 2, 5, 0x7fffffff, 0
.balign 16
e1:
    .word 1, 2, 3, 4
.balign 16
e2:
    .word 0x10, 0x20, 0x30, 0x40
.balign 16
e3:
    .word 0x100, 0x200, 0x300, 0x400
.balign 16
eor3_s:
    .word 0x111, 0x222, 0x333, 0x444
