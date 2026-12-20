// SPDX-License-Identifier: Apache-2.0
// Exercises SVE predicated cross-size FP conversions (S<->D, integer<->FP).
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECKQ label
    ldr q7, [sp, #0]
    str q7, [sp, #64]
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
    ptrue p0.b
    ptrue p2.d
    ptrue p3.d, vl1

    // FCVT S <- D full.
    ADDR x1, src_double
    ld1d {z1.d}, p2/z, [x1]
    fcvt z0.s, p2/m, z1.d
    st1w {z0.s}, p0, [sp]
    CHECKQ fcvt_s_d_exp

    // FCVT S <- D partial slot merge.
    ADDR x1, src_double
    ld1d {z1.d}, p2/z, [x1]
    ADDR x2, dst_all_ones
    ld1w {z0.s}, p0/z, [x2]
    fcvt z0.s, p3/m, z1.d
    st1w {z0.s}, p0, [sp]
    CHECKQ fcvt_s_d_part_exp

    // FCVT D <- S.
    ADDR x1, src_four_floats
    ld1w {z1.s}, p0/z, [x1]
    fcvt z0.d, p2/m, z1.s
    st1d {z0.d}, p2, [sp]
    CHECKQ fcvt_d_s_exp

    // FCVTZS S <- D.
    ADDR x1, src_double_signed
    ld1d {z1.d}, p2/z, [x1]
    fcvtzs z0.s, p2/m, z1.d
    st1d {z0.d}, p2, [sp]
    CHECKQ fcvtzs_s_d_exp

    // FCVTZU S <- D.
    ADDR x1, src_double_unsigned
    ld1d {z1.d}, p2/z, [x1]
    fcvtzu z0.s, p2/m, z1.d
    st1d {z0.d}, p2, [sp]
    CHECKQ fcvtzu_s_d_exp

    // FCVTZS D <- S.
    ADDR x1, src_float_signed_sparse
    ld1w {z1.s}, p0/z, [x1]
    fcvtzs z0.d, p2/m, z1.s
    st1d {z0.d}, p2, [sp]
    CHECKQ fcvtzs_d_s_exp

    // FCVTZU D <- S.
    ADDR x1, src_float_unsigned_sparse
    ld1w {z1.s}, p0/z, [x1]
    fcvtzu z0.d, p2/m, z1.s
    st1d {z0.d}, p2, [sp]
    CHECKQ fcvtzu_d_s_exp

    // SCVTF D <- S (reads even S lanes).
    ADDR x1, src_int32_sparse
    ld1w {z1.s}, p0/z, [x1]
    scvtf z0.d, p2/m, z1.s
    st1d {z0.d}, p2, [sp]
    CHECKQ scvtf_d_s_exp

    // UCVTF D <- S.
    ADDR x1, src_uint32_sparse
    ld1w {z1.s}, p0/z, [x1]
    ucvtf z0.d, p2/m, z1.s
    st1d {z0.d}, p2, [sp]
    CHECKQ ucvtf_d_s_exp

    // SCVTF S <- D.
    ADDR x1, src_int64
    ld1d {z1.d}, p2/z, [x1]
    scvtf z0.s, p2/m, z1.d
    st1d {z0.d}, p2, [sp]
    CHECKQ scvtf_s_d_exp

    // UCVTF S <- D.
    ADDR x1, src_uint64
    ld1d {z1.d}, p2/z, [x1]
    ucvtf z0.s, p2/m, z1.d
    st1d {z0.d}, p2, [sp]
    CHECKQ ucvtf_s_d_exp

    add sp, sp, #128
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #77
    mov x8, #94
    svc #0
.section .data
.balign 16
src_double: .quad 0x4004000000000000,0xc010000000000000 // 2.5,-4.0
.balign 16
dst_all_ones: .word 0xffffffff,0xffffffff,0xffffffff,0xffffffff
.balign 16
fcvt_s_d_exp: .word 0x40200000,0,0xc0800000,0
.balign 16
fcvt_s_d_part_exp: .word 0x40200000,0,0xffffffff,0xffffffff
.balign 16
src_four_floats: .word 0x40200000,0xc0800000,0x41000000,0xc1800000 // 2.5,-4,8,-16
.balign 16
fcvt_d_s_exp: .quad 0x4004000000000000,0x4020000000000000 // 2.5,8.0
.balign 16
src_double_signed: .quad 0x4004000000000000,0xc013000000000000 // 2.5,-4.75
.balign 16
fcvtzs_s_d_exp: .quad 2,0xfffffffffffffffc
.balign 16
src_double_unsigned: .quad 0x4013000000000000,0x4020000000000000 // 4.75,8.0
.balign 16
fcvtzu_s_d_exp: .quad 4,8
.balign 16
src_float_signed_sparse: .word 0xc0980000,0,0xbf800000,0 // -4.75,_, -1.0,_
.balign 16
fcvtzs_d_s_exp: .quad 0xfffffffffffffffc,0xffffffffffffffff
.balign 16
src_float_unsigned_sparse: .word 0x40980000,0,0x41000000,0 // 4.75,_,8.0,_
.balign 16
fcvtzu_d_s_exp: .quad 4,8
.balign 16
src_int32_sparse: .word 2,-4,8,-16
.balign 16
scvtf_d_s_exp: .quad 0x4000000000000000,0x4020000000000000 // 2.0,8.0
.balign 16
src_uint32_sparse: .word 5,0,9,0
.balign 16
ucvtf_d_s_exp: .quad 0x4014000000000000,0x4022000000000000 // 5.0,9.0
.balign 16
src_int64: .quad 0xfffffffffffffffc,0xffffffffffffffff // -4,-1
.balign 16
scvtf_s_d_exp: .quad 0x00000000c0800000,0x00000000bf800000
.balign 16
src_uint64: .quad 4,8
.balign 16
ucvtf_s_d_exp: .quad 0x0000000040800000,0x0000000041000000
