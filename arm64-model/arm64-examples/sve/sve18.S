// SPDX-License-Identifier: Apache-2.0
// Exercises predicated SVE FP rounding and conversion instructions.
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
.macro PREP_S src_label, dst_label
    ADDR x1, \src_label
    ADDR x2, \dst_label
    ld1w {z1.s}, p0/z, [x1]
    ld1w {z0.s}, p0/z, [x2]
.endm
_start:
    sub sp, sp, #128
    ptrue p0.b
    ptrue p1.s, vl2
    ptrue p2.d

    // Partial-predicate FRINTN with merge of inactive lanes.
    PREP_S src_round, dst_merge
    frintn z0.s, p1/m, z1.s
    st1w {z0.s}, p0, [sp]
    CHECKQ frintn_part_exp

    PREP_S src_round, dst_zero
    frintp z0.s, p0/m, z1.s
    st1w {z0.s}, p0, [sp]
    CHECKQ frintp_exp

    PREP_S src_round, dst_zero
    frintm z0.s, p0/m, z1.s
    st1w {z0.s}, p0, [sp]
    CHECKQ frintm_exp

    PREP_S src_round, dst_zero
    frintz z0.s, p0/m, z1.s
    st1w {z0.s}, p0, [sp]
    CHECKQ frintz_exp

    PREP_S src_round, dst_zero
    frinta z0.s, p0/m, z1.s
    st1w {z0.s}, p0, [sp]
    CHECKQ frinta_exp

    PREP_S src_round, dst_zero
    frintx z0.s, p0/m, z1.s
    st1w {z0.s}, p0, [sp]
    CHECKQ frintx_exp

    PREP_S src_round, dst_zero
    frinti z0.s, p0/m, z1.s
    st1w {z0.s}, p0, [sp]
    CHECKQ frinti_exp

    // SCVTF with partial predicate and merge.
    PREP_S src_ints_signed, dst_merge_scvtf
    scvtf z0.s, p1/m, z1.s
    st1w {z0.s}, p0, [sp]
    CHECKQ scvtf_part_exp

    PREP_S src_ints_unsigned, dst_zero
    ucvtf z0.s, p0/m, z1.s
    st1w {z0.s}, p0, [sp]
    CHECKQ ucvtf_exp

    PREP_S src_floats_signed, dst_zero
    fcvtzs z0.s, p0/m, z1.s
    st1w {z0.s}, p0, [sp]
    CHECKQ fcvtzs_exp

    PREP_S src_floats_unsigned, dst_zero
    fcvtzu z0.s, p0/m, z1.s
    st1w {z0.s}, p0, [sp]
    CHECKQ fcvtzu_exp

    // 64-bit conversions.
    ADDR x1, src_ints_d
    ld1d {z1.d}, p2/z, [x1]
    scvtf z0.d, p2/m, z1.d
    st1d {z0.d}, p2, [sp]
    CHECKQ scvtf_d_exp

    ADDR x1, src_floats_d
    ld1d {z1.d}, p2/z, [x1]
    fcvtzs z0.d, p2/m, z1.d
    st1d {z0.d}, p2, [sp]
    CHECKQ fcvtzs_d_exp

    add sp, sp, #128
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #76
    mov x8, #94
    svc #0
.section .data
.balign 16
src_round: .word 0x40100000,0xc0100000,0x3fe00000,0xbfe00000  // 2.25,-2.25,1.75,-1.75
.balign 16
dst_zero: .word 0,0,0,0
.balign 16
dst_merge: .word 0x3f800000,0x3f800000,0x40a00000,0x40c00000 // 1,1,5,6
.balign 16
frintn_part_exp: .word 0x40000000,0xc0000000,0x40a00000,0x40c00000 // 2,-2,5,6
.balign 16
frintp_exp: .word 0x40400000,0xc0000000,0x40000000,0xbf800000 // 3,-2,2,-1
.balign 16
frintm_exp: .word 0x40000000,0xc0400000,0x3f800000,0xc0000000 // 2,-3,1,-2
.balign 16
frintz_exp: .word 0x40000000,0xc0000000,0x3f800000,0xbf800000 // 2,-2,1,-1
.balign 16
frinta_exp: .word 0x40000000,0xc0000000,0x40000000,0xc0000000 // 2,-2,2,-2
.balign 16
frintx_exp: .word 0x40000000,0xc0000000,0x40000000,0xc0000000
.balign 16
frinti_exp: .word 0x40000000,0xc0000000,0x40000000,0xc0000000
.balign 16
src_ints_signed: .word 0xfffffffb,7,0,3    // -5,7,0,3
.balign 16
src_ints_unsigned: .word 5,7,0,3
.balign 16
dst_merge_scvtf: .word 0x3f800000,0x3f800000,0x41100000,0x41100000 // 1,1,9,9
.balign 16
scvtf_part_exp: .word 0xc0a00000,0x40e00000,0x41100000,0x41100000 // -5,7,9,9
.balign 16
ucvtf_exp: .word 0x40a00000,0x40e00000,0x00000000,0x40400000 // 5,7,0,3
.balign 16
src_floats_signed: .word 0x40980000,0xc0700000,0x41000000,0xbf000000 // 4.75,-3.75,8,-0.5
.balign 16
fcvtzs_exp: .word 4,0xfffffffd,8,0
.balign 16
src_floats_unsigned: .word 0x40980000,0x40700000,0x41000000,0x3f000000 // 4.75,3.75,8,0.5
.balign 16
fcvtzu_exp: .word 4,3,8,0
.balign 16
src_ints_d: .quad 0xfffffffffffffffb,7
.balign 16
scvtf_d_exp: .quad 0xc014000000000000,0x401c000000000000 // -5.0,7.0
.balign 16
src_floats_d: .quad 0xc00e000000000000,0x4020000000000000 // -3.75,8.0
.balign 16
fcvtzs_d_exp: .quad 0xfffffffffffffffd,8
