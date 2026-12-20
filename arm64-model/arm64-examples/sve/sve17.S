// SPDX-License-Identifier: Apache-2.0
// Exercises predicated SVE FP unary instructions FABS/FNEG/FSQRT (S/D).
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
.macro PREP_S src_label
    ADDR x1, \src_label
    ADDR x2, dst_s
    ld1w {z1.s}, p0/z, [x1]
    ld1w {z0.s}, p0/z, [x2]
.endm
_start:
    sub sp, sp, #128
    ptrue p0.b
    ptrue p1.s, vl2
    ptrue p3.d

    PREP_S src_signed_s
    fabs z0.s, p1/m, z1.s
    st1w {z0.s}, p0, [sp]
    CHECKQ fabs_part_s_exp

    PREP_S src_signed_s
    fneg z0.s, p1/m, z1.s
    st1w {z0.s}, p0, [sp]
    CHECKQ fneg_part_s_exp

    PREP_S src_sqrt_s
    fsqrt z0.s, p1/m, z1.s
    st1w {z0.s}, p0, [sp]
    CHECKQ fsqrt_part_s_exp

    ADDR x1, src_sqrt_s
    ld1w {z1.s}, p0/z, [x1]
    fsqrt z0.s, p0/m, z1.s
    st1w {z0.s}, p0, [sp]
    CHECKQ fsqrt_full_s_exp

    ADDR x1, src_signed_d
    ld1d {z1.d}, p3/z, [x1]
    fabs z0.d, p3/m, z1.d
    st1d {z0.d}, p3, [sp]
    CHECKQ fabs_d_exp

    ADDR x1, src_signed_d
    ld1d {z1.d}, p3/z, [x1]
    fneg z0.d, p3/m, z1.d
    st1d {z0.d}, p3, [sp]
    CHECKQ fneg_d_exp

    ADDR x1, src_sqrt_d
    ld1d {z1.d}, p3/z, [x1]
    fsqrt z0.d, p3/m, z1.d
    st1d {z0.d}, p3, [sp]
    CHECKQ fsqrt_d_exp

    add sp, sp, #128
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #75
    mov x8, #94
    svc #0
.section .data
.balign 16
src_signed_s: .word 0xc0800000,0x41100000,0xc1800000,0x40000000  // -4, 9, -16, 2
.balign 16
src_sqrt_s: .word 0x40800000,0x41100000,0x41800000,0x40100000    // 4, 9, 16, 2.25
.balign 16
dst_s: .word 0x40000000,0x40400000,0x40800000,0x40a00000          // 2, 3, 4, 5
.balign 16
fabs_part_s_exp: .word 0x40800000,0x41100000,0x40800000,0x40a00000
.balign 16
fneg_part_s_exp: .word 0x40800000,0xc1100000,0x40800000,0x40a00000
.balign 16
fsqrt_part_s_exp: .word 0x40000000,0x40400000,0x40800000,0x40a00000
.balign 16
fsqrt_full_s_exp: .word 0x40000000,0x40400000,0x40800000,0x3fc00000
.balign 16
src_signed_d: .quad 0xc010000000000000,0x4022000000000000  // -4, 9
.balign 16
src_sqrt_d: .quad 0x4010000000000000,0x4022000000000000    // 4, 9
.balign 16
fabs_d_exp: .quad 0x4010000000000000,0x4022000000000000
.balign 16
fneg_d_exp: .quad 0x4010000000000000,0xc022000000000000
.balign 16
fsqrt_d_exp: .quad 0x4000000000000000,0x4008000000000000
