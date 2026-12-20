// SPDX-License-Identifier: Apache-2.0
// SVE contiguous load/store scalar+scalar addressing, floating-point FMA/FMLS/FMAD/FMSB
// and floating-point compare predicates.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECKQ off, label
    ldr q7, [sp, #\off]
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

    // Scalar+scalar byte load: ld1b [base, x6] with x6=3.
    ptrue p0.b
    ADDR x1, mem_src
    mov x6, #3
    ld1b {z0.b}, p0/z, [x1, x6]
    st1b {z0.b}, p0, [sp]
    CHECKQ 0, ld1b_ss

    // Scalar+scalar halfword load: ld1h [base, x6, lsl #1] with x6=2.
    ptrue p1.h
    ADDR x1, mem_hsrc
    mov x6, #2
    ld1h {z0.h}, p1/z, [x1, x6, lsl #1]
    st1h {z0.h}, p1, [sp]
    CHECKQ 0, ld1h_ss

    // Scalar+scalar word load and store.
    ptrue p2.s
    ADDR x1, mem_wsrc
    mov x6, #1
    ld1w {z0.s}, p2/z, [x1, x6, lsl #2]
    st1w {z0.s}, p2, [sp]
    CHECKQ 0, ld1w_ss
    mov x6, #4
    st1w {z0.s}, p2, [sp, x6, lsl #2]
    CHECKQ 16, st1w_ss

    // Scalar+scalar doubleword load.
    ptrue p3.d
    ADDR x1, mem_dsrc
    mov x6, #1
    ld1d {z0.d}, p3/z, [x1, x6, lsl #3]
    st1d {z0.d}, p3, [sp]
    CHECKQ 0, ld1d_ss

    // SVE count/inc/dec scalar instructions.
    cntb x0
    cmp x0, #16
    b.ne fail
    cnth x0
    cmp x0, #8
    b.ne fail
    cntw x0
    cmp x0, #4
    b.ne fail
    cntd x0
    cmp x0, #2
    b.ne fail
    cntb x0, vl4
    cmp x0, #4
    b.ne fail
    cntw x0, vl3, mul #2
    cmp x0, #6
    b.ne fail
    mov x1, #100
    incb x1
    cmp x1, #116
    b.ne fail
    decw x1, vl2
    cmp x1, #114
    b.ne fail

    // FP/SIMD register-offset loads/stores for S, D and Q.
    stp xzr, xzr, [sp]
    ADDR x1, fp_src
    mov x6, #1
    ldr s0, [x1, x6, lsl #2]
    str s0, [sp, x6, lsl #2]
    CHECKQ 0, lr_s_expected
    stp xzr, xzr, [sp]
    ADDR x1, fp_dsrc
    ldr d0, [x1, x6, lsl #3]
    str d0, [sp]
    CHECKQ 0, ldr_d_reg
    ADDR x1, fp_qsrc
    ldr q0, [x1, x6, lsl #4]
    str q0, [sp, x6, lsl #4]
    CHECKQ 16, ldr_str_q_reg

    // FMA family: z0=2.0, z1=3.0, z2=5.0.
    ptrue p0.s
    ADDR x1, f2
    ADDR x2, f3
    ADDR x3, f5
    ld1w {z0.s}, p0/z, [x1]
    ld1w {z1.s}, p0/z, [x2]
    ld1w {z2.s}, p0/z, [x3]
    mov z4.d, z0.d
    fmla z4.s, p0/m, z1.s, z2.s
    st1w {z4.s}, p0, [sp]
    CHECKQ 0, fma_fmla
    mov z4.d, z0.d
    fmls z4.s, p0/m, z1.s, z2.s
    st1w {z4.s}, p0, [sp]
    CHECKQ 0, fma_fmls
    mov z4.d, z0.d
    fmad z4.s, p0/m, z1.s, z2.s
    st1w {z4.s}, p0, [sp]
    CHECKQ 0, fma_fmad
    mov z4.d, z0.d
    fmsb z4.s, p0/m, z1.s, z2.s
    st1w {z4.s}, p0, [sp]
    CHECKQ 0, fma_fmsb

    // Merge predication: only first two lanes updated.
    mov z4.d, z0.d
    ptrue p1.s, vl2
    fmla z4.s, p1/m, z1.s, z2.s
    st1w {z4.s}, p0, [sp]
    CHECKQ 0, fma_fmla_part

    // Double-precision FMAD.
    ptrue p3.d
    ADDR x1, d2
    ADDR x2, d3
    ADDR x3, d5
    ld1d {z0.d}, p3/z, [x1]
    ld1d {z1.d}, p3/z, [x2]
    ld1d {z2.d}, p3/z, [x3]
    mov z4.d, z0.d
    fmad z4.d, p3/m, z1.d, z2.d
    st1d {z4.d}, p3, [sp]
    CHECKQ 0, fma_fmad_d

    // Floating-point compare predicates (32-bit, including NaN).
    ptrue p0.s
    ADDR x1, cmp_a
    ADDR x2, cmp_b
    ADDR x3, ones
    ADDR x4, zeros
    ld1w {z0.s}, p0/z, [x1]
    ld1w {z1.s}, p0/z, [x2]
    ld1w {z5.s}, p0/z, [x3]
    ld1w {z6.s}, p0/z, [x4]
    fcmgt p1.s, p0/z, z0.s, z1.s
    sel z2.s, p1, z5.s, z6.s
    st1w {z2.s}, p0, [sp]
    CHECKQ 0, fcmp_gt
    fcmge p1.s, p0/z, z0.s, z1.s
    sel z2.s, p1, z5.s, z6.s
    st1w {z2.s}, p0, [sp]
    CHECKQ 0, fcmp_ge
    fcmeq p1.s, p0/z, z0.s, z1.s
    sel z2.s, p1, z5.s, z6.s
    st1w {z2.s}, p0, [sp]
    CHECKQ 0, fcmp_eq
    fcmne p1.s, p0/z, z0.s, z1.s
    sel z2.s, p1, z5.s, z6.s
    st1w {z2.s}, p0, [sp]
    CHECKQ 0, fcmp_ne
    facge p1.s, p0/z, z0.s, z1.s
    sel z2.s, p1, z5.s, z6.s
    st1w {z2.s}, p0, [sp]
    CHECKQ 0, fcmp_acge
    facgt p1.s, p0/z, z0.s, z1.s
    sel z2.s, p1, z5.s, z6.s
    st1w {z2.s}, p0, [sp]
    CHECKQ 0, fcmp_acgt

    // Double-precision compare.
    ptrue p3.d
    ADDR x1, cmp_da
    ADDR x2, cmp_db
    ld1d {z0.d}, p3/z, [x1]
    ld1d {z1.d}, p3/z, [x2]
    fcmgt p1.d, p3/z, z0.d, z1.d
    sel z2.d, p1, z5.d, z6.d
    st1d {z2.d}, p3, [sp]
    CHECKQ 0, fcmp_gt_d

    add sp, sp, #256
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #62
    mov x8, #94
    svc #0
.section .data
.balign 16
mem_src:
    .byte 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
    .byte 16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
ld1b_ss: .byte 3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18
ld1h_ss: .hword 2,3,4,5,6,7,8,9
.balign 16
mem_hsrc: .hword 0,1,2,3,4,5,6,7,8,9,10,11
.balign 16
mem_wsrc: .word 0,1,2,3,4,5,6,7,8,9
ld1w_ss: .word 1,2,3,4
st1w_ss: .word 1,2,3,4
.balign 16
mem_dsrc: .quad 0,1,2,3
ld1d_ss: .quad 1,2
.balign 16
fp_src: .word 0x3f800000,0x40000000,0x40400000,0x40800000
lr_s_expected: .word 0,0x40000000,0,0
.balign 16
fp_dsrc: .quad 0,0x4000000000000000
ldr_d_reg: .quad 0x4000000000000000,0
.balign 16
fp_qsrc: .quad 0x1111111111111111,0x2222222222222222
       .quad 0x3333333333333333,0x4444444444444444
ldr_str_q_reg: .quad 0x3333333333333333,0x4444444444444444
.balign 16
f2: .word 0x40000000,0x40000000,0x40000000,0x40000000
f3: .word 0x40400000,0x40400000,0x40400000,0x40400000
f5: .word 0x40a00000,0x40a00000,0x40a00000,0x40a00000
fma_fmla: .word 0x41880000,0x41880000,0x41880000,0x41880000
fma_fmls: .word 0xc1500000,0xc1500000,0xc1500000,0xc1500000
fma_fmad: .word 0x41300000,0x41300000,0x41300000,0x41300000
fma_fmsb: .word 0xbf800000,0xbf800000,0xbf800000,0xbf800000
fma_fmla_part: .word 0x41880000,0x41880000,0x40000000,0x40000000
.balign 16
d2: .quad 0x4000000000000000,0x4000000000000000
d3: .quad 0x4008000000000000,0x4008000000000000
d5: .quad 0x4014000000000000,0x4014000000000000
fma_fmad_d: .quad 0x4026000000000000,0x4026000000000000
.balign 16
cmp_a: .word 0x40400000,0x40000000,0xc0400000,0x7fc00001
cmp_b: .word 0x40000000,0x40000000,0x40400000,0x3f800000
ones: .word 0xffffffff,0xffffffff,0xffffffff,0xffffffff
zeros: .word 0,0,0,0
fcmp_gt: .word 0xffffffff,0,0,0
fcmp_ge: .word 0xffffffff,0xffffffff,0,0
fcmp_eq: .word 0,0xffffffff,0,0
fcmp_ne: .word 0xffffffff,0,0xffffffff,0xffffffff
fcmp_acge: .word 0xffffffff,0xffffffff,0xffffffff,0
fcmp_acgt: .word 0xffffffff,0,0,0
.balign 16
cmp_da: .quad 0x4008000000000000,0x3ff0000000000000
cmp_db: .quad 0x4000000000000000,0x4000000000000000
fcmp_gt_d: .quad 0xffffffffffffffff,0
