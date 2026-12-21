// SPDX-License-Identifier: Apache-2.0
// SVE2 BFDOT/BFMMLA non-IEEE BF16 round-to-odd and flush-to-zero edges at VL=256.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECKQ off, label
    ldr q7, [sp, #\off]
    str q7, [sp, #512]
    ADDR x10, \label
    ldr x4, [sp, #512]
    ldr x5, [sp, #520]
    ldr x2, [x10, #0]
    ldr x3, [x10, #8]
    cmp x4, x2
    b.ne fail
    cmp x5, x3
    b.ne fail
.endm
.macro RUN_BFDOT zn, zm, acc, off, exp
    ADDR x1, \zn
    ld1h {z2.h}, p0/z, [x1]
    ADDR x1, \zm
    ld1h {z3.h}, p0/z, [x1]
    ADDR x1, \acc
    ld1w {z0.s}, p0/z, [x1]
    .word 0x64638040
    add x4, sp, #\off
    st1w {z0.s}, p0, [x4]
    CHECKQ \off, \exp
    add x10, sp, #\off
    add x10, x10, #16
    ldr q7, [x10]
    str q7, [sp, #512]
    ADDR x10, \exp
    ldr x2, [x10, #16]
    ldr x3, [x10, #24]
    ldr x4, [sp, #512]
    ldr x5, [sp, #520]
    cmp x4, x2
    b.ne fail
    cmp x5, x3
    b.ne fail
.endm
.macro RUN_BFMMLA zn, zm, acc, off, exp
    ADDR x1, \zn
    ld1h {z2.h}, p0/z, [x1]
    ADDR x1, \zm
    ld1h {z3.h}, p0/z, [x1]
    ADDR x1, \acc
    ld1w {z0.s}, p0/z, [x1]
    .word 0x6463e440
    add x4, sp, #\off
    st1w {z0.s}, p0, [x4]
    CHECKQ \off, \exp
    add x10, sp, #\off
    add x10, x10, #16
    ldr q7, [x10]
    str q7, [sp, #512]
    ADDR x10, \exp
    ldr x2, [x10, #16]
    ldr x3, [x10, #24]
    ldr x4, [sp, #512]
    ldr x5, [sp, #520]
    cmp x4, x2
    b.ne fail
    cmp x5, x3
    b.ne fail
.endm
_start:
    sub sp, sp, #640
    ptrue p0.b
    RUN_BFDOT bfdot_zn, bfdot_zm, bfdot_acc, 0, bfdot_exp
    RUN_BFMMLA bfm_round_zn, bfm_round_zm, bfm_rcacc, 64, bfm_round_exp
    RUN_BFMMLA bfm_flush_zn, bfm_flush_zm, bfm_zero_acc, 128, bfm_zero_exp
    add sp, sp, #640
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #77
    mov x8, #94
    svc #0
.section .data
.balign 16
bfdot_zn: .hword 16256,14720,1,32639,8064,0,16256,16256,16256,14720,1,32639,8064,0,16256,16256
.balign 16
bfdot_zm: .hword 16256,14720,32639,1,8064,0,16256,16256,16256,14720,32639,1,8064,0,16256,16256
.balign 16
bfdot_acc: .word 0,0,0,1065353216,0,0,0,1065353216
.balign 16
bfdot_exp: .word 1065353217,0,0,1077936128,1065353217,0,0,1077936128
.balign 16
bfm_round_zn: .hword 16256,14720,0,0,16256,14720,0,0,16256,14720,0,0,16256,14720,0,0
.balign 16
bfm_round_zm: .hword 16256,14720,0,0,16256,14720,0,0,16256,14720,0,0,16256,14720,0,0
.balign 16
bfm_round_exp: .word 1065353217,1065353217,1065353217,1065353217,1065353217,1065353217,1065353217,1065353217
.balign 16
bfm_flush_zn: .hword 8064,0,0,0,8064,0,0,0,8064,0,0,0,8064,0,0,0
.balign 16
bfm_flush_zm: .hword 8064,0,0,0,8064,0,0,0,8064,0,0,0,8064,0,0,0
.balign 16
bfm_zero_exp: .word 0,0,0,0,0,0,0,0
.balign 16
bfm_rcacc: .word 0,0,0,0,0,0,0,0
.balign 16
bfm_zero_acc: .word 0,0,0,0,0,0,0,0
.balign 16
