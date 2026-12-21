// SPDX-License-Identifier: Apache-2.0
// SVE2 BFDOT/BFMMLA non-IEEE BF16 round-to-odd and flush-to-zero edges at VL=128.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECKQ off, label
    ldr q7, [sp, #\off]
    str q7, [sp, #256]
    ADDR x10, \label
    ldr x4, [sp, #256]
    ldr x5, [sp, #264]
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
.endm
_start:
    sub sp, sp, #320
    ptrue p0.b
    RUN_BFDOT bfdot_zn, bfdot_zm, bfdot_acc, 0, bfdot_exp
    RUN_BFMMLA bfm_round_zn, bfm_round_zm, bfm_zero_acc, 32, bfm_round_exp
    RUN_BFMMLA bfm_flush_zn, bfm_flush_zm, bfm_zero_acc, 64, bfm_zero_exp
    add sp, sp, #320
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #76
    mov x8, #94
    svc #0
.section .data
.balign 16
bfdot_zn: .hword 0x3f80,0x3980, 0x0001,0x7f7f, 0x1f80,0x0000, 0x3f80,0x3f80
bfdot_zm: .hword 0x3f80,0x3980, 0x7f7f,0x0001, 0x1f80,0x0000, 0x3f80,0x3f80
bfdot_acc: .word 0x00000000,0x00000000,0x00000000,0x3f800000
bfdot_exp: .word 0x3f800001,0x00000000,0x00000000,0x40400000
.balign 16
bfm_round_zn: .hword 0x3f80,0x3980,0x0000,0x0000, 0x3f80,0x3980,0x0000,0x0000
bfm_round_zm: .hword 0x3f80,0x3980,0x0000,0x0000, 0x3f80,0x3980,0x0000,0x0000
bfm_round_exp: .word 0x3f800001,0x3f800001,0x3f800001,0x3f800001
.balign 16
bfm_flush_zn: .hword 0x1f80,0x0000,0x0000,0x0000, 0x1f80,0x0000,0x0000,0x0000
bfm_flush_zm: .hword 0x1f80,0x0000,0x0000,0x0000, 0x1f80,0x0000,0x0000,0x0000
bfm_zero_acc: .word 0,0,0,0
bfm_zero_exp: .word 0,0,0,0
