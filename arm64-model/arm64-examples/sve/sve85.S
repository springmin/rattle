// SPDX-License-Identifier: Apache-2.0
// Exercises SVE2 BFDOT and BFMMLA BF16 dot/matrix multiply-accumulate at VL=256.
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
_start:
    sub sp, sp, #320
    ptrue p0.b
    ADDR x1, bfdot_zn
    ld1h {z2.h}, p0/z, [x1]
    ADDR x1, bfdot_zm
    ld1h {z3.h}, p0/z, [x1]
    ADDR x1, bfdot_acc
    ld1w {z0.s}, p0/z, [x1]
    .word 0x64638040
    add x4, sp, #0
    st1w {z0.s}, p0, [x4]
    CHECKQ 0, bfdot_exp
    CHECKQ 16, bfdot_exp16
    ADDR x1, bfmmla_zn
    ld1h {z2.h}, p0/z, [x1]
    ADDR x1, bfmmla_zm
    ld1h {z3.h}, p0/z, [x1]
    ADDR x1, bfmmla_acc
    ld1w {z0.s}, p0/z, [x1]
    .word 0x6463e440
    add x4, sp, #32
    st1w {z0.s}, p0, [x4]
    CHECKQ 32, bfmmla_exp
    CHECKQ 48, bfmmla_exp16
    add sp, sp, #320
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #70
    mov x8, #94
    svc #0
.section .data
.balign 16
bfdot_zn: .hword 0x3f80,0x4000,0x3f00,0xbfc0,0x0,0x4040,0x3e80,0xc000,0x3f40,0xbe80,0x4080,0x3fa0,0x3f00,0xc040,0x4020,0x3f80
.balign 16
bfdot_zm: .hword 0x4000,0x3f80,0x4000,0x3f00,0x3f80,0x3f80,0x4000,0x4000,0x3fc0,0xc000,0x3f00,0x4000,0xbf80,0x3f00,0x4080,0xbf00
.balign 16
bfdot_acc: .word 0x3f800000,0x40000000,0x40400000,0x40800000,0x0,0xbfc00000,0x41200000,0x3e000000
.balign 16
bfdot_exp: .word 0x40a00000,0x40100000,0x40c00000,0x3f000000
.balign 16
bfdot_exp16: .word 0x3fd00000,0x40400000,0x41000000,0x411a0000
.balign 16
bfmmla_zn: .hword 0x3f80,0x4000,0x4040,0x4080,0x40a0,0x40c0,0x40e0,0x4100,0x3f00,0xbf80,0x4000,0x3e80,0x3fc0,0x4000,0xbf00,0x4040
.balign 16
bfmmla_zm: .hword 0x4100,0x40e0,0x40c0,0x40a0,0x4080,0x4040,0x4000,0x3f80,0x3f80,0x4000,0xbf80,0x3f00,0xc000,0x3f80,0x4040,0x3e80
.balign 16
bfmmla_acc: .word 0x41200000,0x41a00000,0x41f00000,0x42200000,0x3f800000,0xc0000000,0x40400000,0xc0800000
.balign 16
bfmmla_exp: .word 0x428c0000,0x42200000,0x43420000,0x42c80000
.balign 16
bfmmla_exp16: .word 0xc0180000,0x40040000,0x41280000,0xc0b80000
