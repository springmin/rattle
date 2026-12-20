// SPDX-License-Identifier: Apache-2.0
// Exercises SVE2 FP16/BF16 widening multiply-add FMLALB/FMLALT and BFMLALB/BFMLALT at VL=128.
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
    ADDR x1, fmlalb_zn
    ld1h {z2.h}, p0/z, [x1]
    ADDR x1, fmlalb_zm
    ld1h {z3.h}, p0/z, [x1]
    ADDR x1, fmlalb_acc
    ld1w {z0.s}, p0/z, [x1]
    .word 0x64a38040
    add x4, sp, #0
    st1w {z0.s}, p0, [x4]
    CHECKQ 0, fmlalb_exp
    ADDR x1, fmlalt_zn
    ld1h {z2.h}, p0/z, [x1]
    ADDR x1, fmlalt_zm
    ld1h {z3.h}, p0/z, [x1]
    ADDR x1, fmlalt_acc
    ld1w {z0.s}, p0/z, [x1]
    .word 0x64a38440
    add x4, sp, #32
    st1w {z0.s}, p0, [x4]
    CHECKQ 32, fmlalt_exp
    ADDR x1, bfmlalb_zn
    ld1h {z2.h}, p0/z, [x1]
    ADDR x1, bfmlalb_zm
    ld1h {z3.h}, p0/z, [x1]
    ADDR x1, bfmlalb_acc
    ld1w {z0.s}, p0/z, [x1]
    .word 0x64e38040
    add x4, sp, #64
    st1w {z0.s}, p0, [x4]
    CHECKQ 64, bfmlalb_exp
    ADDR x1, bfmlalt_zn
    ld1h {z2.h}, p0/z, [x1]
    ADDR x1, bfmlalt_zm
    ld1h {z3.h}, p0/z, [x1]
    ADDR x1, bfmlalt_acc
    ld1w {z0.s}, p0/z, [x1]
    .word 0x64e38440
    add x4, sp, #96
    st1w {z0.s}, p0, [x4]
    CHECKQ 96, bfmlalt_exp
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
fmlalb_zn: .hword 0x3c00,0x4000,0x3800,0xbe00,0x0,0x4200,0x3400,0xc000
.balign 16
fmlalb_zm: .hword 0x4000,0x3c00,0x4000,0x3800,0x3c00,0x3c00,0x4000,0x4000
.balign 16
fmlalb_acc: .word 0x3f800000,0x40000000,0x40400000,0x40800000
.balign 16
fmlalb_exp: .word 0x40400000,0x40400000,0x40400000,0x40900000
.balign 16
fmlalt_zn: .hword 0x3c00,0x4000,0x3800,0xbe00,0x0,0x4200,0x3400,0xc000
.balign 16
fmlalt_zm: .hword 0x4000,0x3c00,0x4000,0x3800,0x3c00,0x3c00,0x4000,0x4000
.balign 16
fmlalt_acc: .word 0x3f800000,0x40000000,0x40400000,0x40800000
.balign 16
fmlalt_exp: .word 0x40400000,0x3fa00000,0x40c00000,0x0
.balign 16
bfmlalb_zn: .hword 0x3f80,0x4000,0x3f00,0xbfc0,0x0,0x4040,0x3e80,0xc000
.balign 16
bfmlalb_zm: .hword 0x4000,0x3f80,0x4000,0x3f00,0x3f80,0x3f80,0x4000,0x4000
.balign 16
bfmlalb_acc: .word 0x3f800000,0x40000000,0x40400000,0x40800000
.balign 16
bfmlalb_exp: .word 0x40400000,0x40400000,0x40400000,0x40900000
.balign 16
bfmlalt_zn: .hword 0x3f80,0x4000,0x3f00,0xbfc0,0x0,0x4040,0x3e80,0xc000
.balign 16
bfmlalt_zm: .hword 0x4000,0x3f80,0x4000,0x3f00,0x3f80,0x3f80,0x4000,0x4000
.balign 16
bfmlalt_acc: .word 0x3f800000,0x40000000,0x40400000,0x40800000
.balign 16
bfmlalt_exp: .word 0x40400000,0x3fa00000,0x40c00000,0x0
