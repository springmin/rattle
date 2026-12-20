// SPDX-License-Identifier: Apache-2.0
// Exercises SVE2p1/SME2 FMLSLB/FMLSLT and BFMLSLB/BFMLSLT widening multiply-subtract at VL=128.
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
    ADDR x1, fmlslb_zn
    ld1h {z2.h}, p0/z, [x1]
    ADDR x1, fmlslb_zm
    ld1h {z3.h}, p0/z, [x1]
    ADDR x1, fmlslb_acc
    ld1w {z0.s}, p0/z, [x1]
    .word 0x64a3a040
    add x4, sp, #0
    st1w {z0.s}, p0, [x4]
    CHECKQ 0, fmlslb_exp
    ADDR x1, fmlslt_zn
    ld1h {z2.h}, p0/z, [x1]
    ADDR x1, fmlslt_zm
    ld1h {z3.h}, p0/z, [x1]
    ADDR x1, fmlslt_acc
    ld1w {z0.s}, p0/z, [x1]
    .word 0x64a3a440
    add x4, sp, #32
    st1w {z0.s}, p0, [x4]
    CHECKQ 32, fmlslt_exp
    ADDR x1, bfmlslb_zn
    ld1h {z2.h}, p0/z, [x1]
    ADDR x1, bfmlslb_zm
    ld1h {z3.h}, p0/z, [x1]
    ADDR x1, bfmlslb_acc
    ld1w {z0.s}, p0/z, [x1]
    .word 0x64e3a040
    add x4, sp, #64
    st1w {z0.s}, p0, [x4]
    CHECKQ 64, bfmlslb_exp
    ADDR x1, bfmlslt_zn
    ld1h {z2.h}, p0/z, [x1]
    ADDR x1, bfmlslt_zm
    ld1h {z3.h}, p0/z, [x1]
    ADDR x1, bfmlslt_acc
    ld1w {z0.s}, p0/z, [x1]
    .word 0x64e3a440
    add x4, sp, #96
    st1w {z0.s}, p0, [x4]
    CHECKQ 96, bfmlslt_exp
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
fmlslb_zn: .hword 0x3c00,0x4000,0x3800,0xbe00,0x0,0x4200,0x3400,0xc000
.balign 16
fmlslb_zm: .hword 0x4000,0x3c00,0x4000,0x3800,0x3c00,0x3c00,0x4000,0x4000
.balign 16
fmlslb_acc: .word 0x3f800000,0x40000000,0x40400000,0x40800000
.balign 16
fmlslb_exp: .word 0xbf800000,0x3f800000,0x40400000,0x40600000
.balign 16
fmlslt_zn: .hword 0x3c00,0x4000,0x3800,0xbe00,0x0,0x4200,0x3400,0xc000
.balign 16
fmlslt_zm: .hword 0x4000,0x3c00,0x4000,0x3800,0x3c00,0x3c00,0x4000,0x4000
.balign 16
fmlslt_acc: .word 0x3f800000,0x40000000,0x40400000,0x40800000
.balign 16
fmlslt_exp: .word 0xbf800000,0x40300000,0x0,0x41000000
.balign 16
bfmlslb_zn: .hword 0x3f80,0x4000,0x3f00,0xbfc0,0x0,0x4040,0x3e80,0xc000
.balign 16
bfmlslb_zm: .hword 0x4000,0x3f80,0x4000,0x3f00,0x3f80,0x3f80,0x4000,0x4000
.balign 16
bfmlslb_acc: .word 0x3f800000,0x40000000,0x40400000,0x40800000
.balign 16
bfmlslb_exp: .word 0xbf800000,0x3f800000,0x40400000,0x40600000
.balign 16
bfmlslt_zn: .hword 0x3f80,0x4000,0x3f00,0xbfc0,0x0,0x4040,0x3e80,0xc000
.balign 16
bfmlslt_zm: .hword 0x4000,0x3f80,0x4000,0x3f00,0x3f80,0x3f80,0x4000,0x4000
.balign 16
bfmlslt_acc: .word 0x3f800000,0x40000000,0x40400000,0x40800000
.balign 16
bfmlslt_exp: .word 0xbf800000,0x40300000,0x0,0x41000000
