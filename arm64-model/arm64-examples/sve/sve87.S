// SPDX-License-Identifier: Apache-2.0
// Exercises SVE2 BFCVT/BFCVTNT FP32-to-BF16 narrowing conversions at VL=256.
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
    ptrue p1.b
    ADDR x1, src
    ld1w {z2.s}, p0/z, [x1]
    ADDR x1, init
    ld1h {z0.h}, p0/z, [x1]
    .word 0x658aa440
    add x4, sp, #0
    st1w {z0.s}, p0, [x4]
    CHECKQ 0, bfcvt_full_exp
    CHECKQ 16, bfcvt_full_exp16
    ptrue p1.b
    ADDR x1, src
    ld1w {z2.s}, p0/z, [x1]
    ADDR x1, init
    ld1h {z0.h}, p0/z, [x1]
    .word 0x648aa440
    add x4, sp, #32
    st1w {z0.s}, p0, [x4]
    CHECKQ 32, bfcvtnt_full_exp
    CHECKQ 48, bfcvtnt_full_exp16
    mov x0, #0
    mov x1, #5
    whilelt p1.s, x0, x1
    ADDR x1, src
    ld1w {z2.s}, p0/z, [x1]
    ADDR x1, init
    ld1h {z0.h}, p0/z, [x1]
    .word 0x658aa440
    add x4, sp, #64
    st1w {z0.s}, p0, [x4]
    CHECKQ 64, bfcvt_part_exp
    CHECKQ 80, bfcvt_part_exp16
    mov x0, #0
    mov x1, #5
    whilelt p1.s, x0, x1
    ADDR x1, src
    ld1w {z2.s}, p0/z, [x1]
    ADDR x1, init
    ld1h {z0.h}, p0/z, [x1]
    .word 0x648aa440
    add x4, sp, #96
    st1w {z0.s}, p0, [x4]
    CHECKQ 96, bfcvtnt_part_exp
    CHECKQ 112, bfcvtnt_part_exp16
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
src: .word 0x3f808000,0x3f818000,0xc0200000,0x3f810000,0x80000000,0x1,0x7f7f8000,0x7f800001
.balign 16
init: .hword 0xaaaa,0xbbbb,0xaaaa,0xbbbb,0xaaaa,0xbbbb,0xaaaa,0xbbbb,0xaaaa,0xbbbb,0xaaaa,0xbbbb,0xaaaa,0xbbbb,0xaaaa,0xbbbb
.balign 16
bfcvt_full_exp: .word 0x3f80,0x3f82,0xc020,0x3f81
.balign 16
bfcvt_full_exp16: .word 0x8000,0x0,0x7f80,0x7fc0
.balign 16
bfcvtnt_full_exp: .word 0x3f80aaaa,0x3f82aaaa,0xc020aaaa,0x3f81aaaa
.balign 16
bfcvtnt_full_exp16: .word 0x8000aaaa,0xaaaa,0x7f80aaaa,0x7fc0aaaa
.balign 16
bfcvt_part_exp: .word 0x3f80,0x3f82,0xc020,0x3f81
.balign 16
bfcvt_part_exp16: .word 0x8000,0xbbbbaaaa,0xbbbbaaaa,0xbbbbaaaa
.balign 16
bfcvtnt_part_exp: .word 0x3f80aaaa,0x3f82aaaa,0xc020aaaa,0x3f81aaaa
.balign 16
bfcvtnt_part_exp16: .word 0x8000aaaa,0xbbbbaaaa,0xbbbbaaaa,0xbbbbaaaa
