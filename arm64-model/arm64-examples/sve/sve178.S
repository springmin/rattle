// SPDX-License-Identifier: Apache-2.0
// SVE2 BFDOT indexed BFloat16 dot product at VL=128.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECKQ off, label
    ldr x5, [sp, #\off]
    ADDR x10, \label
    ldr x6, [x10]
    cmp x5, x6
    b.ne fail
.endm
_start:
    sub sp, sp, #4096
    ptrue p0.b
    ADDR x10, acc
    ld1w {z0.s}, p0/z, [x10]
    ADDR x10, zn
    ld1h {z1.h}, p0/z, [x10]
    ADDR x10, zm
    ld1h {z2.h}, p0/z, [x10]
    bfdot z0.s, z1.h, z2.h[0]
    add x9, sp, #0
    st1w {z0.s}, p0, [x9]
    ADDR x10, acc
    ld1w {z0.s}, p0/z, [x10]
    ADDR x10, zn
    ld1h {z1.h}, p0/z, [x10]
    ADDR x10, zm
    ld1h {z2.h}, p0/z, [x10]
    bfdot z0.s, z1.h, z2.h[1]
    add x9, sp, #16
    st1w {z0.s}, p0, [x9]
    ADDR x10, acc
    ld1w {z0.s}, p0/z, [x10]
    ADDR x10, zn
    ld1h {z1.h}, p0/z, [x10]
    ADDR x10, zm
    ld1h {z2.h}, p0/z, [x10]
    bfdot z0.s, z1.h, z2.h[2]
    add x9, sp, #32
    st1w {z0.s}, p0, [x9]
    ADDR x10, acc
    ld1w {z0.s}, p0/z, [x10]
    ADDR x10, zn
    ld1h {z1.h}, p0/z, [x10]
    ADDR x10, zm
    ld1h {z2.h}, p0/z, [x10]
    bfdot z0.s, z1.h, z2.h[3]
    add x9, sp, #48
    st1w {z0.s}, p0, [x9]
    CHECKQ 0, exp_0_0
    CHECKQ 8, exp_0_1
    CHECKQ 16, exp_1_0
    CHECKQ 24, exp_1_1
    CHECKQ 32, exp_2_0
    CHECKQ 40, exp_2_1
    CHECKQ 48, exp_3_0
    CHECKQ 56, exp_3_1
    add sp, sp, #4096
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #78
    mov x8, #94
    svc #0
.section .data
.balign 16
zn: .byte 128,63,0,64,64,64,128,191,0,63,192,63,0,64,0,191
.balign 8
zm: .byte 0,64,64,64,128,64,128,191,0,63,192,63,32,64,0,191
.balign 8
acc: .byte 0,0,128,63,0,0,0,64,0,0,64,64,0,0,128,64
.balign 8
exp_0: .byte 0,0,16,65,0,0,160,64,0,0,8,65,0,0,208,64
.balign 8
exp_0_0: .byte 0,0,16,65,0,0,160,64
.balign 8
exp_0_1: .byte 0,0,8,65,0,0,208,64
.balign 8
exp_1: .byte 0,0,64,64,0,0,112,65,0,0,96,64,0,0,72,65
.balign 8
exp_1_0: .byte 0,0,64,64,0,0,112,65
.balign 8
exp_1_1: .byte 0,0,96,64,0,0,72,65
.balign 8
exp_2: .byte 0,0,144,64,0,0,0,64,0,0,176,64,0,0,136,64
.balign 8
exp_2_0: .byte 0,0,144,64,0,0,0,64
.balign 8
exp_2_1: .byte 0,0,176,64,0,0,136,64
.balign 8
exp_3: .byte 0,0,32,64,0,0,32,65,0,0,96,64,0,0,20,65
.balign 8
exp_3_0: .byte 0,0,32,64,0,0,32,65
.balign 8
exp_3_1: .byte 0,0,96,64,0,0,20,65
.balign 8
