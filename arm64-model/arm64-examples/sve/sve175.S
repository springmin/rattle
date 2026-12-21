// SPDX-License-Identifier: Apache-2.0
// SVE2 FMMLA widening FP16 to FP32 at VL=256.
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
    ADDR x10, acc_0
    ld1w {z0.s}, p0/z, [x10]
    ADDR x10, op1_0
    ld1h {z1.h}, p0/z, [x10]
    ADDR x10, op2_0
    ld1h {z2.h}, p0/z, [x10]
    .inst 0x6422E420
    add x9, sp, #0
    st1w {z0.s}, p0, [x9]
    ADDR x10, acc_1
    ld1w {z0.s}, p0/z, [x10]
    ADDR x10, op1_1
    ld1h {z1.h}, p0/z, [x10]
    ADDR x10, op2_1
    ld1h {z2.h}, p0/z, [x10]
    .inst 0x6422E420
    add x9, sp, #32
    st1w {z0.s}, p0, [x9]
    CHECKQ 0, exp_0_0
    CHECKQ 8, exp_0_1
    CHECKQ 16, exp_0_2
    CHECKQ 24, exp_0_3
    CHECKQ 32, exp_1_0
    CHECKQ 40, exp_1_1
    CHECKQ 48, exp_1_2
    CHECKQ 56, exp_1_3
    add sp, sp, #4096
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #75
    mov x8, #94
    svc #0
.section .data
.balign 16
op1_0: .byte 0,60,0,64,0,66,0,68,0,69,0,70,0,71,0,72,0,60,0,64,0,66,0,68,0,69,0,70,0,71,0,72
.balign 8
op2_0: .byte 0,60,0,192,0,56,0,62,0,188,0,52,0,64,0,184,0,60,0,192,0,56,0,62,0,188,0,52,0,64,0,184
.balign 8
acc_0: .byte 0,0,128,63,0,0,32,192,0,0,80,64,0,0,0,63,0,0,128,63,0,0,32,192,0,0,80,64,0,0,0,63
.balign 8
exp_0_0: .byte 0,0,176,64,0,0,128,63
.balign 8
exp_0_1: .byte 0,0,60,65,0,0,224,64
.balign 8
exp_0_2: .byte 0,0,176,64,0,0,128,63
.balign 8
exp_0_3: .byte 0,0,60,65,0,0,224,64
.balign 8
op1_1: .byte 0,60,0,60,0,188,0,56,0,0,0,64,0,62,0,190,0,60,0,60,0,188,0,56,0,0,0,64,0,62,0,190
.balign 8
op2_1: .byte 0,60,0,188,0,60,0,64,0,0,0,184,0,64,0,60,0,60,0,188,0,60,0,64,0,0,0,184,0,64,0,60
.balign 8
acc_1: .byte 0,0,0,0,0,0,128,63,0,0,128,191,0,0,128,62,0,0,0,0,0,0,128,63,0,0,128,191,0,0,128,62
.balign 8
exp_1_0: .byte 0,0,0,0,0,0,128,191
.balign 8
exp_1_1: .byte 0,0,144,192,0,0,64,63
.balign 8
exp_1_2: .byte 0,0,0,0,0,0,128,191
.balign 8
exp_1_3: .byte 0,0,144,192,0,0,64,63
.balign 8
