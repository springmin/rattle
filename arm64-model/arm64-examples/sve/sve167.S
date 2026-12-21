// SPDX-License-Identifier: Apache-2.0
// SVE2 BFSCALE bfloat16 exponent adjust at VL=128.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECK off, label
    add x0, sp, #\off
    ADDR x10, \label
    ld1b {z1.b}, p1/z, [x0]
    ld1b {z2.b}, p1/z, [x10]
    cmpne p2.b, p1/z, z1.b, z2.b
    ptest p1, p2.b
    b.ne fail
.endm
_start:
    sub sp, sp, #4096
    ptrue p1.b
    ptrue p0.h
    ADDR x10, x0
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, s0
    ld1h {z1.h}, p1/z, [x10]
    .inst 0x65098020
    add x9, sp, #0
    st1h {z0.h}, p1, [x9]
    ptrue p0.h
    ADDR x10, x1
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, s1
    ld1h {z1.h}, p1/z, [x10]
    .inst 0x65098020
    add x9, sp, #16
    st1h {z0.h}, p1, [x9]
    ptrue p0.h
    ADDR x10, x2
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, s2
    ld1h {z1.h}, p1/z, [x10]
    .inst 0x65098020
    add x9, sp, #32
    st1h {z0.h}, p1, [x9]
    ptrue p0.h
    ADDR x10, x3
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, s3
    ld1h {z1.h}, p1/z, [x10]
    .inst 0x65098020
    add x9, sp, #48
    st1h {z0.h}, p1, [x9]
    mov x2, #3
    whilelt p0.h, xzr, x2
    ADDR x10, x4
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, s4
    ld1h {z1.h}, p1/z, [x10]
    .inst 0x65098020
    add x9, sp, #64
    st1h {z0.h}, p1, [x9]
    CHECK 0, exp_0
    CHECK 16, exp_1
    CHECK 32, exp_2
    CHECK 48, exp_3
    CHECK 64, exp_4
    add sp, sp, #4096
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #70
    mov x8, #94
    svc #0
.section .data
.balign 16
x0: .byte 128,63,0,64,64,64,64,192,0,63,128,191,128,0,127,127
.balign 16
s0: .byte 1,0,2,0,255,255,254,255,3,0,1,0,127,0,0,0
.balign 16
exp_0: .byte 0,64,0,65,192,63,64,191,128,64,0,192,0,64,127,127
.balign 16
x1: .byte 0,0,0,128,128,127,128,255,192,127,129,127,127,127,128,191
.balign 16
s1: .byte 5,0,5,0,251,255,5,0,1,0,1,0,1,0,0,128
.balign 16
exp_1: .byte 0,0,0,128,128,127,128,255,192,127,193,127,128,127,0,128
.balign 16
x2: .byte 127,0,126,0,1,0,128,63,32,64,96,64,0,63,128,191
.balign 16
s2: .byte 255,255,255,255,255,255,122,255,123,255,123,255,122,255,106,255
.balign 16
exp_2: .byte 64,0,63,0,0,0,0,0,2,0,4,0,0,0,0,128
.balign 16
x3: .byte 127,0,100,0,1,0,2,0,64,0,16,0,127,127,127,255
.balign 16
s3: .byte 1,0,255,255,133,0,132,0,1,0,255,255,255,255,1,0
.balign 16
exp_3: .byte 254,0,50,0,128,63,128,63,128,0,8,0,255,126,128,255
.balign 16
x4: .byte 128,63,64,192,127,0,0,64,128,191,128,127,0,63,64,64
.balign 16
s4: .byte 1,0,255,255,1,0,2,0,255,255,5,0,255,255,1,0
.balign 16
exp_4: .byte 0,64,192,191,254,0,0,64,128,191,128,127,0,63,64,64
.balign 16
