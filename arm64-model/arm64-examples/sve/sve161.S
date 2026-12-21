// SPDX-License-Identifier: Apache-2.0
// SVE FSCALE floating-point adjust exponent at VL=128.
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
    ADDR x10, zsrc_0
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, esrc_0
    ld1h {z1.h}, p1/z, [x10]
    fscale z0.h, p0/m, z0.h, z1.h
    add x9, sp, #0
    st1h {z0.h}, p1, [x9]
    ptrue p0.h
    ADDR x10, zsrc_1
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, esrc_1
    ld1h {z1.h}, p1/z, [x10]
    fscale z0.h, p0/m, z0.h, z1.h
    add x9, sp, #16
    st1h {z0.h}, p1, [x9]
    mov x2, #3
    whilelt p0.h, xzr, x2
    ADDR x10, zsrc_2
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, esrc_2
    ld1h {z1.h}, p1/z, [x10]
    fscale z0.h, p0/m, z0.h, z1.h
    add x9, sp, #32
    st1h {z0.h}, p1, [x9]
    ptrue p0.h
    ADDR x10, zsrc_3
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, esrc_3
    ld1h {z1.h}, p1/z, [x10]
    fscale z0.h, p0/m, z0.h, z1.h
    add x9, sp, #48
    st1h {z0.h}, p1, [x9]
    ptrue p0.s
    ADDR x10, zsrc_4
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, esrc_4
    ld1w {z1.s}, p1/z, [x10]
    fscale z0.s, p0/m, z0.s, z1.s
    add x9, sp, #64
    st1w {z0.s}, p1, [x9]
    ptrue p0.s
    ADDR x10, zsrc_5
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, esrc_5
    ld1w {z1.s}, p1/z, [x10]
    fscale z0.s, p0/m, z0.s, z1.s
    add x9, sp, #80
    st1w {z0.s}, p1, [x9]
    ptrue p0.s
    ADDR x10, zsrc_6
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, esrc_6
    ld1w {z1.s}, p1/z, [x10]
    fscale z0.s, p0/m, z0.s, z1.s
    add x9, sp, #96
    st1w {z0.s}, p1, [x9]
    ptrue p0.s
    ADDR x10, zsrc_7
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, esrc_7
    ld1w {z1.s}, p1/z, [x10]
    fscale z0.s, p0/m, z0.s, z1.s
    add x9, sp, #112
    st1w {z0.s}, p1, [x9]
    ptrue p0.s
    ADDR x10, zsrc_8
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, esrc_8
    ld1w {z1.s}, p1/z, [x10]
    fscale z0.s, p0/m, z0.s, z1.s
    add x9, sp, #128
    st1w {z0.s}, p1, [x9]
    mov x2, #2
    whilelt p0.s, xzr, x2
    ADDR x10, zsrc_9
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, esrc_9
    ld1w {z1.s}, p1/z, [x10]
    fscale z0.s, p0/m, z0.s, z1.s
    add x9, sp, #144
    st1w {z0.s}, p1, [x9]
    ptrue p0.s
    ADDR x10, zsrc_10
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, esrc_10
    ld1w {z1.s}, p1/z, [x10]
    fscale z0.s, p0/m, z0.s, z1.s
    add x9, sp, #160
    st1w {z0.s}, p1, [x9]
    ptrue p0.d
    ADDR x10, zsrc_11
    ld1d {z0.d}, p1/z, [x10]
    ADDR x10, esrc_11
    ld1d {z1.d}, p1/z, [x10]
    fscale z0.d, p0/m, z0.d, z1.d
    add x9, sp, #176
    st1d {z0.d}, p1, [x9]
    ptrue p0.d
    ADDR x10, zsrc_12
    ld1d {z0.d}, p1/z, [x10]
    ADDR x10, esrc_12
    ld1d {z1.d}, p1/z, [x10]
    fscale z0.d, p0/m, z0.d, z1.d
    add x9, sp, #192
    st1d {z0.d}, p1, [x9]
    ptrue p0.d
    ADDR x10, zsrc_13
    ld1d {z0.d}, p1/z, [x10]
    ADDR x10, esrc_13
    ld1d {z1.d}, p1/z, [x10]
    fscale z0.d, p0/m, z0.d, z1.d
    add x9, sp, #208
    st1d {z0.d}, p1, [x9]
    mov x2, #1
    whilelt p0.d, xzr, x2
    ADDR x10, zsrc_14
    ld1d {z0.d}, p1/z, [x10]
    ADDR x10, esrc_14
    ld1d {z1.d}, p1/z, [x10]
    fscale z0.d, p0/m, z0.d, z1.d
    add x9, sp, #224
    st1d {z0.d}, p1, [x9]
    ptrue p0.d
    ADDR x10, zsrc_15
    ld1d {z0.d}, p1/z, [x10]
    ADDR x10, esrc_15
    ld1d {z1.d}, p1/z, [x10]
    fscale z0.d, p0/m, z0.d, z1.d
    add x9, sp, #240
    st1d {z0.d}, p1, [x9]
    CHECK 0, exp_0
    CHECK 16, exp_1
    CHECK 32, exp_2
    CHECK 48, exp_3
    CHECK 64, exp_4
    CHECK 80, exp_5
    CHECK 96, exp_6
    CHECK 112, exp_7
    CHECK 128, exp_8
    CHECK 144, exp_9
    CHECK 160, exp_10
    CHECK 176, exp_11
    CHECK 192, exp_12
    CHECK 208, exp_13
    CHECK 224, exp_14
    CHECK 240, exp_15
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
zsrc_0: .byte 0,60,0,56,0,66,0,193,0,0,0,128,0,4,255,3
.balign 16
esrc_0: .byte 1,0,2,0,255,255,254,255,5,0,5,0,14,0,24,0
.balign 16
zsrc_1: .byte 0,124,0,252,0,126,1,124,0,60,0,62,0,4,255,3
.balign 16
esrc_1: .byte 10,0,246,255,1,0,1,0,255,127,0,128,242,255,255,255
.balign 16
zsrc_2: .byte 0,60,0,56,0,66,0,193,0,0,0,128,0,4,255,3
.balign 16
esrc_2: .byte 1,0,2,0,255,255,254,255,5,0,5,0,14,0,24,0
.balign 16
zsrc_3: .byte 0,60,0,65,0,67,0,56,0,60,0,65,0,67,0,56
.balign 16
esrc_3: .byte 231,255,232,255,232,255,232,255,231,255,232,255,232,255,232,255
.balign 16
zsrc_4: .byte 0,0,128,63,0,0,192,63,0,0,64,64,0,0,32,192
.balign 16
esrc_4: .byte 1,0,0,0,108,255,255,255,127,0,0,0,0,0,0,128
.balign 16
zsrc_5: .byte 0,0,128,63,0,0,0,63,0,0,64,64,0,0,32,192
.balign 16
esrc_5: .byte 1,0,0,0,2,0,0,0,255,255,255,255,254,255,255,255
.balign 16
zsrc_6: .byte 0,0,0,0,0,0,0,128,0,0,128,127,0,0,128,255
.balign 16
esrc_6: .byte 5,0,0,0,5,0,0,0,251,255,255,255,5,0,0,0
.balign 16
zsrc_7: .byte 0,0,128,63,0,0,192,63,0,0,128,0,255,255,127,0
.balign 16
esrc_7: .byte 107,255,255,255,108,255,255,255,127,0,0,0,149,0,0,0
.balign 16
zsrc_8: .byte 0,0,192,127,1,0,128,127,0,0,128,63,0,0,192,63
.balign 16
esrc_8: .byte 1,0,0,0,1,0,0,0,255,255,255,127,0,0,0,128
.balign 16
zsrc_9: .byte 0,0,128,63,0,0,192,63,0,0,64,64,0,0,32,192
.balign 16
esrc_9: .byte 1,0,0,0,108,255,255,255,127,0,0,0,0,0,0,128
.balign 16
zsrc_10: .byte 0,0,128,63,0,0,32,64,0,0,96,64,0,0,0,63
.balign 16
esrc_10: .byte 106,255,255,255,107,255,255,255,107,255,255,255,107,255,255,255
.balign 16
zsrc_11: .byte 0,0,0,0,0,0,240,63,0,0,0,0,0,0,248,63
.balign 16
esrc_11: .byte 1,0,0,0,0,0,0,0,207,251,255,255,255,255,255,255
.balign 16
zsrc_12: .byte 0,0,0,0,0,0,240,63,0,0,0,0,0,0,224,63
.balign 16
esrc_12: .byte 1,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0
.balign 16
zsrc_13: .byte 0,0,0,0,0,0,16,0,255,255,255,255,255,255,15,0
.balign 16
esrc_13: .byte 255,3,0,0,0,0,0,0,50,4,0,0,0,0,0,0
.balign 16
zsrc_14: .byte 0,0,0,0,0,0,240,63,0,0,0,0,0,0,248,63
.balign 16
esrc_14: .byte 1,0,0,0,0,0,0,0,207,251,255,255,255,255,255,255
.balign 16
zsrc_15: .byte 0,0,0,0,0,0,240,63,0,0,0,0,0,0,4,64
.balign 16
esrc_15: .byte 205,251,255,255,255,255,255,255,206,251,255,255,255,255,255,255
.balign 16
exp_0: .byte 0,64,0,64,0,62,0,185,0,0,0,128,0,60,254,99
.balign 16
exp_1: .byte 0,124,0,252,0,126,1,126,0,124,0,0,0,0,0,2
.balign 16
exp_2: .byte 0,64,0,64,0,62,0,193,0,0,0,128,0,4,255,3
.balign 16
exp_3: .byte 0,0,2,0,4,0,0,0,0,0,2,0,4,0,0,0
.balign 16
exp_4: .byte 0,0,0,64,3,0,0,0,0,0,128,127,0,0,0,128
.balign 16
exp_5: .byte 0,0,0,64,0,0,0,64,0,0,192,63,0,0,32,191
.balign 16
exp_6: .byte 0,0,0,0,0,0,0,128,0,0,128,127,0,0,128,255
.balign 16
exp_7: .byte 1,0,0,0,3,0,0,0,0,0,0,64,254,255,255,74
.balign 16
exp_8: .byte 0,0,192,127,1,0,192,127,0,0,128,127,0,0,0,0
.balign 16
exp_9: .byte 0,0,0,64,3,0,0,0,0,0,64,64,0,0,32,192
.balign 16
exp_10: .byte 0,0,0,0,2,0,0,0,4,0,0,0,0,0,0,0
.balign 16
exp_11: .byte 0,0,0,0,0,0,0,64,3,0,0,0,0,0,0,0
.balign 16
exp_12: .byte 0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,64
.balign 16
exp_13: .byte 0,0,0,0,0,0,0,64,254,255,255,255,255,255,47,67
.balign 16
exp_14: .byte 0,0,0,0,0,0,0,64,0,0,0,0,0,0,248,63
.balign 16
exp_15: .byte 0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0
.balign 16
