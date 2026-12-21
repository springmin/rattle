// SPDX-License-Identifier: Apache-2.0
// SVE2 FLOGB floating-point base-2 logarithm exponent at VL=128.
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
    ADDR x10, src_0
    ld1h {z1.h}, p1/z, [x10]
    ADDR x10, init_0
    ld1h {z0.h}, p1/z, [x10]
    flogb z0.h, p0/m, z1.h
    add x9, sp, #0
    st1h {z0.h}, p1, [x9]
    ptrue p0.h
    ADDR x10, src_1
    ld1h {z1.h}, p1/z, [x10]
    ADDR x10, init_1
    ld1h {z0.h}, p1/z, [x10]
    flogb z0.h, p0/m, z1.h
    add x9, sp, #16
    st1h {z0.h}, p1, [x9]
    mov x2, #3
    whilelt p0.h, xzr, x2
    ADDR x10, src_2
    ld1h {z1.h}, p1/z, [x10]
    ADDR x10, init_2
    ld1h {z0.h}, p1/z, [x10]
    flogb z0.h, p0/m, z1.h
    add x9, sp, #32
    st1h {z0.h}, p1, [x9]
    ptrue p0.s
    ADDR x10, src_3
    ld1w {z1.s}, p1/z, [x10]
    ADDR x10, init_3
    ld1w {z0.s}, p1/z, [x10]
    flogb z0.s, p0/m, z1.s
    add x9, sp, #48
    st1w {z0.s}, p1, [x9]
    ptrue p0.s
    ADDR x10, src_4
    ld1w {z1.s}, p1/z, [x10]
    ADDR x10, init_4
    ld1w {z0.s}, p1/z, [x10]
    flogb z0.s, p0/m, z1.s
    add x9, sp, #64
    st1w {z0.s}, p1, [x9]
    mov x2, #2
    whilelt p0.s, xzr, x2
    ADDR x10, src_5
    ld1w {z1.s}, p1/z, [x10]
    ADDR x10, init_5
    ld1w {z0.s}, p1/z, [x10]
    flogb z0.s, p0/m, z1.s
    add x9, sp, #80
    st1w {z0.s}, p1, [x9]
    ptrue p0.d
    ADDR x10, src_6
    ld1d {z1.d}, p1/z, [x10]
    ADDR x10, init_6
    ld1d {z0.d}, p1/z, [x10]
    flogb z0.d, p0/m, z1.d
    add x9, sp, #96
    st1d {z0.d}, p1, [x9]
    ptrue p0.d
    ADDR x10, src_7
    ld1d {z1.d}, p1/z, [x10]
    ADDR x10, init_7
    ld1d {z0.d}, p1/z, [x10]
    flogb z0.d, p0/m, z1.d
    add x9, sp, #112
    st1d {z0.d}, p1, [x9]
    mov x2, #1
    whilelt p0.d, xzr, x2
    ADDR x10, src_8
    ld1d {z1.d}, p1/z, [x10]
    ADDR x10, init_8
    ld1d {z0.d}, p1/z, [x10]
    flogb z0.d, p0/m, z1.d
    add x9, sp, #128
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
src_0: .byte 0,60,0,64,0,56,0,66,0,188,0,68,0,62,0,52
.balign 16
init_0: .byte 85,85,85,85,85,85,85,85,85,85,85,85,85,85,85,85
.balign 16
src_1: .byte 0,60,0,64,0,56,0,66,0,4,255,3,1,0,0,0
.balign 16
init_1: .byte 85,85,85,85,85,85,85,85,85,85,85,85,85,85,85,85
.balign 16
src_2: .byte 0,60,0,64,0,56,0,66,0,188,0,68,0,62,0,52
.balign 16
init_2: .byte 85,85,85,85,85,85,85,85,85,85,85,85,85,85,85,85
.balign 16
src_3: .byte 0,0,128,63,0,0,0,64,0,0,0,63,0,0,64,64
.balign 16
init_3: .byte 85,85,85,85,85,85,85,85,85,85,85,85,85,85,85,85
.balign 16
src_4: .byte 0,0,128,0,255,255,127,0,0,0,0,0,0,0,0,128
.balign 16
init_4: .byte 85,85,85,85,85,85,85,85,85,85,85,85,85,85,85,85
.balign 16
src_5: .byte 0,0,128,191,0,0,128,64,0,0,192,63,0,0,128,62
.balign 16
init_5: .byte 85,85,85,85,85,85,85,85,85,85,85,85,85,85,85,85
.balign 16
src_6: .byte 0,0,0,0,0,0,240,63,0,0,0,0,0,0,0,64
.balign 16
init_6: .byte 85,85,85,85,85,85,85,85,85,85,85,85,85,85,85,85
.balign 16
src_7: .byte 0,0,0,0,0,0,16,0,255,255,255,255,255,255,15,0
.balign 16
init_7: .byte 85,85,85,85,85,85,85,85,85,85,85,85,85,85,85,85
.balign 16
src_8: .byte 0,0,0,0,0,0,240,63,0,0,0,0,0,0,0,64
.balign 16
init_8: .byte 85,85,85,85,85,85,85,85,85,85,85,85,85,85,85,85
.balign 16
exp_0: .byte 0,0,0,60,0,188,0,60,0,0,0,64,0,0,0,192
.balign 16
exp_1: .byte 0,0,0,60,0,188,0,60,0,203,128,203,0,206,0,252
.balign 16
exp_2: .byte 0,0,0,60,0,188,85,85,85,85,85,85,85,85,85,85
.balign 16
exp_3: .byte 0,0,0,0,0,0,128,63,0,0,128,191,0,0,128,63
.balign 16
exp_4: .byte 0,0,252,194,0,0,254,194,0,0,128,255,0,0,128,255
.balign 16
exp_5: .byte 0,0,0,0,0,0,0,64,85,85,85,85,85,85,85,85
.balign 16
exp_6: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,240,63
.balign 16
exp_7: .byte 0,0,0,0,0,240,143,192,0,0,0,0,0,248,143,192
.balign 16
exp_8: .byte 0,0,0,0,0,0,0,0,85,85,85,85,85,85,85,85
.balign 16
