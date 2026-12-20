// SPDX-License-Identifier: Apache-2.0
// Exercises SVE FP16 pairwise FADDP/FMAXP/FMINP/FMAXNMP/FMINNMP at VL=256.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    sub sp, sp, #320
    ptrue p0.b
    mov x9, sp
    ADDR x1, src_a
    ADDR x2, src_b
    ld1h {z0.h}, p0/z, [x1]
    ld1h {z1.h}, p0/z, [x2]
    faddp z0.h, p0/m, z0.h, z1.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #32
    ADDR x1, src_a
    ADDR x2, src_b
    ld1h {z0.h}, p0/z, [x1]
    ld1h {z1.h}, p0/z, [x2]
    mov x4, #5
    whilelt p1.h, xzr, x4
    faddp z0.h, p1/m, z0.h, z1.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #32
    ADDR x1, src_a
    ADDR x2, src_b
    ld1h {z0.h}, p0/z, [x1]
    ld1h {z1.h}, p0/z, [x2]
    fmaxp z0.h, p0/m, z0.h, z1.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #32
    ADDR x1, src_a
    ADDR x2, src_b
    ld1h {z0.h}, p0/z, [x1]
    ld1h {z1.h}, p0/z, [x2]
    mov x4, #5
    whilelt p1.h, xzr, x4
    fmaxp z0.h, p1/m, z0.h, z1.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #32
    ADDR x1, src_a
    ADDR x2, src_b
    ld1h {z0.h}, p0/z, [x1]
    ld1h {z1.h}, p0/z, [x2]
    fminp z0.h, p0/m, z0.h, z1.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #32
    ADDR x1, src_a
    ADDR x2, src_b
    ld1h {z0.h}, p0/z, [x1]
    ld1h {z1.h}, p0/z, [x2]
    mov x4, #5
    whilelt p1.h, xzr, x4
    fminp z0.h, p1/m, z0.h, z1.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #32
    ADDR x1, src_a
    ADDR x2, src_b
    ld1h {z0.h}, p0/z, [x1]
    ld1h {z1.h}, p0/z, [x2]
    fmaxnmp z0.h, p0/m, z0.h, z1.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #32
    ADDR x1, src_a
    ADDR x2, src_b
    ld1h {z0.h}, p0/z, [x1]
    ld1h {z1.h}, p0/z, [x2]
    mov x4, #5
    whilelt p1.h, xzr, x4
    fmaxnmp z0.h, p1/m, z0.h, z1.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #32
    ADDR x1, src_a
    ADDR x2, src_b
    ld1h {z0.h}, p0/z, [x1]
    ld1h {z1.h}, p0/z, [x2]
    fminnmp z0.h, p0/m, z0.h, z1.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #32
    ADDR x1, src_a
    ADDR x2, src_b
    ld1h {z0.h}, p0/z, [x1]
    ld1h {z1.h}, p0/z, [x2]
    mov x4, #5
    whilelt p1.h, xzr, x4
    fminnmp z0.h, p1/m, z0.h, z1.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #32
    mov x0, sp
    ADDR x10, expected
    mov x12, #10
check_loop:
    ld1b {z0.b}, p0/z, [x0]
    ld1b {z1.b}, p0/z, [x10]
    cmpne p2.b, p0/z, z0.b, z1.b
    ptest p0, p2.b
    b.ne fail
    add x0, x0, #32
    add x10, x10, #32
    subs x12, x12, #1
    b.ne check_loop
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
src_a: .hword 15360,16384,16896,17408,17664,17920,18176,18432,18560,18688,18816,18944,19072,19200,19328,19456
src_b: .hword 19712,19840,19968,20096,20224,20352,20480,20544,18688,18944,19200,19456,19584,19712,19840,19968
.balign 16
expected: .byte 0,66,64,81,0,71,64,82,128,73,64,83,128,75,32,84,192,76,128,77,192,77,128,79,192,78,192,80,192,79,192,81,0,66,64,81,0,71,64,82,128,73,0,70,0,71,0,72,128,72,0,73,128,73,0,74,128,74,0,75,128,75,0,76,0,64,128,77,0,68,128,78,0,70,128,79,0,72,64,80,0,73,0,74,0,74,0,76,0,75,0,77,0,76,0,78,0,64,128,77,0,68,128,78,0,70,0,70,0,71,0,72,128,72,0,73,128,73,0,74,128,74,0,75,128,75,0,76,0,60,0,77,0,66,0,78,0,69,0,79,0,71,0,80,128,72,0,73,128,73,0,75,128,74,128,76,128,75,128,77,0,60,0,77,0,66,0,78,0,69,0,70,0,71,0,72,128,72,0,73,128,73,0,74,128,74,0,75,128,75,0,76,0,64,128,77,0,68,128,78,0,70,128,79,0,72,64,80,0,73,0,74,0,74,0,76,0,75,0,77,0,76,0,78,0,64,128,77,0,68,128,78,0,70,0,70,0,71,0,72,128,72,0,73,128,73,0,74,128,74,0,75,128,75,0,76,0,60,0,77,0,66,0,78,0,69,0,79,0,71,0,80,128,72,0,73,128,73,0,75,128,74,128,76,128,75,128,77,0,60,0,77,0,66,0,78,0,69,0,70,0,71,0,72,128,72,0,73,128,73,0,74,128,74,0,75,128,75,0,76
