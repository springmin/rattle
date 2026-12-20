// SPDX-License-Identifier: Apache-2.0
// Exercises SVE integer compare-with-wide-elements at VL=128.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    sub sp, sp, #240
    ptrue p0.b
    mov z30.b, #0
    mov z31.b, #-1
    mov x9, sp
    ADDR x1, c0s
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, c0w
    ld1d {z1.d}, p0/z, [x1]
    ptrue p1.b
    cmpeq p2.b, p1/z, z0.b, z1.d
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c1s
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, c1w
    ld1d {z1.d}, p0/z, [x1]
    ptrue p1.b
    cmpeq p2.h, p1/z, z0.h, z1.d
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c2s
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, c2w
    ld1d {z1.d}, p0/z, [x1]
    ptrue p1.b
    cmpeq p2.s, p1/z, z0.s, z1.d
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c3s
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, c3w
    ld1d {z1.d}, p0/z, [x1]
    ptrue p1.b
    cmpne p2.b, p1/z, z0.b, z1.d
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c4s
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, c4w
    ld1d {z1.d}, p0/z, [x1]
    ptrue p1.b
    cmpne p2.s, p1/z, z0.s, z1.d
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c5s
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, c5w
    ld1d {z1.d}, p0/z, [x1]
    ptrue p1.b
    cmpgt p2.h, p1/z, z0.h, z1.d
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c6s
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, c6w
    ld1d {z1.d}, p0/z, [x1]
    ptrue p1.b
    cmpge p2.s, p1/z, z0.s, z1.d
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c7s
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, c7w
    ld1d {z1.d}, p0/z, [x1]
    ptrue p1.b
    cmplt p2.b, p1/z, z0.b, z1.d
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c8s
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, c8w
    ld1d {z1.d}, p0/z, [x1]
    ptrue p1.b
    cmple p2.h, p1/z, z0.h, z1.d
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c9s
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, c9w
    ld1d {z1.d}, p0/z, [x1]
    ptrue p1.b
    cmphi p2.b, p1/z, z0.b, z1.d
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c10s
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, c10w
    ld1d {z1.d}, p0/z, [x1]
    ptrue p1.b
    cmphs p2.h, p1/z, z0.h, z1.d
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c11s
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, c11w
    ld1d {z1.d}, p0/z, [x1]
    ptrue p1.b
    cmplo p2.s, p1/z, z0.s, z1.d
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c12s
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, c12w
    ld1d {z1.d}, p0/z, [x1]
    ptrue p1.b
    cmpls p2.b, p1/z, z0.b, z1.d
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c13s
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, c13w
    ld1d {z1.d}, p0/z, [x1]
    mov x4, #9
    whilelt p1.b, xzr, x4
    cmpgt p2.s, p1/z, z0.s, z1.d
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c14s
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, c14w
    ld1d {z1.d}, p0/z, [x1]
    mov x4, #9
    whilelt p1.b, xzr, x4
    cmphi p2.h, p1/z, z0.h, z1.d
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    mov x0, sp
    ADDR x10, expected
    mov x12, #15
check_loop:
    ld1b {z0.b}, p0/z, [x0]
    ld1b {z1.b}, p0/z, [x10]
    cmpne p2.b, p0/z, z0.b, z1.b
    ptest p0, p2.b
    b.ne fail
    add x0, x0, #16
    add x10, x10, #16
    subs x12, x12, #1
    b.ne check_loop
    add sp, sp, #240
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #70
    mov x8, #94
    svc #0
.section .data
.balign 64
c0s: .byte 0,1,127,255,128,2,254,5,10,246,64,192,42,214,7,249
c0w: .byte 1,0,0,0,0,0,0,0,246,255,255,255,255,255,255,255
c1s: .byte 0,0,1,0,255,127,255,255,0,128,2,0,254,255,5,0
c1w: .byte 1,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0
c2s: .byte 0,0,0,0,1,0,0,0,255,255,255,127,255,255,255,255
c2w: .byte 1,0,0,0,0,0,0,0,255,255,255,255,255,255,255,255
c3s: .byte 0,1,127,255,128,2,254,5,10,246,64,192,42,214,7,249
c3w: .byte 1,0,0,0,0,0,0,0,246,255,255,255,255,255,255,255
c4s: .byte 0,0,0,0,1,0,0,0,255,255,255,127,255,255,255,255
c4w: .byte 1,0,0,0,0,0,0,0,255,255,255,255,255,255,255,255
c5s: .byte 0,0,1,0,255,127,255,255,0,128,2,0,254,255,5,0
c5w: .byte 1,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0
c6s: .byte 0,0,0,0,1,0,0,0,255,255,255,127,255,255,255,255
c6w: .byte 1,0,0,0,0,0,0,0,255,255,255,255,255,255,255,255
c7s: .byte 0,1,127,255,128,2,254,5,10,246,64,192,42,214,7,249
c7w: .byte 1,0,0,0,0,0,0,0,246,255,255,255,255,255,255,255
c8s: .byte 0,0,1,0,255,127,255,255,0,128,2,0,254,255,5,0
c8w: .byte 1,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0
c9s: .byte 0,1,127,255,128,2,254,5,10,246,64,192,42,214,7,249
c9w: .byte 1,0,0,0,0,0,0,0,246,0,0,0,0,0,0,0
c10s: .byte 0,0,1,0,255,127,255,255,0,128,2,0,254,255,5,0
c10w: .byte 1,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0
c11s: .byte 0,0,0,0,1,0,0,0,255,255,255,127,255,255,255,255
c11w: .byte 1,0,0,0,0,0,0,0,255,255,255,255,0,0,0,0
c12s: .byte 0,1,127,255,128,2,254,5,10,246,64,192,42,214,7,249
c12w: .byte 1,0,0,0,0,0,0,0,246,0,0,0,0,0,0,0
c13s: .byte 0,0,0,0,1,0,0,0,255,255,255,127,255,255,255,255
c13w: .byte 1,0,0,0,0,0,0,0,255,255,255,255,255,255,255,255
c14s: .byte 0,0,1,0,255,127,255,255,0,128,2,0,254,255,5,0
c14w: .byte 1,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0
.balign 16
expected: .byte 0,255,0,0,0,0,0,0,0,255,0,0,0,0,0,0,0,0,255,0,0,0,0,0,0,0,255,0,0,0,0,0,0,0,0,0,255,0,0,0,0,0,0,0,255,0,0,0,255,0,255,255,255,255,255,255,255,0,255,255,255,255,255,255,255,0,0,0,0,0,0,0,255,0,0,0,0,0,0,0,0,0,0,0,255,0,0,0,0,0,0,0,0,0,255,0,0,0,0,0,255,0,0,0,255,0,0,0,255,0,0,0,255,0,0,255,255,0,255,0,0,0,0,255,0,255,0,0,255,0,255,0,0,0,255,0,255,0,255,0,255,0,0,0,0,0,255,255,255,255,255,255,0,0,0,0,0,0,0,255,0,0,255,0,255,0,255,0,255,0,255,0,255,0,255,0,255,0,0,0,0,0,0,0,255,0,0,0,0,0,0,0,255,255,0,0,0,0,0,0,255,255,255,255,255,255,255,0,0,0,0,0,0,0,0,0,255,0,0,0,0,0,0,0,0,0,0,0,255,0,255,0,255,0,0,0,0,0,0,0
