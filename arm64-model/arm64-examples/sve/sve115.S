// SPDX-License-Identifier: Apache-2.0
// Exercises SVE floating-point compare-with-zero immediate at VL=128.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    sub sp, sp, #336
    ptrue p0.b
    mov z30.b, #0
    mov z31.b, #-1
    mov x9, sp
    ADDR x1, c0
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    fcmeq p2.h, p1/z, z0.h, #0.0
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c1
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    fcmne p2.h, p1/z, z0.h, #0.0
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c2
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    fcmge p2.h, p1/z, z0.h, #0.0
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c3
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    fcmgt p2.h, p1/z, z0.h, #0.0
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c4
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    fcmlt p2.h, p1/z, z0.h, #0.0
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c5
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    fcmle p2.h, p1/z, z0.h, #0.0
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c6
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    fcmeq p2.s, p1/z, z0.s, #0.0
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c7
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    fcmne p2.s, p1/z, z0.s, #0.0
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c8
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    fcmge p2.s, p1/z, z0.s, #0.0
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c9
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    fcmgt p2.s, p1/z, z0.s, #0.0
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c10
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    fcmlt p2.s, p1/z, z0.s, #0.0
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c11
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    fcmle p2.s, p1/z, z0.s, #0.0
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c12
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    fcmeq p2.d, p1/z, z0.d, #0.0
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c13
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    fcmne p2.d, p1/z, z0.d, #0.0
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c14
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    fcmge p2.d, p1/z, z0.d, #0.0
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c15
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    fcmgt p2.d, p1/z, z0.d, #0.0
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c16
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    fcmlt p2.d, p1/z, z0.d, #0.0
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c17
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    fcmle p2.d, p1/z, z0.d, #0.0
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c18
    ld1b {z0.b}, p0/z, [x1]
    mov x4, #9
    whilelt p1.b, xzr, x4
    fcmeq p2.s, p1/z, z0.s, #0.0
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c19
    ld1b {z0.b}, p0/z, [x1]
    mov x4, #9
    whilelt p1.b, xzr, x4
    fcmne p2.h, p1/z, z0.h, #0.0
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c20
    ld1b {z0.b}, p0/z, [x1]
    mov x4, #9
    whilelt p1.b, xzr, x4
    fcmlt p2.d, p1/z, z0.d, #0.0
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    mov x0, sp
    ADDR x10, expected
    mov x12, #21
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
    add sp, sp, #336
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #70
    mov x8, #94
    svc #0
.section .data
.balign 64
c0: .byte 0,0,0,128,0,60,0,188,0,126,0,124,0,252,0,64
c1: .byte 0,188,0,126,0,124,0,252,0,64,0,0,0,128,0,60
c2: .byte 0,252,0,64,0,0,0,128,0,60,0,188,0,126,0,124
c3: .byte 0,128,0,60,0,188,0,126,0,124,0,252,0,64,0,0
c4: .byte 0,126,0,124,0,252,0,64,0,0,0,128,0,60,0,188
c5: .byte 0,64,0,0,0,128,0,60,0,188,0,126,0,124,0,252
c6: .byte 0,0,128,63,0,0,128,191,0,0,192,127,0,0,128,127
c7: .byte 0,0,128,127,0,0,128,255,0,0,0,64,0,0,0,0
c8: .byte 0,0,0,0,0,0,0,128,0,0,128,63,0,0,128,191
c9: .byte 0,0,128,191,0,0,192,127,0,0,128,127,0,0,128,255
c10: .byte 0,0,128,255,0,0,0,64,0,0,0,0,0,0,0,128
c11: .byte 0,0,0,128,0,0,128,63,0,0,128,191,0,0,192,127
c12: .byte 0,0,0,0,0,0,248,127,0,0,0,0,0,0,240,127
c13: .byte 0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0
c14: .byte 0,0,0,0,0,0,240,63,0,0,0,0,0,0,240,191
c15: .byte 0,0,0,0,0,0,240,127,0,0,0,0,0,0,240,255
c16: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128
c17: .byte 0,0,0,0,0,0,240,191,0,0,0,0,0,0,248,127
c18: .byte 0,0,128,255,0,0,0,64,0,0,0,0,0,0,0,128
c19: .byte 0,128,0,60,0,188,0,126,0,124,0,252,0,64,0,0
c20: .byte 0,0,0,0,0,0,248,127,0,0,0,0,0,0,240,127
.balign 16
expected: .byte 255,0,255,0,0,0,0,0,0,0,0,0,0,0,0,0,255,0,255,0,255,0,255,0,255,0,0,0,0,0,255,0,0,0,255,0,255,0,255,0,255,0,0,0,0,0,255,0,0,0,255,0,0,0,0,0,255,0,0,0,255,0,0,0,0,0,0,0,255,0,0,0,0,0,0,0,0,0,255,0,0,0,255,0,255,0,0,0,255,0,0,0,0,0,255,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,255,0,0,0,255,0,0,0,255,0,0,0,0,0,0,0,255,0,0,0,255,0,0,0,255,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,255,0,0,0,0,0,0,0,255,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,255,0,0,0,0,0,0,0,255,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,255,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,255,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,255,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,255,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,255,0,0,0,0,0,0,0,0,0,255,0,255,0,255,0,255,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
