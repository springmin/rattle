// SPDX-License-Identifier: Apache-2.0
// Exercises SVE FMULX floating-point multiply-with-special-cases at VL=128.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    sub sp, sp, #144
    ptrue p0.b
    mov x9, sp
    ADDR x1, a0
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, b0
    ld1b {z1.b}, p0/z, [x1]
    ptrue p1.b
    fmulx z0.h, p1/m, z0.h, z1.h
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, a1
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, b1
    ld1b {z1.b}, p0/z, [x1]
    mov x4, #9
    whilelt p1.b, xzr, x4
    fmulx z0.h, p1/m, z0.h, z1.h
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, a2
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, b2
    ld1b {z1.b}, p0/z, [x1]
    ptrue p1.b
    fmulx z0.s, p1/m, z0.s, z1.s
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, a3
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, b3
    ld1b {z1.b}, p0/z, [x1]
    ptrue p1.b
    fmulx z0.s, p1/m, z0.s, z1.s
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, a4
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, b4
    ld1b {z1.b}, p0/z, [x1]
    mov x4, #9
    whilelt p1.b, xzr, x4
    fmulx z0.s, p1/m, z0.s, z1.s
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, a5
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, b5
    ld1b {z1.b}, p0/z, [x1]
    ptrue p1.b
    fmulx z0.d, p1/m, z0.d, z1.d
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, a6
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, b6
    ld1b {z1.b}, p0/z, [x1]
    ptrue p1.b
    fmulx z0.d, p1/m, z0.d, z1.d
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, a7
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, b7
    ld1b {z1.b}, p0/z, [x1]
    ptrue p1.b
    fmulx z0.d, p1/m, z0.d, z1.d
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, a8
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, b8
    ld1b {z1.b}, p0/z, [x1]
    mov x4, #9
    whilelt p1.b, xzr, x4
    fmulx z0.d, p1/m, z0.d, z1.d
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    mov x0, sp
    ADDR x10, expected
    mov x12, #9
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
    add sp, sp, #144
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #70
    mov x8, #94
    svc #0
.section .data
.balign 64
a0: .byte 0,0,0,128,0,124,0,252,0,62,128,192,0,66,0,184
b0: .byte 0,124,0,124,0,128,0,0,0,188,0,56,0,68,0,64
a1: .byte 0,0,0,128,0,124,0,252,0,62,128,192,0,66,0,184
b1: .byte 0,124,0,124,0,128,0,0,0,188,0,56,0,68,0,64
a2: .byte 0,0,0,0,0,0,0,128,0,0,128,127,0,0,128,255
b2: .byte 0,0,128,127,0,0,128,127,0,0,0,128,0,0,0,0
a3: .byte 0,0,192,63,0,0,16,192,0,0,64,64,0,0,0,191
b3: .byte 0,0,128,191,0,0,0,63,0,0,128,64,0,0,0,64
a4: .byte 0,0,0,0,0,0,0,128,0,0,128,127,0,0,128,255
b4: .byte 0,0,128,127,0,0,128,127,0,0,0,128,0,0,0,0
a5: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128
b5: .byte 0,0,0,0,0,0,240,127,0,0,0,0,0,0,240,127
a6: .byte 0,0,0,0,0,0,240,127,0,0,0,0,0,0,240,255
b6: .byte 0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,0
a7: .byte 0,0,0,0,0,0,248,63,0,0,0,0,0,0,2,192
b7: .byte 0,0,0,0,0,0,240,191,0,0,0,0,0,0,224,63
a8: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128
b8: .byte 0,0,0,0,0,0,240,127,0,0,0,0,0,0,240,127
.balign 16
expected: .byte 0,64,0,192,0,192,0,192,0,190,128,188,0,74,0,188,0,64,0,192,0,192,0,192,0,190,128,192,0,66,0,184,0,0,0,64,0,0,0,192,0,0,0,192,0,0,0,192,0,0,192,191,0,0,144,191,0,0,64,65,0,0,128,191,0,0,0,64,0,0,0,192,0,0,0,192,0,0,128,255,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,192,0,0,0,0,0,0,0,192,0,0,0,0,0,0,0,192,0,0,0,0,0,0,248,191,0,0,0,0,0,0,242,191,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,192
