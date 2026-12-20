// SPDX-License-Identifier: Apache-2.0
// Exercises SVE FDIVR floating-point reverse divide at VL=128.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    sub sp, sp, #128
    ptrue p0.b
    mov x9, sp
    ADDR x1, a0
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, b0
    ld1b {z1.b}, p0/z, [x1]
    ptrue p1.b
    fdivr z0.h, p1/m, z0.h, z1.h
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, a1
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, b1
    ld1b {z1.b}, p0/z, [x1]
    mov x4, #9
    whilelt p1.b, xzr, x4
    fdivr z0.h, p1/m, z0.h, z1.h
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, a2
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, b2
    ld1b {z1.b}, p0/z, [x1]
    ptrue p1.b
    fdivr z0.s, p1/m, z0.s, z1.s
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, a3
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, b3
    ld1b {z1.b}, p0/z, [x1]
    ptrue p1.b
    fdivr z0.s, p1/m, z0.s, z1.s
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, a4
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, b4
    ld1b {z1.b}, p0/z, [x1]
    mov x4, #9
    whilelt p1.b, xzr, x4
    fdivr z0.s, p1/m, z0.s, z1.s
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, a5
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, b5
    ld1b {z1.b}, p0/z, [x1]
    ptrue p1.b
    fdivr z0.d, p1/m, z0.d, z1.d
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, a6
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, b6
    ld1b {z1.b}, p0/z, [x1]
    ptrue p1.b
    fdivr z0.d, p1/m, z0.d, z1.d
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, a7
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, b7
    ld1b {z1.b}, p0/z, [x1]
    mov x4, #9
    whilelt p1.b, xzr, x4
    fdivr z0.d, p1/m, z0.d, z1.d
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    mov x0, sp
    ADDR x10, expected
    mov x12, #8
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
    add sp, sp, #128
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #70
    mov x8, #94
    svc #0
.section .data
.balign 64
a0: .byte 0,64,0,66,0,68,0,69,0,60,0,188,0,70,0,62
b0: .byte 0,72,0,70,0,66,0,64,0,60,0,60,0,0,0,193
a1: .byte 0,64,0,66,0,68,0,69,0,60,0,188,0,70,0,62
b1: .byte 0,72,0,70,0,66,0,64,0,60,0,60,0,0,0,193
a2: .byte 0,0,0,64,0,0,64,64,0,0,128,64,0,0,160,64
b2: .byte 0,0,0,65,0,0,192,64,0,0,64,64,0,0,0,64
a3: .byte 0,0,128,63,0,0,128,191,0,0,192,64,0,0,192,63
b3: .byte 0,0,128,63,0,0,128,63,0,0,0,0,0,0,32,192
a4: .byte 0,0,0,64,0,0,64,64,0,0,128,64,0,0,160,64
b4: .byte 0,0,0,65,0,0,192,64,0,0,64,64,0,0,0,64
a5: .byte 0,0,0,0,0,0,0,64,0,0,0,0,0,0,8,64
b5: .byte 0,0,0,0,0,0,32,64,0,0,0,0,0,0,24,64
a6: .byte 0,0,0,0,0,0,16,64,0,0,0,0,0,0,20,64
b6: .byte 0,0,0,0,0,0,8,64,0,0,0,0,0,0,0,64
a7: .byte 0,0,0,0,0,0,0,64,0,0,0,0,0,0,8,64
b7: .byte 0,0,0,0,0,0,32,64,0,0,0,0,0,0,24,64
.balign 16
expected: .byte 0,68,0,64,0,58,102,54,0,60,0,188,0,0,171,190,0,68,0,64,0,58,102,54,0,60,0,188,0,70,0,62,0,0,128,64,0,0,0,64,0,0,64,63,205,204,204,62,0,0,128,63,0,0,128,191,0,0,0,0,85,85,213,191,0,0,128,64,0,0,0,64,0,0,64,63,0,0,160,64,0,0,0,0,0,0,16,64,0,0,0,0,0,0,0,64,0,0,0,0,0,0,232,63,154,153,153,153,153,153,217,63,0,0,0,0,0,0,16,64,0,0,0,0,0,0,0,64
