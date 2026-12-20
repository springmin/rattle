// SPDX-License-Identifier: Apache-2.0
// Exercises SVE integer compare immediate signed/unsigned at VL=128.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    sub sp, sp, #384
    ptrue p0.b
    mov z30.b, #0
    mov z31.b, #-1
    mov x9, sp
    ADDR x1, c0
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    cmpeq p2.b, p1/z, z0.b, #0
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c1
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    cmpeq p2.d, p1/z, z0.d, #-16
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c2
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    cmpne p2.h, p1/z, z0.h, #1
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c3
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    cmpne p2.s, p1/z, z0.s, #-1
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c4
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    cmpgt p2.b, p1/z, z0.b, #0
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c5
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    cmpgt p2.d, p1/z, z0.d, #15
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c6
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    cmpge p2.h, p1/z, z0.h, #-16
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c7
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    cmpge p2.s, p1/z, z0.s, #15
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c8
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    cmplt p2.b, p1/z, z0.b, #15
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c9
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    cmplt p2.d, p1/z, z0.d, #-1
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c10
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    cmple p2.h, p1/z, z0.h, #0
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c11
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    cmple p2.s, p1/z, z0.s, #-16
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c12
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    cmphi p2.b, p1/z, z0.b, #0
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c13
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    cmphi p2.h, p1/z, z0.h, #127
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c14
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    cmphs p2.s, p1/z, z0.s, #15
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c15
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    cmphs p2.d, p1/z, z0.d, #127
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c16
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    cmplo p2.b, p1/z, z0.b, #127
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c17
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    cmplo p2.h, p1/z, z0.h, #15
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c18
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    cmpls p2.s, p1/z, z0.s, #16
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c19
    ld1b {z0.b}, p0/z, [x1]
    ptrue p1.b
    cmpls p2.d, p1/z, z0.d, #1
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c20
    ld1b {z0.b}, p0/z, [x1]
    mov x4, #9
    whilelt p1.b, xzr, x4
    cmpeq p2.h, p1/z, z0.h, #-1
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c21
    ld1b {z0.b}, p0/z, [x1]
    mov x4, #9
    whilelt p1.b, xzr, x4
    cmpgt p2.s, p1/z, z0.s, #0
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c22
    ld1b {z0.b}, p0/z, [x1]
    mov x4, #9
    whilelt p1.b, xzr, x4
    cmplo p2.d, p1/z, z0.d, #1
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    ADDR x1, c23
    ld1b {z0.b}, p0/z, [x1]
    mov x4, #9
    whilelt p1.b, xzr, x4
    cmpls p2.b, p1/z, z0.b, #0
    st1b {z30.b}, p0, [x9]
    st1b {z31.b}, p2, [x9]
    add x9, x9, #16
    mov x0, sp
    ADDR x10, expected
    mov x12, #24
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
    add sp, sp, #384
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #70
    mov x8, #94
    svc #0
.section .data
.balign 64
c0: .byte 128,255,0,1,15,240,16,127,254,2,14,241,3,253,126,129
c1: .byte 0,0,0,0,0,0,0,128,255,255,255,255,255,255,255,255
c2: .byte 0,128,255,255,0,0,1,0,15,0,240,255,16,0,255,127
c3: .byte 0,0,0,128,255,255,255,255,0,0,0,0,1,0,0,0
c4: .byte 128,255,0,1,15,240,16,127,254,2,14,241,3,253,126,129
c5: .byte 0,0,0,0,0,0,0,128,255,255,255,255,255,255,255,255
c6: .byte 0,128,255,255,0,0,1,0,15,0,240,255,16,0,255,127
c7: .byte 0,0,0,128,255,255,255,255,0,0,0,0,1,0,0,0
c8: .byte 128,255,0,1,15,240,16,127,254,2,14,241,3,253,126,129
c9: .byte 0,0,0,0,0,0,0,128,255,255,255,255,255,255,255,255
c10: .byte 0,128,255,255,0,0,1,0,15,0,240,255,16,0,255,127
c11: .byte 0,0,0,128,255,255,255,255,0,0,0,0,1,0,0,0
c12: .byte 0,1,2,15,16,127,128,129,254,255,3,4,5,6,7,8
c13: .byte 0,0,1,0,15,0,16,0,127,0,128,0,255,255,0,1
c14: .byte 0,0,0,0,1,0,0,0,15,0,0,0,16,0,0,0
c15: .byte 0,0,0,0,0,0,0,0,127,0,0,0,0,0,0,0
c16: .byte 0,1,2,15,16,127,128,129,254,255,3,4,5,6,7,8
c17: .byte 0,0,1,0,15,0,16,0,127,0,128,0,255,255,0,1
c18: .byte 0,0,0,0,1,0,0,0,15,0,0,0,16,0,0,0
c19: .byte 0,0,0,0,0,0,0,0,127,0,0,0,0,0,0,0
c20: .byte 0,128,255,255,0,0,1,0,15,0,240,255,16,0,255,127
c21: .byte 0,0,0,0,1,0,0,0,15,0,0,0,16,0,0,0
c22: .byte 0,0,0,0,0,0,0,0,127,0,0,0,0,0,0,0
c23: .byte 0,1,2,15,16,127,128,129,254,255,3,4,5,6,7,8
.balign 16
expected: .byte 0,0,255,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,255,0,255,0,255,0,0,0,255,0,255,0,255,0,255,0,255,0,0,0,0,0,0,0,255,0,0,0,255,0,0,0,0,0,0,255,255,0,255,255,0,255,255,0,255,0,255,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,255,0,255,0,255,0,255,0,255,0,255,0,255,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,255,255,255,255,0,255,0,0,255,255,255,255,255,255,0,255,255,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,255,0,255,0,255,0,0,0,0,0,255,0,0,0,0,0,255,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,0,0,0,0,0,0,0,0,0,0,255,0,255,0,255,0,0,0,0,0,0,0,0,0,255,0,0,0,255,0,0,0,0,0,0,0,0,0,0,0,255,0,0,0,0,0,0,0,255,255,255,255,255,0,0,0,0,0,255,255,255,255,255,255,255,0,255,0,0,0,0,0,0,0,0,0,0,0,0,0,255,0,0,0,255,0,0,0,255,0,0,0,255,0,0,0,255,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,255,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,255,0,0,0,255,0,0,0,0,0,0,0,255,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,255,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
