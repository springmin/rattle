// SPDX-License-Identifier: Apache-2.0
// Exercises mixed-width and sign-extending SVE LD1R replicate loads at VL=128.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    sub sp, sp, #256
    ptrue p0.b
    mov x9, sp
    ADDR x1, c0
    ptrue p1.b
    ld1rb {z0.h}, p1/z, [x1, #1]
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, c1
    ptrue p1.b
    ld1rb {z0.s}, p1/z, [x1]
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, c2
    ptrue p1.b
    ld1rb {z0.d}, p1/z, [x1, #1]
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, c3
    ptrue p1.b
    ld1rh {z0.s}, p1/z, [x1, #2]
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, c4
    ptrue p1.b
    ld1rh {z0.d}, p1/z, [x1]
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, c5
    ptrue p1.b
    ld1rw {z0.d}, p1/z, [x1, #4]
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, c6
    ptrue p1.b
    ld1rsb {z0.h}, p1/z, [x1]
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, c7
    ptrue p1.b
    ld1rsb {z0.s}, p1/z, [x1, #1]
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, c8
    ptrue p1.b
    ld1rsb {z0.d}, p1/z, [x1]
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, c9
    ptrue p1.b
    ld1rsh {z0.s}, p1/z, [x1, #2]
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, c10
    ptrue p1.b
    ld1rsh {z0.d}, p1/z, [x1]
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, c11
    ptrue p1.b
    ld1rsw {z0.d}, p1/z, [x1, #4]
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, c12
    mov x4, #9
    whilelt p1.b, xzr, x4
    ld1rb {z0.s}, p1/z, [x1]
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, c13
    mov x4, #9
    whilelt p1.b, xzr, x4
    ld1rsh {z0.s}, p1/z, [x1]
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, c14
    mov x4, #9
    whilelt p1.b, xzr, x4
    ld1rb {z0.d}, p1/z, [x1]
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, c15
    mov x4, #9
    whilelt p1.b, xzr, x4
    ld1rsb {z0.h}, p1/z, [x1]
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    mov x0, sp
    ADDR x10, expected
    mov x12, #16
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
    add sp, sp, #256
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #70
    mov x8, #94
    svc #0
.section .data
.balign 64
c0: .byte 238,205,221,221,221,221
c1: .byte 205,221,221,221,221
c2: .byte 238,205,221,221,221,221
c3: .byte 238,238,205,171,221,221,221,221
c4: .byte 205,171,221,221,221,221
c5: .byte 238,238,238,238,239,205,171,137,221,221,221,221
c6: .byte 205,221,221,221,221
c7: .byte 238,205,221,221,221,221
c8: .byte 205,221,221,221,221
c9: .byte 238,238,205,171,221,221,221,221
c10: .byte 205,171,221,221,221,221
c11: .byte 238,238,238,238,239,205,171,137,221,221,221,221
c12: .byte 205,221,221,221,221
c13: .byte 205,171,221,221,221,221
c14: .byte 205,221,221,221,221
c15: .byte 205,221,221,221,221
.balign 16
expected: .byte 205,0,205,0,205,0,205,0,205,0,205,0,205,0,205,0,205,0,0,0,205,0,0,0,205,0,0,0,205,0,0,0,205,0,0,0,0,0,0,0,205,0,0,0,0,0,0,0,205,171,0,0,205,171,0,0,205,171,0,0,205,171,0,0,205,171,0,0,0,0,0,0,205,171,0,0,0,0,0,0,239,205,171,137,0,0,0,0,239,205,171,137,0,0,0,0,205,255,205,255,205,255,205,255,205,255,205,255,205,255,205,255,205,255,255,255,205,255,255,255,205,255,255,255,205,255,255,255,205,255,255,255,255,255,255,255,205,255,255,255,255,255,255,255,205,171,255,255,205,171,255,255,205,171,255,255,205,171,255,255,205,171,255,255,255,255,255,255,205,171,255,255,255,255,255,255,239,205,171,137,255,255,255,255,239,205,171,137,255,255,255,255,205,0,0,0,205,0,0,0,205,0,0,0,0,0,0,0,205,171,255,255,205,171,255,255,205,171,255,255,0,0,0,0,205,0,0,0,0,0,0,0,205,0,0,0,0,0,0,0,205,255,205,255,205,255,205,255,205,255,0,0,0,0,0,0
