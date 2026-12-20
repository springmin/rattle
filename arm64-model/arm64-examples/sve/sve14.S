// SPDX-License-Identifier: Apache-2.0
// Exercises SVE MOV immediate and SMAX/SMIN/UMAX/UMIN immediate forms.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECKQ label
    ldr q7, [sp, #0]
    str q7, [sp, #64]
    ADDR x10, \label
    ldr x4, [sp, #64]
    ldr x5, [sp, #72]
    ldr x2, [x10, #0]
    ldr x3, [x10, #8]
    cmp x4, x2
    b.ne fail
    cmp x5, x3
    b.ne fail
.endm
_start:
    sub sp, sp, #128
    ptrue p0.b
    ptrue p1.h
    ptrue p2.s
    ptrue p3.d

    mov z0.b, #-1
    st1b {z0.b}, p0, [sp]
    CHECKQ mov_b_exp

    mov z0.h, #0x1200
    st1h {z0.h}, p1, [sp]
    CHECKQ mov_h_1200_exp

    mov z0.s, #-128
    st1w {z0.s}, p2, [sp]
    CHECKQ mov_s_n128_exp

    mov z0.d, #-256
    st1d {z0.d}, p3, [sp]
    CHECKQ mov_d_n256_exp

    mov z0.s, #0x7f00
    st1w {z0.s}, p2, [sp]
    CHECKQ mov_s_7f00_exp

    mov z0.h, #-256
    st1h {z0.h}, p1, [sp]
    CHECKQ mov_h_n256_exp

    ADDR x1, src32
    ld1w {z0.s}, p2/z, [x1]
    smax z0.s, z0.s, #10
    st1w {z0.s}, p2, [sp]
    CHECKQ smax_s_exp

    ADDR x1, src32
    ld1w {z0.s}, p2/z, [x1]
    smin z0.s, z0.s, #-1
    st1w {z0.s}, p2, [sp]
    CHECKQ smin_s_exp

    ADDR x1, src32
    ld1w {z0.s}, p2/z, [x1]
    umax z0.s, z0.s, #100
    st1w {z0.s}, p2, [sp]
    CHECKQ umax_s_exp

    ADDR x1, src32
    ld1w {z0.s}, p2/z, [x1]
    umin z0.s, z0.s, #50
    st1w {z0.s}, p2, [sp]
    CHECKQ umin_s_exp

    ADDR x1, src8
    ld1b {z0.b}, p0/z, [x1]
    smax z0.b, z0.b, #0
    st1b {z0.b}, p0, [sp]
    CHECKQ smax_b_exp

    ADDR x1, src8
    ld1b {z0.b}, p0/z, [x1]
    umin z0.b, z0.b, #0x80
    st1b {z0.b}, p0, [sp]
    CHECKQ umin_b_exp

    ADDR x1, src16
    ld1h {z0.h}, p1/z, [x1]
    umax z0.h, z0.h, #0x80
    st1h {z0.h}, p1, [sp]
    CHECKQ umax_h_exp

    ADDR x1, src64
    ld1d {z0.d}, p3/z, [x1]
    smin z0.d, z0.d, #-1
    st1d {z0.d}, p3, [sp]
    CHECKQ smin_d_exp

    add sp, sp, #128
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #72
    mov x8, #94
    svc #0
.section .data
.balign 16
mov_b_exp: .byte 0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff
                   .byte 0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff
.balign 16
mov_h_1200_exp: .hword 0x1200,0x1200,0x1200,0x1200,0x1200,0x1200,0x1200,0x1200
.balign 16
mov_s_n128_exp: .word 0xffffff80,0xffffff80,0xffffff80,0xffffff80
.balign 16
mov_d_n256_exp: .quad 0xffffffffffffff00,0xffffffffffffff00
.balign 16
mov_s_7f00_exp: .word 0x00007f00,0x00007f00,0x00007f00,0x00007f00
.balign 16
mov_h_n256_exp: .hword 0xff00,0xff00,0xff00,0xff00,0xff00,0xff00,0xff00,0xff00
.balign 16
src32: .word 0xfffffff0,0x00000020,0xffffff80,0x000000ff
.balign 16
smax_s_exp: .word 10,32,10,255
.balign 16
smin_s_exp: .word 0xfffffff0,0xffffffff,0xffffff80,0xffffffff
.balign 16
umax_s_exp: .word 0xfffffff0,100,0xffffff80,255
.balign 16
umin_s_exp: .word 50,32,50,50
.balign 16
src8: .byte 0x80,0x7f,0x00,0xff,0x80,0x7f,0x00,0xff
            .byte 0x80,0x7f,0x00,0xff,0x80,0x7f,0x00,0xff
.balign 16
smax_b_exp: .byte 0,0x7f,0,0,0,0x7f,0,0,0,0x7f,0,0,0,0x7f,0,0
.balign 16
umin_b_exp: .byte 0x80,0x7f,0x00,0x80,0x80,0x7f,0x00,0x80
                   .byte 0x80,0x7f,0x00,0x80,0x80,0x7f,0x00,0x80
.balign 16
src16: .hword 0x8000,0x7fff,0xffff,0x0000,0x8000,0x7fff,0xffff,0x0000
.balign 16
umax_h_exp: .hword 0x8000,0x7fff,0xffff,0x0080,0x8000,0x7fff,0xffff,0x0080
.balign 16
src64: .quad 0xfffffffffffffff0,0x0000000000000020
.balign 16
smin_d_exp: .quad 0xfffffffffffffff0,0xffffffffffffffff
