// SPDX-License-Identifier: Apache-2.0
// Exercises SVE integer reductions SMAXV/SMINV/UMAXV/UMINV for B/H/S/D.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECKB label
    ldrb w4, [sp]
    ADDR x10, \label
    ldrb w2, [x10]
    cmp w4, w2
    b.ne fail
.endm
.macro CHECKH label
    ldrh w4, [sp]
    ADDR x10, \label
    ldrh w2, [x10]
    cmp w4, w2
    b.ne fail
.endm
.macro CHECKW label
    ldr w4, [sp]
    ADDR x10, \label
    ldr w2, [x10]
    cmp w4, w2
    b.ne fail
.endm
.macro CHECKX label
    ldr x4, [sp]
    ADDR x10, \label
    ldr x2, [x10]
    cmp x4, x2
    b.ne fail
.endm
_start:
    sub sp, sp, #128
    ptrue p0.b
    ptrue p1.s, vl2
    ptrue p2.d

    // 32-bit signed/unsigned reductions, full and partial predicate.
    ADDR x1, src_s
    ld1w {z1.s}, p0/z, [x1]
    smaxv s0, p0, z1.s
    str s0, [sp]
    CHECKW smax_s_exp

    ADDR x1, src_s
    ld1w {z1.s}, p0/z, [x1]
    sminv s0, p0, z1.s
    str s0, [sp]
    CHECKW smin_s_exp

    ADDR x1, src_s
    ld1w {z1.s}, p0/z, [x1]
    umaxv s0, p0, z1.s
    str s0, [sp]
    CHECKW umax_s_exp

    ADDR x1, src_s
    ld1w {z1.s}, p0/z, [x1]
    uminv s0, p0, z1.s
    str s0, [sp]
    CHECKW umin_s_exp

    ADDR x1, src_s
    ld1w {z1.s}, p0/z, [x1]
    umaxv s0, p1, z1.s
    str s0, [sp]
    CHECKW umax_part_exp

    ADDR x1, src_s
    ld1w {z1.s}, p0/z, [x1]
    uminv s0, p1, z1.s
    str s0, [sp]
    CHECKW umin_part_exp

    // 8-bit signed/unsigned reductions.
    ADDR x1, src_b
    ld1b {z1.b}, p0/z, [x1]
    smaxv b0, p0, z1.b
    str d0, [sp]
    CHECKX smax_b_exp

    ADDR x1, src_b
    ld1b {z1.b}, p0/z, [x1]
    sminv b0, p0, z1.b
    str d0, [sp]
    CHECKX smin_b_exp

    ADDR x1, src_b
    ld1b {z1.b}, p0/z, [x1]
    umaxv b0, p0, z1.b
    str d0, [sp]
    CHECKX umax_b_exp

    ADDR x1, src_b
    ld1b {z1.b}, p0/z, [x1]
    uminv b0, p0, z1.b
    str d0, [sp]
    CHECKX umin_b_exp

    // 16-bit reductions.
    ADDR x1, src_h
    ld1h {z1.h}, p0/z, [x1]
    smaxv h0, p0, z1.h
    str d0, [sp]
    CHECKX smax_h_exp

    ADDR x1, src_h
    ld1h {z1.h}, p0/z, [x1]
    sminv h0, p0, z1.h
    str d0, [sp]
    CHECKX smin_h_exp

    ADDR x1, src_h
    ld1h {z1.h}, p0/z, [x1]
    umaxv h0, p0, z1.h
    str d0, [sp]
    CHECKX umax_h_exp

    ADDR x1, src_h
    ld1h {z1.h}, p0/z, [x1]
    uminv h0, p0, z1.h
    str d0, [sp]
    CHECKX umin_h_exp

    // 64-bit reductions.
    ADDR x1, src_d
    ld1d {z1.d}, p2/z, [x1]
    smaxv d0, p2, z1.d
    str d0, [sp]
    CHECKX smax_d_exp

    ADDR x1, src_d
    ld1d {z1.d}, p2/z, [x1]
    sminv d0, p2, z1.d
    str d0, [sp]
    CHECKX smin_d_exp

    ADDR x1, src_d
    ld1d {z1.d}, p2/z, [x1]
    umaxv d0, p2, z1.d
    str d0, [sp]
    CHECKX umax_d_exp

    ADDR x1, src_d
    ld1d {z1.d}, p2/z, [x1]
    uminv d0, p2, z1.d
    str d0, [sp]
    CHECKX umin_d_exp

    add sp, sp, #128
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #82
    mov x8, #94
    svc #0
.section .data
.balign 16
src_s: .word 0xfffffff6,0x00000014,0xfffffffb,0x00000007
.balign 16
smax_s_exp: .word 0x00000014
.balign 16
smin_s_exp: .word 0xfffffff6
.balign 16
umax_s_exp: .word 0xfffffffb
.balign 16
umin_s_exp: .word 0x00000007
.balign 16
umax_part_exp: .word 0xfffffff6
.balign 16
umin_part_exp: .word 0x00000014
.balign 16
src_b: .byte 0x80,0x7f,0xff,0x00,0x80,0x7f,0xff,0x00
            .byte 0x80,0x7f,0xff,0x00,0x80,0x7f,0xff,0x00
.balign 16
smax_b_exp: .quad 0x000000000000007f
.balign 16
smin_b_exp: .quad 0x0000000000000080
.balign 16
umax_b_exp: .quad 0x00000000000000ff
.balign 16
umin_b_exp: .quad 0x0000000000000000
.balign 16
src_h: .hword 0x8000,0x7fff,0xffff,0x0001,0x1234,0xfedc,0x0000,0x0100
.balign 16
smax_h_exp: .quad 0x0000000000007fff
.balign 16
smin_h_exp: .quad 0x0000000000008000
.balign 16
umax_h_exp: .quad 0x000000000000ffff
.balign 16
umin_h_exp: .quad 0x0000000000000000
.balign 16
src_d: .quad 0x8000000000000000,0x7fffffffffffffff
.balign 16
smax_d_exp: .quad 0x7fffffffffffffff
.balign 16
smin_d_exp: .quad 0x8000000000000000
.balign 16
umax_d_exp: .quad 0x8000000000000000
.balign 16
umin_d_exp: .quad 0x7fffffffffffffff
