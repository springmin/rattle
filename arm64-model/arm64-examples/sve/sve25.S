// SPDX-License-Identifier: Apache-2.0
// Exercises SVE bitwise reductions ANDV/ORV/EORV for B/H/S/D.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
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
    ptrue p1.b, vl8
    ptrue p2.d

    // B-width full reductions.
    ADDR x1, src_b
    ld1b {z1.b}, p0/z, [x1]
    andv b0, p0, z1.b
    str d0, [sp]
    CHECKX andv_b_exp

    ADDR x1, src_b
    ld1b {z1.b}, p0/z, [x1]
    orv b0, p0, z1.b
    str d0, [sp]
    CHECKX orv_b_exp

    ADDR x1, src_b
    ld1b {z1.b}, p0/z, [x1]
    eorv b0, p0, z1.b
    str d0, [sp]
    CHECKX eorv_b_exp

    // B-width partial predicate (first 8 bytes).
    ADDR x1, src_b
    ld1b {z1.b}, p0/z, [x1]
    orv b0, p1, z1.b
    str d0, [sp]
    CHECKX orv_b_part_exp

    ADDR x1, src_b
    ld1b {z1.b}, p0/z, [x1]
    eorv b0, p1, z1.b
    str d0, [sp]
    CHECKX eorv_b_part_exp

    // H-width reductions.
    ADDR x1, src_h
    ld1h {z1.h}, p0/z, [x1]
    andv h0, p0, z1.h
    str d0, [sp]
    CHECKX andv_h_exp

    ADDR x1, src_h
    ld1h {z1.h}, p0/z, [x1]
    orv h0, p0, z1.h
    str d0, [sp]
    CHECKX orv_h_exp

    ADDR x1, src_h
    ld1h {z1.h}, p0/z, [x1]
    eorv h0, p0, z1.h
    str d0, [sp]
    CHECKX eorv_h_exp

    // S-width reductions.
    ADDR x1, src_s
    ld1w {z1.s}, p0/z, [x1]
    andv s0, p0, z1.s
    str d0, [sp]
    CHECKX andv_s_exp

    ADDR x1, src_s
    ld1w {z1.s}, p0/z, [x1]
    orv s0, p0, z1.s
    str d0, [sp]
    CHECKX orv_s_exp

    ADDR x1, src_s
    ld1w {z1.s}, p0/z, [x1]
    eorv s0, p0, z1.s
    str d0, [sp]
    CHECKX eorv_s_exp

    // D-width reductions.
    ADDR x1, src_d
    ld1d {z1.d}, p2/z, [x1]
    andv d0, p2, z1.d
    str d0, [sp]
    CHECKX andv_d_exp

    ADDR x1, src_d
    ld1d {z1.d}, p2/z, [x1]
    orv d0, p2, z1.d
    str d0, [sp]
    CHECKX orv_d_exp

    ADDR x1, src_d
    ld1d {z1.d}, p2/z, [x1]
    eorv d0, p2, z1.d
    str d0, [sp]
    CHECKX eorv_d_exp

    add sp, sp, #128
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #83
    mov x8, #94
    svc #0
.section .data
.balign 16
src_b: .byte 0x0f,0x03,0x07,0x0b,0x0d,0x0e,0x0f,0x0f
            .byte 0x01,0x02,0x04,0x08,0x10,0x20,0x40,0x80
.balign 16
andv_b_exp: .quad 0x00
.balign 16
orv_b_exp: .quad 0xff
.balign 16
eorv_b_exp: .quad 0xfc
.balign 16
orv_b_part_exp: .quad 0x0f
.balign 16
eorv_b_part_exp: .quad 0x03
.balign 16
src_h: .hword 0xff00,0x0ff0,0x00ff,0x0f0f,0x3333,0x5555,0xaaaa,0x0f0f
.balign 16
andv_h_exp: .quad 0x0000
.balign 16
orv_h_exp: .quad 0xffff
.balign 16
eorv_h_exp: .quad 0x3cc3
.balign 16
src_s: .word 0xf0f0f0f0,0x0ff00ff0,0x12345678,0x00ff00ff
.balign 16
andv_s_exp: .quad 0x00300070
.balign 16
orv_s_exp: .quad 0xffffffff
.balign 16
eorv_s_exp: .quad 0xedcba987
.balign 16
src_d: .quad 0xffff0000ffff0000,0x0f0f0f0f0f0f0f0f
.balign 16
andv_d_exp: .quad 0x0f0f00000f0f0000
.balign 16
orv_d_exp: .quad 0xffff0f0fffff0f0f
.balign 16
eorv_d_exp: .quad 0xf0f00f0ff0f00f0f
