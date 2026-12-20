// SPDX-License-Identifier: Apache-2.0
// Exercises SVE LASTA/LASTB for B/H/S/D elements and predicate edge cases.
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
.macro LOAD_S pred
    ADDR x1, src_s
    ld1w {z1.s}, p0/z, [x1]
.endm
_start:
    sub sp, sp, #128
    ptrue p0.b
    ptrue p1.s, vl2
    ptrue p2.s, vl3
    pfalse p3.b
    ptrue p4.s
    ptrue p5.b, vl8
    ptrue p6.h, vl3
    ptrue p7.d, vl1

    LOAD_S p1
    lasta s0, p1, z1.s
    str d0, [sp]
    CHECKX lasta_s_vl2_exp

    LOAD_S p1
    lastb s0, p1, z1.s
    str d0, [sp]
    CHECKX lastb_s_vl2_exp

    LOAD_S p2
    lasta s0, p2, z1.s
    str d0, [sp]
    CHECKX lasta_s_vl3_exp

    LOAD_S p2
    lastb s0, p2, z1.s
    str d0, [sp]
    CHECKX lastb_s_vl3_exp

    LOAD_S p3
    lasta s0, p3, z1.s
    str d0, [sp]
    CHECKX lasta_s_empty_exp

    LOAD_S p3
    lastb s0, p3, z1.s
    str d0, [sp]
    CHECKX lastb_s_empty_exp

    LOAD_S p4
    lasta s0, p4, z1.s
    str d0, [sp]
    CHECKX lasta_s_full_exp

    LOAD_S p4
    lastb s0, p4, z1.s
    str d0, [sp]
    CHECKX lastb_s_full_exp

    // B-width partial predicate.
    ADDR x1, src_b
    ld1b {z1.b}, p0/z, [x1]
    lasta b0, p5, z1.b
    str d0, [sp]
    CHECKX lasta_b_exp

    ADDR x1, src_b
    ld1b {z1.b}, p0/z, [x1]
    lastb b0, p5, z1.b
    str d0, [sp]
    CHECKX lastb_b_exp

    // H-width partial predicate.
    ADDR x1, src_h
    ld1h {z1.h}, p0/z, [x1]
    lasta h0, p6, z1.h
    str d0, [sp]
    CHECKX lasta_h_exp

    ADDR x1, src_h
    ld1h {z1.h}, p0/z, [x1]
    lastb h0, p6, z1.h
    str d0, [sp]
    CHECKX lastb_h_exp

    // D-width partial predicate.
    ADDR x1, src_d
    ld1d {z1.d}, p0/z, [x1]
    lasta d0, p7, z1.d
    str d0, [sp]
    CHECKX lasta_d_exp

    ADDR x1, src_d
    ld1d {z1.d}, p0/z, [x1]
    lastb d0, p7, z1.d
    str d0, [sp]
    CHECKX lastb_d_exp

    add sp, sp, #128
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #85
    mov x8, #94
    svc #0
.section .data
.balign 16
src_s: .word 11,22,33,44
.balign 16
lasta_s_vl2_exp: .quad 33
.balign 16
lastb_s_vl2_exp: .quad 22
.balign 16
lasta_s_vl3_exp: .quad 44
.balign 16
lastb_s_vl3_exp: .quad 33
.balign 16
lasta_s_empty_exp: .quad 11
.balign 16
lastb_s_empty_exp: .quad 44
.balign 16
lasta_s_full_exp: .quad 11
.balign 16
lastb_s_full_exp: .quad 44
.balign 16
src_b: .byte 0x10,0x11,0x12,0x13,0x14,0x15,0x16,0x17
            .byte 0x18,0x19,0x1a,0x1b,0x1c,0x1d,0x1e,0x1f
.balign 16
lasta_b_exp: .quad 0x18
.balign 16
lastb_b_exp: .quad 0x17
.balign 16
src_h: .hword 0x100,0x200,0x300,0x400,0x500,0x600,0x700,0x800
.balign 16
lasta_h_exp: .quad 0x400
.balign 16
lastb_h_exp: .quad 0x300
.balign 16
src_d: .quad 0x1111111111111111,0x2222222222222222
.balign 16
lasta_d_exp: .quad 0x2222222222222222
.balign 16
lastb_d_exp: .quad 0x1111111111111111
