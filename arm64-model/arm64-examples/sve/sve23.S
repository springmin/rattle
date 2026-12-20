// SPDX-License-Identifier: Apache-2.0
// Exercises SVE floating-point reductions FADDV/FMAXV/FMINV/FMAXNMV/FMINNMV.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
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
.macro LOAD_S
    ADDR x1, src_s
    ld1w {z1.s}, p0/z, [x1]
.endm
_start:
    sub sp, sp, #128
    ptrue p0.b
    ptrue p1.s, vl2
    ptrue p2.d

    LOAD_S
    faddv s0, p0, z1.s
    str s0, [sp]
    CHECKW faddv_s_exp

    LOAD_S
    fmaxv s0, p0, z1.s
    str s0, [sp]
    CHECKW fmaxv_s_exp

    LOAD_S
    fminv s0, p0, z1.s
    str s0, [sp]
    CHECKW fminv_s_exp

    LOAD_S
    fmaxnmv s0, p0, z1.s
    str s0, [sp]
    CHECKW fmaxv_s_exp

    LOAD_S
    fminnmv s0, p0, z1.s
    str s0, [sp]
    CHECKW fminv_s_exp

    LOAD_S
    faddv s0, p1, z1.s
    str s0, [sp]
    CHECKW faddv_part_exp

    LOAD_S
    fmaxv s0, p1, z1.s
    str s0, [sp]
    CHECKW fmax_part_exp

    LOAD_S
    fminv s0, p1, z1.s
    str s0, [sp]
    CHECKW fmin_part_exp

    ADDR x1, src_d
    ld1d {z1.d}, p2/z, [x1]
    faddv d0, p2, z1.d
    str d0, [sp]
    CHECKX faddv_d_exp

    ADDR x1, src_d
    ld1d {z1.d}, p2/z, [x1]
    fmaxv d0, p2, z1.d
    str d0, [sp]
    CHECKX fmaxv_d_exp

    ADDR x1, src_d
    ld1d {z1.d}, p2/z, [x1]
    fminv d0, p2, z1.d
    str d0, [sp]
    CHECKX fminv_d_exp

    add sp, sp, #128
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #81
    mov x8, #94
    svc #0
.section .data
.balign 16
src_s: .word 0x3f800000,0x40200000,0xc0800000,0x41000000 // 1.0,2.5,-4.0,8.0
.balign 16
faddv_s_exp: .word 0x40f00000 // 7.5
.balign 16
fmaxv_s_exp: .word 0x41000000 // 8.0
.balign 16
fminv_s_exp: .word 0xc0800000 // -4.0
.balign 16
faddv_part_exp: .word 0x40600000 // 3.5
.balign 16
fmax_part_exp: .word 0x40200000 // 2.5
.balign 16
fmin_part_exp: .word 0x3f800000 // 1.0
.balign 16
src_d: .quad 0x3ff8000000000000,0xc000000000000000 // 1.5,-2.0
.balign 16
faddv_d_exp: .quad 0xbfe0000000000000 // -0.5
.balign 16
fmaxv_d_exp: .quad 0x3ff8000000000000 // 1.5
.balign 16
fminv_d_exp: .quad 0xc000000000000000 // -2.0
