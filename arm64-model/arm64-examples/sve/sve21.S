// SPDX-License-Identifier: Apache-2.0
// Exercises SVE2 predicated absolute difference (SABD/UABD) and PMUL.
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
    ptrue p1.s, vl2
    ptrue p2.d

    // SABD 32-bit partial predicate merge.
    ADDR x1, src_a32
    ADDR x2, src_b32
    ld1w {z0.s}, p0/z, [x1]
    ld1w {z1.s}, p0/z, [x2]
    sabd z0.s, p1/m, z0.s, z1.s
    st1w {z0.s}, p0, [sp]
    CHECKQ sabd_s_part_exp

    // UABD 32-bit full predicate.
    ADDR x1, src_a32
    ADDR x2, src_b32
    ld1w {z0.s}, p0/z, [x1]
    ld1w {z1.s}, p0/z, [x2]
    uabd z0.s, p0/m, z0.s, z1.s
    st1w {z0.s}, p0, [sp]
    CHECKQ uabd_s_exp

    // SABD 8-bit full predicate (including -128/127 boundary).
    ADDR x1, src_a8
    ADDR x2, src_b8
    ld1b {z0.b}, p0/z, [x1]
    ld1b {z1.b}, p0/z, [x2]
    sabd z0.b, p0/m, z0.b, z1.b
    st1b {z0.b}, p0, [sp]
    CHECKQ sabd_b_exp

    // UABD 64-bit full predicate.
    ADDR x1, src_a64
    ADDR x2, src_b64
    ld1d {z0.d}, p2/z, [x1]
    ld1d {z1.d}, p2/z, [x2]
    uabd z0.d, p2/m, z0.d, z1.d
    st1d {z0.d}, p2, [sp]
    CHECKQ uabd_d_exp

    // PMUL polynomial multiply over GF(2), low byte results.
    ADDR x1, pmul_a
    ADDR x2, pmul_b
    ld1b {z1.b}, p0/z, [x1]
    ld1b {z2.b}, p0/z, [x2]
    pmul z0.b, z1.b, z2.b
    st1b {z0.b}, p0, [sp]
    CHECKQ pmul_exp

    add sp, sp, #128
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #79
    mov x8, #94
    svc #0
.section .data
.balign 16
src_a32: .word 0xfffffff0,0x00000020,0x11111111,0x22222222
.balign 16
src_b32: .word 0x00000010,0xffffff80,0x33333333,0x44444444
.balign 16
sabd_s_part_exp: .word 32,160,0x11111111,0x22222222
.balign 16
uabd_s_exp: .word 0xffffffe0,0xffffff60,0x22222222,0x22222222
.balign 16
src_a8: .byte 0x80,0x7f,0x00,0xff,0x80,0x7f,0x00,0xff
            .byte 0x80,0x7f,0x00,0xff,0x80,0x7f,0x00,0xff
.balign 16
src_b8: .byte 0x7f,0x80,0xff,0x00,0x7f,0x80,0xff,0x00
            .byte 0x7f,0x80,0xff,0x00,0x7f,0x80,0xff,0x00
.balign 16
sabd_b_exp: .byte 0xff,0xff,0x01,0x01,0xff,0xff,0x01,0x01
                 .byte 0xff,0xff,0x01,0x01,0xff,0xff,0x01,0x01
.balign 16
src_a64: .quad 0x0000000000000010,0xfffffffffffffff0
.balign 16
src_b64: .quad 0x0000000000000020,0x0000000000000000
.balign 16
uabd_d_exp: .quad 0x10,0xfffffffffffffff0
.balign 16
pmul_a: .byte 0x01,0x03,0x12,0x80,0x01,0x03,0x12,0x80
            .byte 0x01,0x03,0x12,0x80,0x01,0x03,0x12,0x80
.balign 16
pmul_b: .byte 0x02,0x05,0x34,0x02,0x02,0x05,0x34,0x02
            .byte 0x02,0x05,0x34,0x02,0x02,0x05,0x34,0x02
.balign 16
pmul_exp: .byte 0x02,0x0f,0x28,0x00,0x02,0x0f,0x28,0x00
               .byte 0x02,0x0f,0x28,0x00,0x02,0x0f,0x28,0x00
