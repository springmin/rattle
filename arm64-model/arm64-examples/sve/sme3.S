// SPDX-License-Identifier: Apache-2.0
// Exercises SME2 MOVAZ and ZT0 LDR/STR (encoded via .word for assembler portability).
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECKQ_MEM off, label
    ldr q7, [sp, #\off]
    str q7, [sp, #96]
    ADDR x10, \label
    ldr x4, [sp, #96]
    ldr x5, [sp, #104]
    ldr x2, [x10, #0]
    ldr x3, [x10, #8]
    cmp x4, x2
    b.ne fail
    cmp x5, x3
    b.ne fail
.endm
_start:
    sub sp, sp, #128
    ptrue p0.s
    mov w12, #0
    smstart

    // Write ZA horizontal slice row 0 with regular MOVA, read it back with MOVAZ.
    ADDR x1, vec_a
    ld1w {z1.s}, p0/z, [x1]
    mova za0h.s[w12, #0], p0/m, z1.s
    .word 0xC0820200          // movaz z0.s, za0h.s[w12, #0]
    st1w {z0.s}, p0, [sp]
    CHECKQ_MEM 0, vec_a

    // ZT0 load/store roundtrip (64-byte lookup table).
    ADDR x1, zt_data
    .word 0xE11F8020          // ldr zt0, [x1]
    mov x2, sp
    .word 0xE13F8040          // str zt0, [x2]
    CHECKQ_MEM 0, zt_data

    // Vertical MOVAZ roundtrip.
    ADDR x1, vec_b
    ld1w {z2.s}, p0/z, [x1]
    mova za0v.s[w12, #0], p0/m, z2.s
    .word 0xC0828200          // movaz z0.s, za0v.s[w12, #0]
    st1w {z0.s}, p0, [sp]
    CHECKQ_MEM 0, vec_b

    smstop
    add sp, sp, #128
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #51
    mov x8, #94
    svc #0
.section .data
.balign 64
zt_data:
    .quad 0x0123456789abcdef, 0xfedcba9876543210
    .quad 0x1111222233334444, 0x5555666677778888
    .quad 0x9999aaaabbbbcccc, 0xddddeeeeffff0000
    .quad 0x0102030405060708, 0x090a0b0c0d0e0f10
.balign 16
vec_a:
    .word 1, 2, 3, 4
.balign 16
vec_b:
    .word 5, 6, 7, 8
