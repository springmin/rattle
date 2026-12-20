// SPDX-License-Identifier: Apache-2.0
// Exercises SVE2 MATCH/NMATCH byte equality predicates.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECKQ label
    ldr q7, [sp, #0]
    str q7, [sp, #32]
    ADDR x10, \label
    ldr x4, [sp, #32]
    ldr x5, [sp, #40]
    ldr x2, [x10, #0]
    ldr x3, [x10, #8]
    cmp x4, x2
    b.ne fail
    cmp x5, x3
    b.ne fail
.endm
.macro LOAD_INPUTS
    ADDR x1, src0
    ld1b {z0.b}, p0/z, [x1]
    ADDR x2, src1
    ld1b {z1.b}, p0/z, [x2]
.endm
_start:
    sub sp, sp, #64
    ptrue p0.b
    ptrue p1.b, vl4

    // Full-predicate MATCH.
    LOAD_INPUTS
    match p2.b, p0/z, z0.b, z1.b
    ADDR x3, zeros
    ld1b {z2.b}, p0/z, [x3]
    mov z2.b, p2/m, #1
    st1b {z2.b}, p0, [sp]
    CHECKQ match_exp

    // Full-predicate NMATCH.
    LOAD_INPUTS
    nmatch p2.b, p0/z, z0.b, z1.b
    ADDR x3, zeros
    ld1b {z2.b}, p0/z, [x3]
    mov z2.b, p2/m, #1
    st1b {z2.b}, p0, [sp]
    CHECKQ nmatch_exp

    // Partial governing predicate MATCH (inactive lanes zeroed).
    LOAD_INPUTS
    match p2.b, p1/z, z0.b, z1.b
    ADDR x3, zeros
    ld1b {z2.b}, p0/z, [x3]
    mov z2.b, p2/m, #1
    st1b {z2.b}, p0, [sp]
    CHECKQ match_part_exp

    // Partial governing predicate NMATCH.
    LOAD_INPUTS
    nmatch p2.b, p1/z, z0.b, z1.b
    ADDR x3, zeros
    ld1b {z2.b}, p0/z, [x3]
    mov z2.b, p2/m, #1
    st1b {z2.b}, p0, [sp]
    CHECKQ nmatch_part_exp

    add sp, sp, #64
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #92
    mov x8, #94
    svc #0
.section .data
.balign 16
zeros: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
src0: .byte 1,2,3,4,5,0x55,7,8,9,10,11,12,13,14,15,16
.balign 16
src1: .byte 1,2,0,4,5,0xaa,7,8,9,10,11,12,13,14,15,16
.balign 16
match_exp: .byte 1,1,0,1,1,0,1,1,1,1,1,1,1,1,1,1
.balign 16
nmatch_exp: .byte 0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0
.balign 16
match_part_exp: .byte 1,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
nmatch_part_exp: .byte 0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0
