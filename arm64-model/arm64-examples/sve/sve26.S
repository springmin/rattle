// SPDX-License-Identifier: Apache-2.0
// Exercises SVE2 signed/unsigned rounding variable shifts SRSHL/URSHL.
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
.macro PREP src_label, amt_label
    ADDR x1, \src_label
    ADDR x2, \amt_label
    ld1w {z0.s}, p0/z, [x1]
    ld1w {z1.s}, p0/z, [x2]
.endm
_start:
    sub sp, sp, #128
    ptrue p0.b
    ptrue p1.s, vl2

    PREP src_mix, amt_mix
    srshl z0.s, p1/m, z0.s, z1.s
    st1w {z0.s}, p0, [sp]
    CHECKQ srshl_part_exp

    PREP src_mix, amt_mix
    srshl z0.s, p0/m, z0.s, z1.s
    st1w {z0.s}, p0, [sp]
    CHECKQ srshl_exp

    PREP src_mix, amt_mix
    urshl z0.s, p0/m, z0.s, z1.s
    st1w {z0.s}, p0, [sp]
    CHECKQ urshl_exp

    PREP src_edge, amt_edge
    srshl z0.s, p0/m, z0.s, z1.s
    st1w {z0.s}, p0, [sp]
    CHECKQ srshl_edge_exp

    PREP src_u, amt_u
    urshl z0.s, p0/m, z0.s, z1.s
    st1w {z0.s}, p0, [sp]
    CHECKQ urshl_edge_exp

    add sp, sp, #128
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #84
    mov x8, #94
    svc #0
.section .data
.balign 16
src_mix: .word 0xfffffffd,0x00000003,0x7fffffff,0x80000000
.balign 16
amt_mix: .word 1,0xffffffff,31,0xffffffe1
.balign 16
srshl_part_exp: .word 0xfffffffa,2,0x7fffffff,0x80000000
.balign 16
srshl_exp: .word 0xfffffffa,2,0x80000000,0xffffffff
.balign 16
urshl_exp: .word 0xfffffffa,2,0x80000000,1
.balign 16
src_edge: .word 0x80000000,0x80000000,1,1
.balign 16
amt_edge: .word 32,0xffffffe0,0,2
.balign 16
srshl_edge_exp: .word 0,0,1,4
.balign 16
src_u: .word 0xffffffff,0x80000000,5,5
.balign 16
amt_u: .word 0xffffffe0,32,0,0xffffffdf
.balign 16
urshl_edge_exp: .word 1,0,5,0
