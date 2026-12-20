// SPDX-License-Identifier: Apache-2.0
// Exercises SVE2 4-way byte dot-product accumulate SDOT/UDOT.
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
_start:
    sub sp, sp, #64
    ptrue p0.b

    // SDOT signed byte dot product into S lanes.
    ADDR x1, old_acc
    ld1w {z0.s}, p0/z, [x1]
    ADDR x2, src_a
    ld1b {z1.b}, p0/z, [x2]
    ADDR x3, src_b
    ld1b {z2.b}, p0/z, [x3]
    sdot z0.s, z1.b, z2.b
    st1w {z0.s}, p0, [sp]
    CHECKQ sdot_exp

    // UDOT unsigned byte dot product into S lanes.
    ADDR x1, old_acc
    ld1w {z0.s}, p0/z, [x1]
    ADDR x2, src_a
    ld1b {z1.b}, p0/z, [x2]
    ADDR x3, src_b
    ld1b {z2.b}, p0/z, [x3]
    udot z0.s, z1.b, z2.b
    st1w {z0.s}, p0, [sp]
    CHECKQ udot_exp

    add sp, sp, #64
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #91
    mov x8, #94
    svc #0
.section .data
.balign 16
old_acc: .word 0,1,-1,0x7fffffff
.balign 16
src_a: .byte 1,-2,3,4,-128,127,-1,1,5,6,7,8,9,10,11,12
.balign 16
src_b: .byte 2,3,-4,5,-1,-128,2,3,1,1,1,1,1,1,1,1
.balign 16
sdot_exp: .word 0x00000004,0xffffc102,0x00000019,0x80000029
.balign 16
udot_exp: .word 0x00000604,0x0000c102,0x00000019,0x80000029
