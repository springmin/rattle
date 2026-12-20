// SPDX-License-Identifier: Apache-2.0
// Exercises SVE MOVPRFX predicated zeroing and merging copy forms.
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
    ptrue p0.s
    ptrue p1.s, vl2
    ADDR x1, src
    ld1w {z1.s}, p0/z, [x1]
    ADDR x2, dst
    ld1w {z2.s}, p0/z, [x2]

    .word 0x04902023          // movprfx z3.s, p0/z, z1.s
    st1w {z3.s}, p0, [sp]
    CHECKQ copy_full

    .word 0x04902424          // movprfx z4.s, p1/z, z1.s
    st1w {z4.s}, p0, [sp]
    CHECKQ copy_zero_part

    .word 0x04912422          // movprfx z2.s, p1/m, z1.s
    st1w {z2.s}, p0, [sp]
    CHECKQ copy_merge_part

    add sp, sp, #128
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #69
    mov x8, #94
    svc #0
.section .data
.balign 16
src: .word 1,2,3,4
.balign 16
dst: .word 10,20,30,40
.balign 16
copy_full: .word 1,2,3,4
.balign 16
copy_zero_part: .word 1,2,0,0
.balign 16
copy_merge_part: .word 1,2,30,40
