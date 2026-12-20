// SPDX-License-Identifier: Apache-2.0
// Exercises SME MOVA and ZA tile load/store (LD1W/ST1W) across horizontal/vertical slices.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECKQ_MEM off, label
    ldr q7, [sp, #\off]
    str q7, [sp, #80]
    ADDR x10, \label
    ldr x4, [sp, #80]
    ldr x5, [sp, #88]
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

    // Z -> ZA (horizontal row 0) then ZA -> Z roundtrip.
    ADDR x1, vec_a
    ld1w {z1.s}, p0/z, [x1]
    mova za0h.s[w12, #0], p0/m, z1.s
    mov w9, #0
    mov z0.s, w9
    mova z0.s, p0/m, za0h.s[w12, #0]
    st1w {z0.s}, p0, [sp]
    CHECKQ_MEM 0, vec_a

    // LD1W from memory into ZA horizontal row 1, then MOVA out.
    ADDR x2, vec_b
    ld1w {za0h.s[w12, #1]}, p0/z, [x2]
    mov w9, #0
    mov z2.s, w9
    mova z2.s, p0/m, za0h.s[w12, #1]
    st1w {z2.s}, p0, [sp]
    CHECKQ_MEM 0, vec_b

    // LD1W into horizontal row 2, then ST1W from ZA back to memory.
    ADDR x3, vec_c
    ld1w {za0h.s[w12, #2]}, p0/z, [x3]
    add x4, sp, #16
    st1w {za0h.s[w12, #2]}, p0, [x4]
    CHECKQ_MEM 16, vec_c

    // Vertical slice Z -> ZA -> Z roundtrip.
    ADDR x1, vec_a
    ld1w {z5.s}, p0/z, [x1]
    mova za0v.s[w12, #0], p0/m, z5.s
    mov w9, #0
    mov z6.s, w9
    mova z6.s, p0/m, za0v.s[w12, #0]
    st1w {z6.s}, p0, [sp]
    CHECKQ_MEM 0, vec_a

    // Partial predicate on MOVA write preserves inactive lanes in ZA.
    zero {za}
    mov w9, #0
    mov z7.s, w9
    ptrue p1.s, vl2
    mova za0v.s[w12, #1], p1/m, z7.s
    ADDR x1, vec_a
    ld1w {z5.s}, p0/z, [x1]
    mova za0v.s[w12, #1], p1/m, z5.s
    mov w9, #0
    mov z4.s, w9
    mova z4.s, p0/m, za0v.s[w12, #1]
    st1w {z4.s}, p0, [sp]
    // lanes 0..1 = vec_a[0..1] = 1,2; lanes 2..3 were zeroed by move above.
    CHECKQ_MEM 0, partial_expected

    smstop
    add sp, sp, #128
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #50
    mov x8, #94
    svc #0
.section .data
.balign 16
vec_a:
    .word 1, 2, 3, 4
.balign 16
vec_b:
    .word 5, 6, 7, 8
.balign 16
vec_c:
    .word 9, 10, 11, 12
.balign 16
partial_expected:
    .word 1, 2, 0, 0
