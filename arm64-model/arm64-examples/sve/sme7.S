// SPDX-License-Identifier: Apache-2.0
// Exercises SME FMOPA/FMOPS 32-bit floating-point outer-product accumulate.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECKQ_MEM off, label
    ldr q7, [sp, #\off]
    str q7, [sp, #160]
    ADDR x10, \label
    ldr x4, [sp, #160]
    ldr x5, [sp, #168]
    ldr x2, [x10, #0]
    ldr x3, [x10, #8]
    cmp x4, x2
    b.ne fail
    cmp x5, x3
    b.ne fail
.endm
.macro CHECK_ROW idx, label
    mova z0.s, p1/m, za0h.s[w12, #\idx]
    st1w {z0.s}, p1, [sp]
    CHECKQ_MEM 0, \label
.endm
_start:
    sub sp, sp, #256
    mov w12, #0
    smstart
    ptrue p0.s
    ptrue p1.s

    ADDR x1, floats_a
    ld1w {z2.s}, p0/z, [x1]
    ADDR x2, floats_b
    ld1w {z3.s}, p0/z, [x2]

    zero {za}
    fmopa za0.s, p0/m, p1/m, z2.s, z3.s
    CHECK_ROW 0, fma_row0
    CHECK_ROW 1, fma_row1
    CHECK_ROW 2, fma_row2
    CHECK_ROW 3, fma_row3

    // FMOPS subtracts the same outer product back to zero.
    fmops za0.s, p0/m, p1/m, z2.s, z3.s
    CHECK_ROW 0, zero_row
    CHECK_ROW 1, zero_row
    CHECK_ROW 2, zero_row
    CHECK_ROW 3, zero_row

    smstop
    add sp, sp, #256
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #65
    mov x8, #94
    svc #0
.section .data
.balign 16
floats_a: .word 0x3f800000,0x40000000,0x40400000,0x40800000  // 1,2,3,4
.balign 16
floats_b: .word 0x41200000,0x41a00000,0x41f00000,0x42200000  // 10,20,30,40
.balign 16
fma_row0: .word 0x41200000,0x41a00000,0x41f00000,0x42200000
.balign 16
fma_row1: .word 0x41a00000,0x42200000,0x42700000,0x42a00000
.balign 16
fma_row2: .word 0x41f00000,0x42700000,0x42b40000,0x42f00000
.balign 16
fma_row3: .word 0x42200000,0x42a00000,0x42f00000,0x43200000
.balign 16
zero_row: .word 0,0,0,0
