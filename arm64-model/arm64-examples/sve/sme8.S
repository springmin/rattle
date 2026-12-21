// SPDX-License-Identifier: Apache-2.0
// Exercises SME BFMOPA/BFMOPS BF16-to-FP32 outer-product accumulate.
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
    mova z0.s, p2/m, za0h.s[w12, #\idx]
    st1w {z0.s}, p2, [sp]
    CHECKQ_MEM 0, \label
.endm
_start:
    sub sp, sp, #256
    mov w12, #0
    smstart
    ptrue p0.h
    ptrue p1.h
    ptrue p2.s

    ADDR x1, bf_a
    ld1h {z2.h}, p0/z, [x1]
    ADDR x2, bf_b
    ld1h {z3.h}, p0/z, [x2]

    zero {za}
    bfmopa za0.s, p0/m, p1/m, z2.h, z3.h
    CHECK_ROW 0, bf_row0
    CHECK_ROW 1, bf_row1
    CHECK_ROW 2, bf_row2
    CHECK_ROW 3, bf_row3

    bfmops za0.s, p0/m, p1/m, z2.h, z3.h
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
    mov x0, #66
    mov x8, #94
    svc #0
.section .data
.balign 16
// BF16 pairs: A rows [1,1],[2,2],[3,3],[4,4]; B rows [10,1],[20,2],[30,3],[40,4].
bf_a: .hword 0x3f80,0x3f80, 0x4000,0x4000, 0x4040,0x4040, 0x4080,0x4080
.balign 16
bf_b: .hword 0x4120,0x3f80, 0x41a0,0x4000, 0x41f0,0x4040, 0x4220,0x4080
.balign 16
bf_row0: .word 0x41300000,0x41b00000,0x42040000,0x42300000
.balign 16
bf_row1: .word 0x41b00000,0x42300000,0x42840000,0x42b00000
.balign 16
bf_row2: .word 0x42040000,0x42840000,0x42c60000,0x43040000
.balign 16
bf_row3: .word 0x42300000,0x42b00000,0x43040000,0x43300000
.balign 16
zero_row: .word 0,0,0,0
