// SPDX-License-Identifier: Apache-2.0
// Exercises SME ZA vector add instructions ADDHA and ADDVA.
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
.macro LOAD_TILE
    ADDR x1, row0
    ld1w {za0h.s[w12, #0]}, p0/z, [x1]
    ADDR x1, row1
    ld1w {za0h.s[w12, #1]}, p0/z, [x1]
    ADDR x1, row2
    ld1w {za0h.s[w12, #2]}, p0/z, [x1]
    ADDR x1, row3
    ld1w {za0h.s[w12, #3]}, p0/z, [x1]
.endm
.macro CHECK_ROW idx, label
    mova z0.s, p0/m, za0h.s[w12, #\idx]
    st1w {z0.s}, p0, [sp]
    CHECKQ_MEM 0, \label
.endm
_start:
    sub sp, sp, #128
    ptrue p0.s
    mov w12, #0
    smstart

    // ADDHA: add horizontal vector Z to every row of tile ZA0.
    LOAD_TILE
    ADDR x1, vec_z
    ld1w {z1.s}, p0/z, [x1]
    addha za0.s, p0/m, p0/m, z1.s
    CHECK_ROW 0, addha_r0
    CHECK_ROW 1, addha_r1
    CHECK_ROW 2, addha_r2
    CHECK_ROW 3, addha_r3

    // ADDVA: add vertical vector Z to every column of tile ZA0.
    LOAD_TILE
    addva za0.s, p0/m, p0/m, z1.s
    CHECK_ROW 0, addva_r0
    CHECK_ROW 1, addva_r1
    CHECK_ROW 2, addva_r2
    CHECK_ROW 3, addva_r3

    // Partial row predicate: only rows 0 and 1 updated by ADDHA.
    LOAD_TILE
    ptrue p1.s, vl2
    addha za0.s, p1/m, p0/m, z1.s
    CHECK_ROW 0, addha_r0
    CHECK_ROW 1, addha_r1
    CHECK_ROW 2, row2
    CHECK_ROW 3, row3

    smstop
    add sp, sp, #128
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #53
    mov x8, #94
    svc #0
.section .data
.balign 16
row0: .word 1, 2, 3, 4
.balign 16
row1: .word 5, 6, 7, 8
.balign 16
row2: .word 9, 10, 11, 12
.balign 16
row3: .word 13, 14, 15, 16
.balign 16
vec_z: .word 100, 200, 300, 400
.balign 16
addha_r0: .word 101, 202, 303, 404
.balign 16
addha_r1: .word 105, 206, 307, 408
.balign 16
addha_r2: .word 109, 210, 311, 412
.balign 16
addha_r3: .word 113, 214, 315, 416
.balign 16
addva_r0: .word 101, 102, 103, 104
.balign 16
addva_r1: .word 205, 206, 207, 208
.balign 16
addva_r2: .word 309, 310, 311, 312
.balign 16
addva_r3: .word 413, 414, 415, 416
