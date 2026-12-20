// SPDX-License-Identifier: Apache-2.0
// Exercises SVE TBL with one and two consecutive table registers.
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

    // Single-register table: indices 0..15 valid, others zero.
    ADDR x1, table1
    ADDR x2, idx1
    ld1b {z1.b}, p0/z, [x1]
    ld1b {z2.b}, p0/z, [x2]
    tbl z0.b, {z1.b}, z2.b
    st1b {z0.b}, p0, [sp]
    CHECKQ tbl1_exp

    // Two-register table {z3,z4}: indices 0..31 valid, others zero.
    ADDR x1, table1
    ADDR x2, table2
    ADDR x3, idx2
    ld1b {z3.b}, p0/z, [x1]
    ld1b {z4.b}, p0/z, [x2]
    ld1b {z5.b}, p0/z, [x3]
    tbl z0.b, {z3.b, z4.b}, z5.b
    st1b {z0.b}, p0, [sp]
    CHECKQ tbl2_exp

    add sp, sp, #128
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #80
    mov x8, #94
    svc #0
.section .data
.balign 16
table1: .byte 0x10,0x11,0x12,0x13,0x14,0x15,0x16,0x17
               .byte 0x18,0x19,0x1a,0x1b,0x1c,0x1d,0x1e,0x1f
.balign 16
table2: .byte 0x50,0x51,0x52,0x53,0x54,0x55,0x56,0x57
               .byte 0x58,0x59,0x5a,0x5b,0x5c,0x5d,0x5e,0x5f
.balign 16
idx1: .byte 0,1,15,16,31,255,5,4,0,1,15,16,31,255,5,4
.balign 16
tbl1_exp: .byte 0x10,0x11,0x1f,0,0,0,0x15,0x14
                 .byte 0x10,0x11,0x1f,0,0,0,0x15,0x14
.balign 16
idx2: .byte 0,15,16,31,32,255,17,14,0,15,16,31,32,255,17,14
.balign 16
tbl2_exp: .byte 0x10,0x1f,0x50,0x5f,0,0,0x51,0x1e
                 .byte 0x10,0x1f,0x50,0x5f,0,0,0x51,0x1e
