// SPDX-License-Identifier: Apache-2.0
// Exercises SME2 ZERO {ZT0} clearing the ZT0 lookup table.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECKQ off, label
    ldr q7, [sp, #\off]
    str q7, [sp, #192]
    ADDR x10, \label
    ldr x4, [sp, #192]
    ldr x5, [sp, #200]
    ldr x2, [x10, #0]
    ldr x3, [x10, #8]
    cmp x4, x2
    b.ne fail
    cmp x5, x3
    b.ne fail
.endm
_start:
    sub sp, sp, #256
    smstart
    ADDR x1, zt_data
    .word 0xE11F8020          // ldr zt0, [x1]
    mov x2, sp
    .word 0xE13F8040          // str zt0, [x2]
    CHECKQ 0, zt_data
    .word 0xC0480001          // zero {zt0}
    mov x2, sp
    .word 0xE13F8040          // str zt0, [x2]
    CHECKQ 0, zero_q
    CHECKQ 16, zero_q
    CHECKQ 32, zero_q
    CHECKQ 48, zero_q
    smstop
    add sp, sp, #256
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #70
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
zero_q:
    .quad 0,0
