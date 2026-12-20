// SPDX-License-Identifier: Apache-2.0
// Exercises SVE extending contiguous loads LD1B/H/W/SB/SH/SW at VL=128.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    sub sp, sp, #320
    ptrue p0.b
    mov x9, sp
    mov x0, #0
    ADDR x2, data
    .word 0xa440a040
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x2, data
    .word 0xa460a040
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x2, data
    .word 0xa4c0a040
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x2, data
    .word 0xa4e0a040
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x2, data
    .word 0xa560a040
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x2, data
    .word 0xa5a0a040
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x2, data
    .word 0xa580a040
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x2, data
    .word 0xa520a040
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x2, data
    .word 0xa500a040
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x2, data
    .word 0xa480a040
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x2, data
    .word 0xa5a1a040
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x2, data
    .word 0xa501a040
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x2, data
    mov x3, #2
    .word 0xa5a34040
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x2, data
    mov x3, #2
    .word 0xa5234040
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x2, data
    mov x3, #2
    .word 0xa4834040
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    mov x1, #2
    whilelt p1.s, x0, x1
    ADDR x2, data
    .word 0xa5a0a440
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    mov x0, sp
    ADDR x1, all_exp
    mov x2, #256
check_loop:
    ldrb w3, [x0], #1
    ldrb w4, [x1], #1
    cmp w3, w4
    b.ne fail
    subs x2, x2, #1
    b.ne check_loop
    add sp, sp, #320
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #70
    mov x8, #94
    svc #0
.section .data
.balign 32
data: .byte 128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191
.balign 16
all_exp:
    .byte 128,0,0,0,129,0,0,0,130,0,0,0,131,0,0,0,128,0,0,0,0,0,0,0,129,0,0,0,0,0,0,0,128,129,0,0,130,131,0,0,132,133,0,0,134,135,0,0,128,129,0,0,0,0,0,0,130,131,0,0,0,0,0,0,128,129,130,131,0,0,0,0,132,133,134,135,0,0,0,0,128,255,255,255,129,255,255,255,130,255,255,255,131,255,255,255,128,255,255,255,255,255,255,255,129,255,255,255,255,255,255,255,128,129,255,255,130,131,255,255,132,133,255,255,134,135,255,255,128,129,255,255,255,255,255,255,130,131,255,255,255,255,255,255,128,129,130,131,255,255,255,255,132,133,134,135,255,255,255,255,132,255,255,255,133,255,255,255,134,255,255,255,135,255,255,255,132,133,255,255,255,255,255,255,134,135,255,255,255,255,255,255,130,255,255,255,131,255,255,255,132,255,255,255,133,255,255,255,132,133,255,255,134,135,255,255,136,137,255,255,138,139,255,255,136,137,138,139,255,255,255,255,140,141,142,143,255,255,255,255,128,255,255,255,129,255,255,255,0,0,0,0,0,0,0,0
