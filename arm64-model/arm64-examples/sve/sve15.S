// SPDX-License-Identifier: Apache-2.0
// Exercises SVE2 DUPM with 32-bit and 64-bit logical bitmask immediates.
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
    ptrue p1.d

    dupm z0.s, #0xff
    st1w {z0.s}, p0, [sp]
    CHECKQ dupm_s_ff_exp

    dupm z0.s, #0x80
    st1w {z0.s}, p0, [sp]
    CHECKQ dupm_s_80_exp

    dupm z0.s, #0xff00
    st1w {z0.s}, p0, [sp]
    CHECKQ dupm_s_ff00_exp

    dupm z0.s, #0x80000000
    st1w {z0.s}, p0, [sp]
    CHECKQ dupm_s_80000000_exp

    dupm z0.s, #0x00ff00ff
    st1w {z0.s}, p0, [sp]
    CHECKQ dupm_s_00ff00ff_exp

    dupm z0.d, #0xff
    st1d {z0.d}, p1, [sp]
    CHECKQ dupm_d_ff_exp

    dupm z0.d, #0x8000000000000000
    st1d {z0.d}, p1, [sp]
    CHECKQ dupm_d_8000000000000000_exp

    dupm z0.d, #0xff000000ff000000
    st1d {z0.d}, p1, [sp]
    CHECKQ dupm_d_ff000000ff000000_exp

    dupm z0.d, #0x00ff00ff00ff00ff
    st1d {z0.d}, p1, [sp]
    CHECKQ dupm_d_00ff00ff00ff00ff_exp

    add sp, sp, #128
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #73
    mov x8, #94
    svc #0
.section .data
.balign 16
dupm_s_ff_exp: .word 0xff,0xff,0xff,0xff
.balign 16
dupm_s_80_exp: .word 0x80,0x80,0x80,0x80
.balign 16
dupm_s_ff00_exp: .word 0xff00,0xff00,0xff00,0xff00
.balign 16
dupm_s_80000000_exp: .word 0x80000000,0x80000000,0x80000000,0x80000000
.balign 16
dupm_s_00ff00ff_exp: .word 0x00ff00ff,0x00ff00ff,0x00ff00ff,0x00ff00ff
.balign 16
dupm_d_ff_exp: .quad 0xff,0xff
.balign 16
dupm_d_8000000000000000_exp: .quad 0x8000000000000000,0x8000000000000000
.balign 16
dupm_d_ff000000ff000000_exp: .quad 0xff000000ff000000,0xff000000ff000000
.balign 16
dupm_d_00ff00ff00ff00ff_exp: .quad 0x00ff00ff00ff00ff,0x00ff00ff00ff00ff
