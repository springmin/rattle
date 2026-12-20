// SPDX-License-Identifier: Apache-2.0
// Exercises SVE2 BSL/BSL1N/BSL2N/NBSL/BCAX bitwise select instructions.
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
.macro RUN_OP op, label
    mov z0.d, z5.d
    \op z0.d, z0.d, z10.d, z20.d
    st1d {z0.d}, p0, [sp]
    CHECKQ \label
.endm
_start:
    sub sp, sp, #128
    ptrue p0.d
    ADDR x1, op_a
    ld1d {z5.d}, p0/z, [x1]
    ADDR x2, op_b
    ld1d {z10.d}, p0/z, [x2]
    ADDR x3, op_c
    ld1d {z20.d}, p0/z, [x3]

    RUN_OP bsl,  bsl_exp
    RUN_OP bsl1n, bsl1n_exp
    RUN_OP bsl2n, bsl2n_exp
    RUN_OP nbsl,  nbsl_exp
    RUN_OP bcax,  bcax_exp

    add sp, sp, #128
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #67
    mov x8, #94
    svc #0
.section .data
.balign 16
op_a: .quad 0x00ff00ff00ff00ff,0xf0f0f0f0f0f0f0f0
op_b: .quad 0x0f0f0f0f0f0f0f0f,0x00ff00ff00ff00ff
op_c: .quad 0x3333333333333333,0x5555555555555555
.balign 16
bsl_exp: .quad 0x0c3f0c3f0c3f0c3f,0x50fa50fa50fa50fa
bsl1n_exp: .quad 0x3f0c3f0c3f0c3f0c,0x05af05af05af05af
bsl2n_exp: .quad 0xc0f3c0f3c0f3c0f3,0xfa50fa50fa50fa50
nbsl_exp: .quad 0xf3c0f3c0f3c0f3c0,0xaf05af05af05af05
bcax_exp: .quad 0x0cf30cf30cf30cf3,0xf05af05af05af05a
