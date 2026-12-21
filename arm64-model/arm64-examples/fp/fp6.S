// SPDX-License-Identifier: Apache-2.0
// Strict single-rounding fused FP FMA edges for scalar and AdvSIMD FMA.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECK_D reg, label
    fmov x5, \reg
    ADDR x6, \label
    ldr x7, [x6]
    cmp x5, x7
    b.ne fail
.endm
.macro CHECK_S reg, label
    fmov w5, \reg
    ADDR x6, \label
    ldr w7, [x6]
    cmp w5, w7
    b.ne fail
.endm
.macro CHECK_Q off, label
    add x9, sp, #\off
    ldr x5, [x9]
    ldr x6, [x9, #8]
    ADDR x10, \label
    ldr x7, [x10]
    ldr x8, [x10, #8]
    cmp x5, x7
    b.ne fail
    cmp x6, x8
    b.ne fail
.endm
_start:
    sub sp, sp, #256

    // Double scalar FMADD/FMSUB/FNMADD/FNMSUB with (1+u)(1-u) cancellation.
    ADDR x9, d_plus
    ldr d1, [x9]
    ADDR x9, d_minus
    ldr d2, [x9]
    ADDR x9, d_neg1
    ldr d3, [x9]
    fmadd d0, d1, d2, d3
    CHECK_D d0, d_negu2
    ADDR x9, d_one
    ldr d3, [x9]
    fmsub d0, d1, d2, d3
    CHECK_D d0, d_u2
    ADDR x9, d_neg1
    ldr d3, [x9]
    fnmadd d0, d1, d2, d3
    CHECK_D d0, d_u2
    ADDR x9, d_one
    ldr d3, [x9]
    fnmsub d0, d1, d2, d3
    CHECK_D d0, d_negu2

    // Single scalar FMADD/FMSUB/FNMADD/FNMSUB.
    ADDR x9, s_plus
    ldr s1, [x9]
    ADDR x9, s_minus
    ldr s2, [x9]
    ADDR x9, s_neg1
    ldr s3, [x9]
    fmadd s0, s1, s2, s3
    CHECK_S s0, s_negu2
    ADDR x9, s_one
    ldr s3, [x9]
    fmsub s0, s1, s2, s3
    CHECK_S s0, s_u2
    ADDR x9, s_neg1
    ldr s3, [x9]
    fnmadd s0, s1, s2, s3
    CHECK_S s0, s_u2
    ADDR x9, s_one
    ldr s3, [x9]
    fnmsub s0, s1, s2, s3
    CHECK_S s0, s_negu2

    // AdvSIMD 4S FMLA/FMLS.
    ADDR x9, vs_neg1
    ldr q0, [x9]
    ADDR x9, vs_plus
    ldr q1, [x9]
    ADDR x9, vs_minus
    ldr q2, [x9]
    fmla v0.4s, v1.4s, v2.4s
    str q0, [sp, #0]
    CHECK_Q 0, vs_negu2
    ADDR x9, vs_one
    ldr q0, [x9]
    fmls v0.4s, v1.4s, v2.4s
    str q0, [sp, #16]
    CHECK_Q 16, vs_u2

    // AdvSIMD 2D FMLA/FMLS.
    ADDR x9, vd_neg1
    ldr q0, [x9]
    ADDR x9, vd_plus
    ldr q1, [x9]
    ADDR x9, vd_minus
    ldr q2, [x9]
    fmla v0.2d, v1.2d, v2.2d
    str q0, [sp, #32]
    CHECK_Q 32, vd_negu2
    ADDR x9, vd_one
    ldr q0, [x9]
    fmls v0.2d, v1.2d, v2.2d
    str q0, [sp, #48]
    CHECK_Q 48, vd_u2

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #73
    mov x8, #94
    svc #0

.section .data
.balign 16
d_plus:  .quad 0x3FF0000000000001
d_minus: .quad 0x3FEFFFFFFFFFFFFE
d_one:   .quad 0x3FF0000000000000
d_neg1:  .quad 0xBFF0000000000000
d_u2:    .quad 0x3970000000000000
d_negu2: .quad 0xB970000000000000

s_plus:  .word 0x3F800001
s_minus: .word 0x3F7FFFFE
s_one:   .word 0x3F800000
s_neg1:  .word 0xBF800000
s_u2:    .word 0x28800000
s_negu2: .word 0xA8800000

.balign 16
vs_plus:  .word 0x3F800001,0x3F800001,0x3F800001,0x3F800001
vs_minus: .word 0x3F7FFFFE,0x3F7FFFFE,0x3F7FFFFE,0x3F7FFFFE
vs_one:   .word 0x3F800000,0x3F800000,0x3F800000,0x3F800000
vs_neg1:  .word 0xBF800000,0xBF800000,0xBF800000,0xBF800000
vs_u2:    .word 0x28800000,0x28800000,0x28800000,0x28800000
vs_negu2: .word 0xA8800000,0xA8800000,0xA8800000,0xA8800000

.balign 16
vd_plus:  .quad 0x3FF0000000000001,0x3FF0000000000001
vd_minus: .quad 0x3FEFFFFFFFFFFFFE,0x3FEFFFFFFFFFFFFE
vd_one:   .quad 0x3FF0000000000000,0x3FF0000000000000
vd_neg1:  .quad 0xBFF0000000000000,0xBFF0000000000000
vd_u2:    .quad 0x3970000000000000,0x3970000000000000
vd_negu2: .quad 0xB970000000000000,0xB970000000000000
