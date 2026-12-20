// SPDX-License-Identifier: Apache-2.0
// Exercises single-precision S-register FP arithmetic, conversions and comparisons.
.global _start
.text
_start:
    mov x0, #2
    scvtf s0, x0
    mov x0, #3
    scvtf s1, x0
    fadd s2, s0, s1
    fsub s3, s1, s0
    fmul s4, s0, s1
    fdiv s5, s4, s1
    fcmp s5, s0
    b.ne fail
    fcvtzs x1, s3
    subs x2, x1, #1
    b.ne fail
    fneg s6, s0
    fabs s7, s6
    fcmp s7, s0
    b.ne fail
    mov x0, #4
    scvtf s8, x0
    fsqrt s9, s8
    fcmp s9, s0
    b.ne fail
    fcvt d20, s0
    fcvt s10, d20
    fcvtzs x1, s10
    subs x2, x1, #2
    b.ne fail
    fcvtzu x3, s5
    subs x4, x3, #2
    b.ne fail
    // FMA variants: 1 + 2*3 = 7, 1 - 2*3 = -5, -(1+2*3) = -7, 2*3 - 1 = 5
    mov x0, #1
    scvtf s11, x0
    fmadd s12, s0, s1, s11
    fcvtzs x1, s12
    subs x2, x1, #7
    b.ne fail
    fmsub s13, s0, s1, s11
    fcvtzs x1, s13
    add x2, x1, #5
    cbnz x2, fail
    fnmadd s14, s0, s1, s11
    fcvtzs x1, s14
    add x2, x1, #7
    cbnz x2, fail
    fnmsub s15, s0, s1, s11
    fcvtzs x1, s15
    subs x2, x1, #5
    b.ne fail
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #11
    mov x8, #94
    svc #0
