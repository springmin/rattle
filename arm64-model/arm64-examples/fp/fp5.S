// SPDX-License-Identifier: Apache-2.0
// Exercises single-precision min/max, FRINT, FCVT rounding conversions and FMOV W/S.
.global _start
.text
_start:
    mov x0, #2
    scvtf s0, x0
    mov x0, #3
    scvtf s1, x0
    fmax s2, s0, s1
    fcmp s2, s1
    b.ne fail
    fmin s3, s0, s1
    fcmp s3, s0
    b.ne fail
    fmaxnm s4, s0, s1
    fcmp s4, s1
    b.ne fail
    fminnm s5, s0, s1
    fcmp s5, s0
    b.ne fail

    // FMOV S <-> W bit copy
    movz x0, #0x0000
    movk x0, #0x3f80, lsl #16 // 1.0f = 0x3f800000
    fmov s6, w0
    fmov w1, s6
    cmp w1, w0
    b.ne fail

    // 1.5 in S2 via fdiv 3/2
    mov x0, #3
    scvtf s7, x0
    mov x0, #2
    scvtf s8, x0
    fdiv s9, s7, s8
    frintn s10, s9
    fcvtzs x1, s10
    subs x2, x1, #2
    b.ne fail
    frintp s11, s9
    fcvtzs x1, s11
    subs x2, x1, #2
    b.ne fail
    frintm s12, s9
    fcvtzs x1, s12
    subs x2, x1, #1
    b.ne fail
    frintz s13, s9
    fcvtzs x1, s13
    subs x2, x1, #1
    b.ne fail
    frinta s14, s9
    fcvtzs x1, s14
    subs x2, x1, #2
    b.ne fail

    // 3.5: ties-to-even -> 4
    mov x0, #7
    scvtf s15, x0
    fdiv s16, s15, s8
    fcvtns x1, s16
    subs x2, x1, #4
    b.ne fail
    fcvtps x1, s9
    subs x2, x1, #2
    b.ne fail
    fcvtms x1, s9
    subs x2, x1, #1
    b.ne fail
    fcvtas x1, s16
    subs x2, x1, #4
    b.ne fail
    fcvtzu x3, s9
    subs x4, x3, #1
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #20
    mov x8, #94
    svc #0
