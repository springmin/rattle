// SPDX-License-Identifier: Apache-2.0
// Exercises FRINT* rounding and FCVT* rounding conversions (double precision).
.global _start
.text
_start:
    mov x0, #3
    scvtf d0, x0
    mov x0, #2
    scvtf d1, x0
    fdiv d2, d0, d1          // 1.5
    frintn d3, d2            // 2.0 (ties to even)
    fcvtzs x1, d3
    subs x2, x1, #2
    b.ne fail
    frintp d4, d2            // 2.0
    fcvtzs x1, d4
    subs x2, x1, #2
    b.ne fail
    frintm d5, d2            // 1.0
    fcvtzs x1, d5
    subs x2, x1, #1
    b.ne fail
    frintz d6, d2            // 1.0
    fcvtzs x1, d6
    subs x2, x1, #1
    b.ne fail
    frinta d7, d2            // 2.0 (away)
    fcvtzs x1, d7
    subs x2, x1, #2
    b.ne fail
    frintx d8, d2            // 2.0
    fcvtzs x1, d8
    subs x2, x1, #2
    b.ne fail
    frinti d9, d2            // 2.0
    fcvtzs x1, d9
    subs x2, x1, #2
    b.ne fail

    mov x0, #7
    scvtf d10, x0
    fdiv d11, d10, d1        // 3.5 -> ties-to-even 4.0
    fcvtns x1, d11
    subs x2, x1, #4
    b.ne fail
    fcvtps x1, d2            // ceil(1.5)=2
    subs x2, x1, #2
    b.ne fail
    fcvtms x1, d2            // floor(1.5)=1
    subs x2, x1, #1
    b.ne fail
    fcvtas x1, d11           // away(3.5)=4
    subs x2, x1, #4
    b.ne fail
    fcvtps x1, d2            // unsigned variants
    subs x2, x1, #2
    b.ne fail
    fcvtms x1, d2
    subs x2, x1, #1
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #12
    mov x8, #94
    svc #0
