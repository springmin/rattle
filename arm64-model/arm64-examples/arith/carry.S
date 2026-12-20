// SPDX-License-Identifier: Apache-2.0
// Exercises TBZ/TBNZ and ADC/ADCS/SBC/SBCS (X and W forms).
.global _start
.text
_start:
    movz x0, #0x1000
    tbz x0, #12, fail
    tbnz x0, #12, bit12_ok
    b fail
bit12_ok:
    tbz x0, #11, bit11_ok
    b fail
bit11_ok:
    movz x1, #1
    lsl x1, x1, #40
    tbnz x1, #40, bit40_ok
    b fail
bit40_ok:
    tbz x1, #41, bit41_ok
    b fail
bit41_ok:

    // 64-bit ADD carry propagation
    movn x1, #0
    mov x2, #1
    adds x3, x1, x2
    cbnz x3, fail
    adc x4, xzr, xzr
    cmp x4, #1
    b.ne fail
    adcs x5, xzr, xzr
    cset x6, cc
    cmp x6, #1
    b.ne fail
    cmp x5, #1
    b.ne fail
    subs xzr, xzr, x2
    adc x7, xzr, xzr
    cbnz x7, fail

    // 64-bit SUB carry propagation
    mov x1, #5
    mov x2, #3
    subs xzr, x1, x2
    sbc x3, x1, x2
    cmp x3, #2
    b.ne fail
    subs xzr, xzr, x2
    sbcs x4, x1, x2
    cset x5, cs
    cmp x5, #1
    b.ne fail
    cmp x4, #1
    b.ne fail

    // 32-bit W forms
    movn w1, #0
    mov w2, #1
    adds w3, w1, w2
    cbnz w3, fail
    adc w4, wzr, wzr
    cmp w4, #1
    b.ne fail
    mov w1, #5
    mov w2, #3
    subs wzr, w1, w2
    sbc w3, w1, w2
    cmp w3, #2
    b.ne fail
    subs wzr, wzr, w2
    sbcs w4, w1, w2
    cmp w4, #1
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #31
    mov x8, #94
    svc #0
