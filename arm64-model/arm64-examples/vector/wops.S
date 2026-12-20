// SPDX-License-Identifier: Apache-2.0
// Exercises 32-bit W-register arithmetic, compare, move and logical operations.
.global _start
.text
_start:
    movz x1, #7
    movz x2, #5
    add w3, w1, w2
    cmp w3, #12
    b.ne fail
    sub w3, w1, w2
    cmp w3, #2
    b.ne fail
    add w3, w1, #10
    cmp w3, #17
    b.ne fail
    sub w3, w1, #3
    cmp w3, #4
    b.ne fail
    mov w4, w3
    cmp w4, #4
    b.ne fail
    and w5, w1, w2
    cmp w5, #5
    b.ne fail
    orr w5, w1, w2
    cmp w5, #7
    b.ne fail
    eor w5, w1, w2
    cmp w5, #2
    b.ne fail
    ands w6, w1, w2
    b.eq fail
    cmp w2, w1
    b.ge fail
    cmp w1, w2
    b.lt fail
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #15
    mov x8, #94
    svc #0
