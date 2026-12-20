// SPDX-License-Identifier: Apache-2.0
// Exercises 32-bit bitfield (UBFM/SBFM), EXTR W and BIC/ORN/EON/BICS W.
.global _start
.text
_start:
    movz x1, #0x1234
    lsl w2, w1, #3
    lsr w3, w2, #3
    cmp w3, w1
    b.ne fail
    movn x4, #15
    asr w5, w4, #2
    add w5, w5, #4
    cbnz w5, fail
    ubfx w6, w1, #4, #8
    cmp w6, #0x23
    b.ne fail
    movz x6, #0x80
    sbfx w7, w6, #0, #8
    add w7, w7, #128
    cbnz w7, fail

    movz x1, #0x1234
    movz x2, #0x5678
    lsl x3, x2, #16
    orr x2, x2, x3
    // x2 low32 = 0x56785678
    extr w8, w1, w2, #16
    // (0x56785678 >> 16) | (0x00001234 << 16) = 0x12345678
    movz x9, #0x5678
    movk x9, #0x1234, lsl #16
    cmp w8, w9
    b.ne fail

    movz x1, #0x0f0f
    movz x2, #0x00ff
    bic w10, w1, w2
    cmp w10, #0x0f00
    b.ne fail
    orn w11, w1, w2
    movn x12, #0xf0
    cmp w11, w12
    b.ne fail
    eon w13, w1, w2
    movn x14, #0x0ff0
    cmp w13, w14
    b.ne fail
    bics w15, w2, w2
    b.ne fail
    bics w15, w1, w2
    b.eq fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #19
    mov x8, #94
    svc #0
