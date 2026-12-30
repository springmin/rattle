// SPDX-License-Identifier: Apache-2.0
// FEAT_CSSC scalar ABS/CNT/CTZ and SMAX/SMIN/UMAX/UMIN register/immediate
// forms. CSSc opcodes are emitted as .inst words so older host assemblers
// can build the test.
.global _start
.text
_start:
    sub sp, sp, #64

    // ABS X: -5 -> 5, INT64_MIN stays INT64_MIN.
    mov x1, #5
    neg x1, x1
    .inst 0xDAC02022    // abs x2, x1
    cmp x2, #5
    b.ne fail
    mov x1, #0x8000
    lsl x1, x1, #48
    .inst 0xDAC02022    // abs x2, x1
    cmp x2, x1
    b.ne fail

    // ABS W: zero-extends the 32-bit result.
    mov w1, #5
    neg w1, w1
    .inst 0x5AC02022    // abs w2, w1
    cmp w2, #5
    b.ne fail
    mov w1, #0x80000000
    .inst 0x5AC02022    // abs w2, w1
    cmp w2, w1
    b.ne fail

    // CNT X/W count set bits.
    movz x1, #0xF0F0
    movk x1, #0xF0F0, lsl #16
    movk x1, #0xF0F0, lsl #32
    movk x1, #0xF0F0, lsl #48
    .inst 0xDAC01C22    // cnt x2, x1
    cmp x2, #32
    b.ne fail
    movn w1, #0
    .inst 0x5AC01C22    // cnt w2, w1
    cmp w2, #32
    b.ne fail

    // CTZ X/W including all-zero -> width.
    mov x1, #0x8000
    lsl x1, x1, #48
    .inst 0xDAC01822    // ctz x2, x1
    cmp x2, #63
    b.ne fail
    mov x1, #0
    .inst 0xDAC01822    // ctz x2, x1
    cmp x2, #64
    b.ne fail
    movz w1, #1, lsl #16
    .inst 0x5AC01822    // ctz w2, w1
    cmp w2, #16
    b.ne fail
    mov w1, #0
    .inst 0x5AC01822    // ctz w2, w1
    cmp w2, #32
    b.ne fail

    // Min/max register forms, signed and unsigned, X and W.
    mov x1, #10
    neg x1, x1
    mov x2, #20
    .inst 0x9AC26023    // smax x3, x1, x2
    cmp x3, x2
    b.ne fail
    .inst 0x9AC26823    // smin x3, x1, x2
    cmp x3, x1
    b.ne fail
    .inst 0x9AC26C23    // umin x3, x1, x2
    cmp x3, x2
    b.ne fail
    .inst 0x9AC26423    // umax x3, x1, x2
    cmp x3, x1
    b.ne fail

    mov w1, #10
    neg w1, w1
    mov w2, #20
    .inst 0x1AC26023    // smax w3, w1, w2
    cmp w3, #20
    b.ne fail
    .inst 0x1AC26823    // smin w3, w1, w2
    cmp w3, w1
    b.ne fail
    .inst 0x1AC26423    // umax w3, w1, w2
    cmp w3, w1
    b.ne fail
    .inst 0x1AC26C23    // umin w3, w1, w2
    cmp w3, w2
    b.ne fail

    // Signed immediate forms use a signed 8-bit immediate.
    mov x1, #100
    neg x1, x1
    .inst 0x91C33822    // smax x2, x1, #-50
    cmp x2, #-50
    b.ne fail
    .inst 0x91C0C822    // smax x2, x1, #50
    cmp x2, #50
    b.ne fail
    .inst 0x91CB3822    // smin x2, x1, #-50
    cmp x2, x1
    b.ne fail

    // Unsigned immediate forms use an unsigned 8-bit immediate.
    mov x1, #300
    .inst 0x91CF2022    // umin x2, x1, #200
    cmp x2, #200
    b.ne fail
    .inst 0x91C72023    // umax x3, x1, #200
    cmp x3, #300
    b.ne fail
    mov w1, #300
    .inst 0x11C0C822    // smax w2, w1, #50
    cmp w2, #300
    b.ne fail
    .inst 0x11CF2022    // umin w2, w1, #200
    cmp w2, #200
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #1
    mov x8, #94
    svc #0
