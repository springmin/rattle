// SPDX-License-Identifier: Apache-2.0
// Exercises scalar signed loads: LDRSB/LDRSH/LDRSW immediate and register
// offset forms, destination-width sign/zero extension, extend/scale options,
// and pre/post/unscaled byteMemIndexed W sign extension.
.global _start
.text
_start:
    sub sp, sp, #64
    mov x20, sp

    // Memory fixtures: byte -128 at +0, byte +127 at +1, half 0x8001 at +2,
    // half 0x7FFF at +4, byte -128 at +7, word 0x80000001 at +8.
    mov w1, #0x80
    strb w1, [x20, #0]
    mov w1, #0x7F
    strb w1, [x20, #1]
    mov w1, #0x8001
    strh w1, [x20, #2]
    mov w1, #0x7FFF
    strh w1, [x20, #4]
    mov w1, #0x80
    strb w1, [x20, #7]
    mov w1, #0x80000001
    str w1, [x20, #8]

    // LDRSB W/X unsigned offset.
    ldrsb w0, [x20]
    mov w1, #-128
    cmp w0, w1
    b.ne fail
    ldrsb x0, [x20]
    mov x1, #-128
    cmp x0, x1
    b.ne fail
    ldrsb w0, [x20, #1]
    cmp w0, #127
    b.ne fail
    ldrsb x0, [x20, #1]
    cmp x0, #127
    b.ne fail

    // LDRSH W/X unsigned offset.
    ldrsh w0, [x20, #2]
    mov w1, #0xFFFF8001
    cmp w0, w1
    b.ne fail
    ldrsh x0, [x20, #2]
    mov x1, #-32767
    cmp x0, x1
    b.ne fail
    ldrsh w0, [x20, #4]
    mov w1, #0x7FFF
    cmp w0, w1
    b.ne fail
    ldrsh x0, [x20, #4]
    mov x1, #0x7FFF
    cmp x0, x1
    b.ne fail

    // LDRSW W unsigned offset (64-bit sign extension).
    mov w5, #0x80000001
    sxtw x5, w5
    ldrsw x0, [x20, #8]
    cmp x0, x5
    b.ne fail

    // Register offset LDRSB/LDRSH/LDRSW with x2=0.
    mov x2, #0
    ldrsb w0, [x20, x2]
    mov w1, #0xFFFFFF80
    cmp w0, w1
    b.ne fail
    ldrsb x0, [x20, x2]
    mov x1, #-128
    cmp x0, x1
    b.ne fail
    add x3, x20, #2
    ldrsh w0, [x3, x2]
    mov w1, #0xFFFF8001
    cmp w0, w1
    b.ne fail
    ldrsh x0, [x3, x2]
    mov x1, #-32767
    cmp x0, x1
    b.ne fail
    add x3, x20, #8
    ldrsw x0, [x3, x2]
    cmp x0, x5
    b.ne fail

    // uxtw scaled: LDRSW x0, [x20, w2, uxtw #2] with w2=2 -> +8.
    mov w2, #2
    ldrsw x0, [x20, w2, uxtw #2]
    cmp x0, x5
    b.ne fail

    // sxtw negative offset: LDRSB x0, [x20+8, w2, sxtw] with w2=-1 -> +7.
    mov x3, x20
    add x3, x3, #8
    mov w2, #-1
    ldrsb x0, [x3, w2, sxtw]
    mov x1, #-128
    cmp x0, x1
    b.ne fail
    ldrsb w0, [x3, w2, sxtw]
    mov w1, #0xFFFFFF80
    cmp w0, w1
    b.ne fail

    // sxtw scaled half: LDRSH w0, [x20+4, w2, sxtw #1] with w2=-1 -> +2.
    add x3, x20, #4
    mov w2, #-1
    ldrsh w0, [x3, w2, sxtw #1]
    mov w1, #0xFFFF8001
    cmp w0, w1
    b.ne fail

    // lsl offset register form.
    mov x2, #0
    ldrsb x0, [x20, x2, lsl #0]
    mov x1, #-128
    cmp x0, x1
    b.ne fail

    // Pre/post/unscaled W destination sign extension (byteMemIndexed).
    mov x3, x20
    ldrsb w0, [x3], #1
    mov w1, #0xFFFFFF80
    cmp w0, w1
    b.ne fail
    add x4, x20, #1
    cmp x3, x4
    b.ne fail
    mov x3, x20
    ldrsb w0, [x3, #1]!
    cmp w0, #127
    b.ne fail
    cmp x3, x4
    b.ne fail
    add x3, x20, #1
    ldursb w0, [x3, #-1]
    mov w1, #0xFFFFFF80
    cmp w0, w1
    b.ne fail
    mov x3, x20
    ldursb w0, [x3]
    mov w1, #0xFFFFFF80
    cmp w0, w1
    b.ne fail

    add sp, sp, #64
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #1
    mov x8, #94
    svc #0
