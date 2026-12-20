// SPDX-License-Identifier: Apache-2.0
// Exercises ADD/SUB (extended register) X/W, SP operands, flags and extensions.
.global _start
.text
_start:
    sub sp, sp, #64
    mov x12, sp

    // SP as Rn and destination.
    mov x1, #16
    add x0, sp, x1
    sub x0, x0, x12
    cmp x0, #16
    b.ne fail
    mov x9, sp
    add sp, sp, x1
    sub sp, sp, x1
    mov x3, sp
    cmp x3, x12
    b.ne fail
    cmp sp, x9
    b.ne fail
    // CMP SP with shifted extended-register operand must leave SP unchanged.
    cmp sp, x9, lsl #3
    mov x3, sp
    cmp x3, x12
    b.ne fail

    // Zero extensions: base x1=0x100, x2=0x1FF.
    movz x1, #0x100
    movz x2, #0x1FF
    add x0, x1, w2, uxtb #1        // (0xFF << 1) + 0x100 = 766
    cmp x0, #766
    b.ne fail
    add x0, x1, w2, uxth #2        // (0x1FF << 2) + 0x100 = 2300
    movz x3, #2300
    cmp x0, x3
    b.ne fail
    add x0, x1, w2, uxtw #3        // (0x1FF << 3) + 0x100 = 4344
    movz x3, #4344
    cmp x0, x3
    b.ne fail
    add x0, x1, x2, uxtx #4        // (0x1FF << 4) + 0x100 = 8432
    movz x3, #8432
    cmp x0, x3
    b.ne fail

    // Sign extensions with x2=-2 (low byte 0xFE).
    movn x2, #1
    add x0, x1, w2, sxtb #1        // (-2 << 1) + 0x100 = 252
    cmp x0, #252
    b.ne fail
    add x0, x1, w2, sxth #2        // (-2 << 2) + 0x100 = 248
    cmp x0, #248
    b.ne fail
    add x0, x1, w2, sxtw #3        // (-2 << 3) + 0x100 = 240
    cmp x0, #240
    b.ne fail
    add x0, x1, x2, sxtx #4        // (-2 << 4) + 0x100 = 224
    cmp x0, #224
    b.ne fail

    // Unsigned vs signed narrow extension of 0x80.
    movz x2, #0x180
    add x0, x1, w2, uxtb          // 0x80 + 0x100 = 384
    cmp x0, #384
    b.ne fail
    add x0, x1, w2, sxtb          // -128 + 0x100 = 128
    cmp x0, #128
    b.ne fail

    // W-form extended register.
    movz x1, #0x100
    movz x2, #0x1FF
    add w0, w1, w2, uxtb #1        // 766
    cmp w0, #766
    b.ne fail
    movn x2, #1
    add w0, w1, w2, sxtb #1        // 252
    cmp w0, #252
    b.ne fail
    subs w0, w1, w2, sxtb #1       // 0x100 - 0xFFFFFFFC = 260 with borrow, C=0
    cset x4, cc
    cset x5, ne
    cset x6, cs
    cmp w0, #260
    b.ne fail
    cmp x4, #1
    b.ne fail
    cmp x5, #1
    b.ne fail
    cbnz x6, fail

    // Positive W subtraction sets C=1 (no borrow).
    mov w2, #4
    subs w0, w1, w2, uxtb
    cset x4, cs
    cmp w0, #252
    b.ne fail
    cmp x4, #1
    b.ne fail

    // CMP W with extended-register operand: 256 - 0xFFFFFFF0 = 272, C=0.
    movn x2, #1
    cmp w1, w2, sxtw #3
    cset x4, gt
    cset x5, cc
    cset x6, cs
    cmp x4, #1
    b.ne fail
    cmp x5, #1
    b.ne fail
    cbnz x6, fail

    // 64-bit flag-setting subtract via extended register: 256 - (-4) = 260, C=0.
    subs x0, x1, w2, sxtb #1
    cset x4, cc
    cset x5, cs
    cmp x0, #260
    b.ne fail
    cmp x4, #1
    b.ne fail
    cbnz x5, fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #34
    mov x8, #94
    svc #0
