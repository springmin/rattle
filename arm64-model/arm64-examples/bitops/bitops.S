// SPDX-License-Identifier: Apache-2.0
// Exercises UBFM/SBFM shifts, logical immediates, variable shifts, DIV, CLZ/REV/RBIT.
.global _start
.text
_start:
    movz x1, #0x1234
    lsl x2, x1, #4
    lsr x3, x2, #4
    cmp x3, x1
    b.ne fail

    movn x4, #15              // -16
    asr x5, x4, #2            // -4
    add x5, x5, #4
    cbnz x5, fail

    ubfx x6, x1, #4, #8       // 0x23
    subs x7, x6, #0x23
    b.ne fail

    movz x6, #0x80
    sbfx x7, x6, #0, #8       // -128
    add x7, x7, #128
    cbnz x7, fail

    and x8, x1, #0xff         // 0x34
    subs x9, x8, #0x34
    b.ne fail
    orr x10, x8, #0xff00
    movz x11, #0xff34
    subs x12, x10, x11
    b.ne fail
    eor x13, x10, #0xff00
    subs x14, x13, #0x34
    b.ne fail
    ands x15, x13, #0xf0
    subs x16, x15, #0x30
    b.ne fail
    tst x1, #0x100
    b.ne fail

    movz x17, #1
    movz x18, #4
    lslv x19, x17, x18        // 16
    subs x20, x19, #16
    b.ne fail
    lsrv x21, x19, x18        // 1
    subs x22, x21, #1
    b.ne fail
    movz x18, #1
    lslv x19, x17, x18        // 2
    rorv x20, x19, x18        // 1
    subs x21, x20, #1
    b.ne fail

    movz x1, #20
    movz x2, #3
    udiv x3, x1, x2           // 6
    subs x4, x3, #6
    b.ne fail
    movn x5, #19              // -20
    sdiv x6, x5, x2           // -6
    movn x7, #5               // -6
    subs x8, x6, x7
    b.ne fail
    movz x2, #0
    udiv x3, x1, x2           // 0
    cbnz x3, fail

    movz x1, #1
    clz x2, x1                // 63
    subs x3, x2, #63
    b.ne fail
    rbit x4, x1               // bit 63
    lsr x5, x4, #63
    subs x5, x5, #1
    b.ne fail
    movz x6, #0x1234
    rev16 x7, x6
    movz x8, #0x3412
    subs x9, x7, x8
    b.ne fail
    rev32 x10, x6             // 0x34120000
    movz x11, #0x3412
    movz x12, #16
    lslv x11, x11, x12
    subs x13, x10, x11
    b.ne fail
    rev x14, x6               // 0x3412000000000000
    lsr x15, x14, #48
    movz x17, #0x3412
    subs x16, x15, x17
    b.ne fail

    // 32-bit W forms of variable shifts and division.
    movz x1, #1
    movk x1, #0x8000, lsl #16   // low32 = 0x80000001
    movk x1, #0x1234, lsl #32   // upper bits must be ignored
    movz x2, #33                // shift amount 1 modulo 32
    lsl w19, w1, w2
    subs x20, x19, #2
    b.ne fail
    lsr w19, w1, w2
    movz x20, #0x4000
    lsl x20, x20, #16           // 0x40000000
    subs x21, x19, x20
    b.ne fail
    asr w19, w1, w2
    movz x20, #0xC000
    lsl x20, x20, #16           // 0xC0000000 zero-extended
    subs x21, x19, x20
    b.ne fail
    ror w19, w1, w2
    subs x21, x19, x20
    b.ne fail
    movz x2, #32                // shift by 0 modulo 32
    lsr w19, w1, w2
    movz x20, #1
    movk x20, #0x8000, lsl #16
    subs x21, x19, x20
    b.ne fail

    movz x1, #100
    movz x2, #7
    udiv w19, w1, w2            // 14
    subs x20, x19, #14
    b.ne fail
    sub w1, wzr, w1             // low32 = -100, zero-extended
    sdiv w19, w1, w2            // -14
    movz x20, #0xfff2
    movk x20, #0xffff, lsl #16
    subs x21, x19, x20
    b.ne fail
    movz x1, #0x8000
    lsl x1, x1, #16             // 0x80000000
    movn x2, #0                 // -1
    sdiv w19, w1, w2            // INT32_MIN / -1 = INT32_MIN
    subs x20, x19, x1
    b.ne fail
    movz x2, #0
    udiv w19, w1, w2
    cbnz x19, fail
    sdiv w19, w1, w2
    cbnz x19, fail

    mov x0, #0
    mov x8, #93
    svc #0
fail:
    mov x0, #4
    mov x8, #93
    svc #0
