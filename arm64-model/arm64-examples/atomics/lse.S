// SPDX-License-Identifier: Apache-2.0
// Exercises LSE atomic memory operations: SWP/LDADD/LDCLR/LDEOR/LDSET/LDSMAX/LDSMIN/LDUMAX/LDUMIN,
// byte/half/word/dword sizes, acquire/release and CAS variants.
.global _start
.text
.macro EXPECT_X reg, lo, hi, hi2, hi3
    movz x6, #\lo
    movk x6, #\hi, lsl #16
    movk x6, #\hi2, lsl #32
    movk x6, #\hi3, lsl #48
    cmp \reg, x6
    b.ne fail
.endm
.macro EXPECT_W reg, lo, hi
    movz w6, #\lo
    movk w6, #\hi, lsl #16
    cmp \reg, w6
    b.ne fail
.endm
.macro SET_W reg, lo, hi
    movz \reg, #\lo
    movk \reg, #\hi, lsl #16
.endm
.macro SET_X reg, lo, hi, hi2, hi3
    movz \reg, #\lo
    movk \reg, #\hi, lsl #16
    movk \reg, #\hi2, lsl #32
    movk \reg, #\hi3, lsl #48
.endm
_start:
    sub sp, sp, #64
    mov x3, sp

    // SWP byte/half/word/dword
    mov w1, #0x11
    strb w1, [x3]
    mov w2, #0x22
    swpb w2, w4, [x3]
    cmp w4, #0x11
    b.ne fail
    ldrb w5, [x3]
    cmp w5, #0x22
    b.ne fail

    movz w1, #0x1122
    strh w1, [x3]
    movz w2, #0x3344
    swph w2, w4, [x3]
    movz w6, #0x1122
    cmp w4, w6
    b.ne fail
    ldrh w5, [x3]
    movz w6, #0x3344
    cmp w5, w6
    b.ne fail

    SET_W w1, 0x5678, 0x1234
    str w1, [x3]
    SET_W w2, 0xDEF0, 0x9ABC
    swp w2, w4, [x3]
    EXPECT_W w4, 0x5678, 0x1234
    ldr w5, [x3]
    EXPECT_W w5, 0xDEF0, 0x9ABC

    SET_X x1, 0x7788, 0x5566, 0x3344, 0x1122
    str x1, [x3]
    SET_X x2, 0x0011, 0xEEFF, 0xCCDD, 0xAABB
    swp x2, x4, [x3]
    EXPECT_X x4, 0x7788, 0x5566, 0x3344, 0x1122
    ldr x5, [x3]
    EXPECT_X x5, 0x0011, 0xEEFF, 0xCCDD, 0xAABB

    // LDADD byte/half/word/dword with wrap
    mov w1, #200
    strb w1, [x3]
    mov w2, #100
    ldaddb w2, w4, [x3]
    cmp w4, #200
    b.ne fail
    ldrb w5, [x3]
    cmp w5, #44
    b.ne fail

    movz w1, #0xFFF0
    strh w1, [x3]
    mov w2, #32
    ldaddh w2, w4, [x3]
    movz w6, #0xFFF0
    cmp w4, w6
    b.ne fail
    ldrh w5, [x3]
    cmp w5, #0x10
    b.ne fail

    SET_W w1, 0xFFF0, 0xFFFF
    str w1, [x3]
    mov w2, #32
    ldadd w2, w4, [x3]
    EXPECT_W w4, 0xFFF0, 0xFFFF
    ldr w5, [x3]
    cmp w5, #0x10
    b.ne fail

    SET_X x1, 0xFFF0, 0xFFFF, 0xFFFF, 0xFFFF
    str x1, [x3]
    mov x2, #32
    ldadd x2, x4, [x3]
    EXPECT_X x4, 0xFFF0, 0xFFFF, 0xFFFF, 0xFFFF
    ldr x5, [x3]
    cmp x5, #0x10
    b.ne fail

    // STADD alias (discard old value)
    mov x1, #100
    str x1, [x3]
    mov x2, #23
    stadd x2, [x3]
    ldr x5, [x3]
    cmp x5, #123
    b.ne fail

    // LDCLR / LDEOR / LDSET
    mov w1, #0xFF
    strb w1, [x3]
    mov w2, #0x0F
    ldclrb w2, w4, [x3]
    cmp w4, #0xFF
    b.ne fail
    ldrb w5, [x3]
    cmp w5, #0xF0
    b.ne fail

    SET_W w1, 0xAAAA, 0xAAAA
    str w1, [x3]
    SET_W w2, 0x0F0F, 0x0F0F
    ldeor w2, w4, [x3]
    EXPECT_W w4, 0xAAAA, 0xAAAA
    ldr w5, [x3]
    EXPECT_W w5, 0xA5A5, 0xA5A5

    movz w1, #0x8000
    strh w1, [x3]
    movz w2, #0x00FF
    ldseth w2, w4, [x3]
    cmp w4, #0x8000
    b.ne fail
    ldrh w5, [x3]
    movz w6, #0x80FF
    cmp w5, w6
    b.ne fail

    // Signed/unsigned max/min (byte/half/word/dword)
    mov w1, #-5
    strb w1, [x3]
    mov w2, #3
    ldsmaxb w2, w4, [x3]
    mov w6, #-5
    uxtb w6, w6
    cmp w4, w6
    b.ne fail
    ldrb w5, [x3]
    cmp w5, #3
    b.ne fail

    mov w1, #5
    strb w1, [x3]
    mov w2, #-2
    ldsmaxb w2, w4, [x3]
    cmp w4, #5
    b.ne fail
    ldrb w5, [x3]
    cmp w5, #5
    b.ne fail

    mov w1, #5
    strh w1, [x3]
    mov w2, #-2
    ldsminh w2, w4, [x3]
    cmp w4, #5
    b.ne fail
    ldrh w5, [x3]
    mov w6, #-2
    uxth w6, w6
    cmp w5, w6
    b.ne fail

    mov w1, #5
    strb w1, [x3]
    mov w2, #200
    ldumaxb w2, w4, [x3]
    cmp w4, #5
    b.ne fail
    ldrb w5, [x3]
    cmp w5, #200
    b.ne fail

    movz w1, #0x1000
    strh w1, [x3]
    movz w2, #0x00FF
    lduminh w2, w4, [x3]
    movz w6, #0x1000
    cmp w4, w6
    b.ne fail
    ldrh w5, [x3]
    cmp w5, #0x00FF
    b.ne fail

    SET_W w1, 0x0000, 0x8000
    str w1, [x3]
    SET_W w2, 0xFFFF, 0x7FFF
    ldumin w2, w4, [x3]
    EXPECT_W w4, 0x0000, 0x8000
    ldr w5, [x3]
    EXPECT_W w5, 0xFFFF, 0x7FFF

    mov x1, #-5
    str x1, [x3]
    mov x2, #3
    ldsmax x2, x4, [x3]
    EXPECT_X x4, 0xFFFB, 0xFFFF, 0xFFFF, 0xFFFF
    ldr x5, [x3]
    cmp x5, #3
    b.ne fail

    // Acquire/release forms
    mov x1, #10
    str x1, [x3]
    mov x2, #5
    ldaddal x2, x4, [x3]
    cmp x4, #10
    b.ne fail
    ldr x5, [x3]
    cmp x5, #15
    b.ne fail

    mov w1, #0x55
    strb w1, [x3]
    mov w2, #0xAA
    swpal w2, w4, [x3]
    cmp w4, #0x55
    b.ne fail
    ldrb w5, [x3]
    cmp w5, #0xAA
    b.ne fail

    SET_W w1, 0x0F0F, 0x0F0F
    str w1, [x3]
    mov w2, #0x00FF
    ldsetl w2, w4, [x3]
    EXPECT_W w4, 0x0F0F, 0x0F0F
    ldr w5, [x3]
    EXPECT_W w5, 0x0FFF, 0x0F0F

    SET_W w1, 0x00FF, 0x0000
    str w1, [x3]
    mov w2, #0x000F
    ldclra w2, w4, [x3]
    cmp w4, #0x00FF
    b.ne fail
    ldr w5, [x3]
    cmp w5, #0x00F0
    b.ne fail

    // CAS byte/half/ordered
    mov w1, #0x11
    strb w1, [x3]
    mov w7, #0x22
    mov w8, #0x11
    casb w8, w7, [x3]
    cmp w8, #0x11
    b.ne fail
    ldrb w5, [x3]
    cmp w5, #0x22
    b.ne fail

    mov w1, #0x33
    strb w1, [x3]
    mov w7, #0x44
    mov w8, #0x11
    casb w8, w7, [x3]
    cmp w8, #0x33
    b.ne fail
    ldrb w5, [x3]
    cmp w5, #0x33
    b.ne fail

    movz w1, #0x1234
    strh w1, [x3]
    movz w7, #0x5678
    movz w8, #0x1234
    cash w8, w7, [x3]
    movz w6, #0x1234
    cmp w8, w6
    b.ne fail
    ldrh w5, [x3]
    movz w6, #0x5678
    cmp w5, w6
    b.ne fail

    SET_X x1, 0x7788, 0x5566, 0x3344, 0x1122
    str x1, [x3]
    SET_X x7, 0x0011, 0xEEFF, 0xCCDD, 0xAABB
    SET_X x8, 0x7788, 0x5566, 0x3344, 0x1122
    casal x8, x7, [x3]
    EXPECT_X x8, 0x7788, 0x5566, 0x3344, 0x1122
    ldr x5, [x3]
    EXPECT_X x5, 0x0011, 0xEEFF, 0xCCDD, 0xAABB

    add sp, sp, #64
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #40
    mov x8, #94
    svc #0
