// SPDX-License-Identifier: Apache-2.0
// Exercises byte/half exclusive and acquire/release load-store instructions.
.global _start
.text
.macro SET_X reg, lo, hi, hi2, hi3
    movz \reg, #\lo
    movk \reg, #\hi, lsl #16
    movk \reg, #\hi2, lsl #32
    movk \reg, #\hi3, lsl #48
.endm
_start:
    sub sp, sp, #64
    mov x3, sp

    // LDXRB/STXRB success and failure after CLREX.
    mov w1, #0xAB
    strb w1, [x3]
    ldxrb w4, [x3]
    cmp w4, #0xAB
    b.ne fail
    mov w2, #0xCD
    stxrb w5, w2, [x3]
    cbnz w5, fail
    ldrb w4, [x3]
    cmp w4, #0xCD
    b.ne fail
    ldxrb w4, [x3]
    clrex
    mov w2, #0x11
    stxrb w5, w2, [x3]
    cmp w5, #1
    b.ne fail
    ldrb w4, [x3]
    cmp w4, #0xCD
    b.ne fail

    // LDAXRB/STLXRB.
    ldaxrb w4, [x3]
    mov w2, #0x34
    stlxrb w5, w2, [x3]
    cbnz w5, fail
    ldrb w4, [x3]
    cmp w4, #0x34
    b.ne fail

    // LDXRH/STXRH success and LDAXRH/STLXRH failure/success.
    movz w1, #0x1234
    strh w1, [x3]
    ldxrh w4, [x3]
    movz w6, #0x1234
    cmp w4, w6
    b.ne fail
    movz w2, #0x5678
    stxrh w5, w2, [x3]
    cbnz w5, fail
    ldrh w4, [x3]
    cmp w4, w2
    b.ne fail
    ldaxrh w4, [x3]
    clrex
    stlxrh w5, w2, [x3]
    cmp w5, #1
    b.ne fail
    ldrh w4, [x3]
    cmp w4, w2
    b.ne fail
    ldaxrh w4, [x3]
    movz w2, #0x9ABC
    stlxrh w5, w2, [x3]
    cbnz w5, fail
    ldrh w4, [x3]
    cmp w4, w2
    b.ne fail

    // LDAXR/STLXR word form.
    mov w1, #100
    str w1, [x3]
    ldaxr w4, [x3]
    cmp w4, #100
    b.ne fail
    mov w2, #200
    stlxr w5, w2, [x3]
    cbnz w5, fail
    ldr w4, [x3]
    cmp w4, #200
    b.ne fail

    // LDAXR/STLXR doubleword form.
    SET_X x1, 0x1122, 0x3344, 0x5566, 0x7788
    str x1, [x3]
    ldaxr x4, [x3]
    cmp x4, x1
    b.ne fail
    SET_X x2, 0x99AA, 0xBBCC, 0xDDEE, 0xFF00
    stlxr w5, x2, [x3]
    cbnz w5, fail
    ldr x4, [x3]
    cmp x4, x2
    b.ne fail

    // LDARB/STLRB and LDARH/STLRH.
    mov w2, #0x77
    stlrb w2, [x3]
    ldarb w4, [x3]
    cmp w4, #0x77
    b.ne fail
    movz w2, #0x8899
    stlrh w2, [x3]
    ldarh w4, [x3]
    cmp w4, w2
    b.ne fail

    add sp, sp, #64
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #43
    mov x8, #94
    svc #0
