// SPDX-License-Identifier: Apache-2.0
// Exercises LDAR/STLR, LDXR/STXR, LDADD and CAS.
.global _start
.text
_start:
    sub sp, sp, #16
    movz x0, #5
    str x0, [sp]
    ldar x1, [sp]
    cmp x1, #5
    b.ne fail
    movz x0, #7
    stlr x0, [sp]
    ldar x1, [sp]
    cmp x1, #7
    b.ne fail

    ldxr x2, [sp]
    movz x3, #9
    stxr w4, x3, [sp]
    cbnz w4, fail
    ldar x5, [sp]
    cmp x5, #9
    b.ne fail

    // Store-exclusive without prior load-exclusive fails and leaves memory unchanged.
    movz x3, #11
    stxr w4, x3, [sp]
    cmp w4, #1
    b.ne fail
    ldar x5, [sp]
    cmp x5, #9
    b.ne fail

    // LDADD: old=9 loaded to x7, memory becomes 12
    movz x6, #3
    ldadd x6, x7, [sp]
    cmp x7, #9
    b.ne fail
    ldar x5, [sp]
    cmp x5, #12
    b.ne fail

    // CAS success: compare 12, store 20, old value written to x6
    movz x6, #12
    movz x7, #20
    cas x6, x7, [sp]
    cmp x6, #12
    b.ne fail
    ldar x5, [sp]
    cmp x5, #20
    b.ne fail

    // CAS failure: compare 99, memory stays 20, old value written to x6
    movz x6, #99
    movz x7, #30
    cas x6, x7, [sp]
    cmp x6, #20
    b.ne fail
    ldar x5, [sp]
    cmp x5, #20
    b.ne fail

    add sp, sp, #16
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #18
    mov x8, #94
    svc #0
