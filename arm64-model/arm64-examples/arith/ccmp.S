// SPDX-License-Identifier: Apache-2.0
// Exercises CCMP/CCMN (X/W, register/immediate, true/false condition paths).
// Collect CSET results before CMP because CMP overwrites the flags under test.
.global _start
.text
_start:
    // False condition: flags taken from nzcv immediate 0b1010 (N=1,Z=0,C=1,V=0).
    mov x0, #1
    cmp x0, #1
    ccmp x0, x0, #10, ne
    cset x1, mi
    cset x2, cs
    cset x3, eq
    cset x4, vs
    cset x5, pl
    cset x6, cc
    cset x7, ne
    cset x8, vc
    cmp x1, #1
    b.ne fail
    cmp x2, #1
    b.ne fail
    cbnz x3, fail
    cbnz x4, fail
    cbnz x5, fail
    cbnz x6, fail
    cmp x7, #1
    b.ne fail
    cmp x8, #1
    b.ne fail

    // 64-bit CCMP true path: 5 - 5 sets Z=1, C=1.
    mov x2, #5
    mov x3, #5
    cmp x2, x3
    ccmp x2, x3, #0, eq
    cset x1, eq
    cset x4, cs
    cset x5, ge
    cset x6, le
    cmp x1, #1
    b.ne fail
    cmp x4, #1
    b.ne fail
    cmp x5, #1
    b.ne fail
    cmp x6, #1
    b.ne fail

    // 64-bit CCMP true path: 5 - 7 gives N=1, Z=0, C=0, V=0.
    cmp x2, x3
    ccmp x2, #7, #0, eq
    cset x1, lt
    cset x4, le
    cset x5, mi
    cset x6, cs
    cmp x1, #1
    b.ne fail
    cmp x4, #1
    b.ne fail
    cmp x5, #1
    b.ne fail
    cbnz x6, fail

    // 64-bit CCMN true path: -1 + 1 = 0 sets Z=1, C=1.
    movn x7, #0
    mov x8, #1
    cmp x7, x7
    ccmn x7, x8, #0, eq
    cset x1, eq
    cset x4, cs
    cset x5, le
    cmp x1, #1
    b.ne fail
    cmp x4, #1
    b.ne fail
    cmp x5, #1
    b.ne fail

    // 64-bit CCMN immediate: -1 + 1 = 0.
    cmp x7, x7
    ccmn x7, #1, #0, eq
    cset x1, eq
    cset x2, cs
    cmp x1, #1
    b.ne fail
    cmp x2, #1
    b.ne fail

    // 32-bit W CCMN register: 0xFFFFFFFF + 1 = 0 with C=1, Z=1.
    movn w9, #0
    mov w10, #1
    cmp w9, w9
    ccmn w9, w10, #0, eq
    cset x1, eq
    cset x2, cs
    cmp x1, #1
    b.ne fail
    cmp x2, #1
    b.ne fail

    // 32-bit W CCMP register: 0xFFFFFFFF - 1 = 0xFFFFFFFE, N=1, C=1.
    cmp w9, w9
    ccmp w9, w10, #0, eq
    cset x1, mi
    cset x2, cs
    cset x3, eq
    cmp x1, #1
    b.ne fail
    cmp x2, #1
    b.ne fail
    cbnz x3, fail

    // 32-bit W CCMP immediate: 4 - 9 = -5, N=1, C=0, V=0.
    mov w11, #4
    cmp w11, #4
    ccmp w11, #9, #0, eq
    cset x1, lt
    cset x2, le
    cset x3, mi
    cset x4, cs
    cmp x1, #1
    b.ne fail
    cmp x2, #1
    b.ne fail
    cmp x3, #1
    b.ne fail
    cbnz x4, fail

    // False condition on W CCMP, nzcv=0b0101 (N=0,Z=1,C=0,V=1).
    cmp w11, #4
    ccmp w11, #4, #5, ne
    cset x1, eq
    cset x2, vs
    cset x3, cs
    cset x4, mi
    cmp x1, #1
    b.ne fail
    cmp x2, #1
    b.ne fail
    cbnz x3, fail
    cbnz x4, fail

    // Stack pointer is preserved by flag-setting ADDS/SUBS with XZR destination.
    mov x9, sp
    sub sp, sp, #16
    adds xzr, x9, #1
    subs xzr, x9, x9
    cmp x9, x9
    add sp, sp, #16
    mov x5, sp
    cmp x5, x9
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #33
    mov x8, #94
    svc #0
