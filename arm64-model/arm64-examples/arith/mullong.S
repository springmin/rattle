// SPDX-License-Identifier: Apache-2.0
// Exercises SMADDL/SMSUBL/UMADDL/UMSUBL, SMULL/UMULL, LDPSW and barriers/hints/CLREX.
.global _start
.text
_start:
    sub sp, sp, #64
    mov x12, sp

    // SMADDL: 7 * (-3) + 100 = 79.
    mov w1, #7
    mov w2, #-3
    mov x3, #100
    smaddl x0, w1, w2, x3
    cmp x0, #79
    b.ne fail

    // SMSUBL: 100 - (7 * -3) = 121.
    smsubl x0, w1, w2, x3
    cmp x0, #121
    b.ne fail

    // SMULL alias (Ra=XZR): 7 * (-3) = -21.
    smull x0, w1, w2
    cmp x0, #-21
    b.ne fail

    // Signed 32x32 edge: 0x80000000 * -1 + 5 = 0x0000000080000005.
    mov w1, #0x80000000
    mov w2, #-1
    mov x3, #5
    smaddl x0, w1, w2, x3
    movz x4, #0x8000, lsl #16
    add x4, x4, #5
    cmp x0, x4
    b.ne fail

    // UMADDL: 0xFFFFFFFF * 0xFFFFFFFF + 5 = 0xFFFFFFFE00000006.
    mov w1, #-1
    mov w2, #-1
    mov x3, #5
    umaddl x0, w1, w2, x3
    movz x4, #0x0006
    movk x4, #0x0000, lsl #16
    movk x4, #0xFFFE, lsl #32
    movk x4, #0xFFFF, lsl #48
    cmp x0, x4
    b.ne fail

    // UMSUBL: 5 - 0xFFFFFFFE00000001 = 0x0000000200000004 (mod 2^64).
    umsubl x0, w1, w2, x3
    movz x4, #0x0004
    movk x4, #0x0000, lsl #16
    movk x4, #0x0002, lsl #32
    movk x4, #0x0000, lsl #48
    cmp x0, x4
    b.ne fail

    // UMULL alias: 0xFFFFFFFE * 3 = 0x2FFFFFFFA.
    mov w1, #-2
    mov w2, #3
    umull x0, w1, w2
    movz x4, #0xFFFA
    movk x4, #0xFFFF, lsl #16
    movk x4, #0x0002, lsl #32
    cmp x0, x4
    b.ne fail

    // LDPSW offset with sign extension.
    mov w1, #0x80000001
    str w1, [sp, #16]
    mov w2, #-2
    str w2, [sp, #20]
    add x3, sp, #16
    ldpsw x4, x5, [x3]
    movz x6, #0x0001
    movk x6, #0x8000, lsl #16
    movk x6, #0xFFFF, lsl #32
    movk x6, #0xFFFF, lsl #48
    cmp x4, x6
    b.ne fail
    cmp x5, #-2
    b.ne fail

    // LDPSW pre-index writeback: loads from sp+24, x3 becomes sp+24.
    mov w1, #7
    str w1, [sp, #24]
    mov w2, #-9
    str w2, [sp, #28]
    add x3, sp, #16
    ldpsw x4, x5, [x3, #8]!
    sub x6, x3, x12
    cmp x6, #24
    b.ne fail
    cmp x4, #7
    b.ne fail
    cmp x5, #-9
    b.ne fail

    // LDPSW post-index writeback: loads from sp+16, x3 becomes sp+24.
    add x3, sp, #16
    ldpsw x4, x5, [x3], #8
    sub x6, x3, x12
    cmp x6, #24
    b.ne fail
    movz x6, #0x0001
    movk x6, #0x8000, lsl #16
    movk x6, #0xFFFF, lsl #32
    movk x6, #0xFFFF, lsl #48
    cmp x4, x6
    b.ne fail
    cmp x5, #-2
    b.ne fail

    // 32-bit logical immediates (including MOV W bitmask immediate).
    movz w3, #0x5678
    movk w3, #0x1234, lsl #16
    and w2, w3, #0xff
    cmp w2, #0x78
    b.ne fail
    orr w2, w3, #0xff
    movz w4, #0x56ff
    movk w4, #0x1234, lsl #16
    cmp w2, w4
    b.ne fail
    eor w2, w3, #0xff
    movz w4, #0x5687
    movk w4, #0x1234, lsl #16
    cmp w2, w4
    b.ne fail
    orr w2, wzr, #0xff
    cmp w2, #0xff
    b.ne fail
    movz w3, #0x8000, lsl #16
    ands w2, w3, #0x80000000
    cset x4, mi
    cset x5, eq
    cset x6, cs
    movz x7, #0x8000, lsl #16
    cmp x2, x7
    b.ne fail
    cmp x4, #1
    b.ne fail
    cbnz x5, fail
    cbnz x6, fail
    movz w3, #0x1234
    ands w2, w3, #0x80000000
    cset x4, eq
    cset x5, mi
    cbnz x2, fail
    cmp x4, #1
    b.ne fail
    cbnz x5, fail

    // Barrier and hint instructions execute as no-ops in the sequential model.
    dmb ish
    dmb oshld
    dsb sy
    isb
    yield
    wfe
    wfi
    sev
    sevl

    // CLREX clears the exclusive monitor so STXR fails without writing memory.
    movz x2, #0x1234
    str x2, [sp, #32]
    add x3, sp, #32
    ldxr x4, [x3]
    clrex
    movz x5, #0x5678
    stxr w6, x5, [x3]
    cmp w6, #1
    b.ne fail
    ldr x7, [sp, #32]
    cmp x7, x2
    b.ne fail

    // A subsequent LDXR/STXR pair succeeds.
    ldxr x4, [x3]
    stxr w6, x5, [x3]
    cmp w6, #0
    b.ne fail
    ldr x7, [sp, #32]
    cmp x7, x5
    b.ne fail

    // Explicit CLREX #1 also clears the monitor.
    ldxr x4, [x3]
    clrex #1
    movz x5, #0x9ABC
    stxr w6, x5, [x3]
    cmp w6, #1
    b.ne fail
    ldr x7, [sp, #32]
    cmp x7, x4
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #35
    mov x8, #94
    svc #0
