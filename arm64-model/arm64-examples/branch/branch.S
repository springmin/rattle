// SPDX-License-Identifier: Apache-2.0
// Exercises CSEL/CSET, ADDS/SUBS, MOVN, BLR/BR, byte/halfword access and LDUR/STUR.
.global _start
.text
_start:
    mov x0, #5
    cmp x0, #5
    csel x1, x0, xzr, eq        // x1 = 5
    cset x2, ne                 // x2 = 0
    add x3, x1, x2              // x3 = 5
    subs x4, x3, #5
    b.ne fail

    movn x5, #0                 // x5 = ~0
    adds x6, x5, #1             // x6 = 0, Z=1
    b.ne fail

    sub sp, sp, #16
    mov x7, #0xAB
    strb w7, [sp, #0]
    ldrb w8, [sp, #0]
    subs x9, x8, #0xAB
    b.ne fail

    movz x7, #0x1234
    strh w7, [sp, #2]
    ldrh w8, [sp, #2]
    movz x9, #0x1234
    subs x9, x8, x9
    b.ne fail

    mov x10, #77
    add x11, sp, #16
    stur x10, [x11, #-8]
    ldur x12, [x11, #-8]
    subs x12, x12, x10
    b.ne fail
    add sp, sp, #16

    adr x13, fn
    mov x0, #40
    blr x13
    subs x0, x0, #42
    b.ne fail

    mov x0, #0
    mov x8, #93
    svc #0
fn:
    add x0, x0, #2
    ret
fail:
    mov x0, #3
    mov x8, #93
    svc #0
