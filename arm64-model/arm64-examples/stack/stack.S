// SPDX-License-Identifier: Apache-2.0
// Exercises STP/LDP pre/post-index writeback, BL/RET and the stack.
.global _start
.text
sum_to:
    stp x29, x30, [sp, #-16]!
    mov x2, x0
    mov x0, #0
L:
    add x0, x0, x2
    sub x2, x2, #1
    cbnz x2, L
    ldp x29, x30, [sp], #16
    ret
_start:
    mov x0, #5
    bl sum_to
    sub x0, x0, #15
    mov x8, #93
    svc #0
