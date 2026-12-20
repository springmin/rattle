// SPDX-License-Identifier: Apache-2.0
// Exercises SA_NODEFER, SA_RESETHAND and default self-blocking signal actions.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    sub sp, sp, #160

    // SIGUSR1 (10): SA_NODEFER = 0x40000000.
    ADDR x1, handler_nodefer
    str x1, [sp, #0]
    movz x2, #0x4000, lsl #16
    str x2, [sp, #8]
    str xzr, [sp, #16]
    str xzr, [sp, #24]
    mov x0, #10
    mov x1, sp
    mov x2, #0
    mov x3, #8
    mov x8, #134
    svc #0
    cbnz x0, fail

    // SIGUSR2 (12): SA_RESETHAND = 0x80000000.
    ADDR x1, handler_reset
    str x1, [sp, #32]
    movz x2, #0x8000, lsl #16
    str x2, [sp, #40]
    str xzr, [sp, #48]
    str xzr, [sp, #56]
    mov x0, #12
    add x1, sp, #32
    mov x2, #0
    mov x3, #8
    mov x8, #134
    svc #0
    cbnz x0, fail

    // SIGALRM (14): normal action (self signal must be blocked in handler).
    ADDR x1, handler_normal
    str x1, [sp, #64]
    str xzr, [sp, #72]
    str xzr, [sp, #80]
    str xzr, [sp, #88]
    mov x0, #14
    add x1, sp, #64
    mov x2, #0
    mov x3, #8
    mov x8, #134
    svc #0
    cbnz x0, fail

    // SA_NODEFER: handler sees its own signal unblocked.
    mov x0, #1
    mov x1, #10
    mov x8, #129
    svc #0
    cbnz x0, fail
    ADDR x1, nodefer_mask
    ldr x2, [x1]
    cbnz x2, fail
    ADDR x1, nodefer_count
    ldr x2, [x1]
    cmp x2, #1
    b.ne fail

    // SA_RESETHAND: action resets to SIG_DFL after first delivery.
    mov x0, #1
    mov x1, #12
    mov x8, #129
    svc #0
    cbnz x0, fail
    ADDR x1, reset_count
    ldr x2, [x1]
    cmp x2, #1
    b.ne fail
    mov x0, #12
    mov x1, #0
    add x2, sp, #96
    mov x3, #8
    mov x8, #134
    svc #0
    cbnz x0, fail
    ldr x2, [sp, #96]
    cbnz x2, fail          // handler == SIG_DFL after SA_RESETHAND

    // Normal handler: signal bit must be blocked during handler execution.
    mov x0, #1
    mov x1, #14
    mov x8, #129
    svc #0
    cbnz x0, fail
    ADDR x1, normal_mask
    ldr x2, [x1]
    mov x3, #1
    lsl x3, x3, #14
    cmp x2, x3
    b.ne fail
    ADDR x1, normal_count
    ldr x2, [x1]
    cmp x2, #1
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0

handler_nodefer:
    ADDR x9, nodefer_count
    ldr x2, [x9]
    add x2, x2, #1
    str x2, [x9]
    mov x0, #0             // SIG_BLOCK
    mov x1, #0             // query current mask
    ADDR x2, nodefer_mask
    mov x3, #8
    mov x8, #135
    svc #0
    ret

handler_reset:
    ADDR x9, reset_count
    ldr x2, [x9]
    add x2, x2, #1
    str x2, [x9]
    ret

handler_normal:
    ADDR x9, normal_count
    ldr x2, [x9]
    add x2, x2, #1
    str x2, [x9]
    mov x0, #0
    mov x1, #0
    ADDR x2, normal_mask
    mov x3, #8
    mov x8, #135
    svc #0
    ret

fail:
    mov x0, #52
    mov x8, #94
    svc #0

.section .data
.balign 8
nodefer_count:
    .quad 0
nodefer_mask:
    .quad 0
reset_count:
    .quad 0
normal_count:
    .quad 0
normal_mask:
    .quad 0
