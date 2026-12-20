// SPDX-License-Identifier: Apache-2.0
// Exercises process-directed kill thread selection and tkill(2) thread-directed delivery.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    sub sp, sp, #128
    // Install SIGUSR1 (10) handler.
    ADDR x1, handler1
    str x1, [sp, #0]
    str xzr, [sp, #8]
    str xzr, [sp, #16]
    str xzr, [sp, #24]
    mov x0, #10
    mov x1, sp
    mov x2, #0
    mov x3, #8
    mov x8, #134
    svc #0
    cbnz x0, fail
    // Install SIGUSR2 (12) handler.
    ADDR x1, handler2
    str x1, [sp, #32]
    str xzr, [sp, #40]
    str xzr, [sp, #48]
    str xzr, [sp, #56]
    mov x0, #12
    add x1, sp, #32
    mov x2, #0
    mov x3, #8
    mov x8, #134
    svc #0
    cbnz x0, fail

    // Create child thread.
    ADDR x1, child_stack
    add x1, x1, #4096
    movz x0, #0x0F00
    movk x0, #0x31, lsl #16
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x8, #220
    svc #0
    cbz x0, child_start

    // Wait for child to progress through stages 1 and 2.
    ADDR x10, stage
wait1:
    ldr w1, [x10]
    cbz w1, wait1
wait2:
    ldr w1, [x10]
    cmp w1, #2
    b.ne wait2

    ADDR x9, count1
    ldr w1, [x9]
    cmp w1, #1
    b.ne fail
    ADDR x9, count2
    ldr w1, [x9]
    cmp w1, #1
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0

child_start:
    sub sp, sp, #32
    // Block SIGUSR1 in child (bit 10 = 1024) so process-directed kill must select parent.
    mov x1, #1024
    str x1, [sp]
    mov x0, #0
    mov x1, sp
    mov x2, #0
    mov x3, #8
    mov x8, #135
    svc #0
    cbnz x0, fail

    ADDR x10, stage
    mov w1, #1
    str w1, [x10]

    // Process-directed kill(1, SIGUSR1): parent is unblocked and must run handler1.
    mov x0, #1
    mov x1, #10
    mov x8, #129
    svc #0
    cbnz x0, fail
    mov x12, #64
delay1:
    subs x12, x12, #1
    b.ne delay1

    // Thread-directed tkill(parent_tid=1, SIGUSR2).
    mov x0, #1
    mov x1, #12
    mov x8, #130
    svc #0
    cbnz x0, fail
    mov x12, #64
delay2:
    subs x12, x12, #1
    b.ne delay2

    mov w1, #2
    str w1, [x10]
    mov x0, #0
    mov x8, #93
    svc #0

handler1:
    ADDR x9, count1
    ldr w10, [x9]
    add w10, w10, #1
    str w10, [x9]
    ret
handler2:
    ADDR x9, count2
    ldr w10, [x9]
    add w10, w10, #1
    str w10, [x9]
    ret
fail:
    mov x0, #57
    mov x8, #94
    svc #0
.section .data
.balign 8
stage: .word 0
count1: .word 0
count2: .word 0
.balign 16
child_stack:
    .space 4096
