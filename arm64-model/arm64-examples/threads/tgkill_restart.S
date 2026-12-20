// SPDX-License-Identifier: Apache-2.0
// Exercises thread-directed tgkill and SA_RESTART/EINTR behavior on blocked futex waits.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    sub sp, sp, #96

    // Install SIGUSR1 (10) handler with SA_RESTART.
    ADDR x1, handler1
    str x1, [sp, #0]
    movz x2, #0x1000, lsl #16   // SA_RESTART = 0x10000000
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

    // Install SIGUSR2 (12) handler without SA_RESTART.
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

    // Start child thread.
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

    // Parent subtest 1: SIGUSR2 without SA_RESTART interrupts futex wait with EINTR.
    ADDR x10, word1
    mov x0, x10
    mov x1, #128
    mov w2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #98
    ADDR x11, stage
    mov w12, #1
    str w12, [x11]
    svc #0
    cmn w0, #4
    b.ne fail
    ADDR x9, h2_count
    ldr w1, [x9]
    cmp w1, #1
    b.ne fail

    // Parent subtest 2: SIGUSR1 with SA_RESTART restarts futex wait; child then wakes it.
    ADDR x10, word2
    mov x0, x10
    mov x1, #128
    mov w2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #98
    ADDR x11, stage
    mov w12, #2
    str w12, [x11]
    svc #0
    cbnz x0, fail
    ADDR x9, word2
    ldr w1, [x9]
    cmp w1, #2
    b.ne fail
    ADDR x9, h1_count
    ldr w1, [x9]
    cmp w1, #1
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0

child_start:
    ADDR x11, stage
wait1:
    ldr w1, [x11]
    cmp w1, #1
    b.ne wait1
    mov x12, #200
delay1:
    subs x12, x12, #1
    b.ne delay1
    mov x0, #1
    mov x1, #1
    mov x2, #12
    mov x8, #131          // tgkill(1, 1, SIGUSR2)
    svc #0
    cbnz x0, fail
wait2:
    ldr w1, [x11]
    cmp w1, #2
    b.ne wait2
    mov x12, #200
delay2:
    subs x12, x12, #1
    b.ne delay2
    mov x0, #1
    mov x1, #1
    mov x2, #10
    mov x8, #131          // tgkill(1, 1, SIGUSR1)
    svc #0
    cbnz x0, fail
    mov x12, #400
delay3:
    subs x12, x12, #1
    b.ne delay3
    ADDR x10, word2
    mov w1, #2
    str w1, [x10]
    mov x0, x10
    mov x1, #129          // FUTEX_WAKE_PRIVATE
    mov w2, #1
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #98
    svc #0
    mov x0, #0
    mov x8, #93           // exit child thread
    svc #0

handler1:
    ADDR x9, h1_count
    ldr w10, [x9]
    add w10, w10, #1
    str w10, [x9]
    ret

handler2:
    ADDR x9, h2_count
    ldr w10, [x9]
    add w10, w10, #1
    str w10, [x9]
    ret

fail:
    mov x0, #50
    mov x8, #94
    svc #0

.section .data
.balign 8
word1:
    .word 0
word2:
    .word 0
stage:
    .word 0
h1_count:
    .word 0
h2_count:
    .word 0
.balign 16
child_stack:
    .space 4096
