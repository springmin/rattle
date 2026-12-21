// SPDX-License-Identifier: Apache-2.0
// Exercises signal interruption of blocking wait4: EINTR without SA_RESTART
// and transparent syscall restart with SA_RESTART.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    sub sp, sp, #96

    // SIGUSR1 (10): handler with SA_RESTART.
    ADDR x1, handler_restart
    str x1, [sp, #0]
    movz x2, #0x1000, lsl #16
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

    // SIGUSR2 (12): handler without SA_RESTART.
    ADDR x1, handler_intr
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

    // Parent pid for child-directed signals.
    mov x8, #172
    svc #0
    mov x21, x0

    // Child 1: signal parent with SIGUSR2 (no SA_RESTART), then exit 20.
    mov x0, #17
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x8, #220
    svc #0
    cbz x0, child1
    mov x23, x0

    // Blocking wait4 must return -EINTR when SIGUSR2 arrives.
    mov x0, x23
    add x1, sp, #64
    mov x2, #0
    mov x3, #0
    mov x8, #260
    svc #0
    cmn x0, #4
    b.ne fail
    ADDR x9, h2_count
    ldr w1, [x9]
    cmp w1, #1
    b.ne fail
    ADDR x9, h1_count
    ldr w1, [x9]
    cbnz w1, fail

    // Second wait4 reaps child 1 normally with exit status 20.
    mov x0, x23
    add x1, sp, #64
    mov x2, #0
    mov x3, #0
    mov x8, #260
    svc #0
    cmp x0, x23
    b.ne fail
    ldr w1, [sp, #64]
    mov w2, #0x1400
    cmp w1, w2
    b.ne fail

    // Child 2: signal parent with SIGUSR1 (SA_RESTART), then exit 30.
    mov x0, #17
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x8, #220
    svc #0
    cbz x0, child2
    mov x24, x0

    // wait4 is transparently restarted and reaps child 2 with exit status 30.
    mov x0, x24
    add x1, sp, #64
    mov x2, #0
    mov x3, #0
    mov x8, #260
    svc #0
    cmp x0, x24
    b.ne fail
    ldr w1, [sp, #64]
    mov w2, #0x1e00
    cmp w1, w2
    b.ne fail
    ADDR x9, h1_count
    ldr w1, [x9]
    cmp w1, #1
    b.ne fail
    ADDR x9, h2_count
    ldr w1, [x9]
    cmp w1, #1
    b.ne fail

    // No children remain.
    mov x0, #-1
    add x1, sp, #64
    mov x2, #1
    mov x3, #0
    mov x8, #260
    svc #0
    cmn x0, #10
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0

child1:
    mov x12, #3000
delay1:
    subs x12, x12, #1
    b.ne delay1
    mov x0, x21
    mov x1, #12
    mov x8, #129
    svc #0
    cbnz x0, fail
    mov x12, #3000
delay1b:
    subs x12, x12, #1
    b.ne delay1b
    mov x0, #20
    mov x8, #94
    svc #0

child2:
    mov x12, #3000
delay2:
    subs x12, x12, #1
    b.ne delay2
    mov x0, x21
    mov x1, #10
    mov x8, #129
    svc #0
    cbnz x0, fail
    mov x12, #3000
delay2b:
    subs x12, x12, #1
    b.ne delay2b
    mov x0, #30
    mov x8, #94
    svc #0

handler_restart:
    ADDR x9, h1_count
    ldr w10, [x9]
    add w10, w10, #1
    str w10, [x9]
    ret

handler_intr:
    ADDR x9, h2_count
    ldr w10, [x9]
    add w10, w10, #1
    str w10, [x9]
    ret

fail:
    mov x0, #71
    mov x8, #94
    svc #0
.section .data
.balign 8
h1_count: .word 0
h2_count: .word 0
