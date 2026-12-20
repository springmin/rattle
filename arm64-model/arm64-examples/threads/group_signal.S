// SPDX-License-Identifier: Apache-2.0
// Shared thread-group pending signal, deferred delivery while all threads block,
// and siginfo si_code/pid/uid for SI_USER vs SI_TKILL.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro INSTALL sig, handler, off
    ADDR x1, \handler
    str x1, [sp, #\off]
    str xzr, [sp, #(\off + 8)]
    str xzr, [sp, #(\off + 16)]
    str xzr, [sp, #(\off + 24)]
    mov x0, #\sig
    add x1, sp, #\off
    mov x2, #0
    mov x3, #8
    mov x8, #134
    svc #0
    cbnz x0, fail
.endm
_start:
    sub sp, sp, #64
    INSTALL 10, handler1, 0
    INSTALL 12, handler2, 32

    // Clone a child thread sharing memory and signal handlers.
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

    // Wait until child has blocked SIGUSR1 and published stage=1.
    ADDR x10, stage
wait1:
    ldr w1, [x10]
    cmp w1, #1
    b.ne wait1

    // Process-directed kill while child blocks SIGUSR1 must route to parent.
    mov x0, #1
    mov x1, #10
    mov x8, #129
    svc #0
    cbnz x0, fail
    ADDR x9, count1
    ldr w1, [x9]
    cmp w1, #1
    b.ne fail

    // Parent also blocks SIGUSR1, then child proceeds to stage=2.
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
    mov w1, #2
    str w1, [x10]

    // Now all threads block SIGUSR1: process-directed signal stays pending.
    mov x0, #1
    mov x1, #10
    mov x8, #129
    svc #0
    cbnz x0, fail
    ADDR x9, count1
    ldr w1, [x9]
    cmp w1, #1
    b.ne fail

    // Unblock in parent: the shared pending signal is delivered with SI_USER.
    mov x1, #1024
    str x1, [sp]
    mov x0, #1
    mov x1, sp
    mov x2, #0
    mov x3, #8
    mov x8, #135
    svc #0
    cbnz x0, fail
    ADDR x9, count1
    ldr w1, [x9]
    cmp w1, #2
    b.ne fail

    // Let child issue thread-directed tkill(parent,SIGUSR2) and check SI_TKILL.
    ADDR x10, stage
    mov w1, #3
    str w1, [x10]
    ADDR x9, count2
wait2:
    ldr w1, [x9]
    cmp w1, #1
    b.ne wait2

    mov x0, #0
    mov x8, #94
    svc #0

child_start:
    sub sp, sp, #32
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
wait_stage2:
    ldr w1, [x10]
    cmp w1, #2
    b.ne wait_stage2
wait_stage3:
    ldr w1, [x10]
    cmp w1, #3
    b.ne wait_stage3
    mov x0, #1
    mov x1, #12
    mov x8, #130
    svc #0
    cbnz x0, fail
    mov x12, #64
delay:
    subs x12, x12, #1
    b.ne delay
    mov x0, #0
    mov x8, #93
    svc #0

handler1:
    ADDR x9, count1
    ldr w10, [x9]
    add w10, w10, #1
    str w10, [x9]
    ldr w10, [x1]
    cmp w10, #10
    b.ne fail
    ldr w10, [x1, #8]
    cbnz w10, fail
    ldr w10, [x1, #16]
    cmp w10, #1
    b.ne fail
    ldr w10, [x1, #20]
    cbnz w10, fail
    ret

handler2:
    ADDR x9, count2
    ldr w10, [x9]
    add w10, w10, #1
    str w10, [x9]
    ldr w10, [x1]
    cmp w10, #12
    b.ne fail
    ldr w10, [x1, #8]
    cmn w10, #6
    b.ne fail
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
