// SPDX-License-Identifier: Apache-2.0
// Exercises futex2 syscalls: futex_wake(454), futex_wait(455) and
// futex_requeue(456) validation, waiter enqueue/wake, requeue migration to a
// destination futex, plus clone-thread blocking wake paths; self-skips on
// QEMU user mode ENOSYS.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro WAIT_FAIL code
    mov x0, #\code
    mov x8, #94
    svc #0
.endm

_start:
    // ENOSYS self-skip on QEMU: futex_wake(NULL,1,FUTEX2_SIZE_U32) -> EFAULT.
    mov x0, #0
    mov x1, #1
    mov x2, #2
    mov x8, #454
    svc #0
    cmn x0, #38
    b.eq skip
    cmn x0, #14
    b.ne fail

    // futex_wake flags validation and empty queue.
    ADDR x0, word_a
    mov x1, #1
    mov x2, #0
    mov x8, #454
    svc #0
    cmn x0, #22
    b.ne fail
    ADDR x0, word_a
    mov x1, #1
    mov x2, #2
    mov x8, #454
    svc #0
    cbnz x0, fail
    ADDR x0, word_a
    mov x1, #0
    mov x2, #2
    mov x8, #454
    svc #0
    cbnz x0, fail

    // futex_wait validation.
    ADDR x0, word_a
    mov x1, #5
    mov w2, #-1
    mov x3, #0
    ADDR x4, ts_pos
    mov x5, #1
    mov x8, #455
    svc #0
    cmn x0, #22
    b.ne fail
    ADDR x0, word_a
    mov x1, #5
    mov x2, #0
    mov x3, #2
    ADDR x4, ts_pos
    mov x5, #1
    mov x8, #455
    svc #0
    cmn x0, #22
    b.ne fail
    ADDR x0, word_a
    mov x1, #5
    mov x2, #1
    lsl x2, x2, #32
    mov x3, #2
    ADDR x4, ts_pos
    mov x5, #1
    mov x8, #455
    svc #0
    cmn x0, #22
    b.ne fail
    ADDR x0, word_a
    mov x1, #5
    mov w2, #-1
    mov x3, #2
    ADDR x4, ts_pos
    mov x5, #2
    mov x8, #455
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #0
    mov x1, #5
    mov w2, #-1
    mov x3, #2
    ADDR x4, ts_pos
    mov x5, #1
    mov x8, #455
    svc #0
    cmn x0, #14
    b.ne fail
    ADDR x0, word_a
    mov x1, #5
    mov w2, #-1
    mov x3, #2
    ADDR x4, ts_bad
    mov x5, #1
    mov x8, #455
    svc #0
    cmn x0, #22
    b.ne fail
    ADDR x0, word_a
    mov x1, #6
    mov w2, #-1
    mov x3, #2
    ADDR x4, ts_pos
    mov x5, #1
    mov x8, #455
    svc #0
    cmn x0, #11
    b.ne fail
    ADDR x0, word_a
    mov x1, #5
    mov w2, #-1
    mov x3, #2
    ADDR x4, ts_zero
    mov x5, #1
    mov x8, #455
    svc #0
    cmn x0, #110
    b.ne fail

    // futex_requeue validation and empty source.
    mov x0, #0
    mov x1, #0
    mov x2, #1
    mov x3, #1
    mov x8, #456
    svc #0
    cmn x0, #14
    b.ne fail
    ADDR x0, req_src
    mov x1, #1
    mov x2, #1
    mov x3, #1
    mov x8, #456
    svc #0
    cmn x0, #22
    b.ne fail
    ADDR x0, req_bad_src
    mov x1, #0
    mov x2, #1
    mov x3, #1
    mov x8, #456
    svc #0
    cmn x0, #22
    b.ne fail
    ADDR x0, req_bad_dst
    mov x1, #0
    mov x2, #1
    mov x3, #1
    mov x8, #456
    svc #0
    cmn x0, #22
    b.ne fail
    ADDR x0, req_null_src
    mov x1, #0
    mov x2, #1
    mov x3, #1
    mov x8, #456
    svc #0
    cmn x0, #14
    b.ne fail
    ADDR x0, req_src
    mov x1, #0
    mov x2, #1
    mov x3, #1
    mov x8, #456
    svc #0
    cbnz x0, fail

    // Create a CLONE_THREAD worker for blocking wait/wake and requeue wake.
    ADDR x1, child_stack
    add x1, x1, #4096
    movz x0, #0x0F00
    movk x0, #0x1, lsl #16
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x8, #220
    svc #0
    cbz x0, child_start
    mov x19, x0

    // Wait until child has published stage=1, then let it enter futex_wait.
wait_stage1:
    ADDR x9, stage
    ldr w1, [x9]
    cmp w1, #1
    b.lt wait_stage1
    mov x2, #200
delay1:
    subs x2, x2, #1
    b.ne delay1
    ADDR x0, word_a
    mov x1, #1
    mov x2, #2
    mov x8, #454
    svc #0
    cmp x0, #1
    b.ne fail

    // Child is now waiting on word_b; requeue it to word_c and wake there.
wait_stage2:
    ADDR x9, stage
    ldr w1, [x9]
    cmp w1, #2
    b.lt wait_stage2
    mov x2, #200
delay2:
    subs x2, x2, #1
    b.ne delay2
    ADDR x0, req_src
    mov x1, #0
    mov x2, #0
    mov x3, #1
    mov x8, #456
    svc #0
    cmp x0, #1
    b.ne fail
    ADDR x0, word_c
    mov x1, #1
    mov x2, #2
    mov x8, #454
    svc #0
    cmp x0, #1
    b.ne fail

wait_stage3:
    ADDR x9, stage
    ldr w1, [x9]
    cmp w1, #3
    b.lt wait_stage3
    mov x0, #0
    mov x8, #94
    svc #0
skip:
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #1
    mov x8, #94
    svc #0

child_start:
    ADDR x10, stage
    mov w1, #1
    str w1, [x10]
    ADDR x0, word_a
    mov x1, #5
    mov w2, #-1
    mov x3, #2
    mov x4, #0
    mov x5, #1
    mov x8, #455
    svc #0
    cbnz x0, child_fail
    mov w1, #2
    str w1, [x10]
    ADDR x0, word_b
    mov x1, #7
    mov w2, #-1
    mov x3, #2
    mov x4, #0
    mov x5, #1
    mov x8, #455
    svc #0
    cbnz x0, child_fail
    mov w1, #3
    str w1, [x10]
    mov x0, #0
    mov x8, #93
    svc #0
child_fail:
    mov w1, #99
    str w1, [x10]
    mov x0, #1
    mov x8, #93
    svc #0

.section .data
.balign 8
word_a: .word 5
word_b: .word 7
word_c: .word 0
.balign 8
ts_zero: .quad 0, 0
ts_pos: .quad 1, 0
ts_bad: .quad 0, 1000000000
stage: .word 0
.balign 8
req_src:
    .quad 0
    .quad word_b
    .word 2
    .word 0
req_dst:
    .quad 0
    .quad word_c
    .word 2
    .word 0
req_bad_src:
    .quad 0
    .quad word_b
    .word 0
    .word 0
    .quad 0
    .quad word_c
    .word 2
    .word 0
req_bad_dst:
    .quad 0
    .quad word_b
    .word 2
    .word 0
    .quad 0
    .quad word_c
    .word 2
    .word 1
req_null_src:
    .quad 0
    .quad 0
    .word 2
    .word 0
    .quad 0
    .quad word_c
    .word 2
    .word 0
.balign 16
child_stack:
    .space 4096
