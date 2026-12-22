// SPDX-License-Identifier: Apache-2.0
// Exercises set_robust_list(99), get_robust_list(100) and rseq(293) in arm64-run:
// validation, registration/unregistration, per-thread robust-list state and
// non-inherited rseq registration across clone(CLONE_THREAD).
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    sub sp, sp, #128

    // set_robust_list(&robust_head, 24) succeeds; wrong length -> -EINVAL.
    ADDR x0, robust_head
    mov x1, #24
    mov x8, #99
    svc #0
    cbnz x0, fail
    ADDR x0, robust_head
    mov x1, #16
    mov x8, #99
    svc #0
    cmn x0, #22
    b.ne fail

    // get_robust_list(0, &head, &len) reports the registered head and length.
    mov x0, #0
    add x1, sp, #0
    add x2, sp, #8
    mov x8, #100
    svc #0
    cbnz x0, fail
    ADDR x9, robust_head
    ldr x1, [sp, #0]
    cmp x1, x9
    b.ne fail
    ldr x1, [sp, #8]
    cmp x1, #24
    b.ne fail
    // NULL result pointer -> -EFAULT; unknown tid -> -ESRCH.
    mov x0, #0
    mov x1, #0
    add x2, sp, #8
    mov x8, #100
    svc #0
    cmn x0, #14
    b.ne fail
    mov x0, #12345
    add x1, sp, #0
    add x2, sp, #8
    mov x8, #100
    svc #0
    cmn x0, #3
    b.ne fail

    // rseq(main_rseq, 32, 0, RSEQ_SIG) registers once; second -> -EBUSY.
    ADDR x0, main_rseq
    mov x1, #32
    mov x2, #0
    movz w3, #0x3053
    movk w3, #0x5305, lsl #16
    mov x8, #293
    svc #0
    cbnz x0, fail
    ADDR x0, main_rseq
    mov x1, #32
    mov x2, #0
    mov x3, #0
    mov x8, #293
    svc #0
    cmn x0, #16
    b.ne fail
    // Unregistering a different area -> -EINVAL; matching area succeeds.
    ADDR x0, worker_rseq
    mov x1, #32
    mov x2, #1
    mov x3, #0
    mov x8, #293
    svc #0
    cmn x0, #22
    b.ne fail
    ADDR x0, main_rseq
    mov x1, #32
    mov x2, #1
    mov x3, #0
    mov x8, #293
    svc #0
    cbnz x0, fail
    // Unregistering again and bad length/alignment/flags -> -EINVAL.
    ADDR x0, main_rseq
    mov x1, #32
    mov x2, #1
    mov x3, #0
    mov x8, #293
    svc #0
    cmn x0, #22
    b.ne fail
    ADDR x0, main_rseq
    mov x1, #20
    mov x2, #0
    mov x3, #0
    mov x8, #293
    svc #0
    cmn x0, #22
    b.ne fail
    ADDR x0, main_rseq
    add x0, x0, #8
    mov x1, #32
    mov x2, #0
    mov x3, #0
    mov x8, #293
    svc #0
    cmn x0, #22
    b.ne fail
    ADDR x0, main_rseq
    mov x1, #32
    mov x2, #2
    mov x3, #0
    mov x8, #293
    svc #0
    cmn x0, #22
    b.ne fail

    // Re-register main rseq; a cloned thread starts unregistered and has its
    // own robust-list state.
    ADDR x0, main_rseq
    mov x1, #32
    mov x2, #0
    mov x3, #0
    mov x8, #293
    svc #0
    cbnz x0, fail

    ADDR x1, child_stack
    add x1, x1, #4096
    movz x0, #0x0F00
    movk x0, #0x1, lsl #16
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x8, #220
    svc #0
    cbz x0, worker
    mov x19, x0

wait_worker:
    ADDR x9, worker_ready
    ldr w1, [x9]
    cbz w1, wait_worker
    ADDR x9, worker_seen_tid
    ldr w1, [x9]
    cmp w1, w19
    b.ne fail
    mov x0, x19
    add x1, sp, #0
    add x2, sp, #8
    mov x8, #100
    svc #0
    cbnz x0, fail
    ADDR x9, worker_robust
    ldr x1, [sp, #0]
    cmp x1, x9
    b.ne fail
    ldr x1, [sp, #8]
    cmp x1, #24
    b.ne fail
    ADDR x9, worker_release
    mov w1, #1
    str w1, [x9]
wait_done:
    ADDR x9, worker_done
    ldr w1, [x9]
    cbz w1, wait_done
    ADDR x0, main_rseq
    mov x1, #32
    mov x2, #1
    mov x3, #0
    mov x8, #293
    svc #0
    cbnz x0, fail
    mov x0, #0
    mov x8, #94
    svc #0

worker:
    ADDR x0, worker_robust
    mov x1, #24
    mov x8, #99
    svc #0
    cbnz x0, worker_fail
    ADDR x0, worker_rseq
    mov x1, #32
    mov x2, #0
    mov x3, #0
    mov x8, #293
    svc #0
    cbnz x0, worker_fail
    mov x8, #178
    svc #0
    ADDR x9, worker_seen_tid
    str w0, [x9]
    ADDR x9, worker_ready
    mov w1, #1
    str w1, [x9]
wait_release:
    ADDR x9, worker_release
    ldr w1, [x9]
    cbz w1, wait_release
    ADDR x9, worker_done
    mov w1, #1
    str w1, [x9]
    mov x0, #0
    mov x8, #93
    svc #0
worker_fail:
    mov x0, #77
    mov x8, #93
    svc #0
fail:
    mov x0, #66
    mov x8, #94
    svc #0

.section .data
.balign 32
main_rseq:
    .space 32
worker_rseq:
    .space 32
.balign 8
robust_head:
    .space 24
worker_robust:
    .space 24
worker_ready:
    .word 0
worker_release:
    .word 0
worker_done:
    .word 0
worker_seen_tid:
    .word 0
.balign 16
child_stack:
    .space 4096
