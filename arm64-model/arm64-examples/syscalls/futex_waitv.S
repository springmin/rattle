// SPDX-License-Identifier: Apache-2.0
// Exercises futex_waitv(449): waiter array validation, 32-bit mismatch EAGAIN,
// zero-timeout ETIMEDOUT, private futex2 flag and error paths; self-skips on
// QEMU user mode ENOSYS.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro WAITV waiters, count, flags, timeout, clockid
    ADDR x0, \waiters
    mov x1, #\count
    mov x2, #\flags
    ADDR x3, \timeout
    mov x4, #\clockid
    mov x8, #449
    svc #0
.endm

_start:
    // Mismatch expected value -> EAGAIN; ENOSYS self-skips on QEMU.
    WAITV mismatch, 1, 0, ts_zero, 1
    cmn x0, #38
    b.eq skip
    cmn x0, #11
    b.ne fail

    // Matching value with zero timeout -> ETIMEDOUT (monotonic/realtime).
    WAITV match2, 1, 0, ts_zero, 1
    cmn x0, #110
    b.ne fail
    WAITV match2, 1, 0, ts_zero, 0
    cmn x0, #110
    b.ne fail

    // Private futex2 flag (FUTEX_32 | FUTEX2_PRIVATE) is accepted.
    WAITV private_w, 1, 0, ts_zero, 1
    cmn x0, #110
    b.ne fail

    // Validation errors: syscall flags, clockid, nr, waiter flags/reserved,
    // NULL waiter pointer, bad timespec nsec.
    WAITV match2, 1, 1, ts_zero, 1
    cmn x0, #22
    b.ne fail
    WAITV match2, 1, 0, ts_zero, 2
    cmn x0, #22
    b.ne fail
    WAITV match2, 0, 0, ts_zero, 1
    cmn x0, #22
    b.ne fail
    WAITV match2, 129, 0, ts_zero, 1
    cmn x0, #22
    b.ne fail
    WAITV bad_waiter_flags, 1, 0, ts_zero, 1
    cmn x0, #22
    b.ne fail
    WAITV reserved_w, 1, 0, ts_zero, 1
    cmn x0, #22
    b.ne fail
    mov x0, #0
    mov x1, #1
    mov x2, #0
    ADDR x3, ts_zero
    mov x4, #1
    mov x8, #449
    svc #0
    cmn x0, #14
    b.ne fail
    WAITV match2, 1, 0, ts_bad, 1
    cmn x0, #22
    b.ne fail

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

.section .data
.balign 8
word0: .word 5
word1: .word 7
.balign 8
ts_zero: .quad 0, 0
ts_bad: .quad 0, 1000000000
.balign 8
match2:
    .quad 5
    .quad word0
    .word 2
    .word 0
    .quad 7
    .quad word1
    .word 2
    .word 0
mismatch:
    .quad 6
    .quad word0
    .word 2
    .word 0
bad_waiter_flags:
    .quad 5
    .quad word0
    .word 0
    .word 0
reserved_w:
    .quad 5
    .quad word0
    .word 2
    .word 1
private_w:
    .quad 5
    .quad word0
    .word 130
    .word 0
