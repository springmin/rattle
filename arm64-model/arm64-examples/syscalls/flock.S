// SPDX-License-Identifier: Apache-2.0
// Exercises flock(32): shared/exclusive locks, nonblocking EAGAIN conflicts,
// dup shared-description conversion/unlock, shared/shared coexistence and
// invalid operation/fd validation.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro OPENRW label
    mov x0, #-100
    ADDR x1, \label
    movz x2, #0x242
    movz x3, #420
    mov x8, #56
    svc #0
.endm
.macro FLOCK fd, op
    mov x0, \fd
    mov x1, #\op
    mov x8, #32
    svc #0
.endm

_start:
    OPENRW path_lock
    cmp x0, #3
    b.ne fail
    mov x19, x0
    OPENRW path_lock
    cmp x0, #4
    b.ne fail
    mov x20, x0
    mov x0, x19
    mov x8, #23
    svc #0
    cmp x0, #5
    b.ne fail
    mov x21, x0

    // Exclusive lock on fd3 conflicts with separate open fd4 shared/exclusive.
    FLOCK x19, 6
    cbnz x0, fail
    FLOCK x20, 5
    cmn x0, #11
    b.ne fail
    FLOCK x20, 6
    cmn x0, #11
    b.ne fail

    // Dup shares the description: EX -> SH conversion succeeds on fd5.
    FLOCK x21, 5
    cbnz x0, fail
    FLOCK x20, 6
    cmn x0, #11
    b.ne fail

    // Unlock through fd3 releases the shared description lock held by dup.
    FLOCK x19, 8
    cbnz x0, fail
    FLOCK x20, 6
    cbnz x0, fail
    FLOCK x19, 5
    cmn x0, #11
    b.ne fail
    FLOCK x20, 8
    cbnz x0, fail

    // Two shared locks coexist; upgrading one to exclusive conflicts.
    FLOCK x19, 5
    cbnz x0, fail
    FLOCK x20, 5
    cbnz x0, fail
    FLOCK x20, 6
    cmn x0, #11
    b.ne fail

    // Unlock by a non-owner is a no-op success; fd19 still owns EX.
    FLOCK x20, 8
    cbnz x0, fail
    FLOCK x19, 6
    cbnz x0, fail
    FLOCK x20, 8
    cbnz x0, fail
    FLOCK x20, 5
    cmn x0, #11
    b.ne fail

    // Invalid operations and missing fd.
    FLOCK x19, 16
    cmn x0, #22
    b.ne fail
    FLOCK x19, 0
    cmn x0, #22
    b.ne fail
    FLOCK x19, 3
    cmn x0, #22
    b.ne fail
    mov x0, #99
    mov x1, #6
    mov x8, #32
    svc #0
    cmn x0, #9
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #1
    mov x8, #94
    svc #0

.section .data
.balign 8
path_lock: .asciz "flock_test.txt"
