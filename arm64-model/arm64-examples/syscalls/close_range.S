// SPDX-License-Identifier: Apache-2.0
// Exercises close_range(436): range closing, CLOSE_RANGE_CLOEXEC,
// CLOSE_RANGE_UNSHARE, argument truncation and validation.
.global _start
.text
.macro FCNTL_GETFD fd, reg
    mov x0, #\fd
    mov x1, #1
    mov x2, #0
    mov x8, #25
    svc #0
    mov \reg, x0
.endm
.macro CHECK_EBADF reg
    cmn \reg, #9
    b.ne fail
.endm
.macro CHECK_EQ reg, val
    cmp \reg, #\val
    b.ne fail
.endm
_start:
    // Create fds 10, 11, 12 with F_DUPFD.
    mov x0, #0
    mov x1, #0
    mov x2, #10
    mov x8, #25
    svc #0
    CHECK_EQ x0, 10
    mov x0, #0
    mov x1, #0
    mov x2, #11
    mov x8, #25
    svc #0
    CHECK_EQ x0, 11
    mov x0, #0
    mov x1, #0
    mov x2, #12
    mov x8, #25
    svc #0
    CHECK_EQ x0, 12

    // close_range(10, 11, 0) closes 10 and 11, keeps 12.
    mov x0, #10
    mov x1, #11
    mov x2, #0
    mov x8, #436
    svc #0
    cbnz x0, fail
    FCNTL_GETFD 10, x19
    CHECK_EBADF x19
    FCNTL_GETFD 11, x19
    CHECK_EBADF x19
    FCNTL_GETFD 12, x19
    CHECK_EQ x19, 0

    // Recreate fd 10; mark fds 10..12 CLOEXEC.
    mov x0, #0
    mov x1, #0
    mov x2, #10
    mov x8, #25
    svc #0
    CHECK_EQ x0, 10
    mov x0, #0
    mov x1, #0
    mov x2, #11
    mov x8, #25
    svc #0
    CHECK_EQ x0, 11
    mov x0, #10
    mov x1, #12
    mov x2, #4
    mov x8, #436
    svc #0
    cbnz x0, fail
    FCNTL_GETFD 10, x19
    CHECK_EQ x19, 1
    FCNTL_GETFD 11, x19
    CHECK_EQ x19, 1
    FCNTL_GETFD 12, x19
    CHECK_EQ x19, 1

    // last = ~0ULL truncates to 0xFFFFFFFF and closes fds >= 12.
    mov x0, #12
    mov x1, #-1
    mov x2, #0
    mov x8, #436
    svc #0
    cbnz x0, fail
    FCNTL_GETFD 12, x19
    CHECK_EBADF x19
    FCNTL_GETFD 10, x19
    CHECK_EQ x19, 1

    // first > last and unknown flags produce EINVAL.
    mov x0, #11
    mov x1, #10
    mov x2, #0
    mov x8, #436
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #10
    mov x1, #10
    mov x2, #8
    mov x8, #436
    svc #0
    cmn x0, #22
    b.ne fail

    // CLOSE_RANGE_UNSHARE is accepted; plain range close removes fd 10.
    mov x0, #10
    mov x1, #10
    mov x2, #2
    mov x8, #436
    svc #0
    cbnz x0, fail
    FCNTL_GETFD 10, x19
    CHECK_EBADF x19

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #78
    mov x8, #94
    svc #0
