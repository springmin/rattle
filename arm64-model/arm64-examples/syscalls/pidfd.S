// SPDX-License-Identifier: Apache-2.0
// Exercises pidfd_open(434)/pidfd_send_signal(424)/pidfd_getfd(438):
// CLOEXEC pidfd allocation, flag/pid validation, signal validation,
// fd duplication with CLOEXEC and EBADF/EINVAL/ESRCH error paths.
.global _start
.text
_start:
    // getpid -> x19; pidfd_open(self, 0) -> fd 3 (CLOEXEC).
    mov x8, #172
    svc #0
    mov x19, x0
    mov x0, x19
    mov x1, #0
    mov x8, #434
    svc #0
    cmp x0, #3
    b.ne fail
    mov x20, x0

    // fcntl(pidfd, F_GETFD) reports FD_CLOEXEC.
    mov x0, x20
    mov x1, #1
    mov x2, #0
    mov x8, #25
    svc #0
    cmp x0, #1
    b.ne fail

    // pidfd_open validation: bad flags, pid 0 -> EINVAL; missing pid -> ESRCH.
    mov x0, x19
    mov x1, #1
    mov x8, #434
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #0
    mov x1, #0
    mov x8, #434
    svc #0
    cmn x0, #22
    b.ne fail
    movz x0, #65535
    mov x1, #0
    mov x8, #434
    svc #0
    cmn x0, #3
    b.ne fail

    // pidfd_send_signal: signal 0 succeeds, invalid signal -> EINVAL,
    // non-pidfd fd -> EBADF.
    mov x0, x20
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x8, #424
    svc #0
    cbnz x0, fail
    mov x0, x20
    mov x1, #100
    mov x2, #0
    mov x3, #0
    mov x8, #424
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #0
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x8, #424
    svc #0
    cmn x0, #9
    b.ne fail

    // pidfd_getfd duplicates stdout to fd 4 with FD_CLOEXEC.
    mov x0, x20
    mov x1, #1
    mov x2, #0
    mov x8, #438
    svc #0
    cmp x0, #4
    b.ne fail
    mov x21, x0
    mov x0, x21
    mov x1, #1
    mov x2, #0
    mov x8, #25
    svc #0
    cmp x0, #1
    b.ne fail
    mov x0, x21
    mov x8, #57
    svc #0
    cbnz x0, fail

    // pidfd_getfd error paths: bad target fd, bad flags, non-pidfd fd.
    mov x0, x20
    mov x1, #999
    mov x2, #0
    mov x8, #438
    svc #0
    cmn x0, #9
    b.ne fail
    mov x0, x20
    mov x1, #1
    mov x2, #1
    mov x8, #438
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #999
    mov x1, #1
    mov x2, #0
    mov x8, #438
    svc #0
    cmn x0, #9
    b.ne fail

    // Closing the pidfd consumes it; a second close reports EBADF.
    mov x0, x20
    mov x8, #57
    svc #0
    cbnz x0, fail
    mov x0, x20
    mov x8, #57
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
