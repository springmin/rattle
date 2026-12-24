// SPDX-License-Identifier: Apache-2.0
// Exercises epoll_pwait2(441): timespec timeout validation, nanosecond
// virtual-time advancement, timerfd readiness and event delivery.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro EPWAIT2 epfd, eventslabel, maxev, timeoutlabel
    mov x0, \epfd
    ADDR x1, \eventslabel
    mov x2, \maxev
    ADDR x3, \timeoutlabel
    mov x4, #0
    mov x5, #8
    mov x8, #441
    svc #0
.endm

_start:
    // timerfd_create(CLOCK_MONOTONIC) -> fd 3; arm once at 100ms.
    mov x0, #1
    mov x1, #0
    mov x8, #85
    svc #0
    cmp x0, #3
    b.ne fail
    mov x19, x0
    mov x0, x19
    mov x1, #0
    ADDR x2, its
    mov x3, #0
    mov x8, #86
    svc #0
    cbnz x0, fail

    // epoll_create1 -> fd 4; add timerfd with EPOLLIN/data 0x1234.
    mov x0, #0
    mov x8, #20
    svc #0
    cmp x0, #4
    b.ne fail
    mov x20, x0
    mov x0, x20
    mov x1, #1
    mov x2, x19
    ADDR x3, ev
    mov x8, #21
    svc #0
    cbnz x0, fail

    // 50ms timeout: no readiness, virtual time advances 50ms.
    EPWAIT2 x20, events_buf, #4, ts50
    cbnz x0, fail
    // 60ms timeout: timer expires at 100ms, one event is delivered.
    EPWAIT2 x20, events_buf, #4, ts60
    cmp x0, #1
    b.ne fail
    ADDR x9, events_buf
    ldr w1, [x9, #0]
    cmp w1, #1
    b.ne fail
    ldr x2, [x9, #8]
    mov x3, #0x1234
    cmp x2, x3
    b.ne fail

    // Timerfd read returns one expiration.
    mov x0, x19
    ADDR x1, read_buf
    mov x2, #8
    mov x8, #63
    svc #0
    cmp x0, #8
    b.ne fail
    ADDR x9, read_buf
    ldr x1, [x9, #0]
    cmp x1, #1
    b.ne fail

    // Zero timespec returns immediately without events.
    EPWAIT2 x20, events_buf, #4, ts0
    cbnz x0, fail

    // Invalid timespec sec/nsec -> EINVAL.
    EPWAIT2 x20, events_buf, #4, tsbad
    cmn x0, #22
    b.ne fail
    // maxevents == 0 -> EINVAL.
    EPWAIT2 x20, events_buf, #0, ts0
    cmn x0, #22
    b.ne fail
    // NULL events pointer -> EFAULT.
    mov x0, x20
    mov x1, #0
    mov x2, #4
    ADDR x3, ts0
    mov x4, #0
    mov x5, #8
    mov x8, #441
    svc #0
    cmn x0, #14
    b.ne fail
    // Nonzero sigmask with wrong sigsetsize -> EINVAL.
    mov x0, x20
    ADDR x1, events_buf
    mov x2, #4
    ADDR x3, ts0
    ADDR x4, ev
    mov x5, #4
    mov x8, #441
    svc #0
    cmn x0, #22
    b.ne fail
    // Bad epfd -> EBADF; non-epoll fd -> EINVAL.
    mov x21, #99
    EPWAIT2 x21, events_buf, #4, ts0
    cmn x0, #9
    b.ne fail
    EPWAIT2 x19, events_buf, #4, ts0
    cmn x0, #22
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #84
    mov x8, #94
    svc #0
.data
.balign 8
its: .quad 0, 0, 0, 100000000
ev: .word 1, 0
    .quad 0x1234
ts50: .quad 0, 50000000
ts60: .quad 0, 60000000
ts0: .quad 0, 0
tsbad: .quad 0, 1000000000
.balign 16
events_buf: .space 64
read_buf: .space 16
