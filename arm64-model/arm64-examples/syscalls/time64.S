// SPDX-License-Identifier: Apache-2.0
// Exercises time64 syscall aliases: clock_gettime64(403)/clock_settime64(404)/
// clock_getres_time64(406)/clock_nanosleep_time64(407), timer_gettime64(408)/
// timer_settime64(409), timerfd_gettime64(410)/timerfd_settime64(411),
// pselect6_time64(413), ppoll_time64(414), recvmmsg_time64(417),
// rt_sigtimedwait_time64(421), futex_time64(422), and
// sched_rr_get_interval_time64(423). Self-skips on QEMU ENOSYS.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm

_start:
    // ENOSYS probe: clock_gettime64(CLOCK_REALTIME, ts).
    mov x0, #0
    ADDR x1, ts
    mov x8, #403
    svc #0
    cmn x0, #38
    b.eq skip
    cbnz x0, fail
    ADDR x9, ts
    ldr x1, [x9]
    cbz x1, fail

    // clock_gettime64 invalid clockid.
    mov x0, #99
    ADDR x1, ts
    mov x8, #403
    svc #0
    cmn x0, #22
    b.ne fail

    // clock_settime64: root succeeds with the current time, non-root EPERM.
    mov x8, #174
    svc #0
    mov x19, x0
    mov x0, #0
    ADDR x1, ts
    mov x8, #404
    svc #0
    cbnz x19, set_nonroot
    cbnz x0, fail
    b set_done
set_nonroot:
    cmn x0, #1
    b.ne fail
set_done:

    // clock_getres_time64 valid and invalid clockid.
    mov x0, #0
    ADDR x1, ts2
    mov x8, #406
    svc #0
    cbnz x0, fail
    mov x0, #99
    ADDR x1, ts2
    mov x8, #406
    svc #0
    cmn x0, #22
    b.ne fail

    // clock_nanosleep_time64 zero relative request.
    mov x0, #1
    mov x1, #0
    ADDR x2, zero_ts
    mov x3, #0
    mov x8, #407
    svc #0
    cbnz x0, fail

    // timer_gettime64 / timer_settime64 invalid timer id.
    mov x0, #999
    ADDR x1, ts
    mov x8, #408
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #999
    mov x1, #0
    ADDR x2, zero_its
    mov x3, #0
    mov x8, #409
    svc #0
    cmn x0, #22
    b.ne fail

    // timerfd_create then timerfd_settime64/gettime64 and bad fd errors.
    mov x0, #1
    mov x1, #0
    mov x8, #85
    svc #0
    cmp x0, #3
    b.ne fail
    mov x19, x0
    mov x0, x19
    mov x1, #0
    ADDR x2, zero_its
    mov x3, #0
    mov x8, #411
    svc #0
    cbnz x0, fail
    mov x0, x19
    ADDR x1, its_out
    mov x8, #410
    svc #0
    cbnz x0, fail
    mov x0, #999
    ADDR x1, its_out
    mov x8, #410
    svc #0
    cmn x0, #9
    b.ne fail
    mov x0, #999
    mov x1, #0
    ADDR x2, zero_its
    mov x3, #0
    mov x8, #411
    svc #0
    cmn x0, #9
    b.ne fail

    // pselect6_time64 / ppoll_time64 immediate zero-wait.
    mov x0, #0
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #413
    svc #0
    cbnz x0, fail
    mov x0, #0
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x8, #414
    svc #0
    cbnz x0, fail

    // recvmmsg_time64 bad fd with a zeroed mmsghdr.
    mov x0, #999
    ADDR x1, msgvec
    mov x2, #1
    mov x3, #0
    mov x4, #0
    mov x8, #417
    svc #0
    cmn x0, #9
    b.ne fail

    // rt_sigtimedwait_time64 invalid sigsetsize.
    mov x0, #0
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x8, #421
    svc #0
    cmn x0, #22
    b.ne fail

    // futex_time64 FUTEX_WAKE with no waiters.
    ADDR x0, futex_word
    mov x1, #1
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #422
    svc #0
    cbnz x0, fail

    // sched_rr_get_interval_time64 self query.
    mov x0, #0
    ADDR x1, ts2
    mov x8, #423
    svc #0
    cbnz x0, fail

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
ts: .quad 0, 0
ts2: .quad 0, 0
zero_ts: .quad 0, 0
zero_its: .quad 0, 0, 0, 0
its_out: .quad 0, 0, 0, 0
.balign 8
msgvec: .space 64
.balign 4
futex_word: .word 0
