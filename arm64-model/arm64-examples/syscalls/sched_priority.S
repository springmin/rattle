// SPDX-License-Identifier: Apache-2.0
// Exercises priority and scheduler syscalls: getpriority(141)/setpriority(140),
// sched_getparam(121)/sched_setparam(118), sched_getscheduler(120)/
// sched_setscheduler(119), sched_get_priority_max/min(125/126) and
// sched_rr_get_interval(127).
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECK_ZERO
    cbnz x0, fail
.endm
.macro CHECK_ERR err
    cmn x0, #\err
    b.ne fail
.endm
.macro CHECK_EQ val
    cmp x0, #\val
    b.ne fail
.endm
_start:
    ADDR x19, param_buf
    ADDR x20, ts_buf

    // getpriority(PRIO_PROCESS, 0) default raw value 20.
    mov x0, #0
    mov x1, #0
    mov x8, #141
    svc #0
    CHECK_EQ 20

    // setpriority(PRIO_PROCESS, 0, 5) -> getpriority raw 15.
    mov x0, #0
    mov x1, #0
    mov x2, #5
    mov x8, #140
    svc #0
    CHECK_ZERO
    mov x0, #0
    mov x1, #0
    mov x8, #141
    svc #0
    CHECK_EQ 15

    // Target the calling pid explicitly (raise nice from 5 to 10).
    mov x8, #172
    svc #0
    mov x21, x0
    mov x0, #0
    mov x1, x21
    mov x2, #10
    mov x8, #140
    svc #0
    CHECK_ZERO
    mov x0, #0
    mov x1, x21
    mov x8, #141
    svc #0
    CHECK_EQ 10

    // Positive nice is clamped to 19 -> raw value 1.
    mov x0, #0
    mov x1, #0
    mov x2, #100
    mov x8, #140
    svc #0
    CHECK_ZERO
    mov x0, #0
    mov x1, #0
    mov x8, #141
    svc #0
    CHECK_EQ 1

    // Invalid which and nonexistent pid.
    mov x0, #9
    mov x1, #0
    mov x8, #141
    svc #0
    CHECK_ERR 22
    mov x0, #9
    mov x1, #0
    mov x2, #0
    mov x8, #140
    svc #0
    CHECK_ERR 22
    movz x1, #1, lsl #16
    mov x0, #0
    mov x8, #141
    svc #0
    CHECK_ERR 3
    movz x1, #1, lsl #16
    mov x0, #0
    mov x2, #0
    mov x8, #140
    svc #0
    CHECK_ERR 3

    // Default scheduler policy is SCHED_OTHER with priority 0.
    mov x0, #0
    mov x8, #120
    svc #0
    CHECK_ZERO
    mov x0, #0
    mov x1, x19
    mov x8, #121
    svc #0
    CHECK_ZERO
    ldr w2, [x19]
    cbnz w2, fail

    // sched_getparam null/bad pid.
    mov x0, #0
    mov x1, #0
    mov x8, #121
    svc #0
    CHECK_ERR 22
    movz x0, #1, lsl #16
    mov x1, x19
    mov x8, #121
    svc #0
    CHECK_ERR 3

    // sched_setparam validates param pointer, pid and priority.
    mov x0, #0
    mov x1, #0
    mov x8, #118
    svc #0
    CHECK_ERR 22
    mov x0, #0
    ADDR x1, prio5
    mov x8, #118
    svc #0
    CHECK_ERR 22
    movz x0, #1, lsl #16
    ADDR x1, prio0
    mov x8, #118
    svc #0
    CHECK_ERR 3
    mov x0, #0
    ADDR x1, prio0
    mov x8, #118
    svc #0
    CHECK_ZERO

    // sched_setscheduler validation and SCHED_OTHER round trip.
    mov x0, #0
    mov x1, #9
    ADDR x2, prio0
    mov x8, #119
    svc #0
    CHECK_ERR 22
    mov x0, #0
    mov x1, #1
    ADDR x2, prio0
    mov x8, #119
    svc #0
    CHECK_ERR 22
    mov x0, #0
    mov x1, #0
    mov x2, #0
    mov x8, #119
    svc #0
    CHECK_ERR 22
    mov x0, #0
    mov x1, #0
    ADDR x2, prio0
    mov x8, #119
    svc #0
    CHECK_ZERO
    mov x0, #0
    mov x8, #120
    svc #0
    CHECK_ZERO
    movz x0, #1, lsl #16
    mov x8, #120
    svc #0
    CHECK_ERR 3

    // sched_get_priority_max/min for each policy.
    mov x0, #0
    mov x8, #125
    svc #0
    CHECK_ZERO
    mov x0, #1
    mov x8, #125
    svc #0
    CHECK_EQ 99
    mov x0, #2
    mov x8, #125
    svc #0
    CHECK_EQ 99
    mov x0, #3
    mov x8, #125
    svc #0
    CHECK_ZERO
    mov x0, #5
    mov x8, #125
    svc #0
    CHECK_ZERO
    mov x0, #9
    mov x8, #125
    svc #0
    CHECK_ERR 22

    mov x0, #0
    mov x8, #126
    svc #0
    CHECK_ZERO
    mov x0, #1
    mov x8, #126
    svc #0
    CHECK_EQ 1
    mov x0, #2
    mov x8, #126
    svc #0
    CHECK_EQ 1
    mov x0, #3
    mov x8, #126
    svc #0
    CHECK_ZERO
    mov x0, #5
    mov x8, #126
    svc #0
    CHECK_ZERO
    mov x0, #9
    mov x8, #126
    svc #0
    CHECK_ERR 22

    // sched_rr_get_interval: non-RR returns 0,0; null EFAULT; bad pid ESRCH.
    mov x0, #0
    ADDR x1, ts_buf
    ldr x2, [x20, #0]
    mov x3, #0
    str x3, [x20, #0]
    mov x8, #127
    svc #0
    CHECK_ZERO
    ldr x2, [x20, #0]
    cbnz x2, fail
    ldr x2, [x20, #8]
    cbnz x2, fail
    mov x0, #0
    mov x1, #0
    mov x8, #127
    svc #0
    CHECK_ERR 14
    movz x0, #1, lsl #16
    ADDR x1, ts_buf
    mov x8, #127
    svc #0
    CHECK_ERR 3

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #72
    mov x8, #94
    svc #0
.section .data
.balign 8
prio0:
    .word 0
prio5:
    .word 5
.balign 8
param_buf:
    .word 0xFFFFFFFF
    .word 0
.balign 8
ts_buf:
    .xword 0xAAAAAAAAAAAAAAAA, 0xBBBBBBBBBBBBBBBB
