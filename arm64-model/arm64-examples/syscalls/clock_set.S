// SPDX-License-Identifier: Apache-2.0
// Exercises clock_settime(112)/settimeofday(170) privilege checks: after
// dropping to uid 1000 both setters fail with EPERM while clock_gettime and
// gettimeofday continue to work.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm

_start:
    mov x0, #1000
    mov x8, #146
    svc #0
    cbnz x0, fail

    // clock_settime(CLOCK_REALTIME, &ts) as non-root -> -EPERM.
    mov x0, #0
    ADDR x1, ts_new
    mov x8, #112
    svc #0
    cmn x0, #1
    b.ne fail
    // settimeofday(&tv, NULL) as non-root -> -EPERM.
    ADDR x0, tv_new
    mov x1, #0
    mov x8, #170
    svc #0
    cmn x0, #1
    b.ne fail

    // Read paths remain operational.
    mov x0, #0
    ADDR x1, ts_cur
    mov x8, #113
    svc #0
    cbnz x0, fail
    ADDR x0, tv_cur
    ADDR x1, tz_buf
    mov x8, #169
    svc #0
    cbnz x0, fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #66
    mov x8, #94
    svc #0

.section .data
.balign 8
ts_new: .quad 1750000000
        .quad 500000000
tv_new: .quad 1760000000
        .quad 250000
.balign 8
ts_cur: .space 16
tv_cur: .space 16
tz_buf: .space 8
