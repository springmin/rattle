// SPDX-License-Identifier: Apache-2.0
// Exercises POSIX timers: timer_create(107), timer_settime(110),
// timer_gettime(108), timer_getoverrun(109) and timer_delete(111) with
// 64-byte sigevent parsing, timer-id low-word write, disarm/get and validation.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro SETTIME id, flags, newp, oldp
    mov x0, \id
    mov x1, \flags
    mov x2, \newp
    mov x3, \oldp
    mov x8, #110
    svc #0
.endm
.macro GETTIME id, curr
    mov x0, \id
    mov x1, \curr
    mov x8, #108
    svc #0
.endm

_start:
    // Invalid clock and sigevent fields.
    mov x0, #99
    ADDR x1, sevp_none
    ADDR x2, tid_buf
    mov x8, #107
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #1
    ADDR x1, sevp_bad_notify
    ADDR x2, tid_buf
    mov x8, #107
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #1
    ADDR x1, sevp_bad_signo
    ADDR x2, tid_buf
    mov x8, #107
    svc #0
    cmn x0, #22
    b.ne fail

    // Create a SIGEV_NONE timer; only the low 32-bit timer id word is written.
    mov x0, #1
    ADDR x1, sevp_none
    ADDR x2, tid_buf
    mov x8, #107
    svc #0
    cbnz x0, fail
    ADDR x9, tid_buf
    ldr x19, [x9]
    lsr x1, x19, #32
    mov w2, #0x1111
    movk w2, #0x1111, lsl #16
    cmp x1, x2
    b.ne fail
    ldr w20, [x9]
    cbz w20, fail

    // Null gettime pointer and disarmed gettime.
    mov x0, x20
    mov x1, #0
    mov x8, #108
    svc #0
    cmn x0, #14
    b.ne fail
    ADDR x1, curbuf
    mov x0, x20
    mov x8, #108
    svc #0
    cbnz x0, fail
    ADDR x9, curbuf
    ldr x1, [x9]
    cbnz x1, fail
    ldr x1, [x9, #16]
    cbnz x1, fail

    // Arm then disarm; old-value buffer is written and final gettime is zero.
    ADDR x2, spec_one
    ADDR x3, oldbuf
    mov x0, x20
    mov x1, #0
    mov x2, x2
    mov x3, x3
    mov x8, #110
    svc #0
    cbnz x0, fail
    ADDR x9, oldbuf
    ldr x1, [x9]
    cbnz x1, fail
    ldr x1, [x9, #16]
    cbnz x1, fail
    ADDR x1, curbuf
    mov x0, x20
    mov x8, #108
    svc #0
    cbnz x0, fail
    mov x0, x20
    mov x8, #109
    svc #0
    cbnz x0, fail
    ADDR x2, spec_zero
    ADDR x3, oldbuf
    mov x0, x20
    mov x1, #0
    mov x2, x2
    mov x3, x3
    mov x8, #110
    svc #0
    cbnz x0, fail
    ADDR x1, curbuf
    mov x0, x20
    mov x8, #108
    svc #0
    cbnz x0, fail
    ADDR x9, curbuf
    ldr x1, [x9]
    cbnz x1, fail
    ldr x1, [x9, #16]
    cbnz x1, fail

    // Delete once succeeds; repeated delete/get on the id returns EINVAL.
    mov x0, x20
    mov x8, #111
    svc #0
    cbnz x0, fail
    mov x0, x20
    mov x8, #111
    svc #0
    cmn x0, #22
    b.ne fail
    ADDR x1, curbuf
    mov x0, x20
    mov x8, #108
    svc #0
    cmn x0, #22
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #66
    mov x8, #94
    svc #0

.section .data
.balign 8
sevp_none:
    .quad 0x1234
    .word 0
    .word 1
    .space 48
sevp_bad_notify:
    .quad 0
    .word 14
    .word 3
    .space 48
sevp_bad_signo:
    .quad 0
    .word 64
    .word 0
    .space 48
spec_zero:
    .quad 0
    .quad 0
    .quad 0
    .quad 0
spec_one:
    .quad 0
    .quad 0
    .quad 1
    .quad 0
.balign 8
tid_buf: .quad 0x1111111122222222
curbuf: .space 32
oldbuf: .space 32
