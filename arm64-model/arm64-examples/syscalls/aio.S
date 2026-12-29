// SPDX-License-Identifier: Apache-2.0
// Exercises legacy AIO: io_setup(0), io_destroy(1), io_submit(2),
// io_cancel(3), io_getevents(4), io_pgetevents(292) and
// io_pgetevents_time64(416): iocb validation, completion queue, event copies.
// Self-skips on QEMU when AIO is unavailable.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro IOSETUP nr, ctx
    mov x0, #\nr
    ADDR x1, \ctx
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #0
    svc #0
.endm
.macro IOSUBMIT ctx, nr, iocbs
    mov x0, #\ctx
    mov x1, #\nr
    ADDR x2, \iocbs
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #2
    svc #0
.endm

_start:
    // io_setup creates context 1; repeated setup with non-zero ctx_ptr fails.
    IOSETUP 8, ctx_ptr
    cmn x0, #38
    b.eq skip
    cbnz x0, fail
    ADDR x9, ctx_ptr
    ldr x1, [x9]
    cmp x1, #1
    b.ne fail
    IOSETUP 8, ctx_ptr
    cmn x0, #22
    b.ne fail
    // io_setup validation: zero nr and null ctx pointer.
    mov x0, #0
    ADDR x1, ctx_ptr2
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #0
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #8
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #0
    svc #0
    cmn x0, #14
    b.ne fail

    // io_submit two iocbs (PREAD + NOOP) and read two events.
    IOSUBMIT 1, 2, iocbpp1
    cmp x0, #2
    b.ne fail
    mov x0, #1
    mov x1, #0
    mov x2, #2
    ADDR x3, events
    mov x4, #0
    mov x5, #0
    mov x8, #4
    svc #0
    cmp x0, #2
    b.ne fail
    ADDR x9, events
    ldr x1, [x9]
    mov x2, #0x1111
    cmp x1, x2
    b.ne fail
    ldr x1, [x9, #16]
    mov x2, #128
    cmp x1, x2
    b.ne fail
    ldr x1, [x9, #32]
    mov x2, #0x2222
    cmp x1, x2
    b.ne fail
    // Queue is now empty.
    mov x0, #1
    mov x1, #0
    mov x2, #2
    ADDR x3, events
    mov x4, #0
    mov x5, #0
    mov x8, #4
    svc #0
    cbnz x0, fail

    // io_submit one, then io_pgetevents consumes it.
    IOSUBMIT 1, 1, iocbpp1
    cmp x0, #1
    b.ne fail
    mov x0, #1
    mov x1, #0
    mov x2, #1
    ADDR x3, events
    mov x4, #0
    mov x5, #0
    mov x8, #292
    svc #0
    cmp x0, #1
    b.ne fail
    // io_pgetevents_time64 alias.
    IOSUBMIT 1, 1, iocbpp1
    cmp x0, #1
    b.ne fail
    mov x0, #1
    mov x1, #0
    mov x2, #1
    ADDR x3, events
    mov x4, #0
    mov x5, #0
    mov x8, #416
    svc #0
    cmp x0, #1
    b.ne fail

    // io_cancel removes event, writes result; repeated cancel EAGAIN.
    IOSUBMIT 1, 1, iocbpp1
    cmp x0, #1
    b.ne fail
    mov x0, #1
    ADDR x1, iocb1
    ADDR x2, cancel_result
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #3
    svc #0
    cbnz x0, fail
    ADDR x9, cancel_result
    ldr x1, [x9]
    mov x2, #0x1111
    cmp x1, x2
    b.ne fail
    ldr x1, [x9, #16]
    mov x2, #128
    cmp x1, x2
    b.ne fail
    mov x0, #1
    ADDR x1, iocb1
    ADDR x2, cancel_result
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #3
    svc #0
    cmn x0, #11
    b.ne fail

    // io_submit validation errors.
    mov x0, #99
    mov x1, #1
    ADDR x2, iocbpp1
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #2
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #1
    mov x1, #1
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #2
    svc #0
    cmn x0, #14
    b.ne fail
    IOSUBMIT 1, 1, iocbpp_null
    cmn x0, #14
    b.ne fail
    IOSUBMIT 1, 1, iocbpp_badop
    cmn x0, #22
    b.ne fail
    IOSUBMIT 1, 1, iocbpp_badflags
    cmn x0, #22
    b.ne fail
    IOSUBMIT 1, 1, iocbpp_badbuf
    cmn x0, #14
    b.ne fail

    // io_getevents validation errors.
    mov x0, #99
    mov x1, #0
    mov x2, #1
    ADDR x3, events
    mov x4, #0
    mov x5, #0
    mov x8, #4
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #1
    mov x1, #3
    mov x2, #2
    ADDR x3, events
    mov x4, #0
    mov x5, #0
    mov x8, #4
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #1
    mov x1, #0
    mov x2, #1
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #4
    svc #0
    cmn x0, #14
    b.ne fail
    mov x0, #1
    mov x1, #0
    mov x2, #1
    ADDR x3, events
    ADDR x4, bad_timeout
    mov x5, #0
    mov x8, #4
    svc #0
    cmn x0, #22
    b.ne fail

    // io_destroy removes context; subsequent operations fail EINVAL.
    mov x0, #1
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #1
    svc #0
    cbnz x0, fail
    mov x0, #1
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #1
    svc #0
    cmn x0, #22
    b.ne fail
    IOSUBMIT 1, 1, iocbpp1
    cmn x0, #22
    b.ne fail
    // New setup yields context 2.
    IOSETUP 4, ctx_ptr2
    cbnz x0, fail
    ADDR x9, ctx_ptr2
    ldr x1, [x9]
    cmp x1, #2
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
ctx_ptr: .quad 0
ctx_ptr2: .quad 0
iocb1:
    .quad 0x1111
    .word 0, 0
    .word 0
    .word 3
    .quad 0x4000
    .quad 128
    .quad 0
    .quad 0
    .word 0, 0
iocb2:
    .quad 0x2222
    .word 0, 0
    .word 6
    .word 0
    .quad 0
    .quad 0
    .quad 0
    .quad 0
    .word 0, 0
iocb_badop:
    .quad 0x3333
    .word 0, 0
    .word 4
    .word 0
    .quad 0
    .quad 0
    .quad 0
    .quad 0
    .word 0, 0
iocb_badflags:
    .quad 0x4444
    .word 0, 0
    .word 0
    .word 0
    .quad 0
    .quad 0
    .quad 0
    .quad 0
    .word 8, 0
iocb_badbuf:
    .quad 0x5555
    .word 0, 0
    .word 0
    .word 0
    .quad 0
    .quad 16
    .quad 0
    .quad 0
    .word 0, 0
.balign 8
iocbpp1: .quad iocb1, iocb2
iocbpp_null: .quad 0
iocbpp_badop: .quad iocb_badop
iocbpp_badflags: .quad iocb_badflags
iocbpp_badbuf: .quad iocb_badbuf
bad_timeout: .quad 1, 1000000000
.balign 8
events: .space 64
cancel_result: .space 32
