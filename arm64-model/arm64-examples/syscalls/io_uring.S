// SPDX-License-Identifier: Apache-2.0
// Exercises io_uring core: setup params/flags/cq validation and ring fd
// creation, enter submission accounting, and register/unregister of buffers,
// files and eventfd; self-skips on QEMU user mode ENOSYS.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro SETUP entries, params
    mov x0, #\entries
    ADDR x1, \params
    mov x8, #425
    svc #0
.endm
.macro ENTER fd, submit, complete, flags, sig, sigsz
    mov x0, \fd
    mov x1, #\submit
    mov x2, #\complete
    mov x3, #\flags
    mov x4, #\sig
    mov x5, #\sigsz
    mov x8, #426
    svc #0
.endm
.macro REGISTER fd, op, arg, nr
    mov x0, \fd
    mov x1, #\op
    ADDR x2, \arg
    mov x3, #\nr
    mov x8, #427
    svc #0
.endm

_start:
    // Validation before ring creation; ENOSYS self-skips on QEMU.
    SETUP 0, params_good
    cmn x0, #38
    b.eq skip
    cmn x0, #22
    b.ne fail
    SETUP 32769, params_good
    cmn x0, #22
    b.ne fail
    mov x0, #4
    mov x1, #0
    mov x8, #425
    svc #0
    cmn x0, #14
    b.ne fail
    SETUP 4, params_bad
    cmn x0, #22
    b.ne fail
    SETUP 4, params_cqbad
    cmn x0, #22
    b.ne fail

    // Successful setup -> fd 3; sq_entries=4, cq_entries=8, features=1.
    SETUP 4, params_good
    cmp x0, #3
    b.ne fail
    mov x19, x0
    ADDR x2, params_good
    ldr w1, [x2]
    cmp w1, #4
    b.ne fail
    ldr w1, [x2, #4]
    cmp w1, #8
    b.ne fail
    ldr w1, [x2, #8]
    cbnz w1, fail
    ldr w1, [x2, #20]
    cmp w1, #1
    b.ne fail

    // Enter: submit 3 succeeds; bad flags/sig/limits/fds fail.
    ENTER x19, 3, 8, 0, 0, 0
    cmp x0, #3
    b.ne fail
    ENTER x19, 5, 0, 0, 0, 0
    cmn x0, #22
    b.ne fail
    ENTER x19, 1, 9, 0, 0, 0
    cmn x0, #22
    b.ne fail
    ENTER x19, 1, 0, 16, 0, 0
    cmn x0, #22
    b.ne fail
    ENTER x19, 1, 0, 0, 1, 0
    cmn x0, #22
    b.ne fail
    mov x0, #99
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #426
    svc #0
    cmn x0, #9
    b.ne fail
    mov x0, #0
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #426
    svc #0
    cmn x0, #9
    b.ne fail

    // Register/unregister buffers and files.
    REGISTER x19, 0, reg_arg, 2
    cbnz x0, fail
    mov x0, x19
    mov x1, #0
    mov x2, #0
    mov x3, #2
    mov x8, #427
    svc #0
    cmn x0, #14
    b.ne fail
    mov x0, x19
    mov x1, #0
    ADDR x2, reg_arg
    mov x3, #0
    mov x8, #427
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, x19
    mov x1, #0
    ADDR x2, reg_arg
    mov x3, #1025
    mov x8, #427
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, x19
    mov x1, #1
    mov x2, #0
    mov x3, #1
    mov x8, #427
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, x19
    mov x1, #1
    mov x2, #0
    mov x3, #0
    mov x8, #427
    svc #0
    cbnz x0, fail
    REGISTER x19, 2, reg_arg, 1
    cbnz x0, fail
    mov x0, x19
    mov x1, #2
    mov x2, #0
    mov x3, #1
    mov x8, #427
    svc #0
    cmn x0, #14
    b.ne fail
    mov x0, x19
    mov x1, #3
    mov x2, #0
    mov x3, #0
    mov x8, #427
    svc #0
    cbnz x0, fail
    mov x0, x19
    mov x1, #6
    mov x2, #0
    mov x3, #0
    mov x8, #427
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #0
    mov x1, #0
    ADDR x2, reg_arg
    mov x3, #2
    mov x8, #427
    svc #0
    cmn x0, #9
    b.ne fail
    mov x0, #99
    mov x1, #0
    ADDR x2, reg_arg
    mov x3, #2
    mov x8, #427
    svc #0
    cmn x0, #9
    b.ne fail

    // Create eventfd (fd 4) and register/unregister it with the ring.
    mov x0, #0
    mov x1, #0
    mov x8, #19
    svc #0
    cmp x0, #4
    b.ne fail
    ADDR x2, evarg
    str w0, [x2]
    REGISTER x19, 4, evarg, 1
    cbnz x0, fail
    mov x0, x19
    mov x1, #4
    ADDR x2, evarg
    mov x3, #0
    mov x8, #427
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, x19
    mov x1, #4
    mov x2, #0
    mov x3, #1
    mov x8, #427
    svc #0
    cmn x0, #14
    b.ne fail
    REGISTER x19, 4, evwrong, 1
    cmn x0, #9
    b.ne fail
    REGISTER x19, 4, evmissing, 1
    cmn x0, #9
    b.ne fail
    mov x0, x19
    mov x1, #5
    mov x2, #0
    mov x3, #0
    mov x8, #427
    svc #0
    cbnz x0, fail

    // Explicit cqsize=16 setup -> fd 5 (ring id 2).
    SETUP 4, params_cq
    cmp x0, #5
    b.ne fail
    ADDR x2, params_cq
    ldr w1, [x2, #4]
    cmp w1, #16
    b.ne fail
    ldr w1, [x2, #20]
    cmp w1, #1
    b.ne fail

    // Disabled ring setup -> fd 6; enter returns EINVAL.
    SETUP 4, params_dis
    cmp x0, #6
    b.ne fail
    mov x20, x0
    ENTER x20, 0, 0, 0, 0, 0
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
params_good: .word 1, 7, 0
    .zero 108
params_bad: .word 1, 7, 0x20000
    .zero 108
params_cqbad: .word 1, 3, 8
    .zero 108
params_cq: .word 1, 16, 8
    .zero 108
params_dis: .word 1, 7, 64
    .zero 108
.balign 8
reg_arg: .quad 0, 0
evarg: .word 0
evwrong: .word 0
evmissing: .word 99
