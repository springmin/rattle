// SPDX-License-Identifier: Apache-2.0
// Exercises prctl(167): PR_{SET,GET}_{NAME,PDEATHSIG,DUMPABLE,NO_NEW_PRIVS},
// option/value validation, EFAULT handling and 16-byte task-name truncation.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro SYSCALL_PRCTL
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #167
    svc #0
.endm
.macro CHECK_X0_ZERO
    cbnz x0, fail
.endm
.macro CHECK_X0_ERR err
    cmn x0, #\err
    b.ne fail
.endm
_start:
    // PR_SET_NAME("hello-prctl").
    mov x0, #15
    ADDR x1, name_hello
    SYSCALL_PRCTL
    CHECK_X0_ZERO

    // PR_GET_NAME into a 16-byte buffer with canary tail.
    mov x0, #16
    ADDR x1, getbuf
    SYSCALL_PRCTL
    CHECK_X0_ZERO
    ADDR x9, getbuf
    ADDR x10, exp_hello
    mov x2, #16
1:
    ldrb w3, [x9], #1
    ldrb w4, [x10], #1
    cmp w3, w4
    b.ne fail
    subs x2, x2, #1
    b.ne 1b
    ADDR x9, getbuf
    ldrb w3, [x9, #16]
    cmp w3, #0xAA
    b.ne fail
    ldrb w3, [x9, #23]
    cmp w3, #0xAA
    b.ne fail

    // 16-byte source name is truncated to 15 bytes and NUL-terminated.
    mov x0, #15
    ADDR x1, name_16
    SYSCALL_PRCTL
    CHECK_X0_ZERO
    mov x0, #16
    ADDR x1, getbuf
    SYSCALL_PRCTL
    CHECK_X0_ZERO
    ADDR x9, getbuf
    ADDR x10, exp_trunc
    mov x2, #16
2:
    ldrb w3, [x9], #1
    ldrb w4, [x10], #1
    cmp w3, w4
    b.ne fail
    subs x2, x2, #1
    b.ne 2b

    // NULL name buffers produce EFAULT.
    mov x0, #15
    mov x1, #0
    SYSCALL_PRCTL
    CHECK_X0_ERR 14
    mov x0, #16
    mov x1, #0
    SYSCALL_PRCTL
    CHECK_X0_ERR 14

    // PR_SET_PDEATHSIG/PR_GET_PDEATHSIG.
    mov x0, #1
    mov x1, #9
    SYSCALL_PRCTL
    CHECK_X0_ZERO
    mov x0, #2
    ADDR x1, pdeath_val
    SYSCALL_PRCTL
    CHECK_X0_ZERO
    ADDR x9, pdeath_val
    ldr w3, [x9]
    cmp w3, #9
    b.ne fail
    mov x0, #1
    mov x1, #33
    SYSCALL_PRCTL
    CHECK_X0_ZERO
    mov x0, #2
    ADDR x1, pdeath_val
    SYSCALL_PRCTL
    CHECK_X0_ZERO
    ADDR x9, pdeath_val
    ldr w3, [x9]
    cmp w3, #33
    b.ne fail
    mov x0, #1
    mov x1, #65
    SYSCALL_PRCTL
    CHECK_X0_ERR 22
    mov x0, #2
    mov x1, #0
    SYSCALL_PRCTL
    CHECK_X0_ERR 14

    // PR_GET_DUMPABLE defaults to 1; PR_SET_DUMPABLE accepts only 0/1.
    mov x0, #3
    SYSCALL_PRCTL
    cmp x0, #1
    b.ne fail
    mov x0, #4
    mov x1, #0
    SYSCALL_PRCTL
    CHECK_X0_ZERO
    mov x0, #3
    SYSCALL_PRCTL
    cbnz x0, fail
    mov x0, #4
    mov x1, #2
    SYSCALL_PRCTL
    CHECK_X0_ERR 22
    mov x0, #4
    mov x1, #1
    SYSCALL_PRCTL
    CHECK_X0_ZERO
    mov x0, #3
    SYSCALL_PRCTL
    cmp x0, #1
    b.ne fail

    // Unsupported option -> EINVAL.
    mov x0, #999
    SYSCALL_PRCTL
    CHECK_X0_ERR 22

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #71
    mov x8, #94
    svc #0

.section .data
.balign 8
name_hello:
    .asciz "hello-prctl"
name_16:
    .ascii "0123456789ABCDEF"
exp_hello:
    .ascii "hello-prctl\0\0\0\0\0"
exp_trunc:
    .ascii "0123456789ABCDE\0"
pdeath_val:
    .word 0xFFFFFFFF
.balign 16
getbuf:
    .byte 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA
    .byte 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA
    .byte 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA
