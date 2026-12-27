// SPDX-License-Identifier: Apache-2.0
// Exercises sendmmsg(269) and recvmmsg(243): 64-byte mmsghdr vectors with
// msg_len updates, multi-message gather/scatter, partial-prefix returns,
// zero-vlen and invalid-fd behavior.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm

_start:
    // AF_UNIX SOCK_STREAM|SOCK_NONBLOCK socketpair -> two connected fds.
    mov x0, #1
    mov x1, #0x801
    mov x2, #0
    ADDR x3, fd_sock
    mov x8, #199
    svc #0
    cbnz x0, fail
    ADDR x9, fd_sock
    ldr w19, [x9, #0]
    ldr w20, [x9, #4]

    // Zero-vlen calls succeed without touching descriptors.
    mov x0, x19
    ADDR x1, send_vec
    mov x2, #0
    mov x3, #0
    mov x8, #269
    svc #0
    cbnz x0, fail
    mov x0, x20
    ADDR x1, recv_vec
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x8, #243
    svc #0
    cbnz x0, fail

    // Invalid descriptor validation.
    mov x0, #99
    ADDR x1, send_vec
    mov x2, #1
    mov x3, #0
    mov x8, #269
    svc #0
    cmn x0, #9
    b.ne fail
    mov x0, #99
    ADDR x1, recv_vec
    mov x2, #1
    mov x3, #0
    mov x4, #0
    mov x8, #243
    svc #0
    cmn x0, #9
    b.ne fail

    // sendmmsg sends "AB" and "CDE" in one call and writes msg_len fields.
    mov x0, x19
    ADDR x1, send_vec
    mov x2, #2
    mov x3, #0
    mov x8, #269
    svc #0
    cmp x0, #2
    b.ne fail
    ADDR x9, send_vec
    ldr w1, [x9, #56]
    cmp w1, #2
    b.ne fail
    ldr w1, [x9, #120]
    cmp w1, #3
    b.ne fail

    // recvmmsg receives both messages, splitting bytes 2+3.
    mov x0, x20
    ADDR x1, recv_vec
    mov x2, #2
    mov x3, #0
    mov x4, #0
    mov x8, #243
    svc #0
    cmp x0, #2
    b.ne fail
    ADDR x9, recv_vec
    ldr w1, [x9, #56]
    cmp w1, #2
    b.ne fail
    ldr w1, [x9, #120]
    cmp w1, #3
    b.ne fail
    ADDR x9, recv_buf0
    ldrb w1, [x9]
    cmp w1, #65
    b.ne fail
    ldrb w1, [x9, #1]
    cmp w1, #66
    b.ne fail
    ADDR x9, recv_buf1
    ldrb w1, [x9]
    cmp w1, #67
    b.ne fail
    ldrb w1, [x9, #1]
    cmp w1, #68
    b.ne fail
    ldrb w1, [x9, #2]
    cmp w1, #69
    b.ne fail

    // Empty queue: first recvmsg error is returned as -EAGAIN.
    mov x0, x20
    ADDR x1, recv_vec
    mov x2, #2
    mov x3, #0
    mov x4, #0
    mov x8, #243
    svc #0
    cmn x0, #11
    b.ne fail

    // One queued message then recvmmsg(vlen=2) returns partial count 1.
    mov x0, x19
    ADDR x1, send_vec
    mov x2, #1
    mov x3, #0
    mov x8, #269
    svc #0
    cmp x0, #1
    b.ne fail
    mov x0, x20
    ADDR x1, recv_vec
    mov x2, #2
    mov x3, #0
    mov x4, #0
    mov x8, #243
    svc #0
    cmp x0, #1
    b.ne fail
    ADDR x9, recv_vec
    ldr w1, [x9, #56]
    cmp w1, #2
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
iov_send0:
    .quad data_ab
    .quad 2
iov_send1:
    .quad data_cde
    .quad 3
iov_recv0:
    .quad recv_buf0
    .quad 2
iov_recv1:
    .quad recv_buf1
    .quad 3
send_vec:
    .quad 0
    .quad 0
    .quad iov_send0
    .quad 1
    .quad 0
    .quad 0
    .quad 0
    .word 0
    .word 0
    .quad 0
    .quad 0
    .quad iov_send1
    .quad 1
    .quad 0
    .quad 0
    .quad 0
    .word 0
    .word 0
recv_vec:
    .quad 0
    .quad 0
    .quad iov_recv0
    .quad 1
    .quad 0
    .quad 0
    .quad 0
    .word 0
    .word 0
    .quad 0
    .quad 0
    .quad iov_recv1
    .quad 1
    .quad 0
    .quad 0
    .quad 0
    .word 0
    .word 0
data_ab: .ascii "AB"
data_cde: .ascii "CDE"
.balign 8
recv_buf0: .space 8
recv_buf1: .space 8
fd_sock: .space 8
