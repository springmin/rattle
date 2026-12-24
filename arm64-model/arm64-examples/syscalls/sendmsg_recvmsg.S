// SPDX-License-Identifier: Apache-2.0
// Exercises sendmsg(211)/recvmsg(212): msghdr/iovec scatter-gather,
// AF_UNIX source-name length, zero-iov send and invalid message/fd paths.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm

_start:
    // socketpair(AF_UNIX, SOCK_STREAM, 0, sv) -> fds 3 and 4.
    mov x0, #1
    mov x1, #0x801
    mov x2, #0
    ADDR x3, sv
    mov x8, #199
    svc #0
    cbnz x0, fail
    ADDR x9, sv
    ldr w19, [x9, #0]
    ldr w20, [x9, #4]
    cmp w19, #3
    b.ne fail
    cmp w20, #4
    b.ne fail

    // iov_send: "hel" (3) + "lo" (2).
    ADDR x9, iov_send
    ADDR x10, msg_hel
    str x10, [x9, #0]
    mov x10, #3
    str x10, [x9, #8]
    ADDR x10, msg_lo
    str x10, [x9, #16]
    mov x10, #2
    str x10, [x9, #24]
    // iov_recv: 2-byte + 3-byte buffers.
    ADDR x9, iov_recv
    ADDR x10, recv_buf0
    str x10, [x9, #0]
    mov x10, #2
    str x10, [x9, #8]
    ADDR x10, recv_buf1
    str x10, [x9, #16]
    mov x10, #3
    str x10, [x9, #24]
    // msg_send and msg_recv iov pointers/counts.
    ADDR x9, msg_send
    ADDR x10, iov_send
    str x10, [x9, #16]
    mov x10, #2
    str x10, [x9, #24]
    ADDR x9, msg_recv
    ADDR x10, iov_recv
    str x10, [x9, #16]
    mov x10, #2
    str x10, [x9, #24]

    // sendmsg 5 bytes and recvmsg them across two iovecs.
    mov x0, x19
    ADDR x1, msg_send
    mov x2, #0
    mov x8, #211
    svc #0
    cmp x0, #5
    b.ne fail
    mov x0, x20
    ADDR x1, msg_recv
    mov x2, #0
    mov x8, #212
    svc #0
    cmp x0, #5
    b.ne fail
    ADDR x9, recv_buf0
    ldrh w1, [x9, #0]
    movz w2, #0x6568
    cmp w1, w2
    b.ne fail
    ADDR x9, recv_buf1
    ldrh w1, [x9, #0]
    movz w2, #0x6C6C
    cmp w1, w2
    b.ne fail
    ldrb w1, [x9, #2]
    cmp w1, #111
    b.ne fail
    // Empty queue -> EAGAIN.
    mov x0, x20
    ADDR x1, msg_recv
    mov x2, #0
    mov x8, #212
    svc #0
    cmn x0, #11
    b.ne fail

    // Zero-iovec sendmsg succeeds with 0.
    mov x0, x19
    ADDR x1, msg_zero
    mov x2, #0
    mov x8, #211
    svc #0
    cbnz x0, fail

    // Rewrite send iovec to "xy" and recvmsg with source-name buffer.
    ADDR x9, iov_send
    ADDR x10, msg_xy
    str x10, [x9, #0]
    mov x10, #2
    str x10, [x9, #8]
    ADDR x9, msg_send
    mov x10, #1
    str x10, [x9, #24]
    mov x0, x19
    ADDR x1, msg_send
    mov x2, #0
    mov x8, #211
    svc #0
    cmp x0, #2
    b.ne fail
    mov w10, #0xAAAA
    ADDR x9, src_buf
    strh w10, [x9, #0]
    ADDR x9, msg_recv
    ADDR x10, src_buf
    str x10, [x9, #0]
    mov w10, #16
    str w10, [x9, #8]
    mov x0, x20
    ADDR x1, msg_recv
    mov x2, #0
    mov x8, #212
    svc #0
    cmp x0, #2
    b.ne fail
    ADDR x9, recv_buf0
    ldrh w1, [x9, #0]
    movz w2, #0x7978
    cmp w1, w2
    b.ne fail
    ADDR x9, msg_recv
    ldr w1, [x9, #8]
    cbnz w1, fail
    ldr w1, [x9, #48]
    cbnz w1, fail
    ldr x1, [x9, #40]
    cbnz x1, fail
    ADDR x9, src_buf
    ldrh w1, [x9, #0]
    movz w2, #0xAAAA
    cmp w1, w2
    b.ne fail

    // NULL msghdr -> EFAULT on both calls.
    mov x0, x19
    mov x1, #0
    mov x2, #0
    mov x8, #211
    svc #0
    cmn x0, #14
    b.ne fail
    mov x0, x20
    mov x1, #0
    mov x2, #0
    mov x8, #212
    svc #0
    cmn x0, #14
    b.ne fail

    // Bad fd -> EBADF.
    mov x0, #99
    ADDR x1, msg_send
    mov x2, #0
    mov x8, #211
    svc #0
    cmn x0, #9
    b.ne fail
    mov x0, #99
    ADDR x1, msg_recv
    mov x2, #0
    mov x8, #212
    svc #0
    cmn x0, #9
    b.ne fail

    // Unconnected AF_INET socket recvmsg -> ENOTCONN.
    mov x0, #2
    mov x1, #1
    mov x2, #0
    mov x8, #198
    svc #0
    cmp x0, #5
    b.ne fail
    mov x0, x0
    ADDR x1, msg_recv
    mov x2, #0
    mov x8, #212
    svc #0
    cmn x0, #107
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #88
    mov x8, #94
    svc #0
.data
msg_hel: .ascii "hel"
msg_lo: .ascii "lo"
msg_xy: .ascii "xy"
.balign 16
iov_send: .space 32
iov_recv: .space 32
msg_send: .space 56
msg_recv: .space 56
msg_zero: .space 56
recv_buf0: .space 8
recv_buf1: .space 8
src_buf: .space 16
sv: .space 8
