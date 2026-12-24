// SPDX-License-Identifier: Apache-2.0
// Exercises sendto(206) and recvfrom(207): stream socketpair transfer,
// zero-length send/recv, source sockaddr reporting, EFAULT/ENOTCONN and
// shutdown behavior.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm

_start:
    // socketpair(AF_UNIX, SOCK_STREAM, 0, sv) -> fds 3 and 4.
    mov x0, #1
    mov x1, #1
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

    // sendto "hello" and recvfrom it back.
    mov x0, x19
    ADDR x1, msg_hello
    mov x2, #5
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #206
    svc #0
    cmp x0, #5
    b.ne fail
    mov x0, x20
    ADDR x1, recv_buf
    mov x2, #5
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #207
    svc #0
    cmp x0, #5
    b.ne fail
    ADDR x9, recv_buf
    ldr w1, [x9, #0]
    movz w2, #0x6568
    movk w2, #0x6C6C, lsl #16
    cmp w1, w2
    b.ne fail
    ldrb w1, [x9, #4]
    cmp w1, #'o'
    b.ne fail

    // Zero-length send succeeds; zero-length recv with queued data returns 0.
    mov x0, x19
    ADDR x1, msg_hello
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #206
    svc #0
    cbnz x0, fail
    mov x0, x19
    ADDR x1, msg_abc
    mov x2, #3
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #206
    svc #0
    cmp x0, #3
    b.ne fail
    mov x0, x20
    ADDR x1, recv_buf
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #207
    svc #0
    cbnz x0, fail
    mov x0, x20
    ADDR x1, recv_buf
    mov x2, #3
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #207
    svc #0
    cmp x0, #3
    b.ne fail
    ADDR x9, recv_buf
    ldrb w1, [x9, #0]
    cmp w1, #'a'
    b.ne fail
    ldrb w1, [x9, #2]
    cmp w1, #'c'
    b.ne fail

    // recvfrom reports AF_UNIX source family and 2-byte address length.
    mov x0, x19
    ADDR x1, msg_xy
    mov x2, #2
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #206
    svc #0
    cmp x0, #2
    b.ne fail
    mov w1, #16
    ADDR x9, addrlen_buf
    str w1, [x9, #0]
    mov w1, #0xAAAA
    ADDR x9, sockaddr_buf
    strh w1, [x9, #0]
    mov x0, x20
    ADDR x1, recv_buf
    mov x2, #2
    mov x3, #0
    ADDR x4, sockaddr_buf
    ADDR x5, addrlen_buf
    mov x8, #207
    svc #0
    cmp x0, #2
    b.ne fail
    ADDR x9, recv_buf
    ldrb w1, [x9, #0]
    cmp w1, #'x'
    b.ne fail
    ADDR x9, sockaddr_buf
    ldrh w1, [x9, #0]
    movz w2, #0xAAAA
    cmp w1, w2
    b.ne fail
    ADDR x9, addrlen_buf
    ldr w1, [x9, #0]
    cbnz w1, fail

    // Non-null source address with null addrlen pointer -> EFAULT.
    mov x0, x19
    ADDR x1, msg_hello
    mov x2, #1
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #206
    svc #0
    cmp x0, #1
    b.ne fail
    mov x0, x20
    ADDR x1, recv_buf
    mov x2, #1
    mov x3, #0
    ADDR x4, sockaddr_buf
    mov x5, #0
    mov x8, #207
    svc #0
    cmn x0, #14
    b.ne fail
    // Drain the byte after the failed call.
    mov x0, x20
    ADDR x1, recv_buf
    mov x2, #1
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #207
    svc #0
    cmp x0, #1
    b.ne fail

    // Unconnected AF_INET stream socket -> ENOTCONN for both operations.
    mov x0, #2
    mov x1, #1
    mov x2, #0
    mov x8, #198
    svc #0
    cmp x0, #5
    b.ne fail
    mov x21, x0
    mov x0, x21
    ADDR x1, recv_buf
    mov x2, #5
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #207
    svc #0
    cmn x0, #107
    b.ne fail

    // Bad descriptors -> EBADF; shutdown write/read behavior.
    mov x0, #99
    ADDR x1, msg_hello
    mov x2, #1
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #206
    svc #0
    cmn x0, #9
    b.ne fail
    mov x0, #99
    ADDR x1, recv_buf
    mov x2, #1
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #207
    svc #0
    cmn x0, #9
    b.ne fail
    mov x0, x19
    mov x1, #1
    mov x8, #210
    svc #0
    cbnz x0, fail
    mov x0, x19
    ADDR x1, msg_hello
    mov x2, #1
    mov x3, #0x4000
    mov x4, #0
    mov x5, #0
    mov x8, #206
    svc #0
    cmn x0, #32
    b.ne fail
    mov x0, x20
    mov x1, #0
    mov x8, #210
    svc #0
    cbnz x0, fail
    mov x0, x20
    ADDR x1, recv_buf
    mov x2, #5
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #207
    svc #0
    cbnz x0, fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #87
    mov x8, #94
    svc #0
.data
msg_hello: .ascii "hello"
msg_abc: .ascii "abc"
msg_xy: .ascii "xy"
.balign 16
recv_buf: .space 16
sv: .space 8
sockaddr_buf: .space 16
addrlen_buf: .space 8
