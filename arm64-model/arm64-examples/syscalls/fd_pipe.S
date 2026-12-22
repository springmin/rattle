// SPDX-License-Identifier: Apache-2.0
// Exercises the per-process fd table in arm64-run: pipe2, close, dup/dup3,
// read/write/writev/readv on pipes, EOF/EPIPE and cross-process blocking read.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm

_start:
    sub sp, sp, #64

    // Basic pipe2/write/read/EOF/close.
    ADDR x0, fd_pair
    mov x1, #0
    mov x8, #59
    svc #0
    cbnz x0, fail
    ADDR x9, fd_pair
    ldr w19, [x9, #0]
    ldr w20, [x9, #4]
    cmp w19, #3
    b.ne fail
    cmp w20, #4
    b.ne fail
    mov x0, x20
    ADDR x1, msg_hello
    mov x2, #5
    mov x8, #64
    svc #0
    cmp x0, #5
    b.ne fail
    mov x0, x19
    ADDR x1, buf_hello
    mov x2, #5
    mov x8, #63
    svc #0
    cmp x0, #5
    b.ne fail
    ADDR x9, buf_hello
    ldr w1, [x9]
    mov w2, #0x6568
    movk w2, #0x6c6c, lsl #16
    cmp w1, w2
    b.ne fail
    ldrb w1, [x9, #4]
    cmp w1, #0x6f
    b.ne fail
    mov x0, x20
    mov x8, #57
    svc #0
    cbnz x0, fail
    mov x0, x19
    ADDR x1, buf_hello
    mov x2, #5
    mov x8, #63
    svc #0
    cbnz x0, fail
    mov x0, x20
    ADDR x1, msg_hello
    mov x2, #1
    mov x8, #64
    svc #0
    cmn x0, #9
    b.ne fail
    mov x0, x19
    mov x8, #57
    svc #0
    cbnz x0, fail
    mov x0, x19
    mov x8, #57
    svc #0
    cmn x0, #9
    b.ne fail

    // dup shares a pipe endpoint; closing the original keeps it open.
    ADDR x0, fd_pair
    mov x1, #0
    mov x8, #59
    svc #0
    cbnz x0, fail
    ADDR x9, fd_pair
    ldr w19, [x9, #0]
    ldr w20, [x9, #4]
    mov x0, x20
    mov x8, #23
    svc #0
    cmp x0, #5
    b.ne fail
    mov x21, x0
    mov x0, x20
    mov x8, #57
    svc #0
    cbnz x0, fail
    mov x0, x21
    ADDR x1, msg_ab
    mov x2, #2
    mov x8, #64
    svc #0
    cmp x0, #2
    b.ne fail
    mov x0, x19
    ADDR x1, buf_ab
    mov x2, #2
    mov x8, #63
    svc #0
    cmp x0, #2
    b.ne fail
    ADDR x9, buf_ab
    ldrh w1, [x9]
    mov w2, #0x6261
    cmp w1, w2
    b.ne fail
    mov x0, x21
    mov x8, #57
    svc #0
    cbnz x0, fail
    mov x0, x19
    ADDR x1, buf_ab
    mov x2, #2
    mov x8, #63
    svc #0
    cbnz x0, fail
    mov x0, x19
    mov x8, #57
    svc #0
    cbnz x0, fail

    // dup3 validation: cloexec accepted, oldfd==newfd and bad flags EINVAL,
    // unknown oldfd EBADF.
    mov x0, #1
    mov x1, #7
    movz x2, #8, lsl #16
    mov x8, #24
    svc #0
    cmp x0, #7
    b.ne fail
    mov x0, #7
    mov x1, #7
    mov x2, #0
    mov x8, #24
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #1
    mov x1, #8
    mov x2, #0x400
    mov x8, #24
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #99
    mov x8, #23
    svc #0
    cmn x0, #9
    b.ne fail
    mov x0, #7
    mov x8, #57
    svc #0
    cbnz x0, fail

    // pipe2 flags: unknown flag EINVAL; O_CLOEXEC accepted.
    ADDR x0, fd_pair
    mov x1, #0x400
    mov x8, #59
    svc #0
    cmn x0, #22
    b.ne fail
    ADDR x0, fd_pair
    movz x1, #8, lsl #16
    mov x8, #59
    svc #0
    cbnz x0, fail
    ADDR x9, fd_pair
    ldr w19, [x9, #0]
    ldr w20, [x9, #4]
    mov x0, x19
    mov x8, #57
    svc #0
    cbnz x0, fail
    mov x0, x20
    mov x8, #57
    svc #0
    cbnz x0, fail

    // writev/readv scatter-gather on a pipe.
    ADDR x0, fd_pair
    mov x1, #0
    mov x8, #59
    svc #0
    cbnz x0, fail
    ADDR x9, fd_pair
    ldr w19, [x9, #0]
    ldr w20, [x9, #4]
    mov x0, x20
    ADDR x1, iov_w
    mov x2, #2
    mov x8, #66
    svc #0
    cmp x0, #6
    b.ne fail
    mov x0, x19
    ADDR x1, iov_r
    mov x2, #2
    mov x8, #65
    svc #0
    cmp x0, #6
    b.ne fail
    ADDR x9, buf_r1
    ldr w1, [x9]
    mov w2, #0x6f66
    movk w2, #0x6f, lsl #16
    cmp w1, w2
    b.ne fail
    ADDR x9, buf_r2
    ldr w1, [x9]
    mov w2, #0x6162
    movk w2, #0x72, lsl #16
    cmp w1, w2
    b.ne fail
    mov x0, x19
    mov x8, #57
    svc #0
    cbnz x0, fail
    // No readers remain: writing the pipe returns -EPIPE.
    mov x0, x20
    ADDR x1, msg_ab
    mov x2, #2
    mov x8, #64
    svc #0
    cmn x0, #32
    b.ne fail
    mov x0, x20
    mov x8, #57
    svc #0
    cbnz x0, fail

    // Cross-process pipe: child writes then closes; parent blocks in read and
    // sees data followed by EOF.
    ADDR x0, fd_pair
    mov x1, #0
    mov x8, #59
    svc #0
    cbnz x0, fail
    ADDR x9, fd_pair
    ldr w19, [x9, #0]
    ldr w20, [x9, #4]
    mov x0, #17
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x8, #220
    svc #0
    cbz x0, child_writer
    mov x21, x0
    mov x0, x20
    mov x8, #57
    svc #0
    cbnz x0, fail
    mov x0, x19
    ADDR x1, buf_pipe
    mov x2, #5
    mov x8, #63
    svc #0
    cmp x0, #5
    b.ne fail
    ADDR x9, buf_pipe
    ldr w1, [x9]
    mov w2, #0x6f77
    movk w2, #0x6c72, lsl #16
    cmp w1, w2
    b.ne fail
    ldrb w1, [x9, #4]
    cmp w1, #0x64
    b.ne fail
    mov x0, x19
    ADDR x1, buf_pipe
    mov x2, #5
    mov x8, #63
    svc #0
    cbnz x0, fail
    mov x0, x21
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x8, #260
    svc #0
    cmp x0, x21
    b.ne fail
    mov x0, x19
    mov x8, #57
    svc #0
    cbnz x0, fail

    mov x0, #0
    mov x8, #94
    svc #0

child_writer:
    mov x12, #100
delay:
    subs x12, x12, #1
    b.ne delay
    mov x0, x20
    ADDR x1, msg_world
    mov x2, #5
    mov x8, #64
    svc #0
    cmp x0, #5
    b.ne child_fail
    mov x0, x20
    mov x8, #57
    svc #0
    cbnz x0, child_fail
    mov x0, #0
    mov x8, #94
    svc #0
child_fail:
    mov x0, #77
    mov x8, #94
    svc #0
fail:
    mov x0, #66
    mov x8, #94
    svc #0

.section .data
.balign 8
fd_pair:
    .space 8
msg_hello:
    .ascii "hello"
msg_world:
    .ascii "world"
msg_ab:
    .ascii "ab"
foo_s:
    .ascii "foo"
bar_s:
    .ascii "bar"
.balign 8
iov_w:
    .quad foo_s
    .quad 3
    .quad bar_s
    .quad 3
iov_r:
    .quad buf_r1
    .quad 3
    .quad buf_r2
    .quad 3
buf_hello:
    .space 8
buf_ab:
    .space 8
buf_r1:
    .space 8
buf_r2:
    .space 8
buf_pipe:
    .space 8
