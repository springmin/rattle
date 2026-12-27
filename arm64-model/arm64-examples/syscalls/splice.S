// SPDX-License-Identifier: Apache-2.0
// Exercises vmsplice(75)/splice(76)/tee(77): pipe-to-pipe duplication and
// moves, user iovec vmsplice both directions, file offset/pointer handling,
// flags/fd/EOF/EAGAIN validation and file content updates.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECK_BYTE label, off, expected
    ADDR x9, \label
    ldrb w1, [x9, #\off]
    mov w2, #\expected
    cmp w1, w2
    b.ne fail
.endm

_start:
    // pipe2 p1 (3,4) and p2 (5,6).
    ADDR x0, p1fds
    mov x1, #0
    mov x8, #59
    svc #0
    cbnz x0, fail
    ADDR x0, p2fds
    mov x1, #0
    mov x8, #59
    svc #0
    cbnz x0, fail

    // Tee "hello" from p1 to p2; both sides see the data.
    mov x0, #4
    ADDR x1, str_hello
    mov x2, #5
    mov x8, #64
    svc #0
    cmp x0, #5
    b.ne fail
    mov x0, #3
    mov x1, #6
    mov x2, #5
    mov x3, #0
    mov x8, #77
    svc #0
    cmp x0, #5
    b.ne fail
    mov x0, #5
    ADDR x1, rbuf
    mov x2, #8
    mov x8, #63
    svc #0
    cmp x0, #5
    b.ne fail
    CHECK_BYTE rbuf, 0, 0x68
    CHECK_BYTE rbuf, 4, 0x6f
    mov x0, #3
    ADDR x1, rbuf
    mov x2, #5
    mov x8, #63
    svc #0
    cmp x0, #5
    b.ne fail
    CHECK_BYTE rbuf, 1, 0x65
    CHECK_BYTE rbuf, 3, 0x6c

    // Tee prefixes without consuming the input pipe.
    mov x0, #4
    ADDR x1, str_abcde
    mov x2, #5
    mov x8, #64
    svc #0
    mov x0, #3
    mov x1, #6
    mov x2, #3
    mov x3, #0
    mov x8, #77
    svc #0
    cmp x0, #3
    b.ne fail
    mov x0, #5
    ADDR x1, rbuf
    mov x2, #3
    mov x8, #63
    svc #0
    cmp x0, #3
    b.ne fail
    CHECK_BYTE rbuf, 0, 0x61
    CHECK_BYTE rbuf, 1, 0x62
    CHECK_BYTE rbuf, 2, 0x63
    mov x0, #3
    ADDR x1, rbuf
    mov x2, #5
    mov x8, #63
    svc #0
    cmp x0, #5
    b.ne fail
    CHECK_BYTE rbuf, 0, 0x61
    CHECK_BYTE rbuf, 4, 0x65

    // Splice moves a prefix from p1 to p2.
    mov x0, #4
    ADDR x1, str_abcde
    mov x2, #5
    mov x8, #64
    svc #0
    mov x0, #3
    mov x1, #0
    mov x2, #6
    mov x3, #0
    mov x4, #2
    mov x5, #0
    mov x8, #76
    svc #0
    cmp x0, #2
    b.ne fail
    mov x0, #5
    ADDR x1, rbuf
    mov x2, #2
    mov x8, #63
    svc #0
    cmp x0, #2
    b.ne fail
    CHECK_BYTE rbuf, 0, 0x61
    CHECK_BYTE rbuf, 1, 0x62
    mov x0, #3
    ADDR x1, rbuf
    mov x2, #5
    mov x8, #63
    svc #0
    cmp x0, #3
    b.ne fail
    CHECK_BYTE rbuf, 0, 0x63
    CHECK_BYTE rbuf, 1, 0x64
    CHECK_BYTE rbuf, 2, 0x65

    // vmsplice writes user bytes into the pipe.
    mov x0, #4
    ADDR x1, iov1
    mov x2, #1
    mov x3, #0
    mov x8, #75
    svc #0
    cmp x0, #4
    b.ne fail
    mov x0, #3
    ADDR x1, rbuf
    mov x2, #4
    mov x8, #63
    svc #0
    cmp x0, #4
    b.ne fail
    CHECK_BYTE rbuf, 0, 0x56
    CHECK_BYTE rbuf, 1, 0x4d
    CHECK_BYTE rbuf, 2, 0x53
    CHECK_BYTE rbuf, 3, 0x21

    // vmsplice reads pipe bytes into a two-segment iovec with canaries.
    mov x0, #4
    ADDR x1, str_wxyz
    mov x2, #4
    mov x8, #64
    svc #0
    mov x0, #3
    ADDR x1, iov2
    mov x2, #2
    mov x3, #0
    mov x8, #75
    svc #0
    cmp x0, #4
    b.ne fail
    CHECK_BYTE vbuf, 0, 0x57
    CHECK_BYTE vbuf, 1, 0x58
    CHECK_BYTE vbuf, 2, 0x59
    CHECK_BYTE vbuf, 3, 0x5a
    ADDR x9, canary_lo
    ldrb w1, [x9]
    mov w2, #0xaa
    cmp w1, w2
    b.ne fail
    ADDR x9, canary_hi
    ldrb w1, [x9]
    mov w2, #0x55
    cmp w1, w2
    b.ne fail

    // Empty pipe with live writer: nonblocking operations return EAGAIN.
    mov x0, #3
    mov x1, #0
    mov x2, #6
    mov x3, #0
    mov x4, #1
    mov x5, #2
    mov x8, #76
    svc #0
    cmn x0, #11
    b.ne fail
    mov x0, #3
    mov x1, #6
    mov x2, #1
    mov x3, #2
    mov x8, #77
    svc #0
    cmn x0, #11
    b.ne fail
    mov x0, #3
    ADDR x1, iov1
    mov x2, #1
    mov x3, #2
    mov x8, #75
    svc #0
    cmn x0, #11
    b.ne fail

    // Flag, iovec-count and wrong-end validation.
    mov x0, #3
    mov x1, #6
    mov x2, #1
    mov x3, #0x80
    mov x8, #77
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #4
    mov x1, #6
    mov x2, #1
    mov x3, #0
    mov x8, #77
    svc #0
    cmn x0, #9
    b.ne fail
    mov x0, #3
    mov x1, #5
    mov x2, #1
    mov x3, #0
    mov x8, #77
    svc #0
    cmn x0, #9
    b.ne fail
    mov x0, #4
    ADDR x1, iov1
    mov x2, #1
    mov x3, #0x80
    mov x8, #75
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #4
    ADDR x1, iov1
    mov x2, #2000
    mov x3, #0
    mov x8, #75
    svc #0
    cmn x0, #22
    b.ne fail

    // Prepare src.txt ("abcdef"), dst.txt ("0123456789") at fds 7 and 8.
    mov x0, #-100
    ADDR x1, path_src
    mov x2, #0x242
    mov x3, #0644
    mov x8, #56
    svc #0
    cmp x0, #7
    b.ne fail
    mov x19, x0
    mov x0, x19
    ADDR x1, str_abcdef
    mov x2, #6
    mov x8, #64
    svc #0
    cmp x0, #6
    b.ne fail
    mov x0, x19
    mov x8, #57
    svc #0
    mov x0, #-100
    ADDR x1, path_src
    mov x2, #0
    mov x3, #0
    mov x8, #56
    svc #0
    cmp x0, #7
    b.ne fail
    mov x19, x0
    mov x0, #-100
    ADDR x1, path_dst
    mov x2, #0x242
    mov x3, #0644
    mov x8, #56
    svc #0
    cmp x0, #8
    b.ne fail
    mov x20, x0
    mov x0, x20
    ADDR x1, str_digits
    mov x2, #10
    mov x8, #64
    svc #0
    cmp x0, #10
    b.ne fail
    mov x0, x20
    mov x1, #0
    mov x2, #0
    mov x8, #62
    svc #0
    cbnz x0, fail

    // Non-pipe and file-to-file validation.
    mov x0, x19
    ADDR x1, iov1
    mov x2, #1
    mov x3, #0
    mov x8, #75
    svc #0
    cmn x0, #9
    b.ne fail
    mov x0, x19
    mov x1, #6
    mov x2, #1
    mov x3, #0
    mov x8, #77
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, x20
    mov x3, #0
    mov x4, #2
    mov x5, #0
    mov x8, #76
    svc #0
    cmn x0, #22
    b.ne fail
    // Write-only input and read-only output fail EBADF.
    mov x0, #-100
    ADDR x1, path_dst
    mov x2, #1
    mov x3, #0
    mov x8, #56
    svc #0
    cmp x0, #9
    b.ne fail
    mov x21, x0
    mov x0, x21
    mov x1, #0
    mov x2, #6
    mov x3, #0
    mov x4, #1
    mov x5, #0
    mov x8, #76
    svc #0
    cmn x0, #9
    b.ne fail
    mov x0, x21
    mov x8, #57
    svc #0
    mov x0, #4
    ADDR x1, str_q
    mov x2, #1
    mov x8, #64
    svc #0
    mov x0, #3
    mov x1, #0
    mov x2, x19
    mov x3, #0
    mov x4, #1
    mov x5, #0
    mov x8, #76
    svc #0
    cmn x0, #9
    b.ne fail
    // Pipe offsets and invalid splice flags.
    ADDR x9, off_in
    mov x10, #2
    str x10, [x9]
    mov x0, #3
    ADDR x1, off_in
    mov x2, #6
    mov x3, #0
    mov x4, #1
    mov x5, #0
    mov x8, #76
    svc #0
    cmn x0, #29
    b.ne fail
    mov x0, #3
    mov x1, #0
    mov x2, #6
    mov x3, #0
    mov x4, #1
    mov x5, #0x80
    mov x8, #76
    svc #0
    cmn x0, #22
    b.ne fail
    // Drain the single byte written to p1 above.
    mov x0, #3
    ADDR x1, rbuf
    mov x2, #1
    mov x8, #63
    svc #0
    cmp x0, #1
    b.ne fail

    // File->pipe with explicit offset 2 reads "cde" and advances *off to 5.
    mov x0, x19
    ADDR x1, off_in
    mov x2, #6
    mov x3, #0
    mov x4, #3
    mov x5, #0
    mov x8, #76
    svc #0
    cmp x0, #3
    b.ne fail
    ADDR x9, off_in
    ldr x1, [x9]
    cmp x1, #5
    b.ne fail
    mov x0, #5
    ADDR x1, rbuf
    mov x2, #3
    mov x8, #63
    svc #0
    cmp x0, #3
    b.ne fail
    CHECK_BYTE rbuf, 0, 0x63
    CHECK_BYTE rbuf, 1, 0x64
    CHECK_BYTE rbuf, 2, 0x65
    // Implicit file offset continues sequentially from 0.
    mov x0, x19
    mov x1, #0
    mov x2, #6
    mov x3, #0
    mov x4, #2
    mov x5, #0
    mov x8, #76
    svc #0
    cmp x0, #2
    b.ne fail
    mov x0, #5
    ADDR x1, rbuf
    mov x2, #2
    mov x8, #63
    svc #0
    cmp x0, #2
    b.ne fail
    CHECK_BYTE rbuf, 0, 0x61
    CHECK_BYTE rbuf, 1, 0x62
    mov x0, x19
    mov x1, #0
    mov x2, #6
    mov x3, #0
    mov x4, #2
    mov x5, #0
    mov x8, #76
    svc #0
    cmp x0, #2
    b.ne fail
    mov x0, #5
    ADDR x1, rbuf
    mov x2, #2
    mov x8, #63
    svc #0
    cmp x0, #2
    b.ne fail
    CHECK_BYTE rbuf, 0, 0x63
    CHECK_BYTE rbuf, 1, 0x64
    // Negative file offset is EINVAL.
    ADDR x9, neg_in
    mov x10, #-1
    str x10, [x9]
    mov x0, x19
    ADDR x1, neg_in
    mov x2, #6
    mov x3, #0
    mov x4, #1
    mov x5, #0
    mov x8, #76
    svc #0
    cmn x0, #22
    b.ne fail

    // Pipe->file explicit offset 4 writes "XY" and advances *off to 6.
    mov x0, #4
    ADDR x1, str_xy
    mov x2, #2
    mov x8, #64
    svc #0
    ADDR x9, off_out
    mov x10, #4
    str x10, [x9]
    mov x0, #3
    mov x1, #0
    mov x2, x20
    ADDR x3, off_out
    mov x4, #2
    mov x5, #0
    mov x8, #76
    svc #0
    cmp x0, #2
    b.ne fail
    ADDR x9, off_out
    ldr x1, [x9]
    cmp x1, #6
    b.ne fail
    mov x0, x20
    ADDR x1, rbuf
    mov x2, #10
    mov x3, #0
    mov x8, #67
    svc #0
    cmp x0, #10
    b.ne fail
    CHECK_BYTE rbuf, 0, 0x30
    CHECK_BYTE rbuf, 4, 0x58
    CHECK_BYTE rbuf, 5, 0x59
    CHECK_BYTE rbuf, 9, 0x39
    // Implicit file offset writes "pq" at 0 then "rs" at 2.
    mov x0, #4
    ADDR x1, str_pq
    mov x2, #2
    mov x8, #64
    svc #0
    mov x0, #3
    mov x1, #0
    mov x2, x20
    mov x3, #0
    mov x4, #2
    mov x5, #0
    mov x8, #76
    svc #0
    cmp x0, #2
    b.ne fail
    mov x0, #4
    ADDR x1, str_rs
    mov x2, #2
    mov x8, #64
    svc #0
    mov x0, #3
    mov x1, #0
    mov x2, x20
    mov x3, #0
    mov x4, #2
    mov x5, #0
    mov x8, #76
    svc #0
    cmp x0, #2
    b.ne fail
    mov x0, x20
    ADDR x1, rbuf
    mov x2, #10
    mov x3, #0
    mov x8, #67
    svc #0
    cmp x0, #10
    b.ne fail
    CHECK_BYTE rbuf, 0, 0x70
    CHECK_BYTE rbuf, 1, 0x71
    CHECK_BYTE rbuf, 2, 0x72
    CHECK_BYTE rbuf, 3, 0x73
    CHECK_BYTE rbuf, 4, 0x58

    // Closing p1's writer gives EOF (0) on empty-pipe operations.
    mov x0, #4
    mov x8, #57
    svc #0
    cbnz x0, fail
    mov x0, #3
    mov x1, #0
    mov x2, #6
    mov x3, #0
    mov x4, #1
    mov x5, #0
    mov x8, #76
    svc #0
    cbnz x0, fail
    mov x0, #3
    mov x1, #6
    mov x2, #1
    mov x3, #0
    mov x8, #77
    svc #0
    cbnz x0, fail
    mov x0, #3
    ADDR x1, iov1
    mov x2, #1
    mov x3, #0
    mov x8, #75
    svc #0
    cbnz x0, fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #68
    mov x8, #94
    svc #0

.section .data
.balign 8
p1fds: .space 8
p2fds: .space 8
off_in: .quad 0
off_out: .quad 0
neg_in: .quad 0
iov1: .quad user_data, 4
iov2: .quad vbuf, 2
      .quad vbuf + 2, 2
path_src: .asciz "src.txt"
path_dst: .asciz "dst.txt"
str_hello: .ascii "hello"
str_abcde: .ascii "abcde"
str_abcdef: .ascii "abcdef"
str_wxyz: .ascii "WXYZ"
str_digits: .ascii "0123456789"
str_xy: .ascii "XY"
str_pq: .ascii "pq"
str_rs: .ascii "rs"
str_q: .ascii "Q"
user_data: .ascii "VMS!"
.balign 8
canary_lo: .byte 0xaa
vbuf: .space 4
canary_hi: .byte 0x55
.balign 8
rbuf: .space 64
