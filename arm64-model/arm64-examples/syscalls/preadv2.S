// SPDX-License-Identifier: Apache-2.0
// Exercises preadv2(286)/pwritev2(287): RWF_* flags, explicit vs -1 offset,
// positioned I/O file-offset invariance, gather/scatter iovecs, validation
// and ESPIPE. Self-skips when the syscall is absent (QEMU 8.2 ENOSYS).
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
    // Create rwf.txt with "abcdefghij" on fd 3.
    mov x0, #-100
    ADDR x1, path_f
    mov x2, #0x242
    movz x3, #420
    mov x8, #56
    svc #0
    cmp x0, #3
    b.ne fail
    mov x19, x0
    mov x0, x19
    ADDR x1, data10
    mov x2, #10
    mov x8, #64
    svc #0
    cmp x0, #10
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #0
    mov x8, #62
    svc #0
    cbnz x0, fail

    // preadv2 at explicit offset 2 reads 8 bytes "cdefghij"; skip on ENOSYS.
    mov x0, x19
    ADDR x1, iov1
    mov x2, #1
    mov x3, #2
    mov x4, #0
    mov x5, #0
    mov x8, #286
    svc #0
    cmn x0, #38
    b.eq skip
    cmp x0, #8
    b.ne fail
    CHECK_BYTE rbuf, 0, 0x63
    CHECK_BYTE rbuf, 7, 0x6a
    mov x0, x19
    mov x1, #0
    mov x2, #1
    mov x8, #62
    svc #0
    cbnz x0, fail

    // offset -1 uses and advances current file offset (0 -> 10).
    mov x0, x19
    ADDR x1, iov1
    mov x2, #1
    mov x3, #-1
    mov x4, #0
    mov x5, #0
    mov x8, #286
    svc #0
    cmp x0, #10
    b.ne fail
    CHECK_BYTE rbuf, 0, 0x61
    CHECK_BYTE rbuf, 9, 0x6a
    mov x0, x19
    mov x1, #0
    mov x2, #1
    mov x8, #62
    svc #0
    cmp x0, #10
    b.ne fail

    // Negative offset -2 is EINVAL; reset offset to 0.
    mov x0, x19
    mov x1, #0
    mov x2, #0
    mov x8, #62
    svc #0
    mov x0, x19
    ADDR x1, iov1
    mov x2, #1
    mov x3, #-2
    mov x4, #0
    mov x5, #0
    mov x8, #286
    svc #0
    cmn x0, #22
    b.ne fail

    // Unsupported RWF flag returns EOPNOTSUPP.
    mov x0, x19
    ADDR x1, iov1
    mov x2, #1
    mov x3, #0
    mov x4, #0
    mov x5, #0x80
    mov x8, #286
    svc #0
    cmn x0, #95
    b.ne fail

    // Valid RWF_HIPRI|DSYNC|SYNC|NOWAIT combo succeeds without moving offset.
    mov x0, x19
    ADDR x1, iov1
    mov x2, #1
    mov x3, #0
    mov x4, #0
    mov x5, #0xF
    mov x8, #286
    svc #0
    cmp x0, #10
    b.ne fail
    CHECK_BYTE rbuf, 0, 0x61
    mov x0, x19
    mov x1, #0
    mov x2, #1
    mov x8, #62
    svc #0
    cbnz x0, fail

    // Multi-segment scatter: offset 1 gives "bcd" + "efg".
    mov x0, x19
    ADDR x1, iov2
    mov x2, #2
    mov x3, #1
    mov x4, #0
    mov x5, #0
    mov x8, #286
    svc #0
    cmp x0, #6
    b.ne fail
    CHECK_BYTE rbuf1, 0, 0x62
    CHECK_BYTE rbuf1, 2, 0x64
    CHECK_BYTE rbuf2, 0, 0x65
    CHECK_BYTE rbuf2, 2, 0x67

    // pwritev2 at explicit offset 3 writes "XY" while offset stays 0.
    mov x0, x19
    ADDR x1, iovXY
    mov x2, #1
    mov x3, #3
    mov x4, #0
    mov x5, #0
    mov x8, #287
    svc #0
    cmp x0, #2
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #1
    mov x8, #62
    svc #0
    cbnz x0, fail
    mov x0, x19
    ADDR x1, fbuf
    mov x2, #10
    mov x3, #0
    mov x8, #67
    svc #0
    cmp x0, #10
    b.ne fail
    CHECK_BYTE fbuf, 2, 0x63
    CHECK_BYTE fbuf, 3, 0x58
    CHECK_BYTE fbuf, 4, 0x59

    // offset -1 writes at current offset 0 and advances it to 2.
    mov x0, x19
    ADDR x1, iovQQ
    mov x2, #1
    mov x3, #-1
    mov x4, #0
    mov x5, #0
    mov x8, #287
    svc #0
    cmp x0, #2
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #1
    mov x8, #62
    svc #0
    cmp x0, #2
    b.ne fail

    // RWF_APPEND with explicit offset 0 appends but keeps offset at 2.
    mov x0, x19
    ADDR x1, iovPP
    mov x2, #1
    mov x3, #0
    mov x4, #0
    mov x5, #0x10
    mov x8, #287
    svc #0
    cmp x0, #2
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #1
    mov x8, #62
    svc #0
    cmp x0, #2
    b.ne fail

    // RWF_APPEND with offset -1 appends and advances offset to new end (14).
    mov x0, x19
    ADDR x1, iovqq
    mov x2, #1
    mov x3, #-1
    mov x4, #0
    mov x5, #0x10
    mov x8, #287
    svc #0
    cmp x0, #2
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #1
    mov x8, #62
    svc #0
    cmp x0, #14
    b.ne fail
    mov x0, x19
    ADDR x1, fbuf
    mov x2, #14
    mov x3, #0
    mov x8, #67
    svc #0
    cmp x0, #14
    b.ne fail
    CHECK_BYTE fbuf, 0, 0x51
    CHECK_BYTE fbuf, 1, 0x51
    CHECK_BYTE fbuf, 4, 0x59
    CHECK_BYTE fbuf, 11, 0x70
    CHECK_BYTE fbuf, 13, 0x71

    // pwritev2 validation errors.
    mov x0, x19
    ADDR x1, iovXY
    mov x2, #1
    mov x3, #0
    mov x4, #0
    mov x5, #0x80
    mov x8, #287
    svc #0
    cmn x0, #95
    b.ne fail
    mov x0, x19
    ADDR x1, iovXY
    mov x2, #1
    mov x3, #-2
    mov x4, #0
    mov x5, #0
    mov x8, #287
    svc #0
    cmn x0, #22
    b.ne fail

    // Pipes return ESPIPE for both v2 syscalls.
    ADDR x0, pfd
    mov x1, #0
    mov x8, #59
    svc #0
    cbnz x0, fail
    mov x0, #4
    ADDR x1, iov1
    mov x2, #1
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #286
    svc #0
    cmn x0, #29
    b.ne fail
    mov x0, #5
    ADDR x1, iovXY
    mov x2, #1
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #287
    svc #0
    cmn x0, #29
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0
skip:
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #71
    mov x8, #94
    svc #0

.section .data
.balign 8
path_f: .asciz "rwf.txt"
pfd: .space 8
iov1: .quad rbuf, 10
iov2: .quad rbuf1, 3
      .quad rbuf2, 3
iovXY: .quad dataXY, 2
iovQQ: .quad dataQQ, 2
iovPP: .quad dataPP, 2
iovqq: .quad dataqq, 2
data10: .ascii "abcdefghij"
dataXY: .ascii "XY"
dataQQ: .ascii "QQ"
dataPP: .ascii "pp"
dataqq: .ascii "qq"
.balign 16
rbuf: .space 16
rbuf1: .space 8
rbuf2: .space 8
fbuf: .space 32
