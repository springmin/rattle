// SPDX-License-Identifier: Apache-2.0
// Exercises fallocate(47): allocation/extension, KEEP_SIZE, PUNCH_HOLE,
// ZERO_RANGE, mode/range validation and writable-fd checks.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro FALLOC fd, mode, off, len
    mov x0, \fd
    mov x1, \mode
    mov x2, \off
    mov x3, \len
    mov x8, #47
    svc #0
.endm

_start:
    // Create falloc.bin (O_RDWR|O_CREAT), fd 3, write "abcdefghij".
    mov x0, #-100
    ADDR x1, path_file
    mov x2, #0x42
    mov x3, #0644
    mov x8, #56
    svc #0
    cmp x0, #3
    b.ne fail
    mov x19, x0
    FALLOC x19, #0, #0, #10
    cbnz x0, fail
    mov x0, x19
    ADDR x1, msg_data
    mov x2, #10
    mov x8, #64
    svc #0
    cmp x0, #10
    b.ne fail

    // Unsupported mode -> EOPNOTSUPP, zero length -> EINVAL.
    FALLOC x19, #0x100, #0, #1
    cmn x0, #95
    b.ne fail
    FALLOC x19, #0, #0, #0
    cmn x0, #22
    b.ne fail
    // Bad fd and read-only fd -> EBADF.
    mov x21, #999
    FALLOC x21, #0, #0, #1
    cmn x0, #9
    b.ne fail
    mov x0, #-100
    ADDR x1, path_file
    mov x2, #0
    mov x3, #0
    mov x8, #56
    svc #0
    cmp x0, #4
    b.ne fail
    mov x20, x0
    FALLOC x20, #0, #0, #1
    cmn x0, #9
    b.ne fail

    // Mode 0 extends size to 20 with zero-filled tail.
    FALLOC x19, #0, #10, #10
    cbnz x0, fail
    mov x0, x19
    mov x1, #0
    mov x2, #2
    mov x8, #62
    svc #0
    cmp x0, #20
    b.ne fail

    // KEEP_SIZE allocation beyond EOF leaves size at 20.
    FALLOC x19, #1, #30, #5
    cbnz x0, fail
    mov x0, x19
    mov x1, #0
    mov x2, #2
    mov x8, #62
    svc #0
    cmp x0, #20
    b.ne fail

    // PUNCH_HOLE|KEEP_SIZE zeroes bytes 2..5, preserving size and other bytes.
    FALLOC x19, #3, #2, #4
    cbnz x0, fail
    mov x0, x19
    mov x1, #0
    mov x2, #0
    mov x8, #62
    svc #0
    cbnz x0, fail
    mov x0, x19
    ADDR x1, read_buf
    mov x2, #20
    mov x8, #63
    svc #0
    cmp x0, #20
    b.ne fail
    ADDR x9, read_buf
    ldrb w2, [x9, #0]
    cmp w2, #97
    b.ne fail
    ldrb w2, [x9, #1]
    cmp w2, #98
    b.ne fail
    ldrb w2, [x9, #2]
    cbnz w2, fail
    ldrb w2, [x9, #5]
    cbnz w2, fail
    ldrb w2, [x9, #6]
    cmp w2, #103
    b.ne fail
    ldrb w2, [x9, #9]
    cmp w2, #106
    b.ne fail
    ldrb w2, [x9, #10]
    cbnz w2, fail

    // ZERO_RANGE zeroes bytes 6..8 without changing size.
    FALLOC x19, #0x10, #6, #3
    cbnz x0, fail
    mov x0, x19
    mov x1, #0
    mov x2, #0
    mov x8, #62
    svc #0
    cbnz x0, fail
    mov x0, x19
    ADDR x1, read_buf
    mov x2, #20
    mov x8, #63
    svc #0
    cmp x0, #20
    b.ne fail
    ADDR x9, read_buf
    ldrb w2, [x9, #6]
    cbnz w2, fail
    ldrb w2, [x9, #8]
    cbnz w2, fail
    ldrb w2, [x9, #9]
    cmp w2, #106
    b.ne fail

    // ZERO_RANGE beyond EOF extends to 25; an in-range mode-0 call does not shrink.
    FALLOC x19, #0x10, #20, #5
    cbnz x0, fail
    mov x0, x19
    mov x1, #0
    mov x2, #2
    mov x8, #62
    svc #0
    cmp x0, #25
    b.ne fail
    FALLOC x19, #0, #0, #2
    cbnz x0, fail
    mov x0, x19
    mov x1, #0
    mov x2, #2
    mov x8, #62
    svc #0
    cmp x0, #25
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #82
    mov x8, #94
    svc #0
.data
path_file: .asciz "falloc.bin"
msg_data: .ascii "abcdefghij"
.balign 16
read_buf: .space 32
