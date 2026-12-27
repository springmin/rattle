// SPDX-License-Identifier: Apache-2.0
// Exercises preadv(69) and pwritev(70): positioned gather/scatter iovec file
// I/O preserving the shared offset, zero-filled extension, iovec bounds and
// access-mode validation, and ESPIPE on non-file descriptors.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm

_start:
    // Create/open "preadv_pwritev.txt" O_RDWR|O_CREAT|O_TRUNC and write "abcde".
    mov x0, #-100
    ADDR x1, path_file
    mov x2, #0x242
    mov x3, #0644
    mov x8, #56
    svc #0
    cmp x0, #3
    b.ne fail
    mov x19, x0
    mov x0, x19
    ADDR x1, data_abcde
    mov x2, #5
    mov x8, #64
    svc #0
    cmp x0, #5
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #0
    mov x8, #62
    svc #0
    cbnz x0, fail

    // preadv(fd, iov_r, 2, 1) scatters "bcde" into 2+3-byte iovecs.
    mov x0, x19
    ADDR x1, iov_r
    mov x2, #2
    mov x3, #1
    mov x4, #0
    mov x8, #69
    svc #0
    cmp x0, #4
    b.ne fail
    ADDR x9, buf_a
    ldrb w1, [x9]
    cmp w1, #0x62
    b.ne fail
    ldrb w1, [x9, #1]
    cmp w1, #0x63
    b.ne fail
    ADDR x9, buf_b
    ldrb w1, [x9]
    cmp w1, #0x64
    b.ne fail
    ldrb w1, [x9, #1]
    cmp w1, #0x65
    b.ne fail
    ldrb w1, [x9, #2]
    cbnz w1, fail
    mov x0, x19
    mov x1, #0
    mov x2, #1
    mov x8, #62
    svc #0
    cbnz x0, fail

    // pwritev(fd, iov_w, 2, 2) gathers "XYZ" across 1+2-byte iovecs.
    mov x0, x19
    ADDR x1, iov_w
    mov x2, #2
    mov x3, #2
    mov x4, #0
    mov x8, #70
    svc #0
    cmp x0, #3
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #1
    mov x8, #62
    svc #0
    cbnz x0, fail

    // preadv at offset 0 observes "abXYZ" split 2+3 and leaves offset at 0.
    mov x0, x19
    ADDR x1, iov_r
    mov x2, #2
    mov x3, #0
    mov x4, #0
    mov x8, #69
    svc #0
    cmp x0, #5
    b.ne fail
    ADDR x9, buf_a
    ldrb w1, [x9]
    cmp w1, #0x61
    b.ne fail
    ldrb w1, [x9, #1]
    cmp w1, #0x62
    b.ne fail
    ADDR x9, buf_b
    ldrb w1, [x9]
    cmp w1, #0x58
    b.ne fail
    ldrb w1, [x9, #1]
    cmp w1, #0x59
    b.ne fail
    ldrb w1, [x9, #2]
    cmp w1, #0x5a
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #1
    mov x8, #62
    svc #0
    cbnz x0, fail

    // Reset offset to 0, then pwritev at offset 7 extends to 10 with zero hole.
    mov x0, x19
    mov x1, #0
    mov x2, #0
    mov x8, #62
    svc #0
    cbnz x0, fail
    mov x0, x19
    ADDR x1, iov_w
    mov x2, #2
    mov x3, #7
    mov x4, #0
    mov x8, #70
    svc #0
    cmp x0, #3
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #1
    mov x8, #62
    svc #0
    cbnz x0, fail
    mov x0, x19
    mov x1, #0
    mov x2, #2
    mov x8, #62
    svc #0
    cmp x0, #10
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #0
    mov x8, #62
    svc #0
    cbnz x0, fail
    mov x0, x19
    ADDR x1, iov_r
    mov x2, #2
    mov x3, #7
    mov x4, #0
    mov x8, #69
    svc #0
    cmp x0, #3
    b.ne fail
    ADDR x9, buf_a
    ldrb w1, [x9]
    cmp w1, #0x58
    b.ne fail
    ldrb w1, [x9, #1]
    cmp w1, #0x59
    b.ne fail
    ADDR x9, buf_b
    ldrb w1, [x9]
    cmp w1, #0x5a
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #1
    mov x8, #62
    svc #0
    cbnz x0, fail

    // Empty iovec pwritev past EOF returns 0 without extending the file.
    mov x0, x19
    ADDR x1, iov_empty
    mov x2, #2
    mov x3, #100
    mov x4, #0
    mov x8, #70
    svc #0
    cbnz x0, fail
    mov x0, x19
    mov x1, #0
    mov x2, #2
    mov x8, #62
    svc #0
    cmp x0, #10
    b.ne fail

    // preadv past EOF -> 0; invalid iovec count -> -EINVAL.
    mov x0, x19
    ADDR x1, iov_r
    mov x2, #2
    mov x3, #20
    mov x4, #0
    mov x8, #69
    svc #0
    cbnz x0, fail
    mov x0, x19
    ADDR x1, iov_r
    mov x2, #1025
    mov x3, #0
    mov x4, #0
    mov x8, #69
    svc #0
    cmn x0, #22
    b.ne fail

    // Negative offsets -> -EINVAL; invalid fd -> -EBADF.
    mov x0, x19
    ADDR x1, iov_r
    mov x2, #2
    mov x3, #-1
    mov x4, #0
    mov x8, #69
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, x19
    ADDR x1, iov_w
    mov x2, #2
    mov x3, #-1
    mov x4, #0
    mov x8, #70
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #99
    ADDR x1, iov_r
    mov x2, #2
    mov x3, #0
    mov x4, #0
    mov x8, #69
    svc #0
    cmn x0, #9
    b.ne fail
    mov x0, #99
    ADDR x1, iov_w
    mov x2, #2
    mov x3, #0
    mov x4, #0
    mov x8, #70
    svc #0
    cmn x0, #9
    b.ne fail

    // Read-only fd rejects pwritev; write-only fd rejects preadv.
    mov x0, #-100
    ADDR x1, path_file
    mov x2, #0
    mov x3, #0
    mov x8, #56
    svc #0
    cbz x0, fail
    mov x20, x0
    mov x0, x20
    ADDR x1, iov_w
    mov x2, #2
    mov x3, #0
    mov x4, #0
    mov x8, #70
    svc #0
    cmn x0, #9
    b.ne fail
    mov x0, #-100
    ADDR x1, path_file
    mov x2, #1
    mov x3, #0
    mov x8, #56
    svc #0
    cbz x0, fail
    mov x21, x0
    mov x0, x21
    ADDR x1, iov_r
    mov x2, #2
    mov x3, #0
    mov x4, #0
    mov x8, #69
    svc #0
    cmn x0, #9
    b.ne fail

    // Non-seekable pipe descriptors -> -ESPIPE.
    ADDR x0, fd_pair
    mov x1, #0
    mov x8, #59
    svc #0
    cbnz x0, fail
    ADDR x9, fd_pair
    ldr w22, [x9, #0]
    ldr w23, [x9, #4]
    mov x0, x22
    ADDR x1, iov_r
    mov x2, #2
    mov x3, #0
    mov x4, #0
    mov x8, #69
    svc #0
    cmn x0, #29
    b.ne fail
    mov x0, x23
    ADDR x1, iov_w
    mov x2, #2
    mov x3, #0
    mov x4, #0
    mov x8, #70
    svc #0
    cmn x0, #29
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
path_file: .asciz "preadv_pwritev.txt"
data_abcde: .ascii "abcde"
data_x: .ascii "X"
data_yz: .ascii "YZ"
.balign 8
iov_w:
    .quad data_x
    .quad 1
    .quad data_yz
    .quad 2
iov_r:
    .quad buf_a
    .quad 2
    .quad buf_b
    .quad 3
iov_empty:
    .quad buf_a
    .quad 0
    .quad buf_b
    .quad 0
buf_a: .space 8
buf_b: .space 8
fd_pair: .space 8
