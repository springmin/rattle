// SPDX-License-Identifier: Apache-2.0
// Exercises pread64(67) and pwrite64(68): positioned file I/O leaving the
// shared file offset unchanged, zero-filled extension, access-mode checks,
// negative offsets and ESPIPE on pipes.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm

_start:
    // Create/open "pread_pwrite.txt" with O_RDWR|O_CREAT|O_TRUNC, write "abcde".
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

    // pread64(fd, buf, 3, 1) reads "bcd" and leaves the file offset at 0.
    mov x0, x19
    ADDR x1, buf
    mov x2, #3
    mov x3, #1
    mov x8, #67
    svc #0
    cmp x0, #3
    b.ne fail
    ADDR x9, buf
    ldrb w1, [x9]
    cmp w1, #0x62
    b.ne fail
    ldrb w1, [x9, #1]
    cmp w1, #0x63
    b.ne fail
    ldrb w1, [x9, #2]
    cmp w1, #0x64
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #1
    mov x8, #62
    svc #0
    cbnz x0, fail

    // pwrite64(fd, "XY", 2, 2) changes content to "abXYe", offset stays 0.
    mov x0, x19
    ADDR x1, data_xy
    mov x2, #2
    mov x3, #2
    mov x8, #68
    svc #0
    cmp x0, #2
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #1
    mov x8, #62
    svc #0
    cbnz x0, fail

    // Sequential read observes "abXYe" at offset 0.
    mov x0, x19
    ADDR x1, buf
    mov x2, #5
    mov x8, #63
    svc #0
    cmp x0, #5
    b.ne fail
    ADDR x9, buf
    ldr w1, [x9]
    mov w2, #0x6261
    movk w2, #0x5958, lsl #16
    cmp w1, w2
    b.ne fail
    ldrb w1, [x9, #4]
    cmp w1, #0x65
    b.ne fail

    // pwrite at offset 6 extends with a zero byte at offset 5; offset stays 5.
    mov x0, x19
    ADDR x1, data_xy
    mov x2, #2
    mov x3, #6
    mov x8, #68
    svc #0
    cmp x0, #2
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #1
    mov x8, #62
    svc #0
    cmp x0, #5
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #2
    mov x8, #62
    svc #0
    cmp x0, #8
    b.ne fail
    mov x0, x19
    ADDR x1, buf
    mov x2, #3
    mov x3, #5
    mov x8, #67
    svc #0
    cmp x0, #3
    b.ne fail
    ADDR x9, buf
    ldrb w1, [x9]
    cbnz w1, fail
    ldrb w1, [x9, #1]
    cmp w1, #0x58
    b.ne fail
    ldrb w1, [x9, #2]
    cmp w1, #0x59
    b.ne fail

    // pread past EOF returns 0; negative offsets -> -EINVAL.
    mov x0, x19
    ADDR x1, buf
    mov x2, #2
    mov x3, #20
    mov x8, #67
    svc #0
    cbnz x0, fail
    mov x0, x19
    ADDR x1, buf
    mov x2, #1
    mov x3, #-1
    mov x8, #67
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, x19
    ADDR x1, data_xy
    mov x2, #1
    mov x3, #-1
    mov x8, #68
    svc #0
    cmn x0, #22
    b.ne fail

    // Invalid fd -> -EBADF for both calls.
    mov x0, #99
    ADDR x1, buf
    mov x2, #1
    mov x3, #0
    mov x8, #67
    svc #0
    cmn x0, #9
    b.ne fail
    mov x0, #99
    ADDR x1, data_xy
    mov x2, #1
    mov x3, #0
    mov x8, #68
    svc #0
    cmn x0, #9
    b.ne fail

    // Read-only fd: pwrite fails; pread succeeds.
    mov x0, #-100
    ADDR x1, path_file
    mov x2, #0
    mov x3, #0
    mov x8, #56
    svc #0
    cbz x0, fail
    mov x20, x0
    mov x0, x20
    ADDR x1, data_xy
    mov x2, #1
    mov x3, #0
    mov x8, #68
    svc #0
    cmn x0, #9
    b.ne fail
    mov x0, x20
    ADDR x1, buf
    mov x2, #1
    mov x3, #0
    mov x8, #67
    svc #0
    cmp x0, #1
    b.ne fail

    // Write-only fd: pread fails; pwrite succeeds.
    mov x0, #-100
    ADDR x1, path_file
    mov x2, #1
    mov x3, #0
    mov x8, #56
    svc #0
    cbz x0, fail
    mov x21, x0
    mov x0, x21
    ADDR x1, buf
    mov x2, #1
    mov x3, #0
    mov x8, #67
    svc #0
    cmn x0, #9
    b.ne fail
    mov x0, x21
    ADDR x1, data_z
    mov x2, #1
    mov x3, #0
    mov x8, #68
    svc #0
    cmp x0, #1
    b.ne fail

    // Pipes are non-seekable: pread/pwrite return -ESPIPE.
    ADDR x0, fd_pair
    mov x1, #0
    mov x8, #59
    svc #0
    cbnz x0, fail
    ADDR x9, fd_pair
    ldr w22, [x9, #0]
    ldr w23, [x9, #4]
    mov x0, x22
    ADDR x1, buf
    mov x2, #1
    mov x3, #0
    mov x8, #67
    svc #0
    cmn x0, #29
    b.ne fail
    mov x0, x23
    ADDR x1, data_xy
    mov x2, #1
    mov x3, #0
    mov x8, #68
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
path_file: .asciz "pread_pwrite.txt"
data_abcde: .ascii "abcde"
data_xy: .ascii "XY"
data_z: .ascii "Z"
.balign 8
fd_pair: .space 8
buf: .space 16
