// SPDX-License-Identifier: Apache-2.0
// Exercises file metadata/descriptor syscalls in arm64-run: fcntl
// (F_DUPFD/F_DUPFD_CLOEXEC/F_GETFD/F_SETFD/F_GETFL/F_SETFL, O_APPEND),
// truncate/ftruncate and fsync/fdatasync.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm

_start:
    sub sp, sp, #64

    // Create/open "meta.txt" O_RDWR|O_CREAT -> fd 3, write "abcdef".
    mov x0, #-100
    ADDR x1, path_meta
    mov x2, #0x42
    mov x3, #0
    mov x8, #56
    svc #0
    cmp x0, #3
    b.ne fail
    mov x19, x0
    mov x0, x19
    ADDR x1, data_abcdef
    mov x2, #6
    mov x8, #64
    svc #0
    cmp x0, #6
    b.ne fail

    // ftruncate to 3, SEEK_END=3, read "abc".
    mov x0, x19
    mov x1, #3
    mov x8, #46
    svc #0
    cbnz x0, fail
    mov x0, x19
    mov x1, #0
    mov x2, #2
    mov x8, #62
    svc #0
    cmp x0, #3
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #0
    mov x8, #62
    svc #0
    cbnz x0, fail
    mov x0, x19
    ADDR x1, buf
    mov x2, #5
    mov x8, #63
    svc #0
    cmp x0, #3
    b.ne fail
    ADDR x9, buf
    ldrh w1, [x9]
    mov w2, #0x6261
    cmp w1, w2
    b.ne fail
    ldrb w1, [x9, #2]
    cmp w1, #0x63
    b.ne fail

    // ftruncate extends to 5 with zeros; SEEK_END=5; read 5 bytes.
    mov x0, x19
    mov x1, #5
    mov x8, #46
    svc #0
    cbnz x0, fail
    mov x0, x19
    mov x1, #0
    mov x2, #2
    mov x8, #62
    svc #0
    cmp x0, #5
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #0
    mov x8, #62
    svc #0
    cbnz x0, fail
    mov x0, x19
    ADDR x1, buf
    mov x2, #5
    mov x8, #63
    svc #0
    cmp x0, #5
    b.ne fail
    ADDR x9, buf
    ldrb w1, [x9, #2]
    cmp w1, #0x63
    b.ne fail
    ldrb w1, [x9, #3]
    cbnz w1, fail
    ldrb w1, [x9, #4]
    cbnz w1, fail

    // Negative ftruncate -> -EINVAL.
    mov x0, x19
    mov x1, #-1
    mov x8, #46
    svc #0
    cmn x0, #22
    b.ne fail

    // truncate path to 2; read from fd sees "ab".
    ADDR x0, path_meta
    mov x1, #2
    mov x8, #45
    svc #0
    cbnz x0, fail
    mov x0, x19
    mov x1, #0
    mov x2, #0
    mov x8, #62
    svc #0
    cbnz x0, fail
    mov x0, x19
    ADDR x1, buf
    mov x2, #5
    mov x8, #63
    svc #0
    cmp x0, #2
    b.ne fail
    ADDR x9, buf
    ldrh w1, [x9]
    mov w2, #0x6261
    cmp w1, w2
    b.ne fail

    // truncate missing -> -ENOENT; directory -> -EISDIR.
    ADDR x0, path_missing
    mov x1, #1
    mov x8, #45
    svc #0
    cmn x0, #2
    b.ne fail
    mov x0, #-100
    ADDR x1, path_dir
    mov x2, #0
    mov x8, #34
    svc #0
    cbnz x0, fail
    ADDR x0, path_dir
    mov x1, #1
    mov x8, #45
    svc #0
    cmn x0, #21
    b.ne fail

    // fsync/fdatasync succeed on file; EBADF on invalid fd; EINVAL on pipe.
    mov x0, x19
    mov x8, #82
    svc #0
    cbnz x0, fail
    mov x0, x19
    mov x8, #83
    svc #0
    cbnz x0, fail
    mov x0, #99
    mov x8, #82
    svc #0
    cmn x0, #9
    b.ne fail
    ADDR x0, fd_pair
    mov x1, #0
    mov x8, #59
    svc #0
    cbnz x0, fail
    ADDR x9, fd_pair
    ldr w20, [x9, #0]
    ldr w21, [x9, #4]
    mov x0, x20
    mov x8, #82
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, x20
    mov x8, #57
    svc #0
    cbnz x0, fail
    mov x0, x21
    mov x8, #57
    svc #0
    cbnz x0, fail

    // fcntl FD_CLOEXEC get/set and F_GETFL/F_SETFL O_APPEND.
    mov x0, x19
    mov x1, #1
    mov x2, #0
    mov x8, #25
    svc #0
    cbnz x0, fail
    mov x0, x19
    mov x1, #2
    mov x2, #1
    mov x8, #25
    svc #0
    cbnz x0, fail
    mov x0, x19
    mov x1, #1
    mov x2, #0
    mov x8, #25
    svc #0
    cmp x0, #1
    b.ne fail
    mov x0, x19
    mov x1, #2
    mov x2, #0
    mov x8, #25
    svc #0
    cbnz x0, fail
    mov x0, x19
    mov x1, #1
    mov x2, #0
    mov x8, #25
    svc #0
    cbnz x0, fail
    mov x0, x19
    mov x1, #3
    mov x2, #0
    mov x8, #25
    svc #0
    cmp x0, #2
    b.ne fail
    mov x0, x19
    mov x1, #4
    mov x2, #0x400
    mov x8, #25
    svc #0
    cbnz x0, fail
    mov x0, x19
    mov x1, #3
    mov x2, #0
    mov x8, #25
    svc #0
    mov x1, #0x402
    cmp x0, x1
    b.ne fail

    // O_APPEND write appends at EOF even after lseek(0): file becomes "abXY".
    mov x0, x19
    mov x1, #0
    mov x2, #0
    mov x8, #62
    svc #0
    cbnz x0, fail
    mov x0, x19
    ADDR x1, data_xy
    mov x2, #2
    mov x8, #64
    svc #0
    cmp x0, #2
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #0
    mov x8, #62
    svc #0
    cbnz x0, fail
    mov x0, x19
    ADDR x1, buf
    mov x2, #5
    mov x8, #63
    svc #0
    cmp x0, #4
    b.ne fail
    ADDR x9, buf
    ldr w1, [x9]
    mov w2, #0x6261
    movk w2, #0x5958, lsl #16
    cmp w1, w2
    b.ne fail

    // Clear O_APPEND; F_DUPFD/F_DUPFD_CLOEXEC validation and closure.
    mov x0, x19
    mov x1, #4
    mov x2, #0
    mov x8, #25
    svc #0
    cbnz x0, fail
    mov x0, x19
    mov x1, #3
    mov x2, #0
    mov x8, #25
    svc #0
    cmp x0, #2
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #7
    mov x8, #25
    svc #0
    cmp x0, #7
    b.ne fail
    mov x20, x0
    mov x0, x19
    mov x1, #1030
    mov x2, #8
    mov x8, #25
    svc #0
    cmp x0, #8
    b.ne fail
    mov x21, x0
    mov x0, x20
    mov x1, #1
    mov x2, #0
    mov x8, #25
    svc #0
    cbnz x0, fail
    mov x0, x21
    mov x1, #1
    mov x2, #0
    mov x8, #25
    svc #0
    cmp x0, #1
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #1024
    mov x8, #25
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, x19
    mov x1, #999
    mov x2, #0
    mov x8, #25
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #99
    mov x1, #1
    mov x2, #0
    mov x8, #25
    svc #0
    cmn x0, #9
    b.ne fail
    mov x0, x20
    mov x8, #57
    svc #0
    cbnz x0, fail
    mov x0, x21
    mov x8, #57
    svc #0
    cbnz x0, fail

    // Open with O_WRONLY|O_APPEND: F_GETFL reports access+append; write appends.
    mov x0, #-100
    ADDR x1, path_meta
    mov x2, #0x401
    mov x3, #0
    mov x8, #56
    svc #0
    cbz x0, fail
    mov x20, x0
    mov x0, x20
    mov x1, #3
    mov x2, #0
    mov x8, #25
    svc #0
    mov x1, #0x401
    cmp x0, x1
    b.ne fail
    mov x0, x20
    ADDR x1, data_z
    mov x2, #1
    mov x8, #64
    svc #0
    cmp x0, #1
    b.ne fail
    mov x0, x20
    mov x8, #57
    svc #0
    cbnz x0, fail
    mov x0, x19
    mov x1, #0
    mov x2, #0
    mov x8, #62
    svc #0
    cbnz x0, fail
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
    cmp w1, #0x5a
    b.ne fail
    mov x0, x19
    mov x8, #57
    svc #0
    cbnz x0, fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #66
    mov x8, #94
    svc #0

.section .data
.balign 8
path_meta: .asciz "meta.txt"
path_missing: .asciz "missing.txt"
path_dir: .asciz "dir"
data_abcdef: .ascii "abcdef"
data_xy: .ascii "XY"
data_z: .ascii "Z"
.balign 8
fd_pair: .space 8
buf: .space 16
