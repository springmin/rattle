// SPDX-License-Identifier: Apache-2.0
// Exercises fchdir, fstat and faccessat2 (AT_SYMLINK_NOFOLLOW/AT_EACCESS/
// AT_EMPTY_PATH) in arm64-run.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm

_start:
    // Set up dir/file.txt with content "abcd".
    mov x0, #-100
    ADDR x1, path_dir
    mov x2, #0755
    mov x8, #34
    svc #0
    cbnz x0, fail
    mov x0, #-100
    ADDR x1, path_file
    mov x2, #0x42
    mov x3, #0644
    mov x8, #56
    svc #0
    cmp x0, #3
    b.ne fail
    mov x19, x0
    mov x0, x19
    ADDR x1, data_abcd
    mov x2, #4
    mov x8, #64
    svc #0
    cmp x0, #4
    b.ne fail
    mov x0, x19
    mov x8, #57
    svc #0
    cbnz x0, fail

    // Open directory fd, fchdir to it, verify getcwd is "/dir".
    mov x0, #-100
    ADDR x1, path_dir
    movz x2, #0x4000
    mov x3, #0
    mov x8, #56
    svc #0
    cmp x0, #3
    b.ne fail
    mov x22, x0
    mov x0, x22
    mov x8, #50
    svc #0
    cbnz x0, fail
    ADDR x0, cwd_buf
    mov x1, #64
    mov x8, #17
    svc #0
    cmp x0, #5
    b.ne fail
    ADDR x9, cwd_buf
    ldrb w1, [x9]
    cmp w1, #0x2f
    b.ne fail
    ldrb w1, [x9, #1]
    cmp w1, #0x64
    b.ne fail

    // Open relative file, read it, fstat file metadata.
    mov x0, #-100
    ADDR x1, path_file_rel
    mov x2, #0
    mov x3, #0
    mov x8, #56
    svc #0
    cmp x0, #4
    b.ne fail
    mov x23, x0
    mov x0, x23
    ADDR x1, io_buf
    mov x2, #4
    mov x8, #63
    svc #0
    cmp x0, #4
    b.ne fail
    ADDR x9, io_buf
    ldrb w1, [x9]
    cmp w1, #0x61
    b.ne fail
    ldrb w1, [x9, #3]
    cmp w1, #0x64
    b.ne fail

    mov x0, x23
    ADDR x1, stat_buf
    mov x8, #80
    svc #0
    cbnz x0, fail
    ADDR x9, stat_buf
    ldr w1, [x9, #16]
    movz w2, #0x81A4
    cmp w1, w2
    b.ne fail
    ldr x1, [x9, #48]
    cmp x1, #4
    b.ne fail

    // fchdir on a regular-file fd -> ENOTDIR; invalid fd -> EBADF.
    mov x0, x23
    mov x8, #50
    svc #0
    cmn x0, #20
    b.ne fail
    mov x0, #99
    mov x8, #50
    svc #0
    cmn x0, #9
    b.ne fail

    // fstat directory fd -> mode 0x41ED; invalid fd -> EBADF; NULL -> EFAULT.
    mov x0, x22
    ADDR x1, stat_buf2
    mov x8, #80
    svc #0
    cbnz x0, fail
    ADDR x9, stat_buf2
    ldr w1, [x9, #16]
    movz w2, #0x41ED
    cmp w1, w2
    b.ne fail
    mov x0, #99
    ADDR x1, stat_buf
    mov x8, #80
    svc #0
    cmn x0, #9
    b.ne fail
    mov x0, x23
    mov x1, #0
    mov x8, #80
    svc #0
    cmn x0, #14
    b.ne fail

    // faccessat2 path flags and errors relative to cwd.
    ADDR x0, target_missing
    mov x1, #-100
    ADDR x2, path_dang
    mov x8, #36
    svc #0
    cbnz x0, fail
    mov x0, #-100
    ADDR x1, path_dang
    mov x2, #0
    mov x3, #0
    mov x8, #439
    svc #0
    cmn x0, #2
    b.ne fail
    mov x0, #-100
    ADDR x1, path_dang
    mov x2, #0
    mov x3, #0x100
    mov x8, #439
    svc #0
    cbnz x0, fail
    mov x0, #-100
    ADDR x1, path_file_rel
    mov x2, #4
    mov x3, #0x200
    mov x8, #439
    svc #0
    cbnz x0, fail
    mov x0, #-100
    ADDR x1, path_file_rel
    mov x2, #4
    mov x3, #0x400
    mov x8, #439
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #-100
    ADDR x1, path_file_rel
    mov x2, #8
    mov x3, #0
    mov x8, #439
    svc #0
    cmn x0, #22
    b.ne fail

    // Empty path with/without AT_EMPTY_PATH and with an open fd.
    mov x0, #-100
    ADDR x1, empty_path
    mov x2, #0
    mov x3, #0
    mov x8, #439
    svc #0
    cmn x0, #2
    b.ne fail
    mov x0, #-100
    ADDR x1, empty_path
    mov x2, #4
    mov x3, #0x1000
    mov x8, #439
    svc #0
    cmn x0, #9
    b.ne fail
    mov x0, x23
    ADDR x1, empty_path
    mov x2, #4
    mov x3, #0x1000
    mov x8, #439
    svc #0
    cbnz x0, fail

    // chdir away then fchdir back to the saved directory fd.
    ADDR x0, path_root
    mov x8, #49
    svc #0
    cbnz x0, fail
    mov x0, x22
    mov x8, #50
    svc #0
    cbnz x0, fail
    ADDR x0, cwd_buf
    mov x1, #64
    mov x8, #17
    svc #0
    cmp x0, #5
    b.ne fail

    mov x0, #0
    mov x8, #93
    svc #0
fail:
    mov x0, #4
    mov x8, #93
    svc #0
.data
.balign 8
path_dir:       .asciz "dir"
path_file:      .asciz "dir/file.txt"
path_file_rel:  .asciz "file.txt"
path_dang:      .asciz "dang"
path_root:      .asciz "/"
target_missing: .asciz "missing"
data_abcd:      .ascii "abcd"
empty_path:     .asciz ""
.balign 16
cwd_buf:        .space 64
io_buf:         .space 16
stat_buf:       .space 128
stat_buf2:      .space 128
