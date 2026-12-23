// SPDX-License-Identifier: Apache-2.0
// Exercises directory/path syscalls in arm64-run: mkdirat, symlinkat,
// readlinkat, getdents64, unlinkat, directory/symlink fstatat and openat
// directory/O_DIRECTORY/symlink-follow semantics.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm

_start:
    sub sp, sp, #64

    // mkdirat: create "dir"; duplicate -> -EEXIST; missing parent -> -ENOENT.
    mov x0, #-100
    ADDR x1, path_dir
    mov x2, #0755
    mov x8, #34
    svc #0
    cbnz x0, fail
    mov x0, #-100
    ADDR x1, path_dir
    mov x2, #0755
    mov x8, #34
    svc #0
    cmn x0, #17
    b.ne fail
    mov x0, #-100
    ADDR x1, path_missing_parent
    mov x2, #0755
    mov x8, #34
    svc #0
    cmn x0, #2
    b.ne fail

    // openat directory with O_DIRECTORY -> fd 3; O_DIRECTORY on a file later fails.
    mov x0, #-100
    ADDR x1, path_dir
    movz x2, #0x4000
    mov x3, #0
    mov x8, #56
    svc #0
    cmp x0, #3
    b.ne fail
    mov x25, x0

    // Create/write/read "dir/file.txt".
    mov x0, #-100
    ADDR x1, path_file
    mov x2, #0x42
    mov x3, #0644
    mov x8, #56
    svc #0
    cmp x0, #4
    b.ne fail
    mov x19, x0
    mov x0, x19
    ADDR x1, file_data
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
    mov x0, x19
    ADDR x1, io_buf
    mov x2, #5
    mov x8, #63
    svc #0
    cmp x0, #5
    b.ne fail
    ADDR x9, io_buf
    ldrb w1, [x9]
    cmp w1, #0x68
    b.ne fail
    mov x0, x19
    mov x8, #57
    svc #0
    cbnz x0, fail

    // symlinkat("file.txt", AT_FDCWD, "dir/link"), duplicate EEXIST.
    ADDR x0, target_file
    mov x1, #-100
    ADDR x2, path_link
    mov x8, #36
    svc #0
    cbnz x0, fail
    ADDR x0, target_file
    mov x1, #-100
    ADDR x2, path_link
    mov x8, #36
    svc #0
    cmn x0, #17
    b.ne fail

    // readlinkat full/truncated, on regular file EINVAL, missing ENOENT.
    mov x0, #-100
    ADDR x1, path_link
    ADDR x2, rl_buf
    mov x3, #32
    mov x8, #78
    svc #0
    cmp x0, #8
    b.ne fail
    ADDR x9, rl_buf
    ldrb w1, [x9]
    cmp w1, #0x66
    b.ne fail
    ldrb w1, [x9, #7]
    cmp w1, #0x74
    b.ne fail
    mov x0, #-100
    ADDR x1, path_link
    ADDR x2, rl_buf2
    mov x3, #3
    mov x8, #78
    svc #0
    cmp x0, #3
    b.ne fail
    ADDR x9, rl_buf2
    ldrb w1, [x9]
    cmp w1, #0x66
    b.ne fail
    ldrb w1, [x9, #2]
    cmp w1, #0x6c
    b.ne fail
    mov x0, #-100
    ADDR x1, path_file
    ADDR x2, rl_buf
    mov x3, #32
    mov x8, #78
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #-100
    ADDR x1, path_missing
    ADDR x2, rl_buf
    mov x3, #32
    mov x8, #78
    svc #0
    cmn x0, #2
    b.ne fail

    // openat follows the symlink and reads the file contents.
    mov x0, #-100
    ADDR x1, path_link
    mov x2, #0
    mov x3, #0
    mov x8, #56
    svc #0
    cmp x0, #4
    b.ne fail
    mov x20, x0
    mov x0, x20
    ADDR x1, io_buf
    mov x2, #5
    mov x8, #63
    svc #0
    cmp x0, #5
    b.ne fail
    ADDR x9, io_buf
    ldrb w1, [x9]
    cmp w1, #0x68
    b.ne fail
    mov x0, x20
    mov x8, #57
    svc #0
    cbnz x0, fail

    // fstatat directory/symlink metadata.
    mov x0, #-100
    ADDR x1, path_dir
    ADDR x2, stat_buf
    mov x3, #0
    mov x8, #79
    svc #0
    cbnz x0, fail
    ADDR x9, stat_buf
    ldr w1, [x9, #16]
    mov w2, #0x41ED
    cmp w1, w2
    b.ne fail
    ldr w1, [x9, #20]
    cmp w1, #2
    b.ne fail
    mov x0, #-100
    ADDR x1, path_link
    ADDR x2, stat_buf
    mov x3, #0x100
    mov x8, #79
    svc #0
    cbnz x0, fail
    ADDR x9, stat_buf
    ldr w1, [x9, #16]
    mov w2, #0xA1FF
    cmp w1, w2
    b.ne fail
    ldr x1, [x9, #48]
    cmp x1, #8
    b.ne fail
    mov x0, #-100
    ADDR x1, path_link
    ADDR x2, stat_buf2
    mov x3, #0
    mov x8, #79
    svc #0
    cbnz x0, fail
    ADDR x9, stat_buf2
    ldr w1, [x9, #16]
    mov w2, #0x81A4
    cmp w1, w2
    b.ne fail
    ldr x1, [x9, #48]
    cmp x1, #5
    b.ne fail

    // getdents64 lists ".", "..", "file.txt" (DT_REG) and "link" (DT_LNK).
    mov x0, x25
    ADDR x1, dir_buf
    mov x2, #512
    mov x8, #61
    svc #0
    cmp x0, #24
    b.lt fail
    ADDR x20, dir_buf
    ldrh w1, [x20, #16]
    cmp w1, #24
    b.ne fail
    ldrb w2, [x20, #18]
    cmp w2, #4
    b.ne fail
    ldrb w1, [x20, #19]
    cmp w1, #0x2e
    b.ne fail
    ldrb w1, [x20, #20]
    cbnz w1, fail
    mov x21, x0
    mov w22, #0
    mov w23, #0
dents_loop:
    cbz x21, dents_done
    ldrh w1, [x20, #16]
    cbz w1, fail
    ldrb w2, [x20, #18]
    add x3, x20, #19
    ADDR x4, target_file
    bl streq
    cbz x0, dents_check_link
    cmp w2, #8
    b.ne fail
    mov w22, #1
dents_check_link:
    add x3, x20, #19
    ADDR x4, str_link
    bl streq
    cbz x0, dents_next
    cmp w2, #10
    b.ne fail
    mov w23, #1
dents_next:
    ldrh w1, [x20, #16]
    add x20, x20, x1
    sub x21, x21, x1
    b dents_loop
dents_done:
    cmp w22, #1
    b.ne fail
    cmp w23, #1
    b.ne fail
    // Second getdents64 at EOF returns 0.
    mov x0, x25
    ADDR x1, dir_buf
    mov x2, #512
    mov x8, #61
    svc #0
    cbnz x0, fail
    // getdents64 on a regular file fd -> -ENOTDIR.
    mov x0, #-100
    ADDR x1, path_file
    mov x2, #0
    mov x3, #0
    mov x8, #56
    svc #0
    cbz x0, fail
    mov x20, x0
    mov x0, x20
    ADDR x1, dir_buf
    mov x2, #512
    mov x8, #61
    svc #0
    cmn x0, #20
    b.ne fail
    mov x0, x20
    mov x8, #57
    svc #0
    cbnz x0, fail

    // unlinkat error and lifecycle checks.
    mov x0, #-100
    ADDR x1, path_dir
    mov x2, #0
    mov x8, #35
    svc #0
    cmn x0, #21
    b.ne fail
    mov x0, #-100
    ADDR x1, path_file
    mov x2, #0x200
    mov x8, #35
    svc #0
    cmn x0, #20
    b.ne fail
    mov x0, #-100
    ADDR x1, path_dir
    mov x2, #0x200
    mov x8, #35
    svc #0
    cmn x0, #39
    b.ne fail
    mov x0, #-100
    ADDR x1, path_file
    mov x2, #0x400
    mov x8, #35
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #-100
    ADDR x1, path_link
    mov x2, #0
    mov x8, #35
    svc #0
    cbnz x0, fail
    mov x0, #-100
    ADDR x1, path_link
    mov x2, #0
    mov x8, #35
    svc #0
    cmn x0, #2
    b.ne fail
    mov x0, #-100
    ADDR x1, path_file
    mov x2, #0
    mov x8, #35
    svc #0
    cbnz x0, fail
    mov x0, #-100
    ADDR x1, path_dir
    mov x2, #0x200
    mov x8, #35
    svc #0
    cbnz x0, fail
    mov x0, #-100
    ADDR x1, path_dir
    movz x2, #0x4000
    mov x3, #0
    mov x8, #56
    svc #0
    cmn x0, #2
    b.ne fail
    mov x0, x25
    mov x8, #57
    svc #0
    cbnz x0, fail

    mov x0, #0
    mov x8, #94
    svc #0

streq:
    ldrb w5, [x3], #1
    ldrb w6, [x4], #1
    cmp w5, w6
    b.ne streq_no
    cbnz w5, streq
    mov x0, #1
    ret
streq_no:
    mov x0, #0
    ret
fail:
    mov x0, #66
    mov x8, #94
    svc #0

.section .data
.balign 8
path_dir:
    .asciz "dir"
path_file:
    .asciz "dir/file.txt"
path_link:
    .asciz "dir/link"
path_missing_parent:
    .asciz "no/such"
path_missing:
    .asciz "missing"
target_file:
    .asciz "file.txt"
str_link:
    .asciz "link"
file_data:
    .ascii "hello"
.balign 8
rl_buf:
    .space 32
rl_buf2:
    .space 8
io_buf:
    .space 32
stat_buf:
    .space 128
stat_buf2:
    .space 128
dir_buf:
    .space 512
