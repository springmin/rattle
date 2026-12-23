// SPDX-License-Identifier: Apache-2.0
// Exercises getcwd, chdir and faccessat plus cwd-relative path resolution
// for mkdirat/openat/symlinkat in arm64-run.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro FAIL_IF_NOT cond
    b.\cond fail
.endm

_start:
    // getcwd at root returns 2 and stores "/\0".
    ADDR x1, cwd_buf
    mov x0, x1
    mov x1, #64
    mov x8, #17
    svc #0
    cmp x0, #2
    b.ne fail
    ADDR x9, cwd_buf
    ldrb w1, [x9]
    cmp w1, #0x2f
    b.ne fail
    ldrb w1, [x9, #1]
    cbnz w1, fail

    // getcwd error checks: small buffer ERANGE, size 0 EINVAL, NULL EFAULT.
    ADDR x0, cwd_buf
    mov x1, #1
    mov x8, #17
    svc #0
    cmn x0, #34
    b.ne fail
    ADDR x0, cwd_buf
    mov x1, #0
    mov x8, #17
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #0
    mov x1, #64
    mov x8, #17
    svc #0
    cmn x0, #14
    b.ne fail

    // Create cwdtest and check faccessat existence/mode errors.
    mov x0, #-100
    ADDR x1, path_cwdtest
    mov x2, #0
    mov x8, #34
    svc #0
    cbnz x0, fail
    mov x0, #-100
    ADDR x1, path_dirtop
    mov x2, #0
    mov x8, #48
    svc #0
    cbnz x0, fail
    mov x0, #-100
    ADDR x1, path_missing
    mov x2, #0
    mov x8, #48
    svc #0
    cmn x0, #2
    b.ne fail
    mov x0, #-100
    ADDR x1, path_dirtop
    mov x2, #8
    mov x8, #48
    svc #0
    cmn x0, #22
    b.ne fail

    // Create cwdtest/file.txt with content "hello".
    mov x0, #-100
    ADDR x1, path_file
    mov x2, #0x42
    mov x3, #0600
    mov x8, #56
    svc #0
    cmp x0, #3
    b.ne fail
    mov x19, x0
    mov x0, x19
    ADDR x1, hello_data
    mov x2, #5
    mov x8, #64
    svc #0
    cmp x0, #5
    b.ne fail
    mov x0, x19
    mov x8, #57
    svc #0
    cbnz x0, fail

    // faccessat on created file and symlink follows to file.
    mov x0, #-100
    ADDR x1, path_file
    mov x2, #4
    mov x8, #48
    svc #0
    cbnz x0, fail
    ADDR x0, target_file
    mov x1, #-100
    ADDR x2, path_lnk
    mov x8, #36
    svc #0
    cbnz x0, fail
    mov x0, #-100
    ADDR x1, path_lnk
    mov x2, #4
    mov x8, #48
    svc #0
    cbnz x0, fail

    // chdir relative, getcwd returns "/cwdtest", relative faccessat/openat work.
    ADDR x0, path_cwdtest
    mov x8, #49
    svc #0
    cbnz x0, fail
    ADDR x0, cwd_buf
    mov x1, #64
    mov x8, #17
    svc #0
    cmp x0, #9
    b.ne fail
    ADDR x9, cwd_buf
    ldrb w1, [x9, #1]
    cmp w1, #0x63
    b.ne fail
    ldrb w1, [x9, #8]
    cbnz w1, fail
    mov x0, #-100
    ADDR x1, path_file_rel
    mov x2, #4
    mov x8, #48
    svc #0
    cbnz x0, fail
    mov x0, #-100
    ADDR x1, path_file_rel
    mov x2, #0
    mov x3, #0
    mov x8, #56
    svc #0
    cmp x0, #3
    b.ne fail
    mov x19, x0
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
    ldrb w1, [x9, #4]
    cmp w1, #0x6f
    b.ne fail
    mov x0, x19
    mov x8, #57
    svc #0
    cbnz x0, fail
    mov x0, #-100
    ADDR x1, path_lnk_rel
    mov x2, #0
    mov x8, #48
    svc #0
    cbnz x0, fail

    // Relative mkdir/faccessat/chdir into subdirectory, then ../.. to root.
    mov x0, #-100
    ADDR x1, path_sub
    mov x2, #0
    mov x8, #34
    svc #0
    cbnz x0, fail
    mov x0, #-100
    ADDR x1, path_sub
    mov x2, #0
    mov x8, #48
    svc #0
    cbnz x0, fail
    ADDR x0, path_sub
    mov x8, #49
    svc #0
    cbnz x0, fail
    ADDR x0, cwd_buf
    mov x1, #64
    mov x8, #17
    svc #0
    cmp x0, #13
    b.ne fail
    ADDR x9, cwd_buf
    ldrb w1, [x9, #8]
    cmp w1, #0x2f
    b.ne fail
    ADDR x0, path_up2
    mov x8, #49
    svc #0
    cbnz x0, fail
    ADDR x0, cwd_buf
    mov x1, #64
    mov x8, #17
    svc #0
    cmp x0, #2
    b.ne fail

    // Absolute chdir, missing/file errors, and return to root.
    ADDR x0, path_abs_sub
    mov x8, #49
    svc #0
    cbnz x0, fail
    ADDR x0, cwd_buf
    mov x1, #64
    mov x8, #17
    svc #0
    cmp x0, #13
    b.ne fail
    ADDR x0, path_abs_root
    mov x8, #49
    svc #0
    cbnz x0, fail
    ADDR x0, cwd_buf
    mov x1, #64
    mov x8, #17
    svc #0
    cmp x0, #2
    b.ne fail
    ADDR x0, path_missing
    mov x8, #49
    svc #0
    cmn x0, #2
    b.ne fail
    ADDR x0, path_file
    mov x8, #49
    svc #0
    cmn x0, #20
    b.ne fail
    ADDR x0, path_cwdtest
    mov x8, #49
    svc #0
    cbnz x0, fail
    ADDR x0, path_file_rel
    mov x8, #49
    svc #0
    cmn x0, #20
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
path_top:       .asciz "top.txt"
path_missing:   .asciz "missing.txt"
path_dirtop:    .asciz "cwdtest"
path_cwdtest:   .asciz "cwdtest"
path_file:      .asciz "cwdtest/file.txt"
path_lnk:       .asciz "cwdtest/lnk"
path_file_rel:  .asciz "file.txt"
path_lnk_rel:   .asciz "lnk"
path_sub:       .asciz "sub"
path_up2:       .asciz "../.."
path_abs_sub:   .asciz "/cwdtest/sub"
path_abs_root:  .asciz "/"
target_file:    .asciz "file.txt"
hello_data:     .ascii "hello"
.balign 16
cwd_buf:        .space 64
io_buf:         .space 16
