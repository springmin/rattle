// SPDX-License-Identifier: Apache-2.0
// Exercises execveat(281): flags/path/fd validation, AT_EMPTY_PATH and
// AT_SYMLINK_NOFOLLOW errors, dirfd-relative path resolution (including a
// symlink follow check) and final image replacement with argv/envp.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm

_start:
    sub sp, sp, #256
    ADDR x9, arg0
    str x9, [sp, #64]
    ADDR x9, arg1
    str x9, [sp, #72]
    str xzr, [sp, #80]
    ADDR x9, env0
    str x9, [sp, #96]
    str xzr, [sp, #104]
    add x20, sp, #64
    add x21, sp, #96

    // Create/open internal directory exdir (already present on host for QEMU).
    mov x0, #-100
    ADDR x1, path_dir
    movz x2, #0x01ED
    mov x8, #34
    svc #0
    cmn x0, #17
    b.eq dir_exists
    cbnz x0, fail
dir_exists:
    mov x0, #-100
    ADDR x1, path_dir
    mov x2, #0
    mov x3, #0
    mov x8, #56
    svc #0
    cmp x0, #3
    b.ne fail
    mov x19, x0

    // Invalid flags, NULL path, missing path, empty path without AT_EMPTY_PATH.
    mov x0, #-100
    ADDR x1, path_target_full
    mov x2, x20
    mov x3, x21
    mov x4, #0x800
    mov x8, #281
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #-100
    mov x1, #0
    mov x2, x20
    mov x3, x21
    mov x4, #0
    mov x8, #281
    svc #0
    cmn x0, #14
    b.ne fail
    mov x0, #-100
    ADDR x1, path_missing
    mov x2, x20
    mov x3, x21
    mov x4, #0
    mov x8, #281
    svc #0
    cmn x0, #2
    b.ne fail
    mov x0, #-100
    ADDR x1, path_empty
    mov x2, x20
    mov x3, x21
    mov x4, #0
    mov x8, #281
    svc #0
    cmn x0, #2
    b.ne fail

    // Empty path AT_EMPTY_PATH: AT_FDCWD and directory fd both EACCES,
    // invalid fd is EBADF.
    mov x0, #-100
    ADDR x1, path_empty
    mov x2, x20
    mov x3, x21
    mov x4, #0x1000
    mov x8, #281
    svc #0
    cmn x0, #13
    b.ne fail
    mov x0, x19
    ADDR x1, path_empty
    mov x2, x20
    mov x3, x21
    mov x4, #0x1000
    mov x8, #281
    svc #0
    cmn x0, #13
    b.ne fail
    mov x0, #999
    ADDR x1, path_empty
    mov x2, x20
    mov x3, x21
    mov x4, #0x1000
    mov x8, #281
    svc #0
    cmn x0, #9
    b.ne fail

    // Invalid dirfd with a normal relative path is EBADF.
    mov x0, #999
    ADDR x1, path_rel_target
    mov x2, x20
    mov x3, x21
    mov x4, #0
    mov x8, #281
    svc #0
    cmn x0, #9
    b.ne fail

    // Symlink with AT_SYMLINK_NOFOLLOW returns ELOOP.
    ADDR x0, path_rel_target
    mov x1, #-100
    ADDR x2, path_link_full
    mov x8, #36
    svc #0
    cbnz x0, fail
    mov x0, x19
    ADDR x1, path_rel_link
    mov x2, x20
    mov x3, x21
    mov x4, #0x100
    mov x8, #281
    svc #0
    cmn x0, #40
    b.ne fail

    // Final successful dirfd-relative execveat replaces the image.
    mov x0, x19
    ADDR x1, path_rel_target
    mov x2, x20
    mov x3, x21
    mov x4, #0
    mov x8, #281
    svc #0
    // Success must not return.
    mov x0, #70
    mov x8, #94
    svc #0
fail:
    mov x0, #70
    mov x8, #94
    svc #0

.section .data
.balign 8
path_dir: .asciz "exdir"
path_target_full: .asciz "exdir/execve_target"
path_missing: .asciz "exdir/no_such_execveat_target"
path_rel_target: .asciz "execve_target"
path_link_full: .asciz "exdir/link_target"
path_rel_link: .asciz "link_target"
path_empty: .asciz ""
arg0: .asciz "execveat_main"
arg1: .asciz "HELLO_ARG"
env0: .asciz "EXEC_ENV=OK"
