// SPDX-License-Identifier: Apache-2.0
// Exercises fchmodat2(452): flags validation, symlink nofollow/follow,
// AT_EMPTY_PATH, dirfd-relative resolution and non-root EPERM.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECK_STAT_MODE reg, expected
    mov x0, \reg
    ADDR x1, stat_buf
    mov x8, #80
    svc #0
    cbnz x0, fail
    ADDR x9, stat_buf
    ldr w1, [x9, #16]
    movz w2, \expected
    cmp w1, w2
    b.ne fail
.endm

_start:
    // Create directory fc2dir, file fc2dir/inner.txt (fd 3), and symlink fc2link.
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
    ADDR x0, path_file
    mov x1, #-100
    ADDR x2, path_link
    mov x8, #36
    svc #0
    cbnz x0, fail

    // Invalid flags -> EINVAL, NULL path -> EFAULT, missing -> ENOENT.
    mov x0, #-100
    ADDR x1, path_file
    mov x2, #0600
    movz x3, #0x8000, lsl #16
    mov x8, #452
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #-100
    mov x1, #0
    mov x2, #0600
    mov x3, #0
    mov x8, #452
    svc #0
    cmn x0, #14
    b.ne fail
    mov x0, #-100
    ADDR x1, path_missing
    mov x2, #0600
    mov x3, #0
    mov x8, #452
    svc #0
    cmn x0, #2
    b.ne fail

    // Normal path update to 0600.
    mov x0, #-100
    ADDR x1, path_file
    mov x2, #0600
    mov x3, #0
    mov x8, #452
    svc #0
    cbnz x0, fail
    CHECK_STAT_MODE x19, #0x8180

    // High mode bits are ignored (mode masked to permission bits): 0100640 -> 0640.
    mov x0, #-100
    ADDR x1, path_file
    movz x2, #0x01A0
    movk x2, #1, lsl #16
    mov x3, #0
    mov x8, #452
    svc #0
    cbnz x0, fail
    CHECK_STAT_MODE x19, #0x81A0

    // AT_SYMLINK_NOFOLLOW on a symlink returns EOPNOTSUPP without changing target.
    mov x0, #-100
    ADDR x1, path_link
    mov x2, #0600
    mov x3, #0x100
    mov x8, #452
    svc #0
    cmn x0, #95
    b.ne fail
    CHECK_STAT_MODE x19, #0x81A0

    // Following the symlink updates the target file.
    mov x0, #-100
    ADDR x1, path_link
    mov x2, #0644
    mov x3, #0
    mov x8, #452
    svc #0
    cbnz x0, fail
    CHECK_STAT_MODE x19, #0x81A4

    // AT_SYMLINK_NOFOLLOW on a regular file succeeds.
    mov x0, #-100
    ADDR x1, path_file
    mov x2, #0604
    mov x3, #0x100
    mov x8, #452
    svc #0
    cbnz x0, fail
    CHECK_STAT_MODE x19, #0x8184

    // Empty pathname requires AT_EMPTY_PATH.
    mov x0, #-100
    ADDR x1, path_empty
    mov x2, #0640
    mov x3, #0
    mov x8, #452
    svc #0
    cmn x0, #2
    b.ne fail
    // AT_EMPTY_PATH updates the open file's mode.
    mov x0, x19
    ADDR x1, path_empty
    mov x2, #0600
    mov x3, #0x1000
    mov x8, #452
    svc #0
    cbnz x0, fail
    CHECK_STAT_MODE x19, #0x8180
    // Invalid fd with AT_EMPTY_PATH -> EBADF.
    mov x0, #999
    ADDR x1, path_empty
    mov x2, #0600
    mov x3, #0x1000
    mov x8, #452
    svc #0
    cmn x0, #9
    b.ne fail

    // Open fc2dir as fd 4 for dirfd-relative paths.
    mov x0, #-100
    ADDR x1, path_dir
    mov x2, #0
    mov x3, #0
    mov x8, #56
    svc #0
    cmp x0, #4
    b.ne fail
    mov x20, x0
    mov x0, x20
    ADDR x1, path_inner
    mov x2, #0640
    mov x3, #0
    mov x8, #452
    svc #0
    cbnz x0, fail
    CHECK_STAT_MODE x19, #0x81A0
    // Invalid dirfd -> EBADF; regular-file dirfd -> ENOTDIR.
    mov x0, #999
    ADDR x1, path_inner
    mov x2, #0600
    mov x3, #0
    mov x8, #452
    svc #0
    cmn x0, #9
    b.ne fail
    mov x0, x19
    ADDR x1, path_inner
    mov x2, #0600
    mov x3, #0
    mov x8, #452
    svc #0
    cmn x0, #20
    b.ne fail
    // AT_EMPTY_PATH with an open directory fd updates the directory mode.
    mov x0, x20
    ADDR x1, path_empty
    mov x2, #0700
    mov x3, #0x1000
    mov x8, #452
    svc #0
    cbnz x0, fail
    CHECK_STAT_MODE x20, #0x41C0

    // Non-root ownership check returns EPERM, including AT_EMPTY_PATH.
    mov x0, #1000
    mov x8, #146
    svc #0
    cbnz x0, fail
    mov x0, #-100
    ADDR x1, path_file
    mov x2, #0600
    mov x3, #0
    mov x8, #452
    svc #0
    cmn x0, #1
    b.ne fail
    mov x0, x19
    ADDR x1, path_empty
    mov x2, #0600
    mov x3, #0x1000
    mov x8, #452
    svc #0
    cmn x0, #1
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #81
    mov x8, #94
    svc #0
.data
path_dir: .asciz "fc2dir"
path_file: .asciz "fc2dir/inner.txt"
path_link: .asciz "fc2link"
path_inner: .asciz "inner.txt"
path_missing: .asciz "fc2missing"
path_empty: .asciz ""
.balign 16
stat_buf: .space 128
