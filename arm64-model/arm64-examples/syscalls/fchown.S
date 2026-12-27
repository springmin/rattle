// SPDX-License-Identifier: Apache-2.0
// Exercises fchown(55)/fchownat(54): ownership updates and stat reporting,
// -1 sentinel partial updates, flags/path/dirfd validation, symlink
// nofollow/follow, dirfd-relative paths and non-root EPERM.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECK_UID_GID
    ADDR x9, stat_buf
    ldr w1, [x9, #24]
    movz w2, #1000
    cmp w1, w2
    b.ne fail
    ldr w1, [x9, #28]
    cmp w1, w2
    b.ne fail
.endm

_start:
    // Create dir chdir and file chdir/inner (fd 5), open dir (fd 4) and
    // create/open chfile (fd 3).
    mov x0, #-100
    ADDR x1, path_dir
    mov x2, #0755
    mov x8, #34
    svc #0
    cbnz x0, fail
    mov x0, #-100
    ADDR x1, path_inner
    mov x2, #0x42
    mov x3, #0644
    mov x8, #56
    svc #0
    cmp x0, #3
    b.ne fail
    mov x21, x0
    mov x0, x21
    mov x8, #57
    svc #0
    cbnz x0, fail
    mov x0, #-100
    ADDR x1, path_dir
    mov x2, #0
    mov x3, #0
    mov x8, #56
    svc #0
    cmp x0, #3
    b.ne fail
    mov x20, x0
    mov x0, #-100
    ADDR x1, path_file
    mov x2, #0x42
    mov x3, #0644
    mov x8, #56
    svc #0
    cmp x0, #4
    b.ne fail
    mov x19, x0

    // fchown(fd, 1000, 1000) succeeds and fstat reports uid/gid 1000.
    mov x0, x19
    movz x1, #1000
    movz x2, #1000
    mov x8, #55
    svc #0
    cbnz x0, fail
    mov x0, x19
    ADDR x1, stat_buf
    mov x8, #80
    svc #0
    cbnz x0, fail
    CHECK_UID_GID

    // -1 sentinel leaves uid unchanged while setting gid.
    mov x0, x19
    mov x1, #-1
    movz x2, #1000
    mov x8, #55
    svc #0
    cbnz x0, fail
    mov x0, x19
    ADDR x1, stat_buf
    mov x8, #80
    svc #0
    cbnz x0, fail
    CHECK_UID_GID

    // fchownat by path succeeds and fstatat reports same owner.
    mov x0, #-100
    ADDR x1, path_file
    movz x2, #1000
    movz x3, #1000
    mov x4, #0
    mov x8, #54
    svc #0
    cbnz x0, fail
    mov x0, #-100
    ADDR x1, path_file
    ADDR x2, stat_buf
    mov x3, #0
    mov x8, #79
    svc #0
    cbnz x0, fail
    CHECK_UID_GID

    // Invalid flags, NULL path, missing path and invalid dirfd.
    mov x0, #-100
    ADDR x1, path_file
    movz x2, #1000
    movz x3, #1000
    movz x4, #0x8000, lsl #16
    mov x8, #54
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #-100
    mov x1, #0
    movz x2, #1000
    movz x3, #1000
    mov x4, #0
    mov x8, #54
    svc #0
    cmn x0, #14
    b.ne fail
    mov x0, #-100
    ADDR x1, path_missing
    movz x2, #1000
    movz x3, #1000
    mov x4, #0
    mov x8, #54
    svc #0
    cmn x0, #2
    b.ne fail
    mov x0, #999
    ADDR x1, path_file
    movz x2, #1000
    movz x3, #1000
    mov x4, #0
    mov x8, #54
    svc #0
    cmn x0, #9
    b.ne fail

    // Symlink nofollow updates the link; following updates the target.
    ADDR x0, path_file
    mov x1, #-100
    ADDR x2, path_link
    mov x8, #36
    svc #0
    cbnz x0, fail
    mov x0, #-100
    ADDR x1, path_link
    movz x2, #1000
    movz x3, #1000
    mov x4, #0x100
    mov x8, #54
    svc #0
    cbnz x0, fail
    mov x0, #-100
    ADDR x1, path_link
    ADDR x2, stat_buf
    mov x3, #0x100
    mov x8, #79
    svc #0
    cbnz x0, fail
    CHECK_UID_GID
    mov x0, #-100
    ADDR x1, path_link
    movz x2, #1000
    movz x3, #1000
    mov x4, #0
    mov x8, #54
    svc #0
    cbnz x0, fail
    mov x0, #-100
    ADDR x1, path_link
    ADDR x2, stat_buf
    mov x3, #0
    mov x8, #79
    svc #0
    cbnz x0, fail
    CHECK_UID_GID

    // dirfd-relative path update and regular-file dirfd ENOTDIR.
    mov x0, x20
    ADDR x1, path_inner_rel
    movz x2, #1000
    movz x3, #1000
    mov x4, #0
    mov x8, #54
    svc #0
    cbnz x0, fail
    mov x0, #-100
    ADDR x1, path_inner
    ADDR x2, stat_buf
    mov x3, #0
    mov x8, #79
    svc #0
    cbnz x0, fail
    CHECK_UID_GID
    mov x0, x19
    ADDR x1, path_inner_rel
    movz x2, #1000
    movz x3, #1000
    mov x4, #0
    mov x8, #54
    svc #0
    cmn x0, #20
    b.ne fail

    // Drop to non-root: changing uid or to an unjoined gid returns EPERM.
    mov x0, #1000
    mov x8, #146
    svc #0
    cbnz x0, fail
    mov x0, x19
    movz x1, #2000
    mov x2, #-1
    mov x8, #55
    svc #0
    cmn x0, #1
    b.ne fail
    mov x0, #-100
    ADDR x1, path_file
    movz x2, #1000
    movz x3, #2000
    mov x4, #0
    mov x8, #54
    svc #0
    cmn x0, #1
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #67
    mov x8, #94
    svc #0

.section .data
path_dir: .asciz "chdir"
path_inner: .asciz "chdir/inner"
path_inner_rel: .asciz "inner"
path_file: .asciz "chfile"
path_link: .asciz "chlink"
path_missing: .asciz "chmissing"
.balign 16
stat_buf: .space 128
