// SPDX-License-Identifier: Apache-2.0
// Exercises openat2(437): struct open_how size/validation, open flags/mode,
// RESOLVE_NO_SYMLINKS/BENEATH/IN_ROOT, dirfd-relative opens and creation.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro OPENAT2 dirfd, pathlabel, howlabel, size
    mov x0, \dirfd
    ADDR x1, \pathlabel
    ADDR x2, \howlabel
    mov x3, \size
    mov x8, #437
    svc #0
.endm

_start:
    mov x22, #-100
    // Create oa2dir, oa2dir/inner.txt and symlink oa2link -> oa2dir/inner.txt.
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
    mov x0, x0
    mov x8, #57
    svc #0
    cbnz x0, fail
    ADDR x0, path_inner
    mov x1, #-100
    ADDR x2, path_link
    mov x8, #36
    svc #0
    cbnz x0, fail

    // Normal open -> fd 3.
    OPENAT2 x22, path_inner, how_normal, #24
    cmp x0, #3
    b.ne fail
    mov x19, x0

    // NULL how/path -> EFAULT; size 16 -> EINVAL; size 32 -> E2BIG.
    mov x0, #-100
    ADDR x1, path_inner
    mov x2, #0
    mov x3, #24
    mov x8, #437
    svc #0
    cmn x0, #14
    b.ne fail
    mov x0, #-100
    mov x1, #0
    ADDR x2, how_normal
    mov x3, #24
    mov x8, #437
    svc #0
    cmn x0, #14
    b.ne fail
    OPENAT2 x22, path_inner, how_normal, #16
    cmn x0, #22
    b.ne fail
    OPENAT2 x22, path_inner, how_normal, #32
    cmn x0, #7
    b.ne fail

    // Bad flags, mode without O_CREAT, unknown resolve, BENEATH+IN_ROOT -> EINVAL.
    OPENAT2 x22, path_inner, how_badflag, #24
    cmn x0, #22
    b.ne fail
    OPENAT2 x22, path_inner, how_mode, #24
    cmn x0, #22
    b.ne fail
    OPENAT2 x22, path_inner, how_badres, #24
    cmn x0, #22
    b.ne fail
    OPENAT2 x22, path_inner, how_both, #24
    cmn x0, #22
    b.ne fail

    // Missing path -> ENOENT.
    OPENAT2 x22, path_missing, how_normal, #24
    cmn x0, #2
    b.ne fail

    // O_CREAT uses open_how.mode (0640) and allocates fd 4.
    OPENAT2 x22, path_new, how_create, #24
    cmp x0, #4
    b.ne fail
    mov x20, x0
    mov x0, x20
    ADDR x1, stat_buf
    mov x8, #80
    svc #0
    cbnz x0, fail
    ADDR x9, stat_buf
    ldr w1, [x9, #16]
    movz w2, #0x81A0
    cmp w1, w2
    b.ne fail
    mov x0, x20
    mov x8, #57
    svc #0
    cbnz x0, fail

    // Symlink follows by default, fails with ELOOP under RESOLVE_NO_SYMLINKS.
    OPENAT2 x22, path_link, how_normal, #24
    cmp x0, #4
    b.ne fail
    mov x0, x0
    mov x8, #57
    svc #0
    cbnz x0, fail
    OPENAT2 x22, path_link, how_nosym, #24
    cmn x0, #40
    b.ne fail

    // RESOLVE_BENEATH rejects absolute paths.
    OPENAT2 x22, path_root_inner, how_beneath, #24
    cmn x0, #18
    b.ne fail

    // Open oa2dir as fd 4 for dirfd-relative tests.
    mov x0, #-100
    ADDR x1, path_dir
    mov x2, #0
    mov x3, #0
    mov x8, #56
    svc #0
    cmp x0, #4
    b.ne fail
    mov x20, x0

    // Relative inner.txt succeeds normally and beneath; allocates fd 5.
    OPENAT2 x20, path_short, how_normal, #24
    cmp x0, #5
    b.ne fail
    mov x0, x0
    mov x8, #57
    svc #0
    cbnz x0, fail
    OPENAT2 x20, path_short, how_beneath, #24
    cmp x0, #5
    b.ne fail
    mov x0, x0
    mov x8, #57
    svc #0
    cbnz x0, fail

    // Escaping via .. fails RESOLVE_BENEATH; absolute path works under IN_ROOT.
    OPENAT2 x20, path_escape, how_beneath, #24
    cmn x0, #18
    b.ne fail
    OPENAT2 x20, path_root_inner, how_inroot, #24
    cmp x0, #5
    b.ne fail
    mov x0, x0
    mov x8, #57
    svc #0
    cbnz x0, fail

    // Invalid dirfd -> EBADF; regular-file dirfd -> ENOTDIR.
    mov x21, #999
    OPENAT2 x21, path_short, how_normal, #24
    cmn x0, #9
    b.ne fail
    OPENAT2 x19, path_short, how_normal, #24
    cmn x0, #20
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #83
    mov x8, #94
    svc #0
.data
path_dir: .asciz "oa2dir"
path_inner: .asciz "oa2dir/inner.txt"
path_link: .asciz "oa2link"
path_new: .asciz "oa2dir/new.txt"
path_missing: .asciz "oa2dir/missing.txt"
path_short: .asciz "inner.txt"
path_escape: .asciz "../inner.txt"
path_root_inner: .asciz "/inner.txt"
.balign 8
how_normal: .quad 0, 0, 0
how_create: .quad 0x42, 0x1A0, 0
how_badflag: .quad 0x80000000, 0, 0
how_mode: .quad 0, 0x1A4, 0
how_badres: .quad 0, 0, 0x1000
how_nosym: .quad 0, 0, 4
how_beneath: .quad 0, 0, 8
how_inroot: .quad 0, 0, 0x10
how_both: .quad 0, 0, 0x18
.balign 16
stat_buf: .space 128
