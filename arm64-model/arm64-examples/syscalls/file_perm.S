// SPDX-License-Identifier: Apache-2.0
// Exercises Linux file permission semantics: creation mode/umask,
// fchmod/fchmodat, DAC checks in faccessat/openat/chdir, and stat modes.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm

_start:
    // Create dirs perm (0755) and secret (0700), file perm/f.txt (0666 & ~022).
    mov x0, #-100
    ADDR x1, path_perm
    mov x2, #0755
    mov x8, #34
    svc #0
    cbnz x0, fail
    mov x0, #-100
    ADDR x1, path_secret
    mov x2, #0700
    mov x8, #34
    svc #0
    cbnz x0, fail
    mov x0, #-100
    ADDR x1, path_f
    mov x2, #0x42
    mov x3, #0666
    mov x8, #56
    svc #0
    cmp x0, #3
    b.ne fail
    mov x19, x0
    mov x0, x19
    ADDR x1, stat_buf
    mov x8, #80
    svc #0
    cbnz x0, fail
    ADDR x9, stat_buf
    ldr w1, [x9, #16]
    movz w2, #0x81A4
    cmp w1, w2
    b.ne fail

    // fchmod to 0600 then fchmodat back to 0644.
    mov x0, x19
    mov x1, #0600
    mov x8, #52
    svc #0
    cbnz x0, fail
    mov x0, x19
    ADDR x1, stat_buf
    mov x8, #80
    svc #0
    cbnz x0, fail
    ADDR x9, stat_buf
    ldr w1, [x9, #16]
    movz w2, #0x8180
    cmp w1, w2
    b.ne fail
    mov x0, #-100
    ADDR x1, path_f
    mov x2, #0644
    mov x8, #53
    svc #0
    cbnz x0, fail
    mov x0, x19
    ADDR x1, stat_buf
    mov x8, #80
    svc #0
    cbnz x0, fail
    ADDR x9, stat_buf
    ldr w1, [x9, #16]
    movz w2, #0x81A4
    cmp w1, w2
    b.ne fail
    mov x0, x19
    mov x1, #0x1000
    mov x8, #52
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #99
    mov x1, #0600
    mov x8, #52
    svc #0
    cmn x0, #9
    b.ne fail
    mov x0, #-100
    ADDR x1, path_missing
    mov x2, #0644
    mov x8, #53
    svc #0
    cmn x0, #2
    b.ne fail

    // Create root-only file perm/ro.txt (0600), close fds.
    mov x0, #-100
    ADDR x1, path_ro
    mov x2, #0x42
    mov x3, #0600
    mov x8, #56
    svc #0
    cmp x0, #4
    b.ne fail
    mov x20, x0
    mov x0, x19
    mov x8, #57
    svc #0
    cbnz x0, fail
    mov x0, x20
    mov x8, #57
    svc #0
    cbnz x0, fail

    // umask(0) returns 022; create world-writable dir "world".
    mov x0, #0
    mov x8, #166
    svc #0
    cmp x0, #0x12
    b.ne fail
    mov x0, #-100
    ADDR x1, path_world
    mov x2, #0777
    mov x8, #34
    svc #0
    cbnz x0, fail

    // Drop to uid 1000; all modeled files are owned by root.
    mov x0, #1000
    mov x8, #146
    svc #0
    cbnz x0, fail

    // Read allowed by other-read bit; write/exec denied.
    mov x0, #-100
    ADDR x1, path_f
    mov x2, #4
    mov x8, #48
    svc #0
    cbnz x0, fail
    mov x0, #-100
    ADDR x1, path_f
    mov x2, #2
    mov x8, #48
    svc #0
    cmn x0, #13
    b.ne fail
    mov x0, #-100
    ADDR x1, path_f
    mov x2, #1
    mov x8, #48
    svc #0
    cmn x0, #13
    b.ne fail
    mov x0, #-100
    ADDR x1, path_ro
    mov x2, #4
    mov x8, #48
    svc #0
    cmn x0, #13
    b.ne fail
    mov x0, #-100
    ADDR x1, path_secret
    mov x2, #1
    mov x8, #48
    svc #0
    cmn x0, #13
    b.ne fail
    ADDR x0, path_secret
    mov x8, #49
    svc #0
    cmn x0, #13
    b.ne fail

    // Open read succeeds; read-write/root-only/create in 0755 dir denied.
    mov x0, #-100
    ADDR x1, path_f
    mov x2, #0
    mov x3, #0
    mov x8, #56
    svc #0
    cmp x0, #3
    b.ne fail
    mov x19, x0
    mov x0, x19
    mov x1, #0600
    mov x8, #52
    svc #0
    cmn x0, #1
    b.ne fail
    mov x0, #-100
    ADDR x1, path_f
    mov x2, #0600
    mov x8, #53
    svc #0
    cmn x0, #1
    b.ne fail
    mov x0, #-100
    ADDR x1, path_f
    mov x2, #2
    mov x3, #0
    mov x8, #56
    svc #0
    cmn x0, #13
    b.ne fail
    mov x0, #-100
    ADDR x1, path_ro
    mov x2, #0
    mov x3, #0
    mov x8, #56
    svc #0
    cmn x0, #13
    b.ne fail
    mov x0, #-100
    ADDR x1, path_new
    mov x2, #0x42
    mov x3, #0644
    mov x8, #56
    svc #0
    cmn x0, #13
    b.ne fail
    mov x0, x19
    mov x8, #57
    svc #0
    cbnz x0, fail

    // chdir into world-readable 0755 perm works; secret 0700 denies.
    ADDR x0, path_perm
    mov x8, #49
    svc #0
    cbnz x0, fail
    ADDR x0, path_root
    mov x8, #49
    svc #0
    cbnz x0, fail

    // Non-root create in 0777 world succeeds with mode 0666 (umask 0).
    mov x0, #-100
    ADDR x1, path_own
    mov x2, #0x42
    mov x3, #0666
    mov x8, #56
    svc #0
    cmp x0, #3
    b.ne fail
    mov x19, x0
    mov x0, x19
    ADDR x1, stat_buf
    mov x8, #80
    svc #0
    cbnz x0, fail
    ADDR x9, stat_buf
    ldr w1, [x9, #16]
    movz w2, #0x81B6
    cmp w1, w2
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
path_perm:    .asciz "perm"
path_secret:  .asciz "secret"
path_f:       .asciz "perm/f.txt"
path_ro:      .asciz "perm/ro.txt"
path_missing: .asciz "perm/missing"
path_new:     .asciz "perm/new.txt"
path_world:   .asciz "world"
path_own:     .asciz "world/own.txt"
path_root:    .asciz "/"
.balign 16
stat_buf:     .space 128
