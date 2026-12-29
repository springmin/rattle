// SPDX-License-Identifier: Apache-2.0
// Exercises lookup_dcookie(18), umount2(39), mount(40), restart_syscall(128),
// clock_adjtime(266)/clock_adjtime64(405) and kcmp(272).
// Self-skips on QEMU when not root.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm

_start:
    mov x8, #174
    svc #0
    cbnz x0, skip

    // lookup_dcookie validation/errors.
    mov x0, #0
    ADDR x1, tmpbuf
    mov x2, #16
    mov x8, #18
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #0
    mov x1, #0
    mov x2, #16
    mov x8, #18
    svc #0
    cmn x0, #14
    b.ne fail
    mov x0, #0
    ADDR x1, tmpbuf
    mov x2, #0
    mov x8, #18
    svc #0
    cmn x0, #34
    b.ne fail

    // restart_syscall in a non-restart context returns EINTR.
    mov x8, #128
    svc #0
    cmn x0, #4
    b.ne fail

    // Prepare /mnt and /file paths, then mount/remount/umount validation.
    ADDR x9, at_fdcwd_val
    ldr x19, [x9]
    mov x0, x19
    ADDR x1, mntpath
    mov x2, #420
    mov x8, #34
    svc #0
    cbnz x0, fail
    mov x0, x19
    ADDR x1, filepath
    mov x2, #33188
    mov x3, #0
    mov x8, #33
    svc #0
    cbnz x0, fail
    ADDR x0, srcpath
    ADDR x1, mntpath
    ADDR x2, fstype
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #40
    svc #0
    cbnz x0, fail
    ADDR x0, srcpath
    ADDR x1, mntpath
    ADDR x2, fstype
    mov x3, #32
    mov x4, #0
    mov x5, #0
    mov x8, #40
    svc #0
    cbnz x0, fail
    // mount errors
    ADDR x0, srcpath
    ADDR x1, mntpath
    ADDR x2, fstype
    mov x3, #0x40000000
    mov x4, #0
    mov x5, #0
    mov x8, #40
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #0
    ADDR x1, mntpath
    ADDR x2, fstype
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #40
    svc #0
    cmn x0, #14
    b.ne fail
    ADDR x0, srcpath
    ADDR x1, missingpath
    ADDR x2, fstype
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #40
    svc #0
    cmn x0, #2
    b.ne fail
    ADDR x0, srcpath
    ADDR x1, filepath
    ADDR x2, fstype
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #40
    svc #0
    cmn x0, #20
    b.ne fail
    // umount success and validation
    ADDR x0, mntpath
    mov x1, #0
    mov x8, #39
    svc #0
    cbnz x0, fail
    ADDR x0, mntpath
    mov x1, #0
    mov x8, #39
    svc #0
    cmn x0, #22
    b.ne fail
    ADDR x0, mntpath
    mov x1, #16
    mov x8, #39
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #0
    mov x1, #0
    mov x8, #39
    svc #0
    cmn x0, #14
    b.ne fail

    // clock_adjtime query.
    mov x0, #0
    ADDR x1, timex_query
    mov x8, #266
    svc #0
    cbnz x0, fail
    ADDR x9, timex_query
    ldr x1, [x9, #72]
    cbz x1, fail
    // clock_adjtime set offset/status.
    ADDR x9, timex_set
    mov w1, #4113
    str w1, [x9]
    mov x1, #12345
    str x1, [x9, #8]
    mov w1, #7
    str w1, [x9, #40]
    mov x0, #0
    ADDR x1, timex_set
    mov x8, #266
    svc #0
    cbnz x0, fail
    ADDR x9, timex_set
    ldr x1, [x9, #8]
    mov x2, #12345
    cmp x1, x2
    b.ne fail
    ldr w1, [x9, #40]
    cmp w1, #7
    b.ne fail
    // clock_adjtime64 alias query.
    mov x0, #0
    ADDR x1, timex_query
    mov x8, #405
    svc #0
    cbnz x0, fail
    // clock_adjtime errors.
    mov x0, #99
    ADDR x1, timex_query
    mov x8, #266
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #0
    mov x1, #0
    mov x8, #266
    svc #0
    cmn x0, #14
    b.ne fail
    ADDR x9, timex_bad
    mov w1, #12288
    str w1, [x9]
    mov x0, #0
    ADDR x1, timex_bad
    mov x8, #266
    svc #0
    cmn x0, #22
    b.ne fail
    ADDR x9, timex_bad
    mov w1, #1048576
    str w1, [x9]
    mov x0, #0
    ADDR x1, timex_bad
    mov x8, #266
    svc #0
    cmn x0, #22
    b.ne fail

    // kcmp comparison and validation.
    mov x0, #1
    mov x1, #1
    mov x2, #1
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #272
    svc #0
    cbnz x0, fail
    mov x0, #1
    mov x1, #1
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #272
    svc #0
    cbnz x0, fail
    mov x0, #1
    mov x1, #1
    mov x2, #0
    mov x3, #0
    mov x4, #1
    mov x5, #0
    mov x8, #272
    svc #0
    cmp x0, #3
    b.ne fail
    mov x0, #1
    mov x1, #1
    mov x2, #0
    mov x3, #99
    mov x4, #0
    mov x5, #0
    mov x8, #272
    svc #0
    cmn x0, #9
    b.ne fail
    mov x0, #1
    mov x1, #1
    mov x2, #8
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #272
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #1
    mov x1, #1
    mov x2, #7
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #272
    svc #0
    cmn x0, #95
    b.ne fail
    mov x0, #1
    mov x1, #99
    mov x2, #1
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #272
    svc #0
    cmn x0, #3
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0
skip:
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #1
    mov x8, #94
    svc #0

.section .data
.balign 8
at_fdcwd_val: .quad 0xFFFFFFFFFFFFFF9C
tmpbuf: .space 16
timex_query: .space 208
timex_set: .space 208
timex_bad: .space 208
srcpath: .asciz "source"
mntpath: .asciz "m2mnt"
fstype: .asciz "tmpfs"
filepath: .asciz "m2file"
missingpath: .asciz "m2missing"
