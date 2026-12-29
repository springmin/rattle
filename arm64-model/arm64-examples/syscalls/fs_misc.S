// SPDX-License-Identifier: Apache-2.0
// Exercises filesystem/process miscellaneous syscalls: mknodat(33),
// linkat(37), nfsservctl(42), utimensat(88)/utimensat_time64(412), acct(89),
// remap_file_pages(234), migrate_pages(238), arch_specific_syscall(244).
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

    // mknodat success, duplicate and invalid-type errors.
    ADDR x9, at_fdcwd_val
    ldr x19, [x9]
    mov x0, x19
    ADDR x1, newfile
    mov x2, #33188
    mov x3, #0
    mov x8, #33
    svc #0
    cbnz x0, fail
    mov x0, x19
    ADDR x1, newfile
    mov x2, #33188
    mov x3, #0
    mov x8, #33
    svc #0
    cmn x0, #17
    b.ne fail
    mov x0, x19
    ADDR x1, badtype
    mov x2, #40960
    mov x3, #0
    mov x8, #33
    svc #0
    cmn x0, #22
    b.ne fail

    // linkat success and validation.
    mov x0, x19
    ADDR x1, newfile
    mov x2, x19
    ADDR x3, hardlink
    mov x4, #0
    mov x5, #0
    mov x8, #37
    svc #0
    cbnz x0, fail
    mov x0, x19
    ADDR x1, newfile
    mov x2, x19
    ADDR x3, hardlink
    mov x4, #0
    mov x5, #0
    mov x8, #37
    svc #0
    cmn x0, #17
    b.ne fail
    mov x0, x19
    ADDR x1, absent
    mov x2, x19
    ADDR x3, hardlink
    mov x4, #0
    mov x5, #0
    mov x8, #37
    svc #0
    cmn x0, #2
    b.ne fail
    mov x0, x19
    ADDR x1, newfile
    mov x2, x19
    ADDR x3, newfile
    mov x4, #0
    mov x5, #0
    mov x8, #37
    svc #0
    cmn x0, #17
    b.ne fail
    mov x0, x19
    ADDR x1, newfile
    mov x2, x19
    ADDR x3, hardlink
    mov x4, #1
    mov x5, #0
    mov x8, #37
    svc #0
    cmn x0, #22
    b.ne fail

    // utimensat and utimensat_time64 valid/error paths.
    mov x0, x19
    ADDR x1, newfile
    ADDR x2, times_buf
    mov x3, #0
    mov x8, #88
    svc #0
    cbnz x0, fail
    mov x0, x19
    ADDR x1, newfile
    ADDR x2, times_buf
    mov x3, #0
    mov x8, #412
    svc #0
    cbnz x0, fail
    mov x0, x19
    ADDR x1, newfile
    mov x2, #0
    mov x3, #0
    mov x8, #88
    svc #0
    cbnz x0, fail
    mov x0, x19
    ADDR x1, newfile
    ADDR x2, bad_times
    mov x3, #0
    mov x8, #88
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, x19
    ADDR x1, newfile
    ADDR x2, times_buf
    mov x3, #1
    mov x8, #88
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, x19
    mov x1, #0
    ADDR x2, times_buf
    mov x3, #0
    mov x8, #88
    svc #0
    cmn x0, #14
    b.ne fail
    mov x0, x19
    ADDR x1, absent
    ADDR x2, times_buf
    mov x3, #0
    mov x8, #88
    svc #0
    cmn x0, #2
    b.ne fail

    // acct set/clear/errors.
    ADDR x0, newfile
    mov x8, #89
    svc #0
    cbnz x0, fail
    mov x0, #0
    mov x8, #89
    svc #0
    cbnz x0, fail
    ADDR x0, absent
    mov x8, #89
    svc #0
    cmn x0, #2
    b.ne fail

    // remap_file_pages validation.
    mov x0, #0x2000
    mov x1, #0x1000
    mov x2, #3
    mov x3, #0
    mov x4, #0
    mov x8, #234
    svc #0
    cbnz x0, fail
    mov x0, #0x2000
    mov x1, #0x1000
    mov x2, #3
    mov x3, #0
    mov x4, #1
    mov x8, #234
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #0x2001
    mov x1, #0x1000
    mov x2, #3
    mov x3, #0
    mov x4, #0
    mov x8, #234
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #0x2000
    mov x1, #0
    mov x2, #3
    mov x3, #0
    mov x4, #0
    mov x8, #234
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #0x2000
    mov x1, #0x1000
    mov x2, #8
    mov x3, #0
    mov x4, #0
    mov x8, #234
    svc #0
    cmn x0, #22
    b.ne fail
    ADDR x9, overflow_addr
    ldr x0, [x9]
    mov x1, #0x2000
    mov x2, #3
    mov x3, #0
    mov x4, #0
    mov x8, #234
    svc #0
    cmn x0, #12
    b.ne fail

    // migrate_pages validation and success.
    mov x0, #1
    mov x1, #64
    ADDR x2, old_mask1
    ADDR x3, new_mask2
    mov x8, #238
    svc #0
    cbnz x0, fail
    mov x0, #1
    mov x1, #0
    ADDR x2, old_mask1
    ADDR x3, new_mask2
    mov x8, #238
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #1
    mov x1, #65
    ADDR x2, old_mask1
    ADDR x3, new_mask2
    mov x8, #238
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #1
    mov x1, #1
    ADDR x2, old_mask3
    ADDR x3, new_mask2
    mov x8, #238
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #1
    mov x1, #64
    mov x2, #0
    ADDR x3, new_mask2
    mov x8, #238
    svc #0
    cmn x0, #14
    b.ne fail
    mov x0, #99
    mov x1, #64
    ADDR x2, old_mask1
    ADDR x3, new_mask2
    mov x8, #238
    svc #0
    cmn x0, #3
    b.ne fail

    // ENOSYS placeholders.
    mov x0, #0
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x8, #42
    svc #0
    cmn x0, #38
    b.ne fail
    mov x8, #244
    svc #0
    cmn x0, #38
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
overflow_addr: .quad 0xFFFFFFFFFFFFF000
times_buf: .quad 5, 6, 7, 8
bad_times: .quad 1, 1000000000, 0, 0
old_mask1: .quad 1
new_mask2: .quad 2
old_mask3: .quad 3
newfile: .asciz "fsmisc_file"
hardlink: .asciz "fsmisc_link"
badtype: .asciz "fsmisc_bad"
absent: .asciz "fsmisc_absent"
