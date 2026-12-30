// SPDX-License-Identifier: Apache-2.0
// Exercises administrative syscalls: chroot(51), pivot_root(41), setns(268),
// ptrace(117), syslog(116), quotactl(60), kexec_load(104), kexec_file_load(294),
// init_module(105), finit_module(313), delete_module(106) and move_pages(239).
// Self-skips on QEMU when not root or when the core syscall is unavailable.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro SYSCALL nr
    mov x8, #\nr
    svc #0
.endm
.macro ZERO_REGS
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
.endm

_start:
    mov x8, #174
    svc #0
    cbnz x0, skip
    ADDR x9, at_fdcwd_val
    ldr x21, [x9]

    // Setup dirs and files.
    mov x0, x21
    ADDR x1, dir1
    mov x2, #493
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 34
    cbnz x0, fail
    mov x0, x21
    ADDR x1, dir2
    mov x2, #493
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 34
    cbnz x0, fail
    mov x0, x21
    ADDR x1, file1
    mov x2, #33188
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 33
    cbnz x0, fail
    mov x0, x21
    ADDR x1, modfile
    mov x2, #33188
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 33
    cbnz x0, fail

    // chroot: success, missing, non-dir, EFAULT and ENOSYS self-skip.
    ADDR x0, dir1
    ZERO_REGS
    SYSCALL 51
    cmn x0, #38
    b.eq skip
    cbnz x0, fail
    ADDR x0, absent
    ZERO_REGS
    SYSCALL 51
    cmn x0, #2
    b.ne fail
    ADDR x0, file1
    ZERO_REGS
    SYSCALL 51
    cmn x0, #20
    b.ne fail
    mov x0, #0
    ZERO_REGS
    SYSCALL 51
    cmn x0, #14
    b.ne fail

    // pivot_root: success, same, missing, non-dir and EFAULT.
    ADDR x0, dir1
    ADDR x1, dir2
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 41
    cbnz x0, fail
    ADDR x0, dir1
    ADDR x1, dir1
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 41
    cmn x0, #22
    b.ne fail
    ADDR x0, absent
    ADDR x1, dir2
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 41
    cmn x0, #2
    b.ne fail
    ADDR x0, dir1
    ADDR x1, file1
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 41
    cmn x0, #20
    b.ne fail
    mov x0, #0
    ADDR x1, dir2
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 41
    cmn x0, #14
    b.ne fail

    // Open file1 for setns / kexec_file_load.
    mov x0, x21
    ADDR x1, file1
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 56
    cmp x0, #3
    b.ne fail
    mov x19, x0
    // setns: valid single namespace, flag 0, invalid bits and bad fd.
    mov x0, x19
    ADDR x9, clone_new_uts_val
    ldr x1, [x9]
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 268
    cbnz x0, fail
    mov x0, x19
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 268
    cbnz x0, fail
    mov x0, x19
    mov x1, #1
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 268
    cmn x0, #22
    b.ne fail
    mov x0, x19
    ADDR x9, clone_multi_val
    ldr x1, [x9]
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 268
    cmn x0, #22
    b.ne fail
    mov x0, #99
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 268
    cmn x0, #9
    b.ne fail

    // ptrace: TRACEME, self peek/poke, detach, errors.
    ADDR x9, ptrace_buf
    ldr x23, [x9]
    mov x0, #0
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 117
    cbnz x0, fail
    mov x0, #2
    mov x1, #1
    ADDR x2, ptrace_buf
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 117
    cmp x0, x23
    b.ne fail
    mov x0, #5
    mov x1, #1
    ADDR x2, ptrace_buf
    ADDR x9, ptrace_new_val
    ldr x3, [x9]
    mov x4, #0
    mov x5, #0
    SYSCALL 117
    cbnz x0, fail
    ADDR x9, ptrace_buf
    ldr x1, [x9]
    cmp x1, x3
    b.ne fail
    mov x0, #17
    mov x1, #1
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 117
    cbnz x0, fail
    mov x0, #2
    mov x1, #1
    ADDR x2, ptrace_buf
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 117
    cmn x0, #3
    b.ne fail
    mov x0, #99
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 117
    cmn x0, #5
    b.ne fail

    // syslog: sizes, reads, clear, console level and validation.
    mov x0, #10
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 116
    cmp x0, #4096
    b.ne fail
    mov x0, #9
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 116
    cmp x0, #23
    b.ne fail
    mov x0, #3
    ADDR x1, syslog_buf
    mov x2, #64
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 116
    cmp x0, #23
    b.ne fail
    ADDR x9, syslog_buf
    ldrb w1, [x9]
    cmp w1, #97
    b.ne fail
    ldrb w1, [x9, #22]
    cmp w1, #10
    b.ne fail
    mov x0, #2
    ADDR x1, syslog_buf2
    mov x2, #5
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 116
    cmp x0, #5
    b.ne fail
    mov x0, #9
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 116
    cmp x0, #18
    b.ne fail
    mov x0, #4
    ADDR x1, syslog_buf3
    mov x2, #64
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 116
    cmp x0, #18
    b.ne fail
    ADDR x9, syslog_buf3
    ldrb w1, [x9]
    cmp w1, #45
    b.ne fail
    mov x0, #9
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 116
    cbnz x0, fail
    mov x0, #5
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 116
    cbnz x0, fail
    mov x0, #8
    mov x1, #0
    mov x2, #3
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 116
    cbnz x0, fail
    mov x0, #8
    mov x1, #0
    mov x2, #9
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 116
    cmn x0, #22
    b.ne fail
    mov x0, #6
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 116
    cbnz x0, fail
    mov x0, #7
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 116
    cbnz x0, fail
    mov x0, #2
    mov x1, #0
    mov x2, #5
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 116
    cmn x0, #14
    b.ne fail
    mov x0, #99
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 116
    cmn x0, #22
    b.ne fail

    // quotactl: sync, on, get-enabled, off, setquota, get and errors.
    ADDR x9, qcmd_sync_val
    ldr x0, [x9]
    ADDR x1, quotadev
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 60
    cbnz x0, fail
    ADDR x9, qcmd_on_val
    ldr x0, [x9]
    ADDR x1, quotadev
    mov x2, #1000
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 60
    cbnz x0, fail
    ADDR x9, qcmd_get_val
    ldr x0, [x9]
    ADDR x1, quotadev
    mov x2, #0
    ADDR x3, quota_out
    mov x4, #0
    mov x5, #0
    SYSCALL 60
    cbnz x0, fail
    ADDR x9, quota_out
    ldr x1, [x9]
    cmp x1, #1000
    b.ne fail
    ldr x1, [x9, #8]
    cmp x1, #1
    b.ne fail
    ADDR x9, qcmd_off_val
    ldr x0, [x9]
    ADDR x1, quotadev
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 60
    cbnz x0, fail
    ADDR x9, qcmd_set_val
    ldr x0, [x9]
    ADDR x1, quotadev
    mov x2, #0
    ADDR x3, quota_val
    mov x4, #0
    mov x5, #0
    SYSCALL 60
    cbnz x0, fail
    ADDR x9, qcmd_get_val
    ldr x0, [x9]
    ADDR x1, quotadev
    mov x2, #0
    ADDR x3, quota_out
    mov x4, #0
    mov x5, #0
    SYSCALL 60
    cbnz x0, fail
    ADDR x9, quota_out
    ldr x1, [x9]
    cmp x1, #777
    b.ne fail
    ldr x1, [x9, #8]
    cbnz x1, fail
    ADDR x9, qcmd_bad_val
    ldr x0, [x9]
    ADDR x1, quotadev
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 60
    cmn x0, #22
    b.ne fail
    ADDR x9, qcmd_sync_val
    ldr x0, [x9]
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 60
    cmn x0, #14
    b.ne fail
    ADDR x9, qcmd_set_val
    ldr x0, [x9]
    ADDR x1, quotadev
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 60
    cmn x0, #14
    b.ne fail

    // kexec_load validation and success.
    ADDR x0, image_buf
    mov x1, #1
    ADDR x2, seg_buf
    ADDR x9, kexec_arch_val
    ldr x3, [x9]
    mov x4, #0
    mov x5, #0
    SYSCALL 104
    cbnz x0, fail
    ADDR x0, image_buf
    mov x1, #1
    ADDR x2, seg_buf
    ADDR x9, kexec_bad_arch_val
    ldr x3, [x9]
    mov x4, #0
    mov x5, #0
    SYSCALL 104
    cmn x0, #22
    b.ne fail
    ADDR x0, image_buf
    mov x1, #1
    ADDR x2, seg_buf
    ADDR x9, kexec_arch_val
    ldr x3, [x9]
    add x3, x3, #8
    mov x4, #0
    mov x5, #0
    SYSCALL 104
    cmn x0, #22
    b.ne fail
    ADDR x0, image_buf
    mov x1, #0
    ADDR x2, seg_buf
    ADDR x9, kexec_arch_val
    ldr x3, [x9]
    mov x4, #0
    mov x5, #0
    SYSCALL 104
    cmn x0, #22
    b.ne fail
    ADDR x0, image_buf
    mov x1, #1
    mov x2, #0
    ADDR x9, kexec_arch_val
    ldr x3, [x9]
    mov x4, #0
    mov x5, #0
    SYSCALL 104
    cmn x0, #14
    b.ne fail
    mov x0, #0
    mov x1, #1
    ADDR x2, seg_buf
    ADDR x9, kexec_arch_val
    ldr x3, [x9]
    mov x4, #0
    mov x5, #0
    SYSCALL 104
    cmn x0, #22
    b.ne fail

    // kexec_file_load success and validation.
    mov x0, x19
    ADDR x9, minus_one_val
    ldr x1, [x9]
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 294
    cbnz x0, fail
    mov x0, #99
    ldr x1, [x9]
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 294
    cmn x0, #9
    b.ne fail
    mov x0, x19
    mov x1, #99
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 294
    cmn x0, #9
    b.ne fail
    mov x0, x19
    ADDR x9, minus_one_val
    ldr x1, [x9]
    mov x2, #5
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 294
    cmn x0, #14
    b.ne fail
    mov x0, x19
    ldr x1, [x9]
    mov x2, #0
    mov x3, #0
    mov x4, #8
    mov x5, #0
    SYSCALL 294
    cmn x0, #22
    b.ne fail

    // Modules: open modfile, init_module, finit_module and delete_module.
    mov x0, x21
    ADDR x1, modfile
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 56
    cmp x0, #4
    b.ne fail
    mov x20, x0
    ADDR x0, seg_buf
    mov x1, #16
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 105
    cbnz x0, fail
    mov x0, #0
    mov x1, #16
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 105
    cmn x0, #14
    b.ne fail
    ADDR x0, seg_buf
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 105
    cmn x0, #22
    b.ne fail
    mov x0, x20
    mov x1, #0
    mov x2, #1
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 313
    cbnz x0, fail
    mov x0, x20
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 313
    cmn x0, #17
    b.ne fail
    mov x0, #99
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 313
    cmn x0, #9
    b.ne fail
    mov x0, #0
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 313
    cmn x0, #9
    b.ne fail
    mov x0, x20
    mov x1, #0
    mov x2, #8
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 313
    cmn x0, #22
    b.ne fail
    ADDR x0, module1
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 106
    cbnz x0, fail
    ADDR x0, module1
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 106
    cmn x0, #2
    b.ne fail
    ADDR x0, modfile
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 106
    cbnz x0, fail
    ADDR x0, absent
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 106
    cmn x0, #2
    b.ne fail
    mov x0, #0
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 106
    cmn x0, #14
    b.ne fail
    ADDR x0, module1
    mov x1, #1
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 106
    cmn x0, #22
    b.ne fail

    // move_pages: success status writes, query and validation.
    mov x0, #0
    mov x1, #2
    ADDR x2, pages_buf
    ADDR x3, nodes_buf
    ADDR x4, status_buf
    mov x5, #0
    SYSCALL 239
    cbnz x0, fail
    ADDR x9, status_buf
    ldr w1, [x9]
    cbnz w1, fail
    ldr w1, [x9, #4]
    cbnz w1, fail
    mov x0, #0
    mov x1, #2
    ADDR x2, pages_buf
    mov x3, #0
    ADDR x4, status_buf2
    mov x5, #0
    SYSCALL 239
    cbnz x0, fail
    ADDR x9, status_buf2
    ldr w1, [x9]
    cbnz w1, fail
    ldr w1, [x9, #4]
    cbnz w1, fail
    mov x0, #0
    mov x1, #2
    ADDR x2, pages_buf
    ADDR x3, nodes_buf
    ADDR x4, status_buf
    mov x5, #1
    SYSCALL 239
    cmn x0, #22
    b.ne fail
    mov x0, #99
    mov x1, #2
    ADDR x2, pages_buf
    ADDR x3, nodes_buf
    ADDR x4, status_buf
    mov x5, #0
    SYSCALL 239
    cmn x0, #3
    b.ne fail
    mov x0, #0
    mov x1, #1
    ADDR x2, pages_buf
    ADDR x3, nodes_bad
    ADDR x4, status_buf
    mov x5, #0
    SYSCALL 239
    cmn x0, #22
    b.ne fail
    mov x0, #0
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    SYSCALL 239
    cbnz x0, fail
    mov x0, #0
    mov x1, #1025
    ADDR x2, pages_buf
    ADDR x3, nodes_buf
    ADDR x4, status_buf
    mov x5, #0
    SYSCALL 239
    cmn x0, #22
    b.ne fail
    mov x0, #0
    mov x1, #2
    mov x2, #0
    ADDR x3, nodes_buf
    ADDR x4, status_buf
    mov x5, #0
    SYSCALL 239
    cmn x0, #14
    b.ne fail
    mov x0, #0
    mov x1, #2
    ADDR x2, pages_buf
    ADDR x3, nodes_buf
    mov x4, #0
    mov x5, #0
    SYSCALL 239
    cmn x0, #14
    b.ne fail

    mov x0, #0
    SYSCALL 94
skip:
    mov x0, #0
    SYSCALL 94
fail:
    mov x0, #1
    SYSCALL 94

.section .data
.balign 8
at_fdcwd_val: .quad 0xFFFFFFFFFFFFFF9C
minus_one_val: .quad 0xFFFFFFFFFFFFFFFF
clone_new_uts_val: .quad 0x04000000
clone_multi_val: .quad 0x44000000
kexec_arch_val: .quad 0x00B70000
kexec_bad_arch_val: .quad 0x00390000
qcmd_sync_val: .quad 2147483904
qcmd_on_val: .quad 2147484160
qcmd_off_val: .quad 2147484417
qcmd_set_val: .quad 2147485696
qcmd_get_val: .quad 2147485440
qcmd_bad_val: .quad 2147483907
ptrace_new_val: .quad 0x5566
ptrace_buf: .quad 0x1122334455667788
quota_val: .quad 777
quota_out: .space 32
pages_buf: .quad 0x5000, 0x6000
nodes_buf: .word 1, 2
nodes_bad: .word 64, 0
status_buf: .quad 0xAAAAAAAAAAAAAAAA, 0xBBBBBBBBBBBBBBBB
status_buf2: .quad 0xAAAAAAAAAAAAAAAA, 0xBBBBBBBBBBBBBBBB
syslog_buf: .space 128
syslog_buf2: .space 128
syslog_buf3: .space 128
image_buf: .space 16
seg_buf: .space 16
dir1: .asciz "adird1"
dir2: .asciz "adird2"
file1: .asciz "afile1"
absent: .asciz "amissing"
quotadev: .asciz "aquotadev"
modfile: .asciz "modfile"
module1: .asciz "module1"
