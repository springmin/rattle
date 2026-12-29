// SPDX-License-Identifier: Apache-2.0
// Exercises process control syscalls: vhangup(58), unshare(97), reboot(142),
// swapon/swapoff(224/225), seccomp(277) and pkey_mprotect/alloc/free(288-290).
// Self-skips on QEMU when not root or when a syscall is unavailable.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm

_start:
    // Root-only syscall test; QEMU runs unprivileged and self-skips.
    mov x8, #174
    svc #0
    cbnz x0, skip

    // vhangup.
    mov x8, #58
    svc #0
    cbnz x0, fail

    // unshare namespace mask validation and update.
    mov x0, #0x04020000
    mov x8, #97
    svc #0
    cbnz x0, fail
    mov x0, #1
    mov x8, #97
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #0
    mov x8, #97
    svc #0
    cbnz x0, fail

    // pkey_alloc allocates 1 then 2; pkey_free clears 2 and rejects repeats.
    mov x0, #0
    mov x1, #0
    mov x8, #289
    svc #0
    cmp x0, #1
    b.ne fail
    mov x0, #0
    mov x1, #0
    mov x8, #289
    svc #0
    cmp x0, #2
    b.ne fail
    mov x0, #2
    mov x8, #290
    svc #0
    cbnz x0, fail
    mov x0, #2
    mov x8, #290
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #0
    mov x8, #290
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #1
    mov x1, #0
    mov x8, #289
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #0
    mov x1, #4
    mov x8, #289
    svc #0
    cmn x0, #22
    b.ne fail

    // pkey_mprotect validation with allocated pkey 1 and default pkey 0.
    mov x0, #0x2000
    mov x1, #0x1000
    mov x2, #3
    mov x3, #1
    mov x8, #288
    svc #0
    cbnz x0, fail
    mov x0, #0x2000
    mov x1, #0x1000
    mov x2, #3
    mov x3, #0
    mov x8, #288
    svc #0
    cbnz x0, fail
    mov x0, #0x2000
    mov x1, #0x1000
    mov x2, #3
    mov x3, #2
    mov x8, #288
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #0x2001
    mov x1, #0x1000
    mov x2, #3
    mov x3, #0
    mov x8, #288
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #0x2000
    mov x1, #0
    mov x2, #3
    mov x3, #0
    mov x8, #288
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #0x2000
    mov x1, #0x1000
    mov x2, #8
    mov x3, #0
    mov x8, #288
    svc #0
    cmn x0, #22
    b.ne fail
    ADDR x9, overflow_addr
    ldr x0, [x9]
    mov x1, #0x2000
    mov x2, #3
    mov x3, #0
    mov x8, #288
    svc #0
    cmn x0, #12
    b.ne fail

    // seccomp: permission/validation, filtered mode update, strict after filter.
    mov x0, #1
    mov x1, #0
    mov x2, #0x4000
    mov x8, #277
    svc #0
    cmn x0, #1
    b.ne fail
    mov x0, #1
    mov x1, #64
    mov x2, #0x4000
    mov x8, #277
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #1
    mov x1, #0
    mov x2, #0
    mov x8, #277
    svc #0
    cmn x0, #14
    b.ne fail
    mov x0, #38
    mov x1, #1
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x8, #167
    svc #0
    cbnz x0, fail
    mov x0, #1
    mov x1, #1
    mov x2, #0x4000
    mov x8, #277
    svc #0
    cbnz x0, fail
    mov x0, #0
    mov x1, #0
    mov x2, #0
    mov x8, #277
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #9
    mov x1, #0
    mov x2, #0
    mov x8, #277
    svc #0
    cmn x0, #22
    b.ne fail

    // reboot magic/command validation and CAD state transitions.
    ADDR x9, reboot_magic1
    ldr x0, [x9]
    ADDR x9, reboot_magic2
    ldr x1, [x9]
    ADDR x9, reboot_restart
    ldr x2, [x9]
    mov x8, #142
    svc #0
    cbnz x0, fail
    ADDR x9, reboot_magic1
    ldr x0, [x9]
    ADDR x9, reboot_magic2
    ldr x1, [x9]
    mov x2, #0
    mov x8, #142
    svc #0
    cbnz x0, fail
    ADDR x9, reboot_magic1
    ldr x0, [x9]
    ADDR x9, reboot_magic2
    ldr x1, [x9]
    ADDR x9, reboot_cad_on
    ldr x2, [x9]
    mov x8, #142
    svc #0
    cbnz x0, fail
    mov x0, #0
    ADDR x9, reboot_magic2
    ldr x1, [x9]
    ADDR x9, reboot_restart
    ldr x2, [x9]
    mov x8, #142
    svc #0
    cmn x0, #22
    b.ne fail
    ADDR x9, reboot_magic1
    ldr x0, [x9]
    mov x1, #1
    ADDR x9, reboot_restart
    ldr x2, [x9]
    mov x8, #142
    svc #0
    cmn x0, #22
    b.ne fail
    ADDR x9, reboot_magic1
    ldr x0, [x9]
    ADDR x9, reboot_magic2
    ldr x1, [x9]
    ADDR x9, reboot_bad_cmd
    ldr x2, [x9]
    mov x8, #142
    svc #0
    cmn x0, #22
    b.ne fail

    // swapon/swapoff on a created regular file.
    ADDR x9, at_fdcwd_val
    ldr x0, [x9]
    ADDR x1, swapfile
    mov x2, #66
    mov x3, #420
    mov x8, #56
    svc #0
    cmp x0, #3
    b.ne fail
    ADDR x0, swapfile
    mov x1, #32772
    mov x8, #224
    svc #0
    cbnz x0, fail
    ADDR x0, swapfile
    mov x1, #32772
    mov x8, #224
    svc #0
    cmn x0, #16
    b.ne fail
    ADDR x0, swapfile
    mov x1, #524288
    mov x8, #224
    svc #0
    cmn x0, #22
    b.ne fail
    ADDR x0, swapfile
    mov x1, #4
    mov x8, #224
    svc #0
    cmn x0, #22
    b.ne fail
    ADDR x0, missing
    mov x1, #0
    mov x8, #224
    svc #0
    cmn x0, #2
    b.ne fail
    mov x0, #0
    mov x1, #0
    mov x8, #224
    svc #0
    cmn x0, #14
    b.ne fail
    ADDR x0, swapfile
    mov x8, #225
    svc #0
    cbnz x0, fail
    ADDR x0, swapfile
    mov x8, #225
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #0
    mov x8, #225
    svc #0
    cmn x0, #14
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
reboot_magic1: .quad 0xFEE1DEAD
reboot_magic2: .quad 672274793
reboot_restart: .quad 0x01234567
reboot_cad_on: .quad 0x89ABCDEF
reboot_bad_cmd: .quad 0x1234
swapfile: .asciz "swapfile"
missing: .asciz "missing"
