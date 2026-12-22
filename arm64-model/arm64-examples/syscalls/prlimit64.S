// SPDX-License-Identifier: Apache-2.0
// Exercises Linux prlimit64(2) in arm64-run: default limits, get/set rlimit64
// structs, validation and cross-process target limits with caller buffers.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECK_LIMIT label, cur, max
    ADDR x9, \label
    ldr x1, [x9]
    mov x2, #\cur
    cmp x1, x2
    b.ne fail
    ldr x1, [x9, #8]
    mov x2, #\max
    cmp x1, x2
    b.ne fail
.endm
_start:
    sub sp, sp, #64

    // Default RLIMIT_NOFILE is (1024, 4096).
    mov x0, #0
    mov x1, #7
    mov x2, #0
    ADDR x3, old_lim
    mov x8, #261
    svc #0
    cbnz x0, fail
    CHECK_LIMIT old_lim, 1024, 4096

    // Set RLIMIT_NOFILE to (256, 512), returning the old values.
    mov x0, #0
    mov x1, #7
    ADDR x2, new_lim
    ADDR x3, old_lim
    mov x8, #261
    svc #0
    cbnz x0, fail
    CHECK_LIMIT old_lim, 1024, 4096

    mov x0, #0
    mov x1, #7
    mov x2, #0
    ADDR x3, old_lim
    mov x8, #261
    svc #0
    cbnz x0, fail
    CHECK_LIMIT old_lim, 256, 512

    // cur > max is rejected without changing the current limit.
    mov x0, #0
    mov x1, #7
    ADDR x2, bad_lim
    mov x3, #0
    mov x8, #261
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #0
    mov x1, #7
    mov x2, #0
    ADDR x3, old_lim
    mov x8, #261
    svc #0
    cbnz x0, fail
    CHECK_LIMIT old_lim, 256, 512

    // Invalid resource -> -EINVAL; unknown pid -> -ESRCH.
    mov x0, #0
    mov x1, #16
    mov x2, #0
    mov x3, #0
    mov x8, #261
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #12345
    mov x1, #7
    mov x2, #0
    mov x3, #0
    mov x8, #261
    svc #0
    cmn x0, #3
    b.ne fail

    // RLIMIT_STACK default is (8 MiB, infinity).
    mov x0, #0
    mov x1, #3
    mov x2, #0
    ADDR x3, old_lim
    mov x8, #261
    svc #0
    cbnz x0, fail
    ADDR x9, old_lim
    ldr x1, [x9]
    mov x2, #0x800000
    cmp x1, x2
    b.ne fail
    ldr x1, [x9, #8]
    movn x2, #0
    cmp x1, x2
    b.ne fail

    // Cross-process: a shared-VM child inherits (256, 512); parent updates it
    // to (64, 128) and queries the child through the caller's output buffer.
    movz x0, #0x0111
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x8, #220
    svc #0
    cbz x0, child_spin
    mov x19, x0

    mov x0, x19
    mov x1, #7
    ADDR x2, child_new_lim
    ADDR x3, old_lim
    mov x8, #261
    svc #0
    cbnz x0, fail
    CHECK_LIMIT old_lim, 256, 512

    mov x0, x19
    mov x1, #7
    mov x2, #0
    ADDR x3, old_lim
    mov x8, #261
    svc #0
    cbnz x0, fail
    CHECK_LIMIT old_lim, 64, 128

    ADDR x9, child_flag
    mov w1, #1
    str w1, [x9]
    mov x0, x19
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x8, #260
    svc #0
    cmp x0, x19
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0

child_spin:
    ADDR x9, child_flag
spin_loop:
    ldr w1, [x9]
    cbz w1, spin_loop
    mov x0, #9
    mov x8, #94
    svc #0
fail:
    mov x0, #66
    mov x8, #94
    svc #0

.section .data
.balign 8
old_lim:
    .space 16
new_lim:
    .quad 256, 512
bad_lim:
    .quad 1024, 512
child_new_lim:
    .quad 64, 128
child_flag:
    .word 0
