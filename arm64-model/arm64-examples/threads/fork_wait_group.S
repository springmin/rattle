// SPDX-License-Identifier: Apache-2.0
// Exercises wait4 pid filtering with negative process-group ids and pid 0,
// plus child process-group setup, in arm64-run.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    sub sp, sp, #64
    // Save parent pid and process group.
    mov x8, #172
    svc #0
    mov x21, x0
    mov x0, #0
    mov x8, #155
    svc #0
    mov x22, x0

    // Fork child A (inherits parent's pgid).
    mov x0, #17
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x8, #220
    svc #0
    cbz x0, child_a
    mov x23, x0

    // Fork child B and put it into its own process group.
    mov x0, #17
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x8, #220
    svc #0
    cbz x0, child_b
    mov x24, x0
    mov x0, x24
    mov x1, x24
    mov x8, #154
    svc #0
    cbnz x0, fail

    // wait4(-pidB) must wait for child B only, even if A already exited.
    sub x0, xzr, x24
    add x1, sp, #0
    mov x2, #0
    mov x3, #0
    mov x8, #260
    svc #0
    cmp x0, x24
    b.ne fail
    ldr w1, [sp]
    mov w2, #0x1400
    cmp w1, w2
    b.ne fail

    // wait4(0) matches children in the caller's process group: child A.
    mov x0, #0
    add x1, sp, #0
    mov x2, #0
    mov x3, #0
    mov x8, #260
    svc #0
    cmp x0, x23
    b.ne fail
    ldr w1, [sp]
    mov w2, #0x0a00
    cmp w1, w2
    b.ne fail

    // No children remain.
    mov x0, #-1
    add x1, sp, #0
    mov x2, #1
    mov x3, #0
    mov x8, #260
    svc #0
    cmn x0, #10
    b.ne fail
    mov x0, #0
    mov x8, #94
    svc #0

child_a:
    mov x0, #10
    mov x8, #94
    svc #0

child_b:
    // Cooperatively set our own process group, then delay so the parent can
    // complete its setpgid before we exit.
    mov x0, #0
    mov x1, #0
    mov x8, #154
    svc #0
    mov x12, #2000
delay_b:
    subs x12, x12, #1
    b.ne delay_b
    mov x0, #20
    mov x8, #94
    svc #0

fail:
    mov x0, #70
    mov x8, #94
    svc #0
