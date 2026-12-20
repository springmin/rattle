// SPDX-License-Identifier: Apache-2.0
// Exercises actual rt_sigaction/kill/rt_sigprocmask/rt_sigreturn signal delivery in arm64-run.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    sub sp, sp, #160

    // Install handler for SIGUSR1 (10): {handler, flags, restorer, mask}
    ADDR x1, my_handler
    str x1, [sp, #0]
    str xzr, [sp, #8]
    str xzr, [sp, #16]
    str xzr, [sp, #24]
    mov x0, #10
    mov x1, sp
    mov x2, #0
    mov x3, #8
    mov x8, #134          // rt_sigaction
    svc #0
    cbnz x0, fail

    // Block SIGUSR1 (bit 10 = 1024)
    mov x1, #1024
    str x1, [sp, #32]
    mov x0, #0            // SIG_BLOCK
    add x1, sp, #32
    mov x2, #0
    mov x3, #8
    mov x8, #135          // rt_sigprocmask
    svc #0
    cbnz x0, fail
    ADDR x9, sig_seen
    ldr x1, [x9]
    cbnz x1, fail

    // Raise SIGUSR1 while blocked: must remain pending without running handler.
    mov x0, #1
    mov x1, #10
    mov x8, #129          // kill
    svc #0
    cbnz x0, fail
    ADDR x9, sig_seen
    ldr x1, [x9]
    cbnz x1, fail

    // Unblock: delivery occurs before the next user instruction.
    mov x0, #1            // SIG_UNBLOCK
    add x1, sp, #32
    mov x2, #0
    mov x3, #8
    mov x8, #135
    svc #0
    mov x0, #0
    // Handler ran and returned via restorer -> rt_sigreturn.
    ADDR x9, sig_seen
    ldr x1, [x9]
    cmp x1, #10
    b.ne fail

    // Signal mask restored to the value at delivery time (empty).
    mov x0, #0
    mov x1, #0
    add x2, sp, #48
    mov x3, #8
    mov x8, #135
    svc #0
    cbnz x0, fail
    ldr x1, [sp, #48]
    cbnz x1, fail

    // Null kill and gettid ABI checks.
    mov x0, #1
    mov x1, #0
    mov x8, #129
    svc #0
    cbnz x0, fail
    mov x8, #178          // gettid
    svc #0
    cmp x0, #1
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0

my_handler:
    ADDR x9, sig_seen
    str x0, [x9]
    ret

fail:
    mov x0, #47
    mov x8, #94
    svc #0

.section .data
.balign 8
sig_seen:
    .quad 0
