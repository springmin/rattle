// SPDX-License-Identifier: Apache-2.0
// Exercises Linux waitid(2) in arm64-run: argument validation, P_ALL/P_PID/P_PGID
// selection, WNOHANG/WNOWAIT, SIGCHLD/CLD_EXITED siginfo layout, rusage zeroing,
// blocking child-exit wakeup and reaping.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm

_start:
    sub sp, sp, #96

    // infop == NULL -> -EFAULT.
    mov x0, #0
    mov x1, #0
    mov x2, #0
    mov x3, #4
    mov x4, #0
    mov x8, #95
    svc #0
    cmn x0, #14
    b.ne fail

    // options without WEXITED -> -EINVAL.
    ADDR x2, si_buf
    mov x0, #0
    mov x1, #0
    mov x3, #0
    mov x4, #0
    mov x8, #95
    svc #0
    cmn x0, #22
    b.ne fail

    // P_PID with id 0 -> -EINVAL.
    mov x0, #1
    mov x1, #0
    ADDR x2, si_buf
    mov x3, #4
    mov x4, #0
    mov x8, #95
    svc #0
    cmn x0, #22
    b.ne fail

    // No matching children -> -ECHILD.
    mov x0, #0
    mov x1, #0
    ADDR x2, si_buf
    mov x3, #5
    mov x4, #0
    mov x8, #95
    svc #0
    cmn x0, #10
    b.ne fail

    // fork child that exits with code 42.
    mov x0, #17
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x8, #220
    svc #0
    cbz x0, child_exit42
    mov x19, x0

    // Fill siginfo and rusage buffers with sentinels.
    ADDR x9, si_buf
    mov w1, #0xAA
    mov x2, #16
fill_si1:
    str x1, [x9], #8
    subs x2, x2, #1
    b.ne fill_si1
    ADDR x9, ru_buf
    mov w1, #0x55
    mov x2, #18
fill_ru1:
    str x1, [x9], #8
    subs x2, x2, #1
    b.ne fill_ru1

    // waitid(P_PID, child, &si, WEXITED|WNOWAIT, &ru) blocks until exit.
    mov x0, #1
    mov x1, x19
    ADDR x2, si_buf
    movz w3, #0x0004
    movk w3, #0x0100, lsl #16
    ADDR x4, ru_buf
    mov x8, #95
    svc #0
    cbnz x0, fail

    ADDR x9, si_buf
    ldr w1, [x9, #0]
    cmp w1, #17
    b.ne fail
    ldr w1, [x9, #4]
    cbnz w1, fail
    ldr w1, [x9, #8]
    cmp w1, #1
    b.ne fail
    ldr w1, [x9, #16]
    cmp w1, w19
    b.ne fail
    ldr w1, [x9, #20]
    cbnz w1, fail
    ldr w1, [x9, #24]
    cmp w1, #42
    b.ne fail
    ldr x1, [x9, #32]
    cbnz x1, fail
    ldr x1, [x9, #40]
    cbnz x1, fail
    ldr x1, [x9, #120]
    cbnz x1, fail

    ADDR x9, ru_buf
    mov x2, #18
check_ru1:
    ldr x1, [x9], #8
    cbnz x1, fail
    subs x2, x2, #1
    b.ne check_ru1

    // WNOWAIT left the zombie: poll it with WNOHANG|WNOWAIT.
    mov x0, #1
    mov x1, x19
    ADDR x2, si_buf
    movz w3, #0x0005
    movk w3, #0x0100, lsl #16
    mov x4, #0
    mov x8, #95
    svc #0
    cbnz x0, fail
    ADDR x9, si_buf
    ldr w1, [x9, #0]
    cmp w1, #17
    b.ne fail
    ldr w1, [x9, #8]
    cmp w1, #1
    b.ne fail
    ldr w1, [x9, #16]
    cmp w1, w19
    b.ne fail
    ldr w1, [x9, #24]
    cmp w1, #42
    b.ne fail

    // Reap the zombie with WNOHANG (no WNOWAIT); waitid still returns 0.
    mov x0, #1
    mov x1, x19
    ADDR x2, si_buf
    mov x3, #5
    mov x4, #0
    mov x8, #95
    svc #0
    cbnz x0, fail
    ADDR x9, si_buf
    ldr w1, [x9, #16]
    cmp w1, w19
    b.ne fail
    ldr w1, [x9, #24]
    cmp w1, #42
    b.ne fail

    // Reaped child is no longer waitable -> -ECHILD.
    mov x0, #1
    mov x1, x19
    ADDR x2, si_buf
    mov x3, #5
    mov x4, #0
    mov x8, #95
    svc #0
    cmn x0, #10
    b.ne fail

    // Shared-VM child spins on shared_flag; test WNOHANG with a live child.
    ADDR x9, si_buf
    mov w1, #0xAA
    mov x2, #16
fill_si2:
    str x1, [x9], #8
    subs x2, x2, #1
    b.ne fill_si2
    movz x0, #0x0111
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x8, #220
    svc #0
    cbz x0, child_spin
    mov x20, x0

    mov x0, #1
    mov x1, x20
    ADDR x2, si_buf
    mov x3, #5
    mov x4, #0
    mov x8, #95
    svc #0
    cbnz x0, fail
    ADDR x9, si_buf
    mov x2, #16
check_zero_si:
    ldr x1, [x9], #8
    cbnz x1, fail
    subs x2, x2, #1
    b.ne check_zero_si

    // Release child and block in P_ALL waitid until it exits with 7.
    ADDR x9, shared_flag
    mov w1, #1
    str w1, [x9]
    mov x0, #0
    mov x1, #0
    ADDR x2, si_buf
    mov x3, #4
    mov x4, #0
    mov x8, #95
    svc #0
    cbnz x0, fail
    ADDR x9, si_buf
    ldr w1, [x9, #0]
    cmp w1, #17
    b.ne fail
    ldr w1, [x9, #8]
    cmp w1, #1
    b.ne fail
    ldr w1, [x9, #16]
    cmp w1, w20
    b.ne fail
    ldr w1, [x9, #24]
    cmp w1, #7
    b.ne fail

    // P_PGID selects a child in the parent's process group (inherited pgid).
    mov x0, #0
    mov x8, #155
    svc #0
    mov x22, x0
    mov x0, #17
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x8, #220
    svc #0
    cbz x0, child_exit5
    mov x23, x0
    mov x0, #2
    mov x1, x22
    ADDR x2, si_buf
    mov x3, #4
    mov x4, #0
    mov x8, #95
    svc #0
    cbnz x0, fail
    ADDR x9, si_buf
    ldr w1, [x9, #16]
    cmp w1, w23
    b.ne fail
    ldr w1, [x9, #24]
    cmp w1, #5
    b.ne fail

    // Signal interruption of blocking waitid: EINTR and SA_RESTART.
    // SIGUSR1 (10): handler with SA_RESTART.
    ADDR x1, handler_restart
    str x1, [sp, #0]
    movz x2, #0x1000, lsl #16
    str x2, [sp, #8]
    str xzr, [sp, #16]
    str xzr, [sp, #24]
    mov x0, #10
    mov x1, sp
    mov x2, #0
    mov x3, #8
    mov x8, #134
    svc #0
    cbnz x0, fail
    // SIGUSR2 (12): handler without SA_RESTART.
    ADDR x1, handler_intr
    str x1, [sp, #32]
    str xzr, [sp, #40]
    str xzr, [sp, #48]
    str xzr, [sp, #56]
    mov x0, #12
    add x1, sp, #32
    mov x2, #0
    mov x3, #8
    mov x8, #134
    svc #0
    cbnz x0, fail

    mov x8, #172
    svc #0
    mov x21, x0

    mov x0, #17
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x8, #220
    svc #0
    cbz x0, child_intr
    mov x24, x0
    // Blocking waitid returns -EINTR when SIGUSR2 arrives.
    mov x0, #1
    mov x1, x24
    ADDR x2, si_buf
    mov x3, #4
    mov x4, #0
    mov x8, #95
    svc #0
    cmn x0, #4
    b.ne fail
    ADDR x9, h2_count
    ldr w1, [x9]
    cmp w1, #1
    b.ne fail
    ADDR x9, h1_count
    ldr w1, [x9]
    cbnz w1, fail
    // Reap child 1 normally with status 20.
    mov x0, #1
    mov x1, x24
    ADDR x2, si_buf
    mov x3, #4
    mov x4, #0
    mov x8, #95
    svc #0
    cbnz x0, fail
    ADDR x9, si_buf
    ldr w1, [x9, #24]
    cmp w1, #20
    b.ne fail

    mov x0, #17
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x8, #220
    svc #0
    cbz x0, child_restart
    mov x25, x0
    // waitid is transparently restarted and reaps child 2 with status 30.
    mov x0, #1
    mov x1, x25
    ADDR x2, si_buf
    mov x3, #4
    mov x4, #0
    mov x8, #95
    svc #0
    cbnz x0, fail
    ADDR x9, si_buf
    ldr w1, [x9, #24]
    cmp w1, #30
    b.ne fail
    ADDR x9, h1_count
    ldr w1, [x9]
    cmp w1, #1
    b.ne fail
    ADDR x9, h2_count
    ldr w1, [x9]
    cmp w1, #1
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0

child_exit42:
    mov x0, #42
    mov x8, #94
    svc #0
child_spin:
    ADDR x9, shared_flag
spin_loop:
    ldr w1, [x9]
    cbz w1, spin_loop
    mov x0, #7
    mov x8, #94
    svc #0
child_exit5:
    mov x0, #5
    mov x8, #94
    svc #0
child_intr:
    mov x12, #100
delay_intr:
    subs x12, x12, #1
    b.ne delay_intr
    mov x0, x21
    mov x1, #12
    mov x8, #129
    svc #0
    cbnz x0, fail
    mov x12, #100
delay_intrb:
    subs x12, x12, #1
    b.ne delay_intrb
    mov x0, #20
    mov x8, #94
    svc #0
child_restart:
    mov x12, #100
delay_restart:
    subs x12, x12, #1
    b.ne delay_restart
    mov x0, x21
    mov x1, #10
    mov x8, #129
    svc #0
    cbnz x0, fail
    mov x12, #100
delay_restartb:
    subs x12, x12, #1
    b.ne delay_restartb
    mov x0, #30
    mov x8, #94
    svc #0
handler_restart:
    ADDR x9, h1_count
    ldr w10, [x9]
    add w10, w10, #1
    str w10, [x9]
    ret
handler_intr:
    ADDR x9, h2_count
    ldr w10, [x9]
    add w10, w10, #1
    str w10, [x9]
    ret
fail:
    mov x0, #99
    mov x8, #94
    svc #0

.section .data
.balign 16
si_buf:
    .space 128
.balign 8
ru_buf:
    .space 144
shared_flag:
    .word 0
.balign 8
h1_count:
    .word 0
h2_count:
    .word 0
