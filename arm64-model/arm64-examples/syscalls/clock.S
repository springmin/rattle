// SPDX-License-Identifier: Apache-2.0
// Exercises clock_gettime (113) timespec write and vDSO-compatible syscall ABI.
.global _start
.text
_start:
    sub sp, sp, #16
    mov x0, #0              // CLOCK_REALTIME
    mov x1, sp
    mov x8, #113
    svc #0
    cbnz x0, fail
    ldr x1, [sp]            // tv_sec == 1700000000
    movz x2, #0xf100
    movk x2, #0x6553, lsl #16
    cmp x1, x2
    b.ne fail
    ldr x3, [sp, #8]        // tv_nsec == 123
    cmp x3, #123
    b.ne fail
    add sp, sp, #16
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #17
    mov x8, #94
    svc #0
