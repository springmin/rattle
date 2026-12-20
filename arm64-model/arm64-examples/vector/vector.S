// SPDX-License-Identifier: Apache-2.0
// Exercises LDR Q / STR Q with SIMD register state.
.global _start
.text
_start:
    sub sp, sp, #32
    movz x0, #0x7788
    movk x0, #0x5566, lsl #16
    movk x0, #0x3344, lsl #32
    movk x0, #0x1122, lsl #48
    movz x1, #0xff00
    movk x1, #0xddee, lsl #16
    movk x1, #0xbbcc, lsl #32
    movk x1, #0x99aa, lsl #48
    str x0, [sp, #0]
    str x1, [sp, #8]
    ldr q0, [sp]
    str q0, [sp, #16]
    ldr x2, [sp, #16]
    cmp x2, x0
    b.ne fail
    ldr x3, [sp, #24]
    cmp x3, x1
    b.ne fail
    add sp, sp, #32
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #10
    mov x8, #94
    svc #0
