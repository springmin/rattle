// SPDX-License-Identifier: Apache-2.0
// TPIDR2_EL0 (FEAT_SME) EL0 read/write and independence from TPIDR_EL0.
.global _start
.text
_start:
    .inst 0xD51BD0BF          // msr tpidr2_el0, xzr
    .inst 0xD53BD0A1          // mrs x1, tpidr2_el0
    cbnz x1, fail

    movz x0, #0x7788
    movk x0, #0x5566, lsl #16
    movk x0, #0x3344, lsl #32
    movk x0, #0x1122, lsl #48
    .inst 0xD51BD0A0          // msr tpidr2_el0, x0
    .inst 0xD53BD0A2          // mrs x2, tpidr2_el0
    cmp x2, x0
    b.ne fail

    mov x3, #0x55
    msr tpidr_el0, x3
    .inst 0xD53BD0A4          // mrs x4, tpidr2_el0
    cmp x4, x0
    b.ne fail
    .inst 0xD53BD045          // mrs x5, tpidr_el0
    cmp x5, #0x55
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #1
    mov x8, #94
    svc #0
