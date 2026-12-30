// SPDX-License-Identifier: Apache-2.0
// FEAT_SCXTNUM SCXTNUM_EL0 user-mode read/write round trip.
.global _start
.text
_start:
    .inst 0xD51BD0FF          // msr scxtnum_el0, xzr
    .inst 0xD53BD0E0          // mrs x0, scxtnum_el0
    cbnz x0, fail
    movz x1, #0x5678
    movk x1, #0x1234, lsl #16
    movk x1, #0x9ABC, lsl #32
    movk x1, #0xDEF0, lsl #48
    .inst 0xD51BD0E1          // msr scxtnum_el0, x1
    .inst 0xD53BD0E2          // mrs x2, scxtnum_el0
    cmp x2, x1
    b.ne fail
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #1
    mov x8, #94
    svc #0
