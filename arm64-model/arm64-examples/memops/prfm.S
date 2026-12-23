// SPDX-License-Identifier: Apache-2.0
// Exercises scalar PRFM immediate, PRFUM, register-offset and literal
// prefetch forms; prefetch is a hint and must not change registers,
// memory or condition flags.
.global _start
.text
_start:
    movz x19, #0x1000
    movk x19, #0x40, lsl #16
    movz x1, #0x1234
    movz x2, #0x5678
    stp x1, x2, [x19]
    movz x4, #4
    cmp x1, x1

    prfm pldl1keep, [x19]
    prfm pldl1strm, [x19, #16]
    prfm #31, [x19, #32760]
    prfum pldl1keep, [x19, #8]
    prfum #31, [x19, #-256]
    prfm #3, [x19, x4, lsl #3]
    prfm #3, [x19, w4, sxtw #3]
    prfm #3, [x19, w4, uxtw]
    prfm #7, 1f
1:
    b.ne fail
    prfm pldl1keep, [x0]

    ldp x5, x6, [x19]
    movz x7, #0x1234
    cmp x5, x7
    b.ne fail
    movz x7, #0x5678
    cmp x6, x7
    b.ne fail
    mov x0, #0
    mov x8, #93
    svc #0
fail:
    mov x0, #4
    mov x8, #93
    svc #0
.data
.balign 16
data:
    .space 16
