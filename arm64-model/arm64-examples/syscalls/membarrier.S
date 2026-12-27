// SPDX-License-Identifier: Apache-2.0
// Exercises membarrier(283): query mask, global/expedited commands,
// registration bitmask and GET_REGISTRATIONS, private expedited EPERM checks,
// flags validation and CPU-flag rseq command.
.global _start
.text
.macro MB cmd, flags
    mov x0, \cmd
    mov x1, \flags
    mov x2, #0
    mov x8, #283
    svc #0
.endm

_start:
    // Query advertises all modeled commands; global barriers succeed.
    MB #0, #0
    cmp x0, #1023
    b.ne fail
    MB #1, #0
    cbnz x0, fail
    MB #2, #0
    cbnz x0, fail

    // Private expedited commands require prior registration.
    MB #8, #0
    cmn x0, #1
    b.ne fail
    MB #32, #0
    cmn x0, #1
    b.ne fail
    MB #128, #0
    cmn x0, #1
    b.ne fail
    MB #512, #0
    cbnz x0, fail

    // Invalid flags and unknown commands -> -EINVAL.
    MB #0, #1
    cmn x0, #22
    b.ne fail
    MB #2, #1
    cmn x0, #22
    b.ne fail
    MB #128, #2
    cmn x0, #22
    b.ne fail
    MB #3, #0
    cmn x0, #22
    b.ne fail

    // Register each private command; repeated registration is idempotent.
    MB #4, #0
    cbnz x0, fail
    MB #16, #0
    cbnz x0, fail
    MB #64, #0
    cbnz x0, fail
    MB #256, #0
    cbnz x0, fail
    MB #16, #0
    cbnz x0, fail
    MB #512, #0
    cmp x0, #340
    b.ne fail

    // Registered private commands and rseq CPU flag now succeed.
    MB #8, #0
    cbnz x0, fail
    MB #32, #0
    cbnz x0, fail
    MB #128, #0
    cbnz x0, fail
    MB #128, #1
    cbnz x0, fail
    MB #0, #0
    cmp x0, #1023
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #66
    mov x8, #94
    svc #0
