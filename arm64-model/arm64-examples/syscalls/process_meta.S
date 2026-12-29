// SPDX-License-Identifier: Apache-2.0
// Exercises process metadata syscalls: ioprio_set/get(30/31),
// capget/capset(90/91) and personality(92), including validation and state
// round-trips. Self-skips on QEMU ENOSYS or when the model's initial
// full-capability state is unavailable.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro IOPRIO_SET which, who, prio
    mov x0, #\which
    mov x1, #\who
    mov x2, #\prio
    mov x8, #30
    svc #0
.endm
.macro IOPRIO_GET which, who
    mov x0, #\which
    mov x1, #\who
    mov x8, #31
    svc #0
.endm
.macro CAPGET hdr, data
    ADDR x0, \hdr
    ADDR x1, \data
    mov x8, #90
    svc #0
.endm
.macro CAPSET hdr, data
    ADDR x0, \hdr
    ADDR x1, \data
    mov x8, #91
    svc #0
.endm

_start:
    // ENOSYS probe: ioprio_get(IOPRIO_WHO_PROCESS, 0).
    mov x0, #1
    mov x1, #0
    mov x8, #31
    svc #0
    cmn x0, #38
    b.eq skip

    // Model-specific initial capability state probe (version3 full set).
    CAPGET capHdr, capOut
    cbnz x0, skip
    ADDR x9, capOut
    ldr w1, [x9]
    cmn w1, #1
    b.ne skip
    ldr w2, [x9, #12]
    mov w3, #0x1FF
    cmp w2, w3
    b.ne skip

    // ioprio_set/get: BE level 4 then IDLE, plus pgrp/user readback.
    IOPRIO_SET 1, 0, 16388
    cbnz x0, fail
    IOPRIO_GET 1, 0
    mov x9, #16388
    cmp x0, x9
    b.ne fail
    IOPRIO_SET 1, 0, 24576
    cbnz x0, fail
    IOPRIO_GET 1, 0
    mov x9, #24576
    cmp x0, x9
    b.ne fail
    IOPRIO_GET 2, 0
    mov x9, #24576
    cmp x0, x9
    b.ne fail
    IOPRIO_GET 3, 0
    mov x9, #24576
    cmp x0, x9
    b.ne fail
    IOPRIO_SET 1, 0, 16388
    cbnz x0, fail

    // ioprio validation errors.
    IOPRIO_SET 4, 0, 0
    cmn x0, #22
    b.ne fail
    IOPRIO_SET 1, 0, 49152
    cmn x0, #22
    b.ne fail
    IOPRIO_SET 1, 0, 1
    cmn x0, #22
    b.ne fail
    IOPRIO_SET 1, 0, 24577
    cmn x0, #22
    b.ne fail
    IOPRIO_SET 1, 0, 65536
    cmn x0, #22
    b.ne fail
    IOPRIO_SET 1, 99, 16388
    cmn x0, #3
    b.ne fail
    IOPRIO_GET 1, 99
    cmn x0, #3
    b.ne fail
    IOPRIO_GET 0, 0
    cmn x0, #22
    b.ne fail

    // capget version3 output: low/high effective, permitted, inheritable.
    CAPGET capHdr, capOut
    cbnz x0, fail
    ADDR x9, capOut
    ldr w1, [x9]
    cmn w1, #1
    b.ne fail
    ldr w1, [x9, #4]
    cmn w1, #1
    b.ne fail
    ldr w1, [x9, #8]
    cbnz w1, fail
    ldr w1, [x9, #12]
    mov w3, #0x1FF
    cmp w1, w3
    b.ne fail
    ldr w1, [x9, #16]
    cmp w1, w3
    b.ne fail
    ldr w1, [x9, #20]
    cbnz w1, fail

    // capget validation errors and invalid-version header rewrite.
    mov x0, #0
    ADDR x1, capOut
    mov x8, #90
    svc #0
    cmn x0, #14
    b.ne fail
    ADDR x0, capHdr
    mov x1, #0
    mov x8, #90
    svc #0
    cmn x0, #14
    b.ne fail
    CAPGET capBadHdr, capOut
    cmn x0, #22
    b.ne fail
    ADDR x9, capBadHdr
    ADDR x10, capHdr
    ldr w1, [x9]
    ldr w2, [x10]
    cmp w1, w2
    b.ne fail
    CAPGET capBadPidHdr, capOut
    cmn x0, #22
    b.ne fail
    CAPGET capMissingHdr, capOut
    cmn x0, #3
    b.ne fail

    // capset success and round-trip.
    CAPSET capSetHdr, capSetData
    cbnz x0, fail
    CAPGET capHdr, capOut
    cbnz x0, fail
    ADDR x9, capOut
    ldr w1, [x9]
    cmp w1, #1
    b.ne fail
    ldr w1, [x9, #4]
    cmp w1, #3
    b.ne fail
    ldr w1, [x9, #8]
    cmp w1, #1
    b.ne fail
    ldr w1, [x9, #12]
    cbnz w1, fail
    ldr w1, [x9, #16]
    cbnz w1, fail
    ldr w1, [x9, #20]
    cbnz w1, fail

    // capset validation errors.
    CAPSET capSetHdr, capBadSubset
    cmn x0, #1
    b.ne fail
    CAPSET capSetHdr, capBadPerm
    cmn x0, #1
    b.ne fail
    CAPSET capSetHdr, capUnknownBit
    cmn x0, #22
    b.ne fail
    CAPSET capPid2Hdr, capSetData
    cmn x0, #1
    b.ne fail
    mov x0, #0
    ADDR x1, capSetData
    mov x8, #91
    svc #0
    cmn x0, #14
    b.ne fail
    ADDR x0, capSetHdr
    mov x1, #0
    mov x8, #91
    svc #0
    cmn x0, #14
    b.ne fail
    CAPSET capSetBadHdr, capSetData
    cmn x0, #22
    b.ne fail
    ADDR x9, capSetBadHdr
    ADDR x10, capHdr
    ldr w1, [x9]
    ldr w2, [x10]
    cmp w1, w2
    b.ne fail

    // personality query/update and validation errors.
    mov x0, #0xffffffff
    mov x8, #92
    svc #0
    cbnz x0, fail
    mov x0, #0x40000
    mov x8, #92
    svc #0
    cbnz x0, fail
    mov x0, #0xffffffff
    mov x8, #92
    svc #0
    mov x9, #0x40000
    cmp x0, x9
    b.ne fail
    mov x0, #0x60000
    mov x8, #92
    svc #0
    mov x9, #0x40000
    cmp x0, x9
    b.ne fail
    mov x0, #0xffffffff
    mov x8, #92
    svc #0
    mov x9, #0x60000
    cmp x0, x9
    b.ne fail
    mov x0, #0x10000000
    mov x8, #92
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #0x100
    mov x8, #92
    svc #0
    cmn x0, #22
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0
skip:
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #1
    mov x8, #94
    svc #0

.section .data
.balign 8
capHdr: .word 0x20080522, 0
capBadHdr: .word 0, 0
capSetBadHdr: .word 0, 0
capBadPidHdr: .word 0x20080522, 0x80000000
capMissingHdr: .word 0x20080522, 42
capSetHdr: .word 0x20080522, 0
capPid2Hdr: .word 0x20080522, 2
capSetData: .word 1, 3, 1, 0, 0, 0
capBadSubset: .word 1, 0, 0, 0, 0, 0
capBadPerm: .word 1, 4, 0, 0, 0, 0
capUnknownBit: .word 0, 3, 0, 512, 0, 0
.balign 8
capOut: .space 24
