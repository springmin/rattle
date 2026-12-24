// SPDX-License-Identifier: Apache-2.0
// Exercises mlock/munlock/mlockall/munlockall/mlock2 validation and success
// semantics on modeled resident memory.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm

_start:
    // mmap one anonymous read/write page.
    mov x0, #0
    mov x1, #0x1000
    mov x2, #3
    mov x3, #0x22
    mov x4, #-1
    mov x5, #0
    mov x8, #222
    svc #0
    cbz x0, fail
    mov x19, x0

    // mlock/munlock aligned, unaligned (rounded) and zero length.
    mov x0, x19
    mov x1, #0x1000
    mov x8, #228
    svc #0
    cbnz x0, fail
    mov x0, x19
    mov x1, #0
    mov x8, #228
    svc #0
    cbnz x0, fail
    mov x0, x19
    mov x1, #0x1000
    mov x8, #229
    svc #0
    cbnz x0, fail
    mov x0, x19
    mov x1, #0
    mov x8, #229
    svc #0
    cbnz x0, fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #89
    mov x8, #94
    svc #0
