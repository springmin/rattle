// SPDX-License-Identifier: Apache-2.0
// Exercises madvise(233): page-aligned validation, DONTNEED page-zeroing
// with adjacent-page preservation, non-destructive advice and zero length.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm

_start:
    // mmap two anonymous read/write pages (MAP_PRIVATE|MAP_ANONYMOUS).
    mov x0, #0
    mov x1, #0x2000
    mov x2, #3
    mov x3, #0x22
    mov x4, #-1
    mov x5, #0
    mov x8, #222
    svc #0
    cbz x0, fail
    tst x0, #0xfff
    b.ne fail
    mov x19, x0
    add x20, x19, #0x1000

    // Pattern in both pages; DONTNEED first page zeroes it only.
    mov w1, #0x55
    strb w1, [x19, #0]
    mov w1, #0xAA
    strb w1, [x19, #0xFFF]
    mov w1, #0x77
    strb w1, [x20, #0]
    mov x0, x19
    mov x1, #0x1000
    mov x2, #4
    mov x8, #233
    svc #0
    cbnz x0, fail
    ldrb w1, [x19, #0]
    cbnz w1, fail
    ldrb w1, [x19, #0xFFF]
    cbnz w1, fail
    ldrb w1, [x20, #0]
    cmp w1, #0x77
    b.ne fail

    // MADV_NORMAL is accepted and does not alter memory.
    mov w1, #0x66
    strb w1, [x19, #0]
    mov x0, x19
    mov x1, #0x1000
    mov x2, #0
    mov x8, #233
    svc #0
    cbnz x0, fail
    ldrb w1, [x19, #0]
    cmp w1, #0x66
    b.ne fail

    // Zero length returns success without altering memory.
    mov x0, x19
    mov x1, #0
    mov x2, #4
    mov x8, #233
    svc #0
    cbnz x0, fail
    ldrb w1, [x19, #0]
    cmp w1, #0x66
    b.ne fail

    // Unaligned address -> EINVAL.
    add x0, x19, #1
    mov x1, #0x1000
    mov x2, #4
    mov x8, #233
    svc #0
    cmn x0, #22
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #86
    mov x8, #94
    svc #0
