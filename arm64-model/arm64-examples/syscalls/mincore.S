// SPDX-License-Identifier: Apache-2.0
// Exercises mincore(232): page-aligned validation, zero length, ceil page
// count vector byte writes, overwrite and EINVAL/EFAULT/ENOSYS handling.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro MINCORE addr, len, vec
    ADDR x0, \addr
    mov x1, #\len
    ADDR x2, \vec
    mov x8, #232
    svc #0
.endm

_start:
    // Touch mapped data page, then mincore one page into vecbuf.
    ADDR x9, mapped_buf
    strb wzr, [x9]
    MINCORE mapped_buf, 4096, vecbuf
    cmn x0, #38
    b.eq skip
    cbnz x0, fail
    ADDR x9, vecbuf
    ldrb w1, [x9, #0]
    and w1, w1, #1
    cmp w1, #1
    b.ne fail
    ldrb w1, [x9, #1]
    cbnz w1, fail

    // Two-page length sets two vector bytes (and leaves the third zero).
    ADDR x9, vecbuf2
    mov w1, #0
    strb w1, [x9, #0]
    strb w1, [x9, #1]
    strb w1, [x9, #2]
    MINCORE mapped_buf, 8192, vecbuf2
    cbnz x0, fail
    ADDR x9, vecbuf2
    ldrb w1, [x9, #0]
    and w1, w1, #1
    cmp w1, #1
    b.ne fail
    ldrb w1, [x9, #1]
    and w1, w1, #1
    cmp w1, #1
    b.ne fail
    ldrb w1, [x9, #2]
    cbnz w1, fail

    // Partial page length still rounds up to one vec byte.
    MINCORE mapped_buf, 1, vecbuf
    cbnz x0, fail
    ADDR x9, vecbuf
    ldrb w1, [x9, #0]
    and w1, w1, #1
    cmp w1, #1
    b.ne fail

    // Zero length with NULL vec succeeds on the model (QEMU reports EFAULT).
    ADDR x0, mapped_buf
    mov x1, #0
    mov x2, #0
    mov x8, #232
    svc #0
    cbz x0, 1f
    cmn x0, #14
    b.ne fail
1:

    // Unaligned address -> EINVAL.
    ADDR x0, mapped_buf
    add x0, x0, #1
    mov x1, #4096
    ADDR x2, vecbuf
    mov x8, #232
    svc #0
    cmn x0, #22
    b.ne fail

    // NULL vec with nonzero length -> EFAULT.
    ADDR x0, mapped_buf
    mov x1, #4096
    mov x2, #0
    mov x8, #232
    svc #0
    cmn x0, #14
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
.balign 4096
mapped_buf: .space 8192
vecbuf: .space 16
vecbuf2: .space 16
