// SPDX-License-Identifier: Apache-2.0
// Exercises process_madvise(440): pidfd target selection, iovec MADV_DONTNEED
// zeroing, non-destructive MADV_COLD, canary preservation and validation
// errors; self-skips on QEMU user mode ENOSYS.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro PMADV pidfd, iov, cnt, advice, flags
    mov x0, \pidfd
    ADDR x1, \iov
    mov x2, #\cnt
    mov x3, #\advice
    mov x4, #\flags
    mov x8, #440
    svc #0
.endm

_start:
    // pidfd_open(self, 0) -> fd 3.
    mov x8, #172
    svc #0
    mov x19, x0
    mov x0, x19
    mov x1, #0
    mov x8, #434
    svc #0
    cmp x0, #3
    b.ne fail
    mov x21, x0

    // Two-page anonymous mapping; first page payload, second page canary.
    mov x0, #0
    mov x1, #8192
    mov x2, #3
    movz x3, #0x22
    mov x4, #-1
    mov x5, #0
    mov x8, #222
    svc #0
    cbz x0, fail
    mov x20, x0
    mov w1, #0x41
    strb w1, [x20]
    add x9, x20, #4096
    mov w1, #0x5A
    strb w1, [x9]

    ADDR x9, iov
    str x20, [x9]
    mov x1, #4096
    str x1, [x9, #8]

    // MADV_DONTNEED zeros the first page; canary page stays intact.
    PMADV x21, iov, 1, 4, 0
    cmn x0, #38
    b.eq skip
    cmp x0, #4096
    b.ne fail
    ldrb w1, [x20]
    cbnz w1, fail
    add x9, x20, #4096
    ldrb w1, [x9]
    cmp w1, #0x5A
    b.ne fail

    // MADV_COLD reports length and leaves data unchanged.
    mov w1, #0x42
    strb w1, [x20]
    PMADV x21, iov, 1, 20, 0
    cmp x0, #4096
    b.ne fail
    ldrb w1, [x20]
    cmp w1, #0x42
    b.ne fail

    // Error paths: flags, invalid advice, non-pidfd fd, excessive iovcnt,
    // oversized total iovec length.
    PMADV x21, iov, 1, 20, 1
    cmn x0, #22
    b.ne fail
    PMADV x21, iov, 1, 8, 0
    cmn x0, #22
    b.ne fail
    PMADV 0, iov, 1, 20, 0
    cmn x0, #9
    b.ne fail
    PMADV x21, iov, 1025, 20, 0
    cmn x0, #22
    b.ne fail
    ADDR x9, iov
    movz x1, #1
    movk x1, #0x100, lsl #16
    str x1, [x9, #8]
    PMADV x21, iov, 1, 20, 0
    cmn x0, #12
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
iov: .space 16
