// SPDX-License-Identifier: Apache-2.0
// Exercises getrlimit(163)/setrlimit(164): default NOFILE/STACK limits,
// set+get roundtrip, cur>max EINVAL, invalid resource EINVAL and NULL EFAULT.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro GETRL resource, buf
    mov x0, #\resource
    ADDR x1, \buf
    mov x8, #163
    svc #0
.endm
.macro SETRL resource, buf
    mov x0, #\resource
    ADDR x1, \buf
    mov x8, #164
    svc #0
.endm

_start:
    // Default RLIMIT_NOFILE is readable with cur <= max.
    GETRL 7, rbuf
    cbnz x0, fail
    ADDR x9, rbuf
    ldr x1, [x9]
    cbz x1, fail
    ldr x2, [x9, #8]
    cmp x2, x1
    b.lo fail

    // Default RLIMIT_STACK = 8 MiB / infinity.
    GETRL 3, rbuf
    cbnz x0, fail
    ADDR x9, rbuf
    ldr x1, [x9]
    mov x2, #0x800000
    cmp x1, x2
    b.ne fail
    ldr x1, [x9, #8]
    cmn x1, #1
    b.ne fail

    // Set NOFILE to 2048/4096 and read back; STACK remains default.
    ADDR x9, newlim
    mov x1, #2048
    str x1, [x9]
    mov x1, #4096
    str x1, [x9, #8]
    SETRL 7, newlim
    cbnz x0, fail
    GETRL 7, rbuf
    cbnz x0, fail
    ADDR x9, rbuf
    ldr x1, [x9]
    cmp x1, #2048
    b.ne fail
    ldr x1, [x9, #8]
    cmp x1, #4096
    b.ne fail
    GETRL 3, rbuf
    cbnz x0, fail
    ADDR x9, rbuf
    ldr x1, [x9]
    mov x2, #0x800000
    cmp x1, x2
    b.ne fail

    // cur > max -> EINVAL.
    ADDR x9, badlim
    mov x1, #5000
    str x1, [x9]
    mov x1, #4096
    str x1, [x9, #8]
    SETRL 7, badlim
    cmn x0, #22
    b.ne fail

    // Invalid resource id.
    GETRL 16, rbuf
    cmn x0, #22
    b.ne fail
    SETRL 16, newlim
    cmn x0, #22
    b.ne fail

    // NULL rlimit pointer.
    mov x0, #7
    mov x1, #0
    mov x8, #163
    svc #0
    cmn x0, #14
    b.ne fail
    mov x0, #7
    mov x1, #0
    mov x8, #164
    svc #0
    cmn x0, #14
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #1
    mov x8, #94
    svc #0

.section .data
.balign 8
rbuf: .space 16
newlim: .space 16
badlim: .space 16
