// SPDX-License-Identifier: Apache-2.0
// Exercises memfd_secret(447): anonymous secret file creation, flags
// validation, write/lseek/read/ftruncate, non-CLOEXEC fd and sealing fcntl
// rejection; self-skips on QEMU user mode ENOSYS.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm

_start:
    mov x0, #0
    mov x8, #447
    svc #0
    cmn x0, #38
    b.eq skip
    cmp x0, #3
    b.ne fail
    mov x19, x0

    // New fd is not close-on-exec.
    mov x0, x19
    mov x1, #1
    mov x2, #0
    mov x8, #25
    svc #0
    cbnz x0, fail

    // write "hello", rewind, read back.
    mov x0, x19
    ADDR x1, msg_hello
    mov x2, #5
    mov x8, #64
    svc #0
    cmp x0, #5
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #0
    mov x8, #62
    svc #0
    cbnz x0, fail
    mov x0, x19
    ADDR x1, read_buf
    mov x2, #5
    mov x8, #63
    svc #0
    cmp x0, #5
    b.ne fail
    ADDR x9, read_buf
    ldr w2, [x9, #0]
    movz w3, #0x6568
    movk w3, #0x6C6C, lsl #16
    cmp w2, w3
    b.ne fail
    ldrb w2, [x9, #4]
    cmp w2, #'o'
    b.ne fail

    // ftruncate shrink and SEEK_END reports new size.
    mov x0, x19
    mov x1, #3
    mov x8, #46
    svc #0
    cbnz x0, fail
    mov x0, x19
    mov x1, #0
    mov x2, #2
    mov x8, #62
    svc #0
    cmp x0, #3
    b.ne fail

    // memfd sealing fcntl commands are rejected for secret memfd.
    mov x0, x19
    mov x1, #1034
    mov x2, #0
    mov x8, #25
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, x19
    mov x1, #1033
    mov x2, #0
    mov x8, #25
    svc #0
    cmn x0, #22
    b.ne fail

    // Nonzero flags -> EINVAL.
    mov x0, #1
    mov x8, #447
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
msg_hello: .ascii "hello"
read_buf: .space 16
