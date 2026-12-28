// SPDX-License-Identifier: Apache-2.0
// Exercises process_vm_readv(270)/process_vm_writev(271) on self memory:
// iovec read/write copies, min(local,remote) truncation, flags/pid/iovcnt
// validation, and ENOSYS self-skip on QEMU user mode.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro PUT_IOV label, base, len
    ADDR x9, \label
    ADDR x10, \base
    str x10, [x9]
    mov x10, #\len
    str x10, [x9, #8]
.endm
.macro PVM nr, pid, liov, licnt, riov, ricnt, flags
    mov x0, \pid
    ADDR x1, \liov
    mov x2, #\licnt
    ADDR x3, \riov
    mov x4, #\ricnt
    mov x5, #\flags
    mov x8, #\nr
    svc #0
.endm

_start:
    mov x8, #172
    svc #0
    mov x19, x0

    PUT_IOV local_iov, localbuf, 5
    PUT_IOV remote_iov, src_hello, 5
    PUT_IOV write_iov, src_world, 5
    PUT_IOV write_remote_iov, dstbuf, 5
    PUT_IOV local_iov3, partialbuf, 3

    // Self process_vm_readv: copy "HELLO" from src_hello to localbuf.
    PVM 270, x19, local_iov, 1, remote_iov, 1, 0
    cmn x0, #38
    b.eq skip
    cmp x0, #5
    b.ne fail
    ADDR x9, localbuf
    ldrb w1, [x9, #0]
    cmp w1, #72
    b.ne fail
    ldrb w1, [x9, #1]
    cmp w1, #69
    b.ne fail
    ldrb w1, [x9, #2]
    cmp w1, #76
    b.ne fail
    ldrb w1, [x9, #3]
    cmp w1, #76
    b.ne fail
    ldrb w1, [x9, #4]
    cmp w1, #79
    b.ne fail

    // Self process_vm_writev: copy "WORLD" into dstbuf.
    PVM 271, x19, write_iov, 1, write_remote_iov, 1, 0
    cmp x0, #5
    b.ne fail
    ADDR x9, dstbuf
    ldrb w1, [x9, #0]
    cmp w1, #87
    b.ne fail
    ldrb w1, [x9, #1]
    cmp w1, #79
    b.ne fail
    ldrb w1, [x9, #2]
    cmp w1, #82
    b.ne fail
    ldrb w1, [x9, #3]
    cmp w1, #76
    b.ne fail
    ldrb w1, [x9, #4]
    cmp w1, #68
    b.ne fail

    // Partial read: local iov length 3 transfers only "HEL".
    PVM 270, x19, local_iov3, 1, remote_iov, 1, 0
    cmp x0, #3
    b.ne fail
    ADDR x9, partialbuf
    ldrb w1, [x9, #0]
    cmp w1, #72
    b.ne fail
    ldrb w1, [x9, #1]
    cmp w1, #69
    b.ne fail
    ldrb w1, [x9, #2]
    cmp w1, #76
    b.ne fail
    ldrb w1, [x9, #3]
    cbnz w1, fail

    // Error paths: flags, missing pid, excessive iovec count.
    PVM 270, x19, local_iov, 1, remote_iov, 1, 1
    cmn x0, #22
    b.ne fail
    PVM 271, x19, write_iov, 1, write_remote_iov, 1, 1
    cmn x0, #22
    b.ne fail
    mov x0, #65535
    ADDR x1, local_iov
    mov x2, #1
    ADDR x3, remote_iov
    mov x4, #1
    mov x5, #0
    mov x8, #270
    svc #0
    cmn x0, #3
    b.ne fail
    mov x0, x19
    ADDR x1, local_iov
    mov x2, #1025
    ADDR x3, remote_iov
    mov x4, #1
    mov x5, #0
    mov x8, #270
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
src_hello: .ascii "HELLO"
src_world: .ascii "WORLD"
dstbuf: .ascii "AAAAA"
.balign 8
localbuf: .space 8
partialbuf: .space 8
local_iov: .space 16
remote_iov: .space 16
write_iov: .space 16
write_remote_iov: .space 16
local_iov3: .space 16
