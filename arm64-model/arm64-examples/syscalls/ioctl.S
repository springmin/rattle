// SPDX-License-Identifier: Apache-2.0
// Exercises ioctl(29) common descriptor requests: FIOCLEX/FIONCLEX, FIONREAD
// for files/pipes/sockets, FIONBIO nonblocking toggling for files/eventfd,
// and EFAULT/EBADF/ENOTTY validation.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro IOCTL fd, request, arg
    mov x0, \fd
    mov x1, \request
    mov x2, \arg
    mov x8, #29
    svc #0
.endm
.macro IOCTL_PTR fd, request, label
    mov x0, \fd
    mov x1, \request
    ADDR x2, \label
    mov x8, #29
    svc #0
.endm
.macro FCNTL_GETFD fd
    mov x0, \fd
    mov x1, #1
    mov x2, #0
    mov x8, #25
    svc #0
.endm
.macro FCNTL_GETFL fd
    mov x0, \fd
    mov x1, #3
    mov x2, #0
    mov x8, #25
    svc #0
.endm

_start:
    // Create/open "ioctl.txt" O_RDWR|O_CREAT|O_TRUNC and write "abcdef".
    mov x0, #-100
    ADDR x1, path_file
    mov x2, #0x242
    mov x3, #0644
    mov x8, #56
    svc #0
    cmp x0, #3
    b.ne fail
    mov x19, x0
    mov x0, x19
    ADDR x1, data_abcdef
    mov x2, #6
    mov x8, #64
    svc #0
    cmp x0, #6
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #0
    mov x8, #62
    svc #0
    cbnz x0, fail

    // Advance file offset by 2, then FIONREAD reports 4 remaining bytes.
    mov x0, x19
    ADDR x1, buf
    mov x2, #2
    mov x8, #63
    svc #0
    cmp x0, #2
    b.ne fail
    IOCTL_PTR x19, #0x541B, nread
    cbnz x0, fail
    ADDR x9, nread
    ldr w1, [x9]
    cmp w1, #4
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #0
    mov x8, #62
    svc #0
    cbnz x0, fail
    IOCTL_PTR x19, #0x541B, nread
    cbnz x0, fail
    ADDR x9, nread
    ldr w1, [x9]
    cmp w1, #6
    b.ne fail

    // FIOCLEX sets FD_CLOEXEC; FIONCLEX clears it.
    IOCTL x19, #0x5451, #0
    cbnz x0, fail
    FCNTL_GETFD x19
    cmp x0, #1
    b.ne fail
    IOCTL x19, #0x5450, #0
    cbnz x0, fail
    FCNTL_GETFD x19
    cbnz x0, fail

    // FIONBIO sets/clears O_NONBLOCK while preserving O_APPEND.
    mov x0, #-100
    ADDR x1, path_file
    mov x2, #0x402
    mov x3, #0
    mov x8, #56
    svc #0
    cbz x0, fail
    mov x20, x0
    IOCTL_PTR x20, #0x5421, int_one
    cbnz x0, fail
    FCNTL_GETFL x20
    mov x1, #0xFFF
    and x0, x0, x1
    mov x1, #0xC02
    cmp x0, x1
    b.ne fail
    IOCTL_PTR x20, #0x5421, int_zero
    cbnz x0, fail
    FCNTL_GETFL x20
    mov x1, #0xFFF
    and x0, x0, x1
    mov x1, #0x402
    cmp x0, x1
    b.ne fail

    // Validation: NULL arg EFAULT, unknown request ENOTTY, bad fd EBADF.
    IOCTL x19, #0x541B, #0
    cmn x0, #14
    b.ne fail
    IOCTL x19, #0x5421, #0
    cmn x0, #14
    b.ne fail
    IOCTL_PTR x19, #0x1234, nread
    cmn x0, #25
    b.ne fail
    IOCTL_PTR #99, #0x541B, nread
    cmn x0, #9
    b.ne fail

    // Pipe queued bytes are reported by FIONREAD on the read end.
    ADDR x0, fd_pair
    mov x1, #0
    mov x8, #59
    svc #0
    cbnz x0, fail
    ADDR x9, fd_pair
    ldr w21, [x9, #0]
    ldr w22, [x9, #4]
    mov x0, x22
    ADDR x1, data_xyz
    mov x2, #3
    mov x8, #64
    svc #0
    cmp x0, #3
    b.ne fail
    IOCTL_PTR x21, #0x541B, nread
    cbnz x0, fail
    ADDR x9, nread
    ldr w1, [x9]
    cmp w1, #3
    b.ne fail

    // Socketpair peer receive queue reports pending bytes.
    mov x0, #1
    mov x1, #1
    mov x2, #0
    ADDR x3, fd_sock
    mov x8, #199
    svc #0
    cbnz x0, fail
    ADDR x9, fd_sock
    ldr w24, [x9, #0]
    ldr w25, [x9, #4]
    mov x0, x24
    ADDR x1, data_xyz
    mov x2, #2
    mov x8, #64
    svc #0
    cmp x0, #2
    b.ne fail
    IOCTL_PTR x25, #0x541B, nread
    cbnz x0, fail
    ADDR x9, nread
    ldr w1, [x9]
    cmp w1, #2
    b.ne fail

    // FIONBIO sets O_NONBLOCK on an eventfd.
    mov x0, #0
    mov x1, #0
    mov x8, #19
    svc #0
    cbz x0, fail
    mov x23, x0
    IOCTL_PTR x23, #0x5421, int_one
    cbnz x0, fail
    FCNTL_GETFL x23
    mov x1, #0xFFF
    and x0, x0, x1
    mov x1, #0x802
    cmp x0, x1
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #66
    mov x8, #94
    svc #0

.section .data
.balign 8
path_file: .asciz "ioctl.txt"
data_abcdef: .ascii "abcdef"
data_xyz: .ascii "XYZ"
.balign 4
int_one: .word 1
int_zero: .word 0
nread: .word 0
.balign 8
fd_pair: .space 8
fd_sock: .space 8
buf: .space 16
