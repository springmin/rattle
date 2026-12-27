// SPDX-License-Identifier: Apache-2.0
// Exercises memfd sealing via fcntl F_ADD_SEALS(1033)/F_GET_SEALS(1034):
// implicit F_SEAL_SEAL for non-sealable memfds, non-memfd and invalid-bit
// validation, F_SEAL_SEAL lockout, shrink/grow seal checks and write /
// future-write seal blocking writes while permitting truncation.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro FCNTL fd, cmd, arg
    mov x0, \fd
    mov x1, \cmd
    mov x2, \arg
    mov x8, #25
    svc #0
.endm
.macro MFD flags
    ADDR x0, memfd_name
    mov x1, \flags
    mov x8, #279
    svc #0
.endm
.macro WRITE fd
    mov x0, \fd
    ADDR x1, data_abcde
    mov x2, #5
    mov x8, #64
    svc #0
.endm
.macro FTRUNC fd, len
    mov x0, \fd
    mov x1, \len
    mov x8, #46
    svc #0
.endm

_start:
    // Sealable memfd: initial seals 0, invalid bit EINVAL, add shrink+seal,
    // then further additions fail with EPERM.
    MFD #2
    cmp x0, #3
    b.ne fail
    mov x19, x0
    FCNTL x19, #1034, #0
    cbnz x0, fail
    FCNTL x19, #1033, #0x40
    cmn x0, #22
    b.ne fail
    FCNTL x19, #1033, #2
    cbnz x0, fail
    FCNTL x19, #1034, #0
    cmp x0, #2
    b.ne fail
    FCNTL x19, #1033, #1
    cbnz x0, fail
    FCNTL x19, #1034, #0
    cmp x0, #3
    b.ne fail
    FCNTL x19, #1033, #4
    cmn x0, #1
    b.ne fail

    // Regular files reject both sealing commands with EINVAL.
    mov x0, #-100
    ADDR x1, plain_path
    mov x2, #0x242
    mov x3, #0644
    mov x8, #56
    svc #0
    cbz x0, fail
    mov x20, x0
    FCNTL x20, #1034, #0
    cmn x0, #22
    b.ne fail
    FCNTL x20, #1033, #0
    cmn x0, #22
    b.ne fail

    // Non-sealable memfd starts with implicit F_SEAL_SEAL and rejects adds.
    MFD #0
    cbz x0, fail
    mov x21, x0
    FCNTL x21, #1034, #0
    cmp x0, #1
    b.ne fail
    FCNTL x21, #1033, #0
    cmn x0, #1
    b.ne fail
    FCNTL x21, #1033, #2
    cmn x0, #1
    b.ne fail

    // F_SEAL_SHRINK blocks shrinking but allows growing to 8.
    MFD #2
    cbz x0, fail
    mov x22, x0
    WRITE x22
    cmp x0, #5
    b.ne fail
    FCNTL x22, #1033, #2
    cbnz x0, fail
    FTRUNC x22, #3
    cmn x0, #1
    b.ne fail
    FTRUNC x22, #8
    cbnz x0, fail
    FTRUNC x22, #4
    cmn x0, #1
    b.ne fail
    mov x0, x22
    mov x1, #0
    mov x2, #2
    mov x8, #62
    svc #0
    cmp x0, #8
    b.ne fail

    // F_SEAL_GROW blocks extending writes and ftruncate, allows in-size write.
    MFD #2
    cbz x0, fail
    mov x23, x0
    WRITE x23
    cmp x0, #5
    b.ne fail
    FCNTL x23, #1033, #4
    cbnz x0, fail
    mov x0, x23
    ADDR x1, data_abcde
    mov x2, #2
    mov x3, #0
    mov x8, #68
    svc #0
    cmp x0, #2
    b.ne fail
    mov x0, x23
    ADDR x1, data_abcde
    mov x2, #2
    mov x3, #5
    mov x8, #68
    svc #0
    cmn x0, #1
    b.ne fail
    FTRUNC x23, #9
    cmn x0, #1
    b.ne fail
    FTRUNC x23, #3
    cbnz x0, fail
    mov x0, x23
    mov x1, #0
    mov x2, #2
    mov x8, #62
    svc #0
    cmp x0, #3
    b.ne fail

    // F_SEAL_WRITE blocks write/pwrite, but ftruncate succeeds.
    MFD #2
    cbz x0, fail
    mov x24, x0
    WRITE x24
    cmp x0, #5
    b.ne fail
    FCNTL x24, #1033, #8
    cbnz x0, fail
    mov x0, x24
    ADDR x1, data_abcde
    mov x2, #2
    mov x8, #64
    svc #0
    cmn x0, #1
    b.ne fail
    mov x0, x24
    ADDR x1, data_abcde
    mov x2, #2
    mov x3, #0
    mov x8, #68
    svc #0
    cmn x0, #1
    b.ne fail
    FTRUNC x24, #3
    cbnz x0, fail

    // F_SEAL_FUTURE_WRITE blocks writes while ftruncate still succeeds.
    MFD #2
    cbz x0, fail
    mov x25, x0
    WRITE x25
    cmp x0, #5
    b.ne fail
    FCNTL x25, #1033, #16
    cbnz x0, fail
    mov x0, x25
    ADDR x1, data_abcde
    mov x2, #2
    mov x8, #64
    svc #0
    cmn x0, #1
    b.ne fail
    FTRUNC x25, #4
    cbnz x0, fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #66
    mov x8, #94
    svc #0

.section .data
.balign 8
memfd_name: .asciz "seal-memfd"
plain_path: .asciz "plain.txt"
data_abcde: .ascii "abcde"
