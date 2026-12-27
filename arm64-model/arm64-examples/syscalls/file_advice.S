// SPDX-License-Identifier: Apache-2.0
// Exercises readahead(213), fadvise64(223) and sync_file_range(84):
// regular-file read/write mode validation, advice and flag masks, signed
// offset/length checks and non-seekable descriptor errors.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro READAHEAD fd, off, cnt
    mov x0, \fd
    mov x1, \off
    mov x2, \cnt
    mov x8, #213
    svc #0
.endm
.macro FADVISE fd, off, len, adv
    mov x0, \fd
    mov x1, \off
    mov x2, \len
    mov x3, \adv
    mov x8, #223
    svc #0
.endm
.macro SYNC_RANGE fd, off, len, fl
    mov x0, \fd
    mov x1, \off
    mov x2, \len
    mov x3, \fl
    mov x8, #84
    svc #0
.endm

_start:
    // Create "advice.txt" O_RDWR|O_CREAT|O_TRUNC and write "abcde".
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
    ADDR x1, data_abcde
    mov x2, #5
    mov x8, #64
    svc #0
    cmp x0, #5
    b.ne fail
    mov x0, #-100
    ADDR x1, path_file
    mov x2, #0
    mov x3, #0
    mov x8, #56
    svc #0
    cbz x0, fail
    mov x20, x0
    mov x0, #-100
    ADDR x1, path_file
    mov x2, #1
    mov x3, #0
    mov x8, #56
    svc #0
    cbz x0, fail
    mov x21, x0
    ADDR x0, fd_pair
    mov x1, #0
    mov x8, #59
    svc #0
    cbnz x0, fail
    ADDR x9, fd_pair
    ldr w22, [x9, #0]

    // readahead: readable files succeed; write-only EBADF; pipe EINVAL.
    READAHEAD x19, #0, #10
    cbnz x0, fail
    READAHEAD x20, #0, #10
    cbnz x0, fail
    READAHEAD x21, #0, #10
    cmn x0, #9
    b.ne fail
    READAHEAD x22, #0, #10
    cmn x0, #22
    b.ne fail
    READAHEAD #99, #0, #10
    cmn x0, #9
    b.ne fail
    READAHEAD x19, #-1, #10
    cbnz x0, fail

    // fadvise64: advices 0 and 5 accepted; 6 EINVAL; pipe ESPIPE.
    FADVISE x19, #0, #10, #0
    cbnz x0, fail
    FADVISE x19, #0, #10, #1
    cbnz x0, fail
    FADVISE x19, #0, #10, #2
    cbnz x0, fail
    FADVISE x19, #0, #10, #3
    cbnz x0, fail
    FADVISE x19, #0, #10, #4
    cbnz x0, fail
    FADVISE x19, #0, #10, #5
    cbnz x0, fail
    FADVISE x19, #0, #10, #6
    cmn x0, #22
    b.ne fail
    FADVISE x20, #0, #10, #0
    cbnz x0, fail
    FADVISE x21, #0, #10, #0
    cbnz x0, fail
    FADVISE x22, #0, #10, #0
    cmn x0, #29
    b.ne fail
    FADVISE x19, #-1, #10, #0
    cbnz x0, fail
    FADVISE x19, #0, #-1, #0
    cmn x0, #22
    b.ne fail
    FADVISE #99, #0, #10, #0
    cmn x0, #9
    b.ne fail

    // sync_file_range: flags 0/7 accepted; 8 EINVAL; pipe ESPIPE.
    SYNC_RANGE x19, #0, #10, #0
    cbnz x0, fail
    SYNC_RANGE x19, #0, #10, #7
    cbnz x0, fail
    SYNC_RANGE x19, #0, #10, #8
    cmn x0, #22
    b.ne fail
    SYNC_RANGE x20, #0, #10, #0
    cbnz x0, fail
    SYNC_RANGE x21, #0, #10, #0
    cbnz x0, fail
    SYNC_RANGE x22, #0, #10, #0
    cmn x0, #29
    b.ne fail
    SYNC_RANGE x19, #-1, #10, #0
    cmn x0, #22
    b.ne fail
    SYNC_RANGE x19, #0, #-1, #0
    cmn x0, #22
    b.ne fail
    SYNC_RANGE #99, #0, #10, #0
    cmn x0, #9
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
path_file: .asciz "advice.txt"
data_abcde: .ascii "abcde"
.balign 8
fd_pair: .space 8
