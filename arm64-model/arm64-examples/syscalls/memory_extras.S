// SPDX-License-Identifier: Apache-2.0
// Exercises memory-management ABI extras: process_mrelease(448),
// set_mempolicy_home_node(450), cachestat(451) and map_shadow_stack(453)
// validation and state transitions; self-skips on QEMU user mode ENOSYS.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro MEMPOLICY start, len, node, flags
    mov x0, #\start
    mov x1, #\len
    mov x2, #\node
    mov x3, #\flags
    mov x8, #450
    svc #0
.endm
.macro CACHESTAT3 range, stat, flags
    mov x0, #3
    ADDR x1, \range
    ADDR x2, \stat
    mov x3, #\flags
    mov x8, #451
    svc #0
.endm
.macro SHADOW addr, size, flags
    mov x0, #\addr
    mov x1, #\size
    mov x2, #\flags
    mov x8, #453
    svc #0
.endm

_start:
    // ENOSYS self-skip on QEMU: process_mrelease(0,0) -> EBADF.
    mov x0, #0
    mov x1, #0
    mov x8, #448
    svc #0
    cmn x0, #38
    b.eq skip
    cmn x0, #9
    b.ne fail

    // set_mempolicy_home_node success and validation errors.
    MEMPOLICY 4096, 8192, 3, 0
    cbnz x0, fail
    MEMPOLICY 4096, 8192, 3, 1
    cmn x0, #22
    b.ne fail
    MEMPOLICY 4097, 8192, 3, 0
    cmn x0, #22
    b.ne fail
    MEMPOLICY 4096, 0, 3, 0
    cmn x0, #22
    b.ne fail
    MEMPOLICY 4096, 8192, 64, 0
    cmn x0, #22
    b.ne fail
    mov x0, #-4096
    mov x1, #8192
    mov x2, #3
    mov x3, #0
    mov x8, #450
    svc #0
    cmn x0, #22
    b.ne fail

    // Create a 10000-byte file on fd 3 and exercise cachestat.
    mov x0, #-100
    ADDR x1, path_file
    movz x2, #0x242
    movz x3, #420
    mov x8, #56
    svc #0
    cmp x0, #3
    b.ne fail
    mov x0, #3
    ADDR x1, data_buf
    mov x2, #10000
    mov x8, #64
    svc #0
    mov x1, #10000
    cmp x0, x1
    b.ne fail

    CACHESTAT3 range0, statbuf, 0
    cbnz x0, fail
    ADDR x9, statbuf
    ldr x1, [x9]
    cmp x1, #1
    b.ne fail
    ldr x1, [x9, #8]
    cbnz x1, fail
    ldr x1, [x9, #16]
    cbnz x1, fail
    ldr x1, [x9, #24]
    cbnz x1, fail
    ldr x1, [x9, #32]
    cbnz x1, fail
    CACHESTAT3 range1, statbuf, 0
    cbnz x0, fail
    ADDR x9, statbuf
    ldr x1, [x9]
    cmp x1, #2
    b.ne fail
    CACHESTAT3 range2, statbuf, 0
    cbnz x0, fail
    ADDR x9, statbuf
    ldr x1, [x9]
    cbnz x1, fail
    CACHESTAT3 range_bad_align, statbuf, 0
    cmn x0, #22
    b.ne fail
    CACHESTAT3 range_zero, statbuf, 0
    cmn x0, #22
    b.ne fail
    CACHESTAT3 range_overflow, statbuf, 0
    cmn x0, #22
    b.ne fail
    mov x0, #3
    mov x1, #0
    ADDR x2, statbuf
    mov x3, #0
    mov x8, #451
    svc #0
    cmn x0, #14
    b.ne fail
    mov x0, #3
    ADDR x1, range0
    mov x2, #0
    mov x3, #0
    mov x8, #451
    svc #0
    cmn x0, #14
    b.ne fail
    CACHESTAT3 range0, statbuf, 1
    cmn x0, #22
    b.ne fail
    mov x0, #0
    ADDR x1, range0
    ADDR x2, statbuf
    mov x3, #0
    mov x8, #451
    svc #0
    cmn x0, #9
    b.ne fail
    mov x0, #99
    ADDR x1, range0
    ADDR x2, statbuf
    mov x3, #0
    mov x8, #451
    svc #0
    cmn x0, #9
    b.ne fail

    // map_shadow_stack allocation/hint and validation.
    SHADOW 0, 4096, 0
    movz x1, #0x2000
    lsl x1, x1, #16
    cmp x0, x1
    b.ne fail
    SHADOW 0, 4096, 3
    movz x1, #0x2000
    lsl x1, x1, #16
    add x1, x1, #4096
    cmp x0, x1
    b.ne fail
    SHADOW 0x30000000, 8192, 1
    movz x1, #0x3000
    lsl x1, x1, #16
    cmp x0, x1
    b.ne fail
    SHADOW 0, 4096, 0
    movz x1, #0x3000
    lsl x1, x1, #16
    add x1, x1, #8192
    cmp x0, x1
    b.ne fail
    SHADOW 0, 4096, 4
    cmn x0, #22
    b.ne fail
    SHADOW 0, 0, 0
    cmn x0, #22
    b.ne fail
    SHADOW 0, 4097, 0
    cmn x0, #22
    b.ne fail
    SHADOW 1, 4096, 0
    cmn x0, #22
    b.ne fail
    mov x0, #-4096
    mov x1, #8192
    mov x2, #0
    mov x8, #453
    svc #0
    cmn x0, #12
    b.ne fail

    // CLONE_VM|SIGCHLD worker exits while parent holds its pidfd.
    mov x0, #0x111
    ADDR x1, child_stack
    add x1, x1, #4096
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x8, #220
    svc #0
    cbz x0, child_start
    mov x19, x0
    mov x0, x19
    mov x1, #0
    mov x8, #434
    svc #0
    cmp x0, #4
    b.ne fail
    mov x20, x0
    mov x8, #172
    svc #0
    mov x0, x0
    mov x1, #0
    mov x8, #434
    svc #0
    cmp x0, #5
    b.ne fail
    mov x21, x0

    // Wait until child published exit_ready, then allow it to exit.
wait_child:
    ADDR x9, exit_ready
    ldr w1, [x9]
    cbz w1, wait_child
    mov x2, #1000
delay_child:
    subs x2, x2, #1
    b.ne delay_child

    // process_mrelease success and errors.
    mov x0, x20
    mov x1, #0
    mov x8, #448
    svc #0
    cbnz x0, fail
    mov x0, x21
    mov x1, #0
    mov x8, #448
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, x20
    mov x1, #1
    mov x8, #448
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #0
    mov x1, #0
    mov x8, #448
    svc #0
    cmn x0, #9
    b.ne fail
    mov x0, #99
    mov x1, #0
    mov x8, #448
    svc #0
    cmn x0, #9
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

child_start:
    ADDR x10, exit_ready
    mov w1, #1
    str w1, [x10]
    mov x0, #0
    mov x8, #94
    svc #0

.section .data
.balign 8
path_file: .asciz "cachefile"
.balign 8
range0: .quad 0, 4096
range1: .quad 4096, 8192
range2: .quad 16384, 4096
range_bad_align: .quad 1, 4096
range_zero: .quad 0, 0
range_overflow: .quad 0xfffffffffffff000, 0x2000
.balign 8
statbuf: .space 40
exit_ready: .word 0
.balign 16
child_stack: .space 4096
.balign 8
data_buf: .space 10000
