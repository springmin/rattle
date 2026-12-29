// SPDX-License-Identifier: Apache-2.0
// Exercises memory policy core: set_mempolicy(237), get_mempolicy(236) and
// mbind(235) mode/node-mask validation and error paths; self-skips on QEMU
// user mode ENOSYS.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro SETMPOL mode, mask, maxnode
    mov x0, #\mode
    ADDR x1, \mask
    mov x2, #\maxnode
    mov x8, #237
    svc #0
.endm
.macro GETMPOL modeptr, maskptr, maxnode, flags
    ADDR x0, \modeptr
    ADDR x1, \maskptr
    mov x2, #\maxnode
    mov x3, #0
    mov x4, #\flags
    mov x8, #236
    svc #0
.endm
.macro MBIND addr, len, mode, mask, maxnode, flags
    mov x0, #\addr
    mov x1, #\len
    mov x2, #\mode
    ADDR x3, \mask
    mov x4, #\maxnode
    mov x5, #\flags
    mov x8, #235
    svc #0
.endm

_start:
    // ENOSYS self-skip on QEMU: set_mempolicy(MPOL_DEFAULT,NULL,0) -> 0.
    mov x0, #0
    mov x1, #0
    mov x2, #0
    mov x8, #237
    svc #0
    cmn x0, #38
    b.eq skip
    cbnz x0, fail

    // set_mempolicy success variants.
    SETMPOL 2, mask3, 64
    cbnz x0, fail
    SETMPOL 32770, mask3, 64
    cbnz x0, fail
    SETMPOL 1, mask4, 64
    cbnz x0, fail

    // set_mempolicy validation errors.
    SETMPOL 6, mask3, 64
    cmn x0, #22
    b.ne fail
    SETMPOL 4096, mask3, 64
    cmn x0, #22
    b.ne fail
    SETMPOL 2, mask3, 64
    cbnz x0, fail
    mov x0, #2
    mov x1, #0
    mov x2, #64
    mov x8, #237
    svc #0
    cmn x0, #14
    b.ne fail
    SETMPOL 2, mask3, 0
    cmn x0, #22
    b.ne fail
    SETMPOL 2, mask3, 65
    cmn x0, #22
    b.ne fail
    SETMPOL 2, mask0, 64
    cmn x0, #22
    b.ne fail
    SETMPOL 2, mask16, 4
    cmn x0, #22
    b.ne fail
    mov x0, #0
    ADDR x1, mask3
    mov x2, #0
    mov x8, #237
    svc #0
    cmn x0, #22
    b.ne fail

    // Make current policy mode=2, nodes=3, then get_mempolicy reads it back.
    SETMPOL 2, mask3, 64
    cbnz x0, fail
    GETMPOL outmode, outmask, 64, 0
    cbnz x0, fail
    ADDR x9, outmode
    ldr w1, [x9]
    cmp w1, #2
    b.ne fail
    ADDR x9, outmask
    ldr x1, [x9]
    cmp x1, #3
    b.ne fail
    GETMPOL outmode, outmask, 1, 0
    cbnz x0, fail
    ADDR x9, outmode
    ldr w1, [x9]
    cmp w1, #2
    b.ne fail
    ADDR x9, outmask
    ldr x1, [x9]
    cmp x1, #1
    b.ne fail
    mov x0, #0
    ADDR x0, outmode
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x8, #236
    svc #0
    cbnz x0, fail
    ADDR x9, outmode
    ldr w1, [x9]
    cmp w1, #2
    b.ne fail
    mov x0, #0
    ADDR x1, outmask
    mov x2, #64
    mov x3, #0
    mov x4, #0
    mov x8, #236
    svc #0
    cbnz x0, fail
    ADDR x9, outmask
    ldr x1, [x9]
    cmp x1, #3
    b.ne fail

    // get_mempolicy validation errors.
    mov x0, #0
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x8, #236
    svc #0
    cmn x0, #14
    b.ne fail
    GETMPOL outmode, outmask, 64, 1
    cmn x0, #22
    b.ne fail
    GETMPOL outmode, outmask, 0, 0
    cmn x0, #22
    b.ne fail
    GETMPOL outmode, outmask, 65, 0
    cmn x0, #22
    b.ne fail
    mov x0, #0
    ADDR x0, outmode
    mov x1, #0
    mov x2, #64
    mov x3, #0
    mov x4, #0
    mov x8, #236
    svc #0
    cmn x0, #22
    b.ne fail

    // mbind success and validation errors.
    MBIND 4096, 8192, 3, mask3, 64, 3
    cbnz x0, fail
    mov x0, #4096
    mov x1, #8192
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #235
    svc #0
    cbnz x0, fail
    MBIND 4097, 8192, 2, mask3, 64, 0
    cmn x0, #22
    b.ne fail
    MBIND 4096, 0, 2, mask3, 64, 0
    cmn x0, #22
    b.ne fail
    MBIND 4096, 8192, 2, mask3, 64, 8
    cmn x0, #22
    b.ne fail
    MBIND 4096, 8192, 6, mask3, 64, 0
    cmn x0, #22
    b.ne fail
    mov x0, #4096
    mov x1, #8192
    mov x2, #2
    mov x3, #0
    mov x4, #64
    mov x5, #0
    mov x8, #235
    svc #0
    cmn x0, #14
    b.ne fail
    MBIND 4096, 8192, 2, mask0, 64, 0
    cmn x0, #22
    b.ne fail
    MBIND 4096, 8192, 2, mask16, 4, 0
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
mask3: .quad 3
mask4: .quad 4
mask0: .quad 0
mask16: .quad 16
outmode: .quad 0
outmask: .quad 0
