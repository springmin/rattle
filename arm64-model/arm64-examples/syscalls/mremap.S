// SPDX-License-Identifier: Apache-2.0
// Exercises mremap(216): in-place shrink, moving grow with zero extension,
// MREMAP_FIXED, MREMAP_DONTUNMAP and address/size/flag validation.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro MMAP len
    mov x0, #0
    mov x1, #\len
    mov x2, #3
    movz x3, #0x22
    mov x4, #-1
    mov x5, #0
    mov x8, #222
    svc #0
.endm
.macro MREMAP old, oldsz, newsz, flags, newaddr
    mov x0, \old
    mov x1, #\oldsz
    mov x2, #\newsz
    mov x3, #\flags
    mov x4, \newaddr
    mov x8, #216
    svc #0
.endm

_start:
    // Allocate three pages; fill first page "hello", canary at third page.
    MMAP 12288
    cmp x0, #0
    b.le fail
    mov x19, x0
    ADDR x1, msg_hello
    mov x2, #0
1:
    ldrb w3, [x1, x2]
    strb w3, [x19, x2]
    add x2, x2, #1
    cmp x2, #5
    b.lt 1b
    ADDR x1, msg_canary
    mov x2, #0
2:
    ldrb w3, [x1, x2]
    add x4, x19, #8192
    strb w3, [x4, x2]
    add x2, x2, #1
    cmp x2, #4
    b.lt 2b

    // In-place shrink 8192 -> 4096 returns the same base.
    MREMAP x19, 8192, 4096, 0, #0
    cmp x0, x19
    b.ne fail
    ldrb w1, [x19, #0]
    cmp w1, #'h'
    b.ne fail
    add x4, x19, #8192
    ldrb w1, [x4, #0]
    cmp w1, #'Y'
    b.ne fail

    // Moving grow 4096 -> 8192 returns a new base with copied data and
    // zero-filled extension.
    MREMAP x19, 4096, 8192, 1, #0
    cbz x0, fail
    mov x20, x0
    ldrb w1, [x20, #0]
    cmp w1, #'h'
    b.ne fail
    ldrb w1, [x20, #4]
    cmp w1, #'o'
    b.ne fail
    add x5, x20, #4096
    ldrb w1, [x5]
    cbnz w1, fail

    // MREMAP_FIXED moves the mapping to a freshly mapped target page.
    MMAP 8192
    cbz x0, fail
    mov x21, x0
    MREMAP x20, 8192, 4096, 3, x21
    cmp x0, x21
    b.ne fail
    ldrb w1, [x21, #0]
    cmp w1, #'h'
    b.ne fail

    // MREMAP_DONTUNMAP copies to a new mapping and keeps the old one intact.
    MREMAP x21, 4096, 4096, 5, #0
    cbz x0, fail
    mov x22, x0
    ldrb w1, [x21, #0]
    cbnz w1, fail
    ldrb w1, [x22, #0]
    cmp w1, #'h'
    b.ne fail

    // Validation errors.
    add x0, x21, #1
    mov x1, #4096
    mov x2, #4096
    mov x3, #0
    mov x4, #0
    mov x8, #216
    svc #0
    cmn x0, #22
    b.ne fail
    MREMAP x21, 0, 4096, 0, #0
    cmn x0, #22
    b.eq 3f
    cmn x0, #12
    b.ne fail
3:
    MREMAP x21, 4096, 0, 0, #0
    cmn x0, #22
    b.eq 4f
    cmn x0, #12
    b.ne fail
4:
    MREMAP x21, 4096, 4096, 8, #0
    cmn x0, #22
    b.ne fail
    MREMAP x21, 4096, 4096, 2, x22
    cmn x0, #22
    b.ne fail
    add x5, x22, #1
    MREMAP x21, 4096, 4096, 3, x5
    cmn x0, #22
    b.ne fail
    MREMAP x21, 4096, 4096, 3, #0
    cmn x0, #22
    b.eq 5f
    cmn x0, #1
    b.ne fail
5:
    MREMAP x21, 4096, 4096, 4, #0
    cmn x0, #22
    b.ne fail
    MREMAP x21, 4096, 8192, 5, #0
    cmn x0, #22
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
msg_hello: .ascii "hello"
msg_canary: .ascii "YYYY"
