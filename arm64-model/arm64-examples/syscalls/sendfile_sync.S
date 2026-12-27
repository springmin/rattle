// SPDX-License-Identifier: Apache-2.0
// Exercises sendfile(71), sync(81) and syncfs(267): file-to-file and
// file-to-socket copy, implicit/explicit offset advancement, access-mode and
// negative-offset validation, and syncfs descriptor checks.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro SF out, in, off, cnt
    mov x0, \out
    mov x1, \in
    mov x2, \off
    mov x3, \cnt
    mov x8, #71
    svc #0
.endm
.macro OPENRW label
    mov x0, #-100
    ADDR x1, \label
    mov x2, #0x242
    mov x3, #0644
    mov x8, #56
    svc #0
.endm

_start:
    // sync() always succeeds.
    mov x8, #81
    svc #0
    cbnz x0, fail

    // Create in.txt "abcde" and out.txt.
    OPENRW path_in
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
    mov x0, x19
    mov x1, #0
    mov x2, #0
    mov x8, #62
    svc #0
    cbnz x0, fail
    OPENRW path_out
    cbz x0, fail
    mov x20, x0

    // Optional mode-variant descriptors.
    mov x0, #-100
    ADDR x1, path_out
    mov x2, #0
    mov x3, #0
    mov x8, #56
    svc #0
    cbz x0, fail
    mov x21, x0
    mov x0, #-100
    ADDR x1, path_in
    mov x2, #1
    mov x3, #0
    mov x8, #56
    svc #0
    cbz x0, fail
    mov x22, x0

    // Implicit copy: "abc" advances input and output offsets to 3.
    SF x20, x19, #0, #3
    cmp x0, #3
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #1
    mov x8, #62
    svc #0
    cmp x0, #3
    b.ne fail
    mov x0, x20
    mov x1, #0
    mov x2, #1
    mov x8, #62
    svc #0
    cmp x0, #3
    b.ne fail

    // Explicit offset pointer: copies input bytes 1..2, updates *offset.
    ADDR x2, off_one
    SF x20, x19, x2, #2
    cmp x0, #2
    b.ne fail
    ADDR x9, off_one
    ldr x1, [x9]
    cmp x1, #3
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #1
    mov x8, #62
    svc #0
    cmp x0, #3
    b.ne fail

    // Implicit copy consumes remaining "de" from input offset 3.
    SF x20, x19, #0, #10
    cmp x0, #2
    b.ne fail
    mov x0, x20
    mov x1, #0
    mov x2, #0
    mov x8, #62
    svc #0
    cbnz x0, fail
    mov x0, x20
    ADDR x1, buf
    mov x2, #7
    mov x8, #63
    svc #0
    cmp x0, #7
    b.ne fail
    ADDR x9, buf
    ldrb w1, [x9, #0]
    cmp w1, #'a'
    b.ne fail
    ldrb w1, [x9, #1]
    cmp w1, #'b'
    b.ne fail
    ldrb w1, [x9, #2]
    cmp w1, #'c'
    b.ne fail
    ldrb w1, [x9, #3]
    cmp w1, #'b'
    b.ne fail
    ldrb w1, [x9, #4]
    cmp w1, #'c'
    b.ne fail
    ldrb w1, [x9, #5]
    cmp w1, #'d'
    b.ne fail
    ldrb w1, [x9, #6]
    cmp w1, #'e'
    b.ne fail

    // File-to-socket copy queues bytes and updates explicit offset.
    mov x0, #1
    mov x1, #1
    mov x2, #0
    ADDR x3, fd_sock
    mov x8, #199
    svc #0
    cbnz x0, fail
    ADDR x9, fd_sock
    ldr w23, [x9, #0]
    ldr w24, [x9, #4]
    ADDR x2, off_two
    SF x23, x19, x2, #2
    cmp x0, #2
    b.ne fail
    ADDR x9, off_two
    ldr x1, [x9]
    cmp x1, #4
    b.ne fail
    mov x0, x24
    ADDR x1, buf
    mov x2, #2
    mov x8, #63
    svc #0
    cmp x0, #2
    b.ne fail
    ADDR x9, buf
    ldrb w1, [x9]
    cmp w1, #'c'
    b.ne fail
    ldrb w1, [x9, #1]
    cmp w1, #'d'
    b.ne fail

    // Validation: negative offset EINVAL, read-only out / write-only in EBADF.
    ADDR x2, off_neg
    SF x20, x19, x2, #1
    cmn x0, #22
    b.ne fail
    SF x21, x19, #0, #1
    cmn x0, #9
    b.ne fail
    SF x20, x22, #0, #1
    cmn x0, #9
    b.ne fail
    SF x20, x19, #0, #0
    cbnz x0, fail

    // syncfs validates descriptor presence.
    mov x0, x20
    mov x8, #267
    svc #0
    cbnz x0, fail
    mov x0, #99
    mov x8, #267
    svc #0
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
path_in: .asciz "in.txt"
path_out: .asciz "out.txt"
data_abcde: .ascii "abcde"
off_one: .quad 1
off_two: .quad 2
off_neg: .quad -1
.balign 8
fd_sock: .space 8
buf: .space 16
