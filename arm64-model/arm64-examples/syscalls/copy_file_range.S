// SPDX-License-Identifier: Apache-2.0
// Exercises copy_file_range(285): implicit/explicit offset advancement,
// destination overwrite/append, zero-length behavior and EINVAL/EBADF errors.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro COPY in, offin, out, offout, len, flags
    mov x0, \in
    mov x1, \offin
    mov x2, \out
    mov x3, \offout
    mov x4, \len
    mov x5, \flags
    mov x8, #285
    svc #0
.endm
.macro OPENRW label
    mov x0, #-100
    ADDR x1, \label
    movz x2, #0x242
    movz x3, #420
    mov x8, #56
    svc #0
.endm

_start:
    // Create in.txt with "abcde"; leave its offset at 0.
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

    // Create empty out.txt at fd 4.
    OPENRW path_out
    cmp x0, #4
    b.ne fail
    mov x20, x0

    // Implicit copy of "abc" advances both offsets to 3.
    COPY x19, #0, x20, #0, #3, #0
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

    // Explicit pointers: copy in[1..2]="bc" to out[0..1], yielding "bcc";
    // descriptors keep offsets 3/3 while pointer values advance to 3 and 2.
    ADDR x1, off_in
    ADDR x3, off_out
    COPY x19, x1, x20, x3, #2, #0
    cmp x0, #2
    b.ne fail
    ADDR x9, off_in
    ldr x1, [x9]
    cmp x1, #3
    b.ne fail
    ADDR x9, off_out
    ldr x1, [x9]
    cmp x1, #2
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

    // Implicit copy consumes remaining "de" at out offset 3 -> "bccde".
    COPY x19, #0, x20, #0, #10, #0
    cmp x0, #2
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #1
    mov x8, #62
    svc #0
    cmp x0, #5
    b.ne fail
    mov x0, x20
    mov x1, #0
    mov x2, #1
    mov x8, #62
    svc #0
    cmp x0, #5
    b.ne fail
    mov x0, x20
    mov x1, #0
    mov x2, #0
    mov x8, #62
    svc #0
    cbnz x0, fail
    mov x0, x20
    ADDR x1, buf
    mov x2, #5
    mov x8, #63
    svc #0
    cmp x0, #5
    b.ne fail
    ADDR x9, buf
    ldrb w1, [x9, #0]
    cmp w1, #98
    b.ne fail
    ldrb w1, [x9, #1]
    cmp w1, #99
    b.ne fail
    ldrb w1, [x9, #2]
    cmp w1, #99
    b.ne fail
    ldrb w1, [x9, #3]
    cmp w1, #100
    b.ne fail
    ldrb w1, [x9, #4]
    cmp w1, #101
    b.ne fail

    // Zero-length copy returns 0 and leaves offsets/content unchanged.
    COPY x19, #0, x20, #0, #0, #0
    cbnz x0, fail
    mov x0, x19
    mov x1, #0
    mov x2, #1
    mov x8, #62
    svc #0
    cmp x0, #5
    b.ne fail
    mov x0, x20
    mov x1, #0
    mov x2, #1
    mov x8, #62
    svc #0
    cmp x0, #5
    b.ne fail

    // Error paths: flags, bad fds, non-file fds, negative explicit offset.
    COPY x19, #0, x20, #0, #1, #1
    cmn x0, #22
    b.ne fail
    mov x0, #99
    mov x1, #0
    mov x2, x20
    mov x3, #0
    mov x4, #1
    mov x5, #0
    mov x8, #285
    svc #0
    cmn x0, #9
    b.ne fail
    COPY x19, #0, #99, #0, #1, #0
    cmn x0, #9
    b.ne fail
    mov x9, #0
    COPY x19, #0, x9, #0, #1, #0
    cmn x0, #22
    b.ne fail
    mov x9, #0
    COPY x9, #0, x20, #0, #1, #0
    cmn x0, #22
    b.ne fail
    ADDR x1, off_neg
    COPY x19, x1, x20, #0, #1, #0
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
path_in: .asciz "cfr_in.txt"
path_out: .asciz "cfr_out.txt"
data_abcde: .ascii "abcde"
off_in: .quad 1
off_out: .quad 0
off_neg: .quad -1
buf: .space 16
