// SPDX-License-Identifier: Apache-2.0
// Exercises msync(227): shared file-mapping writeback, unaligned address
// EINVAL, zero-length and MS_SYNC|MS_INVALIDATE flag handling.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm

_start:
    // openat(AT_FDCWD, "msync.dat", O_RDWR|O_CREAT, 0644) -> fd 3.
    mov x0, #-100
    ADDR x1, path_file
    mov x2, #0x42
    mov x3, #0644
    mov x8, #56
    svc #0
    cmp x0, #3
    b.ne fail
    mov x19, x0

    // Write "abcdef".
    mov x0, x19
    ADDR x1, msg_data
    mov x2, #6
    mov x8, #64
    svc #0
    cmp x0, #6
    b.ne fail

    // MAP_SHARED PROT_READ|PROT_WRITE mapping of the file.
    mov x0, #0
    mov x1, #0x1000
    mov x2, #3
    mov x3, #1
    mov x4, x19
    mov x5, #0
    mov x8, #222
    svc #0
    cbz x0, fail
    tst x0, #0xfff
    b.ne fail
    mov x20, x0

    // Modify first three mapped bytes and flush with msync(MS_SYNC).
    mov w1, #88
    strb w1, [x20, #0]
    mov w1, #89
    strb w1, [x20, #1]
    mov w1, #90
    strb w1, [x20, #2]
    mov x0, x20
    mov x1, #0x1000
    mov x2, #4
    mov x8, #227
    svc #0
    cbnz x0, fail

    // Read back through the file descriptor; first three bytes are updated.
    mov x0, x19
    mov x1, #0
    mov x2, #0
    mov x8, #62
    svc #0
    cbnz x0, fail
    mov x0, x19
    ADDR x1, read_buf
    mov x2, #6
    mov x8, #63
    svc #0
    cmp x0, #6
    b.ne fail
    ADDR x9, read_buf
    ldrb w1, [x9, #0]
    cmp w1, #88
    b.ne fail
    ldrb w1, [x9, #1]
    cmp w1, #89
    b.ne fail
    ldrb w1, [x9, #2]
    cmp w1, #90
    b.ne fail
    ldrb w1, [x9, #3]
    cmp w1, #100
    b.ne fail
    ldrb w1, [x9, #5]
    cmp w1, #102
    b.ne fail

    // Unaligned address -> EINVAL.
    add x0, x20, #1
    mov x1, #0x1000
    mov x2, #4
    mov x8, #227
    svc #0
    cmn x0, #22
    b.ne fail
    // Zero length and MS_SYNC|MS_INVALIDATE are accepted.
    mov x0, x20
    mov x1, #0
    mov x2, #4
    mov x8, #227
    svc #0
    cbnz x0, fail
    mov x0, x20
    mov x1, #0x1000
    mov x2, #6
    mov x8, #227
    svc #0
    cbnz x0, fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #85
    mov x8, #94
    svc #0
.data
path_file: .asciz "msync.dat"
msg_data: .ascii "abcdef"
.balign 16
read_buf: .space 16
