// SPDX-License-Identifier: Apache-2.0
// Exercises memfd_create(279): anonymous file creation, read/write/lseek,
// ftruncate/fstat, MFD_CLOEXEC/MFD_ALLOW_SEALING and name validation.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    // memfd_create("memfd-test", 0).
    ADDR x0, name_test
    mov x1, #0
    mov x8, #279
    svc #0
    cmp x0, #3
    b.lt fail
    mov x19, x0

    // New fd is not close-on-exec.
    mov x0, x19
    mov x1, #1
    mov x2, #0
    mov x8, #25
    svc #0
    cbnz x0, fail

    // write "hello", lseek start, read back.
    mov x0, x19
    ADDR x1, msg_hello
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
    mov x0, x19
    ADDR x1, read_buf
    mov x2, #5
    mov x8, #63
    svc #0
    cmp x0, #5
    b.ne fail
    ADDR x9, read_buf
    ldr w2, [x9, #0]
    movz w3, #0x6568
    movk w3, #0x6C6C, lsl #16
    cmp w2, w3
    b.ne fail
    ldrb w2, [x9, #4]
    cmp w2, #'o'
    b.ne fail

    // SEEK_END == 5; ftruncate to 3; SEEK_END == 3.
    mov x0, x19
    mov x1, #0
    mov x2, #2
    mov x8, #62
    svc #0
    cmp x0, #5
    b.ne fail
    mov x0, x19
    mov x1, #3
    mov x8, #46
    svc #0
    cbnz x0, fail
    mov x0, x19
    mov x1, #0
    mov x2, #2
    mov x8, #62
    svc #0
    cmp x0, #3
    b.ne fail

    // fstat reports st_size == 3. Clear the buffer first.
    ADDR x9, stat_buf
    mov x2, #128
1:
    strb wzr, [x9], #1
    subs x2, x2, #1
    b.ne 1b
    mov x0, x19
    ADDR x1, stat_buf
    mov x8, #80
    svc #0
    cbnz x0, fail
    ADDR x9, stat_buf
    ldr x2, [x9, #48]
    cmp x2, #3
    b.ne fail

    // MFD_CLOEXEC sets FD_CLOEXEC.
    ADDR x0, name_cloexec
    mov x1, #1
    mov x8, #279
    svc #0
    cmp x0, #3
    b.lt fail
    mov x20, x0
    mov x0, x20
    mov x1, #1
    mov x2, #0
    mov x8, #25
    svc #0
    cmp x0, #1
    b.ne fail

    // MFD_ALLOW_SEALING is accepted.
    ADDR x0, name_seal
    mov x1, #2
    mov x8, #279
    svc #0
    cmp x0, #3
    b.lt fail

    // Empty name is accepted.
    ADDR x0, name_empty
    mov x1, #0
    mov x8, #279
    svc #0
    cmp x0, #3
    b.lt fail

    // 249-byte name succeeds; 250-byte name and bad flags fail.
    ADDR x0, name_249
    mov x1, #0
    mov x8, #279
    svc #0
    cmp x0, #3
    b.lt fail
    ADDR x0, name_250
    mov x1, #0
    mov x8, #279
    svc #0
    cmn x0, #22
    b.ne fail
    ADDR x0, name_test
    mov x1, #0x1000000
    mov x8, #279
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #0
    mov x1, #0
    mov x8, #279
    svc #0
    cmn x0, #14
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #80
    mov x8, #94
    svc #0
.data
.balign 8
name_test: .asciz "memfd-test"
name_cloexec: .asciz "memfd-cloexec"
name_seal: .asciz "memfd-seal"
name_empty: .asciz ""
name_249:
    .fill 249, 1, 0x61
    .byte 0
name_250:
    .fill 250, 1, 0x61
    .byte 0
msg_hello: .ascii "hello"
.balign 16
read_buf: .space 16
.balign 16
stat_buf: .space 128
