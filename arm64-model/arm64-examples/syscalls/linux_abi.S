// SPDX-License-Identifier: Apache-2.0
// Exercises Linux ABI extras in arm64-run: getgid/getegid, set_tid_address
// with thread-exit clear_child_tid, deterministic getrandom, writev and readv.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    // getgid() == 0 and getegid() == 0.
    mov x8, #176
    svc #0
    cbnz x0, fail
    mov x8, #177
    svc #0
    cbnz x0, fail

    // Main-thread set_tid_address returns its tid (1).
    ADDR x0, main_clear
    mov x8, #96
    svc #0
    cmp x0, #1
    b.ne fail

    // Create a CLONE_THREAD worker (CLONE_VM|FS|FILES|SIGHAND|THREAD = 0x10F00).
    ADDR x1, child_stack
    add x1, x1, #4096
    movz x0, #0x0F00
    movk x0, #0x1, lsl #16
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x8, #220
    svc #0
    cbz x0, child_start
    mov x19, x0

    // Wait until the worker has called set_tid_address and published seen_tid.
wait_seen:
    ADDR x9, seen_tid
    ldr w1, [x9]
    cbz w1, wait_seen
    cmp w1, w19
    b.ne fail
    ADDR x9, child_settid_ret
    ldr w1, [x9]
    cmp w1, w19
    b.ne fail

    // The worker exits via SYS_exit; the runner clears cleared_word to 0.
wait_cleared:
    ADDR x10, cleared_word
    ldr w2, [x10]
    cbnz w2, wait_cleared

    // getrandom(buf, 8, 0) fills the deterministic byte stream.
    ADDR x0, rnd_buf
    mov x1, #8
    mov x2, #0
    mov x8, #278
    svc #0
    cmp x0, #8
    b.ne fail
    ADDR x9, rnd_buf
    ldrb w1, [x9]
    cmp w1, #0x5A
    b.ne fail
    ldrb w1, [x9, #1]
    cmp w1, #0xA3
    b.ne fail
    ldrb w1, [x9, #2]
    cmp w1, #0xEC
    b.ne fail
    // Unknown getrandom flags -> -EINVAL.
    ADDR x0, rnd_buf
    mov x1, #8
    mov x2, #8
    mov x8, #278
    svc #0
    cmn x0, #22
    b.ne fail

    // writev(stdout, out_iov, 2) writes "hello " + "linuxv\n" = 13 bytes.
    mov x0, #1
    ADDR x1, out_iov
    mov x2, #2
    mov x8, #66
    svc #0
    cmp x0, #13
    b.ne fail

    // readv(stdin, in_iov, 2) scatters "abcdefgh" into two 4-byte buffers.
    mov x0, #0
    ADDR x1, in_iov
    mov x2, #2
    mov x8, #65
    svc #0
    cmp x0, #8
    b.ne fail
    ADDR x9, in_buf1
    ldr w1, [x9]
    movz w2, #0x6261
    movk w2, #0x6463, lsl #16
    cmp w1, w2
    b.ne fail
    ADDR x9, in_buf2
    ldr w1, [x9]
    movz w2, #0x6665
    movk w2, #0x6867, lsl #16
    cmp w1, w2
    b.ne fail
    // iovcnt > IOV_MAX -> -EINVAL.
    mov x0, #0
    ADDR x1, in_iov
    mov x2, #1025
    mov x8, #65
    svc #0
    cmn x0, #22
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0

child_start:
    ADDR x0, cleared_word
    mov x8, #96
    svc #0
    ADDR x9, child_settid_ret
    str w0, [x9]
    mov x8, #178
    svc #0
    ADDR x9, cleared_word
    str w0, [x9]
    ADDR x9, seen_tid
    str w0, [x9]
    mov x0, #0
    mov x8, #93
    svc #0
fail:
    mov x0, #45
    mov x8, #94
    svc #0

.section .data
.balign 8
out_iov:
    .quad out_s1
    .quad 6
    .quad out_s2
    .quad 7
out_s1:
    .ascii "hello "
out_s2:
    .ascii "linuxv\n"
.balign 16
in_iov:
    .quad in_buf1
    .quad 4
    .quad in_buf2
    .quad 4
in_buf1:
    .space 4
in_buf2:
    .space 4
.balign 8
main_clear:
    .word 0
child_settid_ret:
    .word 0
seen_tid:
    .word 0
cleared_word:
    .word 0
rnd_buf:
    .space 8
.balign 16
child_stack:
    .space 4096
