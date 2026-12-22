// SPDX-License-Identifier: Apache-2.0
// Exercises regular-file descriptors in arm64-run: openat, read, write, lseek,
// fstatat, O_CREAT/O_CLOEXEC, shared offsets across dup/fork, and file-backed
// mmap contents/validation.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm

_start:
    // openat(AT_FDCWD, "data.txt", O_RDONLY, 0) -> fd 3.
    mov x0, #-100
    ADDR x1, data_path
    mov x2, #0
    mov x3, #0
    mov x8, #56
    svc #0
    cmp x0, #3
    b.ne fail
    mov x19, x0

    // read 3 bytes -> "abc".
    mov x0, x19
    ADDR x1, buf1
    mov x2, #3
    mov x8, #63
    svc #0
    cmp x0, #3
    b.ne fail
    ADDR x9, buf1
    ldrh w1, [x9]
    mov w2, #0x6261
    cmp w1, w2
    b.ne fail
    ldrb w1, [x9, #2]
    cmp w1, #0x63
    b.ne fail

    // lseek(fd, 1, SEEK_CUR) -> 4; read 5 returns remaining "ef" (2).
    mov x0, x19
    mov x1, #1
    mov x2, #1
    mov x8, #62
    svc #0
    cmp x0, #4
    b.ne fail
    mov x0, x19
    ADDR x1, buf2
    mov x2, #5
    mov x8, #63
    svc #0
    cmp x0, #2
    b.ne fail
    ADDR x9, buf2
    ldrh w1, [x9]
    mov w2, #0x6665
    cmp w1, w2
    b.ne fail
    mov x0, x19
    ADDR x1, buf2
    mov x2, #5
    mov x8, #63
    svc #0
    cbnz x0, fail

    // lseek SEEK_END/SEEK_CUR/SET and error cases.
    mov x0, x19
    mov x1, #0
    mov x2, #2
    mov x8, #62
    svc #0
    cmp x0, #6
    b.ne fail
    mov x0, x19
    mov x1, #-2
    mov x2, #2
    mov x8, #62
    svc #0
    cmp x0, #4
    b.ne fail
    mov x0, x19
    mov x1, #-1
    mov x2, #0
    mov x8, #62
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, x19
    mov x1, #0
    mov x2, #3
    mov x8, #62
    svc #0
    cmn x0, #22
    b.ne fail

    // fstatat path metadata for the 6-byte regular file.
    mov x0, #-100
    ADDR x1, data_path
    ADDR x2, stat_buf
    mov x3, #0
    mov x8, #79
    svc #0
    cbnz x0, fail
    ADDR x9, stat_buf
    ldr x1, [x9, #8]
    cmp x1, #1
    b.ne fail
    ldr w1, [x9, #16]
    mov w2, #0x81A4
    cmp w1, w2
    b.ne fail
    ldr w1, [x9, #20]
    cmp w1, #1
    b.ne fail
    ldr x1, [x9, #48]
    cmp x1, #6
    b.ne fail
    ldr w1, [x9, #56]
    mov w2, #4096
    cmp w1, w2
    b.ne fail
    ldr x1, [x9, #64]
    cmp x1, #1
    b.ne fail

    // Writing an O_RDONLY file descriptor -> -EBADF.
    mov x0, x19
    ADDR x1, new_data
    mov x2, #1
    mov x8, #64
    svc #0
    cmn x0, #9
    b.ne fail

    // File-backed MAP_PRIVATE mmap loads file contents and zero-fills the rest.
    mov x0, #0
    mov x1, #0x1000
    mov x2, #1
    mov x3, #2
    mov x4, x19
    mov x5, #0
    mov x8, #222
    svc #0
    cbz x0, fail
    tst x0, #0xfff
    b.ne fail
    mov x20, x0
    ldr w1, [x20]
    mov w2, #0x6261
    movk w2, #0x6463, lsl #16
    cmp w1, w2
    b.ne fail
    ldrh w1, [x20, #4]
    mov w2, #0x6665
    cmp w1, w2
    b.ne fail
    ldrb w1, [x20, #6]
    cbnz w1, fail

    // mmap validation: unaligned offset -EINVAL, bad fd -EBADF,
    // MAP_SHARED|PROT_WRITE on O_RDONLY -EACCES.
    mov x0, #0
    mov x1, #0x1000
    mov x2, #1
    mov x3, #2
    mov x4, x19
    mov x5, #1
    mov x8, #222
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #0
    mov x1, #0x1000
    mov x2, #1
    mov x3, #2
    mov x4, #99
    mov x5, #0
    mov x8, #222
    svc #0
    cmn x0, #9
    b.ne fail
    mov x0, #0
    mov x1, #0x1000
    mov x2, #3
    mov x3, #1
    mov x4, x19
    mov x5, #0
    mov x8, #222
    svc #0
    cmn x0, #13
    b.ne fail

    // Missing path -> -ENOENT; unsupported open flags -> -EINVAL.
    mov x0, #-100
    ADDR x1, missing_path
    mov x2, #0
    mov x3, #0
    mov x8, #56
    svc #0
    cmn x0, #2
    b.ne fail
    mov x0, #-100
    ADDR x1, data_path
    mov x2, #0x800
    mov x3, #0
    mov x8, #56
    svc #0
    cmn x0, #22
    b.ne fail

    // openat(O_CREAT|O_RDWR|O_CLOEXEC) creates an in-memory file; write/lseek/
    // read/fstatat use the modeled file contents.
    mov x0, #-100
    ADDR x1, new_path
    movz w2, #0x0042
    movk w2, #0x8, lsl #16
    mov x3, #0
    mov x8, #56
    svc #0
    cmp x0, #4
    b.ne fail
    mov x21, x0
    mov x0, x21
    ADDR x1, new_data
    mov x2, #2
    mov x8, #64
    svc #0
    cmp x0, #2
    b.ne fail
    mov x0, x21
    mov x8, #23
    svc #0
    cmp x0, #5
    b.ne fail
    mov x22, x0
    // lseek through the dup changes the shared open-file offset.
    mov x0, x22
    mov x1, #0
    mov x2, #0
    mov x8, #62
    svc #0
    cbnz x0, fail
    mov x0, x21
    ADDR x1, buf3
    mov x2, #2
    mov x8, #63
    svc #0
    cmp x0, #2
    b.ne fail
    ADDR x9, buf3
    ldrh w1, [x9]
    mov w2, #0x7978
    cmp w1, w2
    b.ne fail
    mov x0, #-100
    ADDR x1, new_path
    ADDR x2, stat_buf2
    mov x3, #0
    mov x8, #79
    svc #0
    cbnz x0, fail
    ADDR x9, stat_buf2
    ldr x1, [x9, #48]
    cmp x1, #2
    b.ne fail

    // fork inherits the file descriptor and shares its offset (currently 2):
    // child read returns EOF 0.
    mov x0, #17
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x8, #220
    svc #0
    cbz x0, child
    mov x23, x0
    mov x0, x23
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x8, #260
    svc #0
    cmp x0, x23
    b.ne fail

    // lseek on a pipe -> -ESPIPE.
    ADDR x0, fd_pair
    mov x1, #0
    mov x8, #59
    svc #0
    cbnz x0, fail
    ADDR x9, fd_pair
    ldr w24, [x9, #0]
    ldr w25, [x9, #4]
    mov x0, x24
    mov x1, #0
    mov x2, #0
    mov x8, #62
    svc #0
    cmn x0, #29
    b.ne fail
    mov x0, x24
    mov x8, #57
    svc #0
    cbnz x0, fail
    mov x0, x25
    mov x8, #57
    svc #0
    cbnz x0, fail
    mov x0, x19
    mov x8, #57
    svc #0
    cbnz x0, fail
    mov x0, x21
    mov x8, #57
    svc #0
    cbnz x0, fail
    mov x0, x22
    mov x8, #57
    svc #0
    cbnz x0, fail

    mov x0, #0
    mov x8, #94
    svc #0

child:
    mov x0, x21
    ADDR x1, buf3
    mov x2, #2
    mov x8, #63
    svc #0
    cbnz x0, child_fail
    mov x0, #0
    mov x8, #94
    svc #0
child_fail:
    mov x0, #77
    mov x8, #94
    svc #0
fail:
    mov x0, #66
    mov x8, #94
    svc #0

.section .data
.balign 8
data_path:
    .asciz "data.txt"
new_path:
    .asciz "new.txt"
missing_path:
    .asciz "missing.txt"
new_data:
    .ascii "xy"
.balign 8
fd_pair:
    .space 8
.balign 8
stat_buf:
    .space 128
stat_buf2:
    .space 128
buf1:
    .space 8
buf2:
    .space 8
buf3:
    .space 8
