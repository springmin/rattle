// SPDX-License-Identifier: Apache-2.0
// Exercises AArch64 Linux syscall decoding and initial Process runner support.
.global _start
.text
_start:
    // getpid() == 1
    mov x8, #172
    svc #0
    subs x9, x0, #1
    b.ne fail

    // brk(0x10010000) returns the requested break
    movz x3, #0x1001
    movz x4, #16
    lslv x3, x3, x4             // 0x10010000
    mov x0, x3
    mov x8, #214
    svc #0
    subs x9, x0, x3
    b.ne fail

    // anonymous mmap of 0x1234 bytes returns a non-zero page-aligned address
    mov x0, #0
    movz x1, #0x1234
    mov x2, #3                  // PROT_READ|PROT_WRITE
    mov x3, #0x22               // MAP_PRIVATE|MAP_ANONYMOUS
    mov x4, #0
    mov x5, #0
    mov x8, #222
    svc #0
    cbz x0, fail
    tst x0, #0xfff
    b.ne fail

    // close(2) and munmap/mprotect succeed in the runner
    mov x0, #2
    mov x8, #57
    svc #0
    cbnz x0, fail
    mov x0, #0x30000000
    mov x1, #0x1000
    mov x8, #226
    svc #0
    cbnz x0, fail

    // exit_group(0)
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #5
    mov x8, #94
    svc #0
