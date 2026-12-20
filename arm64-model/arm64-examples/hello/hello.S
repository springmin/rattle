// SPDX-License-Identifier: Apache-2.0
// Minimal AArch64 Linux write/exit program for arm64-run.
.global _start
.text
_start:
    mov x0, #1          // stdout
    movz x1, #0x1000    // message address 0x401000
    movk x1, #0x40, lsl #16
    mov x2, #13         // length of "hello arm64!\n"
    mov x8, #64         // __NR_write
    svc #0
    mov x0, #7
    mov x8, #93         // __NR_exit
    svc #0
.section .data
msg:
    .ascii "hello arm64!\n"
