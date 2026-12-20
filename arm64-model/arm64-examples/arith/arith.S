// SPDX-License-Identifier: Apache-2.0
// Exercises arithmetic, logical, multiply, compare/branch and stack instructions.
.global _start
.text
_start:
    mov x0, #0
    mov x1, #1
loop:
    add x0, x0, x1          // sum = 1+2+...+10 = 55
    add x1, x1, #1
    cmp x1, #11
    b.ne loop
    mov x2, #12
    mul x3, x2, x2          // 144
    add x0, x0, x3          // 199
    eor x5, x0, x0          // 0
    add x0, x0, x5          // 199
    sub x6, x0, #199
    cbz x6, ok
    mov x0, #1
    mov x8, #93
    svc #0
ok:
    mov x0, #0
    mov x8, #93
    svc #0
