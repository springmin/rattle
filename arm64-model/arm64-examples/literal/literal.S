// SPDX-License-Identifier: Apache-2.0
// Exercises ADR/ADRP and LDR literal.
.global _start
.text
_start:
    adr x1, msg
    ldr x2, [x1]
    // "hi!\n" is 0x0a216968 in little-endian low word
    movz x3, #0x6968
    movk x3, #0x0a21, lsl #16
    cmp x2, x3
    b.ne fail
    mov x0, #1
    adr x1, msg
    mov x2, #4
    mov x8, #64
    svc #0
    mov x0, #0
    mov x8, #93
    svc #0
fail:
    mov x0, #2
    mov x8, #93
    svc #0
.section .data
msg:
    .ascii "hi!\n"
