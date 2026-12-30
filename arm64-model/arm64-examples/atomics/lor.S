// SPDX-License-Identifier: Apache-2.0
// FEAT_LOR LDLAR/STLLR limited-ordering loads/stores for B/H/W/X.
.global _start
.text
_start:
    sub sp, sp, #256
    add x20, sp, #64
    and x20, x20, #-64
    mov x9, #0x1234
    movk x9, #0x5678, lsl #16
    movk x9, #0x9ABC, lsl #32
    movk x9, #0xDEF0, lsl #48
    str x9, [x20]
    mov x16, x20
    add x14, sp, #128
    mov x17, x14

    ldlar x1, [x20]
    cmp x1, x9
    b.ne fail
    ldlar w2, [x20]
    movz x10, #0x1234
    movk x10, #0x5678, lsl #16
    cmp x2, x10
    b.ne fail
    ldlarh w3, [x20]
    movz x13, #0x1234
    cmp w3, w13
    b.ne fail
    ldlarb w4, [x20]
    movz x13, #0x34
    cmp w4, w13
    b.ne fail
    cmp x20, x16
    b.ne fail

    // STLLR X/W/H/B store the selected width and preserve base.
    stllr x9, [x14]
    ldr x2, [x14]
    cmp x2, x9
    b.ne fail
    movn x3, #0
    stllr w3, [x14]
    ldr w2, [x14]
    cmp w2, w3
    b.ne fail
    movz x4, #0xABCD
    stllrh w4, [x14]
    ldrh w5, [x14]
    cmp w5, w4
    b.ne fail
    movz x6, #0x5A
    stllrb w6, [x14]
    ldrb w7, [x14]
    cmp w7, w6
    b.ne fail
    cmp x14, x17
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #1
    mov x8, #94
    svc #0
