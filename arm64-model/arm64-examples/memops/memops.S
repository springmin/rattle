// SPDX-License-Identifier: Apache-2.0
// Exercises scalar post-index, pre-index and register-offset load/store forms.
.global _start
.text
_start:
    sub sp, sp, #64
    movz x0, #0x1234
    movk x0, #0x5678, lsl #16
    movk x0, #0x9abc, lsl #32
    movk x0, #0xdef0, lsl #48
    str x0, [sp, #0]
    ldr x1, [sp, #0]
    cmp x1, x0
    b.ne fail

    // 64-bit post-index load and base update
    mov x2, sp
    ldr x3, [x2], #8
    add x4, sp, #8
    cmp x2, x4
    b.ne fail
    cmp x3, x0
    b.ne fail

    // 64-bit pre-index store and base update
    mov x5, sp
    str x0, [x5, #16]!
    add x6, sp, #16
    cmp x5, x6
    b.ne fail
    ldr x7, [sp, #16]
    cmp x7, x0
    b.ne fail

    // 32-bit post-index store and base update
    movz x0, #0xabcd
    mov x8, sp
    add x8, x8, #24
    str w0, [x8], #4
    mov x9, sp
    add x9, x9, #24
    ldr w1, [x9, #0]
    cmp w1, w0
    b.ne fail
    add x10, sp, #28
    cmp x8, x10
    b.ne fail

    // Register-offset load/store
    movz x0, #0x5678
    movk x0, #0x1234, lsl #16
    movk x0, #0x7788, lsl #32
    movk x0, #0x5566, lsl #48
    mov x9, sp
    mov x10, #24
    str x0, [x9, x10]
    ldr x11, [x9, x10]
    cmp x11, x0
    b.ne fail

    add sp, sp, #64
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #16
    mov x8, #94
    svc #0
