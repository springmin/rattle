// SPDX-License-Identifier: Apache-2.0
// Exercises LDRA/LDRAB signed-offset load, negative offset and writeback
// (model runner uses disabled PAuth keys so authentication is identity).
.global _start
.text
_start:
    sub sp, sp, #128
    mov x20, sp
    mov x1, #0x1111
    movk x1, #0x2222, lsl #16
    movk x1, #0x3333, lsl #32
    movk x1, #0x4444, lsl #48
    str x1, [x20, #16]
    mov x1, #0x5555
    movk x1, #0x6666, lsl #16
    movk x1, #0x7777, lsl #32
    movk x1, #0x8888, lsl #48
    str x1, [x20, #32]

    // LDRAA positive offset, no writeback.
    ldraa x0, [x20, #16]
    mov x1, #0x1111
    movk x1, #0x2222, lsl #16
    movk x1, #0x3333, lsl #32
    movk x1, #0x4444, lsl #48
    cmp x0, x1
    b.ne fail

    // LDRAB positive offset.
    ldrab x2, [x20, #32]
    mov x1, #0x5555
    movk x1, #0x6666, lsl #16
    movk x1, #0x7777, lsl #32
    movk x1, #0x8888, lsl #48
    cmp x2, x1
    b.ne fail

    // LDRAA pre-index writeback: x21 becomes x20+16, load from x20+16.
    mov x21, x20
    ldraa x0, [x21, #16]!
    add x3, x20, #16
    cmp x21, x3
    b.ne fail
    cmp x0, x1
    b.eq fail
    mov x1, #0x1111
    movk x1, #0x2222, lsl #16
    movk x1, #0x3333, lsl #32
    movk x1, #0x4444, lsl #48
    cmp x0, x1
    b.ne fail

    // LDRAB negative offset with writeback: base x20+32 -> x20+16.
    add x21, x20, #32
    ldrab x2, [x21, #-16]!
    cmp x21, x3
    b.ne fail
    cmp x2, x1
    b.ne fail

    add sp, sp, #128
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #1
    mov x8, #94
    svc #0
