// SPDX-License-Identifier: Apache-2.0
// Exercises DC GVA (set block tags from address tag, no data change) and
// DC GZVA (zero data block and set block tags from address tag).
.global _start
.text
_start:
    sub sp, sp, #512
    mov x19, sp
    and x20, x19, #-256

    // Fill 64 bytes at x20 with all-ones and sentinel after the block.
    mov x1, #-1
    stp x1, x1, [x20, #0]
    stp x1, x1, [x20, #16]
    stp x1, x1, [x20, #32]
    stp x1, x1, [x20, #48]
    mov x2, #0x1234
    str x2, [x20, #64]

    // DC GVA with address tag 0xC: tags become 0xC, data unchanged.
    movz x1, #0x0C00, lsl #48
    orr x1, x1, x20
    dc gva, x1
    ldr x3, [x20, #0]
    mov x2, #-1
    cmp x3, x2
    b.ne fail
    ldr x3, [x20, #48]
    cmp x3, x2
    b.ne fail
    mov x1, #0xCCCC
    ldgm x2, [x20]
    cmp x2, x1
    b.ne fail

    // DC GZVA with address tag 0xF: zeros 64 bytes and tags 0xF.
    movz x1, #0x0F00, lsl #48
    orr x1, x1, x20
    dc gzva, x1
    ldr x3, [x20, #0]
    cbnz x3, fail
    ldr x3, [x20, #56]
    cbnz x3, fail
    ldr x3, [x20, #64]
    mov x2, #0x1234
    cmp x3, x2
    b.ne fail
    mov x1, #0xFFFF
    ldgm x2, [x20]
    cmp x2, x1
    b.ne fail

    mov sp, x19
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #1
    mov x8, #94
    svc #0
