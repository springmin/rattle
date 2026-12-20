// SPDX-License-Identifier: Apache-2.0
// DC ZVA clears the 64-byte block containing Xt and preserves adjacent bytes.
.global _start
.text
_start:
    sub sp, sp, #1024
    add x0, sp, #63
    lsr x0, x0, #6
    lsl x0, x0, #6
    // Fill five 64-byte blocks with 0xAA.
    mov x3, #0
    mov w4, #0xAA
fill_loop:
    strb w4, [x0, x3]
    add x3, x3, #1
    cmp x3, #320
    b.lo fill_loop
    // Aligned DC ZVA on block 1 at x0 + 64.
    mov w4, #0x55
    strb w4, [x0, #63]
    strb w4, [x0, #128]
    add x1, x0, #64
    dc zva, x1
    mov x3, #0
check_aligned:
    ldrb w5, [x1, x3]
    cbnz w5, fail
    add x3, x3, #1
    cmp x3, #64
    b.lo check_aligned
    ldrb w5, [x0, #63]
    cmp w5, #0x55
    b.ne fail
    ldrb w5, [x0, #128]
    cmp w5, #0x55
    b.ne fail
    ldrb w5, [x0, #0]
    cmp w5, #0xAA
    b.ne fail
    ldrb w5, [x0, #192]
    cmp w5, #0xAA
    b.ne fail
    // Unaligned address inside block 3 at x0 + 192 still clears that block.
    mov w4, #0x55
    strb w4, [x0, #191]
    strb w4, [x0, #256]
    add x6, x0, #209
    dc zva, x6
    add x2, x0, #192
    mov x3, #0
check_unaligned:
    ldrb w5, [x2, x3]
    cbnz w5, fail
    add x3, x3, #1
    cmp x3, #64
    b.lo check_unaligned
    ldrb w5, [x0, #191]
    cmp w5, #0x55
    b.ne fail
    ldrb w5, [x0, #256]
    cmp w5, #0x55
    b.ne fail
    add sp, sp, #1024
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #70
    mov x8, #94
    svc #0
