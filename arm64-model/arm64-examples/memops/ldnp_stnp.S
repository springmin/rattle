// SPDX-License-Identifier: Apache-2.0
// Integer LDNP/STNP no-allocate pair loads/stores for W and X:
// scaled signed imm7 offsets, no base writeback, SP base support.
.global _start
.text
_start:
    sub sp, sp, #128
    mov x19, sp

    // 32-bit STNP/LDNP with positive offset, no base writeback.
    add x3, sp, #16
    mov w1, #0x1111
    mov w2, #0x2222
    stnp w1, w2, [x3, #8]
    ldr w8, [x3, #8]
    cmp w8, w1
    b.ne fail
    ldr w8, [x3, #12]
    cmp w8, w2
    b.ne fail
    movn x4, #0
    movn x5, #0
    ldnp w4, w5, [x3, #8]
    cmp w4, w1
    b.ne fail
    cmp w5, w2
    b.ne fail
    // W loads zero-extend into X registers.
    movz x9, #0x1111
    cmp x4, x9
    b.ne fail
    add x9, sp, #16
    cmp x3, x9
    b.ne fail

    // 64-bit STNP/LDNP with negative offset and SP base.
    movz x6, #0x1234
    movk x6, #0x5678, lsl #16
    movz x7, #0x9ABC
    movk x7, #0xDEF0, lsl #16
    stnp x6, x7, [sp, #16]
    ldnp x8, x9, [sp, #16]
    cmp x8, x6
    b.ne fail
    cmp x9, x7
    b.ne fail
    add x10, sp, #40
    stnp x6, x7, [x10]
    ldnp x11, x12, [x10]
    cmp x11, x6
    b.ne fail
    cmp x12, x7
    b.ne fail

    // Negative imm7 offset: base 16 above the pair.
    add x13, sp, #32
    stnp x6, x7, [x13, #-16]
    add x14, sp, #16
    ldnp x15, x16, [x14, #0]
    cmp x15, x6
    b.ne fail
    cmp x16, x7
    b.ne fail

    mov sp, x19
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #1
    mov x8, #94
    svc #0
