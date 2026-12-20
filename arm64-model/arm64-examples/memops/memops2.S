// SPDX-License-Identifier: Apache-2.0
// Exercises CLS/W bit ops, LDURSB/LDURSH/LDURSW/STURB/STURH and LDP/STP W forms.
.global _start
.text
_start:
    sub sp, sp, #64
    mov x12, sp

    // W bit ops
    mov w1, #1
    clz w2, w1
    cmp w2, #31
    b.ne fail
    cls w2, w1
    cmp w2, #30
    b.ne fail
    rbit w2, w1
    movz w3, #0x8000
    lsl w3, w3, #16
    cmp w2, w3
    b.ne fail
    movz w1, #0x5678
    movk w1, #0x1234, lsl #16
    rev w2, w1
    movz w3, #0x3412
    movk w3, #0x7856, lsl #16
    cmp w2, w3
    b.ne fail
    rev16 w2, w1
    movz w3, #0x7856
    movk w3, #0x3412, lsl #16
    cmp w2, w3
    b.ne fail
    mov x1, #1
    cls x2, x1
    mov x3, #62
    cmp x2, x3
    b.ne fail

    // Signed unscaled loads and narrow stores
    movz x2, #0x80FF
    movk x2, #0x8000, lsl #16   // x2 = 0x800080FF
    str x2, [sp, #16]
    add x1, sp, #20
    ldursb x3, [x1, #-4]        // byte 0xFF -> -1
    cmn x3, #1
    b.ne fail
    ldursb x4, [x1, #-3]        // byte 0x80 -> -128
    mov x5, #-128
    cmp x4, x5
    b.ne fail
    ldursh x5, [x1, #-4]        // halfword 0x80FF -> 0xFFFFFFFFFFFF80FF
    movz x6, #0x80FF
    movk x6, #0xFFFF, lsl #16
    movk x6, #0xFFFF, lsl #32
    movk x6, #0xFFFF, lsl #48
    cmp x5, x6
    b.ne fail
    ldursw x6, [x1, #-4]        // word 0x800080FF -> sign extended
    movz x7, #0x80FF
    movk x7, #0x8000, lsl #16
    movk x7, #0xFFFF, lsl #32
    movk x7, #0xFFFF, lsl #48
    cmp x6, x7
    b.ne fail
    mov w7, #0xAB
    sturb w7, [x1, #-2]         // sp+18
    movz w8, #0x1234
    sturh w8, [x1, #-4]         // sp+16
    ldrb w9, [sp, #16]
    cmp w9, #0x34
    b.ne fail
    ldrb w9, [sp, #17]
    cmp w9, #0x12
    b.ne fail
    ldrb w9, [sp, #18]
    cmp w9, #0xAB
    b.ne fail

    // LDP/STP W offset
    movz w0, #0x1111
    movk w0, #0x2222, lsl #16
    movz w1, #0x3333
    movk w1, #0x4444, lsl #16
    stp w0, w1, [sp, #0]
    ldp w2, w3, [sp, #0]
    cmp w2, w0
    b.ne fail
    cmp w3, w1
    b.ne fail
    // LDP/STP W pre-index with negative immediate
    add x4, sp, #16
    stp w0, w1, [x4, #-8]!      // addr = sp+8, x4 becomes sp+8
    sub x5, x12, x4
    cmn x5, #8
    b.ne fail
    ldp w6, w7, [x4, #-8]!      // addr = sp, x4 becomes sp
    cmp w6, w0
    b.ne fail
    cmp w7, w1
    b.ne fail
    cmp x4, x12
    b.ne fail
    // LDP/STP W post-index
    mov x4, sp
    ldp w8, w9, [x4], #8        // loads sp[0], sp[4], x4 becomes sp+8
    cmp w8, w0
    b.ne fail
    cmp w9, w1
    b.ne fail
    sub x5, x4, x12
    cmp x5, #8
    b.ne fail
    stp w9, w8, [x4], #-8       // store at sp+8, x4 returns to sp
    ldp w10, w11, [sp, #8]
    cmp w10, w1
    b.ne fail
    cmp w11, w0
    b.ne fail
    cmp x4, x12
    b.ne fail

    add sp, sp, #64
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #32
    mov x8, #94
    svc #0
