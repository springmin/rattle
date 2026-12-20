// SPDX-License-Identifier: Apache-2.0
// Exercises FABS/FNEG/FSQRT/FMAX/FMIN/FMADD/FMSUB, BIC/ORN/EON/BICS and vector SUB/AND/BIC.
.global _start
.text
_start:
    mov x0, #2
    scvtf d0, x0              // 2.0
    mov x0, #3
    scvtf d1, x0              // 3.0
    fneg d2, d0               // -2.0
    fabs d3, d2               // 2.0
    fcmp d3, d0
    b.ne fail
    mov x0, #4
    scvtf d4, x0              // 4.0
    fsqrt d5, d4              // 2.0
    fcmp d5, d0
    b.ne fail
    fmax d6, d0, d1           // 3.0
    fmin d7, d0, d1           // 2.0
    fcmp d6, d1
    b.ne fail
    fcmp d7, d0
    b.ne fail
    mov x0, #1
    scvtf d8, x0              // 1.0
    fmadd d9, d0, d1, d8      // 1 + 2*3 = 7
    fcvtzs x1, d9
    subs x2, x1, #7
    b.ne fail
    fmsub d10, d0, d1, d8     // 1 - 2*3 = -5
    fcvtzs x1, d10
    add x1, x1, #5
    cbnz x1, fail

    // logical register BIC/ORN/EON/BICS
    movz x0, #0x0f0f
    movz x1, #0x00ff
    bic x2, x0, x1            // 0x0f00
    movz x3, #0x0f00
    subs x4, x2, x3
    b.ne fail
    bics x5, x0, x1           // result 0x0f00, Z=0
    b.eq fail
    bics x5, x1, x1           // result 0, Z=1
    b.ne fail
    orn x2, x0, x1            // 0xffffffffffffff0f
    movn x3, #0xf0
    subs x4, x2, x3
    b.ne fail
    eon x2, x0, x1            // 0xfffffffffffff00f
    movn x3, #0x0ff0
    subs x4, x2, x3
    b.ne fail

    // vector SUB/AND/BIC, 16 bytes
    movz x0, #0x0708
    movk x0, #0x0506, lsl #16
    movk x0, #0x0304, lsl #32
    movk x0, #0x0102, lsl #48 // 0x0102030405060708
    movz x1, #0x01ff
    movk x1, #0x0101, lsl #16
    movk x1, #0x0101, lsl #32
    movk x1, #0x0101, lsl #48 // 0x01010101010101ff
    fmov d0, x0
    fmov d1, x1

    sub v2.16b, v0.16b, v1.16b
    fmov x2, d2
    movz x3, #0x0609
    movk x3, #0x0405, lsl #16
    movk x3, #0x0203, lsl #32
    movk x3, #0x0001, lsl #48 // 0x0001020304050609
    cmp x2, x3
    b.ne fail

    and v3.16b, v0.16b, v1.16b
    fmov x2, d3
    movz x3, #0x0108
    movk x3, #0x0100, lsl #16
    movk x3, #0x0100, lsl #32
    movk x3, #0x0100, lsl #48 // 0x0100010001000108
    cmp x2, x3
    b.ne fail

    bic v4.16b, v0.16b, v1.16b
    fmov x2, d4
    movz x3, #0x0600
    movk x3, #0x0406, lsl #16
    movk x3, #0x0204, lsl #32
    movk x3, #0x0002, lsl #48 // 0x0002020404060600
    cmp x2, x3
    b.ne fail

    mov x0, #0
    mov x8, #93
    svc #0
fail:
    mov x0, #9
    mov x8, #93
    svc #0
