// SPDX-License-Identifier: Apache-2.0
// Exercises scalar FP (D registers) and 16-byte vector integer operations.
.global _start
.text
_start:
    mov x0, #2
    scvtf d0, x0              // 2.0
    mov x0, #3
    scvtf d1, x0              // 3.0
    fmul d2, d0, d1           // 6.0
    fadd d3, d0, d1           // 5.0
    fsub d4, d3, d0           // 3.0
    fdiv d5, d2, d1           // 2.0
    fcmp d5, d0
    b.ne fail
    fcvtzu x1, d5
    subs x2, x1, #2
    b.ne fail
    fcvtzs x3, d5
    subs x4, x3, #2
    b.ne fail
    fmov d6, d5
    fcmp d6, d0
    b.ne fail

    // build vector values via FMOV D<->X and test 16-byte vector ops
    movz x0, #0x0708
    movk x0, #0x0506, lsl #16
    movk x0, #0x0304, lsl #32
    movk x0, #0x0102, lsl #48 // x0 = 0x0102030405060708
    movz x1, #0x01ff
    movk x1, #0x0101, lsl #16
    movk x1, #0x0101, lsl #32
    movk x1, #0x0101, lsl #48 // x1 = 0x01010101010101ff
    fmov d0, x0
    fmov d1, x1

    add v2.16b, v0.16b, v1.16b
    fmov x2, d2
    movz x3, #0x0807
    movk x3, #0x0607, lsl #16
    movk x3, #0x0405, lsl #32
    movk x3, #0x0203, lsl #48 // 0x0203040506070807
    cmp x2, x3
    b.ne fail

    eor v3.16b, v0.16b, v1.16b
    fmov x4, d3
    movz x5, #0x06f7
    movk x5, #0x0407, lsl #16
    movk x5, #0x0205, lsl #32
    movk x5, #0x0003, lsl #48 // 0x00030205040706f7
    cmp x4, x5
    b.ne fail

    orr v4.16b, v0.16b, v1.16b
    fmov x6, d4
    movz x7, #0x07ff
    movk x7, #0x0507, lsl #16
    movk x7, #0x0305, lsl #32
    movk x7, #0x0103, lsl #48 // 0x01030305050707ff
    cmp x6, x7
    b.ne fail

    mov x0, #0
    mov x8, #93
    svc #0
fail:
    mov x0, #6
    mov x8, #93
    svc #0
