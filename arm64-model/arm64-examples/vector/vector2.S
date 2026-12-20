// SPDX-License-Identifier: Apache-2.0
// Exercises 8B/4S/2D vector add/sub/mul, DUP, and LDR/STR D/S.
.global _start
.text
_start:
    sub sp, sp, #32
    // 4S lanes [1,2] + [3,4] = [4,6]
    movz x0, #1
    mov x1, #3
    mov x2, #2
    mov x3, #4
    lsl x2, x2, #32
    lsl x3, x3, #32
    orr x0, x0, x2
    orr x1, x1, x3
    fmov d0, x0
    fmov d1, x1
    add v2.4s, v0.4s, v1.4s
    fmov x4, d2
    movz x5, #4
    mov x6, #6
    lsl x6, x6, #32
    orr x5, x5, x6
    cmp x4, x5
    b.ne fail

    sub v3.4s, v1.4s, v0.4s
    fmov x4, d3
    movz x5, #2
    mov x6, #2
    lsl x6, x6, #32
    orr x5, x5, x6
    cmp x4, x5
    b.ne fail

    mul v4.4s, v0.4s, v1.4s
    fmov x4, d4
    movz x5, #3
    mov x6, #8
    lsl x6, x6, #32
    orr x5, x5, x6
    cmp x4, x5
    b.ne fail

    // DUP 4S from W0 = 0x12345678
    movz x0, #0x5678
    movk x0, #0x1234, lsl #16
    dup v5.4s, w0
    fmov x4, d5
    movz x5, #0x5678
    movk x5, #0x1234, lsl #16
    movk x5, #0x5678, lsl #32
    movk x5, #0x1234, lsl #48
    cmp x4, x5
    b.ne fail

    // DUP 16B from W0 low byte 0x78
    dup v6.16b, w0
    fmov x4, d6
    movz x5, #0x7878
    movk x5, #0x7878, lsl #16
    movk x5, #0x7878, lsl #32
    movk x5, #0x7878, lsl #48
    cmp x4, x5
    b.ne fail

    // 8B add: bytes 08..01 + ff..01 => 07 08 07 06 05 04 03 02
    movz x0, #0x0708
    movk x0, #0x0506, lsl #16
    movk x0, #0x0304, lsl #32
    movk x0, #0x0102, lsl #48
    movz x1, #0x01ff
    movk x1, #0x0101, lsl #16
    movk x1, #0x0101, lsl #32
    movk x1, #0x0101, lsl #48
    fmov d0, x0
    fmov d1, x1
    add v7.8b, v0.8b, v1.8b
    fmov x4, d7
    movz x5, #0x0807
    movk x5, #0x0607, lsl #16
    movk x5, #0x0405, lsl #32
    movk x5, #0x0203, lsl #48
    cmp x4, x5
    b.ne fail

    // 2D add high/low halves
    movz x0, #0x7788
    movk x0, #0x5566, lsl #16
    movk x0, #0x3344, lsl #32
    movk x0, #0x1122, lsl #48
    movz x1, #0x0101
    movk x1, #0x0101, lsl #16
    movk x1, #0x0101, lsl #32
    movk x1, #0x0101, lsl #48
    fmov d0, x0
    fmov d1, x1
    add v8.2d, v0.2d, v1.2d
    fmov x4, d8
    adds x5, x0, x1
    cmp x4, x5
    b.ne fail

    // LDR/STR D and S
    fmov d0, x0
    str d0, [sp, #0]
    ldr d1, [sp, #0]
    fmov x4, d1
    cmp x4, x0
    b.ne fail

    movz x0, #0x5678
    movk x0, #0x1234, lsl #16
    fmov d0, x0
    str s0, [sp, #8]
    ldr s1, [sp, #8]
    fmov x4, d1
    cmp x4, x0
    b.ne fail

    add sp, sp, #32
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #13
    mov x8, #94
    svc #0
