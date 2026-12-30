// SPDX-License-Identifier: Apache-2.0
// Exercises LD1/ST1 single-structure lane B/H/S/D with no-offset,
// immediate post-index and register post-index forms.
.global _start
.text
_start:
    sub sp, sp, #256
    mov x20, sp
    add x21, sp, #128
    add x25, sp, #160

    // Fixtures: byte 0xAA at +0, half 0x1234 at +4, word 0xA1B2C3D4 at +8,
    // double 0x0123456789ABCDEF at +16.
    mov w1, #0xAA
    strb w1, [x20, #0]
    mov w1, #0x1234
    strh w1, [x20, #4]
    mov w1, #0xC3D4
    movk w1, #0xA1B2, lsl #16
    str w1, [x20, #8]
    mov x1, #0xCDEF
    movk x1, #0x89AB, lsl #16
    movk x1, #0x4567, lsl #32
    movk x1, #0x0123, lsl #48
    str x1, [x20, #16]

    // B lane3 no-offset load: low word becomes 0xAA000000.
    movi v0.16b, #0
    ld1 {v0.b}[3], [x20]
    str q0, [x21]
    ldr w2, [x21]
    movz w1, #0xAA00, lsl #16
    cmp w2, w1
    b.ne fail

    // B lane15 immediate post-index #1: high qword 0xAA00000000000000, x22=sp+1.
    movi v0.16b, #0
    mov x22, x20
    ld1 {v0.b}[15], [x22], #1
    add x3, x20, #1
    cmp x22, x3
    b.ne fail
    str q0, [x21]
    ldr x2, [x21, #8]
    mov x1, #0xAA
    lsl x1, x1, #56
    cmp x2, x1
    b.ne fail

    // B lane3 register post-index x24=6.
    movi v0.16b, #0
    mov x22, x20
    mov x24, #6
    ld1 {v0.b}[3], [x22], x24
    add x3, x20, #6
    cmp x22, x3
    b.ne fail
    str q0, [x21]
    ldr w2, [x21]
    movz w1, #0xAA00, lsl #16
    cmp w2, w1
    b.ne fail

    // H lane5 no-offset load from sp+4: high qword bits 16..31 = 0x1234.
    movi v0.16b, #0
    add x23, x20, #4
    ld1 {v0.h}[5], [x23]
    str q0, [x21]
    ldr x2, [x21, #8]
    movz x1, #0x1234, lsl #16
    cmp x2, x1
    b.ne fail

    // H lane5 immediate post-index #2.
    movi v0.16b, #0
    mov x22, x23
    ld1 {v0.h}[5], [x22], #2
    add x3, x20, #6
    cmp x22, x3
    b.ne fail
    str q0, [x21]
    ldr x2, [x21, #8]
    movz x1, #0x1234, lsl #16
    cmp x2, x1
    b.ne fail

    // S lane2 no-offset from sp+8: high qword low word = 0xA1B2C3D4.
    movi v0.16b, #0
    add x23, x20, #8
    ld1 {v0.s}[2], [x23]
    str q0, [x21]
    ldr w2, [x21, #8]
    mov w1, #0xC3D4
    movk w1, #0xA1B2, lsl #16
    cmp w2, w1
    b.ne fail

    // S lane2 immediate post-index #4.
    movi v0.16b, #0
    mov x22, x23
    ld1 {v0.s}[2], [x22], #4
    add x3, x20, #12
    cmp x22, x3
    b.ne fail

    // D lane1 no-offset from sp+16: high qword = 0x0123456789ABCDEF.
    movi v0.16b, #0
    add x23, x20, #16
    ld1 {v0.d}[1], [x23]
    str q0, [x21]
    ldr x2, [x21, #8]
    mov x1, #0xCDEF
    movk x1, #0x89AB, lsl #16
    movk x1, #0x4567, lsl #32
    movk x1, #0x0123, lsl #48
    cmp x2, x1
    b.ne fail

    // D lane1 immediate post-index #8 and register post-index x24=5.
    movi v0.16b, #0
    mov x22, x23
    ld1 {v0.d}[1], [x22], #8
    add x3, x20, #24
    cmp x22, x3
    b.ne fail
    mov x22, x23
    mov x24, #5
    ld1 {v0.d}[1], [x22], x24
    add x3, x20, #21
    cmp x22, x3
    b.ne fail

    // ST1 B lane3 no-offset / immediate / register post-index.
    movi v0.16b, #0
    ld1 {v0.b}[3], [x20]
    st1 {v0.b}[3], [x25]
    ldrb w2, [x25]
    mov w1, #0xAA
    cmp w2, w1
    b.ne fail
    mov x22, x25
    st1 {v0.b}[3], [x22], #1
    add x3, x25, #1
    cmp x22, x3
    b.ne fail
    ldrb w2, [x25]
    cmp w2, w1
    b.ne fail
    mov x22, x25
    mov x24, #3
    st1 {v0.b}[3], [x22], x24
    add x3, x25, #3
    cmp x22, x3
    b.ne fail

    // ST1 H lane5.
    add x23, x20, #4
    movi v0.16b, #0
    ld1 {v0.h}[5], [x23]
    st1 {v0.h}[5], [x25]
    ldrh w2, [x25]
    mov w1, #0x1234
    cmp w2, w1
    b.ne fail

    // ST1 S lane2 immediate post-index #4.
    add x23, x20, #8
    movi v0.16b, #0
    ld1 {v0.s}[2], [x23]
    mov x22, x25
    st1 {v0.s}[2], [x22], #4
    add x3, x25, #4
    cmp x22, x3
    b.ne fail
    ldr w2, [x25]
    mov w1, #0xC3D4
    movk w1, #0xA1B2, lsl #16
    cmp w2, w1
    b.ne fail

    // ST1 D lane1 register post-index x24=8.
    add x23, x20, #16
    movi v0.16b, #0
    ld1 {v0.d}[1], [x23]
    mov x22, x25
    mov x24, #8
    st1 {v0.d}[1], [x22], x24
    add x3, x25, #8
    cmp x22, x3
    b.ne fail
    ldr x2, [x25]
    mov x1, #0xCDEF
    movk x1, #0x89AB, lsl #16
    movk x1, #0x4567, lsl #32
    movk x1, #0x0123, lsl #48
    cmp x2, x1
    b.ne fail

    add sp, sp, #256
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #1
    mov x8, #94
    svc #0
