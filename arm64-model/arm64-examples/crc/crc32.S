// SPDX-License-Identifier: Apache-2.0
// Exercises AArch64 CRC32/CRC32C B/H/W/X instructions and multibyte chaining.
.global _start
.text
_start:
    // CRC32B: Wn=0, byte 'a' -> 0x3AB551CE
    mov w1, #0
    mov w2, #0x61
    crc32b w0, w1, w2
    movz x3, #0x51ce
    movk x3, #0x3ab5, lsl #16
    cmp x0, x3
    b.ne fail

    // CRC32B with nonzero seed: 0x12345678 / 'a' -> 0x64799C96
    movz w1, #0x5678
    movk w1, #0x1234, lsl #16
    mov w2, #0x61
    crc32b w0, w1, w2
    movz x3, #0x9c96
    movk x3, #0x6479, lsl #16
    cmp x0, x3
    b.ne fail

    // CRC32H: low 16 bits 0x1234 -> 0x489382BF
    mov w1, #0
    movz w2, #0x1234
    crc32h w0, w1, w2
    movz x3, #0x82bf
    movk x3, #0x4893, lsl #16
    cmp x0, x3
    b.ne fail

    // CRC32W: 0x12345678 -> 0x8E2958CE
    movz w2, #0x5678
    movk w2, #0x1234, lsl #16
    crc32w w0, w1, w2
    movz x3, #0x58ce
    movk x3, #0x8e29, lsl #16
    cmp x0, x3
    b.ne fail

    // CRC32X: 0x0123456789ABCDEF -> 0x21193D2E
    mov x1, #0
    movz x2, #0xcdef
    movk x2, #0x89ab, lsl #16
    movk x2, #0x4567, lsl #32
    movk x2, #0x0123, lsl #48
    crc32x w0, w1, x2
    movz x3, #0x3d2e
    movk x3, #0x2119, lsl #16
    cmp x0, x3
    b.ne fail

    // CRC32CB: 'a' -> 0x93AD1061
    mov w1, #0
    mov w2, #0x61
    crc32cb w0, w1, w2
    movz x3, #0x1061
    movk x3, #0x93ad, lsl #16
    cmp x0, x3
    b.ne fail

    // CRC32CH: 0x1234 -> 0xFFA1C4C7
    mov w1, #0
    movz w2, #0x1234
    crc32ch w0, w1, w2
    movz x3, #0xc4c7
    movk x3, #0xffa1, lsl #16
    cmp x0, x3
    b.ne fail

    // CRC32CW: 0x12345678 -> 0xFA745634
    movz w2, #0x5678
    movk w2, #0x1234, lsl #16
    crc32cw w0, w1, w2
    movz x3, #0x5634
    movk x3, #0xfa74, lsl #16
    cmp x0, x3
    b.ne fail

    // CRC32CX: 0x0123456789ABCDEF -> 0xE9986AA9
    mov x1, #0
    movz x2, #0xcdef
    movk x2, #0x89ab, lsl #16
    movk x2, #0x4567, lsl #32
    movk x2, #0x0123, lsl #48
    crc32cx w0, w1, x2
    movz x3, #0x6aa9
    movk x3, #0xe998, lsl #16
    cmp x0, x3
    b.ne fail

    // Chained CRC32B over "123456789" -> 0x2DFD2D88.
    adr x4, digits
    mov x5, #9
    mov w1, #0
1:
    ldrb w2, [x4]
    add x4, x4, #1
    crc32b w1, w1, w2
    subs x5, x5, #1
    b.ne 1b
    movz x3, #0x2d88
    movk x3, #0x2dfd, lsl #16
    cmp x1, x3
    b.ne fail

    // Chained CRC32CB over "123456789" -> 0x58E3FA20.
    adr x4, digits
    mov x5, #9
    mov w1, #0
2:
    ldrb w2, [x4]
    add x4, x4, #1
    crc32cb w1, w1, w2
    subs x5, x5, #1
    b.ne 2b
    movz x3, #0xfa20
    movk x3, #0x58e3, lsl #16
    cmp x1, x3
    b.ne fail

    mov x0, #0
    mov x8, #93
    svc #0
fail:
    mov x0, #4
    mov x8, #93
    svc #0
digits:
    .ascii "123456789"
