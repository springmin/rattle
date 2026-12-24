// SPDX-License-Identifier: Apache-2.0
// Exercises AdvSIMD vector RBIT for 8B and 16B.
.global _start
.text
_start:
    adrp x0, out
    add x0, x0, :lo12:out
    adrp x1, data
    add x1, x1, :lo12:data
    ldr q1, [x1]
    movi v0.16b, #0xFF
    rbit v0.8b, v1.8b
    str q0, [x0, #0]
    movi v0.16b, #0xFF
    rbit v0.16b, v1.16b
    str q0, [x0, #16]
    mov x2, #32
    mov x3, x0
    adrp x4, expected
    add x4, x4, :lo12:expected
1:
    ldrb w5, [x3], #1
    ldrb w6, [x4], #1
    cmp w5, w6
    b.ne fail
    subs x2, x2, #1
    b.ne 1b
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #4
    mov x8, #94
    svc #0
.data
.balign 16
data:
    .byte 0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80
    .byte 0xFF, 0x00, 0x5A, 0xA5, 0x0F, 0xF0, 0x33, 0xCC
expected:
    .byte 0x80, 0x40, 0x20, 0x10, 0x08, 0x04, 0x02, 0x01
    .byte 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00
    .byte 0x80, 0x40, 0x20, 0x10, 0x08, 0x04, 0x02, 0x01
    .byte 0xFF, 0x00, 0x5A, 0xA5, 0xF0, 0x0F, 0xCC, 0x33
out:
    .space 32
