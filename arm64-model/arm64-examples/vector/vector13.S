// SPDX-License-Identifier: Apache-2.0
// Exercises AdvSIMD structured loads/stores LD1/ST1/LD2/ST2 (multiple registers, post-index).
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro LOADQ dst, label
    ADDR x10, \label
    ldr \dst, [x10]
.endm
.macro CHECKQ reg, label
    str \reg, [sp, #64]
    ADDR x10, \label
    ldr x4, [sp, #64]
    ldr x5, [sp, #72]
    ldr x2, [x10, #0]
    ldr x3, [x10, #8]
    cmp x4, x2
    b.ne fail
    cmp x5, x3
    b.ne fail
.endm
.macro CHECKQ_MEM off, label
    ldr q7, [sp, #\off]
    CHECKQ q7, \label
.endm
_start:
    sub sp, sp, #128

    // LD1 single-register arrangements.
    ADDR x1, src16_0
    ld1 {v0.16b}, [x1]
    CHECKQ q0, src16_0
    ld1 {v0.8b}, [x1]
    CHECKQ q0, src8_16
    ld1 {v0.4h}, [x1]
    CHECKQ q0, src8_16
    ld1 {v0.2d}, [x1]
    CHECKQ q0, src16_0

    // LD1 multiple registers (2 and 4 regs).
    ADDR x1, src16_0
    ld1 {v0.16b, v1.16b}, [x1]
    CHECKQ q0, src16_0
    CHECKQ q1, src16_1
    ld1 {v0.16b, v1.16b, v2.16b, v3.16b}, [x1]
    CHECKQ q0, src16_0
    CHECKQ q1, src16_1
    CHECKQ q2, src16_2
    CHECKQ q3, src16_3

    // ST1 single and multi-register, then read back.
    ADDR x2, src16_0
    ld1 {v0.16b}, [x2]
    mov x2, sp
    st1 {v0.16b}, [x2]
    CHECKQ_MEM 0, src16_0
    ADDR x2, src16_0
    ld1 {v0.16b, v1.16b}, [x2]
    mov x2, sp
    st1 {v0.16b, v1.16b}, [x2]
    CHECKQ_MEM 0, src16_0
    CHECKQ_MEM 16, src16_1

    // LD1 post-index immediate and register forms.
    ADDR x1, src16_0
    ld1 {v0.16b}, [x1], #16
    CHECKQ q0, src16_0
    ADDR x3, src16_1
    cmp x1, x3
    b.ne fail
    ADDR x1, src16_0
    ld1 {v0.16b, v1.16b}, [x1], #32
    CHECKQ q0, src16_0
    CHECKQ q1, src16_1
    ADDR x3, src16_2
    cmp x1, x3
    b.ne fail
    ADDR x1, src16_0
    mov x3, #32
    ld1 {v0.16b, v1.16b}, [x1], x3
    CHECKQ q0, src16_0
    CHECKQ q1, src16_1
    add x4, x1, #0
    ADDR x5, src16_2
    cmp x4, x5
    b.ne fail

    // ST1 post-index immediate.
    ADDR x2, src16_0
    ld1 {v0.16b, v1.16b}, [x2]
    mov x6, sp
    st1 {v0.16b, v1.16b}, [x6], #32
    CHECKQ_MEM 0, src16_0
    CHECKQ_MEM 16, src16_1
    add x3, sp, #32
    cmp x6, x3
    b.ne fail

    // LD2 deinterleaving: bytes, halfwords, dwords.
    ADDR x1, src16_0
    ld2 {v0.16b, v1.16b}, [x1]
    CHECKQ q0, pair_even
    CHECKQ q1, pair_odd
    ADDR x1, pairh_src
    ld2 {v0.4h, v1.4h}, [x1]
    CHECKQ q0, pairh_v0
    CHECKQ q1, pairh_v1
    ADDR x1, paird_src0
    ld2 {v0.2d, v1.2d}, [x1]
    CHECKQ q0, paird_v0
    CHECKQ q1, paird_v1

    // ST2 interleaving bytes and halfwords, then compare raw memory.
    ADDR x1, src16_0
    ld2 {v0.16b, v1.16b}, [x1]
    mov x2, sp
    st2 {v0.16b, v1.16b}, [x2]
    CHECKQ_MEM 0, pair32_0
    CHECKQ_MEM 16, pair32_1
    ADDR x1, pairh_src
    ld2 {v0.4h, v1.4h}, [x1]
    mov x2, sp
    st2 {v0.4h, v1.4h}, [x2]
    CHECKQ_MEM 0, pairh_src

    // LD2/ST2 post-index immediate.
    ADDR x1, src16_0
    ld2 {v0.16b, v1.16b}, [x1], #32
    CHECKQ q0, pair_even
    CHECKQ q1, pair_odd
    ADDR x3, src16_2
    cmp x1, x3
    b.ne fail
    mov x6, sp
    st2 {v0.16b, v1.16b}, [x6], #32
    CHECKQ_MEM 0, pair32_0
    CHECKQ_MEM 16, pair32_1
    add x3, sp, #32
    cmp x6, x3
    b.ne fail

    // SP as base register.
    ADDR x1, src16_0
    ld1 {v0.16b}, [x1]
    mov x2, sp
    st1 {v0.16b}, [x2]
    ld1 {v1.16b}, [sp]
    CHECKQ q1, src16_0

    add sp, sp, #128
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #38
    mov x8, #94
    svc #0
.section .data
.balign 16
src16_0:
    .byte 0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f
.balign 16
src16_1:
    .byte 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f
.balign 16
src16_2:
    .byte 0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27, 0x28, 0x29, 0x2a, 0x2b, 0x2c, 0x2d, 0x2e, 0x2f
.balign 16
src16_3:
    .byte 0x30, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x3a, 0x3b, 0x3c, 0x3d, 0x3e, 0x3f
.balign 16
src8_16:
    .byte 0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00
.balign 16
pair_even:
    .byte 0x00, 0x02, 0x04, 0x06, 0x08, 0x0a, 0x0c, 0x0e, 0x10, 0x12, 0x14, 0x16, 0x18, 0x1a, 0x1c, 0x1e
.balign 16
pair_odd:
    .byte 0x01, 0x03, 0x05, 0x07, 0x09, 0x0b, 0x0d, 0x0f, 0x11, 0x13, 0x15, 0x17, 0x19, 0x1b, 0x1d, 0x1f
.balign 16
pair32_0:
    .byte 0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f
.balign 16
pair32_1:
    .byte 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f
.balign 16
pairh_src:
    .byte 0x00, 0x10, 0x01, 0x10, 0x02, 0x10, 0x03, 0x10, 0x04, 0x10, 0x05, 0x10, 0x06, 0x10, 0x07, 0x10
.balign 16
pairh_v0:
    .byte 0x00, 0x10, 0x02, 0x10, 0x04, 0x10, 0x06, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00
.balign 16
pairh_v1:
    .byte 0x01, 0x10, 0x03, 0x10, 0x05, 0x10, 0x07, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00
.balign 16
paird_src0:
    .byte 0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01, 0x18, 0x17, 0x16, 0x15, 0x14, 0x13, 0x12, 0x11
.balign 16
paird_src1:
    .byte 0x28, 0x27, 0x26, 0x25, 0x24, 0x23, 0x22, 0x21, 0x38, 0x37, 0x36, 0x35, 0x34, 0x33, 0x32, 0x31
.balign 16
paird_v0:
    .byte 0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01, 0x28, 0x27, 0x26, 0x25, 0x24, 0x23, 0x22, 0x21
.balign 16
paird_v1:
    .byte 0x18, 0x17, 0x16, 0x15, 0x14, 0x13, 0x12, 0x11, 0x38, 0x37, 0x36, 0x35, 0x34, 0x33, 0x32, 0x31
