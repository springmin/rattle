// SPDX-License-Identifier: Apache-2.0
// Exercises SVE non-temporal contiguous loads/stores LDNT1*/STNT1* (base, immediate, scalar).
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECKQ off, label
    ldr q7, [sp, #\off]
    str q7, [sp, #432]
    ADDR x10, \label
    ldr x4, [sp, #432]
    ldr x5, [sp, #440]
    ldr x2, [x10, #0]
    ldr x3, [x10, #8]
    cmp x4, x2
    b.ne fail
    cmp x5, x3
    b.ne fail
.endm
_start:
    sub sp, sp, #640
    ptrue p0.b
    ptrue p1.b, vl4
    ptrue p2.h, vl2

    ADDR x1, src
    ldnt1b {z0.b}, p0/z, [x1]
    add x4, sp, #0
    st1b {z0.b}, p0, [x4]
    CHECKQ 0, exp_src0_b
    ADDR x1, src
    ldnt1h {z0.h}, p0/z, [x1]
    add x4, sp, #16
    st1b {z0.b}, p0, [x4]
    CHECKQ 16, exp_src0_h
    ADDR x1, src
    ldnt1w {z0.s}, p0/z, [x1]
    add x4, sp, #32
    st1b {z0.b}, p0, [x4]
    CHECKQ 32, exp_src0_w
    ADDR x1, src
    ldnt1d {z0.d}, p0/z, [x1]
    add x4, sp, #48
    st1b {z0.b}, p0, [x4]
    CHECKQ 48, exp_src0_d
    ADDR x1, src
    ldnt1b {z0.b}, p1/z, [x1]
    add x4, sp, #64
    st1b {z0.b}, p0, [x4]
    CHECKQ 64, exp_part_b
    ADDR x1, src
    ldnt1h {z0.h}, p2/z, [x1]
    add x4, sp, #80
    st1b {z0.b}, p0, [x4]
    CHECKQ 80, exp_part_h
    ADDR x1, src
    ldnt1b {z0.b}, p0/z, [x1, #1, mul vl]
    add x4, sp, #96
    st1b {z0.b}, p0, [x4]
    CHECKQ 96, exp_src16_b
    ADDR x1, src
    add x1, x1, #16
    ldnt1h {z0.h}, p0/z, [x1, #-1, mul vl]
    add x4, sp, #112
    st1b {z0.b}, p0, [x4]
    CHECKQ 112, exp_src0_h
    ADDR x1, src
    ldnt1w {z0.s}, p0/z, [x1, #2, mul vl]
    add x4, sp, #128
    st1b {z0.b}, p0, [x4]
    CHECKQ 128, exp_src32_w
    ADDR x1, src
    ldnt1d {z0.d}, p0/z, [x1, #1, mul vl]
    add x4, sp, #144
    st1b {z0.b}, p0, [x4]
    CHECKQ 144, exp_src16_d
    ADDR x1, src
    mov x2, #16
    ldnt1b {z0.b}, p0/z, [x1, x2]
    add x4, sp, #160
    st1b {z0.b}, p0, [x4]
    CHECKQ 160, exp_src16_bs
    ADDR x1, src
    mov x2, #8
    ldnt1h {z0.h}, p0/z, [x1, x2, lsl #1]
    add x4, sp, #176
    st1b {z0.b}, p0, [x4]
    CHECKQ 176, exp_src16_hs
    ADDR x1, src
    mov x2, #4
    ldnt1w {z0.s}, p0/z, [x1, x2, lsl #2]
    add x4, sp, #192
    st1b {z0.b}, p0, [x4]
    CHECKQ 192, exp_src16_ws
    ADDR x1, src
    mov x2, #2
    ldnt1d {z0.d}, p0/z, [x1, x2, lsl #3]
    add x4, sp, #208
    st1b {z0.b}, p0, [x4]
    CHECKQ 208, exp_src16_ds
    ADDR x1, src
    ld1b {z0.b}, p0/z, [x1]
    add x6, sp, #512
    stnt1b {z0.b}, p0, [x6]
    mov x7, x6
    ld1b {z1.b}, p0/z, [x7]
    add x4, sp, #224
    st1b {z1.b}, p0, [x4]
    CHECKQ 224, exp_src0_b
    ADDR x1, src
    ld1h {z0.h}, p0/z, [x1]
    add x6, sp, #512
    stnt1h {z0.h}, p0, [x6]
    mov x7, x6
    ld1b {z1.b}, p0/z, [x7]
    add x4, sp, #240
    st1b {z1.b}, p0, [x4]
    CHECKQ 240, exp_src0_h
    ADDR x1, src
    ld1w {z0.s}, p0/z, [x1]
    add x6, sp, #512
    stnt1w {z0.s}, p0, [x6]
    mov x7, x6
    ld1b {z1.b}, p0/z, [x7]
    add x4, sp, #256
    st1b {z1.b}, p0, [x4]
    CHECKQ 256, exp_src0_w
    ADDR x1, src
    ld1d {z0.d}, p0/z, [x1]
    add x6, sp, #512
    stnt1d {z0.d}, p0, [x6]
    mov x7, x6
    ld1b {z1.b}, p0/z, [x7]
    add x4, sp, #272
    st1b {z1.b}, p0, [x4]
    CHECKQ 272, exp_src0_d
    ADDR x1, src
    ld1b {z0.b}, p0/z, [x1]
    add x6, sp, #512
    stnt1b {z0.b}, p0, [x6, #1, mul vl]
    add x7, x6, #16
    ld1b {z1.b}, p0/z, [x7]
    add x4, sp, #288
    st1b {z1.b}, p0, [x4]
    CHECKQ 288, exp_src0_b
    ADDR x1, src
    ld1h {z0.h}, p0/z, [x1]
    add x6, sp, #512
    add x6, x6, #16
    stnt1h {z0.h}, p0, [x6, #-1, mul vl]
    sub x7, x6, #16
    ld1b {z1.b}, p0/z, [x7]
    add x4, sp, #304
    st1b {z1.b}, p0, [x4]
    CHECKQ 304, exp_src0_h
    ADDR x1, src
    ld1b {z0.b}, p0/z, [x1]
    add x6, sp, #512
    mov x2, #16
    stnt1b {z0.b}, p0, [x6, x2]
    add x7, x6, x2
    ld1b {z1.b}, p0/z, [x7]
    add x4, sp, #320
    st1b {z1.b}, p0, [x4]
    CHECKQ 320, exp_src0_b
    ADDR x1, src
    ld1w {z0.s}, p0/z, [x1]
    add x6, sp, #512
    mov x2, #4
    stnt1w {z0.s}, p0, [x6, x2, lsl #2]
    add x7, x6, #16
    ld1b {z1.b}, p0/z, [x7]
    add x4, sp, #336
    st1b {z1.b}, p0, [x4]
    CHECKQ 336, exp_src0_w
    add sp, sp, #640
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #110
    mov x8, #94
    svc #0
.section .data
.balign 64
src: .byte 0x00,0x01,0x02,0x03,0x04,0x05,0x06,0x07,0x08,0x09,0x0a,0x0b,0x0c,0x0d,0x0e,0x0f,0x10,0x11,0x12,0x13,0x14,0x15,0x16,0x17,0x18,0x19,0x1a,0x1b,0x1c,0x1d,0x1e,0x1f,0x20,0x21,0x22,0x23,0x24,0x25,0x26,0x27,0x28,0x29,0x2a,0x2b,0x2c,0x2d,0x2e,0x2f
.balign 16
exp_part_b: .byte 0x00,0x01,0x02,0x03,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00
.balign 16
exp_part_h: .byte 0x00,0x01,0x02,0x03,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00
.balign 16
exp_src0_b: .byte 0x00,0x01,0x02,0x03,0x04,0x05,0x06,0x07,0x08,0x09,0x0a,0x0b,0x0c,0x0d,0x0e,0x0f
.balign 16
exp_src0_d: .byte 0x00,0x01,0x02,0x03,0x04,0x05,0x06,0x07,0x08,0x09,0x0a,0x0b,0x0c,0x0d,0x0e,0x0f
.balign 16
exp_src0_h: .byte 0x00,0x01,0x02,0x03,0x04,0x05,0x06,0x07,0x08,0x09,0x0a,0x0b,0x0c,0x0d,0x0e,0x0f
.balign 16
exp_src0_w: .byte 0x00,0x01,0x02,0x03,0x04,0x05,0x06,0x07,0x08,0x09,0x0a,0x0b,0x0c,0x0d,0x0e,0x0f
.balign 16
exp_src16_b: .byte 0x10,0x11,0x12,0x13,0x14,0x15,0x16,0x17,0x18,0x19,0x1a,0x1b,0x1c,0x1d,0x1e,0x1f
.balign 16
exp_src16_bs: .byte 0x10,0x11,0x12,0x13,0x14,0x15,0x16,0x17,0x18,0x19,0x1a,0x1b,0x1c,0x1d,0x1e,0x1f
.balign 16
exp_src16_d: .byte 0x10,0x11,0x12,0x13,0x14,0x15,0x16,0x17,0x18,0x19,0x1a,0x1b,0x1c,0x1d,0x1e,0x1f
.balign 16
exp_src16_ds: .byte 0x10,0x11,0x12,0x13,0x14,0x15,0x16,0x17,0x18,0x19,0x1a,0x1b,0x1c,0x1d,0x1e,0x1f
.balign 16
exp_src16_h_neg: .byte 0x10,0x11,0x12,0x13,0x14,0x15,0x16,0x17,0x18,0x19,0x1a,0x1b,0x1c,0x1d,0x1e,0x1f
.balign 16
exp_src16_hs: .byte 0x10,0x11,0x12,0x13,0x14,0x15,0x16,0x17,0x18,0x19,0x1a,0x1b,0x1c,0x1d,0x1e,0x1f
.balign 16
exp_src16_ws: .byte 0x10,0x11,0x12,0x13,0x14,0x15,0x16,0x17,0x18,0x19,0x1a,0x1b,0x1c,0x1d,0x1e,0x1f
.balign 16
exp_src32_w: .byte 0x20,0x21,0x22,0x23,0x24,0x25,0x26,0x27,0x28,0x29,0x2a,0x2b,0x2c,0x2d,0x2e,0x2f
