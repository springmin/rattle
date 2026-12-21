// SPDX-License-Identifier: Apache-2.0
// SVE unpredicated MOVPRFX copy semantics at VL=128.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECK outoff, label, n
    add x0, sp, #\outoff
    ADDR x10, \label
    mov x12, #\n
91:
    ldrb w4, [x0], #1
    ldrb w5, [x10], #1
    cmp w4, w5
    b.ne fail
    subs x12, x12, #1
    b.ne 91b
.endm
_start:
    sub sp, sp, #256
    ptrue p0.b
    ADDR x1, src
    ld1b {z1.b}, p0/z, [x1]
    ADDR x1, dst
    ld1b {z0.b}, p0/z, [x1]
    mov z2.s, #0
    movprfx z0, z1
    add z0.s, p0/m, z0.s, z2.s
    add x9, sp, #0
    st1b {z0.b}, p0, [x9]
    // verify z1 remains unchanged
    add x9, sp, #64
    st1b {z1.b}, p0, [x9]
    // z31 <- z30 copy
    ADDR x1, src
    ld1b {z30.b}, p0/z, [x1]
    ADDR x1, dst
    ld1b {z31.b}, p0/z, [x1]
    movprfx z31, z30
    add z31.s, p0/m, z31.s, z2.s
    add x9, sp, #128
    st1b {z31.b}, p0, [x9]
    CHECK 0, src, 16
    CHECK 64, src, 16
    CHECK 128, src, 16
    add sp, sp, #256
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #70
    mov x8, #94
    svc #0
.section .data
.balign 16
src: .byte 0xa1,0xb2,0xc3,0xd4,0xe5,0xf6,0x07,0x18,0x29,0x3a,0x4b,0x5c,0x6d,0x7e,0x8f,0x90,0x91,0x82,0x73,0x64,0x55,0x46,0x37,0x28,0x19,0x0a,0xfb,0xec,0xdd,0xce,0xbf,0xa0
dst: .byte 0x11,0x22,0x33,0x44,0x55,0x66,0x77,0x88,0x99,0xaa,0xbb,0xcc,0xdd,0xee,0xf0,0x0f,0x01,0x02,0x03,0x04,0x05,0x06,0x07,0x08,0x09,0x0a,0x0b,0x0c,0x0d,0x0e,0x10,0x20
