// SPDX-License-Identifier: Apache-2.0
// SME2 four-register 64-bit MOVA at VL=256 and SME2p1 ZERO double/quad-vector
// groups at VL=256.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECK32 off, label
    add x11, sp, #\off
    ldr q7, [x11, #0]
    str q7, [sp, #256]
    ADDR x10, \label
    ldr x4, [sp, #256]
    ldr x5, [sp, #264]
    ldr x2, [x10, #0]
    ldr x3, [x10, #8]
    cmp x4, x2
    b.ne fail
    cmp x5, x3
    b.ne fail
    ldr q7, [x11, #16]
    str q7, [sp, #256]
    ldr x4, [sp, #256]
    ldr x5, [sp, #264]
    ldr x2, [x10, #16]
    ldr x3, [x10, #24]
    cmp x4, x2
    b.ne fail
    cmp x5, x3
    b.ne fail
.endm
_start:
    sub sp, sp, #512
    mov w12, #2
    mov w13, #1
    smstart
    ptrue p0.d

    ADDR x0, src0
    ld1d {z0.d}, p0/z, [x0]
    ADDR x0, src1
    ld1d {z1.d}, p0/z, [x0]
    ADDR x0, src2
    ld1d {z2.d}, p0/z, [x0]
    ADDR x0, src3
    ld1d {z3.d}, p0/z, [x0]

    // Four-register horizontal 64-bit MOVA: W12=2 rounds down to 0.
    // VL=256 has four slices; tile 0 slices 0..3 map to ZA rows 0,8,16,24.
    .word 0xC0C40400          // mova za0h.d[w12, #0:3], {z0.d-z3.d}
    .word 0xC0C62404          // mova {z4.d-z7.d}, za0h.d[w13, #0:3]
    mov x9, sp
    st1d {z4.d}, p0, [x9]
    add x9, sp, #32
    st1d {z5.d}, p0, [x9]
    add x9, sp, #64
    st1d {z6.d}, p0, [x9]
    add x9, sp, #96
    st1d {z7.d}, p0, [x9]
    CHECK32 0, src0
    CHECK32 32, src1
    CHECK32 64, src2
    CHECK32 96, src3

    // Tile 4 slices 0..3 map to rows 4,12,20,28.
    .word 0xC0C40404          // mova za4h.d[w12, #0:3], {z0.d-z3.d}
    // ZERO quad-vector groups VGx2 W8=0 offset 4: zero rows 4..7 and 20..23.
    .word 0xC00F0001          // zero za.d[w8, #4:7, vgx2]
    .word 0xC0C60488          // mova {z8.d-z11.d}, za4h.d[w12, #0:3]
    mov x9, sp
    st1d {z8.d}, p0, [x9]
    add x9, sp, #32
    st1d {z9.d}, p0, [x9]
    add x9, sp, #64
    st1d {z10.d}, p0, [x9]
    add x9, sp, #96
    st1d {z11.d}, p0, [x9]
    CHECK32 0, zero32
    CHECK32 32, src1
    CHECK32 64, zero32
    CHECK32 96, src3

    // Write tile 1 slices 0..3 (rows 1,9,17,25) from z0..z3.
    .word 0xC0C40401          // mova za1h.d[w12, #0:3], {z0.d-z3.d}
    // ZERO double-vector groups VGx4 W8=0 offset 0: zero rows 0,1,8,9,16,17,24,25.
    .word 0xC00D8000          // zero za.d[w8, #0:1, vgx4]
    .word 0xC0C6040C          // mova {z12.d-z15.d}, za0h.d[w12, #0:3]
    .word 0xC0C60430          // mova {z16.d-z19.d}, za1h.d[w12, #0:3]
    .word 0xC0C60494          // mova {z20.d-z23.d}, za4h.d[w12, #0:3]
    mov x9, sp
    st1d {z12.d}, p0, [x9]
    add x9, sp, #32
    st1d {z13.d}, p0, [x9]
    add x9, sp, #64
    st1d {z14.d}, p0, [x9]
    add x9, sp, #96
    st1d {z15.d}, p0, [x9]
    CHECK32 0, zero32
    CHECK32 32, zero32
    CHECK32 64, zero32
    CHECK32 96, zero32
    mov x9, sp
    st1d {z16.d}, p0, [x9]
    add x9, sp, #32
    st1d {z17.d}, p0, [x9]
    add x9, sp, #64
    st1d {z18.d}, p0, [x9]
    add x9, sp, #96
    st1d {z19.d}, p0, [x9]
    CHECK32 0, zero32
    CHECK32 32, zero32
    CHECK32 64, zero32
    CHECK32 96, zero32
    mov x9, sp
    st1d {z20.d}, p0, [x9]
    add x9, sp, #32
    st1d {z21.d}, p0, [x9]
    add x9, sp, #64
    st1d {z22.d}, p0, [x9]
    add x9, sp, #96
    st1d {z23.d}, p0, [x9]
    CHECK32 0, zero32
    CHECK32 32, src1
    CHECK32 64, zero32
    CHECK32 96, src3

    smstop
    add sp, sp, #512
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #77
    mov x8, #94
    svc #0
.section .data
.balign 32
src0:
    .quad 0x10, 0x11, 0x12, 0x13
.balign 32
src1:
    .quad 0x20, 0x21, 0x22, 0x23
.balign 32
src2:
    .quad 0x30, 0x31, 0x32, 0x33
.balign 32
src3:
    .quad 0x40, 0x41, 0x42, 0x43
.balign 32
zero32:
    .quad 0, 0, 0, 0
