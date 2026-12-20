// SPDX-License-Identifier: Apache-2.0
// Exercises SVE floating-point complex add FCADD H/S/D rotations at VL=256.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    sub sp, sp, #288
    ptrue p0.b
    mov x9, sp
    mov x4, #0
    ptrue p1.b
    ADDR x1, data_h_0
    ld1h {z0.h}, p0/z, [x1]
    ADDR x1, data_h_2
    ld1h {z2.h}, p0/z, [x1]
    .word 0x64408440
    st1b {z0.b}, p0, [x9]
    add x9, x9, #32
    ptrue p1.b
    ADDR x1, data_h_0
    ld1h {z0.h}, p0/z, [x1]
    ADDR x1, data_h_2
    ld1h {z2.h}, p0/z, [x1]
    .word 0x64418440
    st1b {z0.b}, p0, [x9]
    add x9, x9, #32
    ptrue p1.b
    ADDR x1, data_s_0
    ld1w {z0.s}, p0/z, [x1]
    ADDR x1, data_s_2
    ld1w {z2.s}, p0/z, [x1]
    .word 0x64808440
    st1b {z0.b}, p0, [x9]
    add x9, x9, #32
    ptrue p1.b
    ADDR x1, data_s_0
    ld1w {z0.s}, p0/z, [x1]
    ADDR x1, data_s_2
    ld1w {z2.s}, p0/z, [x1]
    .word 0x64818440
    st1b {z0.b}, p0, [x9]
    add x9, x9, #32
    ptrue p1.b
    ADDR x1, data_d_0
    ld1d {z0.d}, p0/z, [x1]
    ADDR x1, data_d_2
    ld1d {z2.d}, p0/z, [x1]
    .word 0x64c08440
    st1b {z0.b}, p0, [x9]
    add x9, x9, #32
    ptrue p1.b
    ADDR x1, data_d_0
    ld1d {z0.d}, p0/z, [x1]
    ADDR x1, data_d_2
    ld1d {z2.d}, p0/z, [x1]
    .word 0x64c18440
    st1b {z0.b}, p0, [x9]
    add x9, x9, #32
    mov x5, #2
    whilelt p1.s, x4, x5
    ADDR x1, data_h_0
    ld1h {z0.h}, p0/z, [x1]
    ADDR x1, data_h_2
    ld1h {z2.h}, p0/z, [x1]
    .word 0x64408440
    st1b {z0.b}, p0, [x9]
    add x9, x9, #32
    mov x0, sp
    ADDR x1, all_exp
    mov x2, #224
check_loop:
    ldrb w3, [x0], #1
    ldrb w4, [x1], #1
    cmp w3, w4
    b.ne fail
    subs x2, x2, #1
    b.ne check_loop
    add sp, sp, #288
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #70
    mov x8, #94
    svc #0
.section .data
.balign 32
data_h_0: .hword 0x3c00,0x4000,0x4200,0x4400,0x4500,0x4600,0x4700,0x4800,0x4880,0x4900,0x4980,0x4a00,0x4a80,0x4b00,0x4b80,0x4c00
data_h_2: .hword 0x4900,0x4d00,0x4f80,0x5100,0x5240,0x5380,0x5460,0x5500,0x55a0,0x5640,0x56e0,0x5780,0x5810,0x5860,0x58b0,0x5900
data_s_0: .word 0x3f800000,0x40000000,0x40400000,0x40800000,0x40a00000,0x40c00000,0x40e00000,0x41000000
data_s_2: .word 0x41200000,0x41a00000,0x41f00000,0x42200000,0x42480000,0x42700000,0x428c0000,0x42a00000
data_d_0: .quad 0x3ff0000000000000,0x4000000000000000,0x4008000000000000,0x4010000000000000
data_d_2: .quad 0x4024000000000000,0x4034000000000000,0x403e000000000000,0x4044000000000000
.balign 16
all_exp:
    .byte 192,204,0,74,160,208,64,80,224,210,0,83,144,212,224,84,176,213,64,86,208,214,160,87,240,215,128,88,136,216,48,89,64,77,0,200,96,81,128,206,16,84,128,209,112,85,192,211,208,86,0,213,24,88,32,214,200,88,64,215,120,89,48,216,0,0,152,193,0,0,64,65,0,0,20,194,0,0,8,66,0,0,92,194,0,0,96,66,0,0,146,194,0,0,156,66,0,0,168,65,0,0,0,193,0,0,44,66,0,0,208,193,0,0,130,66,0,0,48,194,0,0,174,66,0,0,120,194,0,0,0,0,0,0,51,192,0,0,0,0,0,0,40,64,0,0,0,0,0,128,66,192,0,0,0,0,0,0,65,64,0,0,0,0,0,0,53,64,0,0,0,0,0,0,32,192,0,0,0,0,0,128,69,64,0,0,0,0,0,0,58,192,192,204,0,64,160,208,0,68,0,69,0,70,0,71,0,72,128,72,0,73,128,73,0,74,128,74,0,75,128,75,0,76
