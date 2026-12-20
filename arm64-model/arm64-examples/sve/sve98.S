// SPDX-License-Identifier: Apache-2.0
// Exercises SVE floating-point complex add FCADD H/S/D rotations at VL=128.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    sub sp, sp, #176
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
    add x9, x9, #16
    ptrue p1.b
    ADDR x1, data_h_0
    ld1h {z0.h}, p0/z, [x1]
    ADDR x1, data_h_2
    ld1h {z2.h}, p0/z, [x1]
    .word 0x64418440
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ptrue p1.b
    ADDR x1, data_s_0
    ld1w {z0.s}, p0/z, [x1]
    ADDR x1, data_s_2
    ld1w {z2.s}, p0/z, [x1]
    .word 0x64808440
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ptrue p1.b
    ADDR x1, data_s_0
    ld1w {z0.s}, p0/z, [x1]
    ADDR x1, data_s_2
    ld1w {z2.s}, p0/z, [x1]
    .word 0x64818440
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ptrue p1.b
    ADDR x1, data_d_0
    ld1d {z0.d}, p0/z, [x1]
    ADDR x1, data_d_2
    ld1d {z2.d}, p0/z, [x1]
    .word 0x64c08440
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ptrue p1.b
    ADDR x1, data_d_0
    ld1d {z0.d}, p0/z, [x1]
    ADDR x1, data_d_2
    ld1d {z2.d}, p0/z, [x1]
    .word 0x64c18440
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    mov x5, #2
    whilelt p1.s, x4, x5
    ADDR x1, data_h_0
    ld1h {z0.h}, p0/z, [x1]
    ADDR x1, data_h_2
    ld1h {z2.h}, p0/z, [x1]
    .word 0x64408440
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    mov x0, sp
    ADDR x1, all_exp
    mov x2, #112
check_loop:
    ldrb w3, [x0], #1
    ldrb w4, [x1], #1
    cmp w3, w4
    b.ne fail
    subs x2, x2, #1
    b.ne check_loop
    add sp, sp, #176
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #70
    mov x8, #94
    svc #0
.section .data
.balign 32
data_h_0: .hword 0x3c00,0x4000,0x4200,0x4400,0x4500,0x4600,0x4700,0x4800
data_h_2: .hword 0x4900,0x4d00,0x4f80,0x5100,0x5240,0x5380,0x5460,0x5500
data_s_0: .word 0x3f800000,0x40000000,0x40400000,0x40800000
data_s_2: .word 0x41200000,0x41a00000,0x41f00000,0x42200000
data_d_0: .quad 0x3ff0000000000000,0x4000000000000000
data_d_2: .quad 0x4024000000000000,0x4034000000000000
.balign 16
all_exp:
    .byte 192,204,0,74,160,208,64,80,224,210,0,83,144,212,224,84,64,77,0,200,96,81,128,206,16,84,128,209,112,85,192,211,0,0,152,193,0,0,64,65,0,0,20,194,0,0,8,66,0,0,168,65,0,0,0,193,0,0,44,66,0,0,208,193,0,0,0,0,0,0,51,192,0,0,0,0,0,0,40,64,0,0,0,0,0,0,53,64,0,0,0,0,0,0,32,192,192,204,0,64,160,208,0,68,0,69,0,70,0,71,0,72
