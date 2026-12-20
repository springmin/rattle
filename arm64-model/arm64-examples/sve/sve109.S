// SPDX-License-Identifier: Apache-2.0
// Exercises SVE F32MM/F64MM FMMLA matrix multiply-accumulate at VL=128.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    sub sp, sp, #160
    ptrue p0.b
    mov x9, sp
    ADDR x1, c0_a
    ld1w {z0.s}, p0/z, [x1]
    ADDR x1, c0_n
    ld1w {z2.s}, p0/z, [x1]
    ADDR x1, c0_m
    ld1w {z3.s}, p0/z, [x1]
    fmmla z0.s, z2.s, z3.s
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, c1_a
    ld1w {z0.s}, p0/z, [x1]
    ADDR x1, c1_n
    ld1w {z2.s}, p0/z, [x1]
    ADDR x1, c1_m
    ld1w {z3.s}, p0/z, [x1]
    fmmla z0.s, z2.s, z3.s
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, c2_a
    ld1w {z0.s}, p0/z, [x1]
    ADDR x1, c2_n
    ld1w {z2.s}, p0/z, [x1]
    ADDR x1, c2_m
    ld1w {z3.s}, p0/z, [x1]
    fmmla z0.s, z2.s, z3.s
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, c3_a
    ld1w {z0.s}, p0/z, [x1]
    ADDR x1, c3_n
    ld1w {z2.s}, p0/z, [x1]
    ADDR x1, c3_m
    ld1w {z3.s}, p0/z, [x1]
    fmmla z0.s, z2.s, z3.s
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, c4_a
    ld1w {z0.s}, p0/z, [x1]
    ADDR x1, c4_n
    ld1w {z2.s}, p0/z, [x1]
    ADDR x1, c4_m
    ld1w {z3.s}, p0/z, [x1]
    fmmla z0.s, z2.s, z3.s
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, c5_a
    ld1w {z0.s}, p0/z, [x1]
    ADDR x1, c5_n
    ld1w {z2.s}, p0/z, [x1]
    ADDR x1, c5_m
    ld1w {z3.s}, p0/z, [x1]
    fmmla z0.s, z2.s, z3.s
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, c6_a
    ld1w {z0.s}, p0/z, [x1]
    ADDR x1, c6_n
    ld1w {z2.s}, p0/z, [x1]
    ADDR x1, c6_m
    ld1w {z3.s}, p0/z, [x1]
    fmmla z0.s, z2.s, z3.s
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, c7_a
    ld1w {z0.s}, p0/z, [x1]
    ADDR x1, c7_n
    ld1w {z2.s}, p0/z, [x1]
    ADDR x1, c7_m
    ld1w {z3.s}, p0/z, [x1]
    fmmla z0.s, z2.s, z3.s
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, c8_a
    ld1d {z0.d}, p0/z, [x1]
    ADDR x1, c8_n
    ld1d {z2.d}, p0/z, [x1]
    ADDR x1, c8_m
    ld1d {z3.d}, p0/z, [x1]
    fmmla z0.d, z2.d, z3.d
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, c9_a
    ld1d {z0.d}, p0/z, [x1]
    ADDR x1, c9_n
    ld1d {z2.d}, p0/z, [x1]
    ADDR x1, c9_m
    ld1d {z3.d}, p0/z, [x1]
    fmmla z0.d, z2.d, z3.d
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    mov x0, sp
    ADDR x10, expected
    mov x12, #10
check_loop:
    ld1b {z0.b}, p0/z, [x0]
    ld1b {z1.b}, p0/z, [x10]
    cmpne p2.b, p0/z, z0.b, z1.b
    ptest p0, p2.b
    b.ne fail
    add x0, x0, #16
    add x10, x10, #16
    subs x12, x12, #1
    b.ne check_loop
    add sp, sp, #160
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #70
    mov x8, #94
    svc #0
.section .data
.balign 64
c0_a: .word 0x3f800000,0x40000000,0x40400000,0x40800000
c0_n: .word 0x3f800000,0x40000000,0x40400000,0x40800000
c0_m: .word 0x40000000,0x40400000,0x40800000,0x40a00000
c1_a: .word 0x3f200000,0xbfb00000,0x40180000,0x40680000
c1_n: .word 0x3fa00000,0x40200000,0xbf400000,0x40800000
c1_m: .word 0x3fc00000,0x3e800000,0xc0000000,0x40400000
c2_a: .word 0xbf400000,0x3f800000,0x40100000,0xc0300000
c2_n: .word 0x3f000000,0x40800000,0x3fc00000,0xc0200000
c2_m: .word 0x40400000,0xbf800000,0x40200000,0x3f000000
c3_a: .word 0x3fb80000,0xbe000000,0x408c0000,0x40180000
c3_n: .word 0x40000000,0xbfc00000,0x3e800000,0x3f800000
c3_m: .word 0x3f400000,0x40400000,0xbf000000,0x40200000
c4_a: .word 0x3fc00000,0x40200000,0x40600000,0x40900000
c4_n: .word 0x3f800000,0x40000000,0x40400000,0x40800000
c4_m: .word 0x40000000,0x40400000,0x40800000,0x40a00000
c5_a: .word 0x3f900000,0xbf600000,0x40380000,0x40840000
c5_n: .word 0x3fa00000,0x40200000,0xbf400000,0x40800000
c5_m: .word 0x3fc00000,0x3e800000,0xc0000000,0x40400000
c6_a: .word 0xbe800000,0x3fc00000,0x40300000,0xc0100000
c6_n: .word 0x3f000000,0x40800000,0x3fc00000,0xc0200000
c6_m: .word 0x40400000,0xbf800000,0x40200000,0x3f000000
c7_a: .word 0x3ff80000,0x3ec00000,0x409c0000,0x40380000
c7_n: .word 0x40000000,0xbfc00000,0x3e800000,0x3f800000
c7_m: .word 0x3f400000,0x40400000,0xbf000000,0x40200000
c8_a: .quad 0x3ff0000000000000,0x4000000000000000
c8_n: .quad 0x4008000000000000,0x4010000000000000
c8_m: .quad 0x4014000000000000,0x4018000000000000
c9_a: .quad 0xbff8000000000000,0x3fe0000000000000
c9_n: .quad 0x4000000000000000,0xc000000000000000
c9_m: .quad 0x3ff0000000000000,0x4008000000000000
.balign 16
expected: .byte 0,0,16,65,0,0,128,65,0,0,168,65,0,0,16,66,0,0,72,64,0,0,104,64,0,0,16,64,0,0,137,65,0,0,80,192,0,0,136,64,0,0,20,65,0,0,128,190,0,0,200,191,0,0,156,192,0,0,242,64,0,0,152,64,0,0,24,65,0,0,132,65,0,0,172,65,0,0,18,66,0,0,104,64,0,0,132,64,0,0,48,64,0,0,141,65,0,0,48,192,0,0,152,64,0,0,28,65,0,0,128,62,0,0,136,191,0,0,140,192,0,0,1,65,0,0,168,64,0,0,0,0,0,0,240,63,0,0,0,0,0,0,0,64,0,0,0,0,0,0,248,191,0,0,0,0,0,0,224,63
