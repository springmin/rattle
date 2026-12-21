// SPDX-License-Identifier: Apache-2.0
// SVE MAD/MSB multiply-add/subtract to multiplicand at VL=128.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECK off, label
    add x0, sp, #\off
    ADDR x10, \label
    ld1b {z1.b}, p1/z, [x0]
    ld1b {z2.b}, p1/z, [x10]
    cmpne p2.b, p1/z, z1.b, z2.b
    ptest p1, p2.b
    b.ne fail
.endm
_start:
    sub sp, sp, #8192
    ptrue p1.b
    ptrue p0.b
    ADDR x10, z0dn
    ld1b {z0.b}, p1/z, [x10]
    ADDR x10, z0m
    ld1b {z1.b}, p1/z, [x10]
    ADDR x10, z0a
    ld1b {z2.b}, p1/z, [x10]
    mad z0.b, p0/m, z1.b, z2.b
    add x9, sp, #0
    st1b {z0.b}, p1, [x9]
    mov x2, #5
    whilelt p0.b, xzr, x2
    ADDR x10, z1dn
    ld1b {z0.b}, p1/z, [x10]
    ADDR x10, z1m
    ld1b {z1.b}, p1/z, [x10]
    ADDR x10, z1a
    ld1b {z2.b}, p1/z, [x10]
    mad z0.b, p0/m, z1.b, z2.b
    add x9, sp, #16
    st1b {z0.b}, p1, [x9]
    ptrue p0.b
    ADDR x10, z2dn
    ld1b {z0.b}, p1/z, [x10]
    ADDR x10, z2m
    ld1b {z1.b}, p1/z, [x10]
    ADDR x10, z2a
    ld1b {z2.b}, p1/z, [x10]
    msb z0.b, p0/m, z1.b, z2.b
    add x9, sp, #32
    st1b {z0.b}, p1, [x9]
    mov x2, #5
    whilelt p0.b, xzr, x2
    ADDR x10, z3dn
    ld1b {z0.b}, p1/z, [x10]
    ADDR x10, z3m
    ld1b {z1.b}, p1/z, [x10]
    ADDR x10, z3a
    ld1b {z2.b}, p1/z, [x10]
    msb z0.b, p0/m, z1.b, z2.b
    add x9, sp, #48
    st1b {z0.b}, p1, [x9]
    ptrue p0.h
    ADDR x10, z4dn
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, z4m
    ld1h {z1.h}, p1/z, [x10]
    ADDR x10, z4a
    ld1h {z2.h}, p1/z, [x10]
    mad z0.h, p0/m, z1.h, z2.h
    add x9, sp, #64
    st1h {z0.h}, p1, [x9]
    mov x2, #3
    whilelt p0.h, xzr, x2
    ADDR x10, z5dn
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, z5m
    ld1h {z1.h}, p1/z, [x10]
    ADDR x10, z5a
    ld1h {z2.h}, p1/z, [x10]
    mad z0.h, p0/m, z1.h, z2.h
    add x9, sp, #80
    st1h {z0.h}, p1, [x9]
    ptrue p0.h
    ADDR x10, z6dn
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, z6m
    ld1h {z1.h}, p1/z, [x10]
    ADDR x10, z6a
    ld1h {z2.h}, p1/z, [x10]
    msb z0.h, p0/m, z1.h, z2.h
    add x9, sp, #96
    st1h {z0.h}, p1, [x9]
    mov x2, #3
    whilelt p0.h, xzr, x2
    ADDR x10, z7dn
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, z7m
    ld1h {z1.h}, p1/z, [x10]
    ADDR x10, z7a
    ld1h {z2.h}, p1/z, [x10]
    msb z0.h, p0/m, z1.h, z2.h
    add x9, sp, #112
    st1h {z0.h}, p1, [x9]
    ptrue p0.s
    ADDR x10, z8dn
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, z8m
    ld1w {z1.s}, p1/z, [x10]
    ADDR x10, z8a
    ld1w {z2.s}, p1/z, [x10]
    mad z0.s, p0/m, z1.s, z2.s
    add x9, sp, #128
    st1w {z0.s}, p1, [x9]
    mov x2, #2
    whilelt p0.s, xzr, x2
    ADDR x10, z9dn
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, z9m
    ld1w {z1.s}, p1/z, [x10]
    ADDR x10, z9a
    ld1w {z2.s}, p1/z, [x10]
    mad z0.s, p0/m, z1.s, z2.s
    add x9, sp, #144
    st1w {z0.s}, p1, [x9]
    ptrue p0.s
    ADDR x10, z10dn
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, z10m
    ld1w {z1.s}, p1/z, [x10]
    ADDR x10, z10a
    ld1w {z2.s}, p1/z, [x10]
    msb z0.s, p0/m, z1.s, z2.s
    add x9, sp, #160
    st1w {z0.s}, p1, [x9]
    mov x2, #2
    whilelt p0.s, xzr, x2
    ADDR x10, z11dn
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, z11m
    ld1w {z1.s}, p1/z, [x10]
    ADDR x10, z11a
    ld1w {z2.s}, p1/z, [x10]
    msb z0.s, p0/m, z1.s, z2.s
    add x9, sp, #176
    st1w {z0.s}, p1, [x9]
    ptrue p0.d
    ADDR x10, z12dn
    ld1d {z0.d}, p1/z, [x10]
    ADDR x10, z12m
    ld1d {z1.d}, p1/z, [x10]
    ADDR x10, z12a
    ld1d {z2.d}, p1/z, [x10]
    mad z0.d, p0/m, z1.d, z2.d
    add x9, sp, #192
    st1d {z0.d}, p1, [x9]
    mov x2, #1
    whilelt p0.d, xzr, x2
    ADDR x10, z13dn
    ld1d {z0.d}, p1/z, [x10]
    ADDR x10, z13m
    ld1d {z1.d}, p1/z, [x10]
    ADDR x10, z13a
    ld1d {z2.d}, p1/z, [x10]
    mad z0.d, p0/m, z1.d, z2.d
    add x9, sp, #208
    st1d {z0.d}, p1, [x9]
    ptrue p0.d
    ADDR x10, z14dn
    ld1d {z0.d}, p1/z, [x10]
    ADDR x10, z14m
    ld1d {z1.d}, p1/z, [x10]
    ADDR x10, z14a
    ld1d {z2.d}, p1/z, [x10]
    msb z0.d, p0/m, z1.d, z2.d
    add x9, sp, #224
    st1d {z0.d}, p1, [x9]
    mov x2, #1
    whilelt p0.d, xzr, x2
    ADDR x10, z15dn
    ld1d {z0.d}, p1/z, [x10]
    ADDR x10, z15m
    ld1d {z1.d}, p1/z, [x10]
    ADDR x10, z15a
    ld1d {z2.d}, p1/z, [x10]
    msb z0.d, p0/m, z1.d, z2.d
    add x9, sp, #240
    st1d {z0.d}, p1, [x9]
    CHECK 0, exp_0
    CHECK 16, exp_1
    CHECK 32, exp_2
    CHECK 48, exp_3
    CHECK 64, exp_4
    CHECK 80, exp_5
    CHECK 96, exp_6
    CHECK 112, exp_7
    CHECK 128, exp_8
    CHECK 144, exp_9
    CHECK 160, exp_10
    CHECK 176, exp_11
    CHECK 192, exp_12
    CHECK 208, exp_13
    CHECK 224, exp_14
    CHECK 240, exp_15
    add sp, sp, #8192
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #70
    mov x8, #94
    svc #0
.section .data
.balign 16
z0dn: .byte 0,1,127,128,255,16,254,85,51,170,1,128,127,254,2,129
.balign 16
z0m: .byte 1,2,3,4,255,32,254,3,7,129,127,2,255,17,3,64
.balign 16
z0a: .byte 0,16,128,127,1,128,255,0,85,170,0,127,128,1,254,32
.balign 16
exp_0: .byte 0,18,253,127,2,128,3,255,186,84,127,127,1,223,4,96
.balign 16
z1dn: .byte 0,1,127,128,255,16,254,85,51,170,1,128,127,254,2,129
.balign 16
z1m: .byte 1,2,3,4,255,32,254,3,7,129,127,2,255,17,3,64
.balign 16
z1a: .byte 0,16,128,127,1,128,255,0,85,170,0,127,128,1,254,32
.balign 16
exp_1: .byte 0,18,253,127,2,16,254,85,51,170,1,128,127,254,2,129
.balign 16
z2dn: .byte 0,1,127,128,255,16,254,85,51,170,1,128,127,254,2,129
.balign 16
z2m: .byte 1,2,3,4,255,32,254,3,7,129,127,2,255,17,3,64
.balign 16
z2a: .byte 0,16,128,127,1,128,255,0,85,170,0,127,128,1,254,32
.balign 16
exp_2: .byte 0,14,3,127,0,128,251,1,240,0,129,127,255,35,248,224
.balign 16
z3dn: .byte 0,1,127,128,255,16,254,85,51,170,1,128,127,254,2,129
.balign 16
z3m: .byte 1,2,3,4,255,32,254,3,7,129,127,2,255,17,3,64
.balign 16
z3a: .byte 0,16,128,127,1,128,255,0,85,170,0,127,128,1,254,32
.balign 16
exp_3: .byte 0,14,3,127,0,16,254,85,51,170,1,128,127,254,2,129
.balign 16
z4dn: .byte 0,0,1,0,255,127,0,128,255,255,52,18,220,254,170,85
.balign 16
z4m: .byte 1,0,2,0,3,0,4,0,255,255,32,0,254,255,3,0
.balign 16
z4a: .byte 0,0,16,0,0,128,255,127,1,0,0,128,255,255,0,0
.balign 16
exp_4: .byte 0,0,18,0,253,255,255,127,2,0,128,198,71,2,254,0
.balign 16
z5dn: .byte 0,0,1,0,255,127,0,128,255,255,52,18,220,254,170,85
.balign 16
z5m: .byte 1,0,2,0,3,0,4,0,255,255,32,0,254,255,3,0
.balign 16
z5a: .byte 0,0,16,0,0,128,255,127,1,0,0,128,255,255,0,0
.balign 16
exp_5: .byte 0,0,18,0,253,255,0,128,255,255,52,18,220,254,170,85
.balign 16
z6dn: .byte 0,0,1,0,255,127,0,128,255,255,52,18,220,254,170,85
.balign 16
z6m: .byte 1,0,2,0,3,0,4,0,255,255,32,0,254,255,3,0
.balign 16
z6a: .byte 0,0,16,0,0,128,255,127,1,0,0,128,255,255,0,0
.balign 16
exp_6: .byte 0,0,14,0,3,0,255,127,0,0,128,57,183,253,2,255
.balign 16
z7dn: .byte 0,0,1,0,255,127,0,128,255,255,52,18,220,254,170,85
.balign 16
z7m: .byte 1,0,2,0,3,0,4,0,255,255,32,0,254,255,3,0
.balign 16
z7a: .byte 0,0,16,0,0,128,255,127,1,0,0,128,255,255,0,0
.balign 16
exp_7: .byte 0,0,14,0,3,0,0,128,255,255,52,18,220,254,170,85
.balign 16
z8dn: .byte 0,0,0,0,1,0,0,0,255,255,255,127,0,0,0,128
.balign 16
z8m: .byte 1,0,0,0,2,0,0,0,3,0,0,0,4,0,0,0
.balign 16
z8a: .byte 0,0,0,0,16,0,0,0,0,0,0,128,255,255,255,127
.balign 16
exp_8: .byte 0,0,0,0,18,0,0,0,253,255,255,255,255,255,255,127
.balign 16
z9dn: .byte 0,0,0,0,1,0,0,0,255,255,255,127,0,0,0,128
.balign 16
z9m: .byte 1,0,0,0,2,0,0,0,3,0,0,0,4,0,0,0
.balign 16
z9a: .byte 0,0,0,0,16,0,0,0,0,0,0,128,255,255,255,127
.balign 16
exp_9: .byte 0,0,0,0,18,0,0,0,255,255,255,127,0,0,0,128
.balign 16
z10dn: .byte 0,0,0,0,1,0,0,0,255,255,255,127,0,0,0,128
.balign 16
z10m: .byte 1,0,0,0,2,0,0,0,3,0,0,0,4,0,0,0
.balign 16
z10a: .byte 0,0,0,0,16,0,0,0,0,0,0,128,255,255,255,127
.balign 16
exp_10: .byte 0,0,0,0,14,0,0,0,3,0,0,0,255,255,255,127
.balign 16
z11dn: .byte 0,0,0,0,1,0,0,0,255,255,255,127,0,0,0,128
.balign 16
z11m: .byte 1,0,0,0,2,0,0,0,3,0,0,0,4,0,0,0
.balign 16
z11a: .byte 0,0,0,0,16,0,0,0,0,0,0,128,255,255,255,127
.balign 16
exp_11: .byte 0,0,0,0,14,0,0,0,255,255,255,127,0,0,0,128
.balign 16
z12dn: .byte 0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0
.balign 16
z12m: .byte 1,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0
.balign 16
z12a: .byte 0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0
.balign 16
exp_12: .byte 0,0,0,0,0,0,0,0,18,0,0,0,0,0,0,0
.balign 16
z13dn: .byte 0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0
.balign 16
z13m: .byte 1,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0
.balign 16
z13a: .byte 0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0
.balign 16
exp_13: .byte 0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0
.balign 16
z14dn: .byte 0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0
.balign 16
z14m: .byte 1,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0
.balign 16
z14a: .byte 0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0
.balign 16
exp_14: .byte 0,0,0,0,0,0,0,0,14,0,0,0,0,0,0,0
.balign 16
z15dn: .byte 0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0
.balign 16
z15m: .byte 1,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0
.balign 16
z15a: .byte 0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0
.balign 16
exp_15: .byte 0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0
.balign 16
