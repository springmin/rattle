// SPDX-License-Identifier: Apache-2.0
// SVE trigonometric FTSMUL/FTSSEL/FTMAD at VL=128.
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
    sub sp, sp, #16384
    ptrue p1.b
    ADDR x10, x0
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, y0
    ld1h {z1.h}, p1/z, [x10]
    ftsmul z2.h, z0.h, z1.h
    add x9, sp, #0
    st1h {z2.h}, p1, [x9]
    ADDR x10, x1
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, y1
    ld1h {z1.h}, p1/z, [x10]
    ftssel z2.h, z0.h, z1.h
    add x9, sp, #16
    st1h {z2.h}, p1, [x9]
    ADDR x10, x2
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, y2
    ld1h {z1.h}, p1/z, [x10]
    ftmad z0.h, z0.h, z1.h, #0
    add x9, sp, #32
    st1h {z0.h}, p1, [x9]
    ADDR x10, x3
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, y3
    ld1h {z1.h}, p1/z, [x10]
    ftmad z0.h, z0.h, z1.h, #1
    add x9, sp, #48
    st1h {z0.h}, p1, [x9]
    ADDR x10, x4
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, y4
    ld1h {z1.h}, p1/z, [x10]
    ftmad z0.h, z0.h, z1.h, #2
    add x9, sp, #64
    st1h {z0.h}, p1, [x9]
    ADDR x10, x5
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, y5
    ld1h {z1.h}, p1/z, [x10]
    ftmad z0.h, z0.h, z1.h, #3
    add x9, sp, #80
    st1h {z0.h}, p1, [x9]
    ADDR x10, x6
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, y6
    ld1h {z1.h}, p1/z, [x10]
    ftmad z0.h, z0.h, z1.h, #4
    add x9, sp, #96
    st1h {z0.h}, p1, [x9]
    ADDR x10, x7
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, y7
    ld1h {z1.h}, p1/z, [x10]
    ftmad z0.h, z0.h, z1.h, #5
    add x9, sp, #112
    st1h {z0.h}, p1, [x9]
    ADDR x10, x8
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, y8
    ld1h {z1.h}, p1/z, [x10]
    ftmad z0.h, z0.h, z1.h, #6
    add x9, sp, #128
    st1h {z0.h}, p1, [x9]
    ADDR x10, x9
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, y9
    ld1h {z1.h}, p1/z, [x10]
    ftmad z0.h, z0.h, z1.h, #7
    add x9, sp, #144
    st1h {z0.h}, p1, [x9]
    ADDR x10, x10
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, y10
    ld1h {z1.h}, p1/z, [x10]
    ftmad z0.h, z0.h, z1.h, #0
    add x9, sp, #160
    st1h {z0.h}, p1, [x9]
    ADDR x10, x11
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, y11
    ld1w {z1.s}, p1/z, [x10]
    ftsmul z2.s, z0.s, z1.s
    add x9, sp, #176
    st1w {z2.s}, p1, [x9]
    ADDR x10, x12
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, y12
    ld1w {z1.s}, p1/z, [x10]
    ftssel z2.s, z0.s, z1.s
    add x9, sp, #192
    st1w {z2.s}, p1, [x9]
    ADDR x10, x13
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, y13
    ld1w {z1.s}, p1/z, [x10]
    ftmad z0.s, z0.s, z1.s, #0
    add x9, sp, #208
    st1w {z0.s}, p1, [x9]
    ADDR x10, x14
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, y14
    ld1w {z1.s}, p1/z, [x10]
    ftmad z0.s, z0.s, z1.s, #1
    add x9, sp, #224
    st1w {z0.s}, p1, [x9]
    ADDR x10, x15
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, y15
    ld1w {z1.s}, p1/z, [x10]
    ftmad z0.s, z0.s, z1.s, #2
    add x9, sp, #240
    st1w {z0.s}, p1, [x9]
    ADDR x10, x16
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, y16
    ld1w {z1.s}, p1/z, [x10]
    ftmad z0.s, z0.s, z1.s, #3
    add x9, sp, #256
    st1w {z0.s}, p1, [x9]
    ADDR x10, x17
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, y17
    ld1w {z1.s}, p1/z, [x10]
    ftmad z0.s, z0.s, z1.s, #4
    add x9, sp, #272
    st1w {z0.s}, p1, [x9]
    ADDR x10, x18
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, y18
    ld1w {z1.s}, p1/z, [x10]
    ftmad z0.s, z0.s, z1.s, #5
    add x9, sp, #288
    st1w {z0.s}, p1, [x9]
    ADDR x10, x19
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, y19
    ld1w {z1.s}, p1/z, [x10]
    ftmad z0.s, z0.s, z1.s, #6
    add x9, sp, #304
    st1w {z0.s}, p1, [x9]
    ADDR x10, x20
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, y20
    ld1w {z1.s}, p1/z, [x10]
    ftmad z0.s, z0.s, z1.s, #7
    add x9, sp, #320
    st1w {z0.s}, p1, [x9]
    ADDR x10, x21
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, y21
    ld1w {z1.s}, p1/z, [x10]
    ftmad z0.s, z0.s, z1.s, #0
    add x9, sp, #336
    st1w {z0.s}, p1, [x9]
    ADDR x10, x22
    ld1d {z0.d}, p1/z, [x10]
    ADDR x10, y22
    ld1d {z1.d}, p1/z, [x10]
    ftsmul z2.d, z0.d, z1.d
    add x9, sp, #352
    st1d {z2.d}, p1, [x9]
    ADDR x10, x23
    ld1d {z0.d}, p1/z, [x10]
    ADDR x10, y23
    ld1d {z1.d}, p1/z, [x10]
    ftssel z2.d, z0.d, z1.d
    add x9, sp, #368
    st1d {z2.d}, p1, [x9]
    ADDR x10, x24
    ld1d {z0.d}, p1/z, [x10]
    ADDR x10, y24
    ld1d {z1.d}, p1/z, [x10]
    ftmad z0.d, z0.d, z1.d, #0
    add x9, sp, #384
    st1d {z0.d}, p1, [x9]
    ADDR x10, x25
    ld1d {z0.d}, p1/z, [x10]
    ADDR x10, y25
    ld1d {z1.d}, p1/z, [x10]
    ftmad z0.d, z0.d, z1.d, #1
    add x9, sp, #400
    st1d {z0.d}, p1, [x9]
    ADDR x10, x26
    ld1d {z0.d}, p1/z, [x10]
    ADDR x10, y26
    ld1d {z1.d}, p1/z, [x10]
    ftmad z0.d, z0.d, z1.d, #2
    add x9, sp, #416
    st1d {z0.d}, p1, [x9]
    ADDR x10, x27
    ld1d {z0.d}, p1/z, [x10]
    ADDR x10, y27
    ld1d {z1.d}, p1/z, [x10]
    ftmad z0.d, z0.d, z1.d, #3
    add x9, sp, #432
    st1d {z0.d}, p1, [x9]
    ADDR x10, x28
    ld1d {z0.d}, p1/z, [x10]
    ADDR x10, y28
    ld1d {z1.d}, p1/z, [x10]
    ftmad z0.d, z0.d, z1.d, #4
    add x9, sp, #448
    st1d {z0.d}, p1, [x9]
    ADDR x10, x29
    ld1d {z0.d}, p1/z, [x10]
    ADDR x10, y29
    ld1d {z1.d}, p1/z, [x10]
    ftmad z0.d, z0.d, z1.d, #5
    add x9, sp, #464
    st1d {z0.d}, p1, [x9]
    ADDR x10, x30
    ld1d {z0.d}, p1/z, [x10]
    ADDR x10, y30
    ld1d {z1.d}, p1/z, [x10]
    ftmad z0.d, z0.d, z1.d, #6
    add x9, sp, #480
    st1d {z0.d}, p1, [x9]
    ADDR x10, x31
    ld1d {z0.d}, p1/z, [x10]
    ADDR x10, y31
    ld1d {z1.d}, p1/z, [x10]
    ftmad z0.d, z0.d, z1.d, #7
    add x9, sp, #496
    st1d {z0.d}, p1, [x9]
    ADDR x10, x32
    ld1d {z0.d}, p1/z, [x10]
    ADDR x10, y32
    ld1d {z1.d}, p1/z, [x10]
    ftmad z0.d, z0.d, z1.d, #0
    add x9, sp, #512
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
    CHECK 256, exp_16
    CHECK 272, exp_17
    CHECK 288, exp_18
    CHECK 304, exp_19
    CHECK 320, exp_20
    CHECK 336, exp_21
    CHECK 352, exp_22
    CHECK 368, exp_23
    CHECK 384, exp_24
    CHECK 400, exp_25
    CHECK 416, exp_26
    CHECK 432, exp_27
    CHECK 448, exp_28
    CHECK 464, exp_29
    CHECK 480, exp_30
    CHECK 496, exp_31
    CHECK 512, exp_32
    add sp, sp, #16384
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #70
    mov x8, #94
    svc #0
.section .data
.balign 16
x0: .byte 0,60,0,188,0,64,0,192,0,56,0,184,0,62,0,190
.balign 16
y0: .byte 0,0,1,0,2,0,3,0,1,0,0,0,3,0,2,0
.balign 16
exp_0: .byte 0,60,0,188,0,68,0,196,0,180,0,52,128,192,128,64
.balign 16
x1: .byte 0,62,128,192,0,0,0,128,0,67,0,184,0,64,0,196
.balign 16
y1: .byte 0,0,1,0,2,0,3,0,4,0,5,0,6,0,7,0
.balign 16
exp_1: .byte 0,62,0,60,0,128,0,188,0,67,0,60,0,192,0,188
.balign 16
x2: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
y2: .byte 0,0,0,128,0,0,0,128,0,0,0,128,0,0,0,128
.balign 16
exp_2: .byte 0,60,0,60,0,60,0,60,0,60,0,60,0,60,0,60
.balign 16
x3: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
y3: .byte 0,0,0,128,0,0,0,128,0,0,0,128,0,0,0,128
.balign 16
exp_3: .byte 85,177,0,184,85,177,0,184,85,177,0,184,85,177,0,184
.balign 16
x4: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
y4: .byte 0,0,0,128,0,0,0,128,0,0,0,128,0,0,0,128
.balign 16
exp_4: .byte 48,32,58,41,48,32,58,41,48,32,58,41,48,32,58,41
.balign 16
x5: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
y5: .byte 0,0,0,128,0,0,0,128,0,0,0,128,0,0,0,128
.balign 16
exp_5: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
x6: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
y6: .byte 0,0,0,128,0,0,0,128,0,0,0,128,0,0,0,128
.balign 16
exp_6: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
x7: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
y7: .byte 0,0,0,128,0,0,0,128,0,0,0,128,0,0,0,128
.balign 16
exp_7: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
x8: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
y8: .byte 0,0,0,128,0,0,0,128,0,0,0,128,0,0,0,128
.balign 16
exp_8: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
x9: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
y9: .byte 0,0,0,128,0,0,0,128,0,0,0,128,0,0,0,128
.balign 16
exp_9: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
x10: .byte 0,56,0,180,0,60,0,64,0,56,0,180,0,60,0,64
.balign 16
y10: .byte 0,56,0,184,0,60,0,188,0,56,0,184,0,60,0,188
.balign 16
exp_10: .byte 0,61,0,59,0,64,0,66,0,61,0,59,0,64,0,66
.balign 16
x11: .byte 0,0,128,63,0,0,128,191,0,0,0,64,0,0,0,192
.balign 16
y11: .byte 0,0,0,0,1,0,0,0,2,0,0,0,3,0,0,0
.balign 16
exp_11: .byte 0,0,128,63,0,0,128,191,0,0,128,64,0,0,128,192
.balign 16
x12: .byte 0,0,192,63,0,0,16,192,0,0,0,0,0,0,0,128
.balign 16
y12: .byte 0,0,0,0,1,0,0,0,2,0,0,0,3,0,0,0
.balign 16
exp_12: .byte 0,0,192,63,0,0,128,63,0,0,0,128,0,0,128,191
.balign 16
x13: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
y13: .byte 0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128
.balign 16
exp_13: .byte 0,0,128,63,0,0,128,63,0,0,128,63,0,0,128,63
.balign 16
x14: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
y14: .byte 0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128
.balign 16
exp_14: .byte 171,170,42,190,0,0,0,191,171,170,42,190,0,0,0,191
.balign 16
x15: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
y15: .byte 0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128
.balign 16
exp_15: .byte 134,136,8,60,166,170,42,61,134,136,8,60,166,170,42,61
.balign 16
x16: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
y16: .byte 0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128
.balign 16
exp_16: .byte 185,8,80,185,5,7,182,186,185,8,80,185,5,7,182,186
.balign 16
x17: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
y17: .byte 0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128
.balign 16
exp_17: .byte 109,157,54,54,204,55,205,55,109,157,54,54,204,55,205,55
.balign 16
x18: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
y18: .byte 0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128
.balign 16
exp_18: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
x19: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
y19: .byte 0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128
.balign 16
exp_19: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
x20: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
y20: .byte 0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128
.balign 16
exp_20: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
x21: .byte 0,0,0,63,0,0,128,190,0,0,128,63,0,0,0,64
.balign 16
y21: .byte 0,0,0,63,0,0,0,191,0,0,128,63,0,0,128,191
.balign 16
exp_21: .byte 0,0,160,63,0,0,96,63,0,0,0,64,0,0,64,64
.balign 16
x22: .byte 0,0,0,0,0,0,240,63,0,0,0,0,0,0,240,191
.balign 16
y22: .byte 0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0
.balign 16
exp_22: .byte 0,0,0,0,0,0,240,63,0,0,0,0,0,0,240,191
.balign 16
x23: .byte 0,0,0,0,0,0,248,63,0,0,0,0,0,0,2,192
.balign 16
y23: .byte 0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0
.balign 16
exp_23: .byte 0,0,0,0,0,0,248,63,0,0,0,0,0,0,240,63
.balign 16
x24: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
y24: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128
.balign 16
exp_24: .byte 0,0,0,0,0,0,240,63,0,0,0,0,0,0,240,63
.balign 16
x25: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
y25: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128
.balign 16
exp_25: .byte 67,85,85,85,85,85,197,191,0,0,0,0,0,0,224,191
.balign 16
x26: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
y26: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128
.balign 16
exp_26: .byte 12,243,16,17,17,17,129,63,54,85,85,85,85,85,165,63
.balign 16
x27: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
y27: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128
.balign 16
exp_27: .byte 198,47,185,25,160,1,42,191,11,58,193,22,108,193,86,191
.balign 16
x28: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
y28: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128
.balign 16
exp_28: .byte 43,210,243,81,227,29,199,62,216,232,177,25,160,1,250,62
.balign 16
x29: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
y29: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128
.balign 16
exp_29: .byte 145,123,15,182,226,229,90,190,104,244,130,114,79,126,146,190
.balign 16
x30: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
y30: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128
.balign 16
exp_30: .byte 47,85,104,136,64,216,229,61,19,27,100,210,150,238,33,62
.balign 16
x31: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
y31: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128
.balign 16
exp_31: .byte 0,0,0,0,0,0,0,0,1,180,251,128,99,247,168,189
.balign 16
x32: .byte 0,0,0,0,0,0,224,63,0,0,0,0,0,0,208,191
.balign 16
y32: .byte 0,0,0,0,0,0,224,63,0,0,0,0,0,0,224,191
.balign 16
exp_32: .byte 0,0,0,0,0,0,244,63,0,0,0,0,0,0,236,63
.balign 16
