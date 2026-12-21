// SPDX-License-Identifier: Apache-2.0
// Strict single-rounding fused FP FMA / FTMAD edge cases at VL=128.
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
    ADDR x10, z00
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, z01
    ld1h {z1.h}, p1/z, [x10]
    ADDR x10, z02
    ld1h {z2.h}, p1/z, [x10]
    fmla z0.h, p0/m, z1.h, z2.h
    add x9, sp, #0
    st1h {z0.h}, p1, [x9]
    ADDR x10, z10
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, z11
    ld1h {z1.h}, p1/z, [x10]
    ADDR x10, z12
    ld1h {z2.h}, p1/z, [x10]
    fmls z0.h, p0/m, z1.h, z2.h
    add x9, sp, #16
    st1h {z0.h}, p1, [x9]
    ADDR x10, z20
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, z21
    ld1h {z1.h}, p1/z, [x10]
    ADDR x10, z22
    ld1h {z2.h}, p1/z, [x10]
    fnmla z0.h, p0/m, z1.h, z2.h
    add x9, sp, #32
    st1h {z0.h}, p1, [x9]
    ADDR x10, z30
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, z31
    ld1h {z1.h}, p1/z, [x10]
    ADDR x10, z32
    ld1h {z2.h}, p1/z, [x10]
    fnmls z0.h, p0/m, z1.h, z2.h
    add x9, sp, #48
    st1h {z0.h}, p1, [x9]
    ADDR x10, z40
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, z41
    ld1h {z1.h}, p1/z, [x10]
    ADDR x10, z42
    ld1h {z2.h}, p1/z, [x10]
    fmad z0.h, p0/m, z1.h, z2.h
    add x9, sp, #64
    st1h {z0.h}, p1, [x9]
    ADDR x10, z50
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, z51
    ld1h {z1.h}, p1/z, [x10]
    ADDR x10, z52
    ld1h {z2.h}, p1/z, [x10]
    fmsb z0.h, p0/m, z1.h, z2.h
    add x9, sp, #80
    st1h {z0.h}, p1, [x9]
    ADDR x10, z60
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, z61
    ld1h {z1.h}, p1/z, [x10]
    ADDR x10, z62
    ld1h {z2.h}, p1/z, [x10]
    fnmad z0.h, p0/m, z1.h, z2.h
    add x9, sp, #96
    st1h {z0.h}, p1, [x9]
    ADDR x10, z70
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, z71
    ld1h {z1.h}, p1/z, [x10]
    ADDR x10, z72
    ld1h {z2.h}, p1/z, [x10]
    fnmsb z0.h, p0/m, z1.h, z2.h
    add x9, sp, #112
    st1h {z0.h}, p1, [x9]
    ADDR x10, z80
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, z81
    ld1h {z1.h}, p1/z, [x10]
    ftmad z0.h, z0.h, z1.h, #0
    add x9, sp, #128
    st1h {z0.h}, p1, [x9]
    ADDR x10, z90
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, z91
    ld1w {z1.s}, p1/z, [x10]
    ADDR x10, z92
    ld1w {z2.s}, p1/z, [x10]
    fmla z0.s, p0/m, z1.s, z2.s
    add x9, sp, #144
    st1w {z0.s}, p1, [x9]
    ADDR x10, z100
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, z101
    ld1w {z1.s}, p1/z, [x10]
    ADDR x10, z102
    ld1w {z2.s}, p1/z, [x10]
    fmls z0.s, p0/m, z1.s, z2.s
    add x9, sp, #160
    st1w {z0.s}, p1, [x9]
    ADDR x10, z110
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, z111
    ld1w {z1.s}, p1/z, [x10]
    ADDR x10, z112
    ld1w {z2.s}, p1/z, [x10]
    fnmla z0.s, p0/m, z1.s, z2.s
    add x9, sp, #176
    st1w {z0.s}, p1, [x9]
    ADDR x10, z120
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, z121
    ld1w {z1.s}, p1/z, [x10]
    ADDR x10, z122
    ld1w {z2.s}, p1/z, [x10]
    fnmls z0.s, p0/m, z1.s, z2.s
    add x9, sp, #192
    st1w {z0.s}, p1, [x9]
    ADDR x10, z130
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, z131
    ld1w {z1.s}, p1/z, [x10]
    ADDR x10, z132
    ld1w {z2.s}, p1/z, [x10]
    fmad z0.s, p0/m, z1.s, z2.s
    add x9, sp, #208
    st1w {z0.s}, p1, [x9]
    ADDR x10, z140
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, z141
    ld1w {z1.s}, p1/z, [x10]
    ADDR x10, z142
    ld1w {z2.s}, p1/z, [x10]
    fmsb z0.s, p0/m, z1.s, z2.s
    add x9, sp, #224
    st1w {z0.s}, p1, [x9]
    ADDR x10, z150
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, z151
    ld1w {z1.s}, p1/z, [x10]
    ADDR x10, z152
    ld1w {z2.s}, p1/z, [x10]
    fnmad z0.s, p0/m, z1.s, z2.s
    add x9, sp, #240
    st1w {z0.s}, p1, [x9]
    ADDR x10, z160
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, z161
    ld1w {z1.s}, p1/z, [x10]
    ADDR x10, z162
    ld1w {z2.s}, p1/z, [x10]
    fnmsb z0.s, p0/m, z1.s, z2.s
    add x9, sp, #256
    st1w {z0.s}, p1, [x9]
    ADDR x10, z170
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, z171
    ld1w {z1.s}, p1/z, [x10]
    ftmad z0.s, z0.s, z1.s, #0
    add x9, sp, #272
    st1w {z0.s}, p1, [x9]
    ADDR x10, z180
    ld1d {z0.d}, p1/z, [x10]
    ADDR x10, z181
    ld1d {z1.d}, p1/z, [x10]
    ADDR x10, z182
    ld1d {z2.d}, p1/z, [x10]
    fmla z0.d, p0/m, z1.d, z2.d
    add x9, sp, #288
    st1d {z0.d}, p1, [x9]
    ADDR x10, z190
    ld1d {z0.d}, p1/z, [x10]
    ADDR x10, z191
    ld1d {z1.d}, p1/z, [x10]
    ADDR x10, z192
    ld1d {z2.d}, p1/z, [x10]
    fmls z0.d, p0/m, z1.d, z2.d
    add x9, sp, #304
    st1d {z0.d}, p1, [x9]
    ADDR x10, z200
    ld1d {z0.d}, p1/z, [x10]
    ADDR x10, z201
    ld1d {z1.d}, p1/z, [x10]
    ADDR x10, z202
    ld1d {z2.d}, p1/z, [x10]
    fnmla z0.d, p0/m, z1.d, z2.d
    add x9, sp, #320
    st1d {z0.d}, p1, [x9]
    ADDR x10, z210
    ld1d {z0.d}, p1/z, [x10]
    ADDR x10, z211
    ld1d {z1.d}, p1/z, [x10]
    ADDR x10, z212
    ld1d {z2.d}, p1/z, [x10]
    fnmls z0.d, p0/m, z1.d, z2.d
    add x9, sp, #336
    st1d {z0.d}, p1, [x9]
    ADDR x10, z220
    ld1d {z0.d}, p1/z, [x10]
    ADDR x10, z221
    ld1d {z1.d}, p1/z, [x10]
    ADDR x10, z222
    ld1d {z2.d}, p1/z, [x10]
    fmad z0.d, p0/m, z1.d, z2.d
    add x9, sp, #352
    st1d {z0.d}, p1, [x9]
    ADDR x10, z230
    ld1d {z0.d}, p1/z, [x10]
    ADDR x10, z231
    ld1d {z1.d}, p1/z, [x10]
    ADDR x10, z232
    ld1d {z2.d}, p1/z, [x10]
    fmsb z0.d, p0/m, z1.d, z2.d
    add x9, sp, #368
    st1d {z0.d}, p1, [x9]
    ADDR x10, z240
    ld1d {z0.d}, p1/z, [x10]
    ADDR x10, z241
    ld1d {z1.d}, p1/z, [x10]
    ADDR x10, z242
    ld1d {z2.d}, p1/z, [x10]
    fnmad z0.d, p0/m, z1.d, z2.d
    add x9, sp, #384
    st1d {z0.d}, p1, [x9]
    ADDR x10, z250
    ld1d {z0.d}, p1/z, [x10]
    ADDR x10, z251
    ld1d {z1.d}, p1/z, [x10]
    ADDR x10, z252
    ld1d {z2.d}, p1/z, [x10]
    fnmsb z0.d, p0/m, z1.d, z2.d
    add x9, sp, #400
    st1d {z0.d}, p1, [x9]
    ADDR x10, z260
    ld1d {z0.d}, p1/z, [x10]
    ADDR x10, z261
    ld1d {z1.d}, p1/z, [x10]
    ftmad z0.d, z0.d, z1.d, #0
    add x9, sp, #416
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
z00: .byte 0,188,0,188,0,188,0,188,0,188,0,188,0,188,0,188
.balign 16
z01: .byte 1,60,1,60,1,60,1,60,1,60,1,60,1,60,1,60
.balign 16
z02: .byte 254,59,254,59,254,59,254,59,254,59,254,59,254,59,254,59
.balign 16
exp_0: .byte 16,128,16,128,16,128,16,128,16,128,16,128,16,128,16,128
.balign 16
z10: .byte 0,60,0,60,0,60,0,60,0,60,0,60,0,60,0,60
.balign 16
z11: .byte 1,60,1,60,1,60,1,60,1,60,1,60,1,60,1,60
.balign 16
z12: .byte 254,59,254,59,254,59,254,59,254,59,254,59,254,59,254,59
.balign 16
exp_1: .byte 16,0,16,0,16,0,16,0,16,0,16,0,16,0,16,0
.balign 16
z20: .byte 0,188,0,188,0,188,0,188,0,188,0,188,0,188,0,188
.balign 16
z21: .byte 1,60,1,60,1,60,1,60,1,60,1,60,1,60,1,60
.balign 16
z22: .byte 254,59,254,59,254,59,254,59,254,59,254,59,254,59,254,59
.balign 16
exp_2: .byte 16,0,16,0,16,0,16,0,16,0,16,0,16,0,16,0
.balign 16
z30: .byte 0,60,0,60,0,60,0,60,0,60,0,60,0,60,0,60
.balign 16
z31: .byte 1,60,1,60,1,60,1,60,1,60,1,60,1,60,1,60
.balign 16
z32: .byte 254,59,254,59,254,59,254,59,254,59,254,59,254,59,254,59
.balign 16
exp_3: .byte 16,128,16,128,16,128,16,128,16,128,16,128,16,128,16,128
.balign 16
z40: .byte 1,60,1,60,1,60,1,60,1,60,1,60,1,60,1,60
.balign 16
z41: .byte 254,59,254,59,254,59,254,59,254,59,254,59,254,59,254,59
.balign 16
z42: .byte 0,188,0,188,0,188,0,188,0,188,0,188,0,188,0,188
.balign 16
exp_4: .byte 16,128,16,128,16,128,16,128,16,128,16,128,16,128,16,128
.balign 16
z50: .byte 1,60,1,60,1,60,1,60,1,60,1,60,1,60,1,60
.balign 16
z51: .byte 254,59,254,59,254,59,254,59,254,59,254,59,254,59,254,59
.balign 16
z52: .byte 0,60,0,60,0,60,0,60,0,60,0,60,0,60,0,60
.balign 16
exp_5: .byte 16,0,16,0,16,0,16,0,16,0,16,0,16,0,16,0
.balign 16
z60: .byte 1,60,1,60,1,60,1,60,1,60,1,60,1,60,1,60
.balign 16
z61: .byte 254,59,254,59,254,59,254,59,254,59,254,59,254,59,254,59
.balign 16
z62: .byte 0,188,0,188,0,188,0,188,0,188,0,188,0,188,0,188
.balign 16
exp_6: .byte 16,0,16,0,16,0,16,0,16,0,16,0,16,0,16,0
.balign 16
z70: .byte 1,60,1,60,1,60,1,60,1,60,1,60,1,60,1,60
.balign 16
z71: .byte 254,59,254,59,254,59,254,59,254,59,254,59,254,59,254,59
.balign 16
z72: .byte 0,60,0,60,0,60,0,60,0,60,0,60,0,60,0,60
.balign 16
exp_7: .byte 16,128,16,128,16,128,16,128,16,128,16,128,16,128,16,128
.balign 16
z80: .byte 1,188,1,188,1,188,1,188,1,188,1,188,1,188,1,188
.balign 16
z81: .byte 254,59,254,59,254,59,254,59,254,59,254,59,254,59,254,59
.balign 16
exp_8: .byte 16,0,16,0,16,0,16,0,16,0,16,0,16,0,16,0
.balign 16
z90: .byte 0,0,128,191,0,0,128,191,0,0,128,191,0,0,128,191
.balign 16
z91: .byte 1,0,128,63,1,0,128,63,1,0,128,63,1,0,128,63
.balign 16
z92: .byte 254,255,127,63,254,255,127,63,254,255,127,63,254,255,127,63
.balign 16
exp_9: .byte 0,0,128,168,0,0,128,168,0,0,128,168,0,0,128,168
.balign 16
z100: .byte 0,0,128,63,0,0,128,63,0,0,128,63,0,0,128,63
.balign 16
z101: .byte 1,0,128,63,1,0,128,63,1,0,128,63,1,0,128,63
.balign 16
z102: .byte 254,255,127,63,254,255,127,63,254,255,127,63,254,255,127,63
.balign 16
exp_10: .byte 0,0,128,40,0,0,128,40,0,0,128,40,0,0,128,40
.balign 16
z110: .byte 0,0,128,191,0,0,128,191,0,0,128,191,0,0,128,191
.balign 16
z111: .byte 1,0,128,63,1,0,128,63,1,0,128,63,1,0,128,63
.balign 16
z112: .byte 254,255,127,63,254,255,127,63,254,255,127,63,254,255,127,63
.balign 16
exp_11: .byte 0,0,128,40,0,0,128,40,0,0,128,40,0,0,128,40
.balign 16
z120: .byte 0,0,128,63,0,0,128,63,0,0,128,63,0,0,128,63
.balign 16
z121: .byte 1,0,128,63,1,0,128,63,1,0,128,63,1,0,128,63
.balign 16
z122: .byte 254,255,127,63,254,255,127,63,254,255,127,63,254,255,127,63
.balign 16
exp_12: .byte 0,0,128,168,0,0,128,168,0,0,128,168,0,0,128,168
.balign 16
z130: .byte 1,0,128,63,1,0,128,63,1,0,128,63,1,0,128,63
.balign 16
z131: .byte 254,255,127,63,254,255,127,63,254,255,127,63,254,255,127,63
.balign 16
z132: .byte 0,0,128,191,0,0,128,191,0,0,128,191,0,0,128,191
.balign 16
exp_13: .byte 0,0,128,168,0,0,128,168,0,0,128,168,0,0,128,168
.balign 16
z140: .byte 1,0,128,63,1,0,128,63,1,0,128,63,1,0,128,63
.balign 16
z141: .byte 254,255,127,63,254,255,127,63,254,255,127,63,254,255,127,63
.balign 16
z142: .byte 0,0,128,63,0,0,128,63,0,0,128,63,0,0,128,63
.balign 16
exp_14: .byte 0,0,128,40,0,0,128,40,0,0,128,40,0,0,128,40
.balign 16
z150: .byte 1,0,128,63,1,0,128,63,1,0,128,63,1,0,128,63
.balign 16
z151: .byte 254,255,127,63,254,255,127,63,254,255,127,63,254,255,127,63
.balign 16
z152: .byte 0,0,128,191,0,0,128,191,0,0,128,191,0,0,128,191
.balign 16
exp_15: .byte 0,0,128,40,0,0,128,40,0,0,128,40,0,0,128,40
.balign 16
z160: .byte 1,0,128,63,1,0,128,63,1,0,128,63,1,0,128,63
.balign 16
z161: .byte 254,255,127,63,254,255,127,63,254,255,127,63,254,255,127,63
.balign 16
z162: .byte 0,0,128,63,0,0,128,63,0,0,128,63,0,0,128,63
.balign 16
exp_16: .byte 0,0,128,168,0,0,128,168,0,0,128,168,0,0,128,168
.balign 16
z170: .byte 1,0,128,191,1,0,128,191,1,0,128,191,1,0,128,191
.balign 16
z171: .byte 254,255,127,63,254,255,127,63,254,255,127,63,254,255,127,63
.balign 16
exp_17: .byte 0,0,128,40,0,0,128,40,0,0,128,40,0,0,128,40
.balign 16
z180: .byte 0,0,0,0,0,0,240,191,0,0,0,0,0,0,240,191
.balign 16
z181: .byte 1,0,0,0,0,0,240,63,1,0,0,0,0,0,240,63
.balign 16
z182: .byte 254,255,255,255,255,255,239,63,254,255,255,255,255,255,239,63
.balign 16
exp_18: .byte 0,0,0,0,0,0,112,185,0,0,0,0,0,0,112,185
.balign 16
z190: .byte 0,0,0,0,0,0,240,63,0,0,0,0,0,0,240,63
.balign 16
z191: .byte 1,0,0,0,0,0,240,63,1,0,0,0,0,0,240,63
.balign 16
z192: .byte 254,255,255,255,255,255,239,63,254,255,255,255,255,255,239,63
.balign 16
exp_19: .byte 0,0,0,0,0,0,112,57,0,0,0,0,0,0,112,57
.balign 16
z200: .byte 0,0,0,0,0,0,240,191,0,0,0,0,0,0,240,191
.balign 16
z201: .byte 1,0,0,0,0,0,240,63,1,0,0,0,0,0,240,63
.balign 16
z202: .byte 254,255,255,255,255,255,239,63,254,255,255,255,255,255,239,63
.balign 16
exp_20: .byte 0,0,0,0,0,0,112,57,0,0,0,0,0,0,112,57
.balign 16
z210: .byte 0,0,0,0,0,0,240,63,0,0,0,0,0,0,240,63
.balign 16
z211: .byte 1,0,0,0,0,0,240,63,1,0,0,0,0,0,240,63
.balign 16
z212: .byte 254,255,255,255,255,255,239,63,254,255,255,255,255,255,239,63
.balign 16
exp_21: .byte 0,0,0,0,0,0,112,185,0,0,0,0,0,0,112,185
.balign 16
z220: .byte 1,0,0,0,0,0,240,63,1,0,0,0,0,0,240,63
.balign 16
z221: .byte 254,255,255,255,255,255,239,63,254,255,255,255,255,255,239,63
.balign 16
z222: .byte 0,0,0,0,0,0,240,191,0,0,0,0,0,0,240,191
.balign 16
exp_22: .byte 0,0,0,0,0,0,112,185,0,0,0,0,0,0,112,185
.balign 16
z230: .byte 1,0,0,0,0,0,240,63,1,0,0,0,0,0,240,63
.balign 16
z231: .byte 254,255,255,255,255,255,239,63,254,255,255,255,255,255,239,63
.balign 16
z232: .byte 0,0,0,0,0,0,240,63,0,0,0,0,0,0,240,63
.balign 16
exp_23: .byte 0,0,0,0,0,0,112,57,0,0,0,0,0,0,112,57
.balign 16
z240: .byte 1,0,0,0,0,0,240,63,1,0,0,0,0,0,240,63
.balign 16
z241: .byte 254,255,255,255,255,255,239,63,254,255,255,255,255,255,239,63
.balign 16
z242: .byte 0,0,0,0,0,0,240,191,0,0,0,0,0,0,240,191
.balign 16
exp_24: .byte 0,0,0,0,0,0,112,57,0,0,0,0,0,0,112,57
.balign 16
z250: .byte 1,0,0,0,0,0,240,63,1,0,0,0,0,0,240,63
.balign 16
z251: .byte 254,255,255,255,255,255,239,63,254,255,255,255,255,255,239,63
.balign 16
z252: .byte 0,0,0,0,0,0,240,63,0,0,0,0,0,0,240,63
.balign 16
exp_25: .byte 0,0,0,0,0,0,112,185,0,0,0,0,0,0,112,185
.balign 16
z260: .byte 1,0,0,0,0,0,240,191,1,0,0,0,0,0,240,191
.balign 16
z261: .byte 254,255,255,255,255,255,239,63,254,255,255,255,255,255,239,63
.balign 16
exp_26: .byte 0,0,0,0,0,0,112,57,0,0,0,0,0,0,112,57
.balign 16
