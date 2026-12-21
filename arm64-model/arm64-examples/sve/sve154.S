// SPDX-License-Identifier: Apache-2.0
// SVE PTRUE pattern semantics (POW2/VLn/MUL3/MUL4/ALL) at VL=256.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECK off, label, n
    add x0, sp, #\off
    ADDR x10, \label
    ld1b {z1.b}, p1/z, [x0]
    ld1b {z2.b}, p1/z, [x10]
    cmpne p2.b, p1/z, z1.b, z2.b
    ptest p1, p2.b
    b.ne fail
.endm
_start:
    sub sp, sp, #4096
    ptrue p1.b
    ptrue p0.b, all
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #0
    st1b {z0.b}, p1, [x9]
    ptrue p0.b, pow2
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #32
    st1b {z0.b}, p1, [x9]
    ptrue p0.b, vl1
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #64
    st1b {z0.b}, p1, [x9]
    ptrue p0.b, vl2
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #96
    st1b {z0.b}, p1, [x9]
    ptrue p0.b, vl3
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #128
    st1b {z0.b}, p1, [x9]
    ptrue p0.b, vl4
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #160
    st1b {z0.b}, p1, [x9]
    ptrue p0.b, vl5
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #192
    st1b {z0.b}, p1, [x9]
    ptrue p0.b, vl6
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #224
    st1b {z0.b}, p1, [x9]
    ptrue p0.b, vl7
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #256
    st1b {z0.b}, p1, [x9]
    ptrue p0.b, vl8
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #288
    st1b {z0.b}, p1, [x9]
    ptrue p0.b, vl16
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #320
    st1b {z0.b}, p1, [x9]
    ptrue p0.b, vl32
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #352
    st1b {z0.b}, p1, [x9]
    ptrue p0.b, vl64
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #384
    st1b {z0.b}, p1, [x9]
    ptrue p0.b, vl128
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #416
    st1b {z0.b}, p1, [x9]
    ptrue p0.b, vl256
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #448
    st1b {z0.b}, p1, [x9]
    ptrue p0.b, mul4
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #480
    st1b {z0.b}, p1, [x9]
    ptrue p0.b, mul3
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #512
    st1b {z0.b}, p1, [x9]
    ptrue p0.h, all
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #544
    st1b {z0.b}, p1, [x9]
    ptrue p0.h, pow2
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #576
    st1b {z0.b}, p1, [x9]
    ptrue p0.h, vl1
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #608
    st1b {z0.b}, p1, [x9]
    ptrue p0.h, vl2
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #640
    st1b {z0.b}, p1, [x9]
    ptrue p0.h, vl3
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #672
    st1b {z0.b}, p1, [x9]
    ptrue p0.h, vl5
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #704
    st1b {z0.b}, p1, [x9]
    ptrue p0.h, vl8
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #736
    st1b {z0.b}, p1, [x9]
    ptrue p0.h, vl16
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #768
    st1b {z0.b}, p1, [x9]
    ptrue p0.h, vl64
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #800
    st1b {z0.b}, p1, [x9]
    ptrue p0.h, mul3
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #832
    st1b {z0.b}, p1, [x9]
    ptrue p0.h, mul4
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #864
    st1b {z0.b}, p1, [x9]
    ptrue p0.s, all
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #896
    st1b {z0.b}, p1, [x9]
    ptrue p0.s, pow2
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #928
    st1b {z0.b}, p1, [x9]
    ptrue p0.s, vl1
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #960
    st1b {z0.b}, p1, [x9]
    ptrue p0.s, vl2
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #992
    st1b {z0.b}, p1, [x9]
    ptrue p0.s, vl3
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #1024
    st1b {z0.b}, p1, [x9]
    ptrue p0.s, vl4
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #1056
    st1b {z0.b}, p1, [x9]
    ptrue p0.s, vl8
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #1088
    st1b {z0.b}, p1, [x9]
    ptrue p0.s, vl16
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #1120
    st1b {z0.b}, p1, [x9]
    ptrue p0.s, vl64
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #1152
    st1b {z0.b}, p1, [x9]
    ptrue p0.s, mul3
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #1184
    st1b {z0.b}, p1, [x9]
    ptrue p0.s, mul4
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #1216
    st1b {z0.b}, p1, [x9]
    ptrue p0.d, all
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #1248
    st1b {z0.b}, p1, [x9]
    ptrue p0.d, pow2
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #1280
    st1b {z0.b}, p1, [x9]
    ptrue p0.d, vl1
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #1312
    st1b {z0.b}, p1, [x9]
    ptrue p0.d, vl2
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #1344
    st1b {z0.b}, p1, [x9]
    ptrue p0.d, vl3
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #1376
    st1b {z0.b}, p1, [x9]
    ptrue p0.d, vl4
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #1408
    st1b {z0.b}, p1, [x9]
    ptrue p0.d, vl8
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #1440
    st1b {z0.b}, p1, [x9]
    ptrue p0.d, vl16
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #1472
    st1b {z0.b}, p1, [x9]
    ptrue p0.d, mul3
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #1504
    st1b {z0.b}, p1, [x9]
    ptrue p0.d, mul4
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #1536
    st1b {z0.b}, p1, [x9]
    CHECK 0, exp_0, 32
    CHECK 32, exp_1, 32
    CHECK 64, exp_2, 32
    CHECK 96, exp_3, 32
    CHECK 128, exp_4, 32
    CHECK 160, exp_5, 32
    CHECK 192, exp_6, 32
    CHECK 224, exp_7, 32
    CHECK 256, exp_8, 32
    CHECK 288, exp_9, 32
    CHECK 320, exp_10, 32
    CHECK 352, exp_11, 32
    CHECK 384, exp_12, 32
    CHECK 416, exp_13, 32
    CHECK 448, exp_14, 32
    CHECK 480, exp_15, 32
    CHECK 512, exp_16, 32
    CHECK 544, exp_17, 32
    CHECK 576, exp_18, 32
    CHECK 608, exp_19, 32
    CHECK 640, exp_20, 32
    CHECK 672, exp_21, 32
    CHECK 704, exp_22, 32
    CHECK 736, exp_23, 32
    CHECK 768, exp_24, 32
    CHECK 800, exp_25, 32
    CHECK 832, exp_26, 32
    CHECK 864, exp_27, 32
    CHECK 896, exp_28, 32
    CHECK 928, exp_29, 32
    CHECK 960, exp_30, 32
    CHECK 992, exp_31, 32
    CHECK 1024, exp_32, 32
    CHECK 1056, exp_33, 32
    CHECK 1088, exp_34, 32
    CHECK 1120, exp_35, 32
    CHECK 1152, exp_36, 32
    CHECK 1184, exp_37, 32
    CHECK 1216, exp_38, 32
    CHECK 1248, exp_39, 32
    CHECK 1280, exp_40, 32
    CHECK 1312, exp_41, 32
    CHECK 1344, exp_42, 32
    CHECK 1376, exp_43, 32
    CHECK 1408, exp_44, 32
    CHECK 1440, exp_45, 32
    CHECK 1472, exp_46, 32
    CHECK 1504, exp_47, 32
    CHECK 1536, exp_48, 32
    add sp, sp, #4096
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #70
    mov x8, #94
    svc #0
.section .data
.balign 16
exp_0: .byte 1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1
.balign 16
exp_1: .byte 1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1
.balign 16
exp_2: .byte 1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_3: .byte 1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_4: .byte 1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_5: .byte 1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_6: .byte 1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_7: .byte 1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_8: .byte 1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_9: .byte 1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_10: .byte 1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_11: .byte 1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1
.balign 16
exp_12: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_13: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_14: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_15: .byte 1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1
.balign 16
exp_16: .byte 1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0
.balign 16
exp_17: .byte 1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0
.balign 16
exp_18: .byte 1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0
.balign 16
exp_19: .byte 1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_20: .byte 1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_21: .byte 1,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_22: .byte 1,0,1,0,1,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_23: .byte 1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_24: .byte 1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0
.balign 16
exp_25: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_26: .byte 1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0
.balign 16
exp_27: .byte 1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0
.balign 16
exp_28: .byte 1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0
.balign 16
exp_29: .byte 1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0
.balign 16
exp_30: .byte 1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_31: .byte 1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_32: .byte 1,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_33: .byte 1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_34: .byte 1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0
.balign 16
exp_35: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_36: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_37: .byte 1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_38: .byte 1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0
.balign 16
exp_39: .byte 1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0
.balign 16
exp_40: .byte 1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0
.balign 16
exp_41: .byte 1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_42: .byte 1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_43: .byte 1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_44: .byte 1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0
.balign 16
exp_45: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_46: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_47: .byte 1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_48: .byte 1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0
.balign 16
