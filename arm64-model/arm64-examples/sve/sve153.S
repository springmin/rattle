// SPDX-License-Identifier: Apache-2.0
// SVE PTRUE pattern semantics (POW2/VLn/MUL3/MUL4/ALL) at VL=128.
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
    add x9, sp, #16
    st1b {z0.b}, p1, [x9]
    ptrue p0.b, vl1
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #32
    st1b {z0.b}, p1, [x9]
    ptrue p0.b, vl2
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #48
    st1b {z0.b}, p1, [x9]
    ptrue p0.b, vl3
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #64
    st1b {z0.b}, p1, [x9]
    ptrue p0.b, vl4
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #80
    st1b {z0.b}, p1, [x9]
    ptrue p0.b, vl5
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #96
    st1b {z0.b}, p1, [x9]
    ptrue p0.b, vl6
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #112
    st1b {z0.b}, p1, [x9]
    ptrue p0.b, vl7
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #128
    st1b {z0.b}, p1, [x9]
    ptrue p0.b, vl8
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #144
    st1b {z0.b}, p1, [x9]
    ptrue p0.b, vl16
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #160
    st1b {z0.b}, p1, [x9]
    ptrue p0.b, vl32
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #176
    st1b {z0.b}, p1, [x9]
    ptrue p0.b, vl64
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #192
    st1b {z0.b}, p1, [x9]
    ptrue p0.b, vl128
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #208
    st1b {z0.b}, p1, [x9]
    ptrue p0.b, vl256
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #224
    st1b {z0.b}, p1, [x9]
    ptrue p0.b, mul4
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #240
    st1b {z0.b}, p1, [x9]
    ptrue p0.b, mul3
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #256
    st1b {z0.b}, p1, [x9]
    ptrue p0.h, all
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #272
    st1b {z0.b}, p1, [x9]
    ptrue p0.h, pow2
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #288
    st1b {z0.b}, p1, [x9]
    ptrue p0.h, vl1
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #304
    st1b {z0.b}, p1, [x9]
    ptrue p0.h, vl2
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #320
    st1b {z0.b}, p1, [x9]
    ptrue p0.h, vl3
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #336
    st1b {z0.b}, p1, [x9]
    ptrue p0.h, vl5
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #352
    st1b {z0.b}, p1, [x9]
    ptrue p0.h, vl8
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #368
    st1b {z0.b}, p1, [x9]
    ptrue p0.h, vl16
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #384
    st1b {z0.b}, p1, [x9]
    ptrue p0.h, vl64
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #400
    st1b {z0.b}, p1, [x9]
    ptrue p0.h, mul3
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #416
    st1b {z0.b}, p1, [x9]
    ptrue p0.h, mul4
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #432
    st1b {z0.b}, p1, [x9]
    ptrue p0.s, all
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #448
    st1b {z0.b}, p1, [x9]
    ptrue p0.s, pow2
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #464
    st1b {z0.b}, p1, [x9]
    ptrue p0.s, vl1
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #480
    st1b {z0.b}, p1, [x9]
    ptrue p0.s, vl2
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #496
    st1b {z0.b}, p1, [x9]
    ptrue p0.s, vl3
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #512
    st1b {z0.b}, p1, [x9]
    ptrue p0.s, vl4
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #528
    st1b {z0.b}, p1, [x9]
    ptrue p0.s, vl8
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #544
    st1b {z0.b}, p1, [x9]
    ptrue p0.s, vl16
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #560
    st1b {z0.b}, p1, [x9]
    ptrue p0.s, vl64
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #576
    st1b {z0.b}, p1, [x9]
    ptrue p0.s, mul3
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #592
    st1b {z0.b}, p1, [x9]
    ptrue p0.s, mul4
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #608
    st1b {z0.b}, p1, [x9]
    ptrue p0.d, all
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #624
    st1b {z0.b}, p1, [x9]
    ptrue p0.d, pow2
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #640
    st1b {z0.b}, p1, [x9]
    ptrue p0.d, vl1
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #656
    st1b {z0.b}, p1, [x9]
    ptrue p0.d, vl2
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #672
    st1b {z0.b}, p1, [x9]
    ptrue p0.d, vl3
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #688
    st1b {z0.b}, p1, [x9]
    ptrue p0.d, vl4
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #704
    st1b {z0.b}, p1, [x9]
    ptrue p0.d, vl8
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #720
    st1b {z0.b}, p1, [x9]
    ptrue p0.d, vl16
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #736
    st1b {z0.b}, p1, [x9]
    ptrue p0.d, mul3
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #752
    st1b {z0.b}, p1, [x9]
    ptrue p0.d, mul4
    mov z0.b, #0
    mov z0.b, p0/m, #1
    add x9, sp, #768
    st1b {z0.b}, p1, [x9]
    CHECK 0, exp_0, 16
    CHECK 16, exp_1, 16
    CHECK 32, exp_2, 16
    CHECK 48, exp_3, 16
    CHECK 64, exp_4, 16
    CHECK 80, exp_5, 16
    CHECK 96, exp_6, 16
    CHECK 112, exp_7, 16
    CHECK 128, exp_8, 16
    CHECK 144, exp_9, 16
    CHECK 160, exp_10, 16
    CHECK 176, exp_11, 16
    CHECK 192, exp_12, 16
    CHECK 208, exp_13, 16
    CHECK 224, exp_14, 16
    CHECK 240, exp_15, 16
    CHECK 256, exp_16, 16
    CHECK 272, exp_17, 16
    CHECK 288, exp_18, 16
    CHECK 304, exp_19, 16
    CHECK 320, exp_20, 16
    CHECK 336, exp_21, 16
    CHECK 352, exp_22, 16
    CHECK 368, exp_23, 16
    CHECK 384, exp_24, 16
    CHECK 400, exp_25, 16
    CHECK 416, exp_26, 16
    CHECK 432, exp_27, 16
    CHECK 448, exp_28, 16
    CHECK 464, exp_29, 16
    CHECK 480, exp_30, 16
    CHECK 496, exp_31, 16
    CHECK 512, exp_32, 16
    CHECK 528, exp_33, 16
    CHECK 544, exp_34, 16
    CHECK 560, exp_35, 16
    CHECK 576, exp_36, 16
    CHECK 592, exp_37, 16
    CHECK 608, exp_38, 16
    CHECK 624, exp_39, 16
    CHECK 640, exp_40, 16
    CHECK 656, exp_41, 16
    CHECK 672, exp_42, 16
    CHECK 688, exp_43, 16
    CHECK 704, exp_44, 16
    CHECK 720, exp_45, 16
    CHECK 736, exp_46, 16
    CHECK 752, exp_47, 16
    CHECK 768, exp_48, 16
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
exp_0: .byte 1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1
.balign 16
exp_1: .byte 1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1
.balign 16
exp_2: .byte 1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_3: .byte 1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_4: .byte 1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_5: .byte 1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_6: .byte 1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_7: .byte 1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_8: .byte 1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0
.balign 16
exp_9: .byte 1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0
.balign 16
exp_10: .byte 1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1
.balign 16
exp_11: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_12: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_13: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_14: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_15: .byte 1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1
.balign 16
exp_16: .byte 1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0
.balign 16
exp_17: .byte 1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0
.balign 16
exp_18: .byte 1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0
.balign 16
exp_19: .byte 1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_20: .byte 1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_21: .byte 1,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_22: .byte 1,0,1,0,1,0,1,0,1,0,0,0,0,0,0,0
.balign 16
exp_23: .byte 1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0
.balign 16
exp_24: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_25: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_26: .byte 1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,0
.balign 16
exp_27: .byte 1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0
.balign 16
exp_28: .byte 1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0
.balign 16
exp_29: .byte 1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0
.balign 16
exp_30: .byte 1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_31: .byte 1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_32: .byte 1,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0
.balign 16
exp_33: .byte 1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0
.balign 16
exp_34: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_35: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_36: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_37: .byte 1,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0
.balign 16
exp_38: .byte 1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0
.balign 16
exp_39: .byte 1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0
.balign 16
exp_40: .byte 1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0
.balign 16
exp_41: .byte 1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_42: .byte 1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0
.balign 16
exp_43: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_44: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_45: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_46: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_47: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_48: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
