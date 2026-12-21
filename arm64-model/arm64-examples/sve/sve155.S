// SPDX-License-Identifier: Apache-2.0
// SVE first-fault LDFF1 and non-fault LDNF1 loads at VL=128.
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
    sub sp, sp, #4096
    ptrue p1.b
    ADDR x8, memdata
    mov x7, #1
    mov x2, #2
    whilelt p0.b, xzr, x2

    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldff1b {z0.b}, p0/z, [x8]
    add x9, sp, #0
    st1b {z0.b}, p1, [x9]
    ptrue p0.b
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldff1b {z0.b}, p0/z, [x8, x7]
    add x9, sp, #16
    st1b {z0.b}, p1, [x9]
    ptrue p0.b
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldnf1b {z0.b}, p0/z, [x8]
    add x9, sp, #32
    st1b {z0.b}, p1, [x9]
    ptrue p0.b
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldnf1b {z0.b}, p0/z, [x8, #1, mul vl]
    add x9, sp, #48
    st1b {z0.b}, p1, [x9]
    mov x2, #2
    whilelt p0.h, xzr, x2

    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldff1h {z0.h}, p0/z, [x8]
    add x9, sp, #64
    st1b {z0.b}, p1, [x9]
    ptrue p0.h
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldff1h {z0.h}, p0/z, [x8, x7, lsl #1]
    add x9, sp, #80
    st1b {z0.b}, p1, [x9]
    ptrue p0.h
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldnf1h {z0.h}, p0/z, [x8]
    add x9, sp, #96
    st1b {z0.b}, p1, [x9]
    ptrue p0.h
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldnf1h {z0.h}, p0/z, [x8, #1, mul vl]
    add x9, sp, #112
    st1b {z0.b}, p1, [x9]
    mov x2, #2
    whilelt p0.s, xzr, x2

    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldff1w {z0.s}, p0/z, [x8]
    add x9, sp, #128
    st1b {z0.b}, p1, [x9]
    ptrue p0.s
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldff1w {z0.s}, p0/z, [x8, x7, lsl #2]
    add x9, sp, #144
    st1b {z0.b}, p1, [x9]
    ptrue p0.s
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldnf1w {z0.s}, p0/z, [x8]
    add x9, sp, #160
    st1b {z0.b}, p1, [x9]
    ptrue p0.s
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldnf1w {z0.s}, p0/z, [x8, #1, mul vl]
    add x9, sp, #176
    st1b {z0.b}, p1, [x9]
    mov x2, #2
    whilelt p0.d, xzr, x2

    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldff1d {z0.d}, p0/z, [x8]
    add x9, sp, #192
    st1b {z0.b}, p1, [x9]
    ptrue p0.d
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldff1d {z0.d}, p0/z, [x8, x7, lsl #3]
    add x9, sp, #208
    st1b {z0.b}, p1, [x9]
    ptrue p0.d
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldnf1d {z0.d}, p0/z, [x8]
    add x9, sp, #224
    st1b {z0.b}, p1, [x9]
    ptrue p0.d
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldnf1d {z0.d}, p0/z, [x8, #1, mul vl]
    add x9, sp, #240
    st1b {z0.b}, p1, [x9]
    mov x2, #2
    whilelt p0.s, xzr, x2

    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldff1b {z0.s}, p0/z, [x8]
    add x9, sp, #256
    st1b {z0.b}, p1, [x9]
    ptrue p0.s
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldff1b {z0.s}, p0/z, [x8, x7]
    add x9, sp, #272
    st1b {z0.b}, p1, [x9]
    ptrue p0.s
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldnf1b {z0.s}, p0/z, [x8]
    add x9, sp, #288
    st1b {z0.b}, p1, [x9]
    ptrue p0.s
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldnf1b {z0.s}, p0/z, [x8, #1, mul vl]
    add x9, sp, #304
    st1b {z0.b}, p1, [x9]
    mov x2, #2
    whilelt p0.d, xzr, x2

    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldff1b {z0.d}, p0/z, [x8]
    add x9, sp, #320
    st1b {z0.b}, p1, [x9]
    ptrue p0.d
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldff1b {z0.d}, p0/z, [x8, x7]
    add x9, sp, #336
    st1b {z0.b}, p1, [x9]
    ptrue p0.d
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldnf1b {z0.d}, p0/z, [x8]
    add x9, sp, #352
    st1b {z0.b}, p1, [x9]
    ptrue p0.d
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldnf1b {z0.d}, p0/z, [x8, #1, mul vl]
    add x9, sp, #368
    st1b {z0.b}, p1, [x9]
    mov x2, #2
    whilelt p0.s, xzr, x2

    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldff1h {z0.s}, p0/z, [x8]
    add x9, sp, #384
    st1b {z0.b}, p1, [x9]
    ptrue p0.s
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldff1h {z0.s}, p0/z, [x8, x7, lsl #1]
    add x9, sp, #400
    st1b {z0.b}, p1, [x9]
    ptrue p0.s
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldnf1h {z0.s}, p0/z, [x8]
    add x9, sp, #416
    st1b {z0.b}, p1, [x9]
    ptrue p0.s
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldnf1h {z0.s}, p0/z, [x8, #1, mul vl]
    add x9, sp, #432
    st1b {z0.b}, p1, [x9]
    mov x2, #2
    whilelt p0.d, xzr, x2

    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldff1h {z0.d}, p0/z, [x8]
    add x9, sp, #448
    st1b {z0.b}, p1, [x9]
    ptrue p0.d
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldff1h {z0.d}, p0/z, [x8, x7, lsl #1]
    add x9, sp, #464
    st1b {z0.b}, p1, [x9]
    ptrue p0.d
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldnf1h {z0.d}, p0/z, [x8]
    add x9, sp, #480
    st1b {z0.b}, p1, [x9]
    ptrue p0.d
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldnf1h {z0.d}, p0/z, [x8, #1, mul vl]
    add x9, sp, #496
    st1b {z0.b}, p1, [x9]
    mov x2, #2
    whilelt p0.d, xzr, x2

    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldff1w {z0.d}, p0/z, [x8]
    add x9, sp, #512
    st1b {z0.b}, p1, [x9]
    ptrue p0.d
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldff1w {z0.d}, p0/z, [x8, x7, lsl #2]
    add x9, sp, #528
    st1b {z0.b}, p1, [x9]
    ptrue p0.d
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldnf1w {z0.d}, p0/z, [x8]
    add x9, sp, #544
    st1b {z0.b}, p1, [x9]
    ptrue p0.d
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldnf1w {z0.d}, p0/z, [x8, #1, mul vl]
    add x9, sp, #560
    st1b {z0.b}, p1, [x9]
    mov x2, #2
    whilelt p0.s, xzr, x2

    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldff1sb {z0.s}, p0/z, [x8]
    add x9, sp, #576
    st1b {z0.b}, p1, [x9]
    ptrue p0.s
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldff1sb {z0.s}, p0/z, [x8, x7]
    add x9, sp, #592
    st1b {z0.b}, p1, [x9]
    ptrue p0.s
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldnf1sb {z0.s}, p0/z, [x8]
    add x9, sp, #608
    st1b {z0.b}, p1, [x9]
    ptrue p0.s
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldnf1sb {z0.s}, p0/z, [x8, #1, mul vl]
    add x9, sp, #624
    st1b {z0.b}, p1, [x9]
    mov x2, #2
    whilelt p0.d, xzr, x2

    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldff1sb {z0.d}, p0/z, [x8]
    add x9, sp, #640
    st1b {z0.b}, p1, [x9]
    ptrue p0.d
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldff1sb {z0.d}, p0/z, [x8, x7]
    add x9, sp, #656
    st1b {z0.b}, p1, [x9]
    ptrue p0.d
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldnf1sb {z0.d}, p0/z, [x8]
    add x9, sp, #672
    st1b {z0.b}, p1, [x9]
    ptrue p0.d
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldnf1sb {z0.d}, p0/z, [x8, #1, mul vl]
    add x9, sp, #688
    st1b {z0.b}, p1, [x9]
    mov x2, #2
    whilelt p0.s, xzr, x2

    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldff1sh {z0.s}, p0/z, [x8]
    add x9, sp, #704
    st1b {z0.b}, p1, [x9]
    ptrue p0.s
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldff1sh {z0.s}, p0/z, [x8, x7, lsl #1]
    add x9, sp, #720
    st1b {z0.b}, p1, [x9]
    ptrue p0.s
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldnf1sh {z0.s}, p0/z, [x8]
    add x9, sp, #736
    st1b {z0.b}, p1, [x9]
    ptrue p0.s
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldnf1sh {z0.s}, p0/z, [x8, #1, mul vl]
    add x9, sp, #752
    st1b {z0.b}, p1, [x9]
    mov x2, #2
    whilelt p0.d, xzr, x2

    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldff1sh {z0.d}, p0/z, [x8]
    add x9, sp, #768
    st1b {z0.b}, p1, [x9]
    ptrue p0.d
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldff1sh {z0.d}, p0/z, [x8, x7, lsl #1]
    add x9, sp, #784
    st1b {z0.b}, p1, [x9]
    ptrue p0.d
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldnf1sh {z0.d}, p0/z, [x8]
    add x9, sp, #800
    st1b {z0.b}, p1, [x9]
    ptrue p0.d
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldnf1sh {z0.d}, p0/z, [x8, #1, mul vl]
    add x9, sp, #816
    st1b {z0.b}, p1, [x9]
    mov x2, #2
    whilelt p0.d, xzr, x2

    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldff1sw {z0.d}, p0/z, [x8]
    add x9, sp, #832
    st1b {z0.b}, p1, [x9]
    ptrue p0.d
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldff1sw {z0.d}, p0/z, [x8, x7, lsl #2]
    add x9, sp, #848
    st1b {z0.b}, p1, [x9]
    ptrue p0.d
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldnf1sw {z0.d}, p0/z, [x8]
    add x9, sp, #864
    st1b {z0.b}, p1, [x9]
    ptrue p0.d
    ptrue p3.b
    ADDR x10, init
    ld1b {z0.b}, p3/z, [x10]
    ldnf1sw {z0.d}, p0/z, [x8, #1, mul vl]
    add x9, sp, #880
    st1b {z0.b}, p1, [x9]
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
    CHECK 528, exp_33
    CHECK 544, exp_34
    CHECK 560, exp_35
    CHECK 576, exp_36
    CHECK 592, exp_37
    CHECK 608, exp_38
    CHECK 624, exp_39
    CHECK 640, exp_40
    CHECK 656, exp_41
    CHECK 672, exp_42
    CHECK 688, exp_43
    CHECK 704, exp_44
    CHECK 720, exp_45
    CHECK 736, exp_46
    CHECK 752, exp_47
    CHECK 768, exp_48
    CHECK 784, exp_49
    CHECK 800, exp_50
    CHECK 816, exp_51
    CHECK 832, exp_52
    CHECK 848, exp_53
    CHECK 864, exp_54
    CHECK 880, exp_55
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
init: .byte 0x5a,0x5a,0x5a,0x5a,0x5a,0x5a,0x5a,0x5a,0x5a,0x5a,0x5a,0x5a,0x5a,0x5a,0x5a,0x5a
.balign 16
memdata: .byte 128,165,202,239,20,57,94,131,168,205,242,23,60,97,134,171,208,245,26,63,100,137,174,211,248,29,66,103,140,177,214,251,32,69,106,143,180,217,254,35,72,109,146,183,220,1,38,75,112,149,186,223,4,41,78,115,152,189,226,7,44,81,118,155,192,229,10,47,84,121,158,195,232,13,50,87,124,161,198,235,16,53,90,127,164,201,238,19,56,93,130,167,204,241,22,59,96,133,170,207,244,25,62,99,136,173,210,247,28,65,102,139,176,213,250,31,68,105,142,179,216,253,34,71,108,145,182,219,0,37,74,111,148,185,222,3,40,77,114,151,188,225,6,43,80,117,154,191,228,9,46,83,120,157,194,231,12,49,86,123,160,197,234,15,52,89,126,163,200,237,18,55,92,129,166,203,240,21,58,95,132,169,206,243,24,61,98,135,172,209,246,27,64,101,138,175,212,249,30,67,104,141,178,215,252,33,70,107,144,181,218,255,36,73,110,147,184,221,2,39,76,113,150,187,224,5,42,79,116,153,190,227,8,45,82,119,156,193,230,11,48,85,122,159,196,233,14,51,88,125,162,199,236,17,54,91,128,165,202,239,20,57,94,131,168,205,242,23,60,97,134,171,208,245,26,63,100,137,174,211,248,29,66,103,140,177,214,251,32,69,106,143,180,217,254,35,72,109,146,183,220,1,38,75,112,149,186,223,4,41,78,115,152,189,226,7,44,81,118,155,192,229,10,47,84,121,158,195,232,13,50,87,124,161,198,235,16,53,90,127,164,201,238,19,56,93,130,167,204,241,22,59,96,133,170,207,244,25,62,99,136,173,210,247,28,65,102,139,176,213,250,31,68,105,142,179,216,253,34,71,108,145,182,219,0,37,74,111,148,185,222,3,40,77,114,151,188,225,6,43,80,117,154,191,228,9,46,83,120,157,194,231,12,49,86,123,160,197,234,15,52,89,126,163,200,237,18,55,92,129,166,203,240,21,58,95,132,169,206,243,24,61,98,135,172,209,246,27,64,101,138,175,212,249,30,67,104,141,178,215,252,33,70,107,144,181,218,255,36,73,110,147,184,221,2,39,76,113,150,187,224,5,42,79,116,153,190,227,8,45,82,119,156,193,230,11,48,85,122,159,196,233,14,51,88,125,162,199,236,17,54,91,128,165,202,239,20,57,94,131,168,205,242,23,60,97,134,171,208,245,26,63,100,137,174,211,248,29,66,103,140,177,214,251,32,69,106,143,180,217,254,35,72,109,146,183,220,1,38,75,112,149,186,223,4,41,78,115,152,189,226,7,44,81,118,155,192,229,10,47,84,121,158,195,232,13,50,87,124,161,198,235,16,53,90,127,164,201,238,19,56,93,130,167,204,241,22,59,96,133,170,207,244,25,62,99,136,173,210,247,28,65,102,139,176,213,250,31,68,105,142,179,216,253,34,71,108,145,182,219,0,37,74,111,148,185,222,3,40,77,114,151,188,225,6,43,80,117,154,191,228,9,46,83,120,157,194,231,12,49,86,123,160,197,234,15,52,89,126,163,200,237,18,55,92,129,166,203,240,21,58,95,132,169,206,243,24,61,98,135,172,209,246,27,64,101,138,175,212,249,30,67,104,141,178,215,252,33,70,107,144,181,218,255,36,73,110,147,184,221,2,39,76,113,150,187,224,5,42,79,116,153,190,227,8,45,82,119,156,193,230,11,48,85,122,159,196,233,14,51,88,125,162,199,236,17,54,91,128,165,202,239,20,57,94,131,168,205,242,23,60,97,134,171,208,245,26,63,100,137,174,211,248,29,66,103,140,177,214,251,32,69,106,143,180,217,254,35,72,109,146,183,220,1,38,75,112,149,186,223,4,41,78,115,152,189,226,7,44,81,118,155,192,229,10,47,84,121,158,195,232,13,50,87,124,161,198,235,16,53,90,127,164,201,238,19,56,93,130,167,204,241,22,59,96,133,170,207,244,25,62,99,136,173,210,247,28,65,102,139,176,213,250,31,68,105,142,179,216,253,34,71,108,145,182,219,0,37,74,111,148,185,222,3,40,77,114,151,188,225,6,43,80,117,154,191,228,9,46,83,120,157,194,231,12,49,86,123,160,197,234,15,52,89,126,163,200,237,18,55,92,129,166,203,240,21,58,95,132,169,206,243,24,61,98,135,172,209,246,27,64,101,138,175,212,249,30,67,104,141,178,215,252,33,70,107,144,181,218,255,36,73,110,147,184,221,2,39,76,113,150,187,224,5,42,79,116,153,190,227,8,45,82,119,156,193,230,11,48,85,122,159,196,233,14,51,88,125,162,199,236,17,54,91
.balign 16
exp_0: .byte 128,165,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_1: .byte 165,202,239,20,57,94,131,168,205,242,23,60,97,134,171,208
.balign 16
exp_2: .byte 128,165,202,239,20,57,94,131,168,205,242,23,60,97,134,171
.balign 16
exp_3: .byte 208,245,26,63,100,137,174,211,248,29,66,103,140,177,214,251
.balign 16
exp_4: .byte 128,165,202,239,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_5: .byte 202,239,20,57,94,131,168,205,242,23,60,97,134,171,208,245
.balign 16
exp_6: .byte 128,165,202,239,20,57,94,131,168,205,242,23,60,97,134,171
.balign 16
exp_7: .byte 208,245,26,63,100,137,174,211,248,29,66,103,140,177,214,251
.balign 16
exp_8: .byte 128,165,202,239,20,57,94,131,0,0,0,0,0,0,0,0
.balign 16
exp_9: .byte 20,57,94,131,168,205,242,23,60,97,134,171,208,245,26,63
.balign 16
exp_10: .byte 128,165,202,239,20,57,94,131,168,205,242,23,60,97,134,171
.balign 16
exp_11: .byte 208,245,26,63,100,137,174,211,248,29,66,103,140,177,214,251
.balign 16
exp_12: .byte 128,165,202,239,20,57,94,131,168,205,242,23,60,97,134,171
.balign 16
exp_13: .byte 168,205,242,23,60,97,134,171,208,245,26,63,100,137,174,211
.balign 16
exp_14: .byte 128,165,202,239,20,57,94,131,168,205,242,23,60,97,134,171
.balign 16
exp_15: .byte 208,245,26,63,100,137,174,211,248,29,66,103,140,177,214,251
.balign 16
exp_16: .byte 128,0,0,0,165,0,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_17: .byte 165,0,0,0,202,0,0,0,239,0,0,0,20,0,0,0
.balign 16
exp_18: .byte 128,0,0,0,165,0,0,0,202,0,0,0,239,0,0,0
.balign 16
exp_19: .byte 20,0,0,0,57,0,0,0,94,0,0,0,131,0,0,0
.balign 16
exp_20: .byte 128,0,0,0,0,0,0,0,165,0,0,0,0,0,0,0
.balign 16
exp_21: .byte 165,0,0,0,0,0,0,0,202,0,0,0,0,0,0,0
.balign 16
exp_22: .byte 128,0,0,0,0,0,0,0,165,0,0,0,0,0,0,0
.balign 16
exp_23: .byte 202,0,0,0,0,0,0,0,239,0,0,0,0,0,0,0
.balign 16
exp_24: .byte 128,165,0,0,202,239,0,0,0,0,0,0,0,0,0,0
.balign 16
exp_25: .byte 202,239,0,0,20,57,0,0,94,131,0,0,168,205,0,0
.balign 16
exp_26: .byte 128,165,0,0,202,239,0,0,20,57,0,0,94,131,0,0
.balign 16
exp_27: .byte 168,205,0,0,242,23,0,0,60,97,0,0,134,171,0,0
.balign 16
exp_28: .byte 128,165,0,0,0,0,0,0,202,239,0,0,0,0,0,0
.balign 16
exp_29: .byte 202,239,0,0,0,0,0,0,20,57,0,0,0,0,0,0
.balign 16
exp_30: .byte 128,165,0,0,0,0,0,0,202,239,0,0,0,0,0,0
.balign 16
exp_31: .byte 20,57,0,0,0,0,0,0,94,131,0,0,0,0,0,0
.balign 16
exp_32: .byte 128,165,202,239,0,0,0,0,20,57,94,131,0,0,0,0
.balign 16
exp_33: .byte 20,57,94,131,0,0,0,0,168,205,242,23,0,0,0,0
.balign 16
exp_34: .byte 128,165,202,239,0,0,0,0,20,57,94,131,0,0,0,0
.balign 16
exp_35: .byte 168,205,242,23,0,0,0,0,60,97,134,171,0,0,0,0
.balign 16
exp_36: .byte 128,255,255,255,165,255,255,255,0,0,0,0,0,0,0,0
.balign 16
exp_37: .byte 165,255,255,255,202,255,255,255,239,255,255,255,20,0,0,0
.balign 16
exp_38: .byte 128,255,255,255,165,255,255,255,202,255,255,255,239,255,255,255
.balign 16
exp_39: .byte 20,0,0,0,57,0,0,0,94,0,0,0,131,255,255,255
.balign 16
exp_40: .byte 128,255,255,255,255,255,255,255,165,255,255,255,255,255,255,255
.balign 16
exp_41: .byte 165,255,255,255,255,255,255,255,202,255,255,255,255,255,255,255
.balign 16
exp_42: .byte 128,255,255,255,255,255,255,255,165,255,255,255,255,255,255,255
.balign 16
exp_43: .byte 202,255,255,255,255,255,255,255,239,255,255,255,255,255,255,255
.balign 16
exp_44: .byte 128,165,255,255,202,239,255,255,0,0,0,0,0,0,0,0
.balign 16
exp_45: .byte 202,239,255,255,20,57,0,0,94,131,255,255,168,205,255,255
.balign 16
exp_46: .byte 128,165,255,255,202,239,255,255,20,57,0,0,94,131,255,255
.balign 16
exp_47: .byte 168,205,255,255,242,23,0,0,60,97,0,0,134,171,255,255
.balign 16
exp_48: .byte 128,165,255,255,255,255,255,255,202,239,255,255,255,255,255,255
.balign 16
exp_49: .byte 202,239,255,255,255,255,255,255,20,57,0,0,0,0,0,0
.balign 16
exp_50: .byte 128,165,255,255,255,255,255,255,202,239,255,255,255,255,255,255
.balign 16
exp_51: .byte 20,57,0,0,0,0,0,0,94,131,255,255,255,255,255,255
.balign 16
exp_52: .byte 128,165,202,239,255,255,255,255,20,57,94,131,255,255,255,255
.balign 16
exp_53: .byte 20,57,94,131,255,255,255,255,168,205,242,23,0,0,0,0
.balign 16
exp_54: .byte 128,165,202,239,255,255,255,255,20,57,94,131,255,255,255,255
.balign 16
exp_55: .byte 168,205,242,23,0,0,0,0,60,97,134,171,255,255,255,255
.balign 16
