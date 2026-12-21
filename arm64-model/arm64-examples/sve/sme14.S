// SPDX-License-Identifier: Apache-2.0
// SVE2.1/SME2 predicate-as-counter CNTP/PEXT/WHILE at VL=128.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECKQ off, label, disp
    ldr q7, [sp, #\off]
    str q7, [sp, #1024]
    ADDR x10, \label
    add x10, x10, #\disp
    ldr x4, [sp, #1024]
    ldr x5, [sp, #1032]
    ldr x2, [x10, #0]
    ldr x3, [x10, #8]
    cmp x4, x2
    b.ne fail
    cmp x5, x3
    b.ne fail
.endm
.macro CHECKREG reg, val
    mov x9, #\val
    cmp \reg, x9
    b.ne fail
.endm
.macro SETP8 patlabel
    ADDR x1, ones
    ld1b {z20.b}, p0/z, [x1]
    ADDR x1, \patlabel
    ld1b {z22.b}, p0/z, [x1]
    cmpeq p8.b, p0/z, z20.b, z22.b
.endm
_start:
    sub sp, sp, #2048
    ptrue p0.b
    ADDR x1, vec2
    ld1b {z2.b}, p0/z, [x1]
    ADDR x1, vec3
    ld1b {z3.b}, p0/z, [x1]
    SETP8 pat_0
    .word 0x25208300          // cntp x0, pn8.b, vl2
    CHECKREG x0, 5
    .word 0x25208701          // cntp x1, pn8.b, vl4
    CHECKREG x1, 5
    SETP8 pat_1
    .word 0x25208300          // cntp x0, pn8.b, vl2
    CHECKREG x0, 17
    .word 0x25208701          // cntp x1, pn8.b, vl4
    CHECKREG x1, 49
    SETP8 pat_2
    .word 0x25A08300          // cntp x0, pn8.s, vl2
    CHECKREG x0, 2
    .word 0x25A08701          // cntp x1, pn8.s, vl4
    CHECKREG x1, 2
    SETP8 pat_3
    .word 0x25208700          // cntp x0, pn8.b, vl4
    CHECKREG x0, 0
    SETP8 pat_4
    .word 0x25207019          // pext p9, pn8[0]
    sel z0.b, p9, z2.b, z3.b
    add x4, sp, #0
    st1b {z0.b}, p0, [x4]
    SETP8 pat_6
    .word 0x25207119          // pext p9, pn8[1]
    sel z0.b, p9, z2.b, z3.b
    add x4, sp, #16
    st1b {z0.b}, p0, [x4]
    SETP8 pat_8
    .word 0x25207219          // pext p9, pn8[2]
    sel z0.b, p9, z2.b, z3.b
    add x4, sp, #32
    st1b {z0.b}, p0, [x4]
    SETP8 pat_10
    .word 0x25A07119          // pext p9, pn8[1]
    sel z0.s, p9, z2.s, z3.s
    add x4, sp, #48
    st1b {z0.b}, p0, [x4]
    SETP8 pat_12
    SETP8 pat_13
    .word 0x25207019          // pext p9, pn8[0]
    sel z0.b, p9, z2.b, z3.b
    add x4, sp, #64
    st1b {z0.b}, p0, [x4]
    SETP8 pat_15
    .word 0x25207119          // pext p9, pn8[1]
    sel z0.b, p9, z2.b, z3.b
    add x4, sp, #80
    st1b {z0.b}, p0, [x4]
    SETP8 pat_17
    .word 0x2520741C          // pext pair p12,p13
    sel z0.b, p12, z2.b, z3.b
    add x4, sp, #96
    st1b {z0.b}, p0, [x4]
    sel z0.b, p13, z2.b, z3.b
    add x4, sp, #112
    st1b {z0.b}, p0, [x4]
    SETP8 pat_20
    .word 0x2520751E          // pext pair p14,p15
    sel z0.b, p14, z2.b, z3.b
    add x4, sp, #128
    st1b {z0.b}, p0, [x4]
    sel z0.b, p15, z2.b, z3.b
    add x4, sp, #144
    st1b {z0.b}, p0, [x4]
    mov x5, #5
    mov x6, #9
    .word 0x252644B0          // while pn8
    .word 0x25208300          // cntp x0, pn8.b, vl2
    CHECKREG x0, 4
    .word 0x25208301
    CHECKREG x1, 4
    .word 0x25207019          // pext p9, pn8[0]
    sel z0.b, p9, z2.b, z3.b
    add x4, sp, #160
    st1b {z0.b}, p0, [x4]
    mov x5, #5
    mov x6, #5
    .word 0x252644B8          // while pn8
    .word 0x25208300          // cntp x0, pn8.b, vl2
    CHECKREG x0, 1
    .word 0x25208301
    CHECKREG x1, 1
    .word 0x25207019          // pext p9, pn8[0]
    sel z0.b, p9, z2.b, z3.b
    add x4, sp, #176
    st1b {z0.b}, p0, [x4]
    mov x5, #10
    mov x6, #6
    .word 0x25A640B2          // while pn10
    .word 0x25A08340          // cntp x0, pn10.s, vl2
    CHECKREG x0, 4
    .word 0x25A08341
    CHECKREG x1, 4
    .word 0x25A07059          // pext p9, pn10[0]
    sel z0.s, p9, z2.s, z3.s
    add x4, sp, #192
    st1b {z0.b}, p0, [x4]
    .word 0x25A07159          // pext p9, pn10[1]
    sel z0.s, p9, z2.s, z3.s
    add x4, sp, #208
    st1b {z0.b}, p0, [x4]
    .word 0x25A640BC          // while pn12
    .word 0x25A08380          // cntp x0, pn12.s, vl2
    CHECKREG x0, 5
    .word 0x25A08381
    CHECKREG x1, 5
    .word 0x25A07099          // pext p9, pn12[0]
    sel z0.s, p9, z2.s, z3.s
    add x4, sp, #224
    st1b {z0.b}, p0, [x4]
    .word 0x25A07199          // pext p9, pn12[1]
    sel z0.s, p9, z2.s, z3.s
    add x4, sp, #240
    st1b {z0.b}, p0, [x4]
    ADDR x1, val_ff
    ldr x5, [x1]
    mov x6, #1
    .word 0x25264CB0          // while pn8
    .word 0x25208300          // cntp x0, pn8.b, vl2
    CHECKREG x0, 0
    .word 0x25208301
    CHECKREG x1, 0
    .word 0x25207019          // pext p9, pn8[0]
    sel z0.b, p9, z2.b, z3.b
    add x4, sp, #256
    st1b {z0.b}, p0, [x4]
    ADDR x1, val_ff
    ldr x5, [x1]
    ADDR x1, val_8000
    ldr x6, [x1]
    .word 0x252648B2          // while pn10
    .word 0x25208340          // cntp x0, pn10.b, vl2
    CHECKREG x0, 32
    .word 0x25208341
    CHECKREG x1, 32
    .word 0x25207059          // pext p9, pn10[0]
    sel z0.b, p9, z2.b, z3.b
    add x4, sp, #272
    st1b {z0.b}, p0, [x4]
    .word 0x25207159          // pext p9, pn10[1]
    sel z0.b, p9, z2.b, z3.b
    add x4, sp, #288
    st1b {z0.b}, p0, [x4]
    mov x5, #0
    mov x6, #63
    .word 0x25266CB8          // while pn8
    .word 0x25208700          // cntp x0, pn8.b, vl4
    CHECKREG x0, 64
    .word 0x25208701
    CHECKREG x1, 64
    .word 0x25207019          // pext p9, pn8[0]
    sel z0.b, p9, z2.b, z3.b
    add x4, sp, #304
    st1b {z0.b}, p0, [x4]
    .word 0x25207319          // pext p9, pn8[3]
    sel z0.b, p9, z2.b, z3.b
    add x4, sp, #320
    st1b {z0.b}, p0, [x4]
    CHECKQ 0, exp_5, 0
    CHECKQ 16, exp_7, 0
    CHECKQ 32, exp_9, 0
    CHECKQ 48, exp_11, 0
    CHECKQ 64, exp_14, 0
    CHECKQ 80, exp_16, 0
    CHECKQ 96, exp_18, 0
    CHECKQ 112, exp_19, 0
    CHECKQ 128, exp_21, 0
    CHECKQ 144, exp_22, 0
    CHECKQ 160, exp_23, 0
    CHECKQ 176, exp_24, 0
    CHECKQ 192, exp_25, 0
    CHECKQ 208, exp_26, 0
    CHECKQ 224, exp_27, 0
    CHECKQ 240, exp_28, 0
    CHECKQ 256, exp_29, 0
    CHECKQ 272, exp_30, 0
    CHECKQ 288, exp_31, 0
    CHECKQ 304, exp_32, 0
    CHECKQ 320, exp_33, 0
    add sp, sp, #2048
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #84
    mov x8, #94
    svc #0
.section .data
.balign 64
vec2:
    .byte 16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
.balign 64
vec3:
    .byte 128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143
.balign 64
ones:
    .byte 1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1
.balign 64
val_ff:
    .byte 255,255,255,255,255,255,255,255
.balign 64
val_8000:
    .byte 0,0,0,0,0,0,0,128
.balign 64
pat_0:
    .byte 1,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0
.balign 64
pat_1:
    .byte 1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,1
.balign 64
pat_2:
    .byte 0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0
.balign 64
pat_3:
    .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 64
pat_4:
    .byte 1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0
.balign 64
exp_5:
    .byte 16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
.balign 64
pat_6:
    .byte 1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0
.balign 64
exp_7:
    .byte 16,17,18,19,132,133,134,135,136,137,138,139,140,141,142,143
.balign 64
pat_8:
    .byte 1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0
.balign 64
exp_9:
    .byte 128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143
.balign 64
pat_10:
    .byte 1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0
.balign 64
exp_11:
    .byte 16,17,18,19,132,133,134,135,136,137,138,139,140,141,142,143
.balign 64
pat_12:
    .byte 1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,1
.balign 64
pat_13:
    .byte 1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,1
.balign 64
exp_14:
    .byte 128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,31
.balign 64
pat_15:
    .byte 1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,1
.balign 64
exp_16:
    .byte 16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
.balign 64
pat_17:
    .byte 1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0
.balign 64
exp_18:
    .byte 16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
.balign 64
exp_19:
    .byte 16,17,18,19,132,133,134,135,136,137,138,139,140,141,142,143
.balign 64
pat_20:
    .byte 1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0
.balign 64
exp_21:
    .byte 128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143
.balign 64
exp_22:
    .byte 128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143
.balign 64
exp_23:
    .byte 16,17,18,19,132,133,134,135,136,137,138,139,140,141,142,143
.balign 64
exp_24:
    .byte 16,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143
.balign 64
exp_25:
    .byte 128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143
.balign 64
exp_26:
    .byte 16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
.balign 64
exp_27:
    .byte 128,129,130,131,132,133,134,135,136,137,138,139,28,29,30,31
.balign 64
exp_28:
    .byte 16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
.balign 64
exp_29:
    .byte 128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143
.balign 64
exp_30:
    .byte 16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
.balign 64
exp_31:
    .byte 16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
.balign 64
exp_32:
    .byte 16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
.balign 64
exp_33:
    .byte 16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
.balign 64
