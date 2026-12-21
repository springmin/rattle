// SPDX-License-Identifier: Apache-2.0
// SVE2.1/SME2 predicate-as-counter CNTP/PEXT/WHILE at VL=256.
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
    CHECKREG x0, 49
    .word 0x25208701          // cntp x1, pn8.b, vl4
    CHECKREG x1, 113
    SETP8 pat_1
    .word 0x25207019          // pext p9, pn8[0]
    sel z0.b, p9, z2.b, z3.b
    add x4, sp, #0
    st1b {z0.b}, p0, [x4]
    SETP8 pat_3
    .word 0x25A07019          // pext p9, pn8[0]
    sel z0.s, p9, z2.s, z3.s
    add x4, sp, #32
    st1b {z0.b}, p0, [x4]
    SETP8 pat_5
    .word 0x2520751C          // pext pair p12,p13
    sel z0.b, p12, z2.b, z3.b
    add x4, sp, #64
    st1b {z0.b}, p0, [x4]
    sel z0.b, p13, z2.b, z3.b
    add x4, sp, #96
    st1b {z0.b}, p0, [x4]
    mov x5, #20
    mov x6, #8
    .word 0x252640B0          // while pn8
    .word 0x25208300          // cntp x0, pn8.b, vl2
    CHECKREG x0, 12
    .word 0x25208301
    CHECKREG x1, 12
    .word 0x25207119          // pext p9, pn8[1]
    sel z0.b, p9, z2.b, z3.b
    add x4, sp, #128
    st1b {z0.b}, p0, [x4]
    mov x5, #0
    mov x6, #63
    .word 0x252664BA          // while pn10
    .word 0x25208740          // cntp x0, pn10.b, vl4
    CHECKREG x0, 64
    .word 0x25208741
    CHECKREG x1, 64
    .word 0x25207159          // pext p9, pn10[1]
    sel z0.b, p9, z2.b, z3.b
    add x4, sp, #160
    st1b {z0.b}, p0, [x4]
    .word 0x25207259          // pext p9, pn10[2]
    sel z0.b, p9, z2.b, z3.b
    add x4, sp, #192
    st1b {z0.b}, p0, [x4]
    CHECKQ 0, exp_2, 0
    CHECKQ 16, exp_2, 16
    CHECKQ 32, exp_4, 0
    CHECKQ 48, exp_4, 16
    CHECKQ 64, exp_6, 0
    CHECKQ 80, exp_6, 16
    CHECKQ 96, exp_7, 0
    CHECKQ 112, exp_7, 16
    CHECKQ 128, exp_8, 0
    CHECKQ 144, exp_8, 16
    CHECKQ 160, exp_9, 0
    CHECKQ 176, exp_9, 16
    CHECKQ 192, exp_10, 0
    CHECKQ 208, exp_10, 16
    add sp, sp, #2048
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #85
    mov x8, #94
    svc #0
.section .data
.balign 64
vec2:
    .byte 16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
    .byte 32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47
.balign 64
vec3:
    .byte 128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143
    .byte 144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159
.balign 64
ones:
    .byte 1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1
    .byte 1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1
.balign 64
val_ff:
    .byte 255,255,255,255,255,255,255,255
.balign 64
val_8000:
    .byte 0,0,0,0,0,0,0,128
.balign 64
pat_0:
    .byte 1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,1
    .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 64
pat_1:
    .byte 1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0
    .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 64
exp_2:
    .byte 16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
    .byte 32,33,34,35,148,149,150,151,152,153,154,155,156,157,158,159
.balign 64
pat_3:
    .byte 1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0
    .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 64
exp_4:
    .byte 16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
    .byte 32,33,34,35,148,149,150,151,152,153,154,155,156,157,158,159
.balign 64
pat_5:
    .byte 1,0,1,1,0,0,0,1,0,0,0,0,0,0,0,0
    .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 64
exp_6:
    .byte 16,17,18,19,20,21,134,135,136,137,138,139,140,141,142,143
    .byte 144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159
.balign 64
exp_7:
    .byte 128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143
    .byte 144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159
.balign 64
exp_8:
    .byte 128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143
    .byte 144,145,146,147,36,37,38,39,40,41,42,43,44,45,46,47
.balign 64
exp_9:
    .byte 16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
    .byte 32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47
.balign 64
exp_10:
    .byte 128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143
    .byte 144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159
.balign 64
