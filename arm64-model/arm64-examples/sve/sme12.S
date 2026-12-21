// SPDX-License-Identifier: Apache-2.0
// SME2 multi-vector SEL and predicate-as-counter conversion at VL=128.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECKQ off, label, disp
    ldr q7, [sp, #\off]
    str q7, [sp, #512]
    ADDR x10, \label
    add x10, x10, #\disp
    ldr x4, [sp, #512]
    ldr x5, [sp, #520]
    ldr x2, [x10, #0]
    ldr x3, [x10, #8]
    cmp x4, x2
    b.ne fail
    cmp x5, x3
    b.ne fail
.endm
_start:
    sub sp, sp, #1024
    ptrue p0.b
    ADDR x1, n0
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, n1
    ld1b {z1.b}, p0/z, [x1]
    ADDR x1, n2
    ld1b {z2.b}, p0/z, [x1]
    ADDR x1, n3
    ld1b {z3.b}, p0/z, [x1]
    ADDR x1, m0
    ld1b {z4.b}, p0/z, [x1]
    ADDR x1, m1
    ld1b {z5.b}, p0/z, [x1]
    ADDR x1, m2
    ld1b {z6.b}, p0/z, [x1]
    ADDR x1, m3
    ld1b {z7.b}, p0/z, [x1]
    ADDR x1, ones
    ld1b {z20.b}, p0/z, [x1]
    ADDR x1, pat_c0
    ld1b {z22.b}, p0/z, [x1]
    cmpeq p8.b, p0/z, z20.b, z22.b
    .word 0xC1248008          // sel multi bits=8 nreg=2 pn=8 zd=8 zn=0 zm=4
    add x4, sp, #0
    st1b {z8.b}, p0, [x4]
    add x4, sp, #16
    st1b {z9.b}, p0, [x4]
    ADDR x1, ones
    ld1b {z20.b}, p0/z, [x1]
    ADDR x1, pat_c1
    ld1b {z22.b}, p0/z, [x1]
    cmpeq p8.b, p0/z, z20.b, z22.b
    .word 0xC124800A          // sel multi bits=8 nreg=2 pn=8 zd=10 zn=0 zm=4
    add x4, sp, #32
    st1b {z10.b}, p0, [x4]
    add x4, sp, #48
    st1b {z11.b}, p0, [x4]
    ADDR x1, ones
    ld1b {z20.b}, p0/z, [x1]
    ADDR x1, pat_c2
    ld1b {z22.b}, p0/z, [x1]
    cmpeq p8.b, p0/z, z20.b, z22.b
    .word 0xC1A4800C          // sel multi bits=32 nreg=2 pn=8 zd=12 zn=0 zm=4
    add x4, sp, #64
    st1b {z12.b}, p0, [x4]
    add x4, sp, #80
    st1b {z13.b}, p0, [x4]
    ADDR x1, ones
    ld1b {z20.b}, p0/z, [x1]
    ADDR x1, pat_c3
    ld1b {z22.b}, p0/z, [x1]
    cmpeq p8.b, p0/z, z20.b, z22.b
    .word 0xC1E4800E          // sel multi bits=64 nreg=2 pn=8 zd=14 zn=0 zm=4
    add x4, sp, #96
    st1b {z14.b}, p0, [x4]
    add x4, sp, #112
    st1b {z15.b}, p0, [x4]
    .word 0x25E07814          // ptrue pn12.64
    .word 0xC1E49010          // sel multi bits=64 nreg=2 pn=12 zd=16 zn=0 zm=4
    add x4, sp, #128
    st1b {z16.b}, p0, [x4]
    add x4, sp, #144
    st1b {z17.b}, p0, [x4]
    ADDR x1, ones
    ld1b {z20.b}, p0/z, [x1]
    ADDR x1, pat_c5
    ld1b {z22.b}, p0/z, [x1]
    cmpeq p8.b, p0/z, z20.b, z22.b
    .word 0xC1658008          // sel multi bits=16 nreg=4 pn=8 zd=8 zn=0 zm=4
    add x4, sp, #160
    st1b {z8.b}, p0, [x4]
    add x4, sp, #176
    st1b {z9.b}, p0, [x4]
    add x4, sp, #192
    st1b {z10.b}, p0, [x4]
    add x4, sp, #208
    st1b {z11.b}, p0, [x4]
    .word 0x25A07817          // ptrue pn15.32
    .word 0xC1A59C0C          // sel multi bits=32 nreg=4 pn=15 zd=12 zn=0 zm=4
    add x4, sp, #224
    st1b {z12.b}, p0, [x4]
    add x4, sp, #240
    st1b {z13.b}, p0, [x4]
    add x4, sp, #256
    st1b {z14.b}, p0, [x4]
    add x4, sp, #272
    st1b {z15.b}, p0, [x4]
    CHECKQ 0, exp_0_8, 0
    CHECKQ 16, exp_0_9, 0
    CHECKQ 32, exp_1_10, 0
    CHECKQ 48, exp_1_11, 0
    CHECKQ 64, exp_2_12, 0
    CHECKQ 80, exp_2_13, 0
    CHECKQ 96, exp_3_14, 0
    CHECKQ 112, exp_3_15, 0
    CHECKQ 128, exp_4_16, 0
    CHECKQ 144, exp_4_17, 0
    CHECKQ 160, exp_5_8, 0
    CHECKQ 176, exp_5_9, 0
    CHECKQ 192, exp_5_10, 0
    CHECKQ 208, exp_5_11, 0
    CHECKQ 224, exp_6_12, 0
    CHECKQ 240, exp_6_13, 0
    CHECKQ 256, exp_6_14, 0
    CHECKQ 272, exp_6_15, 0
    add sp, sp, #1024
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #80
    mov x8, #94
    svc #0
.section .data
.balign 64
n0:
    .byte 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
.balign 64
n1:
    .byte 32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47
.balign 64
n2:
    .byte 64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79
.balign 64
n3:
    .byte 96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111
.balign 64
m0:
    .byte 128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143
.balign 64
m1:
    .byte 160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175
.balign 64
m2:
    .byte 192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207
.balign 64
m3:
    .byte 224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239
.balign 64
ones:
    .byte 1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1
.balign 64
pat_c0:
    .byte 1,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0
.balign 64
exp_0_8:
    .byte 0,1,2,3,4,133,134,135,136,137,138,139,140,141,142,143
.balign 64
exp_0_9:
    .byte 160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175
.balign 64
pat_c1:
    .byte 1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,1
.balign 64
exp_1_10:
    .byte 128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,15
.balign 64
exp_1_11:
    .byte 32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47
.balign 64
pat_c2:
    .byte 0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0
.balign 64
exp_2_12:
    .byte 0,1,2,3,4,5,6,7,136,137,138,139,140,141,142,143
.balign 64
exp_2_13:
    .byte 160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175
.balign 64
pat_c3:
    .byte 1,0,1,1,1,0,0,0,0,0,0,0,0,0,0,0
.balign 64
exp_3_14:
    .byte 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
.balign 64
exp_3_15:
    .byte 160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175
.balign 64
exp_4_16:
    .byte 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
.balign 64
exp_4_17:
    .byte 32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47
.balign 64
pat_c5:
    .byte 0,1,1,0,0,0,1,0,0,0,0,0,0,0,0,0
.balign 64
exp_5_8:
    .byte 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
.balign 64
exp_5_9:
    .byte 32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47
.balign 64
exp_5_10:
    .byte 64,65,194,195,196,197,198,199,200,201,202,203,204,205,206,207
.balign 64
exp_5_11:
    .byte 224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239
.balign 64
exp_6_12:
    .byte 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
.balign 64
exp_6_13:
    .byte 32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47
.balign 64
exp_6_14:
    .byte 64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79
.balign 64
exp_6_15:
    .byte 96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111
.balign 64
