// SPDX-License-Identifier: Apache-2.0
// SVE2 FCMLA floating-point complex multiply-add at VL=128.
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
    ptrue p0.h
    ADDR x10, zd_h
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, zn_h
    ld1h {z1.h}, p1/z, [x10]
    ADDR x10, zm_h
    ld1h {z2.h}, p1/z, [x10]
    fcmla z0.h, p0/m, z1.h, z2.h, #0
    add x9, sp, #0
    st1h {z0.h}, p1, [x9]
    ptrue p0.h
    ADDR x10, zd_h
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, zn_h
    ld1h {z1.h}, p1/z, [x10]
    ADDR x10, zm_h
    ld1h {z2.h}, p1/z, [x10]
    fcmla z0.h, p0/m, z1.h, z2.h, #90
    add x9, sp, #16
    st1h {z0.h}, p1, [x9]
    ptrue p0.h
    ADDR x10, zd_h
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, zn_h
    ld1h {z1.h}, p1/z, [x10]
    ADDR x10, zm_h
    ld1h {z2.h}, p1/z, [x10]
    fcmla z0.h, p0/m, z1.h, z2.h, #180
    add x9, sp, #32
    st1h {z0.h}, p1, [x9]
    ptrue p0.h
    ADDR x10, zd_h
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, zn_h
    ld1h {z1.h}, p1/z, [x10]
    ADDR x10, zm_h
    ld1h {z2.h}, p1/z, [x10]
    fcmla z0.h, p0/m, z1.h, z2.h, #270
    add x9, sp, #48
    st1h {z0.h}, p1, [x9]
    ptrue p0.s
    ADDR x10, zd_s
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, zn_s
    ld1w {z1.s}, p1/z, [x10]
    ADDR x10, zm_s
    ld1w {z2.s}, p1/z, [x10]
    fcmla z0.s, p0/m, z1.s, z2.s, #0
    add x9, sp, #64
    st1w {z0.s}, p1, [x9]
    ptrue p0.s
    ADDR x10, zd_s
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, zn_s
    ld1w {z1.s}, p1/z, [x10]
    ADDR x10, zm_s
    ld1w {z2.s}, p1/z, [x10]
    fcmla z0.s, p0/m, z1.s, z2.s, #90
    add x9, sp, #80
    st1w {z0.s}, p1, [x9]
    ptrue p0.s
    ADDR x10, zd_s
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, zn_s
    ld1w {z1.s}, p1/z, [x10]
    ADDR x10, zm_s
    ld1w {z2.s}, p1/z, [x10]
    fcmla z0.s, p0/m, z1.s, z2.s, #180
    add x9, sp, #96
    st1w {z0.s}, p1, [x9]
    ptrue p0.s
    ADDR x10, zd_s
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, zn_s
    ld1w {z1.s}, p1/z, [x10]
    ADDR x10, zm_s
    ld1w {z2.s}, p1/z, [x10]
    fcmla z0.s, p0/m, z1.s, z2.s, #270
    add x9, sp, #112
    st1w {z0.s}, p1, [x9]
    ptrue p0.d
    ADDR x10, zd_d
    ld1d {z0.d}, p1/z, [x10]
    ADDR x10, zn_d
    ld1d {z1.d}, p1/z, [x10]
    ADDR x10, zm_d
    ld1d {z2.d}, p1/z, [x10]
    fcmla z0.d, p0/m, z1.d, z2.d, #0
    add x9, sp, #128
    st1d {z0.d}, p1, [x9]
    ptrue p0.d
    ADDR x10, zd_d
    ld1d {z0.d}, p1/z, [x10]
    ADDR x10, zn_d
    ld1d {z1.d}, p1/z, [x10]
    ADDR x10, zm_d
    ld1d {z2.d}, p1/z, [x10]
    fcmla z0.d, p0/m, z1.d, z2.d, #90
    add x9, sp, #144
    st1d {z0.d}, p1, [x9]
    ptrue p0.d
    ADDR x10, zd_d
    ld1d {z0.d}, p1/z, [x10]
    ADDR x10, zn_d
    ld1d {z1.d}, p1/z, [x10]
    ADDR x10, zm_d
    ld1d {z2.d}, p1/z, [x10]
    fcmla z0.d, p0/m, z1.d, z2.d, #180
    add x9, sp, #160
    st1d {z0.d}, p1, [x9]
    ptrue p0.d
    ADDR x10, zd_d
    ld1d {z0.d}, p1/z, [x10]
    ADDR x10, zn_d
    ld1d {z1.d}, p1/z, [x10]
    ADDR x10, zm_d
    ld1d {z2.d}, p1/z, [x10]
    fcmla z0.d, p0/m, z1.d, z2.d, #270
    add x9, sp, #176
    st1d {z0.d}, p1, [x9]
    mov x2, #3
    whilelt p0.h, xzr, x2
    ADDR x10, zd_h
    ld1h {z0.h}, p1/z, [x10]
    ADDR x10, zn_h
    ld1h {z1.h}, p1/z, [x10]
    ADDR x10, zm_h
    ld1h {z2.h}, p1/z, [x10]
    fcmla z0.h, p0/m, z1.h, z2.h, #270
    add x9, sp, #192
    st1h {z0.h}, p1, [x9]
    mov x2, #3
    whilelt p0.s, xzr, x2
    ADDR x10, zd_s
    ld1w {z0.s}, p1/z, [x10]
    ADDR x10, zn_s
    ld1w {z1.s}, p1/z, [x10]
    ADDR x10, zm_s
    ld1w {z2.s}, p1/z, [x10]
    fcmla z0.s, p0/m, z1.s, z2.s, #90
    add x9, sp, #208
    st1w {z0.s}, p1, [x9]
    mov x2, #1
    whilelt p0.d, xzr, x2
    ADDR x10, zd_d
    ld1d {z0.d}, p1/z, [x10]
    ADDR x10, zn_d
    ld1d {z1.d}, p1/z, [x10]
    ADDR x10, zm_d
    ld1d {z2.d}, p1/z, [x10]
    fcmla z0.d, p0/m, z1.d, z2.d, #180
    add x9, sp, #224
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
zd_h: .byte 0,60,0,0,0,64,0,60,0,0,0,60,0,188,0,64
.balign 16
zn_h: .byte 0,60,0,64,0,60,0,188,0,64,0,56,0,188,0,56
.balign 16
zm_h: .byte 0,64,0,66,0,56,0,192,0,60,0,64,0,66,0,60
.balign 16
zd_s: .byte 0,0,128,63,0,0,0,0,0,0,0,64,0,0,128,63
.balign 16
zn_s: .byte 0,0,128,63,0,0,0,64,0,0,128,63,0,0,128,191
.balign 16
zm_s: .byte 0,0,0,64,0,0,64,64,0,0,0,63,0,0,0,192
.balign 16
zd_d: .byte 0,0,0,0,0,0,240,63,0,0,0,0,0,0,0,0
.balign 16
zn_d: .byte 0,0,0,0,0,0,240,63,0,0,0,0,0,0,0,64
.balign 16
zm_d: .byte 0,0,0,0,0,0,0,64,0,0,0,0,0,0,8,64
.balign 16
exp_0: .byte 0,66,0,66,0,65,0,188,0,64,0,69,0,196,0,60
.balign 16
exp_1: .byte 0,197,0,68,0,0,0,56,0,188,0,62,0,190,0,67
.balign 16
exp_2: .byte 0,188,0,194,0,62,0,66,0,192,0,194,0,64,0,66
.balign 16
exp_3: .byte 0,71,0,196,0,68,0,62,0,60,0,56,0,184,0,56
.balign 16
exp_4: .byte 0,0,64,64,0,0,64,64,0,0,32,64,0,0,128,191
.balign 16
exp_5: .byte 0,0,160,192,0,0,128,64,0,0,0,0,0,0,0,63
.balign 16
exp_6: .byte 0,0,128,191,0,0,64,192,0,0,192,63,0,0,64,64
.balign 16
exp_7: .byte 0,0,224,64,0,0,128,192,0,0,128,64,0,0,192,63
.balign 16
exp_8: .byte 0,0,0,0,0,0,8,64,0,0,0,0,0,0,8,64
.balign 16
exp_9: .byte 0,0,0,0,0,0,20,192,0,0,0,0,0,0,16,64
.balign 16
exp_10: .byte 0,0,0,0,0,0,240,191,0,0,0,0,0,0,8,192
.balign 16
exp_11: .byte 0,0,0,0,0,0,28,64,0,0,0,0,0,0,16,192
.balign 16
exp_12: .byte 0,71,0,196,0,68,0,60,0,0,0,60,0,188,0,64
.balign 16
exp_13: .byte 0,0,160,192,0,0,128,64,0,0,0,0,0,0,128,63
.balign 16
exp_14: .byte 0,0,0,0,0,0,240,191,0,0,0,0,0,0,0,0
.balign 16
