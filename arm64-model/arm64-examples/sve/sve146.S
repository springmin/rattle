// SPDX-License-Identifier: Apache-2.0
// SVE2 narrowing/widening floating-point conversions FCVTNT/FCVTLT/FCVTX at VL=256.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECK off, label, n
    add x0, sp, #\off
    ADDR x10, \label
    mov x12, #\n
99:
    ldrb w4, [x0], #1
    ldrb w5, [x10], #1
    cmp w4, w5
    b.ne fail
    subs x12, x12, #1
    b.ne 99b
.endm
_start:
    sub sp, sp, #4096
    ptrue p0.b
    ADDR x1, src_s
    ld1w {z1.s}, p0/z, [x1]
    ADDR x1, init_h
    ld1h {z0.h}, p0/z, [x1]
    fcvtnt z0.h, p0/m, z1.s
    add x9, sp, #0
    stp xzr, xzr, [x9]
    stp xzr, xzr, [x9, #16]
    st1h {z0.h}, p0, [x9]
    mov x2, #2
    whilelt p1.s, xzr, x2
    ADDR x1, src_s
    ld1w {z1.s}, p0/z, [x1]
    ADDR x1, init_h
    ld1h {z0.h}, p0/z, [x1]
    fcvtnt z0.h, p1/m, z1.s
    add x9, sp, #64
    stp xzr, xzr, [x9]
    stp xzr, xzr, [x9, #16]
    st1h {z0.h}, p0, [x9]
    ADDR x1, src_d
    ld1d {z1.d}, p0/z, [x1]
    ADDR x1, init_s
    ld1w {z0.s}, p0/z, [x1]
    fcvtnt z0.s, p0/m, z1.d
    add x9, sp, #128
    stp xzr, xzr, [x9]
    stp xzr, xzr, [x9, #16]
    st1w {z0.s}, p0, [x9]
    mov x2, #1
    whilelt p1.d, xzr, x2
    ADDR x1, src_d
    ld1d {z1.d}, p0/z, [x1]
    ADDR x1, init_s
    ld1w {z0.s}, p0/z, [x1]
    fcvtnt z0.s, p1/m, z1.d
    add x9, sp, #192
    stp xzr, xzr, [x9]
    stp xzr, xzr, [x9, #16]
    st1w {z0.s}, p0, [x9]
    ADDR x1, src_h
    ld1h {z1.h}, p0/z, [x1]
    ADDR x1, init_s
    ld1w {z0.s}, p0/z, [x1]
    fcvtlt z0.s, p0/m, z1.h
    add x9, sp, #256
    stp xzr, xzr, [x9]
    stp xzr, xzr, [x9, #16]
    st1w {z0.s}, p0, [x9]
    mov x2, #2
    whilelt p1.s, xzr, x2
    ADDR x1, src_h
    ld1h {z1.h}, p0/z, [x1]
    ADDR x1, init_s
    ld1w {z0.s}, p0/z, [x1]
    fcvtlt z0.s, p1/m, z1.h
    add x9, sp, #320
    stp xzr, xzr, [x9]
    stp xzr, xzr, [x9, #16]
    st1w {z0.s}, p0, [x9]
    ADDR x1, src_s
    ld1w {z1.s}, p0/z, [x1]
    ADDR x1, init_d
    ld1d {z0.d}, p0/z, [x1]
    fcvtlt z0.d, p0/m, z1.s
    add x9, sp, #384
    stp xzr, xzr, [x9]
    stp xzr, xzr, [x9, #16]
    st1d {z0.d}, p0, [x9]
    mov x2, #1
    whilelt p1.d, xzr, x2
    ADDR x1, src_s
    ld1w {z1.s}, p0/z, [x1]
    ADDR x1, init_d
    ld1d {z0.d}, p0/z, [x1]
    fcvtlt z0.d, p1/m, z1.s
    add x9, sp, #448
    stp xzr, xzr, [x9]
    stp xzr, xzr, [x9, #16]
    st1d {z0.d}, p0, [x9]
    ADDR x1, src_fx
    ld1d {z1.d}, p0/z, [x1]
    ADDR x1, init_s
    ld1w {z0.s}, p0/z, [x1]
    fcvtx z0.s, p0/m, z1.d
    add x9, sp, #512
    stp xzr, xzr, [x9]
    stp xzr, xzr, [x9, #16]
    st1w {z0.s}, p0, [x9]
    mov x2, #1
    whilelt p1.d, xzr, x2
    ADDR x1, src_fx
    ld1d {z1.d}, p0/z, [x1]
    ADDR x1, init_s
    ld1w {z0.s}, p0/z, [x1]
    fcvtx z0.s, p1/m, z1.d
    add x9, sp, #576
    stp xzr, xzr, [x9]
    stp xzr, xzr, [x9, #16]
    st1w {z0.s}, p0, [x9]
    CHECK 0, exp_0, 32
    CHECK 64, exp_1, 32
    CHECK 128, exp_2, 32
    CHECK 192, exp_3, 32
    CHECK 256, exp_4, 32
    CHECK 320, exp_5, 32
    CHECK 384, exp_6, 32
    CHECK 448, exp_7, 32
    CHECK 512, exp_8, 32
    CHECK 576, exp_9, 32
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
src_s: .byte 0,0,128,63,0,0,0,64,0,0,128,191,0,0,0,63,0,0,64,64,0,0,32,192,0,0,128,62,0,0,128,64
.balign 16
src_h: .byte 0,60,0,64,0,188,0,56,0,66,0,193,0,52,0,68,0,186,0,62,0,70,0,176,0,69,0,195,0,58,0,72
.balign 16
src_d: .byte 0,0,0,0,0,0,248,63,0,0,0,0,0,0,4,192,0,0,0,0,0,0,10,64,0,0,0,0,0,0,192,63
.balign 16
src_fx: .byte 0,0,0,0,0,0,240,63,0,0,0,8,0,0,240,63,0,0,0,4,0,0,240,63,0,0,0,16,0,0,240,63
.balign 16
init_h: .byte 17,17,34,34,51,51,68,68,85,85,102,102,119,119,136,136,153,153,170,170,187,187,204,204,221,221,238,238,255,255,16,17
.balign 16
init_s: .byte 17,17,17,17,34,34,34,34,51,51,51,51,68,68,68,68,85,85,85,85,102,102,102,102,119,119,119,119,136,136,136,136
.balign 16
init_d: .byte 34,34,34,34,17,17,17,17,35,35,35,35,18,18,18,18,36,36,36,36,19,19,19,19,37,37,37,37,20,20,20,20
.balign 16
exp_0: .byte 17,17,0,60,51,51,0,64,85,85,0,188,119,119,0,56,153,153,0,66,187,187,0,193,221,221,0,52,255,255,0,68
.balign 16
exp_1: .byte 17,17,0,60,51,51,0,64,85,85,102,102,119,119,136,136,153,153,170,170,187,187,204,204,221,221,238,238,255,255,16,17
.balign 16
exp_2: .byte 17,17,17,17,0,0,192,63,51,51,51,51,0,0,32,192,85,85,85,85,0,0,80,64,119,119,119,119,0,0,0,62
.balign 16
exp_3: .byte 17,17,17,17,0,0,192,63,51,51,51,51,68,68,68,68,85,85,85,85,102,102,102,102,119,119,119,119,136,136,136,136
.balign 16
exp_4: .byte 0,0,0,64,0,0,0,63,0,0,32,192,0,0,128,64,0,0,192,63,0,0,0,190,0,0,96,192,0,0,0,65
.balign 16
exp_5: .byte 0,0,0,64,0,0,0,63,51,51,51,51,68,68,68,68,85,85,85,85,102,102,102,102,119,119,119,119,136,136,136,136
.balign 16
exp_6: .byte 0,0,0,0,0,0,0,64,0,0,0,0,0,0,224,63,0,0,0,0,0,0,4,192,0,0,0,0,0,0,16,64
.balign 16
exp_7: .byte 0,0,0,0,0,0,0,64,35,35,35,35,18,18,18,18,36,36,36,36,19,19,19,19,37,37,37,37,20,20,20,20
.balign 16
exp_8: .byte 0,0,128,63,0,0,0,0,1,0,128,63,0,0,0,0,1,0,128,63,0,0,0,0,1,0,128,63,0,0,0,0
.balign 16
exp_9: .byte 0,0,128,63,0,0,0,0,51,51,51,51,68,68,68,68,85,85,85,85,102,102,102,102,119,119,119,119,136,136,136,136
.balign 16
