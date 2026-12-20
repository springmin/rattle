// SPDX-License-Identifier: Apache-2.0
// SVE2 FRECPX reciprocal-exponent tests at VL=256.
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
    ADDR x1, src_h_norm
    ld1h {z1.h}, p0/z, [x1]
    ADDR x1, init_h
    ld1h {z0.h}, p0/z, [x1]
    frecpx z0.h, p0/m, z1.h
    add x9, sp, #0
    stp xzr, xzr, [x9]
    stp xzr, xzr, [x9, #16]
    st1h {z0.h}, p0, [x9]
    ADDR x1, src_h_spec
    ld1h {z1.h}, p0/z, [x1]
    ADDR x1, init_h
    ld1h {z0.h}, p0/z, [x1]
    frecpx z0.h, p0/m, z1.h
    add x9, sp, #64
    stp xzr, xzr, [x9]
    stp xzr, xzr, [x9, #16]
    st1h {z0.h}, p0, [x9]
    mov x2, #3
    whilelt p1.h, xzr, x2
    ADDR x1, src_h_spec
    ld1h {z1.h}, p0/z, [x1]
    ADDR x1, init_h
    ld1h {z0.h}, p0/z, [x1]
    frecpx z0.h, p1/m, z1.h
    add x9, sp, #128
    stp xzr, xzr, [x9]
    stp xzr, xzr, [x9, #16]
    st1h {z0.h}, p0, [x9]
    ADDR x1, src_s_norm
    ld1w {z1.s}, p0/z, [x1]
    ADDR x1, init_s
    ld1w {z0.s}, p0/z, [x1]
    frecpx z0.s, p0/m, z1.s
    add x9, sp, #192
    stp xzr, xzr, [x9]
    stp xzr, xzr, [x9, #16]
    st1w {z0.s}, p0, [x9]
    ADDR x1, src_s_spec
    ld1w {z1.s}, p0/z, [x1]
    ADDR x1, init_s
    ld1w {z0.s}, p0/z, [x1]
    frecpx z0.s, p0/m, z1.s
    add x9, sp, #256
    stp xzr, xzr, [x9]
    stp xzr, xzr, [x9, #16]
    st1w {z0.s}, p0, [x9]
    mov x2, #2
    whilelt p1.s, xzr, x2
    ADDR x1, src_s_norm
    ld1w {z1.s}, p0/z, [x1]
    ADDR x1, init_s
    ld1w {z0.s}, p0/z, [x1]
    frecpx z0.s, p1/m, z1.s
    add x9, sp, #320
    stp xzr, xzr, [x9]
    stp xzr, xzr, [x9, #16]
    st1w {z0.s}, p0, [x9]
    ADDR x1, src_d_norm
    ld1d {z1.d}, p0/z, [x1]
    ADDR x1, init_d
    ld1d {z0.d}, p0/z, [x1]
    frecpx z0.d, p0/m, z1.d
    add x9, sp, #384
    stp xzr, xzr, [x9]
    stp xzr, xzr, [x9, #16]
    st1d {z0.d}, p0, [x9]
    ADDR x1, src_d_spec
    ld1d {z1.d}, p0/z, [x1]
    ADDR x1, init_d
    ld1d {z0.d}, p0/z, [x1]
    frecpx z0.d, p0/m, z1.d
    add x9, sp, #448
    stp xzr, xzr, [x9]
    stp xzr, xzr, [x9, #16]
    st1d {z0.d}, p0, [x9]
    mov x2, #1
    whilelt p1.d, xzr, x2
    ADDR x1, src_d_norm
    ld1d {z1.d}, p0/z, [x1]
    ADDR x1, init_d
    ld1d {z0.d}, p0/z, [x1]
    frecpx z0.d, p1/m, z1.d
    add x9, sp, #512
    stp xzr, xzr, [x9]
    stp xzr, xzr, [x9, #16]
    st1d {z0.d}, p0, [x9]
    CHECK 0, exp_0, 32
    CHECK 64, exp_1, 32
    CHECK 128, exp_2, 32
    CHECK 192, exp_3, 32
    CHECK 256, exp_4, 32
    CHECK 320, exp_5, 32
    CHECK 384, exp_6, 32
    CHECK 448, exp_7, 32
    CHECK 512, exp_8, 32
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
src_h_norm: .byte 0,60,0,64,0,56,0,66,0,188,0,68,0,62,0,52,0,60,0,64,0,56,0,66,0,188,0,68,0,62,0,52
.balign 16
src_h_spec: .byte 0,0,0,128,0,124,0,252,0,126,1,124,0,4,1,0,0,0,0,128,0,124,0,252,0,126,1,124,0,4,1,0
.balign 16
src_s_norm: .byte 0,0,128,63,0,0,0,64,0,0,0,63,0,0,64,64,0,0,128,63,0,0,0,64,0,0,0,63,0,0,64,64
.balign 16
src_s_spec: .byte 0,0,128,191,0,0,128,64,0,0,0,0,0,0,0,128,0,0,128,127,0,0,128,255,0,0,192,127,1,0,128,127
.balign 16
src_d_norm: .byte 0,0,0,0,0,0,240,63,0,0,0,0,0,0,0,64,0,0,0,0,0,0,240,63,0,0,0,0,0,0,0,64
.balign 16
src_d_spec: .byte 0,0,0,0,0,0,224,63,0,0,0,0,0,0,248,127,0,0,0,0,0,0,0,0,0,0,0,0,0,0,240,127
.balign 16
init_h: .byte 17,17,34,34,51,51,68,68,85,85,102,102,119,119,136,136,153,153,170,170,187,187,204,204,221,221,238,238,255,255,16,17
.balign 16
init_s: .byte 17,17,17,17,34,34,34,34,51,51,51,51,68,68,68,68,85,85,85,85,102,102,102,102,119,119,119,119,136,136,136,136
.balign 16
init_d: .byte 34,34,34,34,17,17,17,17,35,35,35,35,18,18,18,18,36,36,36,36,19,19,19,19,37,37,37,37,20,20,20,20
.balign 16
exp_0: .byte 0,64,0,60,0,68,0,60,0,192,0,56,0,64,0,72,0,64,0,60,0,68,0,60,0,192,0,56,0,64,0,72
.balign 16
exp_1: .byte 0,120,0,248,0,0,0,128,0,126,1,126,0,120,0,120,0,120,0,248,0,0,0,128,0,126,1,126,0,120,0,120
.balign 16
exp_2: .byte 0,120,0,248,0,0,68,68,85,85,102,102,119,119,136,136,153,153,170,170,187,187,204,204,221,221,238,238,255,255,16,17
.balign 16
exp_3: .byte 0,0,0,64,0,0,128,63,0,0,128,64,0,0,128,63,0,0,0,64,0,0,128,63,0,0,128,64,0,0,128,63
.balign 16
exp_4: .byte 0,0,0,192,0,0,0,63,0,0,0,127,0,0,0,255,0,0,0,0,0,0,0,128,0,0,192,127,1,0,192,127
.balign 16
exp_5: .byte 0,0,0,64,0,0,128,63,51,51,51,51,68,68,68,68,85,85,85,85,102,102,102,102,119,119,119,119,136,136,136,136
.balign 16
exp_6: .byte 0,0,0,0,0,0,0,64,0,0,0,0,0,0,240,63,0,0,0,0,0,0,0,64,0,0,0,0,0,0,240,63
.balign 16
exp_7: .byte 0,0,0,0,0,0,16,64,0,0,0,0,0,0,248,127,0,0,0,0,0,0,224,127,0,0,0,0,0,0,0,0
.balign 16
exp_8: .byte 0,0,0,0,0,0,0,64,35,35,35,35,18,18,18,18,36,36,36,36,19,19,19,19,37,37,37,37,20,20,20,20
.balign 16
