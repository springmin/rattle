// SPDX-License-Identifier: Apache-2.0
// Exercises SVE FP16 FABS/FNEG/FSQRT with full and partial predicates at VL=256.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    sub sp, sp, #192
    ptrue p0.b
    mov x9, sp
    ADDR x1, src_abs_full
    ADDR x2, init_abs_full
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x2]
    fabs z0.h, p0/m, z1.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #32
    ADDR x1, src_neg_full
    ADDR x2, init_neg_full
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x2]
    fneg z0.h, p0/m, z1.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #32
    ADDR x1, src_sqrt_full
    ADDR x2, init_sqrt_full
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x2]
    fsqrt z0.h, p0/m, z1.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #32
    ADDR x1, src_abs_part
    ADDR x2, init_abs_part
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x2]
    mov x4, #3
    whilelt p1.h, xzr, x4
    fabs z0.h, p1/m, z1.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #32
    ADDR x1, src_neg_part
    ADDR x2, init_neg_part
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x2]
    mov x4, #8
    whilelt p1.h, xzr, x4
    fneg z0.h, p1/m, z1.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #32
    ADDR x1, src_sqrt_part
    ADDR x2, init_sqrt_part
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x2]
    mov x4, #5
    whilelt p1.h, xzr, x4
    fsqrt z0.h, p1/m, z1.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #32
    mov x0, sp
    ADDR x10, expected
    mov x12, #6
check_loop:
    ld1b {z0.b}, p0/z, [x0]
    ld1b {z1.b}, p0/z, [x10]
    cmpne p2.b, p0/z, z0.b, z1.b
    ptest p0, p2.b
    b.ne fail
    add x0, x0, #32
    add x10, x10, #32
    subs x12, x12, #1
    b.ne check_loop
    add sp, sp, #192
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #70
    mov x8, #94
    svc #0
.section .data
.balign 64
src_abs_full: .hword 48128,15360,32768,0,31744,64512,17408,16528,50176,14464,31232,32769,15872,51328,1,31745
init_abs_full: .hword 57005,57005,57005,57005,57005,57005,57005,57005,57005,57005,57005,57005,57005,57005,57005,57005
src_neg_full: .hword 48128,15360,32768,0,31744,64512,17408,16528,50176,14464,31232,32769,15872,51328,1,31745
init_neg_full: .hword 44510,44510,44510,44510,44510,44510,44510,44510,44510,44510,44510,44510,44510,44510,44510,44510
src_sqrt_full: .hword 0,13312,15360,17408,18560,19456,20032,21056,16384,25600,0,13312,15360,17408,18560,19456
init_sqrt_full: .hword 48879,48879,48879,48879,48879,48879,48879,48879,48879,48879,48879,48879,48879,48879,48879,48879
src_abs_part: .hword 48128,15360,32768,0,31744,64512,17408,16528,50176,14464,31232,32769,15872,51328,1,31745
init_abs_part: .hword 4369,8738,13107,17476,21845,26214,30583,34952,39321,43690,48059,52428,56797,61166,65535,4368
src_neg_part: .hword 48128,15360,32768,0,31744,64512,17408,16528,50176,14464,31232,32769,15872,51328,1,31745
init_neg_part: .hword 8738,13107,17476,21845,26214,30583,34952,39321,43690,48059,52428,56797,61166,65535,4368,8737
src_sqrt_part: .hword 0,13312,15360,17408,18560,19456,20032,21056,16384,25600,0,13312,15360,17408,18560,19456
init_sqrt_part: .hword 13107,17476,21845,26214,30583,34952,39321,43690,48059,52428,56797,61166,65535,4368,8737,13106
.balign 16
expected: .byte 0,60,0,60,0,0,0,0,0,124,0,124,0,68,144,64,0,68,128,56,0,122,1,0,0,62,128,72,1,0,1,124,0,60,0,188,0,0,0,128,0,252,0,124,0,196,144,192,0,68,128,184,0,250,1,0,0,190,128,72,1,128,1,252,0,0,0,56,0,60,0,64,0,66,0,68,0,69,18,71,168,61,0,80,0,0,0,56,0,60,0,64,0,66,0,68,0,60,0,60,0,0,68,68,85,85,102,102,119,119,136,136,153,153,170,170,187,187,204,204,221,221,238,238,255,255,16,17,0,60,0,188,0,0,0,128,0,252,0,124,0,196,144,192,170,170,187,187,204,204,221,221,238,238,255,255,16,17,33,34,0,0,0,56,0,60,0,64,0,66,136,136,153,153,170,170,187,187,204,204,221,221,238,238,255,255,16,17,33,34,50,51
