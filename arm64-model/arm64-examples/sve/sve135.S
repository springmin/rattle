// SPDX-License-Identifier: Apache-2.0
// Exercises SVE FP16 FMLA/FMLS/FMAD/FMSB with full and partial predicates at VL=128.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    sub sp, sp, #128
    ptrue p0.b
    mov x9, sp
    ADDR x1, d_fmla_full
    ADDR x2, a_fmla_full
    ADDR x3, b_fmla_full
    ld1h {z0.h}, p0/z, [x1]
    ld1h {z1.h}, p0/z, [x2]
    ld1h {z2.h}, p0/z, [x3]
    fmla z0.h, p0/m, z1.h, z2.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, d_fmla_part
    ADDR x2, a_fmla_part
    ADDR x3, b_fmla_part
    ld1h {z0.h}, p0/z, [x1]
    ld1h {z1.h}, p0/z, [x2]
    ld1h {z2.h}, p0/z, [x3]
    mov x4, #5
    whilelt p1.h, xzr, x4
    fmla z0.h, p1/m, z1.h, z2.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, d_fmls_full
    ADDR x2, a_fmls_full
    ADDR x3, b_fmls_full
    ld1h {z0.h}, p0/z, [x1]
    ld1h {z1.h}, p0/z, [x2]
    ld1h {z2.h}, p0/z, [x3]
    fmls z0.h, p0/m, z1.h, z2.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, d_fmls_part
    ADDR x2, a_fmls_part
    ADDR x3, b_fmls_part
    ld1h {z0.h}, p0/z, [x1]
    ld1h {z1.h}, p0/z, [x2]
    ld1h {z2.h}, p0/z, [x3]
    mov x4, #5
    whilelt p1.h, xzr, x4
    fmls z0.h, p1/m, z1.h, z2.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, d_fmad_full
    ADDR x2, a_fmad_full
    ADDR x3, b_fmad_full
    ld1h {z0.h}, p0/z, [x1]
    ld1h {z1.h}, p0/z, [x2]
    ld1h {z2.h}, p0/z, [x3]
    fmad z0.h, p0/m, z1.h, z2.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, d_fmad_part
    ADDR x2, a_fmad_part
    ADDR x3, b_fmad_part
    ld1h {z0.h}, p0/z, [x1]
    ld1h {z1.h}, p0/z, [x2]
    ld1h {z2.h}, p0/z, [x3]
    mov x4, #5
    whilelt p1.h, xzr, x4
    fmad z0.h, p1/m, z1.h, z2.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, d_fmsb_full
    ADDR x2, a_fmsb_full
    ADDR x3, b_fmsb_full
    ld1h {z0.h}, p0/z, [x1]
    ld1h {z1.h}, p0/z, [x2]
    ld1h {z2.h}, p0/z, [x3]
    fmsb z0.h, p0/m, z1.h, z2.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, d_fmsb_part
    ADDR x2, a_fmsb_part
    ADDR x3, b_fmsb_part
    ld1h {z0.h}, p0/z, [x1]
    ld1h {z1.h}, p0/z, [x2]
    ld1h {z2.h}, p0/z, [x3]
    mov x4, #5
    whilelt p1.h, xzr, x4
    fmsb z0.h, p1/m, z1.h, z2.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    mov x0, sp
    ADDR x10, expected
    mov x12, #8
check_loop:
    ld1b {z0.b}, p0/z, [x0]
    ld1b {z1.b}, p0/z, [x10]
    cmpne p2.b, p0/z, z0.b, z1.b
    ptest p0, p2.b
    b.ne fail
    add x0, x0, #16
    add x10, x10, #16
    subs x12, x12, #1
    b.ne check_loop
    add sp, sp, #128
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #70
    mov x8, #94
    svc #0
.section .data
.balign 64
d_fmla_full: .hword 15360,16384,0,17408,48640,14336,18432,15872
a_fmla_full: .hword 16384,16896,14336,48128,16384,17408,15360,49152
b_fmla_full: .hword 14336,15360,16384,13312,15360,14336,16896,14336
d_fmla_part: .hword 15360,16384,0,17408,48640,14336,18432,15872
a_fmla_part: .hword 16384,16896,14336,48128,16384,17408,15360,49152
b_fmla_part: .hword 14336,15360,16384,13312,15360,14336,16896,14336
d_fmls_full: .hword 15360,16384,0,17408,48640,14336,18432,15872
a_fmls_full: .hword 16384,16896,14336,48128,16384,17408,15360,49152
b_fmls_full: .hword 14336,15360,16384,13312,15360,14336,16896,14336
d_fmls_part: .hword 15360,16384,0,17408,48640,14336,18432,15872
a_fmls_part: .hword 16384,16896,14336,48128,16384,17408,15360,49152
b_fmls_part: .hword 14336,15360,16384,13312,15360,14336,16896,14336
d_fmad_full: .hword 15360,16384,0,17408,48640,14336,18432,15872
a_fmad_full: .hword 16384,16896,14336,48128,16384,17408,15360,49152
b_fmad_full: .hword 14336,15360,16384,13312,15360,14336,16896,14336
d_fmad_part: .hword 15360,16384,0,17408,48640,14336,18432,15872
a_fmad_part: .hword 16384,16896,14336,48128,16384,17408,15360,49152
b_fmad_part: .hword 14336,15360,16384,13312,15360,14336,16896,14336
d_fmsb_full: .hword 15360,16384,0,17408,48640,14336,18432,15872
a_fmsb_full: .hword 16384,16896,14336,48128,16384,17408,15360,49152
b_fmsb_full: .hword 14336,15360,16384,13312,15360,14336,16896,14336
d_fmsb_part: .hword 15360,16384,0,17408,48640,14336,18432,15872
a_fmsb_part: .hword 16384,16896,14336,48128,16384,17408,15360,49152
b_fmsb_part: .hword 14336,15360,16384,13312,15360,14336,16896,14336
.balign 16
expected: .byte 0,64,0,69,0,60,128,67,0,56,0,65,128,73,0,56,0,64,0,69,0,60,128,67,0,56,0,56,0,72,0,62,0,0,0,188,0,188,64,68,0,195,0,190,0,69,0,65,0,0,0,188,0,188,64,68,0,195,0,56,0,72,0,62,0,65,0,71,0,64,128,195,0,192,0,65,128,73,0,193,0,65,0,71,0,64,128,195,0,192,0,56,0,72,0,62,0,190,0,197,0,64,64,68,0,68,0,190,0,197,0,67,0,190,0,197,0,64,64,68,0,68,0,56,0,72,0,62
