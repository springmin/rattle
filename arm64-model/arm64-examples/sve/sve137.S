// SPDX-License-Identifier: Apache-2.0
// Exercises SVE FP16 FNMLA/FNMLS/FNMAD/FNMSB with full and partial predicates at VL=128.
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
    ADDR x1, d_fnmla_full
    ADDR x2, a_fnmla_full
    ADDR x3, b_fnmla_full
    ld1h {z0.h}, p0/z, [x1]
    ld1h {z1.h}, p0/z, [x2]
    ld1h {z2.h}, p0/z, [x3]
    fnmla z0.h, p0/m, z1.h, z2.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, d_fnmla_part
    ADDR x2, a_fnmla_part
    ADDR x3, b_fnmla_part
    ld1h {z0.h}, p0/z, [x1]
    ld1h {z1.h}, p0/z, [x2]
    ld1h {z2.h}, p0/z, [x3]
    mov x4, #5
    whilelt p1.h, xzr, x4
    fnmla z0.h, p1/m, z1.h, z2.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, d_fnmls_full
    ADDR x2, a_fnmls_full
    ADDR x3, b_fnmls_full
    ld1h {z0.h}, p0/z, [x1]
    ld1h {z1.h}, p0/z, [x2]
    ld1h {z2.h}, p0/z, [x3]
    fnmls z0.h, p0/m, z1.h, z2.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, d_fnmls_part
    ADDR x2, a_fnmls_part
    ADDR x3, b_fnmls_part
    ld1h {z0.h}, p0/z, [x1]
    ld1h {z1.h}, p0/z, [x2]
    ld1h {z2.h}, p0/z, [x3]
    mov x4, #5
    whilelt p1.h, xzr, x4
    fnmls z0.h, p1/m, z1.h, z2.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, d_fnmad_full
    ADDR x2, a_fnmad_full
    ADDR x3, b_fnmad_full
    ld1h {z0.h}, p0/z, [x1]
    ld1h {z1.h}, p0/z, [x2]
    ld1h {z2.h}, p0/z, [x3]
    fnmad z0.h, p0/m, z1.h, z2.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, d_fnmad_part
    ADDR x2, a_fnmad_part
    ADDR x3, b_fnmad_part
    ld1h {z0.h}, p0/z, [x1]
    ld1h {z1.h}, p0/z, [x2]
    ld1h {z2.h}, p0/z, [x3]
    mov x4, #5
    whilelt p1.h, xzr, x4
    fnmad z0.h, p1/m, z1.h, z2.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, d_fnmsb_full
    ADDR x2, a_fnmsb_full
    ADDR x3, b_fnmsb_full
    ld1h {z0.h}, p0/z, [x1]
    ld1h {z1.h}, p0/z, [x2]
    ld1h {z2.h}, p0/z, [x3]
    fnmsb z0.h, p0/m, z1.h, z2.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, d_fnmsb_part
    ADDR x2, a_fnmsb_part
    ADDR x3, b_fnmsb_part
    ld1h {z0.h}, p0/z, [x1]
    ld1h {z1.h}, p0/z, [x2]
    ld1h {z2.h}, p0/z, [x3]
    mov x4, #5
    whilelt p1.h, xzr, x4
    fnmsb z0.h, p1/m, z1.h, z2.h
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
d_fnmla_full: .hword 15872,16384,14336,17408,48640,14336,18432,15872
a_fnmla_full: .hword 16384,16896,14336,48128,16384,17408,15360,49152
b_fnmla_full: .hword 14336,15360,16384,13312,15360,14336,16896,14336
d_fnmla_part: .hword 15872,16384,14336,17408,48640,14336,18432,15872
a_fnmla_part: .hword 16384,16896,14336,48128,16384,17408,15360,49152
b_fnmla_part: .hword 14336,15360,16384,13312,15360,14336,16896,14336
d_fnmls_full: .hword 15872,16384,14336,17408,48640,14336,18432,15872
a_fnmls_full: .hword 16384,16896,14336,48128,16384,17408,15360,49152
b_fnmls_full: .hword 14336,15360,16384,13312,15360,14336,16896,14336
d_fnmls_part: .hword 15872,16384,14336,17408,48640,14336,18432,15872
a_fnmls_part: .hword 16384,16896,14336,48128,16384,17408,15360,49152
b_fnmls_part: .hword 14336,15360,16384,13312,15360,14336,16896,14336
d_fnmad_full: .hword 15872,16384,14336,17408,48640,14336,18432,15872
a_fnmad_full: .hword 16384,16896,14336,48128,16384,17408,15360,49152
b_fnmad_full: .hword 14336,15360,16384,13312,15360,14336,16896,14336
d_fnmad_part: .hword 15872,16384,14336,17408,48640,14336,18432,15872
a_fnmad_part: .hword 16384,16896,14336,48128,16384,17408,15360,49152
b_fnmad_part: .hword 14336,15360,16384,13312,15360,14336,16896,14336
d_fnmsb_full: .hword 15872,16384,14336,17408,48640,14336,18432,15872
a_fnmsb_full: .hword 16384,16896,14336,48128,16384,17408,15360,49152
b_fnmsb_full: .hword 14336,15360,16384,13312,15360,14336,16896,14336
d_fnmsb_part: .hword 15872,16384,14336,17408,48640,14336,18432,15872
a_fnmsb_part: .hword 16384,16896,14336,48128,16384,17408,15360,49152
b_fnmsb_part: .hword 14336,15360,16384,13312,15360,14336,16896,14336
.balign 16
expected: .byte 0,193,0,197,0,190,128,195,0,184,0,193,128,201,0,184,0,193,0,197,0,190,128,195,0,184,0,56,0,72,0,62,0,184,0,60,0,56,64,196,0,67,0,62,0,197,0,193,0,184,0,60,0,56,64,196,0,67,0,56,0,72,0,62,0,195,0,199,128,192,128,67,0,64,0,193,128,201,0,65,0,195,0,199,128,192,128,67,0,64,0,56,0,72,0,62,0,65,0,69,0,191,64,196,0,196,0,62,0,69,0,195,0,65,0,69,0,191,64,196,0,196,0,56,0,72,0,62
