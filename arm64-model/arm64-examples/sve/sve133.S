// SPDX-License-Identifier: Apache-2.0
// Exercises SVE FP16 binary FADD/FSUB/FMUL/FDIV/FMAX/FMIN/FMAXNM/FMINNM at VL=128.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    sub sp, sp, #304
    ptrue p0.b
    mov x9, sp
    ADDR x1, lhs_fadd_full
    ADDR x2, rhs_fadd_full
    ADDR x3, dst_fadd_full
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x3]
    ld1h {z2.h}, p0/z, [x2]
    fadd z0.h, p0/m, z0.h, z2.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, lhs_fadd_part
    ADDR x2, rhs_fadd_part
    ADDR x3, dst_fadd_part
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x3]
    ld1h {z2.h}, p0/z, [x2]
    mov x4, #5
    whilelt p1.h, xzr, x4
    fadd z0.h, p1/m, z0.h, z2.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, lhs_fsub_full
    ADDR x2, rhs_fsub_full
    ADDR x3, dst_fsub_full
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x3]
    ld1h {z2.h}, p0/z, [x2]
    fsub z0.h, p0/m, z0.h, z2.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, lhs_fsub_part
    ADDR x2, rhs_fsub_part
    ADDR x3, dst_fsub_part
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x3]
    ld1h {z2.h}, p0/z, [x2]
    mov x4, #5
    whilelt p1.h, xzr, x4
    fsub z0.h, p1/m, z0.h, z2.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, lhs_fmul_full
    ADDR x2, rhs_fmul_full
    ADDR x3, dst_fmul_full
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x3]
    ld1h {z2.h}, p0/z, [x2]
    fmul z0.h, p0/m, z0.h, z2.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, lhs_fmul_part
    ADDR x2, rhs_fmul_part
    ADDR x3, dst_fmul_part
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x3]
    ld1h {z2.h}, p0/z, [x2]
    mov x4, #5
    whilelt p1.h, xzr, x4
    fmul z0.h, p1/m, z0.h, z2.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, lhs_fdiv_full
    ADDR x2, rhs_fdiv_full
    ADDR x3, dst_fdiv_full
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x3]
    ld1h {z2.h}, p0/z, [x2]
    fdiv z0.h, p0/m, z0.h, z2.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, lhs_fdiv_part
    ADDR x2, rhs_fdiv_part
    ADDR x3, dst_fdiv_part
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x3]
    ld1h {z2.h}, p0/z, [x2]
    mov x4, #5
    whilelt p1.h, xzr, x4
    fdiv z0.h, p1/m, z0.h, z2.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, lhs_fmax_full
    ADDR x2, rhs_fmax_full
    ADDR x3, dst_fmax_full
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x3]
    ld1h {z2.h}, p0/z, [x2]
    fmax z0.h, p0/m, z0.h, z2.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, lhs_fmax_part
    ADDR x2, rhs_fmax_part
    ADDR x3, dst_fmax_part
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x3]
    ld1h {z2.h}, p0/z, [x2]
    mov x4, #5
    whilelt p1.h, xzr, x4
    fmax z0.h, p1/m, z0.h, z2.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, lhs_fmin_full
    ADDR x2, rhs_fmin_full
    ADDR x3, dst_fmin_full
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x3]
    ld1h {z2.h}, p0/z, [x2]
    fmin z0.h, p0/m, z0.h, z2.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, lhs_fmin_part
    ADDR x2, rhs_fmin_part
    ADDR x3, dst_fmin_part
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x3]
    ld1h {z2.h}, p0/z, [x2]
    mov x4, #5
    whilelt p1.h, xzr, x4
    fmin z0.h, p1/m, z0.h, z2.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, lhs_fmaxnm_full
    ADDR x2, rhs_fmaxnm_full
    ADDR x3, dst_fmaxnm_full
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x3]
    ld1h {z2.h}, p0/z, [x2]
    fmaxnm z0.h, p0/m, z0.h, z2.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, lhs_fmaxnm_part
    ADDR x2, rhs_fmaxnm_part
    ADDR x3, dst_fmaxnm_part
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x3]
    ld1h {z2.h}, p0/z, [x2]
    mov x4, #5
    whilelt p1.h, xzr, x4
    fmaxnm z0.h, p1/m, z0.h, z2.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, lhs_fminnm_full
    ADDR x2, rhs_fminnm_full
    ADDR x3, dst_fminnm_full
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x3]
    ld1h {z2.h}, p0/z, [x2]
    fminnm z0.h, p0/m, z0.h, z2.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, lhs_fminnm_part
    ADDR x2, rhs_fminnm_part
    ADDR x3, dst_fminnm_part
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x3]
    ld1h {z2.h}, p0/z, [x2]
    mov x4, #5
    whilelt p1.h, xzr, x4
    fminnm z0.h, p1/m, z0.h, z2.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, lhs_fadd_unpred
    ADDR x2, rhs_fadd_unpred
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z2.h}, p0/z, [x2]
    mov z0.h, #0
    fadd z0.h, z1.h, z2.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, lhs_fsub_unpred
    ADDR x2, rhs_fsub_unpred
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z2.h}, p0/z, [x2]
    mov z0.h, #0
    fsub z0.h, z1.h, z2.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, lhs_fmul_unpred
    ADDR x2, rhs_fmul_unpred
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z2.h}, p0/z, [x2]
    mov z0.h, #0
    fmul z0.h, z1.h, z2.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    mov x0, sp
    ADDR x10, expected
    mov x12, #19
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
    add sp, sp, #304
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #70
    mov x8, #94
    svc #0
.section .data
.balign 64
lhs_fadd_full: .hword 15872,49152,14336,46080,17408,50688,0,32256
rhs_fadd_full: .hword 16384,50176,14336,13312,17408,49152,15360,16384
dst_fadd_full: .hword 15872,49152,14336,46080,17408,50688,0,32256
lhs_fadd_part: .hword 15872,49152,14336,46080,17408,50688,0,32256
rhs_fadd_part: .hword 16384,50176,14336,13312,17408,49152,15360,16384
dst_fadd_part: .hword 15872,49152,14336,46080,17408,50688,0,32256
lhs_fsub_full: .hword 15872,49152,14336,46080,17408,50688,0,32256
rhs_fsub_full: .hword 16384,50176,14336,13312,17408,49152,15360,16384
dst_fsub_full: .hword 15872,49152,14336,46080,17408,50688,0,32256
lhs_fsub_part: .hword 15872,49152,14336,46080,17408,50688,0,32256
rhs_fsub_part: .hword 16384,50176,14336,13312,17408,49152,15360,16384
dst_fsub_part: .hword 15872,49152,14336,46080,17408,50688,0,32256
lhs_fmul_full: .hword 15872,49152,14336,46080,17408,50688,0,32256
rhs_fmul_full: .hword 16384,50176,14336,13312,17408,49152,15360,16384
dst_fmul_full: .hword 15872,49152,14336,46080,17408,50688,0,32256
lhs_fmul_part: .hword 15872,49152,14336,46080,17408,50688,0,32256
rhs_fmul_part: .hword 16384,50176,14336,13312,17408,49152,15360,16384
dst_fmul_part: .hword 15872,49152,14336,46080,17408,50688,0,32256
lhs_fdiv_full: .hword 15872,49152,14336,46080,17408,50688,0,32256
rhs_fdiv_full: .hword 16384,50176,14336,13312,17408,49152,15360,16384
dst_fdiv_full: .hword 15872,49152,14336,46080,17408,50688,0,32256
lhs_fdiv_part: .hword 15872,49152,14336,46080,17408,50688,0,32256
rhs_fdiv_part: .hword 16384,50176,14336,13312,17408,49152,15360,16384
dst_fdiv_part: .hword 15872,49152,14336,46080,17408,50688,0,32256
lhs_fmax_full: .hword 15872,49152,14336,46080,17408,50688,0,32256
rhs_fmax_full: .hword 16384,50176,14336,13312,17408,49152,15360,16384
dst_fmax_full: .hword 15872,49152,14336,46080,17408,50688,0,32256
lhs_fmax_part: .hword 15872,49152,14336,46080,17408,50688,0,32256
rhs_fmax_part: .hword 16384,50176,14336,13312,17408,49152,15360,16384
dst_fmax_part: .hword 15872,49152,14336,46080,17408,50688,0,32256
lhs_fmin_full: .hword 15872,49152,14336,46080,17408,50688,0,32256
rhs_fmin_full: .hword 16384,50176,14336,13312,17408,49152,15360,16384
dst_fmin_full: .hword 15872,49152,14336,46080,17408,50688,0,32256
lhs_fmin_part: .hword 15872,49152,14336,46080,17408,50688,0,32256
rhs_fmin_part: .hword 16384,50176,14336,13312,17408,49152,15360,16384
dst_fmin_part: .hword 15872,49152,14336,46080,17408,50688,0,32256
lhs_fmaxnm_full: .hword 15872,49152,14336,46080,17408,50688,0,32256
rhs_fmaxnm_full: .hword 16384,50176,14336,13312,17408,49152,15360,16384
dst_fmaxnm_full: .hword 15872,49152,14336,46080,17408,50688,0,32256
lhs_fmaxnm_part: .hword 15872,49152,14336,46080,17408,50688,0,32256
rhs_fmaxnm_part: .hword 16384,50176,14336,13312,17408,49152,15360,16384
dst_fmaxnm_part: .hword 15872,49152,14336,46080,17408,50688,0,32256
lhs_fminnm_full: .hword 15872,49152,14336,46080,17408,50688,0,32256
rhs_fminnm_full: .hword 16384,50176,14336,13312,17408,49152,15360,16384
dst_fminnm_full: .hword 15872,49152,14336,46080,17408,50688,0,32256
lhs_fminnm_part: .hword 15872,49152,14336,46080,17408,50688,0,32256
rhs_fminnm_part: .hword 16384,50176,14336,13312,17408,49152,15360,16384
dst_fminnm_part: .hword 15872,49152,14336,46080,17408,50688,0,32256
lhs_fadd_unpred: .hword 15872,49152,14336,46080,17408,50688,0,32256
rhs_fadd_unpred: .hword 16384,50176,14336,13312,17408,49152,15360,16384
lhs_fsub_unpred: .hword 15872,49152,14336,46080,17408,50688,0,32256
rhs_fsub_unpred: .hword 16384,50176,14336,13312,17408,49152,15360,16384
lhs_fmul_unpred: .hword 15872,49152,14336,46080,17408,50688,0,32256
rhs_fmul_unpred: .hword 16384,50176,14336,13312,17408,49152,15360,16384
.balign 16
expected: .byte 0,67,0,198,0,60,0,0,0,72,0,200,0,60,0,126,0,67,0,198,0,60,0,0,0,72,0,198,0,0,0,126,0,184,0,64,0,0,0,184,0,0,0,196,0,188,0,126,0,184,0,64,0,0,0,184,0,0,0,198,0,0,0,126,0,66,0,72,0,52,0,172,0,76,0,74,0,0,0,126,0,66,0,72,0,52,0,172,0,76,0,198,0,0,0,126,0,58,0,56,0,60,0,188,0,60,0,66,0,0,0,126,0,58,0,56,0,60,0,188,0,60,0,198,0,0,0,126,0,64,0,192,0,56,0,52,0,68,0,192,0,60,0,126,0,64,0,192,0,56,0,52,0,68,0,198,0,0,0,126,0,62,0,196,0,56,0,180,0,68,0,198,0,0,0,126,0,62,0,196,0,56,0,180,0,68,0,198,0,0,0,126,0,64,0,192,0,56,0,52,0,68,0,192,0,60,0,64,0,64,0,192,0,56,0,52,0,68,0,198,0,0,0,126,0,62,0,196,0,56,0,180,0,68,0,198,0,0,0,64,0,62,0,196,0,56,0,180,0,68,0,198,0,0,0,126,0,67,0,198,0,60,0,0,0,72,0,200,0,60,0,126,0,184,0,64,0,0,0,184,0,0,0,196,0,188,0,126,0,66,0,72,0,52,0,172,0,76,0,74,0,0,0,126
