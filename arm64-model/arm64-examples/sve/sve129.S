// SPDX-License-Identifier: Apache-2.0
// Exercises SVE FP16 FRINTN/P/M/Z/A/X/I with full and partial predicates at VL=128.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    sub sp, sp, #160
    ptrue p0.b
    mov x9, sp
    ADDR x1, src_n_full
    ADDR x2, init_n_full
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x2]
    frintn z0.h, p0/m, z1.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, src_p_full
    ADDR x2, init_p_full
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x2]
    frintp z0.h, p0/m, z1.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, src_m_full
    ADDR x2, init_m_full
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x2]
    frintm z0.h, p0/m, z1.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, src_z_full
    ADDR x2, init_z_full
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x2]
    frintz z0.h, p0/m, z1.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, src_a_full
    ADDR x2, init_a_full
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x2]
    frinta z0.h, p0/m, z1.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, src_x_full
    ADDR x2, init_x_full
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x2]
    frintx z0.h, p0/m, z1.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, src_i_full
    ADDR x2, init_i_full
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x2]
    frinti z0.h, p0/m, z1.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, src_n_part
    ADDR x2, init_n_part
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x2]
    mov x4, #3
    whilelt p1.h, xzr, x4
    frintn z0.h, p1/m, z1.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, src_z_part
    ADDR x2, init_z_part
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x2]
    mov x4, #4
    whilelt p1.h, xzr, x4
    frintz z0.h, p1/m, z1.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, src_a_part
    ADDR x2, init_a_part
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x2]
    mov x4, #5
    whilelt p1.h, xzr, x4
    frinta z0.h, p1/m, z1.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    mov x0, sp
    ADDR x10, expected
    mov x12, #10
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
    add sp, sp, #160
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #70
    mov x8, #94
    svc #0
.section .data
.balign 64
src_n_full: .hword 15872,48640,16000,48768,16384,49152,14336,47104
init_n_full: .hword 57005,57005,57005,57005,57005,57005,57005,57005
src_p_full: .hword 15872,48640,16000,48768,16384,49152,14336,47104
init_p_full: .hword 57005,57005,57005,57005,57005,57005,57005,57005
src_m_full: .hword 15872,48640,16000,48768,16384,49152,14336,47104
init_m_full: .hword 57005,57005,57005,57005,57005,57005,57005,57005
src_z_full: .hword 15872,48640,16000,48768,16384,49152,14336,47104
init_z_full: .hword 57005,57005,57005,57005,57005,57005,57005,57005
src_a_full: .hword 15872,48640,16000,48768,16384,49152,14336,47104
init_a_full: .hword 57005,57005,57005,57005,57005,57005,57005,57005
src_x_full: .hword 15872,48640,16000,48768,16384,49152,14336,47104
init_x_full: .hword 57005,57005,57005,57005,57005,57005,57005,57005
src_i_full: .hword 15872,48640,16000,48768,16384,49152,14336,47104
init_i_full: .hword 57005,57005,57005,57005,57005,57005,57005,57005
src_n_part: .hword 15872,48640,16000,48768,16384,49152,14336,47104
init_n_part: .hword 4369,8738,13107,17476,21845,26214,30583,34952
src_z_part: .hword 15872,48640,16000,48768,16384,49152,14336,47104
init_z_part: .hword 8738,13107,17476,21845,26214,30583,34952,39321
src_a_part: .hword 15872,48640,16000,48768,16384,49152,14336,47104
init_a_part: .hword 13107,17476,21845,26214,30583,34952,39321,43690
.balign 16
expected: .byte 0,64,0,192,0,64,0,192,0,64,0,192,0,0,0,128,0,64,0,188,0,64,0,188,0,64,0,192,0,60,0,128,0,60,0,192,0,60,0,192,0,64,0,192,0,0,0,188,0,60,0,188,0,60,0,188,0,64,0,192,0,0,0,128,0,64,0,192,0,64,0,192,0,64,0,192,0,60,0,188,0,64,0,192,0,64,0,192,0,64,0,192,0,0,0,128,0,64,0,192,0,64,0,192,0,64,0,192,0,0,0,128,0,64,0,192,0,64,68,68,85,85,102,102,119,119,136,136,0,60,0,188,0,60,0,188,102,102,119,119,136,136,153,153,0,64,0,192,0,64,0,192,0,64,136,136,153,153,170,170
