// SPDX-License-Identifier: Apache-2.0
// Exercises SVE FP16 SCVTF/UCVTF/FCVTZS/FCVTZU with full and partial predicates at VL=128.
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
    ADDR x1, src_scvtf_full
    ADDR x2, init_scvtf_full
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x2]
    scvtf z0.h, p0/m, z1.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, src_scvtf_part
    ADDR x2, init_scvtf_part
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x2]
    mov x4, #5
    whilelt p1.h, xzr, x4
    scvtf z0.h, p1/m, z1.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, src_ucvtf_full
    ADDR x2, init_ucvtf_full
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x2]
    ucvtf z0.h, p0/m, z1.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, src_ucvtf_part
    ADDR x2, init_ucvtf_part
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x2]
    mov x4, #5
    whilelt p1.h, xzr, x4
    ucvtf z0.h, p1/m, z1.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, src_fcvtzs_full
    ADDR x2, init_fcvtzs_full
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x2]
    fcvtzs z0.h, p0/m, z1.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, src_fcvtzs_part
    ADDR x2, init_fcvtzs_part
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x2]
    mov x4, #5
    whilelt p1.h, xzr, x4
    fcvtzs z0.h, p1/m, z1.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, src_fcvtzu_full
    ADDR x2, init_fcvtzu_full
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x2]
    fcvtzu z0.h, p0/m, z1.h
    st1h {z0.h}, p0, [x9]
    add x9, x9, #16
    ADDR x1, src_fcvtzu_part
    ADDR x2, init_fcvtzu_part
    ld1h {z1.h}, p0/z, [x1]
    ld1h {z0.h}, p0/z, [x2]
    mov x4, #5
    whilelt p1.h, xzr, x4
    fcvtzu z0.h, p1/m, z1.h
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
src_scvtf_full: .hword 0,1,65535,32767,32768,2049,31743,32769
init_scvtf_full: .hword 57005,57005,57005,57005,57005,57005,57005,57005
src_scvtf_part: .hword 0,1,65535,32767,32768,2049,31743,32769
init_scvtf_part: .hword 4369,8738,13107,17476,21845,26214,30583,34952
src_ucvtf_full: .hword 0,1,65535,32767,32768,2049,31743,32769
init_ucvtf_full: .hword 57005,57005,57005,57005,57005,57005,57005,57005
src_ucvtf_part: .hword 0,1,65535,32767,32768,2049,31743,32769
init_ucvtf_part: .hword 4369,8738,13107,17476,21845,26214,30583,34952
src_fcvtzs_full: .hword 15872,48640,15360,31743,64511,31744,64512,32256
init_fcvtzs_full: .hword 57005,57005,57005,57005,57005,57005,57005,57005
src_fcvtzs_part: .hword 15872,48640,15360,31743,64511,31744,64512,32256
init_fcvtzs_part: .hword 4369,8738,13107,17476,21845,26214,30583,34952
src_fcvtzu_full: .hword 15872,48640,15360,31743,64511,31744,64512,32256
init_fcvtzu_full: .hword 57005,57005,57005,57005,57005,57005,57005,57005
src_fcvtzu_part: .hword 15872,48640,15360,31743,64511,31744,64512,32256
init_fcvtzu_part: .hword 4369,8738,13107,17476,21845,26214,30583,34952
.balign 16
expected: .byte 0,0,0,60,0,188,0,120,0,248,0,104,192,119,0,248,0,0,0,60,0,188,0,120,0,248,102,102,119,119,136,136,0,0,0,60,0,124,0,120,0,120,0,104,192,119,0,120,0,0,0,60,0,124,0,120,0,120,102,102,119,119,136,136,1,0,255,255,1,0,255,127,0,128,255,127,0,128,0,0,1,0,255,255,1,0,255,127,0,128,102,102,119,119,136,136,1,0,0,0,1,0,224,255,0,0,255,255,0,0,0,0,1,0,0,0,1,0,224,255,0,0,102,102,119,119,136,136
