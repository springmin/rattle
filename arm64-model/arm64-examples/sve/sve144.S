// SPDX-License-Identifier: Apache-2.0
// Exercises SVE2 saturating predicate-count increments/decrements SQINCP/UQINCP/SQDECP/UQDECP at VL=256.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    sub sp, sp, #1024
    ptrue p0.b
    mov x4, #3
    whilelt p1.h, xzr, x4
    mov x0, #100
    sqincp x0, p1.h
    str x0, [sp, #0]
    mov x0, #-1
    lsr x0, x0, #1
    sqincp x0, p1.h
    str x0, [sp, #8]
    mov x0, #1
    lsl x0, x0, #63
    sqincp x0, p1.h
    str x0, [sp, #16]
    mov x0, #100
    uqincp x0, p1.h
    str x0, [sp, #24]
    mov x0, #-1
    uqincp x0, p1.h
    str x0, [sp, #32]
    mov x0, #100
    uqdecp x0, p1.h
    str x0, [sp, #40]
    mov x0, #0
    uqdecp x0, p1.h
    str x0, [sp, #48]
    mov x0, #100
    sqdecp x0, p1.h
    str x0, [sp, #56]
    mov x0, #1
    lsl x0, x0, #63
    sqdecp x0, p1.h
    str x0, [sp, #64]
    mov x0, #-1
    lsr x0, x0, #1
    sqdecp x0, p1.h
    str x0, [sp, #72]
    mov x4, #0
    whilelt p2.h, xzr, x4
    mov x0, #100
    sqincp x0, p2.h
    str x0, [sp, #80]
    ADDR x1, src_h
    ld1h {z1.h}, p0/z, [x1]
    sqincp z1.h, p1
    add x9, sp, #96
    st1h {z1.h}, p0, [x9]
    ADDR x1, src_h
    ld1h {z1.h}, p0/z, [x1]
    uqincp z1.h, p1
    add x9, sp, #128
    st1h {z1.h}, p0, [x9]
    ADDR x1, src_h
    ld1h {z1.h}, p0/z, [x1]
    sqdecp z1.h, p1
    add x9, sp, #160
    st1h {z1.h}, p0, [x9]
    ADDR x1, src_h
    ld1h {z1.h}, p0/z, [x1]
    uqdecp z1.h, p1
    add x9, sp, #192
    st1h {z1.h}, p0, [x9]
    ADDR x1, src_h
    ld1h {z1.h}, p0/z, [x1]
    sqincp z1.h, p2
    add x9, sp, #224
    st1h {z1.h}, p0, [x9]
    ldr x4, [sp, #0]
    ADDR x10, exp_sc_sqincp_normal
    ldr x2, [x10]
    cmp x4, x2
    b.ne fail
    ldr x4, [sp, #8]
    ADDR x10, exp_sc_sqincp_max
    ldr x2, [x10]
    cmp x4, x2
    b.ne fail
    ldr x4, [sp, #16]
    ADDR x10, exp_sc_sqincp_min
    ldr x2, [x10]
    cmp x4, x2
    b.ne fail
    ldr x4, [sp, #24]
    ADDR x10, exp_sc_uqincp_normal
    ldr x2, [x10]
    cmp x4, x2
    b.ne fail
    ldr x4, [sp, #32]
    ADDR x10, exp_sc_uqincp_max
    ldr x2, [x10]
    cmp x4, x2
    b.ne fail
    ldr x4, [sp, #40]
    ADDR x10, exp_sc_uqdecp_normal
    ldr x2, [x10]
    cmp x4, x2
    b.ne fail
    ldr x4, [sp, #48]
    ADDR x10, exp_sc_uqdecp_zero
    ldr x2, [x10]
    cmp x4, x2
    b.ne fail
    ldr x4, [sp, #56]
    ADDR x10, exp_sc_sqdecp_normal
    ldr x2, [x10]
    cmp x4, x2
    b.ne fail
    ldr x4, [sp, #64]
    ADDR x10, exp_sc_sqdecp_min
    ldr x2, [x10]
    cmp x4, x2
    b.ne fail
    ldr x4, [sp, #72]
    ADDR x10, exp_sc_sqdecp_max
    ldr x2, [x10]
    cmp x4, x2
    b.ne fail
    ldr x4, [sp, #80]
    ADDR x10, exp_sc_empty
    ldr x2, [x10]
    cmp x4, x2
    b.ne fail
    mov x0, sp
    add x0, sp, #96
    ADDR x10, expected_vec_all
    mov x12, #5
vec_check:
    ld1b {z0.b}, p0/z, [x0]
    ld1b {z1.b}, p0/z, [x10]
    cmpne p2.b, p0/z, z0.b, z1.b
    ptest p0, p2.b
    b.ne fail
    add x0, x0, #32
    add x10, x10, #32
    subs x12, x12, #1
    b.ne vec_check
    add sp, sp, #1024
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #70
    mov x8, #94
    svc #0
.section .data
.balign 16
src_h: .hword 0,10,32760,32767,32768,32769,65530,65535,1,2,3,4,32764,65534,4660,32770
.balign 16
exp_sc_sqincp_normal: .quad 0x0000000000000067
exp_sc_sqincp_max: .quad 0x7FFFFFFFFFFFFFFF
exp_sc_sqincp_min: .quad 0x8000000000000003
exp_sc_uqincp_normal: .quad 0x0000000000000067
exp_sc_uqincp_max: .quad 0xFFFFFFFFFFFFFFFF
exp_sc_uqdecp_normal: .quad 0x0000000000000061
exp_sc_uqdecp_zero: .quad 0x0000000000000000
exp_sc_sqdecp_normal: .quad 0x0000000000000061
exp_sc_sqdecp_min: .quad 0x8000000000000000
exp_sc_sqdecp_max: .quad 0x7FFFFFFFFFFFFFFC
exp_sc_empty: .quad 100
exp_vec_empty: .byte 0,0,10,0,248,127,255,127,0,128,1,128,250,255,255,255,1,0,2,0,3,0,4,0,252,127,254,255,52,18,2,128
expected_vec_all: .byte 3,0,13,0,251,127,255,127,3,128,4,128,253,255,2,0,4,0,5,0,6,0,7,0,255,127,1,0,55,18,5,128,3,0,13,0,251,127,2,128,3,128,4,128,253,255,255,255,4,0,5,0,6,0,7,0,255,127,255,255,55,18,5,128,253,255,7,0,245,127,252,127,0,128,0,128,247,255,252,255,254,255,255,255,0,0,1,0,249,127,251,255,49,18,0,128,0,0,7,0,245,127,252,127,253,127,254,127,247,255,252,255,0,0,0,0,0,0,1,0,249,127,251,255,49,18,255,127,0,0,10,0,248,127,255,127,0,128,1,128,250,255,255,255,1,0,2,0,3,0,4,0,252,127,254,255,52,18,2,128
