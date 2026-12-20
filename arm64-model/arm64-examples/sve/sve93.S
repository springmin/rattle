// SPDX-License-Identifier: Apache-2.0
// Exercises SVE2 LD1RQB/H/W/D load-and-replicate quadword addressing and predicates at VL=256.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    sub sp, sp, #288
    ptrue p0.b
    mov x9, sp
    mov x0, #0
    mov x1, #5
    whilelt p1.b, x0, x1
    ADDR x2, data
    .word 0xa4012440
    st1b {z0.b}, p0, [x9]
    add x9, x9, #32
    mov x1, #3
    whilelt p1.h, x0, x1
    ADDR x2, data
    .word 0xa4822440
    st1b {z0.b}, p0, [x9]
    add x9, x9, #32
    mov x1, #3
    whilelt p1.s, x0, x1
    ADDR x2, data
    .word 0xa5032440
    st1b {z0.b}, p0, [x9]
    add x9, x9, #32
    mov x1, #1
    whilelt p1.d, x0, x1
    ADDR x2, data
    mov x3, #2
    .word 0xa5830440
    st1b {z0.b}, p0, [x9]
    add x9, x9, #32
    mov x1, #5
    whilelt p1.b, x0, x1
    ADDR x2, data
    mov x3, #2
    .word 0xa4030440
    st1b {z0.b}, p0, [x9]
    add x9, x9, #32
    ADDR x2, data
    .word 0xa4002040
    st1b {z0.b}, p0, [x9]
    add x9, x9, #32
    mov x1, #4
    whilelt p7.b, x0, x1
    ADDR x2, data
    .word 0xa4043c5f
    st1b {z31.b}, p0, [x9]
    add x9, x9, #32
    mov x0, sp
    ADDR x1, all_exp
    mov x2, #224
check_loop:
    ldrb w3, [x0], #1
    ldrb w4, [x1], #1
    cmp w3, w4
    b.ne fail
    subs x2, x2, #1
    b.ne check_loop
    add sp, sp, #288
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #70
    mov x8, #94
    svc #0
.section .data
.balign 16
data: .byte 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79
.balign 16
all_exp:
    .byte 16,17,18,19,20,0,0,0,0,0,0,0,0,0,0,0,16,17,18,19,20,0,0,0,0,0,0,0,0,0,0,0,32,33,34,35,36,37,0,0,0,0,0,0,0,0,0,0,32,33,34,35,36,37,0,0,0,0,0,0,0,0,0,0,48,49,50,51,52,53,54,55,56,57,58,59,0,0,0,0,48,49,50,51,52,53,54,55,56,57,58,59,0,0,0,0,16,17,18,19,20,21,22,23,0,0,0,0,0,0,0,0,16,17,18,19,20,21,22,23,0,0,0,0,0,0,0,0,2,3,4,5,6,0,0,0,0,0,0,0,0,0,0,0,2,3,4,5,6,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,64,65,66,67,0,0,0,0,0,0,0,0,0,0,0,0,64,65,66,67,0,0,0,0,0,0,0,0,0,0,0,0
