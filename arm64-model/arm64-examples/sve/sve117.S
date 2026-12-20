// SPDX-License-Identifier: Apache-2.0
// Exercises SVE INSR scalar insert and FABD floating absolute difference at VL=128.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    mov x11, #176
    sub sp, sp, x11
    ptrue p0.b
    mov x9, sp
    ADDR x1, ins0
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, iv0
    ldr x2, [x1]
    insr z0.b, w2
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, ins1
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, ins1
    ld1b {z5.b}, p0/z, [x1]
    ADDR x1, iv1
    ldr x2, [x1]
    insr z5.h, w2
    st1b {z5.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, ins2
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, iv2
    ldr x2, [x1]
    insr z0.s, w2
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, ins3
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, ins3
    ld1b {z31.b}, p0/z, [x1]
    ADDR x1, iv3
    ldr x2, [x1]
    insr z31.d, x2
    st1b {z31.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, ins4
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, ins4
    ld1b {z5.b}, p0/z, [x1]
    ADDR x1, iv4
    ldr x2, [x1]
    insr z5.s, w2
    st1b {z5.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, fa5
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, fb5
    ld1b {z1.b}, p0/z, [x1]
    ptrue p1.b
    fabd z0.h, p1/m, z0.h, z1.h
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, fa6
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, fb6
    ld1b {z1.b}, p0/z, [x1]
    mov x4, #9
    whilelt p1.b, xzr, x4
    fabd z0.h, p1/m, z0.h, z1.h
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, fa7
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, fb7
    ld1b {z1.b}, p0/z, [x1]
    ptrue p1.b
    fabd z0.s, p1/m, z0.s, z1.s
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, fa8
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, fb8
    ld1b {z1.b}, p0/z, [x1]
    mov x4, #9
    whilelt p1.b, xzr, x4
    fabd z0.s, p1/m, z0.s, z1.s
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, fa9
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, fb9
    ld1b {z1.b}, p0/z, [x1]
    ptrue p1.b
    fabd z0.d, p1/m, z0.d, z1.d
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    ADDR x1, fa10
    ld1b {z0.b}, p0/z, [x1]
    ADDR x1, fb10
    ld1b {z1.b}, p0/z, [x1]
    mov x4, #9
    whilelt p1.b, xzr, x4
    fabd z0.d, p1/m, z0.d, z1.d
    st1b {z0.b}, p0, [x9]
    add x9, x9, #16
    mov x0, sp
    ADDR x10, expected
    mov x12, #11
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
    add sp, sp, x11
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #70
    mov x8, #94
    svc #0
.section .data
.balign 64
ins0: .byte 3,14,25,36,47,58,69,80,91,102,113,124,135,146,157,168
iv0: .quad 0x00000000123456AB
ins1: .byte 40,51,62,73,84,95,106,117,128,139,150,161,172,183,194,205
iv1: .quad 0x000000000000CDEF
ins2: .byte 77,88,99,110,121,132,143,154,165,176,187,198,209,220,231,242
iv2: .quad 0x0000000089ABCDEF
ins3: .byte 114,125,136,147,158,169,180,191,202,213,224,235,246,1,12,23
iv3: .quad 0xFEDCBA9876543210
ins4: .byte 151,162,173,184,195,206,217,228,239,250,5,16,27,38,49,60
iv4: .quad 0x0000000000000000
fa5: .byte 0,62,128,192,0,0,0,184,0,66,0,64,0,196,0,52
fb5: .byte 0,188,128,65,0,56,0,60,0,193,0,190,128,68,0,52
fa6: .byte 0,62,128,192,0,0,0,184,0,66,0,64,0,196,0,52
fb6: .byte 0,188,128,65,0,56,0,60,0,193,0,190,128,68,0,52
fa7: .byte 0,0,192,63,0,0,16,192,0,0,0,0,0,0,0,191
fb7: .byte 0,0,128,191,0,0,48,64,0,0,0,63,0,0,128,63
fa8: .byte 0,0,192,63,0,0,16,192,0,0,0,0,0,0,0,191
fb8: .byte 0,0,128,191,0,0,48,64,0,0,0,63,0,0,128,63
fa9: .byte 0,0,0,0,0,0,248,63,0,0,0,0,0,0,2,192
fb9: .byte 0,0,0,0,0,0,240,191,0,0,0,0,0,0,6,64
fa10: .byte 0,0,0,0,0,0,248,63,0,0,0,0,0,0,2,192
fb10: .byte 0,0,0,0,0,0,240,191,0,0,0,0,0,0,6,64
.balign 16
expected: .byte 171,3,14,25,36,47,58,69,80,91,102,113,124,135,146,157,239,205,40,51,62,73,84,95,106,117,128,139,150,161,172,183,239,205,171,137,77,88,99,110,121,132,143,154,165,176,187,198,16,50,84,118,152,186,220,254,114,125,136,147,158,169,180,191,0,0,0,0,151,162,173,184,195,206,217,228,239,250,5,16,0,65,0,69,0,56,0,62,128,69,0,67,64,72,0,0,0,65,0,69,0,56,0,62,128,69,0,64,0,196,0,52,0,0,32,64,0,0,160,64,0,0,0,63,0,0,192,63,0,0,32,64,0,0,160,64,0,0,0,63,0,0,0,191,0,0,0,0,0,0,4,64,0,0,0,0,0,0,20,64,0,0,0,0,0,0,4,64,0,0,0,0,0,0,20,64
