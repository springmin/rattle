// SPDX-License-Identifier: Apache-2.0
// Exercises SVE predicated FDIV/FMAX/FMIN/FMAXNM/FMINNM.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECKQ label
    ldr q7, [sp, #0]
    str q7, [sp, #64]
    ADDR x10, \label
    ldr x4, [sp, #64]
    ldr x5, [sp, #72]
    ldr x2, [x10, #0]
    ldr x3, [x10, #8]
    cmp x4, x2
    b.ne fail
    cmp x5, x3
    b.ne fail
.endm
_start:
    sub sp, sp, #128
    ptrue p0.s
    ADDR x1, fa
    ADDR x2, fb
    ADDR x3, fc
    ld1w {z1.s}, p0/z, [x1]
    ld1w {z2.s}, p0/z, [x2]
    ld1w {z3.s}, p0/z, [x3]

    mov z0.d, z1.d
    fdiv z0.s, p0/m, z0.s, z2.s
    st1w {z0.s}, p0, [sp]
    CHECKQ fdiv_exp

    mov z0.d, z1.d
    fmax z0.s, p0/m, z0.s, z3.s
    st1w {z0.s}, p0, [sp]
    CHECKQ fmax_exp

    mov z0.d, z1.d
    fmin z0.s, p0/m, z0.s, z3.s
    st1w {z0.s}, p0, [sp]
    CHECKQ fmin_exp

    mov z0.d, z1.d
    fmaxnm z0.s, p0/m, z0.s, z3.s
    st1w {z0.s}, p0, [sp]
    CHECKQ fmax_exp

    mov z0.d, z1.d
    fminnm z0.s, p0/m, z0.s, z3.s
    st1w {z0.s}, p0, [sp]
    CHECKQ fmin_exp

    mov z0.d, z1.d
    ptrue p1.s, vl2
    fdiv z0.s, p1/m, z0.s, z2.s
    st1w {z0.s}, p0, [sp]
    CHECKQ fdiv_part_exp

    ptrue p2.d
    ADDR x1, da
    ADDR x2, db
    ld1d {z4.d}, p2/z, [x1]
    ld1d {z5.d}, p2/z, [x2]
    mov z0.d, z4.d
    fdiv z0.d, p2/m, z0.d, z5.d
    st1d {z0.d}, p2, [sp]
    CHECKQ fdiv_d_exp

    add sp, sp, #128
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #71
    mov x8, #94
    svc #0
.section .data
.balign 16
fa: .word 0x41200000,0x41a00000,0x41f00000,0x42200000  // 10,20,30,40
fb: .word 0x40000000,0x40a00000,0x40c00000,0x41000000  // 2,5,6,8
fc: .word 0x41700000,0x41200000,0x420c0000,0x42340000  // 15,10,35,45
.balign 16
fdiv_exp: .word 0x40a00000,0x40800000,0x40a00000,0x40a00000
.balign 16
fmax_exp: .word 0x41700000,0x41a00000,0x420c0000,0x42340000
.balign 16
fmin_exp: .word 0x41200000,0x41200000,0x41f00000,0x42200000
.balign 16
fdiv_part_exp: .word 0x40a00000,0x40800000,0x41f00000,0x42200000
.balign 16
da: .quad 0x4059000000000000,0x4069000000000000
db: .quad 0x4014000000000000,0x4024000000000000
fdiv_d_exp: .quad 0x4034000000000000,0x4034000000000000
