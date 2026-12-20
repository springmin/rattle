// SPDX-License-Identifier: Apache-2.0
// Exercises SVE2 rounding immediate shifts SRSHR/URSHR (B/H/S/D, partial predicate).
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECKQ off, label
    ldr q7, [sp, #\off]
    str q7, [sp, #160]
    ADDR x10, \label
    ldr x4, [sp, #160]
    ldr x5, [sp, #168]
    ldr x2, [x10, #0]
    ldr x3, [x10, #8]
    cmp x4, x2
    b.ne fail
    cmp x5, x3
    b.ne fail
.endm
_start:
    sub sp, sp, #192
    ptrue p0.b
    ptrue p1.s, vl2
    ptrue p2.d

    // 0: SRSHR Z.S, Pg/M, Z.S, #3 full predicate.
    ADDR x1, in_s
    ld1w {z0.s}, p0/z, [x1]
    srshr z0.s, p0/m, z0.s, #3
    add x4, sp, #0
    st1w {z0.s}, p0, [x4]
    CHECKQ 0, exp_srshr_s3

    // 16: URSHR Z.S, Pg/M, Z.S, #3 full predicate.
    ADDR x1, in_s
    ld1w {z0.s}, p0/z, [x1]
    urshr z0.s, p0/m, z0.s, #3
    add x4, sp, #16
    st1w {z0.s}, p0, [x4]
    CHECKQ 16, exp_urshr_s3

    // 32: SRSHR Z.S with partial predicate preserves inactive lanes.
    ADDR x1, in_s
    ld1w {z0.s}, p0/z, [x1]
    srshr z0.s, p1/m, z0.s, #3
    add x4, sp, #32
    st1w {z0.s}, p0, [x4]
    CHECKQ 32, exp_srshr_s3_part

    // 48: SRSHR Z.D, Pg/M, Z.D, #33.
    ADDR x1, in_d
    ld1d {z0.d}, p0/z, [x1]
    srshr z0.d, p0/m, z0.d, #33
    add x4, sp, #48
    st1d {z0.d}, p0, [x4]
    CHECKQ 48, exp_srshr_d33

    // 64: URSHR Z.D, Pg/M, Z.D, #63.
    ADDR x1, in_d
    ld1d {z0.d}, p0/z, [x1]
    urshr z0.d, p0/m, z0.d, #63
    add x4, sp, #64
    st1d {z0.d}, p0, [x4]
    CHECKQ 64, exp_urshr_d63

    // 80: SRSHR Z.B, Pg/M, Z.B, #1.
    ADDR x1, in_b
    ld1b {z0.b}, p0/z, [x1]
    srshr z0.b, p0/m, z0.b, #1
    add x4, sp, #80
    st1b {z0.b}, p0, [x4]
    CHECKQ 80, exp_srshr_b1

    // 96: URSHR Z.H, Pg/M, Z.H, #4.
    ADDR x1, in_h
    ld1h {z0.h}, p0/z, [x1]
    urshr z0.h, p0/m, z0.h, #4
    add x4, sp, #96
    st1h {z0.h}, p0, [x4]
    CHECKQ 96, exp_urshr_h4

    // 112: SRSHR Z.H, Pg/M, Z.H, #16.
    ADDR x1, in_h
    ld1h {z0.h}, p0/z, [x1]
    srshr z0.h, p0/m, z0.h, #16
    add x4, sp, #112
    st1h {z0.h}, p0, [x4]
    CHECKQ 112, exp_srshr_h16

    // 128: URSHR Z.B, Pg/M, Z.B, #8.
    ADDR x1, in_b
    ld1b {z0.b}, p0/z, [x1]
    urshr z0.b, p0/m, z0.b, #8
    add x4, sp, #128
    st1b {z0.b}, p0, [x4]
    CHECKQ 128, exp_urshr_b8

    // 144: SRSHR Z.D, Pg/M, Z.D, #1.
    ADDR x1, in_d
    ld1d {z0.d}, p0/z, [x1]
    srshr z0.d, p0/m, z0.d, #1
    add x4, sp, #144
    st1d {z0.d}, p0, [x4]
    CHECKQ 144, exp_srshr_d1

    add sp, sp, #192
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #90
    mov x8, #94
    svc #0
.section .data
.balign 16
in_s: .word 0,7,-1,-8,-2,-9,0x80000000,0x7fffffff
.balign 16
in_d: .quad 0, 0xffffffffffffffff
.balign 16
in_b: .byte 0,1,2,3,4,5,6,7,0x80,0xff,0xfe,0xfd,0xfc,0xfb,0xfa,0xf9
.balign 16
in_h: .hword 0,1,7,8,15,16,0x7fff,0x8000
.balign 16
exp_srshr_s3: .word 0,1,0,-1
.balign 16
exp_urshr_s3: .word 0,1,0x20000000,0x1fffffff
.balign 16
exp_srshr_s3_part: .word 0,1,-1,-8
.balign 16
exp_srshr_d33: .quad 0,0
.balign 16
exp_urshr_d63: .quad 0,2
.balign 16
exp_srshr_b1: .byte 0,1,1,2,2,3,3,4,0xc0,0,0xff,0xff,0xfe,0xfe,0xfd,0xfd
.balign 16
exp_urshr_h4: .hword 0,0,0,1,1,1,0x800,0x800
.balign 16
exp_srshr_h16: .hword 0,0,0,0,0,0,0,0
.balign 16
exp_urshr_b8: .byte 0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1
.balign 16
exp_srshr_d1: .quad 0,0
