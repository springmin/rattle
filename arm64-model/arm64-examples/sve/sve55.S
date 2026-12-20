// SPDX-License-Identifier: Apache-2.0
// Exercises SVE predicate break BRKA/BRKB with Pg/Z and Pn scanning.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECKQ off, label
    ldr q7, [sp, #\off]
    str q7, [sp, #128]
    ADDR x10, \label
    ldr x4, [sp, #128]
    ldr x5, [sp, #136]
    ldr x2, [x10, #0]
    ldr x3, [x10, #8]
    cmp x4, x2
    b.ne fail
    cmp x5, x3
    b.ne fail
.endm
_start:
    sub sp, sp, #160
    ptrue p0.b
    ADDR x1, ones
    ld1b {z1.b}, p0/z, [x1]
    ADDR x1, zeros
    ld1b {z2.b}, p0/z, [x1]

    ptrue p1.b, vl8
    ptrue p2.b, vl16
    brka p3.b, p2/z, p1.b
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #0
    st1b {z0.b}, p0, [x4]
    CHECKQ 0, brka_pn_vl8_exp
    ptrue p1.b, vl8
    ptrue p2.b, vl16
    brkb p3.b, p2/z, p1.b
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #16
    st1b {z0.b}, p0, [x4]
    CHECKQ 16, brkb_pn_vl8_exp
    ptrue p1.b, vl3
    not p1.b, p0/z, p1.b
    ptrue p2.b, vl16
    brka p3.b, p2/z, p1.b
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #32
    st1b {z0.b}, p0, [x4]
    CHECKQ 32, brka_pn_suffix3_exp
    ptrue p1.b, vl3
    not p1.b, p0/z, p1.b
    ptrue p2.b, vl16
    brkb p3.b, p2/z, p1.b
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #48
    st1b {z0.b}, p0, [x4]
    CHECKQ 48, brkb_pn_suffix3_exp
    ptrue p1.b, vl3
    not p1.b, p0/z, p1.b
    ptrue p2.b, vl2
    brka p3.b, p2/z, p1.b
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #64
    st1b {z0.b}, p0, [x4]
    CHECKQ 64, brka_pg_vl2_no_break_exp
    ptrue p1.b, vl3
    not p1.b, p0/z, p1.b
    ptrue p2.b, vl2
    brkb p3.b, p2/z, p1.b
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #80
    st1b {z0.b}, p0, [x4]
    CHECKQ 80, brkb_pg_vl2_no_break_exp
    ptrue p1.b, vl3
    not p1.b, p0/z, p1.b
    ptrue p2.b, vl2
    not p2.b, p0/z, p2.b
    brka p3.b, p2/z, p1.b
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #96
    st1b {z0.b}, p0, [x4]
    CHECKQ 96, brka_pg_suffix2_exp
    ptrue p1.b, vl3
    not p1.b, p0/z, p1.b
    ptrue p2.b, vl2
    not p2.b, p0/z, p2.b
    brkb p3.b, p2/z, p1.b
    sel z0.b, p3, z1.b, z2.b
    add x4, sp, #112
    st1b {z0.b}, p0, [x4]
    CHECKQ 112, brkb_pg_suffix2_exp
    add sp, sp, #160
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #113
    mov x8, #94
    svc #0
.section .data
.balign 16
ones: .byte 1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1
.balign 16
zeros: .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
brka_pn_vl8_exp: .byte 0x01,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00
.balign 16
brkb_pn_vl8_exp: .byte 0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00
.balign 16
brka_pn_suffix3_exp: .byte 0x01,0x01,0x01,0x01,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00
.balign 16
brkb_pn_suffix3_exp: .byte 0x01,0x01,0x01,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00
.balign 16
brka_pg_vl2_no_break_exp: .byte 0x01,0x01,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00
.balign 16
brkb_pg_vl2_no_break_exp: .byte 0x01,0x01,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00
.balign 16
brka_pg_suffix2_exp: .byte 0x00,0x00,0x01,0x01,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00
.balign 16
brkb_pg_suffix2_exp: .byte 0x00,0x00,0x01,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00
