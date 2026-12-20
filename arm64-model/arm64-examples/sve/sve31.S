// SPDX-License-Identifier: Apache-2.0
// Exercises predicated SVE MOV/CPY immediate and scalar-register forms.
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
.macro INIT_S
    ADDR x1, init_s
    ld1w {z0.s}, p0/z, [x1]
.endm
_start:
    sub sp, sp, #128
    ptrue p0.b
    ptrue p1.s, vl2
    ptrue p2.d

    // Immediate partial predicate merge.
    INIT_S
    mov z0.s, p1/m, #7
    st1w {z0.s}, p0, [sp]
    CHECKQ imm_part_exp

    // Immediate full predicate S/D.
    mov z0.s, p0/m, #-128
    st1w {z0.s}, p0, [sp]
    CHECKQ imm_s_exp

    mov z0.d, p2/m, #15
    st1d {z0.d}, p2, [sp]
    CHECKQ imm_d_exp

    // Immediate H with LSL #8 and B signed immediate.
    mov z0.h, p0/m, #0x1200
    st1h {z0.h}, p0, [sp]
    CHECKQ imm_h_exp

    mov z0.b, p0/m, #-1
    st1b {z0.b}, p0, [sp]
    CHECKQ imm_b_exp

    // Scalar GPR partial merge.
    ADDR x3, scalar_q
    ldr x6, [x3]
    INIT_S
    mov z0.s, p1/m, w6
    st1w {z0.s}, p0, [sp]
    CHECKQ gpr_part_exp

    // Scalar GPR full predicate B/H/S/D.
    mov z0.b, p0/m, w6
    st1b {z0.b}, p0, [sp]
    CHECKQ gpr_b_exp

    mov z0.h, p0/m, w6
    st1h {z0.h}, p0, [sp]
    CHECKQ gpr_h_exp

    mov z0.s, p0/m, w6
    st1w {z0.s}, p0, [sp]
    CHECKQ gpr_s_exp

    mov z0.d, p2/m, x6
    st1d {z0.d}, p2, [sp]
    CHECKQ gpr_d_exp

    add sp, sp, #128
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #89
    mov x8, #94
    svc #0
.section .data
.balign 16
init_s: .word 1,2,3,4
.balign 16
imm_part_exp: .word 7,7,3,4
.balign 16
imm_s_exp: .word 0xffffff80,0xffffff80,0xffffff80,0xffffff80
.balign 16
imm_d_exp: .quad 15,15
.balign 16
imm_h_exp: .hword 0x1200,0x1200,0x1200,0x1200,0x1200,0x1200,0x1200,0x1200
.balign 16
imm_b_exp: .byte 0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff
                  .byte 0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff
.balign 16
scalar_q: .quad 0x1122334455667788
.balign 16
gpr_part_exp: .word 0x55667788,0x55667788,3,4
.balign 16
gpr_b_exp: .byte 0x88,0x88,0x88,0x88,0x88,0x88,0x88,0x88
                  .byte 0x88,0x88,0x88,0x88,0x88,0x88,0x88,0x88
.balign 16
gpr_h_exp: .hword 0x7788,0x7788,0x7788,0x7788,0x7788,0x7788,0x7788,0x7788
.balign 16
gpr_s_exp: .word 0x55667788,0x55667788,0x55667788,0x55667788
.balign 16
gpr_d_exp: .quad 0x1122334455667788,0x1122334455667788
