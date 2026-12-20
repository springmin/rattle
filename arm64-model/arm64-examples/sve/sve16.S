// SPDX-License-Identifier: Apache-2.0
// Exercises predicated SVE integer unary ops: ABS/NEG/NOT/CNT/CLS/CLZ/RBIT.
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
.macro PREP_S
    ADDR x1, src32
    ADDR x2, dst_init
    ld1w {z1.s}, p0/z, [x1]
    ld1w {z0.s}, p0/z, [x2]
.endm
.macro STORE_S
    st1w {z0.s}, p0, [sp]
.endm
_start:
    sub sp, sp, #128
    ptrue p0.b
    ptrue p1.s, vl2

    PREP_S
    abs z0.s, p1/m, z1.s
    STORE_S
    CHECKQ abs_part_exp

    PREP_S
    neg z0.s, p1/m, z1.s
    STORE_S
    CHECKQ neg_part_exp

    PREP_S
    not z0.s, p1/m, z1.s
    STORE_S
    CHECKQ not_part_exp

    PREP_S
    cls z0.s, p1/m, z1.s
    STORE_S
    CHECKQ cls_part_exp

    PREP_S
    clz z0.s, p1/m, z1.s
    STORE_S
    CHECKQ clz_part_exp

    PREP_S
    cnt z0.s, p1/m, z1.s
    STORE_S
    CHECKQ cnt_part_exp

    PREP_S
    rbit z0.s, p1/m, z1.s
    STORE_S
    CHECKQ rbit_part_exp

    // 8-bit CNT over the same 16 source bytes (full predicate).
    ADDR x1, src32
    ld1b {z1.b}, p0/z, [x1]
    cnt z0.b, p0/m, z1.b
    st1b {z0.b}, p0, [sp]
    CHECKQ cnt_b_exp

    // 8-bit ABS wraparound: abs(0x80) = 0x80, abs(0xff) = 1.
    ADDR x1, src8
    ld1b {z1.b}, p0/z, [x1]
    abs z0.b, p0/m, z1.b
    st1b {z0.b}, p0, [sp]
    CHECKQ abs_b_exp

    // 64-bit RBIT.
    ptrue p2.d
    ADDR x1, src64
    ld1d {z1.d}, p2/z, [x1]
    rbit z0.d, p2/m, z1.d
    st1d {z0.d}, p2, [sp]
    CHECKQ rbit_d_exp

    add sp, sp, #128
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #74
    mov x8, #94
    svc #0
.section .data
.balign 16
src32: .word 0xfffffffb,0x00000001,0x80000000,0x7fffffff
.balign 16
dst_init: .word 0x11111111,0x22222222,0x33333333,0x44444444
.balign 16
abs_part_exp: .word 5,1,0x33333333,0x44444444
.balign 16
neg_part_exp: .word 5,0xffffffff,0x33333333,0x44444444
.balign 16
not_part_exp: .word 4,0xfffffffe,0x33333333,0x44444444
.balign 16
cls_part_exp: .word 28,30,0x33333333,0x44444444
.balign 16
clz_part_exp: .word 0,31,0x33333333,0x44444444
.balign 16
cnt_part_exp: .word 31,1,0x33333333,0x44444444
.balign 16
rbit_part_exp: .word 0xdfffffff,0x80000000,0x33333333,0x44444444
.balign 16
cnt_b_exp: .byte 7,8,8,8,1,0,0,0,0,0,0,1,8,8,8,7
.balign 16
src8: .byte 0x80,0xff,0x7f,0x00,0x80,0xff,0x7f,0x00
            .byte 0x80,0xff,0x7f,0x00,0x80,0xff,0x7f,0x00
.balign 16
abs_b_exp: .byte 0x80,0x01,0x7f,0x00,0x80,0x01,0x7f,0x00
                 .byte 0x80,0x01,0x7f,0x00,0x80,0x01,0x7f,0x00
.balign 16
src64: .quad 0x0000000000000008,0x8000000000000000
.balign 16
rbit_d_exp: .quad 0x1000000000000000,0x0000000000000001
