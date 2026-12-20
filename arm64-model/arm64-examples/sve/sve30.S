// SPDX-License-Identifier: Apache-2.0
// Exercises SVE gather loads and scatter stores (LD1W/ST1W/ST1D).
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
    ptrue p0.b
    ptrue p1.s, vl2
    ptrue p2.d

    // LD1W UXTW #2 gather.
    ADDR x1, src_w
    ADDR x2, off_u2
    ld1w {z2.s}, p0/z, [x2]
    ld1w {z0.s}, p0/z, [x1, z2.s, uxtw #2]
    st1w {z0.s}, p0, [sp]
    CHECKQ ldw_u2_exp

    // LD1W UXTW unscaled gather.
    ADDR x1, src_w
    ADDR x2, off_u0
    ld1w {z2.s}, p0/z, [x2]
    ld1w {z0.s}, p0/z, [x1, z2.s, uxtw]
    st1w {z0.s}, p0, [sp]
    CHECKQ ldw_u0_exp

    // LD1W SXTW #2 gather with negative offsets.
    ADDR x1, src_w
    add x3, x1, #16
    ADDR x2, off_s2
    ld1w {z2.s}, p0/z, [x2]
    ld1w {z0.s}, p0/z, [x3, z2.s, sxtw #2]
    st1w {z0.s}, p0, [sp]
    CHECKQ ldw_s2_exp

    // Partial predicate zeroing on gather load.
    ADDR x1, src_w
    ADDR x2, off_u2
    ld1w {z2.s}, p0/z, [x2]
    ld1w {z0.s}, p1/z, [x1, z2.s, uxtw #2]
    st1w {z0.s}, p0, [sp]
    CHECKQ ldw_part_exp

    // ST1W scatter.
    ADDR x1, scratch_w
    ADDR x2, off_scatter
    ADDR x3, st_vals
    ld1w {z1.s}, p0/z, [x3]
    ld1w {z2.s}, p0/z, [x2]
    st1w {z1.s}, p0, [x1, z2.s, uxtw #2]
    ld1w {z0.s}, p0/z, [x1]
    st1w {z0.s}, p0, [sp]
    CHECKQ stw_exp

    // LD1D scaled gather.
    ADDR x1, src_d
    ADDR x2, off_d3
    ld1d {z2.d}, p2/z, [x2]
    ld1d {z0.d}, p2/z, [x1, z2.d, lsl #3]
    st1d {z0.d}, p2, [sp]
    CHECKQ ldd_scaled_exp

    // LD1D unscaled gather.
    ADDR x1, src_d
    ADDR x2, off_d0
    ld1d {z2.d}, p2/z, [x2]
    ld1d {z0.d}, p2/z, [x1, z2.d]
    st1d {z0.d}, p2, [sp]
    CHECKQ ldd_unscaled_exp

    // ST1D scatter.
    ADDR x1, scratch_d
    ADDR x2, off_std
    ADDR x3, st_vals_d
    ld1d {z1.d}, p2/z, [x3]
    ld1d {z2.d}, p2/z, [x2]
    st1d {z1.d}, p2, [x1, z2.d, lsl #3]
    ld1d {z0.d}, p2/z, [x1]
    st1d {z0.d}, p2, [sp]
    CHECKQ std_exp

    add sp, sp, #128
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #88
    mov x8, #94
    svc #0
.section .data
.balign 16
src_w: .word 0x11111111,0x22222222,0x33333333,0x44444444
              .word 0x55555555,0x66666666,0x77777777,0x88888888
.balign 16
off_u2: .word 0,1,2,3
.balign 16
off_u0: .word 0,4,8,12
.balign 16
off_s2: .word 0xfffffffc,0xfffffffd,0xfffffffe,0xffffffff
.balign 16
ldw_u2_exp: .word 0x11111111,0x22222222,0x33333333,0x44444444
.balign 16
ldw_u0_exp: .word 0x11111111,0x22222222,0x33333333,0x44444444
.balign 16
ldw_s2_exp: .word 0x11111111,0x22222222,0x33333333,0x44444444
.balign 16
ldw_part_exp: .word 0x11111111,0x22222222,0,0
.balign 16
scratch_w: .word 0,0,0,0
.balign 16
off_scatter: .word 2,0,3,1
.balign 16
st_vals: .word 10,20,30,40
.balign 16
stw_exp: .word 20,40,10,30
.balign 16
src_d: .quad 0x1111111111111111,0x2222222222222222
              .quad 0x3333333333333333,0x4444444444444444
.balign 16
off_d3: .quad 0,2
.balign 16
off_d0: .quad 0,16
.balign 16
ldd_scaled_exp: .quad 0x1111111111111111,0x3333333333333333
.balign 16
ldd_unscaled_exp: .quad 0x1111111111111111,0x3333333333333333
.balign 16
scratch_d: .quad 0,0
.balign 16
off_std: .quad 1,0
.balign 16
st_vals_d: .quad 0xaaaaaaaaaaaaaaaa,0xbbbbbbbbbbbbbbbb
.balign 16
std_exp: .quad 0xbbbbbbbbbbbbbbbb,0xaaaaaaaaaaaaaaaa
