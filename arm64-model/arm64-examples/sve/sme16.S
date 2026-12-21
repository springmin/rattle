// SPDX-License-Identifier: Apache-2.0
// SME2 multi-vector MOVA (two/four-register horizontal/vertical slices) and
// SME2p1 ZERO single-vector groups at VL=128.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECK128 off, label
    add x11, sp, #\off
    ldr q7, [x11, #0]
    str q7, [sp, #192]
    ADDR x10, \label
    ldr x4, [sp, #192]
    ldr x5, [sp, #200]
    ldr x2, [x10, #0]
    ldr x3, [x10, #8]
    cmp x4, x2
    b.ne fail
    cmp x5, x3
    b.ne fail
.endm
_start:
    sub sp, sp, #256
    ptrue p0.s
    mov w12, #0
    mov w13, #3
    mov w14, #1
    mov w15, #0
    smstart

    ADDR x0, vec_a
    ld1w {z2.s}, p0/z, [x0]
    ADDR x0, vec_b
    ld1w {z3.s}, p0/z, [x0]
    ADDR x0, vec_c
    ld1w {z8.s}, p0/z, [x0]
    ADDR x0, vec_d
    ld1w {z9.s}, p0/z, [x0]
    ADDR x0, vec_e
    ld1w {z10.s}, p0/z, [x0]
    ADDR x0, vec_f
    ld1w {z11.s}, p0/z, [x0]

    // Two-register horizontal vector->tile: slices 0,1 = z2,z3.
    .word 0xC0840040          // mova za0h.s[w12, #0:1], {z2.s-z3.s}
    .word 0xC0860004          // mova {z4.s-z5.s}, za0h.s[w12, #0:1]
    mov x9, sp
    st1w {z4.s}, p0, [x9]
    add x9, sp, #16
    st1w {z5.s}, p0, [x9]
    CHECK128 0, vec_a
    CHECK128 16, vec_b

    // Two-register horizontal with W13=3 circular down and offset 2:
    // base = ((3 - 1) + 2) mod 4 = 0, writes slices 0,1 again.
    .word 0xC0842041          // mova za0h.s[w13, #2:3], {z2.s-z3.s}
    .word 0xC0862024          // mova {z4.s-z5.s}, za0h.s[w13, #2:3]
    mov x9, sp
    st1w {z4.s}, p0, [x9]
    add x9, sp, #16
    st1w {z5.s}, p0, [x9]
    CHECK128 0, vec_a
    CHECK128 16, vec_b

    // Four-register horizontal vector->tile on tile 1, W13=3 rounds down to 0.
    .word 0xC0842501          // mova za1h.s[w13, #0:3], {z8.s-z11.s}
    .word 0xC086242C          // mova {z12.s-z15.s}, za1h.s[w13, #0:3]
    mov x9, sp
    st1w {z12.s}, p0, [x9]
    add x9, sp, #16
    st1w {z13.s}, p0, [x9]
    CHECK128 0, vec_c
    CHECK128 16, vec_d
    add x9, sp, #32
    st1w {z14.s}, p0, [x9]
    add x9, sp, #48
    st1w {z15.s}, p0, [x9]
    CHECK128 32, vec_e
    CHECK128 48, vec_f

    // Two-register vertical vector->tile with W14=1 and offset 2:
    // rounds to 0 + 2, writes vertical slices 2,3.
    .word 0xC084C041          // mova za0v.s[w14, #2:3], {z2.s-z3.s}
    .word 0xC086E026          // mova {z6.s-z7.s}, za0v.s[w15, #2:3]
    mov x9, sp
    st1w {z6.s}, p0, [x9]
    add x9, sp, #16
    st1w {z7.s}, p0, [x9]
    CHECK128 0, vec_a
    CHECK128 16, vec_b

    // ZERO single-vector groups VGx2 with W8=0: zero ZA.D rows 0 and 8.
    // Rows 1 and 9 (tile 1 slices 0 and 2) must remain intact.
    .word 0xC00C0000          // zero za.d[w8, #0, vgx2]
    mova z20.s, p0/m, za0h.s[w12, #0]
    mova z21.s, p0/m, za0h.s[w12, #2]
    mov x9, sp
    st1w {z20.s}, p0, [x9]
    add x9, sp, #16
    st1w {z21.s}, p0, [x9]
    CHECK128 0, zero_vec
    CHECK128 16, zero_vec
    mova z22.s, p0/m, za1h.s[w12, #0]
    mova z23.s, p0/m, za1h.s[w12, #2]
    add x9, sp, #32
    st1w {z22.s}, p0, [x9]
    add x9, sp, #48
    st1w {z23.s}, p0, [x9]
    CHECK128 32, vec_c
    CHECK128 48, vec_e

    smstop
    add sp, sp, #256
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #76
    mov x8, #94
    svc #0
.section .data
.balign 16
vec_a:
    .word 0x11, 0x22, 0x33, 0x44
.balign 16
vec_b:
    .word 0x55, 0x66, 0x77, 0x88
.balign 16
vec_c:
    .word 0x101, 0x102, 0x103, 0x104
.balign 16
vec_d:
    .word 0x201, 0x202, 0x203, 0x204
.balign 16
vec_e:
    .word 0x301, 0x302, 0x303, 0x304
.balign 16
vec_f:
    .word 0x401, 0x402, 0x403, 0x404
.balign 16
zero_vec:
    .word 0, 0, 0, 0
