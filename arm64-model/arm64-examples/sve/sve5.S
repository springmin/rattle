// SPDX-License-Identifier: Apache-2.0
// Exercises SVE predicate logical instructions and integer reductions UADDV/SADDV.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECKQ reg, label
    str \reg, [sp, #64]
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
.macro CHECK_PRED preg, label
    str xzr, [x11]
    str xzr, [x11, #8]
    st1b {z0.b}, \preg, [x11]
    ldr q0, [sp, #0]
    CHECKQ q0, \label
.endm
_start:
    sub sp, sp, #128
    mov x11, sp
    ptrue p0.b
    ptrue p1.s, vl2
    ptrue p2.s, vl4
    ptrue p3.b, vl4
    ADDR x1, plogic_data
    ld1b {z0.b}, p0/z, [x1]

    and p4.b, p0/z, p1.b, p2.b
    CHECK_PRED p4, plogic_and
    orr p4.b, p0/z, p1.b, p2.b
    CHECK_PRED p4, plogic_orr
    eor p4.b, p0/z, p2.b, p1.b
    CHECK_PRED p4, plogic_eor
    bic p4.b, p0/z, p2.b, p3.b
    CHECK_PRED p4, plogic_bic
    not p4.b, p0/z, p1.b
    CHECK_PRED p4, plogic_not
    orr p4.b, p3/z, p1.b, p2.b
    CHECK_PRED p4, plogic_zero_or
    and p4.b, p3/z, p0.b, p0.b
    CHECK_PRED p4, plogic_zero_and

    // UADDV with all lanes and partial predicate.
    ptrue p0.s
    ADDR x1, red_words
    ld1w {z1.s}, p0/z, [x1]
    uaddv d0, p0, z1.s
    fmov x4, d0
    cmp x4, #10
    b.ne fail
    ptrue p1.s, vl2
    uaddv d0, p1, z1.s
    fmov x4, d0
    cmp x4, #3
    b.ne fail

    // SADDV byte lanes.
    ptrue p2.b
    ADDR x1, signed_b
    ld1b {z2.b}, p2/z, [x1]
    saddv d0, p2, z2.b
    fmov x4, d0
    cmp x4, #58
    b.ne fail

    // SADDV halfword lanes with negative sum sign-extended to 64 bits.
    ptrue p3.h
    ADDR x1, signed_h
    ld1h {z3.h}, p3/z, [x1]
    saddv d0, p3, z3.h
    fmov x4, d0
    mov x5, #-50
    cmp x4, x5
    b.ne fail

    // UADDV doubleword lanes wraps modulo 2^64.
    ptrue p4.d
    ADDR x1, red_d
    ld1d {z4.d}, p4/z, [x1]
    uaddv d0, p4, z4.d
    fmov x4, d0
    cbnz x4, fail

    add sp, sp, #128
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #46
    mov x8, #94
    svc #0
.section .data
.balign 16
plogic_data:
    .byte 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f, 0x10
.balign 16
plogic_and:
    .byte 1,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0
.balign 16
plogic_orr:
    .byte 1,0,0,0,5,0,0,0,9,0,0,0,13,0,0,0
.balign 16
plogic_eor:
    .byte 0,0,0,0,0,0,0,0,9,0,0,0,13,0,0,0
.balign 16
plogic_bic:
    .byte 0,0,0,0,5,0,0,0,9,0,0,0,13,0,0,0
.balign 16
plogic_not:
    .byte 0,2,3,4,0,6,7,8,9,10,11,12,13,14,15,16
.balign 16
plogic_zero_or:
    .byte 1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
plogic_zero_and:
    .byte 1,2,3,4,0,0,0,0,0,0,0,0,0,0,0,0
.balign 16
red_words:
    .byte 0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0x04, 0x00, 0x00, 0x00
.balign 16
signed_b:
    .byte 0x01, 0x02, 0xff, 0xfe, 0xfd, 0x04, 0x05, 0x06, 0xf7, 0x08, 0x09, 0x0a, 0xf5, 0x0c, 0x0d, 0x0e
.balign 16
signed_h:
    .byte 0x9c, 0xff, 0x32, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00
.balign 16
red_d:
    .byte 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00
