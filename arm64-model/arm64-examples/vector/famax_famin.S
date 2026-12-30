// SPDX-License-Identifier: Apache-2.0
// AdvSIMD FEAT_FAMINMAX FAMAX/FAMIN absolute max/min for H/S/D vectors.
.global _start
.text
_start:
    adrp x9, vals
    add x9, x9, :lo12:vals

    // 4S FAMAX: max(|1|,|-2|)=2, max(|-3|,|4|)=4.
    ldr q1, [x9, #0]
    ldr q2, [x9, #16]
    .inst 0x4EA2DC20          // famax v0.4s, v1.4s, v2.4s
    umov w0, v0.s[0]
    movz w1, #0x4000, lsl #16
    cmp w0, w1
    b.ne fail
    umov w0, v0.s[1]
    movz w1, #0x4080, lsl #16
    cmp w0, w1
    b.ne fail

    // 4S FAMIN: min(|1|,|-2|)=1, min(|-3|,|4|)=3.
    .inst 0x2EA2DC20          // famin v0.4s, v1.4s, v2.4s
    umov w0, v0.s[0]
    movz w1, #0x3F80, lsl #16
    cmp w0, w1
    b.ne fail
    umov w0, v0.s[1]
    movz w1, #0x4040, lsl #16
    cmp w0, w1
    b.ne fail

    // 2D FAMAX/FAMIN: lane0 max/min of |1| and |-2|.
    ldr q1, [x9, #32]
    ldr q2, [x9, #48]
    .inst 0x4EE2DC20          // famax v0.2d, v1.2d, v2.2d
    umov x0, v0.d[0]
    movz x1, #0x4000, lsl #48
    cmp x0, x1
    b.ne fail
    .inst 0x6EE2DC20          // famin v0.2d, v1.2d, v2.2d
    umov x0, v0.d[0]
    movz x1, #0x3FF0, lsl #48
    cmp x0, x1
    b.ne fail

    // 8H FAMAX/FAMIN: lane0 max/min of |1| and |-2|; lane1 of |-3| and |4|.
    ldr q1, [x9, #64]
    ldr q2, [x9, #80]
    .inst 0x4EC21C20          // famax v0.8h, v1.8h, v2.8h
    umov w0, v0.h[0]
    movz w1, #0x4000
    cmp w0, w1
    b.ne fail
    umov w0, v0.h[1]
    movz w1, #0x4400
    cmp w0, w1
    b.ne fail
    .inst 0x6EC21C20          // famin v0.8h, v1.8h, v2.8h
    umov w0, v0.h[0]
    movz w1, #0x3C00
    cmp w0, w1
    b.ne fail
    umov w0, v0.h[1]
    movz w1, #0x4200
    cmp w0, w1
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #1
    mov x8, #94
    svc #0
.data
.balign 16
vals:
    // S v1: 1.0, -3.0, 1.0, 1.0
    .word 0x3F800000, 0xC0400000, 0x3F800000, 0x3F800000
    // S v2: -2.0, 4.0, 1.0, 1.0
    .word 0xC0000000, 0x40800000, 0x3F800000, 0x3F800000
    // D v1: 1.0, -1.0
    .quad 0x3FF0000000000000, 0xBFF0000000000000
    // D v2: -2.0, 2.0
    .quad 0xC000000000000000, 0x4000000000000000
    // H v1: 1.0, -3.0, 0, ...
    .hword 0x3C00, 0xC200, 0, 0, 0, 0, 0, 0
    // H v2: -2.0, 4.0, 0, ...
    .hword 0xC000, 0x4400, 0, 0, 0, 0, 0, 0
