// SPDX-License-Identifier: Apache-2.0
// Exercises SVE2 ADCLB/ADCLT/SBCLB/SBCLT 32/64-bit carry-long arithmetic at VL=256.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    sub sp, sp, #640
    ptrue p0.b
    ptrue p1.b
    mov x9, sp
    ADDR x1, c0_0
    ld1w {z0.s}, p0/z, [x1]
    ADDR x1, c0_2
    ld1w {z2.s}, p0/z, [x1]
    ADDR x1, c0_3
    ld1w {z3.s}, p0/z, [x1]
    adclb z0.s, z2.s, z3.s
    st1w {z0.s}, p1, [x9]
    add x9, x9, #32
    ADDR x1, c1_0
    ld1w {z0.s}, p0/z, [x1]
    ADDR x1, c1_2
    ld1w {z2.s}, p0/z, [x1]
    ADDR x1, c1_3
    ld1w {z3.s}, p0/z, [x1]
    adclt z0.s, z2.s, z3.s
    st1w {z0.s}, p1, [x9]
    add x9, x9, #32
    ADDR x1, c2_0
    ld1w {z0.s}, p0/z, [x1]
    ADDR x1, c2_2
    ld1w {z2.s}, p0/z, [x1]
    ADDR x1, c2_3
    ld1w {z3.s}, p0/z, [x1]
    sbclb z0.s, z2.s, z3.s
    st1w {z0.s}, p1, [x9]
    add x9, x9, #32
    ADDR x1, c3_0
    ld1w {z0.s}, p0/z, [x1]
    ADDR x1, c3_2
    ld1w {z2.s}, p0/z, [x1]
    ADDR x1, c3_3
    ld1w {z3.s}, p0/z, [x1]
    sbclt z0.s, z2.s, z3.s
    st1w {z0.s}, p1, [x9]
    add x9, x9, #32
    ADDR x1, c4_0
    ld1w {z0.s}, p0/z, [x1]
    ADDR x1, c4_2
    ld1w {z2.s}, p0/z, [x1]
    ADDR x1, c4_3
    ld1w {z3.s}, p0/z, [x1]
    adclb z0.s, z2.s, z3.s
    st1w {z0.s}, p1, [x9]
    add x9, x9, #32
    ADDR x1, c5_0
    ld1w {z0.s}, p0/z, [x1]
    ADDR x1, c5_2
    ld1w {z2.s}, p0/z, [x1]
    ADDR x1, c5_3
    ld1w {z3.s}, p0/z, [x1]
    adclt z0.s, z2.s, z3.s
    st1w {z0.s}, p1, [x9]
    add x9, x9, #32
    ADDR x1, c6_0
    ld1w {z0.s}, p0/z, [x1]
    ADDR x1, c6_2
    ld1w {z2.s}, p0/z, [x1]
    ADDR x1, c6_3
    ld1w {z3.s}, p0/z, [x1]
    sbclb z0.s, z2.s, z3.s
    st1w {z0.s}, p1, [x9]
    add x9, x9, #32
    ADDR x1, c7_0
    ld1w {z0.s}, p0/z, [x1]
    ADDR x1, c7_2
    ld1w {z2.s}, p0/z, [x1]
    ADDR x1, c7_3
    ld1w {z3.s}, p0/z, [x1]
    sbclt z0.s, z2.s, z3.s
    st1w {z0.s}, p1, [x9]
    add x9, x9, #32
    ADDR x1, c8_0
    ld1w {z0.s}, p0/z, [x1]
    ADDR x1, c8_2
    ld1w {z2.s}, p0/z, [x1]
    ADDR x1, c8_3
    ld1w {z3.s}, p0/z, [x1]
    adclb z0.s, z2.s, z3.s
    st1w {z0.s}, p1, [x9]
    add x9, x9, #32
    ADDR x1, c9_0
    ld1w {z0.s}, p0/z, [x1]
    ADDR x1, c9_2
    ld1w {z2.s}, p0/z, [x1]
    ADDR x1, c9_3
    ld1w {z3.s}, p0/z, [x1]
    adclt z0.s, z2.s, z3.s
    st1w {z0.s}, p1, [x9]
    add x9, x9, #32
    ADDR x1, c10_0
    ld1w {z0.s}, p0/z, [x1]
    ADDR x1, c10_2
    ld1w {z2.s}, p0/z, [x1]
    ADDR x1, c10_3
    ld1w {z3.s}, p0/z, [x1]
    sbclb z0.s, z2.s, z3.s
    st1w {z0.s}, p1, [x9]
    add x9, x9, #32
    ADDR x1, c11_0
    ld1w {z0.s}, p0/z, [x1]
    ADDR x1, c11_2
    ld1w {z2.s}, p0/z, [x1]
    ADDR x1, c11_3
    ld1w {z3.s}, p0/z, [x1]
    sbclt z0.s, z2.s, z3.s
    st1w {z0.s}, p1, [x9]
    add x9, x9, #32
    ADDR x1, c12_0
    ld1d {z0.d}, p0/z, [x1]
    ADDR x1, c12_2
    ld1d {z2.d}, p0/z, [x1]
    ADDR x1, c12_3
    ld1d {z3.d}, p0/z, [x1]
    adclb z0.d, z2.d, z3.d
    st1d {z0.d}, p1, [x9]
    add x9, x9, #32
    ADDR x1, c13_0
    ld1d {z0.d}, p0/z, [x1]
    ADDR x1, c13_2
    ld1d {z2.d}, p0/z, [x1]
    ADDR x1, c13_3
    ld1d {z3.d}, p0/z, [x1]
    adclt z0.d, z2.d, z3.d
    st1d {z0.d}, p1, [x9]
    add x9, x9, #32
    ADDR x1, c14_0
    ld1d {z0.d}, p0/z, [x1]
    ADDR x1, c14_2
    ld1d {z2.d}, p0/z, [x1]
    ADDR x1, c14_3
    ld1d {z3.d}, p0/z, [x1]
    sbclb z0.d, z2.d, z3.d
    st1d {z0.d}, p1, [x9]
    add x9, x9, #32
    ADDR x1, c15_0
    ld1d {z0.d}, p0/z, [x1]
    ADDR x1, c15_2
    ld1d {z2.d}, p0/z, [x1]
    ADDR x1, c15_3
    ld1d {z3.d}, p0/z, [x1]
    sbclt z0.d, z2.d, z3.d
    st1d {z0.d}, p1, [x9]
    add x9, x9, #32
    ADDR x1, c16_0
    ld1d {z0.d}, p0/z, [x1]
    ADDR x1, c16_2
    ld1d {z2.d}, p0/z, [x1]
    ADDR x1, c16_3
    ld1d {z3.d}, p0/z, [x1]
    adclb z0.d, z2.d, z3.d
    st1d {z0.d}, p1, [x9]
    add x9, x9, #32
    ADDR x1, c17_0
    ld1d {z0.d}, p0/z, [x1]
    ADDR x1, c17_2
    ld1d {z2.d}, p0/z, [x1]
    ADDR x1, c17_3
    ld1d {z3.d}, p0/z, [x1]
    adclt z0.d, z2.d, z3.d
    st1d {z0.d}, p1, [x9]
    add x9, x9, #32
    ADDR x1, c18_0
    ld1d {z0.d}, p0/z, [x1]
    ADDR x1, c18_2
    ld1d {z2.d}, p0/z, [x1]
    ADDR x1, c18_3
    ld1d {z3.d}, p0/z, [x1]
    sbclb z0.d, z2.d, z3.d
    st1d {z0.d}, p1, [x9]
    add x9, x9, #32
    ADDR x1, c19_0
    ld1d {z0.d}, p0/z, [x1]
    ADDR x1, c19_2
    ld1d {z2.d}, p0/z, [x1]
    ADDR x1, c19_3
    ld1d {z3.d}, p0/z, [x1]
    sbclt z0.d, z2.d, z3.d
    st1d {z0.d}, p1, [x9]
    add x9, x9, #32
    mov x0, sp
    ADDR x10, expected
    mov x12, #640
check_loop:
    ldrb w3, [x0], #1
    ldrb w4, [x10], #1
    cmp w3, w4
    b.ne fail
    subs x12, x12, #1
    b.ne check_loop
    add sp, sp, #640
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #70
    mov x8, #94
    svc #0
.section .data
.balign 64
c0_0: .word 0xfffffff0,0x11111112,0x22,0x33333336,0xfffffff4,0x11111116,0x26,0x3333333a
c0_2: .word 0x30,0x7,0xffffffff,0x9,0x30,0x7,0xffffffff,0x9
c0_3: .word 0x12345678,0x1,0xabcdef01,0x0,0x12345678,0x1,0xabcdef01,0x0
c1_0: .word 0xfffffff0,0x11111112,0x22,0x33333336,0xfffffff4,0x11111116,0x26,0x3333333a
c1_2: .word 0x30,0x7,0xffffffff,0x9,0x30,0x7,0xffffffff,0x9
c1_3: .word 0x12345678,0x1,0xabcdef01,0x0,0x12345678,0x1,0xabcdef01,0x0
c2_0: .word 0xfffffff0,0x11111112,0x22,0x33333336,0xfffffff4,0x11111116,0x26,0x3333333a
c2_2: .word 0x30,0x7,0xffffffff,0x9,0x30,0x7,0xffffffff,0x9
c2_3: .word 0x12345678,0x1,0xabcdef01,0x0,0x12345678,0x1,0xabcdef01,0x0
c3_0: .word 0xfffffff0,0x11111112,0x22,0x33333336,0xfffffff4,0x11111116,0x26,0x3333333a
c3_2: .word 0x30,0x7,0xffffffff,0x9,0x30,0x7,0xffffffff,0x9
c3_3: .word 0x12345678,0x1,0xabcdef01,0x0,0x12345678,0x1,0xabcdef01,0x0
c4_0: .word 0xffffffff,0x0,0xffffffff,0x0,0xffffffff,0x0,0xffffffff,0x0
c4_2: .word 0x0,0x0,0xffffffff,0x0,0x0,0x0,0xffffffff,0x0
c4_3: .word 0x0,0x1,0x12345678,0x1,0x0,0x1,0x12345678,0x1
c5_0: .word 0xffffffff,0x0,0xffffffff,0x0,0xffffffff,0x0,0xffffffff,0x0
c5_2: .word 0x0,0x0,0xffffffff,0x0,0x0,0x0,0xffffffff,0x0
c5_3: .word 0x0,0x1,0x12345678,0x1,0x0,0x1,0x12345678,0x1
c6_0: .word 0xffffffff,0x0,0xffffffff,0x0,0xffffffff,0x0,0xffffffff,0x0
c6_2: .word 0x0,0x0,0xffffffff,0x0,0x0,0x0,0xffffffff,0x0
c6_3: .word 0x0,0x1,0x12345678,0x1,0x0,0x1,0x12345678,0x1
c7_0: .word 0xffffffff,0x0,0xffffffff,0x0,0xffffffff,0x0,0xffffffff,0x0
c7_2: .word 0x0,0x0,0xffffffff,0x0,0x0,0x0,0xffffffff,0x0
c7_3: .word 0x0,0x1,0x12345678,0x1,0x0,0x1,0x12345678,0x1
c8_0: .word 0x0,0x0,0x1,0x0,0x0,0x0,0x1,0x0
c8_2: .word 0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0
c8_3: .word 0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0
c9_0: .word 0x0,0x0,0x1,0x0,0x0,0x0,0x1,0x0
c9_2: .word 0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0
c9_3: .word 0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0
c10_0: .word 0x0,0x0,0x1,0x0,0x0,0x0,0x1,0x0
c10_2: .word 0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0
c10_3: .word 0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0
c11_0: .word 0x0,0x0,0x1,0x0,0x0,0x0,0x1,0x0
c11_2: .word 0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0
c11_3: .word 0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0
c12_0: .quad 0xfffffffffffffff0,0x1111111111111112,0xfffffffffffffff2,0x1111111111111114
c12_2: .quad 0x20,0x7,0x20,0x7
c12_3: .quad 0x123456789abcdef0,0x1,0x123456789abcdef0,0x1
c13_0: .quad 0xfffffffffffffff0,0x1111111111111112,0xfffffffffffffff2,0x1111111111111114
c13_2: .quad 0x20,0x7,0x20,0x7
c13_3: .quad 0x123456789abcdef0,0x1,0x123456789abcdef0,0x1
c14_0: .quad 0xfffffffffffffff0,0x1111111111111112,0xfffffffffffffff2,0x1111111111111114
c14_2: .quad 0x20,0x7,0x20,0x7
c14_3: .quad 0x123456789abcdef0,0x1,0x123456789abcdef0,0x1
c15_0: .quad 0xfffffffffffffff0,0x1111111111111112,0xfffffffffffffff2,0x1111111111111114
c15_2: .quad 0x20,0x7,0x20,0x7
c15_3: .quad 0x123456789abcdef0,0x1,0x123456789abcdef0,0x1
c16_0: .quad 0xffffffffffffffff,0x0,0xffffffffffffffff,0x0
c16_2: .quad 0x0,0x0,0xffffffffffffffff,0x0
c16_3: .quad 0x0,0x1,0x1234,0x1
c17_0: .quad 0xffffffffffffffff,0x0,0xffffffffffffffff,0x0
c17_2: .quad 0x0,0x0,0xffffffffffffffff,0x0
c17_3: .quad 0x0,0x1,0x1234,0x1
c18_0: .quad 0xffffffffffffffff,0x0,0xffffffffffffffff,0x0
c18_2: .quad 0x0,0x0,0xffffffffffffffff,0x0
c18_3: .quad 0x0,0x1,0x1234,0x1
c19_0: .quad 0xffffffffffffffff,0x0,0xffffffffffffffff,0x0
c19_2: .quad 0x0,0x0,0xffffffffffffffff,0x0
c19_3: .quad 0x0,0x1,0x1234,0x1
.balign 16
expected: .byte 33,0,0,0,1,0,0,0,33,0,0,0,1,0,0,0,37,0,0,0,1,0,0,0,37,0,0,0,1,0,0,0,248,255,255,255,0,0,0,0,43,0,0,0,0,0,0,0,252,255,255,255,0,0,0,0,47,0,0,0,0,0,0,0,192,255,255,255,1,0,0,0,34,0,0,0,0,0,0,0,196,255,255,255,1,0,0,0,38,0,0,0,0,0,0,0,233,255,255,255,1,0,0,0,24,0,0,0,1,0,0,0,237,255,255,255,1,0,0,0,28,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,255,255,255,255,1,0,0,0,0,0,0,0,1,0,0,0,255,255,255,255,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,255,255,255,255,1,0,0,0,0,0,0,0,1,0,0,0,255,255,255,255,1,0,0,0,0,0,0,0,1,0,0,0,255,255,255,255,1,0,0,0,255,255,255,255,1,0,0,0,255,255,255,255,1,0,0,0,255,255,255,255,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,255,255,255,255,0,0,0,0,0,0,0,0,1,0,0,0,255,255,255,255,0,0,0,0,0,0,0,0,1,0,0,0,255,255,255,255,0,0,0,0,0,0,0,0,1,0,0,0,255,255,255,255,0,0,0,0,0,0,0,0,1,0,0,0,17,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,19,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,248,255,255,255,255,255,255,255,0,0,0,0,0,0,0,0,250,255,255,255,255,255,255,255,0,0,0,0,0,0,0,0,208,255,255,255,255,255,255,255,1,0,0,0,0,0,0,0,210,255,255,255,255,255,255,255,1,0,0,0,0,0,0,0,233,255,255,255,255,255,255,255,1,0,0,0,0,0,0,0,235,255,255,255,255,255,255,255,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,255,255,255,255,255,255,255,255,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,255,255,255,255,255,255,255,255,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,255,255,255,255,255,255,255,255,1,0,0,0,0,0,0,0,255,255,255,255,255,255,255,255,1,0,0,0,0,0,0,0
