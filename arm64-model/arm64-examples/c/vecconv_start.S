// SPDX-License-Identifier: Apache-2.0
// Drives clang -O3 auto-vectorized float/double/int conversions.
// Exercises FCVTL/FCVTN, FCVTZS/ZU, SCVTF/UCVTF, SSHLL, UZP1 and Q pair post-index.
.global _start
.text
_start:
    movz x19, #0x1000
    movk x19, #0x40, lsl #16
    add x0, x19, #608
    add x1, x19, #0
    mov w2, #8
    bl f2d
    mov x10, #1
    add x0, x19, #608
    add x2, x19, #288
    mov w3, #8
loop_1:
    ldr x4, [x0], #8
    ldr x5, [x2], #8
    cmp x4, x5
    b.ne fail
    subs w3, w3, #1
    b.ne loop_1
    add x0, x19, #672
    add x1, x19, #32
    mov w2, #8
    bl d2f
    mov x10, #2
    add x0, x19, #672
    add x2, x19, #352
    mov w3, #4
loop_2:
    ldr x4, [x0], #8
    ldr x5, [x2], #8
    cmp x4, x5
    b.ne fail
    subs w3, w3, #1
    b.ne loop_2
    add x0, x19, #704
    add x1, x19, #96
    mov w2, #8
    bl f2i
    mov x10, #3
    add x0, x19, #704
    add x2, x19, #384
    mov w3, #4
loop_3:
    ldr x4, [x0], #8
    ldr x5, [x2], #8
    cmp x4, x5
    b.ne fail
    subs w3, w3, #1
    b.ne loop_3
    add x0, x19, #736
    add x1, x19, #128
    mov w2, #8
    bl i2f
    mov x10, #4
    add x0, x19, #736
    add x2, x19, #416
    mov w3, #4
loop_4:
    ldr x4, [x0], #8
    ldr x5, [x2], #8
    cmp x4, x5
    b.ne fail
    subs w3, w3, #1
    b.ne loop_4
    add x0, x19, #768
    add x1, x19, #160
    mov w2, #8
    bl f2u
    mov x10, #5
    add x0, x19, #768
    add x2, x19, #448
    mov w3, #4
loop_5:
    ldr x4, [x0], #8
    ldr x5, [x2], #8
    cmp x4, x5
    b.ne fail
    subs w3, w3, #1
    b.ne loop_5
    add x0, x19, #800
    add x1, x19, #192
    mov w2, #8
    bl u2f
    mov x10, #6
    add x0, x19, #800
    add x2, x19, #480
    mov w3, #4
loop_6:
    ldr x4, [x0], #8
    ldr x5, [x2], #8
    cmp x4, x5
    b.ne fail
    subs w3, w3, #1
    b.ne loop_6
    add x0, x19, #832
    add x1, x19, #128
    mov w2, #8
    bl s2d
    mov x10, #7
    add x0, x19, #832
    add x2, x19, #512
    mov w3, #8
loop_7:
    ldr x4, [x0], #8
    ldr x5, [x2], #8
    cmp x4, x5
    b.ne fail
    subs w3, w3, #1
    b.ne loop_7
    add x0, x19, #896
    add x1, x19, #224
    mov w2, #8
    bl d2i
    mov x10, #8
    add x0, x19, #896
    add x2, x19, #576
    mov w3, #4
loop_8:
    ldr x4, [x0], #8
    ldr x5, [x2], #8
    cmp x4, x5
    b.ne fail
    subs w3, w3, #1
    b.ne loop_8
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, x10
    mov x8, #94
    svc #0
.section .data
f8:
    .word 0x3f800000, 0xc0200000, 0x40500000, 0x00000000, 0xc0980000, 0x41020000, 0x3f000000, 0xbfa00000
d8:
    .quad 0x3ff8000000000000, 0xc002000000000000, 0x4008000000000000, 0xbfe0000000000000, 0x4013000000000000, 0x4030800000000000, 0xc020000000000000, 0x3fc0000000000000
f2i_in:
    .word 0xc09ccccd, 0x406ccccd, 0xbf000000, 0x410ccccd, 0x42c86666, 0xc2c9cccd, 0x00000000, 0x40e33333
i8:
    .word 0xfffffffb, 0x00000000, 0x00000007, 0xffffff9c, 0x0000000c, 0xffffffff, 0x000003e8, 0x0000002a
f2u_in:
    .word 0x409ccccd, 0x406ccccd, 0x3f000000, 0x410ccccd, 0x42c86666, 0x00000000, 0x40e33333, 0x4144cccd
u8:
    .word 0x00000005, 0x00000000, 0x00000007, 0x00000064, 0x0000000c, 0x00000001, 0x000003e8, 0x0000002a
d2i_in:
    .quad 0xc01399999999999a, 0x400d99999999999a, 0xbfe0000000000000, 0x402199999999999a, 0x40590ccccccccccd, 0xc05939999999999a, 0x0000000000000000, 0x401c666666666666
f2d_exp:
    .quad 0x3ff0000000000000, 0xc004000000000000, 0x400a000000000000, 0x0000000000000000, 0xc013000000000000, 0x4020400000000000, 0x3fe0000000000000, 0xbff4000000000000
d2f_exp:
    .word 0x3fc00000, 0xc0100000, 0x40400000, 0xbf000000, 0x40980000, 0x41840000, 0xc1000000, 0x3e000000
f2i_exp:
    .word 0xfffffffc, 0x00000003, 0x00000000, 0x00000008, 0x00000064, 0xffffff9c, 0x00000000, 0x00000007
i2f_exp:
    .word 0xc0a00000, 0x00000000, 0x40e00000, 0xc2c80000, 0x41400000, 0xbf800000, 0x447a0000, 0x42280000
f2u_exp:
    .word 0x00000004, 0x00000003, 0x00000000, 0x00000008, 0x00000064, 0x00000000, 0x00000007, 0x0000000c
u2f_exp:
    .word 0x40a00000, 0x00000000, 0x40e00000, 0x42c80000, 0x41400000, 0x3f800000, 0x447a0000, 0x42280000
s2d_exp:
    .quad 0xc014000000000000, 0x0000000000000000, 0x401c000000000000, 0xc059000000000000, 0x4028000000000000, 0xbff0000000000000, 0x408f400000000000, 0x4045000000000000
d2i_exp:
    .word 0xfffffffc, 0x00000003, 0x00000000, 0x00000008, 0x00000064, 0xffffff9c, 0x00000000, 0x00000007
dst_f2d:
    .zero 64
dst_d2f:
    .zero 32
dst_f2i:
    .zero 32
dst_i2f:
    .zero 32
dst_f2u:
    .zero 32
dst_u2f:
    .zero 32
dst_s2d:
    .zero 64
dst_d2i:
    .zero 32
