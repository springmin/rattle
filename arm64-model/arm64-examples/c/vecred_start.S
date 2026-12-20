// SPDX-License-Identifier: Apache-2.0
// Drives clang -O3 auto-vectorized integer/float/long reduction loops.
// Exercises ADDV, SMAXV, FADD/FMAX, scalar FMOV, DUP and ADDP D.
.global _start
.text
_start:
    movz x19, #0x1000
    movk x19, #0x40, lsl #16

    // sum_i(arr_i, 16)
    mov x0, x19
    mov w1, #16
    bl sum_i
    mov w2, #104
    cmp w0, w2
    b.ne fail

    // max_i(arr_i, 16)
    mov x0, x19
    mov w1, #16
    bl max_i
    mov w2, #100
    cmp w0, w2
    b.ne fail

    // sum_f(arr_f, 16)
    add x0, x19, #64
    mov w1, #16
    bl sum_f
    fmov w2, s0
    ldr w3, [x19, #256]
    cmp w2, w3
    b.ne fail

    // max_f(arr_f, 16)
    add x0, x19, #64
    mov w1, #16
    bl max_f
    fmov w2, s0
    ldr w3, [x19, #260]
    cmp w2, w3
    b.ne fail

    // sum_l(arr_l, 16)
    add x0, x19, #128
    mov w1, #16
    bl sum_l
    ldr x3, [x19, #272]
    cmp x0, x3
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #27
    mov x8, #94
    svc #0
.section .data
arr_i:
    .word 0xfffffffb, 0x0000000a, 0x00000064, 0xffffffff, 0x00000007, 0x00000008, 0x00000009, 0xffffffec, 0x00000021, 0x00000002, 0x00000001, 0x00000032, 0xffffff9c, 0x00000000, 0x00000004, 0x00000006
arr_f:
    .word 0x3f800000, 0x40000000, 0x40600000, 0xbfc00000, 0x40800000, 0x40a80000, 0xc0000000, 0x3f000000, 0x41200000, 0x40f00000, 0xc0400000, 0x40100000, 0x3fc00000, 0x40c00000, 0x3f400000, 0xbe800000
arr_l:
    .quad 0x0000000100000000
    .quad 0x0000000200000000
    .quad 0x0000000300000000
    .quad 0x0000000400000000
    .quad 0x0000000500000000
    .quad 0x0000000600000000
    .quad 0x0000000700000000
    .quad 0x0000000800000000
    .quad 0x0000000900000000
    .quad 0x0000000a00000000
    .quad 0x0000000b00000000
    .quad 0x0000000c00000000
    .quad 0x0000000d00000000
    .quad 0x0000000e00000000
    .quad 0x0000000f00000000
    .quad 0x0000001000000000
    .word 0x42160000, 0x41200000
    .word 0, 0
sum_l_expected:
    .quad 0x0000008800000000
    .zero 32
