// SPDX-License-Identifier: Apache-2.0
// Drives clang -O3 auto-vectorized float scale/convert/mix functions.
// Exercises vector LDP/STP Q, FMLA, FCVTZS and FNEG.
.global _start
.text
_start:
    movz x19, #0x1000
    movk x19, #0x40, lsl #16

    // fscale(dst=+288, src=+0, fac=+32, bias=+64)
    add x0, x19, #288
    mov x1, x19
    add x2, x19, #32
    add x3, x19, #64
    bl fscale
    add x0, x19, #288
    add x2, x19, #96
    mov w3, #4
scale_loop:
    ldr x4, [x0], #8
    ldr x5, [x2], #8
    cmp x4, x5
    b.ne fail
    subs w3, w3, #1
    b.ne scale_loop

    // fconvert(dst=+320, src=+128)
    add x0, x19, #320
    add x1, x19, #128
    bl fconvert
    add x0, x19, #320
    add x2, x19, #160
    mov w3, #4
conv_loop:
    ldr x4, [x0], #8
    ldr x5, [x2], #8
    cmp x4, x5
    b.ne fail
    subs w3, w3, #1
    b.ne conv_loop

    // fmix(dst=+352, a=+192, b=+224)
    add x0, x19, #352
    add x1, x19, #192
    add x2, x19, #224
    bl fmix
    add x0, x19, #352
    add x2, x19, #256
    mov w3, #4
mix_loop:
    ldr x4, [x0], #8
    ldr x5, [x2], #8
    cmp x4, x5
    b.ne fail
    subs w3, w3, #1
    b.ne mix_loop

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #23
    mov x8, #94
    svc #0
.section .data
src:
    .word 0x3f800000, 0x40000000, 0xc0400000, 0x3f000000, 0x40800000, 0xbfc00000, 0x40200000, 0x3e800000
fac:
    .word 0x40000000, 0x3f000000, 0x3f800000, 0xc0000000, 0x3fc00000, 0x3f000000, 0x40000000, 0x40800000
bias:
    .word 0x3e800000, 0x3f800000, 0xc0000000, 0x3f000000, 0x00000000, 0x3fc00000, 0xbf000000, 0x3f800000
scale_expected:
    .word 0x40100000, 0x40000000, 0xc0a00000, 0xbf000000, 0x40c00000, 0x3f400000, 0x40900000, 0x40000000
conv_src:
    .word 0xc09ccccd, 0x406ccccd, 0xbf000000, 0x410ccccd, 0x42c86666, 0xc2c9cccd, 0x00000000, 0x40e33333
conv_expected:
    .word 0xfffffffc, 0x00000003, 0x00000000, 0x00000008, 0x00000064, 0xffffff9c, 0x00000000, 0x00000007
mix_a:
    .word 0x3f800000, 0x40000000, 0x40400000, 0x40800000, 0x40a00000, 0x40c00000, 0x40e00000, 0x41000000
mix_b:
    .word 0x40000000, 0x40400000, 0x40800000, 0x40a00000, 0x40c00000, 0x40e00000, 0x41000000, 0x41100000
mix_expected:
    .word 0x3f800000, 0x40800000, 0x41100000, 0x41800000, 0x41c80000, 0x42100000, 0x42440000, 0x42800000
    .zero 96
