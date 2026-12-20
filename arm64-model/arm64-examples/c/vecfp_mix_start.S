// SPDX-License-Identifier: Apache-2.0
// Drives clang -O3 auto-vectorized float scale/clamp/convert/mix functions.
// Exercises vector BIT, DUP lane, vector/scalar FMOV immediate, FCSEL,
// W-destination FCVTZS, FMLA/FNEG and LDP/STP Q.
.global _start
.text
_start:
    movz x19, #0x1000
    movk x19, #0x40, lsl #16

    // fscale(dst=+592, src=+0, n=16)
    add x0, x19, #592
    mov x1, x19
    mov w2, #16
    bl fscale
    add x0, x19, #592
    add x2, x19, #320
    mov w3, #8
loop_scale:
    ldr x4, [x0], #8
    ldr x5, [x2], #8
    cmp x4, x5
    b.ne fail
    subs w3, w3, #1
    b.ne loop_scale

    // fclamp(dst=+656, src=+64, n=16, lo, hi)
    add x0, x19, #656
    add x1, x19, #64
    mov w2, #16
    ldr s0, [x19, #576]
    ldr s1, [x19, #580]
    bl fclamp
    add x0, x19, #656
    add x2, x19, #384
    mov w3, #8
loop_clamp:
    ldr x4, [x0], #8
    ldr x5, [x2], #8
    cmp x4, x5
    b.ne fail
    subs w3, w3, #1
    b.ne loop_clamp

    // fconvert(dst=+720, src=+128, n=16)
    add x0, x19, #720
    add x1, x19, #128
    mov w2, #16
    bl fconvert
    add x0, x19, #720
    add x2, x19, #448
    mov w3, #8
loop_conv:
    ldr x4, [x0], #8
    ldr x5, [x2], #8
    cmp x4, x5
    b.ne fail
    subs w3, w3, #1
    b.ne loop_conv

    // fmix(dst=+784, a=+192, b=+256, n=16)
    add x0, x19, #784
    add x1, x19, #192
    add x2, x19, #256
    mov w3, #16
    bl fmix
    add x0, x19, #784
    add x2, x19, #512
    mov w3, #8
loop_mix:
    ldr x4, [x0], #8
    ldr x5, [x2], #8
    cmp x4, x5
    b.ne fail
    subs w3, w3, #1
    b.ne loop_mix

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #25
    mov x8, #94
    svc #0
.section .data
src_scale:
    .word 0xc0900000, 0xc0000000, 0xbe800000, 0x00000000, 0x3f800000, 0x40000000, 0x40600000, 0x40a80000, 0xbf800000, 0x40800000, 0x3f000000, 0xc0600000, 0x41000000, 0x40200000, 0xbf400000, 0x3fa00000
src_clamp:
    .word 0xc1200000, 0xc0a00000, 0xc0800000, 0xc079999a, 0xbf800000, 0x00000000, 0x40a00000, 0x41880000, 0x4188cccd, 0x41a00000, 0x40200000, 0xc0833333, 0x41873333, 0x40400000, 0x40800000, 0x40e00000
src_conv:
    .word 0xc09ccccd, 0x406ccccd, 0xbf000000, 0x410ccccd, 0x42c86666, 0xc2c9cccd, 0x00000000, 0x40e33333, 0xbdcccccd, 0xc0fccccd, 0x4144cccd, 0x40900000, 0xc00ccccd, 0x411e6666, 0x3f666666, 0xc131999a
mix_a:
    .word 0x3f800000, 0x40000000, 0x40400000, 0x40800000, 0x40a00000, 0x40c00000, 0x40e00000, 0x41000000, 0x41100000, 0x41200000, 0x41300000, 0x41400000, 0x41500000, 0x41600000, 0x41700000, 0x41800000
mix_b:
    .word 0x40000000, 0x40400000, 0x40800000, 0x40a00000, 0x40c00000, 0x40e00000, 0x41000000, 0x41100000, 0x41200000, 0x41300000, 0x41400000, 0x41500000, 0x41600000, 0x41700000, 0x41800000, 0x41880000
scale_exp:
    .word 0xc0d00000, 0xc0300000, 0xbe000000, 0x3e800000, 0x3fe00000, 0x40500000, 0x40b00000, 0x41020000, 0xbfa00000, 0x40c80000, 0x3f800000, 0xc0a00000, 0x41440000, 0x40800000, 0xbf600000, 0x40080000
clamp_exp:
    .word 0xc0800000, 0xc0800000, 0xc0800000, 0xc079999a, 0xbf800000, 0x00000000, 0x40a00000, 0x41880000, 0x41880000, 0x41880000, 0x40200000, 0xc0800000, 0x41873333, 0x40400000, 0x40800000, 0x40e00000
conv_exp:
    .word 0xfffffffc, 0x00000003, 0x00000000, 0x00000008, 0x00000064, 0xffffff9c, 0x00000000, 0x00000007, 0x00000000, 0xfffffff9, 0x0000000c, 0x00000004, 0xfffffffe, 0x00000009, 0x00000000, 0xfffffff5
mix_exp:
    .word 0x3f800000, 0x40800000, 0x41100000, 0x41800000, 0x41c80000, 0x42100000, 0x42440000, 0x42800000, 0x42a20000, 0x42c80000, 0x42f20000, 0x43100000, 0x43290000, 0x43440000, 0x43610000, 0x43800000
lo_hi:
    .word 0xc0800000, 0x41880000
    .word 0, 0
    .zero 256
