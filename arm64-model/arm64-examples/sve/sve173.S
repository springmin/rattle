// SPDX-License-Identifier: Apache-2.0
// SVE2 FP16/BF16 widening fused FMA/FMS edge cases at VL=128.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECKQ off, label
    ldr q7, [sp, #\off]
    str q7, [sp, #256]
    ADDR x10, \label
    ldr x4, [sp, #256]
    ldr x5, [sp, #264]
    ldr x2, [x10, #0]
    ldr x3, [x10, #8]
    cmp x4, x2
    b.ne fail
    cmp x5, x3
    b.ne fail
.endm
.macro LOADZNZX z1label, z2label, acclabel
    ADDR x1, \z1label
    ld1h {z1.h}, p0/z, [x1]
    ADDR x1, \z2label
    ld1h {z2.h}, p0/z, [x1]
    ADDR x1, \acclabel
    ld1w {z0.s}, p0/z, [x1]
.endm
.macro STOREQ off
    add x4, sp, #\off
    st1w {z0.s}, p0, [x4]
.endm
_start:
    sub sp, sp, #320
    ptrue p0.b

    LOADZNZX f16_plus, f16_minus, acc_neg1
    fmlalb z0.s, z1.h, z2.h
    STOREQ 0
    CHECKQ 0, exp_f16_negu20

    LOADZNZX f16_plus, f16_minus, acc_neg1
    fmlalt z0.s, z1.h, z2.h
    STOREQ 32
    CHECKQ 32, exp_f16_negu20

    LOADZNZX f16_plus, f16_minus, acc_one
    fmlslb z0.s, z1.h, z2.h
    STOREQ 64
    CHECKQ 64, exp_f16_u20

    LOADZNZX f16_plus, f16_minus, acc_one
    fmlslt z0.s, z1.h, z2.h
    STOREQ 96
    CHECKQ 96, exp_f16_u20

    LOADZNZX bf16_plus, bf16_minus, acc_neg1
    bfmlalb z0.s, z1.h, z2.h
    STOREQ 128
    CHECKQ 128, exp_bf16_negu14

    LOADZNZX bf16_plus, bf16_minus, acc_neg1
    bfmlalt z0.s, z1.h, z2.h
    STOREQ 160
    CHECKQ 160, exp_bf16_negu14

    LOADZNZX bf16_plus, bf16_minus, acc_one
    .word 0x64e2a020
    STOREQ 192
    CHECKQ 192, exp_bf16_u14

    LOADZNZX bf16_plus, bf16_minus, acc_one
    .word 0x64e2a420
    STOREQ 224
    CHECKQ 224, exp_bf16_u14

    add sp, sp, #320
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #74
    mov x8, #94
    svc #0
.section .data
.balign 16
f16_plus:  .hword 0x3c01,0x3c01,0x3c01,0x3c01,0x3c01,0x3c01,0x3c01,0x3c01
f16_minus: .hword 0x3bfe,0x3bfe,0x3bfe,0x3bfe,0x3bfe,0x3bfe,0x3bfe,0x3bfe
bf16_plus:  .hword 0x3f81,0x3f81,0x3f81,0x3f81,0x3f81,0x3f81,0x3f81,0x3f81
bf16_minus: .hword 0x3f7e,0x3f7e,0x3f7e,0x3f7e,0x3f7e,0x3f7e,0x3f7e,0x3f7e
acc_one:   .word 0x3f800000,0x3f800000,0x3f800000,0x3f800000
acc_neg1:  .word 0xbf800000,0xbf800000,0xbf800000,0xbf800000
exp_f16_negu20:  .word 0xb5800000,0xb5800000,0xb5800000,0xb5800000
exp_f16_u20:     .word 0x35800000,0x35800000,0x35800000,0x35800000
exp_bf16_negu14: .word 0xb8800000,0xb8800000,0xb8800000,0xb8800000
exp_bf16_u14:    .word 0x38800000,0x38800000,0x38800000,0x38800000
