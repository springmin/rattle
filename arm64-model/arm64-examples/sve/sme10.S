// SPDX-License-Identifier: Apache-2.0
// SME2 MOVT ZT0 vector and scalar table transfers at VL=128.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECKQ off, label, disp
    ldr q7, [sp, #\off]
    str q7, [sp, #256]
    ADDR x10, \label
    add x10, x10, #\disp
    ldr x4, [sp, #256]
    ldr x5, [sp, #264]
    ldr x2, [x10, #0]
    ldr x3, [x10, #8]
    cmp x4, x2
    b.ne fail
    cmp x5, x3
    b.ne fail
.endm
.macro LOADZT label
    ADDR x1, \label
    .word 0xE11F8020
.endm
.macro STOREZT
    mov x2, sp
    .word 0xE13F8040
.endm
.macro CHECK64 label
    CHECKQ 0, \label, 0
    CHECKQ 16, \label, 16
    CHECKQ 32, \label, 32
    CHECKQ 48, \label, 48
.endm
_start:
    sub sp, sp, #384
    smstart
    ptrue p0.b
    ADDR x0, vec_a
    ld1b {z0.b}, p0/z, [x0]
    LOADZT zt_init
    .word 0xC04F03E0          // movt zt0[0, mul vl], z0
    STOREZT
    CHECK64 exp_m0
    LOADZT zt_init
    .word 0xC04F13E0          // movt zt0[1, mul vl], z0
    STOREZT
    CHECK64 exp_m1
    LOADZT zt_init
    .word 0xC04F23E0          // movt zt0[2, mul vl], z0
    STOREZT
    CHECK64 exp_m2
    LOADZT zt_init
    .word 0xC04F33E0          // movt zt0[3, mul vl], z0
    STOREZT
    CHECK64 exp_m3
    // Scalar MOVT to table at word offset 3, then read it back.
    LOADZT zt_init
    ADDR x5, scalar_a
    ldr x5, [x5]
    .word 0xC04E33E5          // movt zt0[3], x5
    .word 0xC04C33E6          // movt x6, zt0[3]
    ADDR x7, scalar_a
    ldr x7, [x7]
    cmp x6, x7
    b.ne fail
    // Adjacent word 2 must remain unchanged.
    .word 0xC04C23E8          // movt x8, zt0[2]
    ADDR x9, scalar_w2
    ldr x9, [x9]
    cmp x8, x9
    b.ne fail
    // Word offset 7 writes and reads back.
    ADDR x5, scalar_b
    ldr x5, [x5]
    .word 0xC04E73E5          // movt zt0[7], x5
    .word 0xC04C73E6          // movt x6, zt0[7]
    ADDR x7, scalar_b
    ldr x7, [x7]
    cmp x6, x7
    b.ne fail
    STOREZT
    CHECK64 exp_scalar
    smstop
    add sp, sp, #384
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #75
    mov x8, #94
    svc #0
.section .data
.balign 64
zt_init:
    .byte 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
    .byte 16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
    .byte 32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47
    .byte 48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63
.balign 64
vec_a:
    .byte 160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175
.balign 64
exp_m0:
    .byte 160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175
    .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
    .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
    .byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
.balign 64
exp_m1:
    .byte 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
    .byte 160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175
    .byte 32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47
    .byte 48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63
.balign 64
exp_m2:
    .byte 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
    .byte 16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
    .byte 160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175
    .byte 48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63
.balign 64
exp_m3:
    .byte 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
    .byte 16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
    .byte 32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47
    .byte 160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175
.balign 64
scalar_a:
    .byte 136,119,102,85,68,51,34,17
.balign 64
scalar_b:
    .byte 0,255,238,221,204,187,170,153
.balign 64
scalar_w2:
    .byte 16,17,18,19,20,21,22,23
.balign 64
exp_scalar:
    .byte 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
    .byte 16,17,18,19,20,21,22,23,136,119,102,85,68,51,34,17
    .byte 32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47
    .byte 48,49,50,51,52,53,54,55,0,255,238,221,204,187,170,153
.balign 64
