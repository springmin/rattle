// SPDX-License-Identifier: Apache-2.0
// Exercises SME2 LUTI2/LUTI4 lookup-table expansion using ZT0 (encoded via .word).
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECKQ_MEM off, label
    ldr q7, [sp, #\off]
    str q7, [sp, #96]
    ADDR x10, \label
    ldr x4, [sp, #96]
    ldr x5, [sp, #104]
    ldr x2, [x10, #0]
    ldr x3, [x10, #8]
    cmp x4, x2
    b.ne fail
    cmp x5, x3
    b.ne fail
.endm
_start:
    sub sp, sp, #128
    smstart
    ptrue p0.b
    ptrue p1.s

    // Load 64-byte ZT0 table where table[i] = i.
    ADDR x1, zt0_data
    .word 0xE11F8020          // ldr zt0, [x1]

    // LUTI2 z0.b, zt0, z4[0]: 2-bit indices all 1, source bytes 0x55.
    ADDR x1, idx_luti2
    ld1b {z4.b}, p0/z, [x1]
    .word 0xC0CC0080          // luti2 z0.b, zt0, z4[0]
    st1b {z0.b}, p0, [sp]
    CHECKQ_MEM 0, luti2_b

    // LUTI2 x2 destination registers: z0 and z1.
    .word 0xC08C4080          // luti2 {z0.b, z1.b}, zt0, z4[0]
    st1b {z1.b}, p0, [sp]
    CHECKQ_MEM 0, luti2_b

    // LUTI4 z0.b, zt0, z4[0]: 4-bit indices all 1, source bytes 0x11.
    ADDR x1, idx_luti4
    ld1b {z4.b}, p0/z, [x1]
    .word 0xC0CA0080          // luti4 z0.b, zt0, z4[0]
    st1b {z0.b}, p0, [sp]
    CHECKQ_MEM 0, luti4_b

    // LUTI4 z0.s, zt0, z4[0]: 4-bit index 2 selects 32-bit table entry 2.
    ADDR x1, idx_luti4s
    ld1b {z4.b}, p0/z, [x1]
    .word 0xC0CA2080          // luti4 z0.s, zt0, z4[0]
    st1w {z0.s}, p1, [sp]
    CHECKQ_MEM 0, luti4_s

    smstop
    add sp, sp, #128
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #55
    mov x8, #94
    svc #0
.section .data
.balign 64
zt0_data:
    .byte 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
    .byte 16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
    .byte 32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47
    .byte 48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63
.balign 16
idx_luti2:
    .byte 0x55,0x55,0x55,0x55,0x55,0x55,0x55,0x55
    .byte 0x55,0x55,0x55,0x55,0x55,0x55,0x55,0x55
.balign 16
luti2_b:
    .byte 1,5,9,13,17,21,25,29,33,37,41,45,49,53,57,61
.balign 16
idx_luti4:
    .byte 0x11,0x11,0x11,0x11,0x11,0x11,0x11,0x11
    .byte 0x11,0x11,0x11,0x11,0x11,0x11,0x11,0x11
.balign 16
luti4_b:
    .byte 1,1,1,1,17,17,17,17,33,33,33,33,49,49,49,49
.balign 16
idx_luti4s:
    .byte 0x22,0x22,0x22,0x22,0x22,0x22,0x22,0x22
    .byte 0x22,0x22,0x22,0x22,0x22,0x22,0x22,0x22
.balign 16
luti4_s:
    .word 0x0B0A0908,0x0B0A0908,0x0B0A0908,0x0B0A0908
