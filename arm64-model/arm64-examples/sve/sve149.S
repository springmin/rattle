// SPDX-License-Identifier: Apache-2.0
// SVE prefetch PRFB/PRFH/PRFW/PRFD hint forms at VL=128: execution must not alter registers, SVE state, or memory.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECKMEM label, n
    mov x0, sp
    ADDR x10, \label
    mov x12, #\n
91:
    ldrb w4, [x0], #1
    ldrb w5, [x10], #1
    cmp w4, w5
    b.ne fail
    subs x12, x12, #1
    b.ne 91b
.endm
.macro CHECKREG reg, val
    mov x10, #\val
    cmp \reg, x10
    b.ne fail
.endm
_start:
    sub sp, sp, #1024
    ptrue p0.b
    mov x19, sp
    // sentinel memory at sp+0..31
    ADDR x10, memsent
    ldp x11, x12, [x10]
    stp x11, x12, [sp]
    ldp x11, x12, [x10, #16]
    stp x11, x12, [sp, #16]
    // sentinel in SVE vector z0
    ADDR x10, zsent
    ld1b {z0.b}, p0/z, [x10]
    // non-zero registers used as prefetch operands or sentinels
    mov x0, #0
    mov x1, #0x1234
    mov x2, #0x2000
    mov x3, #0x3000
    mov x4, #0x4123
    mov x5, #0x5000
    mov x6, #0x6123
    mov x7, #0x7000
    mov x8, #0x8123
    mov x9, #0x9000
    mov x30, #0xa000
    // immediate forms, all element types and prefetch operations
    prfb pldl1keep, p0, [x0]
    prfb pldl1strm, p0, [x0, #1, mul vl]
    prfb pldl2keep, p0, [x0, #7, mul vl]
    prfb pldl2strm, p0, [x0, #-1, mul vl]
    prfb pldl3keep, p0, [x0, #-8, mul vl]
    prfb pldl3strm, p0, [x0, #31, mul vl]
    prfh pstl1keep, p0, [x0, #-32, mul vl]
    prfh pstl1strm, p0, [x0]
    prfw pstl2keep, p0, [x0, #2, mul vl]
    prfw pstl3keep, p0, [x0, #-4, mul vl]
    prfd pstl1keep, p0, [x0]
    prfd pstl3keep, p0, [x0, #4, mul vl]
    prfb pldl1keep, p3, [x5, #2, mul vl]
    prfh pldl1keep, p7, [x30, #-4, mul vl]
    prfw pldl1keep, p1, [sp, #3, mul vl]
    prfd pldl1keep, p5, [sp]
    // scalar+scalar forms, all element types
    prfb pldl1keep, p0, [x0, x1]
    prfb pstl1strm, p2, [x3, x4]
    prfh pldl2keep, p2, [x3, x4, lsl #1]
    prfw pldl3strm, p4, [x5, x6, lsl #2]
    prfd pstl1keep, p6, [x7, x8, lsl #3]
    prfb pldl1keep, p0, [sp, x1]
    // verify SP unchanged
    mov x20, sp
    cmp x19, x20
    b.ne fail
    // verify scalar registers unchanged
    CHECKREG x0, 0
    CHECKREG x1, 0x1234
    CHECKREG x2, 0x2000
    CHECKREG x3, 0x3000
    CHECKREG x4, 0x4123
    CHECKREG x5, 0x5000
    CHECKREG x6, 0x6123
    CHECKREG x7, 0x7000
    CHECKREG x8, 0x8123
    CHECKREG x9, 0x9000
    CHECKREG x30, 0xa000
    // verify stack sentinel memory unchanged
    CHECKMEM memsent, 32
    // verify vector z0 unchanged
    add x9, sp, #256
    stp xzr, xzr, [x9]
    stp xzr, xzr, [x9, #16]
    st1b {z0.b}, p0, [x9]
    add x0, sp, #256
    ADDR x10, zsent
    mov x12, #16
92:
    ldrb w4, [x0], #1
    ldrb w5, [x10], #1
    cmp w4, w5
    b.ne fail
    subs x12, x12, #1
    b.ne 92b
    add sp, sp, #1024
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #70
    mov x8, #94
    svc #0
.section .data
.balign 16
memsent: .byte 0x11,0x22,0x33,0x44,0x55,0x66,0x77,0x88,0x99,0xaa,0xbb,0xcc,0xdd,0xee,0xf0,0x0f,0x01,0x02,0x03,0x04,0x05,0x06,0x07,0x08,0x09,0x0a,0x0b,0x0c,0x0d,0x0e,0x10,0x20
zsent: .byte 0xa1,0xb2,0xc3,0xd4,0xe5,0xf6,0x07,0x18,0x29,0x3a,0x4b,0x5c,0x6d,0x7e,0x8f,0x90,0x91,0x82,0x73,0x64,0x55,0x46,0x37,0x28,0x19,0x0a,0xfb,0xec,0xdd,0xce,0xbf,0xa0
