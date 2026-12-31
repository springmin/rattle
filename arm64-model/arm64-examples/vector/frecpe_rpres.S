// SPDX-License-Identifier: Apache-2.0
// FEAT_AFP + FEAT_RPRES FRECPE/FRSQRTE alternate behavior with FPCR.AH=1.
// Exercises 12-bit FP32 scalar/vector estimates, denormal/overflow flush and
// default FEAT_AFP double-precision flush behavior.
.global _start
.text
_start:
    mov x0, #2
    msr fpcr, x0
    mrs x1, fpcr
    cmp x1, #2
    b.ne fail

    adrp x10, inputs32
    add x10, x10, :lo12:inputs32
    adrp x11, expected_rec
    add x11, x11, :lo12:expected_rec
    mov x12, #16
rec_loop:
    ldr w0, [x10], #4
    fmov s1, w0
    frecpe s2, s1
    fmov w3, s2
    ldr w4, [x11], #4
    cmp w3, w4
    b.ne fail
    subs x12, x12, #1
    b.ne rec_loop

    adrp x10, inputs32
    add x10, x10, :lo12:inputs32
    adrp x11, expected_rsqrt
    add x11, x11, :lo12:expected_rsqrt
    mov x12, #16
rsqrt_loop:
    ldr w0, [x10], #4
    fmov s1, w0
    frsqrte s2, s1
    fmov w3, s2
    ldr w4, [x11], #4
    cmp w3, w4
    b.ne fail
    subs x12, x12, #1
    b.ne rsqrt_loop

    // Vector 4S forms use the same 12-bit estimate per lane.
    adrp x10, inputs32
    add x10, x10, :lo12:inputs32
    ldr q1, [x10]
    frecpe v0.4s, v1.4s
    adrp x11, expected_vec_rec
    add x11, x11, :lo12:expected_vec_rec
    ldr q2, [x11]
    cmeq v3.16b, v0.16b, v2.16b
    uminv b3, v3.16b
    umov w3, v3.b[0]
    cmp w3, #0xFF
    b.ne fail
    frsqrte v0.4s, v1.4s
    adrp x11, expected_vec_rsqrt
    add x11, x11, :lo12:expected_vec_rsqrt
    ldr q2, [x11]
    cmeq v3.16b, v0.16b, v2.16b
    uminv b3, v3.16b
    umov w3, v3.b[0]
    cmp w3, #0xFF
    b.ne fail

    // Scalar double estimates under FEAT_AFP.
    adrp x10, inputs64
    add x10, x10, :lo12:inputs64
    adrp x11, expected_drec
    add x11, x11, :lo12:expected_drec
    mov x12, #4
drec_loop:
    ldr x0, [x10], #8
    fmov d1, x0
    frecpe d2, d1
    fmov x3, d2
    ldr x4, [x11], #8
    cmp x3, x4
    b.ne fail
    subs x12, x12, #1
    b.ne drec_loop

    adrp x10, inputs64
    add x10, x10, :lo12:inputs64
    adrp x11, expected_drsqrt
    add x11, x11, :lo12:expected_drsqrt
    mov x12, #4
drsqrt_loop:
    ldr x0, [x10], #8
    fmov d1, x0
    frsqrte d2, d1
    fmov x3, d2
    ldr x4, [x11], #8
    cmp x3, x4
    b.ne fail
    subs x12, x12, #1
    b.ne drsqrt_loop

    // Clearing FPCR.AH restores the standard 8-bit FP32 estimate.
    msr fpcr, xzr
    movz w0, #0x3F80, lsl #16
    fmov s1, w0
    frecpe s2, s1
    fmov w3, s2
    movz w4, #0x3F7F, lsl #16
    movk w4, #0x8000
    cmp w3, w4
    b.ne fail
    mov x0, #0
    b done
fail:
    mov x0, #1
done:
    mov x8, #94
    svc #0
.data
.balign 16
inputs32:
    .word 0x3F800000, 0x40000000, 0x40400000, 0xBF800000
    .word 0x7F7FFFFF, 0x7E800000, 0x7E7FFFFF, 0x00800000
    .word 0x00000001, 0x807FFFFF, 0x00000000, 0x80000000
    .word 0x7F800000, 0xFF800000, 0x7FC00001, 0x7F800001
expected_rec:
    .word 0x3F7FF000, 0x3EFFF000, 0x3EAAA000, 0xBF7FF000
    .word 0x00000000, 0x00000000, 0x00800800, 0x7E7FF000
    .word 0x7F800000, 0xFF800000, 0x7F800000, 0xFF800000
    .word 0x00000000, 0x80000000, 0x7FC00001, 0x7FC00001
expected_rsqrt:
    .word 0x3F7FF000, 0x3F34F800, 0x3F13C800, 0x7FC00000
    .word 0x1F800800, 0x1FFFF000, 0x20000800, 0x5EFFF000
    .word 0x7F800000, 0xFF800000, 0x7F800000, 0xFF800000
    .word 0x00000000, 0x7FC00000, 0x7FC00001, 0x7FC00001
expected_vec_rec:
    .word 0x3F7FF000, 0x3EFFF000, 0x3EAAA000, 0xBF7FF000
expected_vec_rsqrt:
    .word 0x3F7FF000, 0x3F34F800, 0x3F13C800, 0x7FC00000
inputs64:
    .quad 0x3FF0000000000000, 0x0000000000000001
    .quad 0x7FEFFFFFFFFFFFFF, 0x7FCFFFFFFFFFFFFF
expected_drec:
    .quad 0x3FEFF00000000000, 0x7FF0000000000000
    .quad 0x0000000000000000, 0x0010000000000000
expected_drsqrt:
    .quad 0x3FEFF00000000000, 0x7FF0000000000000
    .quad 0x1FF0000000000000, 0x2000000000000000
