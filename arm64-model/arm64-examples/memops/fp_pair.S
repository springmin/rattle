// SPDX-License-Identifier: Apache-2.0
// Exercises FP/SIMD scalar pair LDP/STP S/D offset/pre/post-index and
// LDNP/STNP S/D/Q no-allocate pair loads/stores, writeback and upper-lane zeroing.
.global _start
.text
_start:
    sub sp, sp, #256
    mov x20, sp
    add x21, sp, #128

    // S fixtures at sp+0: 0x11223344, 0x55667788; sp+8: 0x99AABBCC, 0xDDEEFF00.
    mov w1, #0x3344
    movk w1, #0x1122, lsl #16
    str w1, [x20, #0]
    mov w1, #0x7788
    movk w1, #0x5566, lsl #16
    str w1, [x20, #4]
    mov w1, #0xBBCC
    movk w1, #0x99AA, lsl #16
    str w1, [x20, #8]
    mov w1, #0xFF00
    movk w1, #0xDDEE, lsl #16
    str w1, [x20, #12]

    // LDP S offset.
    ldp s0, s1, [x20, #0]
    stp s0, s1, [x21, #0]
    ldr w2, [x21, #0]
    mov w1, #0x3344
    movk w1, #0x1122, lsl #16
    cmp w2, w1
    b.ne fail
    ldr w2, [x21, #4]
    mov w1, #0x7788
    movk w1, #0x5566, lsl #16
    cmp w2, w1
    b.ne fail

    // LDP S pre-index: x22 starts at x20, loads sp+8, x22 becomes sp+8.
    mov x22, x20
    ldp s0, s1, [x22, #8]!
    add x3, x20, #8
    cmp x22, x3
    b.ne fail
    stp s0, s1, [x21, #8]
    ldr w2, [x21, #8]
    mov w1, #0xBBCC
    movk w1, #0x99AA, lsl #16
    cmp w2, w1
    b.ne fail
    ldr w2, [x21, #12]
    mov w1, #0xFF00
    movk w1, #0xDDEE, lsl #16
    cmp w2, w1
    b.ne fail

    // LDP S post-index: loads sp+0, x22 becomes sp+8.
    mov x22, x20
    ldp s0, s1, [x22], #8
    add x3, x20, #8
    cmp x22, x3
    b.ne fail
    stp s0, s1, [x21, #16]
    ldr w2, [x21, #16]
    mov w1, #0x3344
    movk w1, #0x1122, lsl #16
    cmp w2, w1
    b.ne fail

    // LDNP/STNP S no-allocate: no writeback.
    mov x22, x20
    ldnp s0, s1, [x22, #0]
    cmp x22, x20
    b.ne fail
    stnp s0, s1, [x21, #24]
    ldr w2, [x21, #28]
    mov w1, #0x7788
    movk w1, #0x5566, lsl #16
    cmp w2, w1
    b.ne fail

    // D fixtures at sp+32: 0x1111.., 0x2222.., sp+48: 0x3333.., 0x4444...
    mov x1, #0x1111
    movk x1, #0x1111, lsl #16
    movk x1, #0x1111, lsl #32
    movk x1, #0x1111, lsl #48
    str x1, [x20, #32]
    mov x1, #0x2222
    movk x1, #0x2222, lsl #16
    movk x1, #0x2222, lsl #32
    movk x1, #0x2222, lsl #48
    str x1, [x20, #40]
    mov x1, #0x3333
    movk x1, #0x3333, lsl #16
    movk x1, #0x3333, lsl #32
    movk x1, #0x3333, lsl #48
    str x1, [x20, #48]
    mov x1, #0x4444
    movk x1, #0x4444, lsl #16
    movk x1, #0x4444, lsl #32
    movk x1, #0x4444, lsl #48
    str x1, [x20, #56]

    // Preload q0/q1 upper halves to verify LDP D clears them.
    mov x1, #0x5555
    movk x1, #0x5555, lsl #16
    movk x1, #0x5555, lsl #32
    movk x1, #0x5555, lsl #48
    dup v0.2d, x1
    dup v1.2d, x1

    // LDP D offset at sp+32.
    ldp d0, d1, [x20, #32]
    umov x3, v0.d[1]
    cbnz x3, fail
    umov x3, v1.d[1]
    cbnz x3, fail
    stp d0, d1, [x21, #32]
    ldr x2, [x21, #32]
    mov x1, #0x1111
    movk x1, #0x1111, lsl #16
    movk x1, #0x1111, lsl #32
    movk x1, #0x1111, lsl #48
    cmp x2, x1
    b.ne fail
    ldr x2, [x21, #40]
    mov x1, #0x2222
    movk x1, #0x2222, lsl #16
    movk x1, #0x2222, lsl #32
    movk x1, #0x2222, lsl #48
    cmp x2, x1
    b.ne fail

    // LDP D pre-index: loads sp+48, x22 becomes sp+48.
    add x22, x20, #32
    ldp d0, d1, [x22, #16]!
    add x3, x20, #48
    cmp x22, x3
    b.ne fail
    stp d0, d1, [x21, #48]
    ldr x2, [x21, #48]
    mov x1, #0x3333
    movk x1, #0x3333, lsl #16
    movk x1, #0x3333, lsl #32
    movk x1, #0x3333, lsl #48
    cmp x2, x1
    b.ne fail

    // LDP D post-index: loads sp+32, x22 becomes sp+48.
    add x22, x20, #32
    ldp d0, d1, [x22], #16
    add x3, x20, #48
    cmp x22, x3
    b.ne fail
    stp d0, d1, [x21, #64]
    ldr x2, [x21, #64]
    mov x1, #0x1111
    movk x1, #0x1111, lsl #16
    movk x1, #0x1111, lsl #32
    movk x1, #0x1111, lsl #48
    cmp x2, x1
    b.ne fail

    // LDNP/STNP D no-allocate.
    add x3, x20, #32
    mov x22, x3
    ldnp d0, d1, [x22, #0]
    cmp x22, x3
    b.ne fail
    stnp d0, d1, [x21, #80]
    ldr x2, [x21, #88]
    mov x1, #0x2222
    movk x1, #0x2222, lsl #16
    movk x1, #0x2222, lsl #32
    movk x1, #0x2222, lsl #48
    cmp x2, x1
    b.ne fail

    // Q fixtures at sp+64 (two pairs), then LDNP/STNP Q no-allocate.
    mov x1, #0xAAAA
    movk x1, #0xAAAA, lsl #16
    movk x1, #0xAAAA, lsl #32
    movk x1, #0xAAAA, lsl #48
    dup v2.2d, x1
    str q2, [x20, #64]
    str q2, [x20, #80]
    mov x1, #0xBBBB
    movk x1, #0xBBBB, lsl #16
    movk x1, #0xBBBB, lsl #32
    movk x1, #0xBBBB, lsl #48
    dup v3.2d, x1
    str q3, [x20, #96]
    str q3, [x20, #112]
    add x3, x20, #64
    mov x22, x3
    ldnp q0, q1, [x22, #0]
    cmp x22, x3
    b.ne fail
    stnp q0, q1, [x21, #96]
    ldr x2, [x21, #120]
    mov x1, #0xAAAA
    movk x1, #0xAAAA, lsl #16
    movk x1, #0xAAAA, lsl #32
    movk x1, #0xAAAA, lsl #48
    cmp x2, x1
    b.ne fail

    add sp, sp, #256
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #1
    mov x8, #94
    svc #0
