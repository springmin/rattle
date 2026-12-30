// SPDX-License-Identifier: Apache-2.0
// Exercises MTE block tag operations: LDGM/STGM address-selected 16-bit tag
// slices and STZGM zeroing 64 bytes with tag from Xt[3:0].
.global _start
.text
_start:
    sub sp, sp, #512
    mov x19, sp
    and x20, x19, #-256

    // STGM/LDGM slice0 at x20.
    mov x1, #0x4321
    stgm x1, [x20]
    ldgm x2, [x20]
    cmp x2, x1
    b.ne fail

    // STGM/LDGM slice1 at x20+64 (tags in Xt bits31:16).
    mov x1, #0x8765
    lsl x1, x1, #16
    add x21, x20, #64
    stgm x1, [x21]
    ldgm x2, [x21]
    cmp x2, x1
    b.ne fail

    // Slice0 still reads back 0x4321; STGM did not modify data.
    ldr x3, [x20, #0]
    ldgm x2, [x20]
    mov x1, #0x4321
    cmp x2, x1
    b.ne fail
    ldr x4, [x20, #0]
    cmp x3, x4
    b.ne fail

    // Misaligned base rounds down to 64-byte block for tag slice selection.
    mov x1, #0x9876
    add x21, x20, #8
    stgm x1, [x21]
    add x21, x20, #63
    ldgm x2, [x21]
    cmp x2, x1
    b.ne fail

    // Fill 64 bytes at x20+128 with -1 and leave x20+192 untouched.
    mov x1, #-1
    stp x1, x1, [x20, #128]
    stp x1, x1, [x20, #144]
    stp x1, x1, [x20, #160]
    stp x1, x1, [x20, #176]
    mov x5, #0x1234
    str x5, [x20, #192]

    // STZGM with tag 0xA (low nibble of Xt; high tag bits ignored).
    mov x1, #0xA
    movk x1, #0x0F00, lsl #48
    add x21, x20, #128
    stzgm x1, [x21]
    ldr x2, [x20, #128]
    cbnz x2, fail
    ldr x2, [x20, #160]
    cbnz x2, fail
    ldr x2, [x20, #184]
    cbnz x2, fail
    ldr x2, [x20, #192]
    cmp x2, x5
    b.ne fail

    // Block at x20+128 is slice2: four 0xA tags appear in bits47:32.
    mov x1, #0xAAAA
    lsl x1, x1, #32
    ldgm x2, [x21]
    cmp x2, x1
    b.ne fail

    mov sp, x19
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #1
    mov x8, #94
    svc #0
