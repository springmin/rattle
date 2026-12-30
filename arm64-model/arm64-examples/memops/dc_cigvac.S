// SPDX-License-Identifier: Apache-2.0
// Exercises DC CIGVAC and DC CIGDVAC: cache clean/invalidate by VA to PoC
// preserve data and allocation tags in the cacheless model.
.global _start
.text
_start:
    sub sp, sp, #512
    mov x19, sp
    and x20, x19, #-256

    // Fill two 64-byte blocks with sentinel data.
    mov x1, #0x1111
    str x1, [x20, #0]
    str x1, [x20, #56]
    mov x2, #0x2222
    str x2, [x20, #64]
    str x2, [x20, #120]

    // Set tags for block 0 (0x4321) and block 1 (0x8765 in slice1 bits).
    mov x1, #0x4321
    stgm x1, [x20]
    mov x2, #0x8765
    lsl x2, x2, #16
    add x21, x20, #64
    stgm x2, [x21]

    ldr x4, [x20, #0]
    ldr x5, [x20, #56]
    ldr x6, [x20, #64]
    ldr x7, [x20, #120]

    // DC CIGVAC must not change data or tags.
    dc cigvac, x20
    ldr x8, [x20, #0]
    cmp x8, x4
    b.ne fail
    ldr x8, [x20, #56]
    cmp x8, x5
    b.ne fail
    ldr x8, [x20, #64]
    cmp x8, x6
    b.ne fail
    ldr x8, [x20, #120]
    cmp x8, x7
    b.ne fail
    ldgm x8, [x20]
    mov x9, #0x4321
    cmp x8, x9
    b.ne fail
    ldgm x8, [x21]
    mov x9, #0x8765
    lsl x9, x9, #16
    cmp x8, x9
    b.ne fail

    // DC CIGDVAC must also preserve data and tags.
    dc cigdvac, x20
    ldr x8, [x20, #0]
    cmp x8, x4
    b.ne fail
    ldr x8, [x20, #56]
    cmp x8, x5
    b.ne fail
    ldr x8, [x20, #64]
    cmp x8, x6
    b.ne fail
    ldr x8, [x20, #120]
    cmp x8, x7
    b.ne fail
    ldgm x8, [x20]
    mov x9, #0x4321
    cmp x8, x9
    b.ne fail
    ldgm x8, [x21]
    mov x9, #0x8765
    lsl x9, x9, #16
    cmp x8, x9
    b.ne fail

    mov sp, x19
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #1
    mov x8, #94
    svc #0
