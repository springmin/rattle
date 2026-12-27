// SPDX-License-Identifier: Apache-2.0
// Exercises gettimeofday(169): timeval output bounds, obsolete timezone
// zeroing and NULL tv/tz pointer combinations.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm

_start:
    // gettimeofday(tv, tz) -> 0; tv_sec > 0, tv_usec < 1e6, tz zeroed.
    ADDR x0, tv
    ADDR x1, tz
    mov x2, #-1
    str x2, [x1, #0]
    mov x8, #169
    svc #0
    cbnz x0, fail
    ADDR x9, tv
    ldr x1, [x9, #0]
    cbz x1, fail
    ldr x2, [x9, #8]
    movz x3, #0x4240
    movk x3, #0xF, lsl #16
    cmp x2, x3
    b.hs fail
    ADDR x9, tz
    ldr x1, [x9, #0]
    cbnz x1, fail

    // NULL tv with non-null tz zeros tz and succeeds.
    mov x0, #0
    ADDR x1, tz
    mov x2, #-1
    str x2, [x1, #0]
    mov x8, #169
    svc #0
    cbnz x0, fail
    ADDR x9, tz
    ldr x1, [x9, #0]
    cbnz x1, fail

    // Non-null tv with NULL tz writes timeval.
    ADDR x0, tv2
    mov x1, #0
    mov x8, #169
    svc #0
    cbnz x0, fail
    ADDR x9, tv2
    ldr x1, [x9, #0]
    cbz x1, fail
    ldr x2, [x9, #8]
    movz x3, #0x4240
    movk x3, #0xF, lsl #16
    cmp x2, x3
    b.hs fail

    // Both NULL permitted.
    mov x0, #0
    mov x1, #0
    mov x8, #169
    svc #0
    cbnz x0, fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #90
    mov x8, #94
    svc #0
.data
.balign 16
tv: .space 16
tv2: .space 16
tz: .space 8
