// SPDX-License-Identifier: Apache-2.0
// Exercises sched_setattr(274)/sched_getattr(275): 56-byte sched_attr layout,
// nice clamping, policy/priority/flags validation and size handling.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm

_start:
    // Set SCHED_OTHER nice=5 and read it back.
    mov x0, #0
    ADDR x1, attr_nice5
    mov x2, #0
    mov x8, #274
    svc #0
    cbnz x0, fail
    mov x0, #0
    ADDR x1, out
    mov x2, #56
    mov x3, #0
    mov x8, #275
    svc #0
    cbnz x0, fail
    ADDR x9, out
    ldr w1, [x9, #0]
    cmp w1, #56
    b.ne fail
    ldr w1, [x9, #4]
    cbnz w1, fail
    ldr x1, [x9, #8]
    cbnz x1, fail
    ldr w1, [x9, #16]
    cmp w1, #5
    b.ne fail
    ldr w1, [x9, #20]
    cbnz w1, fail
    ldr x1, [x9, #56]
    mov x2, #0xAA
    cmp x1, x2
    b.ne fail

    // Nice 40 clamps to 19.
    mov x0, #0
    ADDR x1, attr_nice40
    mov x2, #0
    mov x8, #274
    svc #0
    cbnz x0, fail
    mov x0, #0
    ADDR x1, out
    mov x2, #56
    mov x3, #0
    mov x8, #275
    svc #0
    cbnz x0, fail
    ADDR x9, out
    ldr w1, [x9, #16]
    cmp w1, #19
    b.ne fail

    // SCHED_BATCH policy 3 is accepted.
    mov x0, #0
    ADDR x1, attr_batch
    mov x2, #0
    mov x8, #274
    svc #0
    cbnz x0, fail
    mov x0, #0
    ADDR x1, out
    mov x2, #56
    mov x3, #0
    mov x8, #275
    svc #0
    cbnz x0, fail
    ADDR x9, out
    ldr w1, [x9, #4]
    cmp w1, #3
    b.ne fail

    // Validation failures.
    mov x0, #0
    ADDR x1, attr_badprio
    mov x2, #0
    mov x8, #274
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #0
    ADDR x1, attr_badflags
    mov x2, #0
    mov x8, #274
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #0
    ADDR x1, attr_nice5
    mov x2, #1
    mov x8, #274
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #0
    ADDR x1, attr_badpolicy
    mov x2, #0
    mov x8, #274
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #0
    ADDR x1, attr_size40
    mov x2, #0
    mov x8, #274
    svc #0
    cmn x0, #7
    b.ne fail
    mov x0, #0
    mov x1, #0
    mov x2, #0
    mov x8, #274
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #0
    mov x1, #0
    mov x2, #56
    mov x3, #0
    mov x8, #275
    svc #0
    cmn x0, #22
    b.ne fail
    mov x0, #0
    ADDR x1, out
    mov x2, #40
    mov x3, #0
    mov x8, #275
    svc #0
    cmn x0, #22
    b.ne fail

    // size=48 writes only 48 bytes and leaves byte 48 untouched.
    mov x1, #0xAA
    ADDR x9, out
    str x1, [x9, #48]
    mov x0, #0
    ADDR x1, out
    mov x2, #48
    mov x3, #0
    mov x8, #275
    svc #0
    cbnz x0, fail
    ADDR x9, out
    ldr w1, [x9, #0]
    cmp w1, #48
    b.ne fail
    ldr x1, [x9, #48]
    mov x2, #0xAA
    cmp x1, x2
    b.ne fail

    // size=64 reports size 56 and leaves byte 56 untouched.
    mov x1, #0xAA
    ADDR x9, out
    str x1, [x9, #56]
    mov x0, #0
    ADDR x1, out
    mov x2, #64
    mov x3, #0
    mov x8, #275
    svc #0
    cbnz x0, fail
    ADDR x9, out
    ldr w1, [x9, #0]
    cmp w1, #56
    b.ne fail
    ldr x1, [x9, #56]
    mov x2, #0xAA
    cmp x1, x2
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #91
    mov x8, #94
    svc #0
.data
.balign 8
attr_nice5:
    .word 56, 0
    .quad 0
    .word 5, 0
    .quad 0, 0, 0
    .word 0, 0
attr_nice40:
    .word 56, 0
    .quad 0
    .word 40, 0
    .quad 0, 0, 0
    .word 0, 0
attr_nice_neg40:
    .word 56, 0
    .quad 0
    .word 0xFFFFFFD8, 0
    .quad 0, 0, 0
    .word 0, 0
attr_batch:
    .word 56, 3
    .quad 0
    .word 19, 0
    .quad 0, 0, 0
    .word 0, 0
attr_badprio:
    .word 56, 0
    .quad 0
    .word 0, 1
    .quad 0, 0, 0
    .word 0, 0
attr_badflags:
    .word 56, 0
    .quad 0x100
    .word 0, 0
    .quad 0, 0, 0
    .word 0, 0
attr_badpolicy:
    .word 56, 99
    .quad 0
    .word 0, 0
    .quad 0, 0, 0
    .word 0, 0
attr_size40:
    .word 40, 0
    .quad 0
    .word 0, 0
    .quad 0, 0, 0
    .word 0, 0
.balign 16
out:
    .space 56
    .quad 0xAA
