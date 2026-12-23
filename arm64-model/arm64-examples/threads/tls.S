// SPDX-License-Identifier: Apache-2.0
// Exercises user-mode TPIDR_EL0/TPIDRRO_EL0 access and per-thread TLS
// through clone with and without CLONE_SETTLS in arm64-run.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    // Direct EL0 access: initial TLS/thread ID are zero; MSR TPIDR_EL0 works.
    mrs x1, tpidr_el0
    cbnz x1, fail
    mrs x1, tpidrro_el0
    cbnz x1, fail
    movz x20, #0x5678
    movk x20, #0x1234, lsl #16
    msr tpidr_el0, x20
    mrs x2, tpidr_el0
    cmp x2, x20
    b.ne fail
    mrs x3, tpidrro_el0
    cbnz x3, fail

    // Clone thread with CLONE_SETTLS (0x310F00 | 0x80000 = 0x390F00).
    ADDR x1, child_stack
    add x1, x1, #4096
    movz x0, #0x0F00
    movk x0, #0x39, lsl #16
    ADDR x2, ptid
    ADDR x3, ctid
    movz x4, #0xBABE
    movk x4, #0xCAFE, lsl #16
    mov x8, #220
    svc #0
    cbz x0, child_start
    mov x19, x0

    // Parent TLS must be unchanged.
    mrs x2, tpidr_el0
    cmp x2, x20
    b.ne fail
    mrs x3, tpidrro_el0
    cbnz x3, fail

    // Wait for child TLS observations and thread exit.
    ADDR x10, word
    mov x0, x10
    mov x1, #128
    mov w2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #98
    svc #0
    ldr w1, [x10]
    cmp w1, #2
    b.ne fail
    ADDR x9, child_seen_tls
    ldr x1, [x9]
    movz x2, #0xBABE
    movk x2, #0xCAFE, lsl #16
    cmp x1, x2
    b.ne fail
    ADDR x9, child_seen_ro
    ldr x1, [x9]
    cbnz x1, fail
    ADDR x9, child_changed_tls
    ldr x1, [x9]
    movz x2, #0xBEEF
    movk x2, #0xDEAD, lsl #16
    cmp x1, x2
    b.ne fail
    ADDR x11, ctid
    mov x0, x11
    mov x1, #128
    mov w2, w19
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #98
    svc #0
    ldr w1, [x11]
    cbnz w1, fail

    // Clone thread without CLONE_SETTLS: child inherits parent TLS.
    ADDR x1, child_stack2
    add x1, x1, #4096
    movz x0, #0x0F00
    movk x0, #0x31, lsl #16
    ADDR x2, ptid2
    ADDR x3, ctid2
    mov x4, #0
    mov x8, #220
    svc #0
    cbz x0, child2_start
    mov x19, x0
    ADDR x10, word2
    mov x0, x10
    mov x1, #128
    mov w2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #98
    svc #0
    ldr w1, [x10]
    cmp w1, #2
    b.ne fail
    ADDR x9, child2_seen_tls
    ldr x1, [x9]
    cmp x1, x20
    b.ne fail
    ADDR x11, ctid2
    mov x0, x11
    mov x1, #128
    mov w2, w19
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #98
    svc #0
    ldr w1, [x11]
    cbnz w1, fail

    mrs x2, tpidr_el0
    cmp x2, x20
    b.ne fail
    mov x0, #0
    mov x8, #94
    svc #0

child_start:
    mrs x1, tpidr_el0
    ADDR x9, child_seen_tls
    str x1, [x9]
    mrs x2, tpidrro_el0
    ADDR x9, child_seen_ro
    str x2, [x9]
    movz x3, #0xBEEF
    movk x3, #0xDEAD, lsl #16
    msr tpidr_el0, x3
    mrs x4, tpidr_el0
    ADDR x9, child_changed_tls
    str x4, [x9]
    ADDR x10, word
    mov w1, #2
    str w1, [x10]
    mov x0, x10
    mov x1, #129
    mov w2, #1
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #98
    svc #0
    mov x0, #0
    mov x8, #93
    svc #0

child2_start:
    mrs x1, tpidr_el0
    ADDR x9, child2_seen_tls
    str x1, [x9]
    ADDR x10, word2
    mov w1, #2
    str w1, [x10]
    mov x0, x10
    mov x1, #129
    mov w2, #1
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #98
    svc #0
    mov x0, #0
    mov x8, #93
    svc #0

fail:
    mov x0, #48
    mov x8, #94
    svc #0

.section .data
.balign 8
word: .word 0
word2: .word 0
ptid: .word 0
ctid: .word 0
ptid2: .word 0
ctid2: .word 0
child_seen_tls: .quad 0
child_seen_ro: .quad 0
child_changed_tls: .quad 0
child2_seen_tls: .quad 0
.balign 16
child_stack: .space 4096
child_stack2: .space 4096
