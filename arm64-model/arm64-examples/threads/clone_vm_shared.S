// SPDX-License-Identifier: Apache-2.0
// Exercises CLONE_VM without CLONE_THREAD: separate process with shared memory,
// bidirectional visibility, and wait4 child exit notification.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    sub sp, sp, #64
    ADDR x9, shared_a
    str wzr, [x9]
    ADDR x9, shared_b
    str wzr, [x9]

    // clone(CLONE_VM|SIGCHLD, child_stack_top, 0, 0, 0)
    mov x0, #0x111
    ADDR x1, child_stack
    add x1, x1, #4096
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x8, #220
    svc #0
    cbz x0, child_path
    mov x19, x0

    // Parent waits until child publishes shared_a = 0x1111.
    movz x12, #0xFFFF
    movk x12, #0xFFFF, lsl #16
parent_wait_a:
    ADDR x9, shared_a
    ldr w10, [x9]
    mov w11, #0x1111
    cmp w10, w11
    b.eq parent_saw_a
    subs x12, x12, #1
    b.ne parent_wait_a
    b fail
parent_saw_a:
    // Parent publishes shared_b = 0x2222 in shared memory.
    ADDR x9, shared_b
    mov w10, #0x2222
    str w10, [x9]

    // Reap child and check status code 9.
    mov x0, x19
    add x1, sp, #0
    mov x2, #0
    mov x3, #0
    mov x8, #260
    svc #0
    cmp x0, x19
    b.ne fail
    ldr w10, [sp]
    mov w11, #0x0900
    cmp w10, w11
    b.ne fail

    // Child's final write must be visible to the parent.
    ADDR x9, shared_a
    ldr w10, [x9]
    mov w11, #0x3333
    cmp w10, w11
    b.ne fail
    ADDR x9, shared_b
    ldr w10, [x9]
    mov w11, #0x2222
    cmp w10, w11
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0

child_path:
    // Publish initial value into shared_a.
    ADDR x9, shared_a
    mov w10, #0x1111
    str w10, [x9]
    // Wait for parent to publish shared_b = 0x2222.
    movz x12, #0xFFFF
    movk x12, #0xFFFF, lsl #16
child_wait_b:
    ADDR x9, shared_b
    ldr w10, [x9]
    mov w11, #0x2222
    cmp w10, w11
    b.eq child_saw_b
    subs x12, x12, #1
    b.ne child_wait_b
    mov x0, #60
    mov x8, #94
    svc #0
child_saw_b:
    ADDR x9, shared_a
    mov w10, #0x3333
    str w10, [x9]
    mov x0, #9
    mov x8, #94
    svc #0

fail:
    mov x0, #70
    mov x8, #94
    svc #0
.section .data
.balign 8
shared_a: .word 0
shared_b: .word 0
.balign 16
child_stack:
    .space 4096
