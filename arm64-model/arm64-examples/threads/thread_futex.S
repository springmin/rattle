// SPDX-License-Identifier: Apache-2.0
// Exercises clone thread creation, futex WAIT/WAKE and CLEAR_TID notification in arm64-run.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    // Child stack top.
    ADDR x1, child_stack
    add x1, x1, #4096
    // flags = CLONE_VM|FS|FILES|SIGHAND|THREAD|PARENT_SETTID|CHILD_CLEARTID = 0x310F00
    movz x0, #0x0F00
    movk x0, #0x31, lsl #16
    ADDR x2, ptid
    ADDR x3, ctid
    mov x4, #0
    mov x8, #220          // clone
    svc #0
    cbz x0, child_start   // child sees x0 == 0

    // Parent path.
    mov x19, x0           // child tid
    ADDR x9, ptid
    ldr w1, [x9]
    cmp w1, w19
    b.ne fail

    // Wait for child to set word=2 (may race and return -EAGAIN if already set).
    ADDR x10, word
    mov x0, x10
    mov x1, #128          // FUTEX_WAIT_PRIVATE
    mov w2, #0
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #98
    svc #0
    ldr w1, [x10]
    cmp w1, #2
    b.ne fail

    // Wait for child exit: CLEAR_TID clears ctid from tid to 0 and wakes waiter.
    ADDR x11, ctid
    mov x0, x11
    mov x1, #128          // FUTEX_WAIT_PRIVATE
    mov w2, w19
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #98
    svc #0
    ldr w1, [x11]
    cbnz w1, fail

    // Child's gettid must equal the tid returned to the parent.
    ADDR x9, seen_tid
    ldr w1, [x9]
    cmp w1, w19
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0

child_start:
    ADDR x10, word
    mov w1, #2
    str w1, [x10]
    // Wake parent waiting on word.
    mov x0, x10
    mov x1, #129          // FUTEX_WAKE_PRIVATE
    mov w2, #1
    mov x3, #0
    mov x4, #0
    mov x5, #0
    mov x8, #98
    svc #0
    // Record child tid seen through gettid.
    mov x8, #178
    svc #0
    ADDR x9, seen_tid
    str w0, [x9]
    // Exit current thread; runner clears ctid and wakes parent.
    mov x0, #0
    mov x8, #93
    svc #0
fail:
    mov x0, #48
    mov x8, #94
    svc #0

.section .data
.balign 8
word:
    .word 0
ptid:
    .word 0
ctid:
    .word 0
seen_tid:
    .word 0
.balign 16
child_stack:
    .space 4096
