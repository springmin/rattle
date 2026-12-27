// SPDX-License-Identifier: Apache-2.0
// Exercises clone3(435): size/flag/pointer validation, clone_args stack_size
// top calculation, CLONE_SETTLS, parent/child TID writes and CLONE_THREAD
// scheduling with shared memory. Self-skips when syscall 435 is absent
// (QEMU 8.2 ENOSYS).
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm

_start:
    ADDR x9, c3args
    mov w10, #17
    str x10, [x9]
    mov x0, x9
    mov x1, #64
    mov x8, #435
    svc #0
    cmn x0, #38
    b.eq skip
    cmn x0, #22
    b.ne fail

    // Size and NULL argument validation.
    ADDR x0, c3args
    mov x1, #63
    mov x8, #435
    svc #0
    cmn x0, #22
    b.ne fail
    ADDR x0, c3args
    mov x1, #4097
    mov x8, #435
    svc #0
    cmn x0, #7
    b.ne fail
    mov x0, #0
    mov x1, #88
    mov x8, #435
    svc #0
    cmn x0, #14
    b.ne fail

    // Full clone_args with CLONE_THREAD|CLONE_SETTLS and aligned stack.
    ADDR x9, c3args
    movz x10, #0x0F00
    movk x10, #0x0139, lsl #16
    str x10, [x9, #0]          // flags = 0x1390F00
    str xzr, [x9, #8]          // pidfd
    ADDR x10, child_tid
    str x10, [x9, #16]
    ADDR x10, parent_tid
    str x10, [x9, #24]
    str xzr, [x9, #32]         // exit_signal = 0 for thread
    ADDR x10, child_stack
    str x10, [x9, #40]
    mov x10, #4096
    str x10, [x9, #48]
    movz x10, #0xBABE
    movk x10, #0xCAFE, lsl #16
    str x10, [x9, #56]
    str xzr, [x9, #64]
    str xzr, [x9, #72]
    str xzr, [x9, #80]
    ADDR x9, parent_tid
    str wzr, [x9]
    ADDR x9, child_tid
    str wzr, [x9]
    ADDR x9, shared_word
    str wzr, [x9]

    mov x0, #0
    mov x1, #88
    // reload args pointer
    ADDR x0, c3args
    mov x8, #435
    svc #0
    cbz x0, child_path
    cmp x0, #0
    b.lt fail
    mov x19, x0
    // Parent TID words must contain the new thread id.
    ADDR x9, parent_tid
    ldr w1, [x9]
    cmp w1, w19
    b.ne fail
    ADDR x9, child_tid
    ldr w1, [x9]
    cmp w1, w19
    b.ne fail

    // Wait for the child to publish shared_word = 0x5a5a.
    movz x12, #0xFFFF
    movk x12, #0xFFFF, lsl #16
wait_child:
    ADDR x9, shared_word
    ldr w10, [x9]
    movz w11, #0x5A5A
    cmp w10, w11
    b.eq done
    subs x12, x12, #1
    b.ne wait_child
    b fail

done:
    mov x0, #0
    mov x8, #94
    svc #0

child_path:
    // Child stack pointer is stack + stack_size.
    mov x9, sp
    ADDR x10, child_stack_top
    cmp x9, x10
    b.ne child_fail
    // CLONE_SETTLS sets TPIDR_EL0 to the clone_args tls value.
    mrs x9, tpidr_el0
    movz x10, #0xBABE
    movk x10, #0xCAFE, lsl #16
    cmp x9, x10
    b.ne child_fail
    ADDR x9, shared_word
    movz w10, #0x5A5A
    str w10, [x9]
    mov x0, #0
    mov x8, #93
    svc #0

child_fail:
    mov x0, #73
    mov x8, #93
    svc #0

skip:
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #72
    mov x8, #94
    svc #0

.section .data
.balign 8
c3args: .space 88
parent_tid: .word 0
child_tid: .word 0
shared_word: .word 0
.balign 16
child_stack:
    .space 4096
child_stack_top:
