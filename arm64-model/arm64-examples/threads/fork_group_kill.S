// SPDX-License-Identifier: Apache-2.0
// Exercises broadcast kill(-pgid, sig) to a process group with two children.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    sub sp, sp, #64
    // Install a SIGUSR1 (10) handler before forking; children inherit it.
    ADDR x1, handler
    str x1, [sp, #0]
    str xzr, [sp, #8]
    str xzr, [sp, #16]
    str xzr, [sp, #24]
    mov x0, #10
    mov x1, sp
    mov x2, #0
    mov x3, #8
    mov x8, #134
    svc #0
    cbnz x0, fail

    // Fork child A.
    mov x0, #17
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x8, #220
    svc #0
    cbz x0, child_start
    mov x23, x0

    // Fork child B.
    mov x0, #17
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x8, #220
    svc #0
    cbz x0, child_start
    mov x24, x0

    // Put both children into process group A.
    mov x0, x23
    mov x1, x23
    mov x8, #154
    svc #0
    cbnz x0, fail
    mov x0, x24
    mov x1, x23
    mov x8, #154
    svc #0
    cbnz x0, fail

    // Broadcast SIGUSR1 to the whole process group.
    sub x0, xzr, x23
    mov x1, #10
    mov x8, #129
    svc #0
    cbnz x0, fail

    // Unknown process group returns -ESRCH.
    mov x0, #-9999
    mov x1, #10
    mov x8, #129
    svc #0
    cmn x0, #3
    b.ne fail

    // Reap both children and verify they both ran the handler (exit 42).
    mov x19, #0
wait_children:
    mov x0, #-1
    add x1, sp, #0
    mov x2, #0
    mov x3, #0
    mov x8, #260
    svc #0
    cmn x0, #10
    b.eq wait_done
    ldr w1, [sp]
    mov w2, #0x2a00
    cmp w1, w2
    b.ne fail
    add x19, x19, #1
    cmp x19, #2
    b.lt wait_children
wait_done:
    cmp x19, #2
    b.ne fail

    // Parent was not in group A and must not have run the handler.
    ADDR x9, got_sig
    ldr w1, [x9]
    cbnz w1, fail

    // No children remain.
    mov x0, #-1
    add x1, sp, #0
    mov x2, #1
    mov x3, #0
    mov x8, #260
    svc #0
    cmn x0, #10
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0

child_start:
    movz x12, #0x4240
    movk x12, #0xF, lsl #16
spin:
    ADDR x9, got_sig
    ldr w10, [x9]
    cbnz w10, child_done
    subs x12, x12, #1
    b.ne spin
    mov x0, #43
    mov x8, #94
    svc #0
child_done:
    mov x0, #42
    mov x8, #94
    svc #0

handler:
    ADDR x9, got_sig
    mov w10, #1
    str w10, [x9]
    ret

fail:
    mov x0, #70
    mov x8, #94
    svc #0
.section .data
.balign 8
got_sig: .word 0
