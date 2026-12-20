// SPDX-License-Identifier: Apache-2.0
// Exercises real process fork (clone with SIGCHLD), blocking wait4, memory
// isolation, and basic process-group/session semantics in arm64-run.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    sub sp, sp, #64
    // wait4 with no children reports -ECHILD.
    mov x0, #-1
    add x1, sp, #0
    mov x2, #1
    mov x3, #0
    mov x8, #260
    svc #0
    cmn x0, #10
    b.ne fail
    // Parent identity and initial process group/session.
    mov x8, #172
    svc #0
    mov x21, x0
    mov x0, #0
    mov x8, #155
    svc #0
    mov x22, x0
    mov x0, #0
    mov x8, #156
    svc #0
    mov x23, x0
    // fork: clone(SIGCHLD, 0, 0, 0, 0)
    mov x0, #17
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x8, #220
    svc #0
    cbz x0, child_path
    mov x19, x0
    // Blocking wait4(childPid, &status, 0, 0).
    mov x0, x19
    add x1, sp, #0
    mov x2, #0
    mov x3, #0
    mov x8, #260
    svc #0
    cmp x0, x19
    b.ne fail
    ldr w1, [sp]
    mov w2, #0x2A00
    cmp w1, w2
    b.ne fail
    // No remaining children after reap.
    mov x0, #-1
    add x1, sp, #0
    mov x2, #1
    mov x3, #0
    mov x8, #260
    svc #0
    cmn x0, #10
    b.ne fail
    // Child's write must not affect the parent's address space.
    ADDR x9, shared_word
    ldr w1, [x9]
    mov w2, #0x1234
    cmp w1, w2
    b.ne fail
    mov x0, #0
    mov x8, #94
    svc #0
child_path:
    mov x8, #173
    svc #0
    cmp x0, x21
    b.ne child_fail
    mov x8, #172
    svc #0
    mov x20, x0
    mov x8, #178
    svc #0
    cmp x0, x20
    b.ne child_fail
    mov x0, #0
    mov x8, #155
    svc #0
    cmp x0, x22
    b.ne child_fail
    mov x0, #0
    mov x8, #156
    svc #0
    cmp x0, x23
    b.ne child_fail
    ADDR x9, shared_word
    mov w1, #0x5678
    str w1, [x9]
    // New session: pgid and sid become the child pid.
    mov x8, #157
    svc #0
    cmp x0, x20
    b.ne child_fail
    mov x0, #0
    mov x8, #155
    svc #0
    cmp x0, x20
    b.ne child_fail
    mov x0, #0
    mov x8, #156
    svc #0
    cmp x0, x20
    b.ne child_fail
    // A session leader cannot change its process group.
    mov x0, #0
    mov x1, #0
    mov x8, #154
    svc #0
    cmn x0, #1
    b.ne child_fail
    mov x0, #42
    mov x8, #93
    svc #0
child_fail:
    mov x0, #43
    mov x8, #93
    svc #0
fail:
    mov x0, #1
    mov x8, #94
    svc #0
.section .data
.balign 8
shared_word: .word 0x1234, 0
