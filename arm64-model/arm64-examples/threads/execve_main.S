// SPDX-License-Identifier: Apache-2.0
// Exercises execve failure preserving the current image, then successful
// image replacement with argv/envp on the new initial stack.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    sub sp, sp, #256
    // argv = { arg0, arg1, NULL } at sp+64
    ADDR x9, arg0
    str x9, [sp, #64]
    ADDR x9, arg1
    str x9, [sp, #72]
    str xzr, [sp, #80]
    // envp = { env0, NULL } at sp+96
    ADDR x9, env0
    str x9, [sp, #96]
    str xzr, [sp, #104]

    // Missing executable returns -ENOENT and leaves the image intact.
    ADDR x0, bad_path
    add x1, sp, #64
    add x2, sp, #96
    mov x8, #221
    svc #0
    cmn x0, #2
    b.ne fail
    ADDR x9, main_word
    ldr w1, [x9]
    movz w2, #0x5678
    movk w2, #0x1234, lsl #16
    cmp w1, w2
    b.ne fail

    // Successful execve: must not return if succeeded.
    ADDR x0, good_path
    add x1, sp, #64
    add x2, sp, #96
    mov x8, #221
    svc #0
    // If execve returned, treat any return as failure.
    mov x0, #70
    mov x8, #94
    svc #0

fail:
    mov x0, #71
    mov x8, #94
    svc #0
.section .data
.balign 8
main_word: .word 0x12345678
bad_path: .asciz "no_such_execve_target_xyz"
good_path: .asciz "execve_target"
arg0: .asciz "execve_main"
arg1: .asciz "HELLO_ARG"
env0: .asciz "EXEC_ENV=OK"
