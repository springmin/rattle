// SPDX-License-Identifier: Apache-2.0
// Exercises execve shebang error paths and a successful script execve that
// loads an AArch64 ELF interpreter with rewritten argv and preserved envp.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    // Bad interpreter text -> -ENOEXEC.
    ADDR x0, path_bad
    ADDR x1, argv_table
    ADDR x2, envp_table
    mov x8, #221
    svc #0
    cmn x0, #8
    b.ne fail
    // Recursive shebang loop -> -ELOOP.
    ADDR x0, path_loop
    ADDR x1, argv_table
    ADDR x2, envp_table
    mov x8, #221
    svc #0
    cmn x0, #40
    b.ne fail
    // Missing interpreter -> -ENOENT.
    ADDR x0, path_missing_interp
    ADDR x1, argv_table
    ADDR x2, envp_table
    mov x8, #221
    svc #0
    cmn x0, #2
    b.ne fail
    // Missing script -> -ENOENT.
    ADDR x0, path_missing_script
    ADDR x1, argv_table
    ADDR x2, envp_table
    mov x8, #221
    svc #0
    cmn x0, #2
    b.ne fail
    // Successful script execve: interpreter gets the rewritten argv/envp.
    ADDR x0, path_script
    ADDR x1, argv_table
    ADDR x2, envp_table
    mov x8, #221
    svc #0
fail:
    mov x0, #66
    mov x8, #94
    svc #0
.section .data
.balign 8
path_bad: .asciz "./bad_script"
path_loop: .asciz "./loopA"
path_missing_interp: .asciz "./missing_interp.sh"
path_missing_script: .asciz "./missing_script"
path_script: .asciz "./script.sh"
orig_argv0: .asciz "original_argv0"
arg_a1: .asciz "a1"
arg_a2: .asciz "a2"
env_e1: .asciz "E=1"
.balign 8
argv_table:
    .quad orig_argv0
    .quad arg_a1
    .quad arg_a2
    .quad 0
envp_table:
    .quad env_e1
    .quad 0
