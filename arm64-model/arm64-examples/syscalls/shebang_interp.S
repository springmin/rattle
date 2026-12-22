// SPDX-License-Identifier: Apache-2.0
// Interpreter used by the shebang execve test: validates Linux shebang argv
// rewriting and unchanged envp on the initial process stack.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro CHECK_PTR off, label
    ldr x0, [sp, #\off]
    ADDR x1, \label
    bl str_eq
    cbnz x0, interp_fail
.endm
_start:
    mov x0, sp
    tst x0, #0xf
    b.ne interp_fail
    ldr x19, [sp]
    cmp x19, #5
    b.ne interp_fail
    CHECK_PTR 8, exp_argv0
    CHECK_PTR 16, exp_opt
    CHECK_PTR 24, exp_script
    CHECK_PTR 32, exp_a1
    CHECK_PTR 40, exp_a2
    ldr x0, [sp, #48]
    cbnz x0, interp_fail
    CHECK_PTR 56, exp_env
    ldr x0, [sp, #64]
    cbnz x0, interp_fail
    mov x0, #0
    mov x8, #94
    svc #0
str_eq:
    ldrb w2, [x0], #1
    ldrb w3, [x1], #1
    cmp w2, w3
    b.ne str_neq
    cbnz w2, str_eq
    mov w0, #0
    ret
str_neq:
    mov w0, #1
    ret
interp_fail:
    mov x0, #42
    mov x8, #94
    svc #0
.section .data
.balign 8
exp_argv0: .asciz "./shebang_interp"
exp_opt: .asciz "-opt -x"
exp_script: .asciz "./script.sh"
exp_a1: .asciz "a1"
exp_a2: .asciz "a2"
exp_env: .asciz "E=1"
