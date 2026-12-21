// SPDX-License-Identifier: Apache-2.0
// Target image for execve: validates argc, argv, envp and fresh own data segment.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro STRCMP ptr, expected, label
    ADDR x3, \expected
    mov x4, #0
98:
    ldrb w5, [\ptr, x4]
    ldrb w6, [x3, x4]
    cmp w5, w6
    b.ne fail
    cbz w5, \label
    add x4, x4, #1
    b 98b
.endm
_start:
    // argc == 2
    ldr x1, [sp]
    cmp x1, #2
    b.ne fail
    // argv[1] == "HELLO_ARG"
    ldr x2, [sp, #16]
    cbz x2, fail
    STRCMP x2, expected_arg1, arg1_ok
arg1_ok:
    // argv[2] == NULL
    ldr x2, [sp, #24]
    cbnz x2, fail
    // envp[0] == "EXEC_ENV=OK"
    ldr x2, [sp, #32]
    cbz x2, fail
    STRCMP x2, expected_env, env_ok
env_ok:
    // envp[1] == NULL
    ldr x2, [sp, #40]
    cbnz x2, fail
    // Target's own data segment is mapped.
    ADDR x9, target_word
    ldr w1, [x9]
    movz w2, #0xabcd
    movk w2, #0xfeed, lsl #16
    cmp w1, w2
    b.ne fail
    // Syscalls work in the replaced image.
    mov x8, #172
    svc #0
    cbz x0, fail
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #72
    mov x8, #94
    svc #0
.section .data
.balign 8
target_word: .word 0xfeedabcd
expected_arg1: .asciz "HELLO_ARG"
expected_env: .asciz "EXEC_ENV=OK"
