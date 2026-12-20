// SPDX-License-Identifier: Apache-2.0
// Exercises full GPR + FP/SIMD signal frame save/restore and sigaltstack in arm64-run.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
_start:
    sub sp, sp, #160
    mov x18, sp

    // Set callee-saved GPR values and a known SIMD pattern in V0.
    mov x19, #0x19
    mov x20, #0x20
    mov x21, #0x21
    mov x22, #0x22
    mov x23, #0x23
    mov x24, #0x24
    mov x25, #0x25
    mov x26, #0x26
    mov x27, #0x27
    mov x28, #0x28
    ADDR x1, vec_pattern
    ldr q0, [x1]

    // Install alternate signal stack {ss_sp, ss_flags, ss_size}.
    ADDR x1, alt_stack
    str x1, [sp, #0]
    str wzr, [sp, #8]
    mov x2, #16384
    str x2, [sp, #16]
    mov x0, sp
    mov x1, #0
    mov x8, #132          // rt_sigaltstack
    svc #0
    cbnz x0, fail

    // Install handler with SA_ONSTACK.
    ADDR x1, frame_handler
    str x1, [sp, #0]
    mov x2, #0x08000000   // SA_ONSTACK
    str x2, [sp, #8]
    str xzr, [sp, #16]
    str xzr, [sp, #24]
    mov x0, #10
    mov x1, sp
    mov x2, #0
    mov x3, #8
    mov x8, #134          // rt_sigaction
    svc #0
    cbnz x0, fail

    // Deliver SIGUSR1.
    mov x0, #1
    mov x1, #10
    mov x8, #129          // kill
    svc #0

    // All GPRs must be restored after rt_sigreturn.
    cmp x19, #0x19
    b.ne fail
    cmp x20, #0x20
    b.ne fail
    cmp x21, #0x21
    b.ne fail
    cmp x22, #0x22
    b.ne fail
    cmp x23, #0x23
    b.ne fail
    cmp x24, #0x24
    b.ne fail
    cmp x25, #0x25
    b.ne fail
    cmp x26, #0x26
    b.ne fail
    cmp x27, #0x27
    b.ne fail
    cmp x28, #0x28
    b.ne fail

    // V0 must be restored (handler clobbered it).
    str q0, [sp, #64]
    ADDR x1, vec_pattern
    ldr x2, [x1]
    ldr x3, [sp, #64]
    cmp x2, x3
    b.ne fail
    ldr x2, [x1, #8]
    ldr x3, [sp, #72]
    cmp x2, x3
    b.ne fail

    // Normal SP must be restored.
    mov x1, sp
    cmp x1, x18
    b.ne fail

    // Handler observed signo=10 and siginfo/ucontext pointers.
    ADDR x1, saved_signo
    ldr x2, [x1]
    cmp x2, #10
    b.ne fail
    ADDR x1, saved_siginfo_signo
    ldr w2, [x1]
    cmp w2, #10
    b.ne fail
    ADDR x1, saved_siginfo_code
    ldr w2, [x1]
    cbnz w2, fail
    ADDR x1, saved_siginfo_pid
    ldr w2, [x1]
    cmp w2, #1
    b.ne fail
    ADDR x1, saved_x1
    ldr x2, [x1]
    ADDR x1, saved_x2
    ldr x3, [x1]
    sub x4, x3, x2
    cmp x4, #128
    b.ne fail
    // Linux ucontext.uc_mcontext is at offset 176; sigcontext.regs starts at 8,
    // so x19 is at ucontext offset 184 + 8*19 = 336.
    ldr x4, [x3, #336]
    cmp x4, #0x19
    b.ne fail
    // sigcontext sp at ucontext offset 176+256=432, pc at 440.
    ldr x4, [x3, #432]
    cmp x4, x18
    b.ne fail
    ldr x4, [x3, #440]
    cbnz x4, uc_pc_ok
    b fail
uc_pc_ok:

    // Handler ran on the alternate stack and not on the normal stack.
    ADDR x1, saved_sp
    ldr x2, [x1]
    ADDR x3, alt_stack
    cmp x2, x3
    b.lo fail
    add x4, x3, #16384
    cmp x2, x4
    b.hs fail
    cmp x2, x18
    b.eq fail

    mov x0, #0
    mov x8, #94
    svc #0

frame_handler:
    mov x10, sp
    ADDR x9, saved_sp
    str x10, [x9]
    ADDR x9, saved_x1
    str x1, [x9]
    ADDR x9, saved_x2
    str x2, [x9]
    ldr w10, [x1]
    ADDR x9, saved_siginfo_signo
    str w10, [x9]
    ldr w10, [x1, #8]
    ADDR x9, saved_siginfo_code
    str w10, [x9]
    ldr w10, [x1, #16]
    ADDR x9, saved_siginfo_pid
    str w10, [x9]
    ADDR x9, saved_signo
    str x0, [x9]
    // Clobber GPRs and V0.
    mov x19, #0xAA
    mov x20, #0xBB
    mov x28, #0xCC
    ADDR x9, clobber_vec
    ldr q0, [x9]
    ret

fail:
    mov x0, #49
    mov x8, #94
    svc #0

.section .data
.balign 16
vec_pattern:
    .byte 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88
    .byte 0x99, 0xAA, 0xBB, 0xCC, 0xDD, 0xEE, 0xFF, 0x00
clobber_vec:
    .byte 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA
    .byte 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA
.balign 16
alt_stack:
    .space 16384
saved_sp:
    .quad 0
saved_signo:
    .quad 0
saved_x1:
    .quad 0
saved_x2:
    .quad 0
saved_siginfo_signo:
    .quad 0
saved_siginfo_code:
    .quad 0
saved_siginfo_pid:
    .quad 0
