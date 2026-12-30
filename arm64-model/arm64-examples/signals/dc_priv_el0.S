// SPDX-License-Identifier: Apache-2.0
// EL0 execution of privileged tagged DC cache instructions raises SIGILL with
// EC=0/IL=1, while EL0-permitted tagged cache ops execute without trapping.
.global _start
.text
.macro ADDR reg, label
    adrp \reg, \label
    add \reg, \reg, :lo12:\label
.endm
.macro EXPECT insnLabel
    ADDR x9, exp_addr
    ADDR x10, \insnLabel
    str x10, [x9, #0]
    movz x11, #0x0200, lsl #16
    str x11, [x9, #8]
.endm
_start:
    sub sp, sp, #64
    ADDR x1, ill_handler
    str x1, [sp, #0]
    str xzr, [sp, #8]
    ADDR x1, restorer_stub
    str x1, [sp, #16]
    str xzr, [sp, #24]
    mov x0, #4
    mov x1, sp
    mov x2, #0
    mov x3, #8
    mov x8, #134
    svc #0
    cbnz x0, fail

    mov x5, sp

    EXPECT insn1
insn1:
    dc igvac, x5
    EXPECT insn2
insn2:
    dc igdvac, x5
    EXPECT insn3
insn3:
    dc igsw, x5
    EXPECT insn4
insn4:
    dc cgsw, x5
    EXPECT insn5
insn5:
    dc cigdsw, x5

    // EL0-permitted tagged cache operations must not raise SIGILL.
    dc cgvac, x5
    dc cigvac, x5

    ADDR x9, ill_count
    ldr w10, [x9]
    cmp w10, #5
    b.ne fail
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #1
    mov x8, #94
    svc #0

ill_handler:
    cmp w0, #4
    b.ne fail
    ldr w9, [x1]
    cmp w9, w0
    b.ne fail
    ldr w10, [x1, #8]
    cmp w10, #1
    b.ne fail
    ldr x11, [x1, #16]
    ADDR x12, exp_addr
    ldr x13, [x12, #0]
    cmp x11, x13
    b.ne fail
    ldr x11, [x2, #1000]
    ldr x13, [x12, #8]
    cmp x11, x13
    b.ne fail
    ldr x11, [x2, #440]
    add x11, x11, #4
    str x11, [x2, #440]
    ADDR x9, ill_count
    ldr w10, [x9]
    add w10, w10, #1
    str w10, [x9]
    ret

restorer_stub:
    mov x8, #139
    svc #0

.data
.balign 16
exp_addr:
    .quad 0
    .quad 0
ill_count:
    .word 0
