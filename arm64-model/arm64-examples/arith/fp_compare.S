// SPDX-License-Identifier: Apache-2.0
// FCMPE/FCMPE #0/FCCMP/FCCMPE scalar compare and conditional compare forms:
// flag results, condition selection, and FPSR.IOC on signaling NaN.
.global _start
.text
_start:
    sub sp, sp, #64
    adrp x9, fp_consts
    add x9, x9, :lo12:fp_consts
    ldr d0, [x9, #0]     // 1.0 (double)
    ldr d1, [x9, #8]     // 2.0 (double)
    ldr d2, [x9, #16]    // quiet NaN (double)
    ldr s0, [x9, #24]    // 1.0f
    ldr s1, [x9, #28]    // 2.0f

    // FCMPE D: 1.0 < 2.0 -> N=1, Z=0, C=0, V=0.
    fcmpe d0, d1
    cset x1, mi
    cset x2, eq
    cset x3, cs
    cset x4, vs
    cmp x1, #1
    b.ne fail
    cmp x2, #0
    b.ne fail
    cmp x3, #0
    b.ne fail
    cmp x4, #0
    b.ne fail

    // FCMPE S and FCMPE zero forms.
    fcmpe s0, s1
    cset x5, mi
    cmp x5, #1
    b.ne fail
    fcmpe d0, #0.0
    cset x6, gt
    cmp x6, #1
    b.ne fail

    // Existing FCMP with non-zero register operands decodes/executes.
    fcmp d0, d1
    cset x7, mi
    cmp x7, #1
    b.ne fail

    // FCCMP: condition false selects the immediate NZCV (#10 = N=1,C=1).
    movz x10, #0, lsl #16
    msr nzcv, x10
    fccmp d0, d1, #10, eq
    cset x11, mi
    cset x12, cs
    cmp x11, #1
    b.ne fail
    cmp x12, #1
    b.ne fail

    // FCCMP: condition true performs the compare instead.
    movz x10, #0x4000, lsl #16
    msr nzcv, x10        // Z=1
    fccmp d0, d1, #10, eq
    cset x13, mi
    cset x14, cs
    cmp x13, #1
    b.ne fail
    cmp x14, #0
    b.ne fail

    // FCCMPE with NaN: flags C=V=1 and FPSR.IOC set, only when condition true.
    movz x10, #0x4000, lsl #16
    msr nzcv, x10
    msr fpsr, xzr
    fccmpe d0, d2, #0, eq
    cset x15, vs
    cset x16, cs
    mrs x17, fpsr
    cmp x15, #1
    b.ne fail
    cmp x16, #1
    b.ne fail
    tst x17, #1
    b.eq fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #1
    mov x8, #94
    svc #0
.data
.balign 16
fp_consts:
    .quad 0x3FF0000000000000
    .quad 0x4000000000000000
    .quad 0x7FF8000000000000
    .word 0x3F800000
    .word 0x40000000
