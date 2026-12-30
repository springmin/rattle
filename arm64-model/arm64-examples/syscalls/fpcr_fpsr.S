// SPDX-License-Identifier: Apache-2.0
// MRS/MSR FPCR and FPSR with writable-bit masking and readback.
.global _start
.text
_start:
    // Write all ones to FPCR: reserved bits read as zero.
    movn x1, #0
    msr fpcr, x1
    mrs x2, fpcr
    movz x3, #0xBF07
    movk x3, #0x07C8, lsl #16
    cmp x2, x3
    b.ne fail

    // Write a legal FPCR pattern (FZ bit 24) and read it back.
    movz x1, #0x0400, lsl #16
    msr fpcr, x1
    mrs x2, fpcr
    cmp x2, x1
    b.ne fail

    // Write all ones to FPSR: only NZCV/QC/cumulative flag bits stick.
    movn x1, #0
    msr fpsr, x1
    mrs x2, fpsr
    movz x3, #0x009F
    movk x3, #0xF800, lsl #16
    cmp x2, x3
    b.ne fail

    // Clear FPCR to preserve default state.
    msr fpcr, xzr
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #1
    mov x8, #94
    svc #0
