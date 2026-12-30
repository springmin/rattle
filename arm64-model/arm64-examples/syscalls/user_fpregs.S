// SPDX-License-Identifier: Apache-2.0
// User-mode FPMR, SVCR, TCO, DIT and SSBS system-register reads/writes.
.global _start
.text
_start:
    // FPMR: all-ones write is masked to 0x3FFF7FC1FF.
    movn x1, #0
    .inst 0xD51B4441          // msr fpmr, x1
    .inst 0xD53B4440          // mrs x0, fpmr
    movz x2, #0xC1FF
    movk x2, #0xFF7F, lsl #16
    movk x2, #0x3F, lsl #32
    cmp x0, x2
    b.ne fail

    // SVCR SM change resets FPSR to 0x0800009F.
    .inst 0xD51B42BF          // msr svcr, xzr
    .inst 0xD53B4240          // mrs x0, svcr
    cbnz x0, fail
    mov x1, #3
    .inst 0xD51B4241          // msr svcr, x1
    .inst 0xD53B4240          // mrs x0, svcr
    cmp x0, #3
    b.ne fail
    .inst 0xD53B4422          // mrs x2, fpsr
    movz x3, #0x9F
    movk x3, #0x0800, lsl #16
    cmp x2, x3
    b.ne fail

    // TCO bit 25.
    .inst 0xD51B42FF          // msr tco, xzr
    movz x1, #0x0200, lsl #16
    .inst 0xD51B42E1          // msr tco, x1
    .inst 0xD53B42E0          // mrs x0, tco
    cmp x0, x1
    b.ne fail

    // DIT bit 24.
    .inst 0xD51B42BF          // msr dit, xzr
    movz x1, #0x0100, lsl #16
    .inst 0xD51B42A1          // msr dit, x1
    .inst 0xD53B42A2          // mrs x2, dit
    cmp x2, x1
    b.ne fail

    // SSBS bit 12.
    .inst 0xD51B42DF          // msr ssbs, xzr
    mov x1, #0x1000
    .inst 0xD51B42C1          // msr ssbs, x1
    .inst 0xD53B42C2          // mrs x2, ssbs
    cmp x2, x1
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #1
    mov x8, #94
    svc #0
