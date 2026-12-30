// SPDX-License-Identifier: Apache-2.0
// FEAT_RNG RNDR/RNDRRS MRS reads: non-zero result and success NZCV=0b0100
// (Z=1, N=C=V=0).
.global _start
.text
_start:
    // Clear condition flags, then read RNDR x0.
    msr nzcv, xzr
    .inst 0xD53B2400          // mrs x0, rndr
    mrs x1, nzcv
    // Z must be set and N/C/V clear (NZCV == 0x40000000).
    mov x2, #0x40000000
    cmp x1, x2
    b.ne fail
    cbz x0, fail

    // Fresh flags, then read RNDRRS x4.
    msr nzcv, xzr
    .inst 0xD53B2424          // mrs x4, rndrrs
    mrs x5, nzcv
    cmp x5, x2
    b.ne fail
    cbz x4, fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #1
    mov x8, #94
    svc #0
