// SPDX-License-Identifier: Apache-2.0
// Exercises SVE first-fault register instructions SETFFR/RDFFR/WRFFR.
.global _start
.text
_start:
    sub sp, sp, #128

    // SETFFR sets all active predicate-byte bits in FFR.
    setffr
    rdffr p0.b
    cntp x0, p0, p0.b
    cmp x0, #16
    b.ne fail

    // WRFFR from an all-false predicate clears FFR.
    pfalse p2.b
    wrffr p2.b
    rdffr p3.b
    cntp x0, p0, p3.b
    cbnz x0, fail

    // WRFFR from a vl8 predicate, RDFFR roundtrip.
    ptrue p4.b, vl8
    wrffr p4.b
    rdffr p3.b
    cntp x0, p0, p3.b
    cmp x0, #8
    b.ne fail

    // RDFFR predicated zeroing: FFR=all ones, mask with p4 (first 8 bytes).
    setffr
    rdffr p5.b, p4/z
    cntp x0, p0, p5.b
    cmp x0, #8
    b.ne fail

    // Predicated RDFFR with zero FFR must zero destination.
    pfalse p6.b
    wrffr p6.b
    rdffr p5.b, p4/z
    cntp x0, p0, p5.b
    cbnz x0, fail

    add sp, sp, #128
    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #86
    mov x8, #94
    svc #0
