// SPDX-License-Identifier: Apache-2.0
// Exercises SB, CFINV and AXFLAG/XAFLAG condition-flag transformations.
.global _start
.text
_start:
    // SB leaves registers and NZCV unchanged.
    mov x0, #42
    movz x7, #0xA000, lsl #16
    msr nzcv, x7
    sb
    mrs x1, nzcv
    movz x2, #0xA000, lsl #16
    cmp x0, #42
    b.ne fail
    cmp x1, x2
    b.ne fail

    // CFINV toggles C and preserves N, Z, V.
    mov x7, #0
    msr nzcv, x7
    cfinv
    mrs x1, nzcv
    movz x2, #0x2000, lsl #16
    cmp x1, x2
    b.ne fail
    mov x7, #0
    msr nzcv, x7
    cfinv
    cfinv
    mrs x1, nzcv
    cbnz x1, fail

    movz x7, #0xD000, lsl #16
    msr nzcv, x7
    cfinv
    mrs x1, nzcv
    movz x2, #0xF000, lsl #16
    cmp x1, x2
    b.ne fail

    // AXFLAG maps (C,Z): 00->1000, 01->0011, 10->0010, 11->0110.
    mov x7, #0
    msr nzcv, x7
    axflag
    mrs x1, nzcv
    movz x2, #0x8000, lsl #16
    cmp x1, x2
    b.ne fail

    movz x7, #0x4000, lsl #16
    msr nzcv, x7
    axflag
    mrs x1, nzcv
    movz x2, #0x3000, lsl #16
    cmp x1, x2
    b.ne fail

    movz x7, #0x2000, lsl #16
    msr nzcv, x7
    axflag
    mrs x1, nzcv
    cmp x1, x7
    b.ne fail

    movz x7, #0x6000, lsl #16
    msr nzcv, x7
    axflag
    mrs x1, nzcv
    cmp x1, x7
    b.ne fail

    // Input N and V bits are ignored by AXFLAG.
    movz x7, #0xD000, lsl #16
    msr nzcv, x7
    axflag
    mrs x1, nzcv
    movz x2, #0x3000, lsl #16
    cmp x1, x2
    b.ne fail

    // XAFLAG clears N and V; Z = Z|V, C = C&!V.
    movz x7, #0x8000, lsl #16
    msr nzcv, x7
    xaflag
    mrs x1, nzcv
    cbnz x1, fail

    movz x7, #0xF000, lsl #16
    msr nzcv, x7
    xaflag
    mrs x1, nzcv
    movz x2, #0x4000, lsl #16
    cmp x1, x2
    b.ne fail

    movz x7, #0x5000, lsl #16
    msr nzcv, x7
    xaflag
    mrs x1, nzcv
    movz x2, #0x4000, lsl #16
    cmp x1, x2
    b.ne fail

    movz x7, #0xA000, lsl #16
    msr nzcv, x7
    xaflag
    mrs x1, nzcv
    movz x2, #0x2000, lsl #16
    cmp x1, x2
    b.ne fail

    // XAFLAG undoes AXFLAG for all C/Z combinations (with N=V=0).
    mov x7, #0
    msr nzcv, x7
    axflag
    xaflag
    mrs x1, nzcv
    cbnz x1, fail

    movz x7, #0x4000, lsl #16
    msr nzcv, x7
    axflag
    xaflag
    mrs x1, nzcv
    cmp x1, x7
    b.ne fail

    movz x7, #0x2000, lsl #16
    msr nzcv, x7
    axflag
    xaflag
    mrs x1, nzcv
    cmp x1, x7
    b.ne fail

    movz x7, #0x6000, lsl #16
    msr nzcv, x7
    axflag
    xaflag
    mrs x1, nzcv
    cmp x1, x7
    b.ne fail

    mov x0, #0
    mov x8, #94
    svc #0
fail:
    mov x0, #1
    mov x8, #94
    svc #0
