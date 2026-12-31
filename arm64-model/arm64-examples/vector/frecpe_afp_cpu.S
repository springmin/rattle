// SPDX-License-Identifier: Apache-2.0
// Checks FEAT_AFP/FEAT_RPRES ID exposure and FPCR.AH gating across chip
// profiles: Neoverse-N2 supports both, Cortex-A53 has AFP bits RES0/WI and
// uses the standard estimate even if FPCR.AH is written.
.global _start
.text
_start:
    mrs x0, midr_el1
    lsr x0, x0, #4
    and x0, x0, #0xFFF
    cmp x0, #0xD49
    b.eq check_n2
    cmp x0, #0xD03
    b.eq check_a53
    b fail

check_n2:
    mrs x1, id_aa64isar2_el1
    lsr x2, x1, #4
    and x2, x2, #0xF
    cmp x2, #1
    b.ne fail
    mrs x1, id_aa64mmfr1_el1
    lsr x2, x1, #44
    and x2, x2, #0xF
    cmp x2, #1
    b.ne fail
    mov x0, #2
    msr fpcr, x0
    mrs x1, fpcr
    cmp x1, #2
    b.ne fail
    adrp x10, one
    add x10, x10, :lo12:one
    ldr w0, [x10]
    fmov s1, w0
    frecpe s2, s1
    fmov w3, s2
    movz w4, #0x3F7F, lsl #16
    movk w4, #0xF000
    cmp w3, w4
    b.ne fail
    b pass

check_a53:
    mrs x1, id_aa64isar2_el1
    cmp x1, #0
    b.ne fail
    mrs x1, id_aa64mmfr1_el1
    movz x2, #4370
    movk x2, #1, lsl #16
    cmp x1, x2
    b.ne fail
    mov x0, #-1
    msr fpcr, x0
    mrs x1, fpcr
    movz x2, #0xBF00
    movk x2, #0x07C8, lsl #16
    cmp x1, x2
    b.ne fail
    mov x0, #2
    msr fpcr, x0
    mrs x1, fpcr
    cmp x1, #0
    b.ne fail
    adrp x10, one
    add x10, x10, :lo12:one
    ldr w0, [x10]
    fmov s1, w0
    frecpe s2, s1
    fmov w3, s2
    movz w4, #0x3F7F, lsl #16
    movk w4, #0x8000
    cmp w3, w4
    b.ne fail
    b pass

pass:
    mov x0, #0
    b done
fail:
    mov x0, #1
done:
    mov x8, #94
    svc #0
.data
.balign 4
one:
    .word 0x3F800000
